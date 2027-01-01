/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.Realize
public import LeanQbe.T.Amd64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Amd64.Isa
meta import LeanQbe.T.Amd64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoorLinked

/-!
# Closed x86-64 Realization of `CecFrontDoorProc` (`LeanQbe.T.Amd64.Examples.NativeCecFd`)

Zero `hbuild` hypotheses, `0` Arm64 imports, `<= std3`:
- `cecFdWrapCert` & `cecFdNativeCert`: closed zero-recomp `577`-fn SysV x86-64 `LinkedCert`
  appending the 1-fn `cec_fd_check_bytes` wrapper onto `FrontDoorLinked.cecFdCert`.
- `cecFdImg`: kernel-validated `Nat`-literal image of `cecFdNativeCert.code`
  (single-file chunk-aligned sharded `ImageCheck`).
- `cecFdRealX64 : Realization byteSem cecFdUnit`: closed host-free realization for
  `["cec_fd_check_bytes"]`, checked for `abiClean` (`DF`/`MXCSR`/raw-data cleanliness).
- Closed `cecFdX64_pinned_spec`, `cecFdX64_spec`, `cecFdX64_consistent`, and
  `cecFdX64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Examples.NativeCecFd

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native

public section

open scoped LeanQbe.T in
linked_seg_cert! cecFdWrapCert
  x64Target x64Layout x64LegalTarget x64LabelClean cecFdWrapMod (hints := live)
  (ext := [(("cec_check_aiger_pair", [i64, i64, i64], [i64]), 2120)])
  (maxBound := 4096) (chunkSize := 1)

theorem h_cecFdNative_fns :
    cecFdUnit.mod.fns = FrontDoorLinked.cecFdMod.fns ++ cecFdWrapMod.fns :=
  rfl

theorem h_cecFdNative_link :
    checkLinkList x64Layout []
      (FrontDoorLinked.cecFdCert.chunks ++ cecFdWrapCert.chunks) = true := by
  refine LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked.checkLinkList_append_disj
    FrontDoorLinked.cecFdCert.chunks cecFdWrapCert.chunks
    FrontDoorLinked.cecFdCert.linkCheck cecFdWrapCert.linkCheck
    (by t_kernel_rfl) ?_ (by t_kernel_rfl)
  · rw [← FrontDoorLinked.cecFdCert.fns_eq, ← cecFdWrapCert.fns_eq]
    change ∀ s ∈ ([cecFdCheckBytesFn] : List Fn).map Fn.name,
      s ∉ FrontDoorLinked.cecFdMod.fns.map Fn.name
    exact LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked.disj_singleton_of_not_contains
      (by t_kernel_rfl)

/-- Closed zero-recomp SysV x86-64 `LinkedCert` (`577` fns, `0` externs, `0` exits,
`maxBound = 4096`). -/
@[expose] noncomputable def cecFdNativeCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      cecFdUnit.mod [] [] 0 4096 :=
  FrontDoorLinked.cecFdCert.append cecFdWrapCert h_cecFdNative_fns h_cecFdNative_link

@[expose] noncomputable def ds54 : Kraken.X64.Program :=
  chunksCode FrontDoor.cecFdLC.chunks

@[expose] noncomputable def ds55 : Kraken.X64.Program :=
  cecFdWrapCert.code

section LocalImgCheck

meta section

open Lean Elab Command Meta
open LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `cecFdImg
  let shardNs := imgNm ++ `shards
  let rcE := mkConst ``LeanQbe.T.Asm.RelaxChoices.allRel32
  let dirTy := mkConst ``Kraken.X64.Directive
  let progTy := mkConst ``Kraken.X64.Program
  let (progE, exportsE, plan) ← liftTermElabM do
    let progE ← elabChecked (← `(LeanQbe.T.LinkedCert.code cecFdNativeCert)) progTy
    let exportsE ← elabChecked (← `(["cec_fd_check_bytes"])) (mkListTy (mkConst ``String))
    let plan ← planProgShards progE (some 56) defaultAutoShardDirThreshold
    return (progE, exportsE, plan)
  let shards ← liftTermElabM <| emitProgShards shardNs dirTy progTy progE plan
  let numShards := shards.dsConsts.size
  let mut shardItems : Array (Array X64SketchItem) := Array.mkEmpty numShards
  let mut sketches : Array (Nat × Nat × Array (String × Nat)) := Array.mkEmpty numShards
  for j in [:numShards] do
    let (items, byteLen, brEnd) ← liftTermElabM <|
      withCurrHeartbeats <| sketchProgram rcE shards.dsConsts[j]!
    let lbls := items.filterMap fun it => if it.kind == 0 then some (it.name, it.pc) else none
    shardItems := shardItems.push items
    sketches := sketches.push (byteLen, brEnd, lbls)
  let metaNm := shardNs ++ `meta
  let (labels, idxOf, starts) ← liftTermElabM <| withCurrHeartbeats <|
    emitX64ImgMetaFromSketches metaNm sketches exportsE (sortSlices := 1) (emitSorted := false)
      (exposeMeta := false) (emitStarts := false)
  let sortedNm := shardNs ++ `sorted
  let nSort := min (max 16 ((labels.size + 499) / 500)) labels.size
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
      emitX64CheckShardWithRange chkNm rcE shards.dsConsts[j]! encNms[j]! imgNm metaNm
        (starts[j]!, starts[j + 1]!)
    chkConsts := chkConsts.push (mkConst chkNm)
  liftTermElabM <| withCurrHeartbeats <|
    emitX64ChainImageWithStarts imgNm metaNm rcE progE shards.chunksListE chkConsts
      (mkConst shards.codeEqFlatNm) starts (sortedPf? := some (mkConst sortedNm))
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.abiClean ``LeanQbe.T.Amd64.Native.abiClean_flatten shards
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "noBareRel" dirTy progTy progE
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg
    ``LeanQbe.T.Amd64.Native.noBareRelLabelProg_flatten shards

end

end LocalImgCheck

theorem cecFd_abiClean : abiClean cecFdNativeCert.code = true :=
  cecFdImg.shards.abiClean_prog

theorem cecFd_noBareRelLabel :
    ∀ base : Int64, base.toUInt64.toNat + cecFdImg.text.size < 2 ^ 64 →
      noBareRelLabelProg (cecFdImg.hostOf base).prog = true := by
  intro base _
  exact cecFdImg.shards.noBareRel_prog

theorem cecFdImg_ok : ImageOk cecFdImg ["cec_fd_check_bytes"] :=
  ImageOk.of_checkValidNat cecFdImg.valid

/-- Closed host-free x86-64 realization of `cecFdUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] noncomputable def cecFdRealX64 :
    Realization byteSem cecFdUnit :=
  realizeLinked cecFdUnit cecFdNativeCert (by decide)
    cecFdImg ["cec_fd_check_bytes"] cecFdImg_ok
    cecFdImg.hostOf cecFdImg.loaded cecFd_abiClean cecFd_noBareRelLabel

/-- Host-pinned x86-64 `CodeImage.Spec` for `cec_fd_check_bytes`. -/
theorem cecFdX64_pinned_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.Spec (pinnedSem cecFdImg.hostOf) (cecFdDom workCap) "cec_fd_check_bytes"
      (cecFdAbi workCap) cecFdPost :=
  spec_of_linkedCert cecFdUnit cecFdNativeCert (by decide)
    cecFdImg_ok cecFdImg.loaded List.mem_cons_self (cecFd_callSpec workCap)

/-- Closed host-free x86-64 `CodeImage.Spec` (`byteSem`) for `cec_fd_check_bytes`. -/
theorem cecFdX64_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.Spec byteSem (cecFdDom workCap) "cec_fd_check_bytes"
      (cecFdAbi workCap) cecFdPost :=
  cecFdRealX64.lift List.mem_cons_self (cecFd_callSpec workCap)

/-- Consistency: no contract of `cec_fd_check_bytes` is vacuous on admitted inputs. -/
theorem cecFdX64_consistent (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ¬ QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
        (fun _ _ => False) :=
  cecFdRealX64.consistent (P := cecFdProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free x86-64 `byteSem` run satisfying
`cecFdPost`. -/
theorem cecFdX64_exists_returns (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ∃ obs, cecFdImg.Returns byteSem "cec_fd_check_bytes" (cecFdAbi workCap) ins obs ∧
      (cecFdProc workCap).Returns ins obs ∧ cecFdPost ins obs :=
  cecFdRealX64.exists_returns (P := cecFdProc workCap) List.mem_cons_self hdom

end

end LeanQbe.T.Amd64.Examples.NativeCecFd
