/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.Realize
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.MainCertSegApi
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Logic.MemLemmas
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked

/-!
# Closed AArch64 Realization of `CecFrontDoorProc` (`LeanQbe.T.Arm64.Examples.NativeCecFd`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `<= std3`:
- `cecFdWrapCert` & `cecFdNativeCert`: closed zero-recomp `577`-fn AAPCS64 Arm64 `LinkedCert`
  appending the 1-fn `cec_fd_check_bytes` wrapper onto `FrontDoorLinked.cecFdCert`.
- `cecFdImg`: kernel-validated `ImageLit` of `cecFdNativeCert.code`
  (single-file chunk-aligned sharded `ImageCheck`).
- `cecFdRealArm64 : Realization byteSem cecFdUnit`: closed host-free realization for
  `["cec_fd_check_bytes"]`, checked for `abiClean` (`x18`/`d8-d15`/raw-data cleanliness).
- Closed `cecFdArm64_pinned_spec`, `cecFdArm64_spec`, `cecFdArm64_consistent`, and
  `cecFdArm64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeCecFd

open LeanQbe.T LeanQbe.T.Native
open Kraken.AArch64
open LeanQbe.T.Examples.Cec.Build.Arm64
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

public section

open scoped LeanQbe.T in
linked_seg_cert! cecFdWrapCert
  armTarget armLayout armLegalTarget armLabelClean cecFdWrapMod (hints := live)
  (ext := [(("cec_check_aiger_pair", [i64, i64, i64], [i64]), 2016)])
  (maxBound := 4096) (chunkSize := 1)

theorem h_cecFdNative_fns :
    cecFdUnit.mod.fns = FrontDoorLinked.cecFdMod.fns ++ cecFdWrapMod.fns :=
  rfl

theorem h_cecFdNative_link :
    checkLinkList armLayout []
      (FrontDoorLinked.cecFdCert.chunks ++ cecFdWrapCert.chunks) = true := by
  refine LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked.checkLinkList_append_disj
    FrontDoorLinked.cecFdCert.chunks cecFdWrapCert.chunks
    FrontDoorLinked.cecFdCert.linkCheck cecFdWrapCert.linkCheck
    (by t_kernel_rfl) ?_ (by t_kernel_rfl)
  · rw [← FrontDoorLinked.cecFdCert.fns_eq, ← cecFdWrapCert.fns_eq]
    change ∀ s ∈ ([cecFdCheckBytesFn] : List Fn).map Fn.name,
      s ∉ FrontDoorLinked.cecFdMod.fns.map Fn.name
    exact LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked.disj_singleton_of_not_contains
      (by t_kernel_rfl)

/-- Closed zero-recomp AAPCS64 Arm64 `LinkedCert` (`577` fns, `0` externs, `0` exits,
`maxBound = 4096`). -/
@[expose] noncomputable def cecFdNativeCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      cecFdUnit.mod [] [] 0 4096 :=
  FrontDoorLinked.cecFdCert.append cecFdWrapCert h_cecFdNative_fns h_cecFdNative_link

meta section

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `cecFdImg
  let shardNs := imgNm ++ `shards
  let dirTy := mkConst ``Kraken.AArch64.Directive
  let progTy := mkConst ``Kraken.AArch64.Program
  let (progE, plan) ← liftTermElabM do
    let progE ← elabChecked (← `(LeanQbe.T.LinkedCert.code cecFdNativeCert)) progTy
    let plan ← planProgShards progE (some 56) defaultAutoShardDirThreshold
    return (progE, plan)
  let shards ← liftTermElabM <| emitProgShards shardNs dirTy progTy progE plan
  liftTermElabM do
    let uPf ← elabUncheckedTerm
      (← `(LeanQbe.T.Native.RealizeCommonElab.linkedCert_code_labelsUnique cecFdNativeCert))
    emitArm64ShardedImageDirect imgNm shardNs shards.chunksListE shards.dsConsts
      #["cec_fd_check_bytes"] uPf (mkConst shards.codeEqFlatNm)
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Arm64.Native.abiClean ``LeanQbe.T.Arm64.Native.abiClean_flatten shards
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "noLitAddr" dirTy progTy progE
    ``LeanQbe.T.Arm64.Native.noLitAddrProg ``LeanQbe.T.Arm64.Native.noLitAddrProg_flatten shards

end

theorem cecFd_abiClean : abiClean cecFdNativeCert.code = true :=
  cecFdImg.shards.abiClean_prog

theorem cecFd_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + cecFdImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf cecFdImg.core base).prog = true := by
  intro base _
  exact noLitAddrProg_imageHostOf cecFdImg.core cecFdImg.shards.noLitAddr_prog base

theorem cecFdImg_ok : ImageOk cecFdImg.image ["cec_fd_check_bytes"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat cecFdImg.core)

/-- Closed host-free AArch64 realization of `cecFdUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery). -/
@[expose, native_realization] noncomputable def cecFdRealArm64 :
    Realization byteSem cecFdUnit :=
  realizeLinked cecFdUnit cecFdNativeCert (by decide)
    cecFdImg.image ["cec_fd_check_bytes"] cecFdImg_ok
    (imageHostOf cecFdImg.core) cecFdImg.hosts cecFd_abiClean cecFd_noLitAddr

/-- Host-pinned AArch64 `CodeImage.Spec` for `cec_fd_check_bytes`. -/
theorem cecFdArm64_pinned_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.image.Spec (pinnedSem (imageHostOf cecFdImg.core)) (cecFdDom workCap)
      "cec_fd_check_bytes" (cecFdAbi workCap) cecFdPost :=
  spec_of_linkedCert cecFdUnit cecFdNativeCert (by decide)
    cecFdImg_ok cecFdImg.hosts List.mem_cons_self (cecFd_callSpec workCap)

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `cec_fd_check_bytes`. -/
theorem cecFdArm64_spec (workCap : Nat := cecFdWorkCapDefault) :
    cecFdImg.image.Spec byteSem (cecFdDom workCap) "cec_fd_check_bytes"
      (cecFdAbi workCap) cecFdPost :=
  cecFdRealArm64.lift List.mem_cons_self (cecFd_callSpec workCap)

/-- Consistency: no contract of `cec_fd_check_bytes` is vacuous on admitted inputs. -/
theorem cecFdArm64_consistent (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ¬ QbeCallSpec cecFdUnit "cec_fd_check_bytes" (cecFdAbi workCap) (cecFdDom workCap)
        (fun _ _ => False) :=
  cecFdRealArm64.consistent (P := cecFdProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free AArch64 `byteSem` run satisfying
`cecFdPost`. -/
theorem cecFdArm64_exists_returns (workCap : Nat := cecFdWorkCapDefault)
    {ins : NativeInputs} (hdom : cecFdDom workCap ins = true) :
    ∃ obs, cecFdImg.image.Returns byteSem "cec_fd_check_bytes"
        (cecFdAbi workCap) ins obs ∧
      (cecFdProc workCap).Returns ins obs ∧ cecFdPost ins obs :=
  cecFdRealArm64.exists_returns (P := cecFdProc workCap) List.mem_cons_self hdom

end

end LeanQbe.T.Arm64.Examples.NativeCecFd
