/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Native.ByteSem
public import LeanQbe.T.Arm64.AsmV2.ImageCheck
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
import LeanQbe.T.MainCertSegApi
import LeanQbe.T.MainCertSegElab
import LeanQbe.T.Arm64.Native.Realize
import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
import LeanQbe.T.Native.RealizeCommonElab
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.MainHints
meta import LeanQbe.T.Arm64.Isa
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
meta import LeanQbe.T.Arm64.AsmV2.ImageCheckElab
meta import LeanQbe.T.Native.RealizeCommonElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# Closed AArch64 Realization of `NativeBvSolveProc` (`LeanQbe.T.Arm64.Examples.NativeBvSolve`)

Zero `hbuild` hypotheses, `0` x86-64 imports, `0` `NativeCec` imports, `<= std3`, slim public
import closure (all `KLinked` / `Kissat.Build.*` / `ImageCheckElab` imports are strictly private):
- `bvSolveImg`: kernel-validated `ImageLit` of `bvSolveNativeCert.code` (`483` functions,
  single-file chunk-aligned sharded `ImageCheck` directly over `Bitblast.Build.Arm64.KLinked`).
- `bvSolveRealArm64 : Realization byteSem bvSolveBufUnit`: closed host-free realization for
  `["bv_solve_bytes_buf"]`, checked for `abiClean` (`x18`/`d8-d15`/raw-data cleanliness) and
  guarded by `#assert_std3`.
- Closed `bvSolveArm64_spec`, `bvSolveArm64_consistent`, and `bvSolveArm64_exists_returns`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Arm64.Examples.NativeBvSolve

open LeanQbe.T LeanQbe.T.Native
open Kraken.AArch64
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Arm64.AsmV2.ImageCheck LeanQbe.T.Arm64.Native

open scoped LeanQbe.T in
linked_seg_cert! bvSolveBufWrapCert
  armTarget armLayout armLegalTarget armLabelClean bvSolveBufWrapMod (hints := live)
  (ext := [(("bv_solve_bytes", [i64, i64, i64, i64, i64], [i64]), 1712)])
  (maxBound := 2048) (chunkSize := 1)

private theorem h_bvSolveNative_fns :
    bvSolveBufUnit.mod.fns = KLinked.kbMod.fns ++ bvSolveBufWrapMod.fns :=
  rfl

private theorem h_bvSolveNative_link :
    checkLinkList armLayout []
      (KLinked.kbCert.chunks ++ bvSolveBufWrapCert.chunks) = true := by
  refine KLinked.checkLinkList_append_disj
    KLinked.kbCert.chunks bvSolveBufWrapCert.chunks
    KLinked.kbCert.linkCheck bvSolveBufWrapCert.linkCheck
    (by t_kernel_rfl) ?_ (by t_kernel_rfl)
  · rw [← KLinked.kbCert.fns_eq, ← bvSolveBufWrapCert.fns_eq]
    change ∀ s ∈ ([bvSolveBufFn] : List Fn).map Fn.name,
      s ∉ KLinked.kbMod.fns.map Fn.name
    exact KLinked.disj_singleton_of_not_contains (by t_kernel_rfl)

private noncomputable def bvSolveNativeCert :
    LinkedCert armTarget armLayout armLegalTarget armLabelClean
      bvSolveBufUnit.mod [] [] 0 2048 :=
  KLinked.kbCert.append bvSolveBufWrapCert h_bvSolveNative_fns h_bvSolveNative_link

meta section

open Lean Elab Command Meta
open LeanQbe.T.Native.RealizeCommonElab LeanQbe.T.AsmV2.ImageCheckElabCore

run_cmd do
  let ns ← getCurrNamespace
  let imgNm := ns ++ `bvSolveImg
  let shardNs := imgNm ++ `shards
  let dirTy := mkConst ``Kraken.AArch64.Directive
  let progTy := mkConst ``Kraken.AArch64.Program
  let (progE, plan) ← liftTermElabM do
    let progE ← elabChecked (← `(LeanQbe.T.LinkedCert.code bvSolveNativeCert)) progTy
    let plan ← planProgShards progE (some 54) defaultAutoShardDirThreshold
    return (progE, plan)
  let shards ← liftTermElabM <| emitProgShards shardNs dirTy progTy progE plan
  liftTermElabM do
    let uPf ← elabUncheckedTerm
      (← `(LeanQbe.T.Native.RealizeCommonElab.linkedCert_code_labelsUnique bvSolveNativeCert))
    emitArm64ShardedImageDirect imgNm shardNs shards.chunksListE shards.dsConsts
      #["bv_solve_bytes_buf"] uPf (mkConst shards.codeEqFlatNm)
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "abiClean" dirTy progTy progE
    ``LeanQbe.T.Arm64.Native.abiClean ``LeanQbe.T.Arm64.Native.abiClean_flatten shards
  discard <| liftTermElabM <| emitShardedBoolPred shardNs "noLitAddr" dirTy progTy progE
    ``LeanQbe.T.Arm64.Native.noLitAddrProg ``LeanQbe.T.Arm64.Native.noLitAddrProg_flatten shards

end

private theorem bvSolve_abiClean : abiClean bvSolveNativeCert.code = true :=
  bvSolveImg.shards.abiClean_prog

private theorem bvSolve_noLitAddr :
    ∀ base : Int64, base.toUInt64.toNat + bvSolveImg.image.text.size < 2 ^ 64 →
      noLitAddrProg (imageHostOf bvSolveImg.core base).prog = true := by
  intro base _
  exact noLitAddrProg_imageHostOf bvSolveImg.core bvSolveImg.shards.noLitAddr_prog base

private theorem bvSolveImg_ok : ImageOk bvSolveImg.image ["bv_solve_bytes_buf"] :=
  ImageOk.of_checkValidNat (checkImageCore_validNat bvSolveImg.core)

public theorem bvSolveRealArm64_lift :
    ∀ {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost},
      fn ∈ ["bv_solve_bytes_buf"] → QbeCallSpec bvSolveBufUnit fn abi dom post →
      bvSolveImg.image.Spec byteSem dom fn abi post :=
  (realizeLinked bvSolveBufUnit bvSolveNativeCert (by decide)
    bvSolveImg.image ["bv_solve_bytes_buf"] bvSolveImg_ok
    (imageHostOf bvSolveImg.core) bvSolveImg.hosts bvSolve_abiClean bvSolve_noLitAddr).lift

/-- Closed host-free AArch64 realization of `bvSolveBufUnit` (`0` build hypotheses, `abiClean`,
`@[expose]` for `runExec` discovery, slim public imports). -/
@[expose, native_realization] public noncomputable def bvSolveRealArm64 :
    Realization byteSem bvSolveBufUnit :=
  Realization.mk bvSolveImg.image ["bv_solve_bytes_buf"] bvSolveRealArm64_lift

#assert_std3 bvSolveRealArm64

/-- Closed host-free AArch64 `CodeImage.Spec` (`byteSem`) for `bv_solve_bytes_buf`. -/
public theorem bvSolveArm64_spec (workCap : Nat := 262144) :
    bvSolveImg.image.Spec byteSem (bvSolveBufDom workCap) "bv_solve_bytes_buf"
      (bvSolveBufAbi workCap) bvSolveBufPost :=
  bvSolveRealArm64.lift List.mem_cons_self (bvSolveBuf_callSpec workCap)

/-- Consistency: no contract of `bv_solve_bytes_buf` is vacuous on admitted inputs. -/
public theorem bvSolveArm64_consistent (workCap : Nat := 262144)
    {ins : NativeInputs} (hdom : bvSolveBufDom workCap ins = true) :
    ¬ QbeCallSpec bvSolveBufUnit "bv_solve_bytes_buf" (bvSolveBufAbi workCap)
        (bvSolveBufDom workCap) (fun _ _ => False) :=
  bvSolveRealArm64.consistent (P := bvSolveBufProc workCap) List.mem_cons_self hdom

/-- Totality: every admitted input has a host-free AArch64 `byteSem` run satisfying
`bvSolveBufPost`. -/
public theorem bvSolveArm64_exists_returns (workCap : Nat := 262144)
    {ins : NativeInputs} (hdom : bvSolveBufDom workCap ins = true) :
    ∃ obs, bvSolveImg.image.Returns byteSem "bv_solve_bytes_buf"
        (bvSolveBufAbi workCap) ins obs ∧
      (bvSolveBufProc workCap).Returns ins obs ∧ bvSolveBufPost ins obs :=
  bvSolveRealArm64.exists_returns (P := bvSolveBufProc workCap) List.mem_cons_self hdom

end LeanQbe.T.Arm64.Examples.NativeBvSolve
