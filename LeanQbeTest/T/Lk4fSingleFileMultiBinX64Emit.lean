/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLemmas
import LeanQbe.T.MainCertGen
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainLinkScc
import LeanQbe.T.LinkBudgetLfp
import LeanQbe.T.LinkLfp
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.InlinePlan
import LeanQbe.T.Spill
import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.RealizeRo
import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCec.Check0
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Check0
import LeanQbe.T.Amd64.Examples.NativeCecFd
import LeanQbe.T.Amd64.AriscaCert
import LeanQbe.T.Amd64.LratBytes
import LeanQbe.T.Amd64.Examples.NativeLratBytes
import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Native.CecProc
import LeanQbe.T.Examples.Native.CecFrontDoorProc
import LeanQbe.T.Examples.Native.AriscaCheck
import LeanQbe.T.Examples.Native.LratBytes
import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
import LeanQbe.T.Examples.Cec.Build.HybHelpers
import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
import LeanQbe.T.Examples.Cec.Build.Amd64.FrontDoor
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbeTest.T.Lk4fSingleFileCommon
import LeanQbeTest.T.Lk4fSingleFileRoSpec
import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
import LeanQbeTest.T.Lk4fSingleFileX64RtCert
import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
import LeanQbeTest.T.Lk4fSingleFileX64TcFlat
import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
import LeanQbeTest.T.Lk4fSingleFileX64AdCert
public import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.AsmV2.ImageCheckElabCore
meta import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
meta import LeanQbe.T.Amd64.Examples.NativeCecFd
meta import LeanQbe.T.Amd64.AriscaCert
meta import LeanQbe.T.Amd64.LratBytes
meta import LeanQbe.T.Amd64.Examples.NativeGrindLinarith
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.AbiClean
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.LratBytes
meta import LeanQbe.T.Examples.GrindCheckers.Linarith.Proc
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileRoSpec
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64Emit
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed Multi-Binary x86-64 Static Link (`1,514` fns, `6` Verified Native Binaries) on
`Amd64.Native.byteSemRoRel`

Strictly X64-isolated emitter/verifier (`checkEnvNoArm`, minimal `public` exports for
`Lk4fSingleFileUnivKissatX64SoundTest`, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, **ZERO edits
to `SingleFile/Kernel.lean` or `Lk4fSingleFileX64Emit.lean`**):

Extends `SF-4a`'s `1,398`-fn Kissat-only `RoCodeImage` into ONE closed **`1,514`-fn Multi-Binary
x86-64 `RoCodeImage`** statically linking `SingleFile` (`899` fns) + `lkSfNativeBinMod` (`16` fns,
`indBudget := 4096 B`) + ALL SIX verified static 3-`ByteArray` X64 `LinkedCert` binaries on `main`
that fit `indBudget := 4096 B` behind ONE `240`-byte `.data.rel.ro` dispatch table (`12`
relocations: `6` `.roPtr` + `6` `.fnPtr`, **ZERO recompilation** of any binary or SingleFile):

1. `bvSolveBufUnit` (`"bv_solve_bytes_buf"`, `483` fns, `≤ 2048 B`) — Bitblast + Kissat SAT/BV
2. `cecUnit` (`"cec_check_bytes"`, `+39` unique fns deduplicating `481` `kbCoreCert`, `2072 B`)
3. `cecFdUnit` (`"cec_fd_check_bytes"`, `+21` unique fns deduplicating `520` `kbCore ++ cecCore`,
   `≤ 4096 B`)
4. `ariscaUnit` (`"arisca_check_bytes"`, `+44` unique fns deduplicating `u64_mul128` via
   `HybHelpers.checkChunksExt_dropAt_of_chunks`, `784 B`)
5. `lratUnit` (`"lrat_check_bytes"`, `+8` unique fns, `≤ 2048 B`)
6. `orderUnit` (`"order_check_unsat_bytes"`, `+4` unique fns, `≤ 2048 B`)

(Audit note on excluded `main` binaries: `shippedAriscaWasmUnit` has guest bound `6288 B` and
`baHostPostCert` `maxBound = 32768 B > 4096 B = lkSfNbX64Ctx.indBudget`; `lfkUnit` /
`checkCoreExtUnit` define `bn_*` BigNum symbols already defined in `SingleFile/Runtime/MpzBridge`.)

Proves:
- Concrete deduplicated `599`-fn `multiSolverCert` (`maxBound = 4096 B ≤ lkSfNbX64Ctx.indBudget`).
- Pairwise uniqueness of ALL `1,514` symbols (`lkSfMultiBin_1514_namesNodup`, `0` collisions),
  full `abiClean` (`lkSfMultiAllX64Code_abiClean`), and full `noBareRelLabelProg`
  (`lkSfMultiAllX64Code_noBareRel`).
- Closed NX `RoCodeImage` assembly (`CodeImage.checkValid`, `nxValid`, `checkRoImgConformsAt`
  with `12` `.data.rel.ro` relocs, `LkSfMultiCodeAddrsNonNull ro` covering all `13` SingleFile
  callbacks + `"lk_sf_native_bin_cb"` + ALL `6` linked binary entry symbols — zero `_` discards!).
- All `6` per-binary `*_fnSpecRo_of_infixes` theorems (using `NativeBinAlignedSlabIndep`, ZERO
  `Qbe3WpAll` vacuity, paired with concrete non-vacuity witnesses for all 6 binaries!).
- Pass-1 `lkSfMultiBinX64_cb_fnSpecRo` (`≤ 8,192 B`) and Pass-2
  **`lkSfMultiBinX64_spec_byteSemRoRel`** (`≤ 32,768 B = maxNativeStack`) directly onto REAL
  `Amd64.Native.byteSemRoRel`!
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileMultiBinX64Emit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Amd64.AriscaCert
open LeanQbe.T.Amd64.LratBytes
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Native.CecProc
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Native.AriscaCheck
open LeanQbe.T.Examples.Native.LratBytes
open LeanQbe.T.Examples.GrindCheckers.Linarith
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.Src.Driver
open LeanQbe.T.Examples.Cec.Build.HybHelpers
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Src.Driver
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk4fSingleFileX64Emit

/-! ## 1. Arch-Isolation Guard & Zero-Collision `1,514`-Fn Symbol Uniqueness -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileMultiBinX64Emit"

private def bvSolvePlusCecMod : Module where
  fns := bvSolveBufUnit.mod.fns ++ cecCoreModule.fns
  externs := []
  exits := []

private def bvSolveCecFdPairMod : Module where
  fns := bvSolvePlusCecMod.fns ++ cecFrontDoorPairModule.fns
  externs := []
  exits := []

private def bvSolveCecFdMod : Module where
  fns := bvSolveCecFdPairMod.fns ++ cecFdWrapMod.fns
  externs := []
  exits := []

private def bvSolveCecFdAriscaMod : Module where
  fns := bvSolveCecFdMod.fns ++ ariscaDedupMod.fns
  externs := []
  exits := []

private def bvSolveCecFdAriscaLratMod : Module where
  fns := bvSolveCecFdAriscaMod.fns ++ lratBytesModule.fns
  externs := []
  exits := []

/-- Unified deduplicated `599`-fn multi-binary solver module (`bvSolve` `483` + `cecCore` `39` +
`cecFdPair` `20` + `cecFdWrap` `1` + `ariscaDedup` `44` + `lrat` `8` + `order` `4`), `0` externs,
`0` exits! -/
private def multiSolverMod : Module where
  fns := bvSolveCecFdAriscaLratMod.fns ++ ordC0_module.fns
  externs := []
  exits := []

private theorem lkSfRtLiveMod_fns_flat_mb :
    lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq

private theorem lkSfAccHookMod_fns_flat_mb :
    lkSfAccHookMod.fns = lkSfAccX64AllFlat.map TFlatFn.toFn :=
  lkSfAccX64MatMod_fns_eq.symm.trans lkSfAccX64MatMod_fns_flat_eq

private theorem lkSfSyncMod_fns_flat_mb :
    lkSfSyncMod.fns = lkSfSyncX64PlainAllFlat.map TFlatFn.toFn :=
  lkSfSyncX64PlainMatMod_fns_eq.symm.trans lkSfSyncX64PlainMatMod_fns_flat_eq

private theorem lkSfIndLayerMod_fns_flat_mb :
    lkSfIndLayerMod.fns = lkSfIndX64AllFlat.map TFlatFn.toFn :=
  lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq

private theorem lkSfAdLayerMod_fns_flat_mb :
    lkSfAdLayerMod.fns = lkSfAdX64AllFlat.map TFlatFn.toFn :=
  lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq

private noncomputable def all1514NamesFlat : List String :=
  lkSfRtX64AllFlat.map TFlatFn.name ++
  lkSfAccX64AllFlat.map TFlatFn.name ++
  lkSfTcEngine_fns.map Fn.name ++
  lkSfIndX64AllFlat.map TFlatFn.name ++
  lkSfAdX64AllFlat.map TFlatFn.name ++
  lkSfNativeBin_fns.map Fn.name ++
  NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst ++
  cecCoreModule.fns.map Fn.name ++
  cecFrontDoorPairModule.fns.map Fn.name ++
  cecFdWrapMod.fns.map Fn.name ++
  ariscaDedupFns.map Fn.name ++
  lratBytesModule.fns.map Fn.name ++
  ordC0_module.fns.map Fn.name

private def all1514NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfRtLive_fns.map Fn.name ++
     lkSfAccHook_fns.map Fn.name ++
     lkSfTcEngine_fns.map Fn.name ++
     lkSfIndLayer_fns.map Fn.name ++
     lkSfAdLayer_fns.map Fn.name ++
     lkSfNativeBin_fns.map Fn.name ++
     KEmitData.fns.map Fn.name ++
     ["bv_solve_bytes_buf"] ++
     cecCoreModule.fns.map Fn.name ++
     cecFrontDoorPairModule.fns.map Fn.name ++
     cecFdWrapMod.fns.map Fn.name ++
     ariscaDedupFns.map Fn.name ++
     lratBytesModule.fns.map Fn.name ++
     ordC0_module.fns.map Fn.name)

private theorem all1514NamesFlat_nodup : all1514NamesFlat.Nodup :=
  nodup_of_left_inv (fun s => all1514NamesBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem all1514Names_eq_flat :
    (lkSfFullMod.fns.map Fn.name ++ lkSfNativeBinMod.fns.map Fn.name ++
      multiSolverMod.fns.map Fn.name) = all1514NamesFlat := by
  dsimp only [lkSfFullMod, lkSfNativeBinMod, multiSolverMod, bvSolveCecFdAriscaLratMod,
    bvSolveCecFdAriscaMod, bvSolveCecFdMod, bvSolveCecFdPairMod, bvSolvePlusCecMod,
    ariscaDedupMod, all1514NamesFlat]
  change (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfIndLayerMod.fns ++ lkSfAdLayerMod.fns).map Fn.name ++
    lkSfNativeBin_fns.map Fn.name ++
    ((((((bvSolveBufUnit.mod.fns ++ cecCoreModule.fns) ++ cecFrontDoorPairModule.fns) ++
      cecFdWrapMod.fns) ++ ariscaDedupFns) ++ lratBytesModule.fns) ++
      ordC0_module.fns).map Fn.name = _
  rw [lkSfRtLiveMod_fns_flat_mb, lkSfAccHookMod_fns_flat_mb,
      lkSfIndLayerMod_fns_flat_mb, lkSfAdLayerMod_fns_flat_mb]
  simp only [List.map_append, List.map_map, List.append_assoc]
  rw [← NativeBvSolve.bvSolveNativeCert.bounds_names]
  rfl

/-- All `1,514` statically-linked symbols (`899` SingleFile + `16` NativeBinCb + `599` deduplicated
6-binary solvers) are pairwise distinct (`0` collisions!). -/
theorem lkSfMultiBin_1514_namesNodup :
    (lkSfFullMod.fns.map Fn.name ++ lkSfNativeBinMod.fns.map Fn.name ++
      multiSolverMod.fns.map Fn.name).Nodup := by
  rw [all1514Names_eq_flat]
  exact all1514NamesFlat_nodup

/-- Explicit zero-symbol-collision theorem: all `599` solver functions share ZERO symbols with
`lkSfFullMod` (`899` fns) or `lkSfNativeBinMod` (`16` fns). -/
theorem multiSolver_disjoint_lkSfAndNb :
    ∀ s ∈ multiSolverMod.fns.map Fn.name,
      s ∉ lkSfFullMod.fns.map Fn.name ∧ s ∉ lkSfNativeBinMod.fns.map Fn.name := by
  have hdisj := (List.nodup_append.mp lkSfMultiBin_1514_namesNodup).2.2
  intro s hs
  exact ⟨fun hsf => hdisj s (List.mem_append_left _ hsf) s hs rfl,
         fun hnb => hdisj s (List.mem_append_right _ hnb) s hs rfl⟩

theorem lkSfMultiBin_total_fns :
    (lkSfFullMod.fns ++ lkSfNativeBinMod.fns ++ multiSolverMod.fns).length = 1514 := by
  have hlen : all1514NamesFlat.length = 1514 := by t_kernel_rfl
  have hmap := congrArg List.length all1514Names_eq_flat
  simp only [List.length_append, List.length_map] at hmap ⊢
  omega

theorem multiSolverMod_fns_length : multiSolverMod.fns.length = 599 := by
  have h1 := lkSfMultiBin_total_fns
  have hsf : lkSfFullMod.fns.length = 899 := by
    dsimp only [lkSfFullMod]
    change (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfIndLayerMod.fns ++ lkSfAdLayerMod.fns).length = 899
    rw [lkSfRtLiveMod_fns_flat_mb, lkSfAccHookMod_fns_flat_mb,
      lkSfIndLayerMod_fns_flat_mb, lkSfAdLayerMod_fns_flat_mb]
    simp only [List.length_append, List.length_map]
    t_kernel_rfl
  have hnb : lkSfNativeBinMod.fns.length = 16 := rfl
  simp only [List.length_append] at h1
  omega

private theorem solverNames_nodup : (multiSolverMod.fns.map Fn.name).Nodup :=
  (List.nodup_append.mp lkSfMultiBin_1514_namesNodup).2.1

/-! ## 2. Concrete Deduplicated `599`-Fn Multi-Binary `LinkedCert` (`maxBound = 4096 B`) -/

private noncomputable def ariscaDedupChunks :
    List (CompiledChunk x64Target x64LegalTarget [] 0) :=
  ariscaX64Cert.chunks.take 3 ++ ariscaX64Cert.chunks.drop 4

private def ariscaDedupExt0 : List (SigEntry × Nat) :=
  [(("u64_mul128", [i64, i64], [i64, i64]), 0)]

private theorem ariscaDedup_fns_eq : ariscaDedupMod.fns = chunksFns ariscaDedupChunks := by
  dsimp only [ariscaDedupMod, ariscaDedupChunks]
  rw [take_drop_chunksFns_eq (k := 3) (by t_kernel_rfl), ← ariscaX64Cert.fns_eq]
  exact arisca_filter_u64_mul128

private theorem ariscaDedup_link :
    checkLinkList x64Layout ariscaDedupExt0 ariscaDedupChunks = true := by
  apply checkLinkList_of_checkChunksExt _ (by t_kernel_rfl)
  exact checkChunksExt_dropAt_of_chunks ariscaX64Cert.chunks 3 (by decide)
    (checkLinkList_parts ariscaX64Cert.linkCheck).1
    (List.nodup_append.mp (checkLinkList_parts ariscaX64Cert.linkCheck).2.2.2.1).1
    ariscaDedupExt0 (by t_kernel_rfl)

/-- **Zero-recompilation deduplicated `44`-fn ARiSCA `LinkedCert`** (drops singleton `u64_mul128`
chunk #3 via `HybHelpers.checkChunksExt_dropAt_of_chunks`, resolving `u64_mul128` at bound `0`
from `kbCoreCert`, `maxBound = 2048 B`). -/
private noncomputable def ariscaDedupCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ariscaDedupMod ariscaDedupExt0 [] 0 2048 where
  chunks := ariscaDedupChunks
  linkCheck := ariscaDedup_link
  fns_eq := ariscaDedup_fns_eq
  supportsAll := fun f hf => ariscaX64Cert.supportsAll f (List.mem_filter.mp hf).1
  maxBound_le := chunksMaxBound_dropAt_le ariscaX64Cert.chunks 3 ariscaX64Cert.maxBound_le

private theorem x64ProgSmall_of_lt_mb (p : Kraken.X64.Program)
    (h : (p.map x64DirSize).sum < 2 ^ 64) :
    x64Layout.progSmall (p ++ ([] : List Sym).map x64Target.frame.label) = true := by
  rw [List.map_nil, List.append_nil]; exact decide_eq_true h

private theorem kEntry_code_lt_58 :
    ((chunksCode KEntry.kEntryLC.chunks).map x64DirSize).sum < 2 ^ 58 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem bvSolveWrap_code_lt_58 :
    ((chunksCode NativeBvSolve.bvSolveBufWrapCert.chunks).map x64DirSize).sum < 2 ^ 58 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem cecCoreLC_code_lt_60 :
    ((chunksCode Core.cecCoreLC.chunks).map x64DirSize).sum < 2 ^ 60 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem cecFdLC_code_lt_60 :
    ((chunksCode FrontDoor.cecFdLC.chunks).map x64DirSize).sum < 2 ^ 60 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem cecFdWrap_code_lt_58 :
    ((chunksCode NativeCecFd.cecFdWrapCert.chunks).map x64DirSize).sum < 2 ^ 58 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem ariscaDedup_code_lt_60 :
    ((chunksCode ariscaDedupCert.chunks).map x64DirSize).sum < 2 ^ 60 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem lrat_code_lt_58 :
    ((chunksCode lratCert.chunks).map x64DirSize).sum < 2 ^ 58 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem order_code_lt_58 :
    ((chunksCode NativeGrindLinarith.orderCert.chunks).map x64DirSize).sum < 2 ^ 58 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem bvSolve_code_sum_lt :
    ((chunksCode NativeBvSolve.bvSolveNativeCert.chunks).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 59 := by
  change ((chunksCode ((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
    NativeBvSolve.bvSolveBufWrapCert.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append,
    List.map_append, List.map_append, List.sum_append, List.sum_append]
  have h1 := KLinked.kbCore_code_lt
  have h2 := kEntry_code_lt_58
  have h3 := bvSolveWrap_code_lt_58
  omega

private theorem solver_prefix_nodups :
    ((bvSolveBufUnit.mod.fns ++ cecCoreModule.fns).map Fn.name).Nodup ∧
    ((bvSolvePlusCecMod.fns ++ cecFrontDoorPairModule.fns).map Fn.name).Nodup ∧
    ((bvSolveCecFdPairMod.fns ++ cecFdWrapMod.fns).map Fn.name).Nodup ∧
    ((bvSolveCecFdMod.fns ++ ariscaDedupMod.fns).map Fn.name).Nodup ∧
    ((bvSolveCecFdAriscaMod.fns ++ lratBytesModule.fns).map Fn.name).Nodup ∧
    ((bvSolveCecFdAriscaLratMod.fns ++ ordC0_module.fns).map Fn.name).Nodup := by
  have h6 : (bvSolveCecFdAriscaLratMod.fns.map Fn.name ++
      ordC0_module.fns.map Fn.name).Nodup := by
    have h := solverNames_nodup
    dsimp only [multiSolverMod] at h; rwa [List.map_append] at h
  have h5 : (bvSolveCecFdAriscaMod.fns.map Fn.name ++
      lratBytesModule.fns.map Fn.name).Nodup := by
    have h := (List.nodup_append.mp h6).1
    dsimp only [bvSolveCecFdAriscaLratMod] at h; rwa [List.map_append] at h
  have h4 : (bvSolveCecFdMod.fns.map Fn.name ++
      ariscaDedupMod.fns.map Fn.name).Nodup := by
    have h := (List.nodup_append.mp h5).1
    dsimp only [bvSolveCecFdAriscaMod] at h; rwa [List.map_append] at h
  have h3 : (bvSolveCecFdPairMod.fns.map Fn.name ++
      cecFdWrapMod.fns.map Fn.name).Nodup := by
    have h := (List.nodup_append.mp h4).1
    dsimp only [bvSolveCecFdMod] at h; rwa [List.map_append] at h
  have h2 : (bvSolvePlusCecMod.fns.map Fn.name ++
      cecFrontDoorPairModule.fns.map Fn.name).Nodup := by
    have h := (List.nodup_append.mp h3).1
    dsimp only [bvSolveCecFdPairMod] at h; rwa [List.map_append] at h
  have h1 : (bvSolveBufUnit.mod.fns.map Fn.name ++
      cecCoreModule.fns.map Fn.name).Nodup := by
    have h := (List.nodup_append.mp h2).1
    dsimp only [bvSolvePlusCecMod] at h; rwa [List.map_append] at h
  simp only [List.map_append]
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem h_bvSolvePlusCec_link :
    checkLinkList x64Layout []
      (NativeBvSolve.bvSolveNativeCert.chunks ++ Core.cecCoreLC.chunks) = true := by
  refine KLinked.checkLinkList_append_disj
    NativeBvSolve.bvSolveNativeCert.chunks Core.cecCoreLC.chunks
    NativeBvSolve.bvSolveNativeCert.linkCheck Core.cecCoreLC.linkCheck
    (by t_kernel_rfl) ?_ ?_
  · rw [← NativeBvSolve.bvSolveNativeCert.fns_eq, ← Core.cecCoreLC.fns_eq]
    have hnd := solver_prefix_nodups.1; rw [List.map_append] at hnd
    exact disj_of_append_nodup_multi hnd
  · refine x64ProgSmall_of_lt_mb _ ?_
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
    have h1 := bvSolve_code_sum_lt; have h2 := cecCoreLC_code_lt_60; omega

private noncomputable def bvSolvePlusCecCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolvePlusCecMod [] [] 0 4096 :=
  NativeBvSolve.bvSolveNativeCert.append Core.cecCoreLC rfl h_bvSolvePlusCec_link

private theorem bvSolvePlusCec_code_lt :
    ((chunksCode bvSolvePlusCecCert.chunks).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 59 + 2 ^ 60 := by
  change ((chunksCode (NativeBvSolve.bvSolveNativeCert.chunks ++
    Core.cecCoreLC.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
  have h1 := bvSolve_code_sum_lt; have h2 := cecCoreLC_code_lt_60; omega

private theorem h_bvSolveCecFdPair_link :
    checkLinkList x64Layout []
      (bvSolvePlusCecCert.chunks ++ FrontDoor.cecFdLC.chunks) = true := by
  refine KLinked.checkLinkList_append_disj
    bvSolvePlusCecCert.chunks FrontDoor.cecFdLC.chunks
    bvSolvePlusCecCert.linkCheck FrontDoor.cecFdLC.linkCheck
    (by t_kernel_rfl) ?_ ?_
  · rw [← bvSolvePlusCecCert.fns_eq, ← FrontDoor.cecFdLC.fns_eq]
    have hnd := solver_prefix_nodups.2.1; rw [List.map_append] at hnd
    exact disj_of_append_nodup_multi hnd
  · refine x64ProgSmall_of_lt_mb _ ?_
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
    have h1 := bvSolvePlusCec_code_lt; have h2 := cecFdLC_code_lt_60; omega

private noncomputable def bvSolveCecFdPairCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolveCecFdPairMod [] [] 0 4096 :=
  bvSolvePlusCecCert.append FrontDoor.cecFdLC rfl h_bvSolveCecFdPair_link

private theorem bvSolveCecFdPair_code_lt :
    ((chunksCode bvSolveCecFdPairCert.chunks).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 59 + 2 ^ 61 := by
  change ((chunksCode (bvSolvePlusCecCert.chunks ++
    FrontDoor.cecFdLC.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
  have h1 := bvSolvePlusCec_code_lt; have h2 := cecFdLC_code_lt_60; omega

private theorem h_bvSolveCecFd_link :
    checkLinkList x64Layout []
      (bvSolveCecFdPairCert.chunks ++ NativeCecFd.cecFdWrapCert.chunks) = true := by
  refine KLinked.checkLinkList_append_disj
    bvSolveCecFdPairCert.chunks NativeCecFd.cecFdWrapCert.chunks
    bvSolveCecFdPairCert.linkCheck NativeCecFd.cecFdWrapCert.linkCheck
    (by t_kernel_rfl) ?_ ?_
  · rw [← bvSolveCecFdPairCert.fns_eq, ← NativeCecFd.cecFdWrapCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.1; rw [List.map_append] at hnd
    exact disj_of_append_nodup_multi hnd
  · refine x64ProgSmall_of_lt_mb _ ?_
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
    have h1 := bvSolveCecFdPair_code_lt; have h2 := cecFdWrap_code_lt_58; omega

private noncomputable def bvSolveCecFdCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolveCecFdMod [] [] 0 4096 :=
  bvSolveCecFdPairCert.append NativeCecFd.cecFdWrapCert rfl h_bvSolveCecFd_link

private theorem bvSolveCecFd_code_lt :
    ((chunksCode bvSolveCecFdCert.chunks).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 59 + 2 ^ 61 + 2 ^ 58 := by
  change ((chunksCode (bvSolveCecFdPairCert.chunks ++
    NativeCecFd.cecFdWrapCert.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
  have h1 := bvSolveCecFdPair_code_lt; have h2 := cecFdWrap_code_lt_58; omega

private theorem h_bvSolveCecFdArisca_link :
    checkLinkList x64Layout []
      (bvSolveCecFdCert.chunks ++ ariscaDedupCert.chunks) = true := by
  have hndAr : ((chunksFns ariscaDedupCert.chunks).map Fn.name).Nodup := by
    rw [← ariscaDedupCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.2.1; rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.1
  have hchkAr : checkChunksExt (chunksNextExt [] bvSolveCecFdCert.chunks)
      ariscaDedupCert.chunks = true :=
    checkChunksExt_mono_of_all (checkLinkList_parts ariscaDedupCert.linkCheck).1
      (by decide) hndAr
      (fun nm hnm hmem => by
        rw [← ariscaDedupCert.fns_eq] at hmem
        simp only [ariscaDedupExt0, List.map_cons, List.map_nil, List.mem_singleton] at hnm
        subst hnm
        obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hmem
        have hne := (List.mem_filter.mp hf).2; rw [hfeq] at hne; cases hne)
      (by t_kernel_rfl)
  refine KLinked.checkLinkList_append_disj
    bvSolveCecFdCert.chunks ariscaDedupCert.chunks
    bvSolveCecFdCert.linkCheck ariscaDedupCert.linkCheck hchkAr ?_ ?_
  · rw [← bvSolveCecFdCert.fns_eq, ← ariscaDedupCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.2.1; rw [List.map_append] at hnd
    exact disj_of_append_nodup_multi hnd
  · refine x64ProgSmall_of_lt_mb _ ?_
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
    have h1 := bvSolveCecFd_code_lt; have h2 := ariscaDedup_code_lt_60; omega

private noncomputable def bvSolveCecFdAriscaCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolveCecFdAriscaMod [] [] 0 4096 :=
  bvSolveCecFdCert.append ariscaDedupCert rfl h_bvSolveCecFdArisca_link

private theorem bvSolveCecFdArisca_code_lt :
    ((chunksCode bvSolveCecFdAriscaCert.chunks).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 59 + 2 ^ 61 + 2 ^ 58 + 2 ^ 60 := by
  change ((chunksCode (bvSolveCecFdCert.chunks ++
    ariscaDedupCert.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
  have h1 := bvSolveCecFd_code_lt; have h2 := ariscaDedup_code_lt_60; omega

private theorem h_bvSolveCecFdAriscaLrat_link :
    checkLinkList x64Layout []
      (bvSolveCecFdAriscaCert.chunks ++ lratCert.chunks) = true := by
  have hndLr : ((chunksFns lratCert.chunks).map Fn.name).Nodup := by
    rw [← lratCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.2.2.1; rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.1
  have hchkLr : checkChunksExt (chunksNextExt [] bvSolveCecFdAriscaCert.chunks)
      lratCert.chunks = true :=
    checkChunksExt_mono (checkLinkList_parts lratCert.linkCheck).1 List.nodup_nil hndLr
      (fun _ h => nomatch h) (fun _ _ h => by simp [lookupBound] at h)
  refine KLinked.checkLinkList_append_disj
    bvSolveCecFdAriscaCert.chunks lratCert.chunks
    bvSolveCecFdAriscaCert.linkCheck lratCert.linkCheck hchkLr ?_ ?_
  · rw [← bvSolveCecFdAriscaCert.fns_eq, ← lratCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.2.2.1; rw [List.map_append] at hnd
    exact disj_of_append_nodup_multi hnd
  · refine x64ProgSmall_of_lt_mb _ ?_
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
    have h1 := bvSolveCecFdArisca_code_lt; have h2 := lrat_code_lt_58; omega

private noncomputable def bvSolveCecFdAriscaLratCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolveCecFdAriscaLratMod [] [] 0 4096 :=
  bvSolveCecFdAriscaCert.append lratCert rfl h_bvSolveCecFdAriscaLrat_link

private theorem bvSolveCecFdAriscaLrat_code_lt :
    ((chunksCode bvSolveCecFdAriscaLratCert.chunks).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 59 + 2 ^ 61 + 2 ^ 59 + 2 ^ 60 := by
  change ((chunksCode (bvSolveCecFdAriscaCert.chunks ++
    lratCert.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
  have h1 := bvSolveCecFdArisca_code_lt; have h2 := lrat_code_lt_58; omega

private theorem h_multiSolver_link :
    checkLinkList x64Layout []
      (bvSolveCecFdAriscaLratCert.chunks ++ NativeGrindLinarith.orderCert.chunks) = true := by
  have hndOrd : ((chunksFns NativeGrindLinarith.orderCert.chunks).map Fn.name).Nodup := by
    rw [← NativeGrindLinarith.orderCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.2.2.2; rw [List.map_append] at hnd
    exact (List.nodup_append.mp hnd).2.1
  have hchkOrd : checkChunksExt (chunksNextExt [] bvSolveCecFdAriscaLratCert.chunks)
      NativeGrindLinarith.orderCert.chunks = true :=
    checkChunksExt_mono (checkLinkList_parts NativeGrindLinarith.orderCert.linkCheck).1
      List.nodup_nil hndOrd (fun _ h => nomatch h) (fun _ _ h => by simp [lookupBound] at h)
  refine KLinked.checkLinkList_append_disj
    bvSolveCecFdAriscaLratCert.chunks NativeGrindLinarith.orderCert.chunks
    bvSolveCecFdAriscaLratCert.linkCheck NativeGrindLinarith.orderCert.linkCheck hchkOrd ?_ ?_
  · rw [← bvSolveCecFdAriscaLratCert.fns_eq, ← NativeGrindLinarith.orderCert.fns_eq]
    have hnd := solver_prefix_nodups.2.2.2.2.2; rw [List.map_append] at hnd
    exact disj_of_append_nodup_multi hnd
  · refine x64ProgSmall_of_lt_mb _ ?_
    rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
    have h1 := bvSolveCecFdAriscaLrat_code_lt; have h2 := order_code_lt_58; omega

/-- **Closed Concrete `599`-Fn Deduplicated Multi-Binary `LinkedCert`** (`maxBound = 4096 B ≤
`lkSfNbX64Ctx.indBudget`, `0` externs, `0` exits, ZERO recompilation) linking ALL 6 verified
static 3-`ByteArray` binaries (`bv_solve_bytes_buf`, `cec_check_bytes`, `cec_fd_check_bytes`,
`arisca_check_bytes`, `lrat_check_bytes`, `order_check_unsat_bytes`)! -/
private noncomputable def multiSolverCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      multiSolverMod [] [] 0 4096 :=
  bvSolveCecFdAriscaLratCert.append NativeGrindLinarith.orderCert rfl h_multiSolver_link

theorem multiSolverCert_bound_le (nm : Sym) : multiSolverCert.bound nm ≤ 4096 :=
  multiSolverCert.bound_le_max nm

/-! ## 3. `DirectCertGen` Compilation of `lkSfNativeBinMod` (`16` fns, `indBudget := 4096 B`) -/

private local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkGen lkSfAdX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkTables (targetNoPostPair x64Target) := lkSfX64PostPairOkTables

private def lkSfNbX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 4096

private def lkSfNbX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 1536
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 7168
  else 7424

public def lkSfNbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfNativeBinExterns lkSfNbX64BoundOf)

private def lkSfNbX64Hints : List lkSfAdX64Isa.Hints :=
  by_elab
    let hs := lkSfNativeBin_fns.map fun f => Spill.hints lkSfAdX64Isa f []
    return Lean.toExpr hs

private def lkSfNbX64Raw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux lkSfNbX64Ctx lkSfAdX64Isa lkSfAdX64Isa.frame.raBytes
        lkSfNbX64Ext0 [] 0 lkSfNativeBin_fns lkSfNbX64Hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "lkSfNbX64Raw compile failed: {e}"

private def lkSfNbX64Code : List Kraken.X64.Directive := lkSfNbX64Raw.1
private def lkSfNbX64Bounds : List (Sym × Nat) := lkSfNbX64Raw.2

private theorem lkSfNbX64_direct_eq :
    compileModuleGenDirectAux lkSfNbX64Ctx lkSfAdX64Targ.toIsa lkSfAdX64Targ.frame.raBytes
      lkSfNbX64Ext0 [] 0 lkSfNativeBinMod.fns lkSfNbX64Hints =
      .ok (lkSfNbX64Code, lkSfNbX64Bounds) := by
  t_kernel_rfl

private theorem lkSfNbX64_bounds_le_8192 :
    ∀ p ∈ lkSfNbX64Bounds, p.2 ≤ 8192 := by
  have hchk : lkSfNbX64Bounds.all (fun p => Nat.ble p.2 8192) = true := by t_kernel_rfl
  intro p hp
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)

private def lkSfNbX64Cert :
    DirectCertGen lkSfAdX64Targ lkSfNbX64Ctx lkSfNativeBinMod lkSfNbX64Ext0 [] 0 8192 :=
  DirectCertGen.ofSingle lkSfNbX64Hints lkSfNbX64Code lkSfNbX64Bounds
    lkSfNbX64_direct_eq lkSfNbX64_bounds_le_8192

theorem lkSfMultiNbX64_cb_bound_le_pass1 :
    lkSfNbX64Cert.bound "lk_sf_native_bin_cb" ≤ 8192 ∧
    lkSfNbX64Cert.bound "lk_sf_native_bin_cb" ≤ 10240 :=
  ⟨lkSfNbX64Cert.bound_le_max _, Nat.le_trans (lkSfNbX64Cert.bound_le_max _) (by omega)⟩

private theorem lkSfNbX64_abiClean : abiClean lkSfNbX64Code = true := by t_kernel_rfl
private theorem lkSfNbX64_noBareRel : noBareRelLabelProg lkSfNbX64Code = true := by t_kernel_rfl

private meta def mkNbExtSrcPairs (l1 l1b l2 l3a : List String)
    (ext : List (SigEntry × Nat)) : List (Nat × Nat) :=
  let a1 := l1.toArray; let a1b := l1b.toArray; let a2 := l2.toArray; let a3a := l3a.toArray
  ext.map fun p =>
    let nm := p.1.1
    match a1.findIdx? (· == nm) with
    | some i => (0, i)
    | none => match a1b.findIdx? (· == nm) with
      | some i => (1, i)
      | none => match a2.findIdx? (· == nm) with
        | some i => (2, i)
        | none => match a3a.findIdx? (· == nm) with
          | some i => (3, i)
          | none => (4, 0)

private def lkSfNbExtSrcX64 : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkNbExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name)
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)
    (lkSfSyncMod.fns.map Fn.name) lkSfNbX64Ext0)

private def lkSfNbExtAndFnsBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfNbX64Ext0.map fun p => p.1.1) ++ lkSfNativeBin_fns.map Fn.name)

private theorem lkSfNbExtAndFns_nodup :
    ((lkSfNbX64Ext0.map fun p => p.1.1) ++ lkSfNativeBin_fns.map Fn.name).Nodup :=
  nodup_of_left_inv (fun s => lkSfNbExtAndFnsBstX64.lookup s) _ 0 (by t_kernel_rfl)

private theorem sfFlatAt?_mem_mb : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    sfFlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (sfFlatAt?_mem_mb h)

private theorem checkSfZip_mem_mb {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, checkSfZip f xs ys = true → ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, y0 :: _, h, x, hx => by
    dsimp only [checkSfZip] at h
    obtain ⟨h0, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y0, h0⟩
    · exact checkSfZip_mem_mb hr x hx'

private theorem checkSfFlatEntry_sound_mb {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : checkSfFlatEntry tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [checkSfFlatEntry] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  cases hget : sfFlatAt? tfs idx with
  | none => rw [hget] at hsig; cases hsig
  | some tf =>
    rw [hget] at hsig
    have hsigEq : (tf.name, tf.as, tf.rs) = p.1 := SigEntry.beq_iff_eq.mp hsig
    rcases p with ⟨⟨nm, as, bs⟩, bp⟩; cases hsigEq
    have hleNat : bp ≤ 32768 := Nat.le_of_ble_eq_true hle
    refine ⟨⟨tf.toFn, hflat ▸ List.mem_map.mpr ⟨tf, sfFlatAt?_mem_mb hget, rfl⟩,
      rfl, rfl, rfl, Nat.le_of_ble_eq_true hge⟩, ?_⟩
    change bp + 8 ≤ 2 ^ 64; omega

private theorem lkSfNbX64_hExtMem :
    ∀ p ∈ lkSfNbX64Ext0,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2) ∨
       (∃ f ∈ lkSfTcX64PlainBudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 7168 ≤ p.2) ∨
       (∃ f ∈ lkSfSyncMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 7424 ≤ p.2)) ∧
      p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (fun p (w : Nat × Nat) =>
      match w.1 with
      | 0 => checkSfFlatEntry lkSfRtX64AllFlat 1280 p w.2
      | 1 => checkSfFlatEntry lkSfAccX64AllFlat 1536 p w.2
      | 2 => checkSfFlatEntry lkSfTcX64FlatFns 7168 p w.2
      | _ => checkSfFlatEntry lkSfSyncX64PlainAllFlat 7424 p w.2)
      lkSfNbX64Ext0 lkSfNbExtSrcX64 = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem_mb hchk p hp
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_mb lkSfRtLiveMod_fns_flat_mb hw
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_mb lkSfAccHookMod_fns_flat_mb hw
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_mb lkSfTcX64PlainBudgetMod_fns_flat_eq hw
    exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | _ + 3 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_mb lkSfSyncMod_fns_flat_mb hw
    exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

private theorem lkSfNbX64_hExtEq :
    ∀ p ∈ lkSfNbX64Ext0, ∀ q ∈ lkSfNbX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfNbExtAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup_multi hnd p hp q hq hnm)

public theorem lkSfNbX64_hExtDisj :
    ∀ p ∈ lkSfNbX64Ext0, p.1.1 ∉ lkSfNativeBinMod.fns.map Fn.name := by
  intro p hp hmem
  exact (List.nodup_append.mp lkSfNbExtAndFns_nodup).2.2 p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp) p.1.1 hmem rfl

/-! ## 4. Full `1,514`-Fn `abiClean` & `noBareRelLabelProg` Over All 6 Linked Binaries -/

private theorem clean4_mb {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 : Kraken.X64.Program}
    {rest : List Kraken.X64.Program} (h0 : p d0 = true) (h1 : p d1 = true)
    (h2 : p d2 = true) (h3 : p d3 = true) (hr : p rest.flatten = true) :
    p (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, happ, h0, h1, h2, h3, hr]; rfl

private theorem clean2_mb {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 : Kraken.X64.Program}
    (hnil : p [] = true) (h0 : p d0 = true) (h1 : p d1 = true) :
    p [d0, d1].flatten = true := by
  simp only [List.flatten_cons, List.flatten_nil, happ, h0, h1, hnil]; rfl

private theorem bvSolve_abiClean_mb : abiClean NativeBvSolve.bvSolveNativeCert.code = true := by
  rw [NativeBvSolve.bvSolveCode_eq_flatten]
  open NativeCec in
  exact clean4_mb abiClean_append abiClean_ds0 abiClean_ds1 abiClean_ds2 abiClean_ds3
    (clean4_mb abiClean_append abiClean_ds4 abiClean_ds5 abiClean_ds6 abiClean_ds7
    (clean4_mb abiClean_append abiClean_ds8 abiClean_ds9 abiClean_ds10 abiClean_ds11
    (clean4_mb abiClean_append abiClean_ds12 abiClean_ds13 abiClean_ds14 abiClean_ds15
    (clean4_mb abiClean_append abiClean_ds16 abiClean_ds17 abiClean_ds18 abiClean_ds19
    (clean4_mb abiClean_append abiClean_ds20 abiClean_ds21 abiClean_ds22 abiClean_ds23
    (clean4_mb abiClean_append abiClean_ds24 abiClean_ds25 abiClean_ds26 abiClean_ds27
    (clean4_mb abiClean_append abiClean_ds28 abiClean_ds29 abiClean_ds30 abiClean_ds31
    (clean4_mb abiClean_append abiClean_ds32 abiClean_ds33 abiClean_ds34 abiClean_ds35
    (clean4_mb abiClean_append abiClean_ds36 abiClean_ds37 abiClean_ds38 abiClean_ds39
    (clean4_mb abiClean_append abiClean_ds40 abiClean_ds41 abiClean_ds42 abiClean_ds43
    (clean4_mb abiClean_append abiClean_ds44 abiClean_ds45 abiClean_ds46 abiClean_ds47
    (clean4_mb abiClean_append abiClean_ds48 abiClean_ds49 abiClean_ds50 abiClean_ds51
    (clean2_mb abiClean_append abiClean_nil
      NativeBvSolve.abiClean_ds52 NativeBvSolve.abiClean_ds53)))))))))))))

private theorem bvSolve_noBareRel_mb :
    noBareRelLabelProg NativeBvSolve.bvSolveNativeCert.code = true := by
  rw [NativeBvSolve.bvSolveCode_eq_flatten]
  open NativeCec in
  exact clean4_mb noBareRelLabelProg_append noBareRel_ds0 noBareRel_ds1 noBareRel_ds2 noBareRel_ds3
    (clean4_mb noBareRelLabelProg_append noBareRel_ds4 noBareRel_ds5 noBareRel_ds6 noBareRel_ds7
    (clean4_mb noBareRelLabelProg_append noBareRel_ds8 noBareRel_ds9 noBareRel_ds10 noBareRel_ds11
    (clean4_mb noBareRelLabelProg_append noBareRel_ds12 noBareRel_ds13 noBareRel_ds14 noBareRel_ds15
    (clean4_mb noBareRelLabelProg_append noBareRel_ds16 noBareRel_ds17 noBareRel_ds18 noBareRel_ds19
    (clean4_mb noBareRelLabelProg_append noBareRel_ds20 noBareRel_ds21 noBareRel_ds22 noBareRel_ds23
    (clean4_mb noBareRelLabelProg_append noBareRel_ds24 noBareRel_ds25 noBareRel_ds26 noBareRel_ds27
    (clean4_mb noBareRelLabelProg_append noBareRel_ds28 noBareRel_ds29 noBareRel_ds30 noBareRel_ds31
    (clean4_mb noBareRelLabelProg_append noBareRel_ds32 noBareRel_ds33 noBareRel_ds34 noBareRel_ds35
    (clean4_mb noBareRelLabelProg_append noBareRel_ds36 noBareRel_ds37 noBareRel_ds38 noBareRel_ds39
    (clean4_mb noBareRelLabelProg_append noBareRel_ds40 noBareRel_ds41 noBareRel_ds42 noBareRel_ds43
    (clean4_mb noBareRelLabelProg_append noBareRel_ds44 noBareRel_ds45 noBareRel_ds46 noBareRel_ds47
    (clean4_mb noBareRelLabelProg_append noBareRel_ds48 noBareRel_ds49 noBareRel_ds50 noBareRel_ds51
    (clean2_mb noBareRelLabelProg_append rfl
      NativeBvSolve.noBareRel_ds52 NativeBvSolve.noBareRel_ds53)))))))))))))

private theorem cecCoreLC_code_eq_ds52_53 :
    Core.cecCoreLC.code = NativeCec.ds52 ++ NativeCec.ds53 := by
  have hch : Core.cecCoreLC.chunks =
      Core.cert.chunks.take 20 ++ Core.cert.chunks.drop 20 := by
    change SegChunks.allChunks [Core.cert] = _
    simp only [SegChunks.allChunks, List.append_nil, List.take_append_drop]
  change chunksCode Core.cecCoreLC.chunks = _
  rw [hch, SegChunks.chunksCode_append]; rfl

private theorem cecCoreLC_abiClean_mb : abiClean Core.cecCoreLC.code = true := by
  rw [cecCoreLC_code_eq_ds52_53, abiClean_append, NativeCec.abiClean_ds52, NativeCec.abiClean_ds53]
  rfl

private theorem cecCoreLC_noBareRel_mb : noBareRelLabelProg Core.cecCoreLC.code = true := by
  rw [cecCoreLC_code_eq_ds52_53, noBareRelLabelProg_append,
    NativeCec.noBareRel_ds52, NativeCec.noBareRel_ds53]
  rfl

private theorem cecFdLC_abiClean_mb : abiClean FrontDoor.cecFdLC.code = true := by t_kernel_rfl
private theorem cecFdLC_noBareRel_mb : noBareRelLabelProg FrontDoor.cecFdLC.code = true := by
  t_kernel_rfl
private theorem cecFdWrap_abiClean_mb : abiClean NativeCecFd.cecFdWrapCert.code = true := by
  t_kernel_rfl
private theorem cecFdWrap_noBareRel_mb :
    noBareRelLabelProg NativeCecFd.cecFdWrapCert.code = true := by t_kernel_rfl

private abbrev X64P := Kraken.X64.Program
private noncomputable def arD0 : X64P := chunksCode (ariscaDedupChunks.take 8)
private noncomputable def arD1 : X64P := chunksCode ((ariscaDedupChunks.drop 8).take 8)
private noncomputable def arD2 : X64P := chunksCode ((ariscaDedupChunks.drop 16).take 8)
private noncomputable def arD3 : X64P := chunksCode ((ariscaDedupChunks.drop 24).take 8)
private noncomputable def arD4 : X64P := chunksCode ((ariscaDedupChunks.drop 32).take 8)
private noncomputable def arD5 : X64P := chunksCode (ariscaDedupChunks.drop 40)

private theorem ariscaDedup_code_split :
    ariscaDedupCert.code = arD0 ++ (arD1 ++ (arD2 ++ (arD3 ++ (arD4 ++ arD5)))) := by
  have hdrop : ∀ {α : Type _} (xs : List α) (a b : Nat), (xs.drop a).drop b = xs.drop (a + b) :=
    fun xs a b => List.drop_drop
  have hs : ariscaDedupChunks =
      ariscaDedupChunks.take 8 ++
      ((ariscaDedupChunks.drop 8).take 8 ++
      ((ariscaDedupChunks.drop 16).take 8 ++
      ((ariscaDedupChunks.drop 24).take 8 ++
      ((ariscaDedupChunks.drop 32).take 8 ++ ariscaDedupChunks.drop 40)))) := by
    have h4 : (ariscaDedupChunks.drop 32).take 8 ++ ariscaDedupChunks.drop 40 =
        ariscaDedupChunks.drop 32 := by
      rw [← show (ariscaDedupChunks.drop 32).drop 8 = ariscaDedupChunks.drop 40 from hdrop _ 32 8]
      exact List.take_append_drop 8 _
    have h3 : (ariscaDedupChunks.drop 24).take 8 ++ ariscaDedupChunks.drop 32 =
        ariscaDedupChunks.drop 24 := by
      rw [← show (ariscaDedupChunks.drop 24).drop 8 = ariscaDedupChunks.drop 32 from hdrop _ 24 8]
      exact List.take_append_drop 8 _
    have h2 : (ariscaDedupChunks.drop 16).take 8 ++ ariscaDedupChunks.drop 24 =
        ariscaDedupChunks.drop 16 := by
      rw [← show (ariscaDedupChunks.drop 16).drop 8 = ariscaDedupChunks.drop 24 from hdrop _ 16 8]
      exact List.take_append_drop 8 _
    have h1 : (ariscaDedupChunks.drop 8).take 8 ++ ariscaDedupChunks.drop 16 =
        ariscaDedupChunks.drop 8 := by
      rw [← show (ariscaDedupChunks.drop 8).drop 8 = ariscaDedupChunks.drop 16 from hdrop _ 8 8]
      exact List.take_append_drop 8 _
    rw [h4, h3, h2, h1, List.take_append_drop]
  change chunksCode ariscaDedupChunks = _
  rw [congrArg chunksCode hs]
  simp only [SegChunks.chunksCode_append, arD0, arD1, arD2, arD3, arD4, arD5]

private theorem abiClean_arD0 : abiClean arD0 = true := by t_kernel_rfl
private theorem abiClean_arD1 : abiClean arD1 = true := by t_kernel_rfl
private theorem abiClean_arD2 : abiClean arD2 = true := by t_kernel_rfl
private theorem abiClean_arD3 : abiClean arD3 = true := by t_kernel_rfl
private theorem abiClean_arD4 : abiClean arD4 = true := by t_kernel_rfl
private theorem abiClean_arD5 : abiClean arD5 = true := by t_kernel_rfl

private theorem noBareRel_arD0 : noBareRelLabelProg arD0 = true := by t_kernel_rfl
private theorem noBareRel_arD1 : noBareRelLabelProg arD1 = true := by t_kernel_rfl
private theorem noBareRel_arD2 : noBareRelLabelProg arD2 = true := by t_kernel_rfl
private theorem noBareRel_arD3 : noBareRelLabelProg arD3 = true := by t_kernel_rfl
private theorem noBareRel_arD4 : noBareRelLabelProg arD4 = true := by t_kernel_rfl
private theorem noBareRel_arD5 : noBareRelLabelProg arD5 = true := by t_kernel_rfl

private theorem ariscaDedup_abiClean_mb : abiClean ariscaDedupCert.code = true := by
  rw [ariscaDedup_code_split]
  simp only [abiClean_append, abiClean_arD0, abiClean_arD1, abiClean_arD2, abiClean_arD3,
    abiClean_arD4, abiClean_arD5, Bool.and_self]

private theorem ariscaDedup_noBareRel_mb : noBareRelLabelProg ariscaDedupCert.code = true := by
  rw [ariscaDedup_code_split]
  simp only [noBareRelLabelProg_append, noBareRel_arD0, noBareRel_arD1, noBareRel_arD2,
    noBareRel_arD3, noBareRel_arD4, noBareRel_arD5, Bool.and_self]

private theorem lrat_noBareRel_mb : noBareRelLabelProg lratCert.code = true := by t_kernel_rfl
private theorem order_noBareRel_mb :
    noBareRelLabelProg NativeGrindLinarith.orderCert.code = true := by t_kernel_rfl

theorem multiSolverCert_code_split :
    multiSolverCert.code =
      (((((NativeBvSolve.bvSolveNativeCert.code ++ Core.cecCoreLC.code) ++
          FrontDoor.cecFdLC.code) ++ NativeCecFd.cecFdWrapCert.code) ++
        ariscaDedupCert.code) ++ lratCert.code) ++ NativeGrindLinarith.orderCert.code := by
  change chunksCode ((((((NativeBvSolve.bvSolveNativeCert.chunks ++ Core.cecCoreLC.chunks) ++
    FrontDoor.cecFdLC.chunks) ++ NativeCecFd.cecFdWrapCert.chunks) ++
    ariscaDedupCert.chunks) ++ lratCert.chunks) ++ NativeGrindLinarith.orderCert.chunks) = _
  simp only [SegChunks.chunksCode_append]; rfl

theorem multiSolverCert_abiClean : abiClean multiSolverCert.code = true := by
  rw [multiSolverCert_code_split]
  simp only [abiClean_append, bvSolve_abiClean_mb, cecCoreLC_abiClean_mb, cecFdLC_abiClean_mb,
    cecFdWrap_abiClean_mb, ariscaDedup_abiClean_mb, NativeLratBytes.lrat_abiClean,
    NativeGrindLinarith.order_abiClean, Bool.and_self]

theorem multiSolverCert_noBareRel : noBareRelLabelProg multiSolverCert.code = true := by
  rw [multiSolverCert_code_split]
  simp only [noBareRelLabelProg_append, bvSolve_noBareRel_mb, cecCoreLC_noBareRel_mb,
    cecFdLC_noBareRel_mb, cecFdWrap_noBareRel_mb, ariscaDedup_noBareRel_mb,
    lrat_noBareRel_mb, order_noBareRel_mb, Bool.and_self]

private theorem abiClean_append_true_mb (a b : Kraken.X64.Program)
    (ha : abiClean a = true) (hb : abiClean b = true) : abiClean (a ++ b) = true := by
  rw [abiClean_append, ha, hb]; rfl

-- Chunked private `abiClean` proofs over all 5 SingleFile layers (`0` `public` decls).
run_cmd do
  let ns ← Lean.getCurrNamespace
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let abiC := Lean.mkConst ``Amd64.Native.abiClean
  let appC := Lean.mkConst ``abiClean_append_true_mb
  let nilC := Lean.mkConst ``Amd64.Native.abiClean_nil
  let addPrivThm (nm : Lean.Name) (ty val : Lean.Expr) : Lean.CoreM Lean.Name := do
    let pnm := Lean.mkPrivateName (← Lean.getEnv) nm
    Lean.addDecl (Lean.Declaration.thmDecl {
      name := pnm, levelParams := [], type := ty, value := val })
    pure pnm
  let addPrivEq (nm : Lean.Name) (lhs : Lean.Expr) : Lean.CoreM Lean.Name := do
    let ty := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy lhs trueE
    let pf := Lean.mkApp2 (Lean.mkConst ``Eq.refl [.one]) boolTy lhs
    addPrivThm nm ty pf
  let emitGroupLayer (planNs : Lean.Name) (isaC : Lean.Name) (pfx : String) (nG : Nat) :
      Lean.CoreM Unit := do
    let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst isaC)
    let mut gCodeEs : Array Lean.Expr := #[]
    let mut gPfNs : Array Lean.Name := #[]
    for gIdx in [:nG] do
      let gc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_code")
      let hNm ← addPrivEq (ns ++ Lean.Name.mkSimple s!"{pfx}_g{gIdx}_abiClean") (Lean.mkApp abiC gc)
      gCodeEs := gCodeEs.push gc
      gPfNs := gPfNs.push hNm
    let mut accCode := gCodeEs[nG - 1]!
    let mut accPf := Lean.mkConst gPfNs[nG - 1]!
    for revI in [1:nG] do
      let gIdx := nG - 1 - revI
      let gc := gCodeEs[gIdx]!
      let gPf := Lean.mkConst gPfNs[gIdx]!
      accPf := Lean.mkAppN appC #[gc, accCode, gPf, accPf]
      accCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy gc accCode
    let allCodeE := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"{pfx}AllCode")
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC allCodeE) trueE
    let _ ← addPrivThm (ns ++ Lean.Name.mkSimple s!"{pfx}AllCode_abiClean") allTy accPf
  let emitTcLayer : Lean.CoreM Unit := do
    let planNs := `LeanQbeTest.T.Lk4fSingleFileX64TcPlan
    let dirTy := Lean.mkApp (Lean.mkConst ``LeanQbe.T.Isa.Directive) (Lean.mkConst ``lkSfTcX64Isa)
    let nilDir := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
    let mut flatIdx : Nat := 0
    let mut ci : Nat := 0
    let mut chunkCodes : Array Lean.Expr := #[]
    let mut chunkPfs : Array Lean.Expr := #[]
    for (isAcyc, nLeaves) in lkSfTcX64PlanMeta do
      if isAcyc then
        let fi := flatIdx; flatIdx := flatIdx + 1
        let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_code")
        let hNm ← addPrivEq (ns ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_abiClean")
          (Lean.mkApp abiC fc)
        chunkCodes := chunkCodes.push fc; chunkPfs := chunkPfs.push (Lean.mkConst hNm)
      else
        let mut subCodes : Array Lean.Expr := #[]
        let mut subPfs : Array Lean.Expr := #[]
        for _ in [:nLeaves] do
          let fi := flatIdx; flatIdx := flatIdx + 1
          let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_code")
          let hNm ← addPrivEq (ns ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_abiClean")
            (Lean.mkApp abiC fc)
          subCodes := subCodes.push fc; subPfs := subPfs.push (Lean.mkConst hNm)
        let mut accCode := nilDir; let mut accPf := nilC
        for revI in [:subCodes.size] do
          let idx := subCodes.size - 1 - revI
          let fc := subCodes[idx]!; let fPf := subPfs[idx]!
          accPf := Lean.mkAppN appC #[fc, accCode, fPf, accPf]
          accCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy fc accCode
        let cc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_c{ci}_code")
        let cTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC cc) trueE
        let cNm ← addPrivThm (ns ++ Lean.Name.mkSimple s!"lkSfTcX64_c{ci}_abiClean") cTy accPf
        chunkCodes := chunkCodes.push cc; chunkPfs := chunkPfs.push (Lean.mkConst cNm)
      ci := ci + 1
    let mut allAcc := nilDir; let mut allPf := nilC
    for revI in [:chunkCodes.size] do
      let idx := chunkCodes.size - 1 - revI
      let cc := chunkCodes[idx]!; let cPf := chunkPfs[idx]!
      allPf := Lean.mkAppN appC #[cc, allAcc, cPf, allPf]
      allAcc := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy cc allAcc
    let allCodeE := Lean.mkConst (planNs ++ `lkSfTcX64AllCode)
    let allTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC allCodeE) trueE
    let _ ← addPrivThm (ns ++ `lkSfTcX64AllCode_abiClean) allTy allPf
  Lean.Elab.Command.liftCoreM do
    emitGroupLayer `LeanQbeTest.T.Lk4fSingleFileX64RtPlan ``lkSfRtX64Isa
      "lkSfRtX64" lkSfRtX64PlanGroups.length
    emitTcLayer
    emitGroupLayer `LeanQbeTest.T.Lk4fSingleFileX64AdPlan ``lkSfAdX64Isa
      "lkSfIndX64" lkSfIndX64PlanGroups.length
    emitGroupLayer `LeanQbeTest.T.Lk4fSingleFileX64AdPlan ``lkSfAdX64Isa
      "lkSfAdX64" lkSfAdX64PlanGroups.length

private theorem lkSfAccX64AllCode_abiClean : abiClean lkSfAccX64AllCode = true := by t_kernel_rfl

private theorem lkSfX64AllCode_abiClean : abiClean lkSfX64AllCode = true := by
  dsimp only [lkSfX64AllCode]
  simp only [abiClean_append, lkSfRtX64AllCode_abiClean, lkSfAccX64AllCode_abiClean,
    lkSfTcX64AllCode_abiClean, lkSfIndX64AllCode_abiClean, lkSfAdX64AllCode_abiClean,
    Bool.and_self]

/-- Complete `1,514`-fn x86-64 directive stream statically linking SingleFile (`899` fns) +
`lkSfNativeBinMod` (`16` fns) + `multiSolverCert` (`599` unique fns across all 6 binaries)! -/
private noncomputable def lkSfMultiAllX64Code : List x64Target.Directive :=
  lkSfX64AllCode ++ lkSfNbX64Code ++ multiSolverCert.code

theorem lkSfMultiAllX64Code_abiClean : abiClean lkSfMultiAllX64Code = true := by
  dsimp only [lkSfMultiAllX64Code]
  simp only [abiClean_append, lkSfX64AllCode_abiClean, lkSfNbX64_abiClean,
    multiSolverCert_abiClean, Bool.and_self]

theorem lkSfMultiAllX64Code_noBareRel : noBareRelLabelProg lkSfMultiAllX64Code = true := by
  dsimp only [lkSfMultiAllX64Code]
  simp only [noBareRelLabelProg_append, lkSfX64AllCode_noBareRel, lkSfNbX64_noBareRel,
    multiSolverCert_noBareRel, Bool.and_self]

/-! ## 5. Closed NX `RoCodeImage`, `CodeImage.checkValid`, `RoImgConformsAt`, & Non-Null Addrs -/

/-- Complete `38`-symbol export table (`31` `lkSfRoExports` + `"lk_sf_native_bin_cb"` + ALL `6`
linked binary entry symbols `multi6EntrySyms`). -/
public def lkSfMultiRoExports : List Sym :=
  lkSfRoExports ++ ["lk_sf_native_bin_cb"] ++ multi6EntrySyms

public theorem lkSfArenaEntrySym_mem_lkSfMultiRoExports :
    "lk_sf_check_arena_native" ∈ lkSfMultiRoExports := by decide

theorem lkSfMultiRoExports_nodup : lkSfMultiRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfMultiRoExports = true)

private def checkCodeOffsetsPos (img : RoCodeImage) (syms : List Sym) : Bool :=
  decide (img.codeSize ≤ img.text.size) &&
  syms.all fun s =>
    match img.entry? s with
    | some off => decide (0 < off ∧ off < img.codeSize)
    | none => false

/-- Complete closed `RoCodeImage` build witness for the `1,514`-fn statically-linked 6-binary image
with relocated `240`-byte `.data.rel.ro` dispatch table (`multi6TableRoDefs`). -/
public def lkSfMultiX64Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkSfMultiRoExports lkSfMultiAllX64Code multi6TableRoDefs = .ok img ∧
  img.toCodeImage.checkValid lkSfMultiRoExports = .ok img.toCodeImage ∧
  img.nxValid lkSfMultiRoExports = true ∧
  checkRoImgConformsAt img multi6TableRoDefs = true ∧
  checkSfCbOffsetsPos img = true ∧
  checkCodeOffsetsPos img ("lk_sf_native_bin_cb" :: multi6EntrySyms) = true

-- Zero-relowering `MetaM` shard extractor turning every pre-compiled solver shard into a
-- computable `List _root_.Directive` (`0` `compileModule`, `0` `unsafe`, exact bit-for-bit
-- `multiSolverCert.code`!).
private meta def mkOneShardExprMb (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let ds ← LeanQbe.T.AsmV2.ImageCheckElabCore.exprListOf "mb" "shard" (Lean.mkConst nm)
  let mut parts : Array Lean.Expr := #[]
  let mut i := 0
  while i < ds.size do
    let hi := min ds.size (i + 16)
    let mut seg := nilE
    for j in [0 : hi - i] do
      seg := Lean.mkApp2 consC ds[hi - 1 - j]! seg
    parts := parts.push seg
    i := hi
  let rec merge (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (merge fuel' lo mid) (merge fuel' mid hi)
      else parts[lo]!
  return merge (parts.size + 1) 0 parts.size

private noncomputable def lratFlatCode : Kraken.X64.Program := lratCert.code
private noncomputable def orderFlatCode : Kraken.X64.Program := NativeGrindLinarith.orderCert.code

run_cmd do
  let ns ← Lean.getCurrNamespace
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let listDirTy := Lean.mkApp (Lean.mkConst ``List [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let nms : Array Lean.Name :=
    #[ ``NativeCec.ds0, ``NativeCec.ds1, ``NativeCec.ds2, ``NativeCec.ds3, ``NativeCec.ds4
     , ``NativeCec.ds5, ``NativeCec.ds6, ``NativeCec.ds7, ``NativeCec.ds8, ``NativeCec.ds9
     , ``NativeCec.ds10, ``NativeCec.ds11, ``NativeCec.ds12, ``NativeCec.ds13, ``NativeCec.ds14
     , ``NativeCec.ds15, ``NativeCec.ds16, ``NativeCec.ds17, ``NativeCec.ds18, ``NativeCec.ds19
     , ``NativeCec.ds20, ``NativeCec.ds21, ``NativeCec.ds22, ``NativeCec.ds23, ``NativeCec.ds24
     , ``NativeCec.ds25, ``NativeCec.ds26, ``NativeCec.ds27, ``NativeCec.ds28, ``NativeCec.ds29
     , ``NativeCec.ds30, ``NativeCec.ds31, ``NativeCec.ds32, ``NativeCec.ds33, ``NativeCec.ds34
     , ``NativeCec.ds35, ``NativeCec.ds36, ``NativeCec.ds37, ``NativeCec.ds38, ``NativeCec.ds39
     , ``NativeCec.ds40, ``NativeCec.ds41, ``NativeCec.ds42, ``NativeCec.ds43, ``NativeCec.ds44
     , ``NativeCec.ds45, ``NativeCec.ds46, ``NativeCec.ds47, ``NativeCec.ds48, ``NativeCec.ds49
     , ``NativeCec.ds50, ``NativeCec.ds51
     , ``NativeBvSolve.ds52, ``NativeBvSolve.ds53
     , ``NativeCec.ds52, ``NativeCec.ds53
     , ``NativeCecFd.ds54, ``NativeCecFd.ds55
     , ``arD0, ``arD1, ``arD2, ``arD3, ``arD4, ``arD5
     , ``lratFlatCode, ``orderFlatCode ]
  let mut sConsts : Array Lean.Expr := #[]
  for idx in [:nms.size] do
    let val ← Lean.Elab.Command.liftTermElabM (mkOneShardExprMb nms[idx]!)
    let declNm ← Lean.Elab.Command.liftCoreM do
      let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"mbS{idx}")
      let d := Lean.Declaration.defnDecl {
        name := pnm, levelParams := [], type := listDirTy, value := val,
        hints := .abbrev, safety := .safe }
      Lean.addAndCompile d
      pure pnm
    sConsts := sConsts.push (Lean.mkConst declNm)
  let rec mergeC (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => nilE
    | fuel' + 1 =>
      if hi ≤ lo then nilE
      else if lo + 1 < hi then
        let mid := (lo + hi) / 2
        Lean.mkApp2 appC (mergeC fuel' lo mid) (mergeC fuel' mid hi)
      else sConsts[lo]!
  let allVal := mergeC (sConsts.size + 1) 0 sConsts.size
  Lean.Elab.Command.liftCoreM do
    let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ `mbSolverAllCode)
    let d := Lean.Declaration.defnDecl {
      name := pnm, levelParams := [], type := listDirTy, value := allVal,
      hints := .abbrev, safety := .safe }
    Lean.addAndCompile d

-- Assemble & verify the SINGLE closed `1,514`-fn x86-64 `RoCodeImage` + `240`-byte `.data.rel.ro`
-- 6-binary dispatch table (`12` relocations = `6` `.roPtr` + `6` `.fnPtr`), confirming
-- `CodeImage.checkValid`, `nxValid`, `checkRoImgConformsAt`, `checkSfCbOffsetsPos`, and non-null
-- code offsets for `"lk_sf_native_bin_cb"` + ALL 6 linked binary entry symbols!
#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  let solverCode : List Kraken.X64.Directive := mbSolverAllCode
  let code := lkSfX64AllCode ++ lkSfNbX64Code ++ solverCode
  match assembleX64RoCodeImage {} lkSfMultiRoExports code multi6TableRoDefs with
  | .error e => throwError "assembleX64RoCodeImage failed on 1514-fn multi-bin image: {e}"
  | .ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfMultiRoExports with
    | .error e => throwError "CodeImage.checkValid failed: {e}"
    | .ok _ => pure ()
    if !img.nxValid lkSfMultiRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !checkRoImgConformsAt img multi6TableRoDefs then
      throwError "checkRoImgConformsAt failed on multi6TableRoDefs"
    if !checkSfCbOffsetsPos img then
      throwError "checkSfCbOffsetsPos failed"
    if !checkCodeOffsetsPos img ("lk_sf_native_bin_cb" :: multi6EntrySyms) then
      throwError "checkCodeOffsetsPos failed on lk_sf_native_bin_cb / multi6EntrySyms"
    if img.roRelocs.length != 12 then
      throwError "expected 12 .data.rel.ro relocs (6 roPtr + 6 fnPtr), got {img.roRelocs.length}"
    if img.roEntry? "lk_sf_native_bin_table" |>.isNone then
      throwError "missing .data.rel.ro entry lk_sf_native_bin_table"
    let cbBnd := (lookupFnBound lkSfNbX64Bounds "lk_sf_native_bin_cb").getD 0
    if cbBnd > 8192 then
      throwError "lk_sf_native_bin_cb bound {cbBnd} > 8192"
    let roSz := img.text.size - img.rodataOff
    Lean.logInfo m!"Lk4fSingleFileMultiBinX64Emit OK: 1514 fns (6 binaries, \
      {solverCode.length} solver dirs, asm={t1 - t0}ms), text={img.text.size} B, \
      code={img.codeSize} B, rodata={roSz} B, roRelocs={img.roRelocs.length}, \
      exports={lkSfMultiRoExports.length}, lk_sf_native_bin_cb bound={cbBnd} B"

private theorem ro_codeAddr_ne_zero_of_checkCodeOffsetsPos
    {img : RoCodeImage} {syms : List Sym} (hpos : checkCodeOffsetsPos img syms = true)
    (baseAddr : Int64) (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∀ s ∈ syms, ∃ p : BitVec 64,
      (img.roStateAtWith baseAddr (fun _ => none)).codeAddr s = some p ∧ p ≠ 0#64 := by
  dsimp only [checkCodeOffsetsPos] at hpos
  obtain ⟨hszB, hallB⟩ := Bool.and_eq_true _ _ |>.mp hpos
  have hcodeLe : img.codeSize ≤ img.text.size := of_decide_eq_true hszB
  intro s hs
  have hall := List.all_eq_true.mp hallB s hs
  cases he : img.entry? s with
  | none => rw [he] at hall; cases hall
  | some off =>
    rw [he] at hall
    obtain ⟨h0, hlt⟩ := of_decide_eq_true hall
    refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off, ?_, ?_⟩
    · simp [RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, he]
    · intro hz
      have hBaseToNat : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
      have htn := congrArg BitVec.toNat hz
      rw [BitVec.toNat_add, hBaseToNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at htn
      simp at htn; omega

/-- Non-null code-address witness covering ALL `13` SingleFile callbacks + `"lk_sf_native_bin_cb"`
+ EVERY SINGLE ONE of the `6` linked binary entry symbols (`bv_solve_bytes_buf`, `cec_check_bytes`,
`cec_fd_check_bytes`, `arisca_check_bytes`, `lrat_check_bytes`, `order_check_unsat_bytes`) — zero
`_` discards! -/
public def LkSfMultiCodeAddrsNonNull (ro : RoState) : Prop :=
  LkSfCodeAddrsNonNull ro ∧
  (∃ p, ro.codeAddr "lk_sf_native_bin_cb" = some p ∧ p ≠ 0#64) ∧
  (∀ s ∈ multi6EntrySyms, ∃ p, ro.codeAddr s = some p ∧ p ≠ 0#64)

/-- At every 4 KiB-aligned non-wrapping `baseAddr`, a built `1,514`-fn `RoCodeImage` satisfies:
1. `LkSfMultiCodeAddrsNonNull ro` (all 13 SingleFile callbacks + `"lk_sf_native_bin_cb"` + ALL 6
   linked binary entry symbols!),
2. `RoConformsAt lkSfNbModWithMulti6 ro`, and
3. concrete 6-entry spatial `.data.rel.ro` dispatch table `lkSfNativeBinTableMem tblAddr vals`
   (`vals.length = 6`) with every entry's `.roPtr` UTF-8 trigger string and non-null `.fnPtr`! -/
theorem ro_multi_codeAddrs_and_table_of_built {img : RoCodeImage} (hbuilt : lkSfMultiX64Built img)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    LkSfMultiCodeAddrsNonNull ro ∧
    RoConformsAt lkSfNbModWithMulti6 ro ∧
    (∃ (tblAddr : BitVec 64) (vals : List NativeBinEntryVal) (hlen : vals.length = 6)
        (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblAddr ∧
      (lkSfNativeBinTableMem tblAddr vals ⋆ R) ro.mem ∧
      ∀ i (hi : i < 6),
        let e := multi6TableEntries[i]'hi
        let v := vals[i]'(hlen ▸ hi)
        ro.addr e.roNameSym = some v.trigPtr ∧
        v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
        ro.codeAddr e.fnSym = some v.fnPtr ∧
        v.fnPtr ≠ 0#64 ∧
        v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧
        v.outLen = 0#64 ∧
        ∃ Rstr : Mem 64 → Prop,
          (bytes v.trigPtr e.triggerName.toUTF8.data.toList ⋆ Rstr) ro.mem) := by
  intro ro
  have hsf := ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos hbuilt.2.2.2.2.1 baseAddr hfit
  have hnb := ro_codeAddr_ne_zero_of_checkCodeOffsetsPos hbuilt.2.2.2.2.2 baseAddr hfit
  have hcb := hnb "lk_sf_native_bin_cb" List.mem_cons_self
  have hbins : ∀ s ∈ multi6EntrySyms, ∃ p, ro.codeAddr s = some p ∧ p ≠ 0#64 :=
    fun s hs => hnb s (List.mem_cons_of_mem _ hs)
  have hconfImg : RoImgConformsAt img lkSfNbModWithMulti6 :=
    RoImgConformsAt.of_check hbuilt.2.2.2.1
  have hconf : RoConformsAt lkSfNbModWithMulti6 ro := hconfImg baseAddr halign hfit
  obtain ⟨tblAddr, vals, hlen, R, htblAddr, htblMem, hforall⟩ :=
    rodataMemAt_extract_nativeBinTable (by decide) hconf
  have hlen6 : vals.length = 6 := hlen
  refine ⟨⟨hsf, hcb, hbins⟩, hconf, tblAddr, vals, hlen6, R, htblAddr, htblMem, ?_⟩
  intro i hi
  obtain ⟨hroN, htrigLen, hfnEq, hmaxW, houtL, Rstr, hstrMem⟩ := hforall i hi
  have hfnMem : (multi6TableEntries[i]'hi).fnSym ∈ multi6EntrySyms := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp [multi6TableEntries, multi6EntrySyms, VerifiedNativeBin.toTableEntry,
        bvSolveVerifiedBin, cecVerifiedBin, cecFdVerifiedBin, ariscaVerifiedBin, lratVerifiedBin,
        orderVerifiedBin]
    | _ + 6, hi => omega
  obtain ⟨pFn, hpFn, hpNe⟩ := hbins _ hfnMem
  have hvNe : (vals[i]'(hlen6 ▸ hi)).fnPtr ≠ 0#64 := by
    have heq := Option.some.inj (hfnEq.symm.trans hpFn)
    exact heq ▸ hpNe
  have hout0 : (vals[i]'(hlen6 ▸ hi)).outLen = 0#64 := by
    have he0 : (multi6TableEntries[i]'hi).outLen = 0 := by
      match i, hi with
      | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl
      | _ + 6, hi => omega
    rw [houtL, he0]
  exact ⟨hroN, htrigLen, hfnEq, hvNe, hmaxW, hout0, Rstr, hstrMem⟩

/-! ## 6. All 6 Per-Binary `FnSpecRo` Lifters (Reusing `NativeBinMulti` Frame Bridge) -/

/-- Re-type `NativeGrindLinarith.orderCert` onto zero-exit `ordC0CleanMod` (exact same chunks &
code, `0` recompilation!). -/
private noncomputable def orderCleanCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ordC0CleanMod [] [] 0 2048 where
  chunks := NativeGrindLinarith.orderCert.chunks
  linkCheck := NativeGrindLinarith.orderCert.linkCheck
  fns_eq := NativeGrindLinarith.orderCert.fns_eq
  supportsAll := NativeGrindLinarith.orderCert.supportsAll
  maxBound_le := NativeGrindLinarith.orderCert.maxBound_le

/-- Binary 1 (`bv_solve_bytes_buf`, `483` fns, `≤ 2048 ≤ 4096 B`) `FnSpecRo` lifter. -/
theorem bvSolve_fnSpecRo_of_infix
    {h : x64Target.mach.Host} {ro : RoState} {k₀ : Nat}
    (hc : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) k₀)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "bv_solve_bytes_buf" (nativeBinRcSpec bvSolveVerifiedBin) 4096 0 :=
  standalone_bin_fnSpecRo_of_infix bvSolveVerifiedBin rfl rfl (by change 4096 + 8 ≤ 2 ^ 64; omega)
    bvSolveBufFn_mem_unit NativeBvSolve.bvSolveNativeCert (by omega) hc hu hpoly

/-- Binary 5 (`lrat_check_bytes`, `8` fns, `≤ 2048 ≤ 4096 B`) `FnSpecRo` lifter. -/
theorem lrat_fnSpecRo_of_infix
    {h : x64Target.mach.Host} {ro : RoState} {k₀ : Nat}
    (hc : lratCert.code.IsInfixAt (x64Target.mach.prog h) k₀)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton lratVerifiedBin.unit.mod lratVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep lratVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "lrat_check_bytes" (nativeBinRcSpec lratVerifiedBin) 4096 0 :=
  standalone_bin_fnSpecRo_of_infix lratVerifiedBin rfl rfl (by change 4096 + 8 ≤ 2 ^ 64; omega)
    lratCheckBytesFn_mem_unit lratCert (by omega) hc hu hpoly

/-- Binary 6 (`order_check_unsat_bytes`, `4` fns, `≤ 2048 ≤ 4096 B`) `FnSpecRo` lifter. -/
theorem order_fnSpecRo_of_infix
    {h : x64Target.mach.Host} {ro : RoState} {k₀ : Nat}
    (hc : NativeGrindLinarith.orderCert.code.IsInfixAt (x64Target.mach.prog h) k₀)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton orderVerifiedBin.unit.mod orderVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep orderVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "order_check_unsat_bytes" (nativeBinRcSpec orderVerifiedBin) 4096 0 :=
  standalone_bin_fnSpecRo_of_infix orderVerifiedBin rfl rfl (by change 4096 + 8 ≤ 2 ^ 64; omega)
    orderCheckUnsatBytesFn_mem_unit orderCleanCert (by omega) hc hu hpoly

-- Shared compositional helper for `cecCoreModule` over `KLinked.kbCoreCert` (zero `inlinePlan`
-- reduction, reused by both `cecUnit` and `cecFdUnit`!).
private theorem kbCore_ext_for_cecCore :
    ∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
      (∃ f ∈ KLinked.kbCoreMod.fns,
        f.name = p.1.1 ∧ x64LegalTarget.legalSig f.as = p.1.2.1 ∧
        x64LegalTarget.legalSig f.rs = p.1.2.2 ∧ KLinked.kbCoreCert.bound f.name ≤ p.2) ∧
      (∀ as' bs', (p.1.1, as', bs') ∈ cecCoreModule.sigs →
        (p.1.1, as', bs') ∈ KLinked.kbCoreMod.sigs) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  let kbSigs : List SigEntry :=
    kissatModule.fns.map Fn.sig ++
      LeanQbe.T.Examples.Bitblast.Src.Split.bbCoreModule.fns.map Fn.sig
  have hdisjCore : ∀ nm ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1),
      nm ∉ cecCoreModule.fns.map Fn.name := by
    have hchk : (LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1)).all
        (fun s => !(cecCoreModule.fns.map Fn.name).elem s) = true := by t_kernel_rfl
    intro nm hnm hmem
    have h1 := List.all_eq_true.mp hchk nm hnm
    have he : (cecCoreModule.fns.map Fn.name).elem nm = true := List.elem_iff.mpr hmem
    rw [he] at h1; cases h1
  have hextSub : ∀ e ∈ cecCoreModule.externs, e.sig ∈ KLinked.kbCoreMod.sigs := by
    have hchk : (cecCoreModule.externs.map Extern.sig).all (fun s => kbSigs.elem s) = true := by
      t_kernel_rfl
    intro e he
    have hmem : e.sig ∈ kbSigs :=
      List.elem_iff.mp (List.all_eq_true.mp hchk e.sig (List.mem_map_of_mem he))
    dsimp only [kbSigs] at hmem
    rw [← kbCorePlanMod_fns_sigs] at hmem
    exact List.mem_append_left _ hmem
  have hsigSub : ∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
      ∀ as' bs', (p.1.1, as', bs') ∈ cecCoreModule.sigs →
        (p.1.1, as', bs') ∈ KLinked.kbCoreMod.sigs := by
    intro p hp as' bs' hmem
    rcases List.mem_append.mp hmem with hfn | hex
    · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
      have hnm : f.name = p.1.1 := congrArg Prod.fst hfeq
      exact absurd (hnm ▸ List.mem_map_of_mem hf)
        (hdisjCore p.1.1 (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp))
    · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex
      exact heeq ▸ hextSub e he
  have hfind : ∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
      (∃ f ∈ KLinked.kbCoreMod.fns,
        f.name = p.1.1 ∧ x64LegalTarget.legalSig f.as = p.1.2.1 ∧
        x64LegalTarget.legalSig f.rs = p.1.2.2 ∧ KLinked.kbCoreCert.bound f.name ≤ p.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
    have hchk : LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.all (fun p =>
        kbSigs.elem p.1 &&
        (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
        (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2) &&
        Nat.ble (KLinked.kbCoreCert.bound p.1.1) p.2 &&
        Nat.ble (p.2 + 8) (2 ^ 64)) = true := by t_kernel_rfl
    intro p hp
    have h1 := List.all_eq_true.mp hchk p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at h1
    have hmem : p.1 ∈ KLinked.kbCoreMod.fns.map Fn.sig :=
      kbCorePlanMod_fns_sigs ▸ List.elem_iff.mp h1.1.1.1.1
    obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hmem
    have hnm : f.name = p.1.1 := congrArg Prod.fst hfeq
    have has : f.as = p.1.2.1 := congrArg (fun s : SigEntry => s.2.1) hfeq
    have hrs : f.rs = p.1.2.2 := congrArg (fun s : SigEntry => s.2.2) hfeq
    refine ⟨⟨f, hf, hnm, by rw [has]; exact h1.1.1.1.2, by rw [hrs]; exact h1.1.1.2,
      by rw [hnm]; exact Nat.le_of_ble_eq_true h1.1.2⟩, Nat.le_of_ble_eq_true h1.2⟩
  intro p hp
  obtain ⟨hf, hfit⟩ := hfind p hp
  exact ⟨hf, hsigSub p hp, hfit⟩

private theorem cecCore_fnSpec_of_infixes {h : x64Target.mach.Host} {k_kb k_cec : Nat}
    {Γ : Env}
    (hkbWf : ∀ f ∈ KLinked.kbCoreMod.fns, f.Wf)
    (hkbWp : ∀ f ∈ KLinked.kbCoreMod.fns,
      ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hcecWf : ∀ f ∈ cecCoreModule.fns, f.Wf)
    (hcecWp : ∀ f ∈ cecCoreModule.fns,
      ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X)
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hu : x64Target.LabelsUnique h) :
    ∀ f ∈ cecCoreModule.fns,
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule cecCoreModule Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (Core.cecCoreLC.bound f.name) 0 := by
  have hkbAcyc : KLinked.kbCoreMod.checkAcyclic = true := kbCorePlanMod_checkAcyclic
  have hcecAcyc : cecCoreModule.checkAcyclic = true := cecCoreModule_checkAcyclic
  have hkbAll : ∀ f ∈ KLinked.kbCoreMod.fns,
      x64Target.FnSpec h f.name
        (legalEnv x64LegalTarget (Env.ofModule KLinked.kbCoreMod Γ) f.name
          (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
        (KLinked.kbCoreCert.bound f.name) 0 := fun f hf =>
    (KLinked.kbCoreCert.fnSpec h Γ k_kb hcKb hu hkbAcyc hkbWf hkbWp
      (fun _ hx => nomatch hx) ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
      (fun _ hx => nomatch hx) hf).2
  have hExt : ∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule cecCoreModule Γ) p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, has, hrs, hble⟩, hsub, hfit⟩ := kbCore_ext_for_cecCore p hp
    have hbase := (hkbAll f hf).mono_bound hble hfit
    rw [hnm, has, hrs] at hbase
    exact fnSpec_legalEnv_ofModule_sub hbase hsub
  have hExtUniq :
      (∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
       ∀ q ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext, p.1.1 = q.1.1 → p.2 = q.2) ∧
      (∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext,
        p.1.1 ∉ cecCoreModule.fns.map Fn.name) := by
    constructor
    · have hnd : (LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1)).Nodup :=
        listNodup_nodup (by decide)
      intro p hp q hq hnm
      exact congrArg Prod.snd (eq_of_map_nodup_multi hnd p hp q hq hnm)
    · have hchk : (LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.Core.ext.map (·.1.1)).all
          (fun s => !(cecCoreModule.fns.map Fn.name).elem s) = true := by t_kernel_rfl
      intro p hp hmem
      have h1 := List.all_eq_true.mp hchk p.1.1
        (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp)
      rw [List.elem_iff.mpr hmem] at h1; cases h1
  intro f hf
  exact (Core.cecCoreLC.fnSpec h Γ k_cec hcCec hu hcecAcyc hcecWf hcecWp
    hExt hExtUniq (fun _ hx => nomatch hx) hf).2

/-- Binary 2 (`cec_check_bytes`, `+39` unique fns deduplicating `481` `kbCoreCert`, `2072 ≤ 4096 B`)
`FnSpecRo` lifter! -/
theorem cec_fnSpecRo_of_infixes
    {h : x64Target.mach.Host} {ro : RoState} {k_kb k_cec : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton cecVerifiedBin.unit.mod cecVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep cecVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "cec_check_bytes" (nativeBinRcSpec cecVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep cecVerifiedBin hpoly cecCheckBytesFn_mem_unit
  let U' : QbeUnit := ⟨cecUnit.mod, Γ, hmodOk⟩
  have hmemCore : (⟨"cec_check_bytes", qbe3Sig, [i64], cec_check_bytes_body⟩ : Fn) ∈
      cecCoreModule.fns := by
    dsimp only [cecCoreModule, cecCoreFns, cec_driver_fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  have hfn := cecCore_fnSpec_of_infixes (Γ := U'.bodyEnv)
    (fun f hf => U'.fn_wf (List.mem_append_left _ hf))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ hf))
    (fun f hf => U'.fn_wf (List.mem_append_right _ hf))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_right _ hf))
    hcKb hcCec hu _ hmemCore
  exact fnSpecRo_nativeBin_of_legalFnSpec cecVerifiedBin rfl rfl
    (by change 4096 + 8 ≤ 2 ^ 64; omega) cecCheckBytesFn_mem_unit hmemCore hmodOk hcoreWp
    (Core.cecCoreLC.bound_le_max "cec_check_bytes") hfn

/-- Binary 3 (`cec_fd_check_bytes`, `+21` unique fns deduplicating `520` `kbCore ++ cecCore`,
`≤ 4096 B`) `FnSpecRo` lifter! -/
theorem cecFd_fnSpecRo_of_infixes
    {h : x64Target.mach.Host} {ro : RoState} {k_kb k_cec k_fd k_fdw : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hcFd : FrontDoor.cecFdLC.code.IsInfixAt (x64Target.mach.prog h) k_fd)
    (hcFdw : NativeCecFd.cecFdWrapCert.code.IsInfixAt (x64Target.mach.prog h) k_fdw)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton cecFdVerifiedBin.unit.mod cecFdVerifiedBin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep cecFdVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "cec_fd_check_bytes" (nativeBinRcSpec cecFdVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep cecFdVerifiedBin hpoly cecFdCheckBytesFn_mem_unit
  let U' : QbeUnit := ⟨cecFdUnit.mod, Γ, hmodOk⟩
  have hmemCec : (⟨"cec_check_bytes", qbe3Sig, [i64], cec_check_bytes_body⟩ : Fn) ∈
      cecCoreModule.fns := by
    dsimp only [cecCoreModule, cecCoreFns, cec_driver_fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  have hCecFn := cecCore_fnSpec_of_infixes (Γ := U'.bodyEnv)
    (fun f hf => U'.fn_wf (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ hf))))
    (fun f hf => U'.fn_wf (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hf))))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_right _ hf))))
    hcKb hcCec hu _ hmemCec
  have hCecBound : Core.cecCoreLC.bound "cec_check_bytes" ≤ 2072 := by
    have h : Core.cecCoreLC.bound "cec_check_bytes" = 2072 := by t_kernel_rfl
    omega
  have hFdExt : ∀ p ∈ LeanQbe.T.Examples.Cec.Build.Oracle.Amd64.FrontDoor.ext,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule cecFrontDoorPairModule U'.bodyEnv)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    refine fnSpec_legalEnv_ofModule_sub (M1 := cecCoreModule)
      (hCecFn.mono_bound hCecBound (by change 2072 + 8 ≤ 2 ^ 64; omega)) fun as' bs' hsig => ?_
    rcases List.mem_append.mp hsig with hfn | hex
    · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
      have hnm : f.name = "cec_check_bytes" := congrArg Prod.fst hfeq
      have hchk : (cecFrontDoorPairModule.fns.map Fn.name).all (· != "cec_check_bytes") = true := by
        t_kernel_rfl
      have hne := List.all_eq_true.mp hchk f.name (List.mem_map_of_mem hf)
      rw [hnm] at hne; cases hne
    · rcases List.mem_singleton.mp (List.mem_map.mp hex |>.choose_spec.1) with h0
      obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex
      rcases List.mem_singleton.mp he with rfl
      rw [← heeq]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmemCec)
  have hmemPair :
      (⟨"cec_check_aiger_pair", [i64, i64, i64], [i64],
        LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter.cec_check_aiger_pair_body⟩ : Fn) ∈
      cecFrontDoorPairModule.fns := by
    dsimp only [cecFrontDoorPairModule, cecFrontDoorPairFns,
      LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter.fd_pair_fns]
    exact List.mem_append_right _ List.mem_cons_self
  have hFdPairFn := (FrontDoor.cecFdLC.fnSpec h U'.bodyEnv k_fd hcFd hu
    cecFrontDoorPairModule_checkAcyclic
    (fun f hf => U'.fn_wf (List.mem_append_left _ (List.mem_append_right _ hf)))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_left _ (List.mem_append_right _ hf)))
    hFdExt
    ⟨fun p hp q hq _ => by
        rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl,
     fun p hp hmem => by
        rcases List.mem_singleton.mp hp with rfl
        have hchk : (cecFrontDoorPairModule.fns.map Fn.name).all (· != "cec_check_bytes") = true :=
          by t_kernel_rfl
        have hne := List.all_eq_true.mp hchk _ hmem; cases hne⟩
    (fun _ hx => nomatch hx) hmemPair).2
  have hPairBound : FrontDoor.cecFdLC.bound "cec_check_aiger_pair" ≤ 2120 := by
    have h : FrontDoor.cecFdLC.bound "cec_check_aiger_pair" = 2120 := by t_kernel_rfl
    omega
  have hWrapExt : ∀ p ∈ [(("cec_check_aiger_pair", [i64, i64, i64], [i64]), 2120)],
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule cecFdWrapMod U'.bodyEnv)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    refine fnSpec_legalEnv_ofModule_sub (M1 := cecFrontDoorPairModule)
      (hFdPairFn.mono_bound hPairBound (by change 2120 + 8 ≤ 2 ^ 64; omega)) fun as' bs' hsig => ?_
    rcases List.mem_append.mp hsig with hfn | hex
    · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
      rcases List.mem_singleton.mp hf with rfl
      have hnm := congrArg Prod.fst hfeq; cases hnm
    · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex
      rcases List.mem_singleton.mp he with rfl
      rw [← heeq]
      exact List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) hmemPair)
  have hmemWrap : cecFdCheckBytesFn ∈ cecFdWrapMod.fns := List.mem_cons_self
  have hWrapFn := (NativeCecFd.cecFdWrapCert.fnSpec h U'.bodyEnv k_fdw hcFdw hu (by t_kernel_rfl)
    (fun f hf => U'.fn_wf (List.mem_append_right _ hf))
    (fun f hf => U'.bodyEnv_wp (List.mem_append_right _ hf))
    hWrapExt
    ⟨fun p hp q hq _ => by
        rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl,
     fun p hp hmem => by
        rcases List.mem_singleton.mp hp with rfl; simp [cecFdWrapMod, cecFdCheckBytesFn] at hmem⟩
    (fun _ hx => nomatch hx) hmemWrap).2
  exact fnSpecRo_nativeBin_of_legalFnSpec cecFdVerifiedBin rfl rfl
    (by change 4096 + 8 ≤ 2 ^ 64; omega) cecFdCheckBytesFn_mem_unit hmemWrap
    hmodOk hcoreWp (NativeCecFd.cecFdWrapCert.bound_le_max "cec_fd_check_bytes") hWrapFn

-- Singleton `u64_mul128` chunk #10 inside `KLinked.kbCoreCert` for zero-recomp ARiSCA linking.
private theorem kbCoreChunks_10_lt : 10 < KLinked.kbCoreCert.chunks.length :=
  Nat.le_of_ble_eq_true (by t_kernel_rfl)

private noncomputable def kbMul128Chunk : CompiledChunk x64Target x64LegalTarget [] 0 :=
  KLinked.kbCoreCert.chunks[10]'kbCoreChunks_10_lt

private theorem list_split_at_mb {α : Type _} :
    ∀ (xs : List α) (i : Nat) (hi : i < xs.length),
      xs = xs.take i ++ (xs[i]'hi) :: xs.drop (i + 1)
  | [], _, hi => nomatch hi
  | _ :: _, 0, _ => rfl
  | x :: xs, i + 1, hi => by
    dsimp only [List.take, List.drop, List.getElem_cons_succ, List.cons_append]
    exact congrArg (x :: ·) (list_split_at_mb xs i (Nat.lt_of_succ_lt_succ hi))

private theorem kbMul128Chunk_code_infix {p : Kraken.X64.Program} {k_kb : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt p k_kb) :
    kbMul128Chunk.compiled.code.IsInfixAt p
      (k_kb + (chunksCode (KLinked.kbCoreCert.chunks.take 10)).length) := by
  have hsp : KLinked.kbCoreCert.chunks =
      KLinked.kbCoreCert.chunks.take 10 ++ kbMul128Chunk :: KLinked.kbCoreCert.chunks.drop 11 :=
    list_split_at_mb KLinked.kbCoreCert.chunks 10 kbCoreChunks_10_lt
  have hcode : KLinked.kbCoreCert.code =
      chunksCode (KLinked.kbCoreCert.chunks.take 10) ++
        kbMul128Chunk.compiled.code ++
        chunksCode (KLinked.kbCoreCert.chunks.drop 11) := by
    change chunksCode KLinked.kbCoreCert.chunks = _
    rw [congrArg chunksCode hsp, SegChunks.chunksCode_append, chunksCode, ← List.append_assoc]
  exact list_isInfixAt_of_split hcode hcKb

private theorem kbMul128Chunk_ext_nil : kbMul128Chunk.extCallees = [] := by t_kernel_rfl

private theorem kbMul128Chunk_fs_len : kbMul128Chunk.fs.length = 1 := by t_kernel_rfl

private noncomputable def kbMul128Fn : Fn :=
  kbMul128Chunk.fs[0]'(by rw [kbMul128Chunk_fs_len]; omega)

private theorem kbMul128Chunk_fs_eq : kbMul128Chunk.fs = [kbMul128Fn] := by
  have hlen := kbMul128Chunk_fs_len
  cases h : kbMul128Chunk.fs with
  | nil => rw [h] at hlen; cases hlen
  | cons f rest =>
    cases rest with
    | nil =>
      change f :: [] = [kbMul128Fn]
      unfold kbMul128Fn; simp [h]
    | cons _ _ => rw [h] at hlen; cases hlen

private theorem kbMul128Fn_sig :
    kbMul128Fn.name = "u64_mul128" ∧ kbMul128Fn.as = [i64, i64] ∧ kbMul128Fn.rs = [i64, i64] :=
  ⟨by t_kernel_rfl, by t_kernel_rfl, by t_kernel_rfl⟩

private theorem kbMul128Fn_bound_zero : kbMul128Chunk.compiled.bound "u64_mul128" = 0 := by
  t_kernel_rfl

private theorem kbMul128Fn_mem_kbCore : kbMul128Fn ∈ KLinked.kbCoreMod.fns := by
  rw [KLinked.kbCoreCert.fns_eq]
  have hsp : KLinked.kbCoreCert.chunks =
      KLinked.kbCoreCert.chunks.take 10 ++ kbMul128Chunk :: KLinked.kbCoreCert.chunks.drop 11 :=
    list_split_at_mb KLinked.kbCoreCert.chunks 10 kbCoreChunks_10_lt
  rw [hsp, chunksFns_append, chunksFns, kbMul128Chunk_fs_eq]
  exact List.mem_append_right _ (List.mem_append_left _ List.mem_cons_self)

private theorem kbMul128Fn_mem_bvSolve : kbMul128Fn ∈ bvSolveBufUnit.mod.fns := by
  rw [NativeBvSolve.bvSolveNativeCert.fns_eq]
  change kbMul128Fn ∈ chunksFns ((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
    NativeBvSolve.bvSolveBufWrapCert.chunks)
  rw [chunksFns_append, chunksFns_append, ← KLinked.kbCoreCert.fns_eq]
  exact List.mem_append_left _ (List.mem_append_left _ kbMul128Fn_mem_kbCore)

private theorem fn_wp_of_reify_eq_mb {f g : Fn}
    (hnm : f.name = g.name) (has : f.as = g.as) (hrs : f.rs = g.rs)
    (hwfF : f.Wf) (hwfG : g.Wf)
    (hreify : reifyFunc (has ▸ hrs ▸ f.body) = reifyFunc g.body) (Γ : Env)
    (hG : ∀ xs m Q X, Γ g.name g.as g.rs xs m Q X → Func.wp Γ g.body xs m Q X) :
    ∀ xs m Q X, Γ f.name f.as f.rs xs m Q X → Func.wp Γ f.body xs m Q X := by
  cases f with
  | mk fnm fas frs fbody =>
    cases g with
    | mk gnm gas grs gbody =>
      dsimp only at hnm has hrs hwfF hwfG hreify hG ⊢
      subst hnm; subst has; subst hrs
      intro xs m Q X hΓ
      rw [Func.wp_iff_wpRo_empty, ← Func.renorm_wpRo_iff hwfF]
      dsimp only [Func.renorm]
      rw [hreify]
      exact (Func.renorm_wpRo_iff hwfG xs m Q X).mpr
        ((Func.wp_iff_wpRo_empty Γ gbody xs m Q X).mp (hG xs m Q X hΓ))

private theorem kbMul128Fn_wp_of_arisca (Γ : Env)
    (hAr : ∀ xs m Q X,
      Γ "u64_mul128" [i64, i64] [i64, i64] xs m Q X →
        Func.wp Γ LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128.body xs m Q X) :
    ∀ xs m Q X, Γ kbMul128Fn.name kbMul128Fn.as kbMul128Fn.rs xs m Q X →
      Func.wp Γ kbMul128Fn.body xs m Q X := by
  have hwfK : kbMul128Fn.body.Wf := bvSolveBufUnit.modOk.wf_mem kbMul128Fn_mem_bvSolve
  have hwfA : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128.body.Wf := by
    have hmem : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128 ∈ ariscaModule.fns := by
      dsimp only [ariscaModule, ariscaFns, LeanQbe.T.Examples.Arisca.Src.Header.fns]
      repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
    exact ariscaModule_wf _ hmem
  exact fn_wp_of_reify_eq_mb (f := kbMul128Fn)
    (g := LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128)
    kbMul128Fn_sig.1 rfl rfl hwfK hwfA (by t_kernel_rfl) Γ hAr

/-- Binary 4 (`arisca_check_bytes`, `+44` unique fns deduplicating `u64_mul128` against
`kbCoreCert.chunks[10]`, `784 ≤ 4096 B`) `FnSpecRo` lifter! -/
theorem arisca_fnSpecRo_of_infixes
    {h : x64Target.mach.Host} {ro : RoState} {k_kb k_ar : Nat}
    (hcKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hcAr : ariscaDedupCert.code.IsInfixAt (x64Target.mach.prog h) k_ar)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton ariscaVerifiedBin.unit.mod ariscaVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep ariscaVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "arisca_check_bytes" (nativeBinRcSpec ariscaVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep ariscaVerifiedBin hpoly ariscaCheckBytesFn_mem_unit
  let U' : QbeUnit := ⟨ariscaUnit.mod, Γ, hmodOk⟩
  -- Step 1: Realize `u64_mul128` (`bound = 0`) from singleton chunk #10 inside `kbCoreCert.code`!
  let mulMod : Module := { fns := kbMul128Chunk.fs, externs := [], exits := [] }
  have hmulMemAr : LeanQbe.T.Examples.Arisca.Src.Header.u64_mul128 ∈ ariscaUnit.mod.fns := by
    dsimp only [ariscaUnit, ariscaModule, ariscaFns, LeanQbe.T.Examples.Arisca.Src.Header.fns]
    repeat (first | exact List.Mem.head _ | refine List.Mem.tail _ ?_)
  have hmulWp : ∀ f ∈ mulMod.fns,
      ∀ xs m Q X, U'.bodyEnv f.name f.as f.rs xs m Q X → Func.wp U'.bodyEnv f.body xs m Q X := by
    intro f hf
    change f ∈ kbMul128Chunk.fs at hf
    rw [kbMul128Chunk_fs_eq] at hf
    rcases List.mem_singleton.mp hf with rfl
    exact kbMul128Fn_wp_of_arisca U'.bodyEnv (U'.bodyEnv_wp hmulMemAr)
  have hmulWf : ∀ f ∈ mulMod.fns, f.Wf := by
    intro f hf
    change f ∈ kbMul128Chunk.fs at hf
    rw [kbMul128Chunk_fs_eq] at hf
    rcases List.mem_singleton.mp hf with rfl
    exact bvSolveBufUnit.modOk.wf_mem kbMul128Fn_mem_bvSolve
  have hmulSupp : ∀ f ∈ mulMod.fns, (f.earlyOpt).body.supportsSource x64LegalTarget = true := by
    intro f hf
    change f ∈ kbMul128Chunk.fs at hf
    rw [kbMul128Chunk_fs_eq] at hf
    rcases List.mem_singleton.mp hf with rfl
    exact KLinked.kbCoreCert.supportsAll _ kbMul128Fn_mem_kbCore
  have hmulAcyc : mulMod.checkAcyclic = true := by t_kernel_rfl
  have hmulMemMod : kbMul128Fn ∈ mulMod.fns := by
    change kbMul128Fn ∈ kbMul128Chunk.fs; rw [kbMul128Chunk_fs_eq]; exact List.mem_cons_self
  have hmulFnRaw := (kbMul128Chunk.compiled.fnSpec mulMod rfl h U'.bodyEnv _
    (kbMul128Chunk_code_infix hcKb) hu hmulAcyc hmulWf hmulSupp hmulWp
    (fun p hp => (by rw [kbMul128Chunk_ext_nil] at hp; exact nomatch hp))
    ⟨fun p hp => (by rw [kbMul128Chunk_ext_nil] at hp; exact nomatch hp),
     fun p hp => (by rw [kbMul128Chunk_ext_nil] at hp; exact nomatch hp)⟩
    (fun _ hx => nomatch hx) hmulMemMod).2
  obtain ⟨hnmM, hasM, hrsM⟩ := kbMul128Fn_sig
  rw [hnmM, hasM, hrsM, kbMul128Fn_bound_zero] at hmulFnRaw
  -- Step 2: Feed `u64_mul128` into `ariscaDedupCert.fnSpec`!
  have hArExt : ∀ p ∈ ariscaDedupExt0,
      x64Target.FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.ofModule ariscaDedupMod U'.bodyEnv)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    rcases List.mem_singleton.mp hp with rfl
    refine fnSpec_legalEnv_ofModule_sub (M1 := mulMod) hmulFnRaw fun as' bs' hsig => ?_
    rcases List.mem_append.mp hsig with hfn | hex
    · obtain ⟨f, hf, hfeq⟩ := List.mem_map.mp hfn
      have hne := (List.mem_filter.mp hf).2
      have hnm : f.name = "u64_mul128" := congrArg Prod.fst hfeq
      rw [hnm] at hne; cases hne
    · obtain ⟨e, he, heeq⟩ := List.mem_map.mp hex
      rcases List.mem_singleton.mp he with rfl
      rw [← heeq]
      dsimp only [Extern.sig]
      have hsigM : ("u64_mul128", [i64, i64], [i64, i64]) = kbMul128Fn.sig := by
        dsimp only [Fn.sig]; rw [hnmM, hasM, hrsM]
      rw [hsigM]
      exact List.mem_append_left _ (List.mem_map_of_mem hmulMemMod)
  have hmemArDedup : (⟨"arisca_check_bytes", qbe3Sig, [i64], arisca_check_bytes_body⟩ : Fn) ∈
      ariscaDedupMod.fns :=
    List.mem_filter.mpr ⟨ariscaCheckBytesFn_mem_unit, by decide⟩
  have hArFn := (ariscaDedupCert.fnSpec h U'.bodyEnv k_ar hcAr hu ariscaDedupMod_checkAcyclic
    (fun f hf => U'.fn_wf (List.mem_filter.mp hf).1)
    (fun f hf => U'.bodyEnv_wp (List.mem_filter.mp hf).1)
    hArExt
    ⟨fun p hp q hq _ => by
        rcases List.mem_singleton.mp hp with rfl; rcases List.mem_singleton.mp hq with rfl; rfl,
     fun p hp hmem => by
        rcases List.mem_singleton.mp hp with rfl
        obtain ⟨f, hf, hnm⟩ := List.mem_map.mp hmem
        have hne := (List.mem_filter.mp hf).2; rw [hnm] at hne; cases hne⟩
    (fun _ hx => nomatch hx) hmemArDedup).2
  exact fnSpecRo_nativeBin_of_legalFnSpec ariscaVerifiedBin rfl rfl
    (by change 4096 + 8 ≤ 2 ^ 64; omega) ariscaCheckBytesFn_mem_unit
    hmemArDedup hmodOk hcoreWp
    (Nat.le_trans (ariscaDedupCert.bound_le_max "arisca_check_bytes") (by omega)) hArFn

/-! ## 7. Master Pass-1 (`≤ 8,192 B`) & Pass-2 `Amd64.Native.byteSemRoRel` (`≤ 32,768 B`) -/

/-- Placement-polymorphic `NativeBinAlignedSlabIndep` hypothesis bundle across ALL 6 linked binaries
(strictly non-vacuous — all 6 have concrete arch-free witnesses in `SingleFile.NativeBinMulti`!).
-/
public def Multi6AlignedSlabIndepHyp : Prop :=
  ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
    Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc

@[expose] public def lkSfModeVAndNbCodeSpec (Γplain Γnb : RoState → Env) (ro : RoState) :
    CodeSpecEnv :=
  fun p as bs xs m Q X =>
    lkSfModeVCodeSpec Γplain ro p as bs xs m Q X ∨
    (ro.codeAddr "lk_sf_native_bin_cb" = some p ∧
     ∃ (has : [i64, i64, i64, i64] = as) (hbs : [i64] = bs),
       Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64] (has ▸ xs) m (hbs ▸ Q) X)

private theorem codeSpecOk_lkSfModeVAndNb
    {h : x64Target.mach.Host} {ro : RoState} {Γplain Γnb : RoState → Env} {b : Nat}
    (hca : x64Target.CodeAddrOk h ro)
    (hMv : x64Target.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) b 0)
    (hNb : x64Target.FnSpecRo h ro "lk_sf_native_bin_cb"
      (Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64]) b 0) :
    x64Target.CodeSpecOk h ro (lkSfModeVAndNbCodeSpec Γplain Γnb ro) b 0 := by
  intro p as bs xs m Q X hor s ra R hargs hra hsp hm
  rcases hor with hmvSpec | ⟨hcaNb, rfl, rfl, hnbSpec⟩
  · exact lkSf_cs1b_of_singleton hca hMv p as bs xs m Q X hmvSpec s ra R hargs hra hsp hm
  · have haddr : x64Target.mach.ofBits p = x64Target.mach.labelAddr h "lk_sf_native_bin_cb" := by
      have h1 := hca "lk_sf_native_bin_cb" p hcaNb
      rw [← h1]
      exact x64Target.mach.ofBits_addrBits
        (x64Target.mach.addrValid_labelAddr h "lk_sf_native_bin_cb")
    rw [haddr]
    exact hNb xs m Q X hnbSpec s ra R hargs hra hsp hm

private theorem isInfixAt_multi {p tail : Kraken.X64.Program}
    (hp : p = lkSfMultiAllX64Code ++ tail) :
    ∃ k1 k1b k2 k3a k3b knb k_kb k_bv k_cec k_fd k_fdw k_ar k_lr k_ord,
      lkSfRtX64Cert.code.IsInfixAt p k1 ∧
      lkSfAccX64Cert.code.IsInfixAt p k1b ∧
      lkSfTcX64SccCert.code.IsInfixAt p k2 ∧
      lkSfIndX64Cert.code.IsInfixAt p k3a ∧
      lkSfAdX64Cert.code.IsInfixAt p k3b ∧
      lkSfNbX64Cert.code.IsInfixAt p knb ∧
      KLinked.kbCoreCert.code.IsInfixAt p k_kb ∧
      NativeBvSolve.bvSolveNativeCert.code.IsInfixAt p k_bv ∧
      Core.cecCoreLC.code.IsInfixAt p k_cec ∧
      FrontDoor.cecFdLC.code.IsInfixAt p k_fd ∧
      NativeCecFd.cecFdWrapCert.code.IsInfixAt p k_fdw ∧
      ariscaDedupCert.code.IsInfixAt p k_ar ∧
      lratCert.code.IsInfixAt p k_lr ∧
      NativeGrindLinarith.orderCert.code.IsInfixAt p k_ord := by
  let c1 : Kraken.X64.Program := lkSfRtX64Cert.code
  let c1b : Kraken.X64.Program := lkSfAccX64Cert.code
  let c2 : Kraken.X64.Program := lkSfTcX64SccCert.code
  let c3a : Kraken.X64.Program := lkSfIndX64Cert.code
  let c3b : Kraken.X64.Program := lkSfAdX64Cert.code
  let cnb : Kraken.X64.Program := lkSfNbX64Cert.code
  let cbv : Kraken.X64.Program := NativeBvSolve.bvSolveNativeCert.code
  let ccec : Kraken.X64.Program := Core.cecCoreLC.code
  let cfd : Kraken.X64.Program := FrontDoor.cecFdLC.code
  let cfdw : Kraken.X64.Program := NativeCecFd.cecFdWrapCert.code
  let car : Kraken.X64.Program := ariscaDedupCert.code
  let clr : Kraken.X64.Program := lratCert.code
  let cord : Kraken.X64.Program := NativeGrindLinarith.orderCert.code
  have hsfEq : lkSfX64AllCode = c1 ++ c1b ++ c2 ++ c3a ++ c3b := lkSfX64AllCode_eq
  have hnbEq : lkSfNbX64Code = cnb := (List.append_nil _).symm
  have hsolEq : multiSolverCert.code = cbv ++ ccec ++ cfd ++ cfdw ++ car ++ clr ++ cord :=
    multiSolverCert_code_split
  let t12 := cord ++ tail; let t11 := clr ++ t12; let t10 := car ++ t11
  let t9 := cfdw ++ t10; let t8 := cfd ++ t9; let t7 := ccec ++ t8
  let t6 := cbv ++ t7; let t5 := cnb ++ t6; let t4 := c3b ++ t5
  let t3 := c3a ++ t4; let t2 := c2 ++ t3; let t1 := c1b ++ t2
  have hp1 : p = c1 ++ t1 := by
    rw [hp]; dsimp only [lkSfMultiAllX64Code, t1, t2, t3, t4, t5, t6, t7, t8, t9, t10, t11, t12]
    rw [hsfEq, hnbEq, hsolEq]
    simp only [List.append_assoc]
  have l0 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt (c1 ++ t1) k → x.IsInfixAt p k :=
    fun h => hp1 ▸ h
  have l1 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t1 k → ∃ k', x.IsInfixAt p k' :=
    fun h => ⟨_, l0 (list_isInfixAt_append_right h)⟩
  have l2 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t2 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l1 (list_isInfixAt_append_right (a := c1b) h)
  have l3 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t3 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l2 (list_isInfixAt_append_right (a := c2) h)
  have l4 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t4 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l3 (list_isInfixAt_append_right (a := c3a) h)
  have l5 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t5 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l4 (list_isInfixAt_append_right (a := c3b) h)
  have l6 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t6 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l5 (list_isInfixAt_append_right (a := cnb) h)
  have l7 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t7 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l6 (list_isInfixAt_append_right (a := cbv) h)
  have l8 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t8 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l7 (list_isInfixAt_append_right (a := ccec) h)
  have l9 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t9 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l8 (list_isInfixAt_append_right (a := cfd) h)
  have l10 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t10 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l9 (list_isInfixAt_append_right (a := cfdw) h)
  have l11 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t11 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l10 (list_isInfixAt_append_right (a := car) h)
  have l12 : ∀ {x : Kraken.X64.Program} {k}, x.IsInfixAt t12 k → ∃ k', x.IsInfixAt p k' :=
    fun h => l11 (list_isInfixAt_append_right (a := clr) h)
  obtain ⟨k1b, h1b⟩ := l1 (list_isInfixAt_self_prefix c1b t2)
  obtain ⟨k2, h2⟩ := l2 (list_isInfixAt_self_prefix c2 t3)
  obtain ⟨k3a, h3a⟩ := l3 (list_isInfixAt_self_prefix c3a t4)
  obtain ⟨k3b, h3b⟩ := l4 (list_isInfixAt_self_prefix c3b t5)
  obtain ⟨knb, hnb⟩ := l5 (list_isInfixAt_self_prefix cnb t6)
  obtain ⟨k_bv, hBv⟩ := l6 (list_isInfixAt_self_prefix cbv t7)
  obtain ⟨k_cec, hcec⟩ := l7 (list_isInfixAt_self_prefix ccec t8)
  obtain ⟨k_fd, hfd⟩ := l8 (list_isInfixAt_self_prefix cfd t9)
  obtain ⟨k_fdw, hfdw⟩ := l9 (list_isInfixAt_self_prefix cfdw t10)
  obtain ⟨k_ar, har⟩ := l10 (list_isInfixAt_self_prefix car t11)
  obtain ⟨k_lr, hlr⟩ := l11 (list_isInfixAt_self_prefix clr t12)
  obtain ⟨k_ord, hord⟩ := l12 (list_isInfixAt_self_prefix cord tail)
  have hkbPref : NativeBvSolve.bvSolveNativeCert.code =
      KLinked.kbCoreCert.code ++
        (KEntry.kEntryLC.code ++ NativeBvSolve.bvSolveBufWrapCert.code) := by
    change chunksCode ((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
      NativeBvSolve.bvSolveBufWrapCert.chunks) = _
    simp only [SegChunks.chunksCode_append, List.append_assoc]; rfl
  have hKb : KLinked.kbCoreCert.code.IsInfixAt p k_bv := by
    have hsplit : NativeBvSolve.bvSolveNativeCert.code =
        [] ++ KLinked.kbCoreCert.code ++
          (KEntry.kEntryLC.code ++ NativeBvSolve.bvSolveBufWrapCert.code) := by
      simpa only [List.nil_append] using hkbPref
    simpa only [List.length_nil, Nat.add_zero] using list_isInfixAt_of_split hsplit hBv
  exact ⟨0, k1b, k2, k3a, k3b, knb, k_bv, k_bv, k_cec, k_fd, k_fdw, k_ar, k_lr, k_ord,
    l0 (list_isInfixAt_self_prefix c1 t1), h1b, h2, h3a, h3b, hnb, hKb, hBv, hcec, hfd, hfdw,
    har, hlr, hord⟩

/-- Shared Pass-1 realization of BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb` (`≤ 8192 B`)
on a single closed `1,514`-fn x86-64 host with ALL 6 verified native binaries in
`lkSfNativeBinsCodeSpec ro multi6VerifiedBins`! -/
private theorem lkSfMultiBinX64_pass1_both
    {h : x64Target.mach.Host} {ro : RoState}
    {Γplain Γnb Γ : RoState → Env} {Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv}
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) g.body xs m P E)
    (hnbExtAgree : ∀ p ∈ lkSfNbX64Ext0,
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hAddrs : LkSfCodeAddrsNonNull ro)
    (hlblUniq : x64Target.LabelsUnique h)
    (hroOk : x64Target.RoAddrOk h ro) (hcaOk : x64Target.CodeAddrOk h ro)
    {k1 k1b k2 k3a k3b knb k_kb k_bv k_cec k_fd k_fdw k_ar k_lr k_ord : Nat}
    (hinf1 : lkSfRtX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1)
    (hinf1b : lkSfAccX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1b)
    (hinf2 : lkSfTcX64SccCert.code.IsInfixAt ((targetNoPostPair x64Target).mach.prog h) k2)
    (hinf3a : lkSfIndX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog h) k3a)
    (hinf3b : lkSfAdX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog h) k3b)
    (hinfNb : lkSfNbX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog h) knb)
    (hinfKb : KLinked.kbCoreCert.code.IsInfixAt (x64Target.mach.prog h) k_kb)
    (hinfBv : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) k_bv)
    (hinfCec : Core.cecCoreLC.code.IsInfixAt (x64Target.mach.prog h) k_cec)
    (hinfFd : FrontDoor.cecFdLC.code.IsInfixAt (x64Target.mach.prog h) k_fd)
    (hinfFdw : NativeCecFd.cecFdWrapCert.code.IsInfixAt (x64Target.mach.prog h) k_fdw)
    (hinfAr : ariscaDedupCert.code.IsInfixAt (x64Target.mach.prog h) k_ar)
    (hinfLr : lratCert.code.IsInfixAt (x64Target.mach.prog h) k_lr)
    (hinfOrd : NativeGrindLinarith.orderCert.code.IsInfixAt (x64Target.mach.prog h) k_ord)
    (hcsMv : x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψmv ro) 1024 0)
    (hpoly : Multi6AlignedSlabIndepHyp) :
    x64Target.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) 8192 0 ∧
    x64Target.FnSpecRo h ro "lk_sf_native_bin_cb"
      (Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64]) 8192 0 := by
  have hconf1 : RoConformsAt lkSfRtLiveMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconf1b : RoConformsAt lkSfAccHookMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfSync : RoConformsAt lkSfSyncMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfMv : RoConformsAt lkSfModeVMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hL1PlainExact : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) (lkSfRtX64Cert.bound f.name) 0 :=
    fun f hf => targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert lkSfRtX64_fns_nodup
        (hwp.hL1Plain ro hconf1 hAddrs) hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun hci => nomatch hci) (fun _ hx => nomatch hx)
        (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
  have hL1PlainSpec : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1280 0 := fun f hf =>
    (hL1PlainExact f hf).mono_bound (lkSfRtX64Cert.bound_le_max f.name)
      (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 :=
    (hL1PlainExact lk_sf_corevm_exec_cb lk_sf_corevm_exec_cb_mem_rtLive).mono_bound
      lkSfCoreVmX64_bound_le_indMv (by change 1024 + 8 ≤ 2 ^ 64; omega)
  have hL1bPlainExt : ∀ p ∈ lkSfAccX64Ext0,
      lkSfRtX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, has, hrs⟩, hble, hfitB⟩ := lkSfX64_hExt1bMem p hp
    rw [← hnm, ← has, ← hrs]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1PlainSpec f hf).mono_bound hble hfitB)
  have hL1bPlainSpec : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1536 0 := fun f hf => by
    have h1bp := (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup
      (hwp.hL1bPlain ro hconf1b hAddrs) (lkSfAccX64PlainCert_code_eq_acc ▸ hinf1b) hlblUniq
      (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk (fun _ => codeSpecOk_lkSfBot)
      hL1bPlainExt lkSfX64_hExt1bEq lkSfX64_hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1bp).mono_bound
      (lkSfAccX64PlainCert.bound_le_max f.name) (by change 1536 + 8 ≤ 2 ^ 64; omega)
  have hL2PlainExt : ∀ p ∈ lkSfTcX64PlainExtBounds,
      (targetNoPostPair x64Target).FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.restrict (frameRoEnv ro (Γplain ro)) lkSfTcX64ExtSigs)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := lkSfX64_hExt2PlainMem p hp
    have hbase : x64Target.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
        (fnSpec_frameRoSpec_of_fnSpecRo hbase))
  have hinf2Plain : lkSfTcX64PlainSccCert.code.IsInfixAt
      ((targetNoPostPair x64Target).mach.prog h) k2 := by
    rw [lkSfTcX64PlainSccCert_code_eq_tc]
    exact hinf2
  have hL2PlainWfChunks : ∀ f ∈ sccChunksFnsTables lkSfTcX64PlainSccCert.chunks, f.Wf := fun f hf =>
    lkSfTcX64PlainBudgetMod_wf f (lkSfTcX64PlainSccCert.fns_eq ▸ hf)
  have hL2PlainSpec : ∀ f ∈ lkSfTcX64PlainBudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 7168 0 := fun f hf => by
    have h2raw := (lkSfTcX64PlainSccCert.fnSpec h (frameRoEnv ro (Γplain ro)) _ hinf2Plain
      hlblUniq lkSfX64_hExtSigs2Nodup lkSfX64_hL2PlainDisjExt lkSfTcX64PlainBudgetMod_wf
      hL2PlainExt lkSfX64_hExt2PlainEq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    obtain ⟨has, hrs⟩ := lkSfTcX64PlainBudgetMod_leg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw)
    have h2ro : x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs)
        (lkSfTcX64PlainSccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed h2src fun xs m_mut Q X hdisj hΓ => by
        have hsem : lkSfTcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m_mut Q
            (fun _ _ _ _ => False) :=
          hwp.hL2PlainRef ro hconfAd hAddrs f hf xs m_mut Q _
            (hwp.hnoexPlain ro _ _ _ _ _ _ _ _ hΓ)
        have hfr := semChunksTables_frame_ro ro.mem lkSfTcX64PlainSccCert.chunks lkSfTcX64ExtSigs
          hL2PlainWfChunks (env_le_unframe_frameRo ro (hwp.hnoexPlain ro))
          f.name f.as f.rs xs m_mut Q (fun _ _ _ _ => False) hsem hdisj
        rw [xpost_false_sep_eq ro.mem] at hfr; exact hfr
    exact h2ro.mono_bound (lkSfTcX64PlainSccCert.bound_le_max f.name)
      (by change 7168 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨preS, sufS, hSyncEq⟩ := lkSfSyncX64PlainCert_sub
  have hSyncExt : ∀ p ∈ lkSfSyncX64PlainExt0,
      lkSfAdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := lkSfX64_hExtSyncMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL2PlainSpec f hf).mono_bound hble hfitB)
  have hSyncSpec : ∀ f ∈ lkSfSyncMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 7424 0 := fun f hf => by
    have hsy := (directCertGen_fnSpecGen_of_fnsOk lkSfSyncX64PlainCert lkSfSyncMod_fns_nodup
      (hwp.hSyncPlain ro hconfSync hAddrs) (list_isInfixAt_of_split hSyncEq hinf3a) hlblUniq
      (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk (fun hci => nomatch hci)
      hSyncExt lkSfX64_hExtSyncEq lkSfX64_hExtSyncDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hsy).mono_bound
      (lkSfSyncX64PlainCert.bound_le_max f.name) (by change 7424 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨preM, sufM, hMvEq⟩ := lkSfModeVX64Cert_sub
  have hMvExt : ∀ p ∈ lkSfModeVX64Ext0,
      lkSfAdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := lkSfX64_hExtModeVMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2PlainSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hSyncSpec f hf).mono_bound hble hfitB
  have hcsMv' : lkSfAdX64Targ.CodeSpecOk h ro (Ψmv ro) lkSfModeVX64Ctx.indBudget 0 :=
    targetNoPostPair_codeSpecOk_iff.mpr (hcsMv hcaOk hCoreVm)
  have hmvRaw := (directCertGen_fnSpecGen_of_fnsOk lkSfModeVX64Cert lkSfModeVMod_fns_nodup
    (hwp.hModeV ro hconfMv hAddrs) (list_isInfixAt_of_split hMvEq hinf3b) hlblUniq
    (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk (fun _ => hcsMv')
    hMvExt lkSfX64_hExtModeVEq lkSfX64_hExtModeVDisj lk_sf_mode_v_cb_mem_modeVMod).2
  have hMvOut : x64Target.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) 8192 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp hmvRaw).mono_bound
      lkSfModeVX64_bound_le_ind1b (by change 8192 + 8 ≤ 2 ^ 64; omega)
  -- Parametric `NativeBinCb` (`≤ 8192 B`), dispatching ALL 6 verified native binaries (`≤ 4096 B`)!
  have hNbExt : ∀ p ∈ lkSfNbX64Ext0,
      lkSfAdX64Targ.FnSpecRo h ro p.1.1 (Γnb ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := lkSfNbX64_hExtMem p hp
    have hplain : x64Target.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
          ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1PlainSpec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bPlainSpec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL2PlainSpec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hSyncSpec f hf).mono_bound hble hfitB
    exact targetNoPostPair_fnSpecRo_iff.mpr
      (fun xs m Q X hspec => hplain xs m Q X (hnbExtAgree p hp xs m Q X hspec))
  have hcsNb : lkSfAdX64Targ.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro multi6VerifiedBins)
      lkSfNbX64Ctx.indBudget 0 := by
    refine targetNoPostPair_codeSpecOk_iff.mpr
      (codeSpecOk_lkSfNativeBins (bins := multi6VerifiedBins) hcaOk fun b hb => ?_)
    dsimp only [multi6VerifiedBins] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
    · exact bvSolve_fnSpecRo_of_infix hinfBv hlblUniq (hpoly _ (by simp [multi6VerifiedBins]))
    · exact cec_fnSpecRo_of_infixes hinfKb hinfCec hlblUniq
        (hpoly _ (by simp [multi6VerifiedBins]))
    · exact cecFd_fnSpecRo_of_infixes hinfKb hinfCec hinfFd hinfFdw hlblUniq
        (hpoly _ (by simp [multi6VerifiedBins]))
    · exact arisca_fnSpecRo_of_infixes hinfKb hinfAr hlblUniq
        (hpoly _ (by simp [multi6VerifiedBins]))
    · exact lrat_fnSpecRo_of_infix hinfLr hlblUniq (hpoly _ (by simp [multi6VerifiedBins]))
    · exact order_fnSpecRo_of_infix hinfOrd hlblUniq (hpoly _ (by simp [multi6VerifiedBins]))
  have hnbRaw := (directCertGen_fnSpecGen_of_fnsOk lkSfNbX64Cert lkSfNativeBin_fns_nodup
    hwpNb hinfNb hlblUniq (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk
    (fun _ => hcsNb) hNbExt lkSfNbX64_hExtEq lkSfNbX64_hExtDisj
    lk_sf_native_bin_cb_mem_mod).2
  have hNbOut : x64Target.FnSpecRo h ro "lk_sf_native_bin_cb"
      (Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64]) 8192 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp hnbRaw).mono_bound
      lkSfMultiNbX64_cb_bound_le_pass1.1 (by change 8192 + 8 ≤ 2 ^ 64; omega)
  exact ⟨hMvOut, hNbOut⟩

/-- **Pass-1 `lk_sf_native_bin_cb` Multi-Binary Realization Theorem (`≤ 8,192 B`, `<= std3`):**
On any built `1,514`-fn `RoCodeImage`, at every 4 KiB-aligned non-wrapping `baseAddr`,
`lk_sf_native_bin_cb` realizes `Γnb ro` within Pass-1 stack budget `8,192 B` dispatching ALL 6
verified native binaries (`bv_solve_bytes_buf`, `cec_check_bytes`, `cec_fd_check_bytes`,
`arisca_check_bytes`, `lrat_check_bytes`, `order_check_unsat_bytes`, each `≤ 4,096 B`)! -/
theorem lkSfMultiBinX64_cb_fnSpecRo
    (img : RoCodeImage) (hbuilt : lkSfMultiX64Built img)
    (Γplain Γnb Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro → LkSfMultiCodeAddrsNonNull ro →
      ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
        ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins)
            g.body xs m P E)
    (hnbExtAgree : ∀ ro p, p ∈ lkSfNbX64Ext0 →
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hpoly : Multi6AlignedSlabIndepHyp)
    (hcsMv : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfMultiRoExports lkSfMultiAllX64Code multi6TableRoDefs
        img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψmv ro) 1024 0)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfMultiRoExports lkSfMultiAllX64Code multi6TableRoDefs
      img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecRo h ro "lk_sf_native_bin_cb"
      (Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64]) 8192 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfMultiRoExports lkSfMultiAllX64Code multi6TableRoDefs
    img hbuilt.1 lkSfMultiAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  obtain ⟨hMultiAddrs, hconfNb, _⟩ :=
    ro_multi_codeAddrs_and_table_of_built hbuilt baseAddr halign hfit
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hinf1, hinf1b, hinf2, hinf3a, hinf3b, hinfNb,
      hinfKb, hinfBv, hinfCec, hinfFd, hinfFdw, hinfAr, hinfLr, hinfOrd⟩ :=
    isInfixAt_multi hprog
  exact (lkSfMultiBinX64_pass1_both hwp (hwpNb ro hconfNb hMultiAddrs) (hnbExtAgree ro)
    hMultiAddrs.1 hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf3a hinf3b hinfNb
    hinfKb hinfBv hinfCec hinfFd hinfFdw hinfAr hinfLr hinfOrd
    (hcsMv baseAddr halign hfit) hpoly).2

/-- **Master End-to-End 2-Pass Multi-Binary `Amd64.Native.byteSemRoRel` Realization (`1,514` fns,
`6` Verified Native Binaries, `<= std3`):**
Statically links `SingleFile` (`899` fns) + `lkSfNativeBinMod` (`16` fns, Pass-1 `≤ 8,192 B`,
inner `indBudget := 4,096 B`) + `multiSolverCert` (`599` deduplicated fns across `bvSolveBufUnit`,
`cecUnit`, `cecFdUnit`, `ariscaUnit`, `lratUnit`, `orderUnit`) into ONE closed x86-64 `RoCodeImage`
with ONE `240`-byte `.data.rel.ro` dispatch table (`multi6TableRoDefs`, `12` relocations), lifting
ALL 5 Pass-2 SingleFile stages (Pass-2 bound `≤ 32,768 B = maxNativeStack`) directly onto REAL
`Amd64.Native.byteSemRoRel`! -/
public theorem lkSfMultiBinX64_spec_byteSemRoRel
    (img : RoCodeImage) (hbuilt : lkSfMultiX64Built img)
    (Γplain Γnb Γ : RoState → Env)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (lkSfModeVAndNbCodeSpec Γplain Γnb)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro → LkSfMultiCodeAddrsNonNull ro →
      ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
        ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro multi6VerifiedBins)
            g.body xs m P E)
    (hnbExtAgree : ∀ ro p, p ∈ lkSfNbX64Ext0 →
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hpoly : Multi6AlignedSlabIndepHyp)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfMultiRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfNbModWithMulti6 ro → LkSfMultiCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro) body
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel dom fn abi post := by
  have hbuildOk := x64_roHostBuildOk {} lkSfMultiRoExports lkSfMultiAllX64Code multi6TableRoDefs
    img hbuilt.1 lkSfMultiAllX64Code_noBareRel
  have hok := RoImageOk.of_nxValid hbuildOk.nxValid
  have hconfBase := conformingCallRoRel_of_dom_core x64Machine rfl x64LowInitOk
    (extAddr := fun _ => none) (abi := abi) (maxBytes := maxNativeArenaBytes)
    hok.code_le_ro hok.ro_le_size hok.size_lt (hok.entry_ok fn hfn) (Nat.le_refl _)
  have hconfEx : HostConfExRoRel x64Machine img (fun _ => none) fn abi dom maxNativeStack :=
    fun ins hdom => hconfBase ins (hdomArena ins hdom)
  refine hbuildOk.lift_roRel (bound := lkSfAdX64Cert.bound fn) (nX := 0)
    (Nat.le_trans (lkSfAdX64Cert.bound_le_max fn) (Nat.le_refl 32768)) hsw hconfEx
    fun baseAddr halign hfit => ?_
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  let h := x64RoHostOfBuild {} lkSfMultiRoExports lkSfMultiAllX64Code multi6TableRoDefs
    img hbuilt.1 baseAddr
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  obtain ⟨hMultiAddrs, hconfNb, _⟩ :=
    ro_multi_codeAddrs_and_table_of_built hbuilt baseAddr halign hfit
  have hAddrs : LkSfCodeAddrsNonNull ro := hMultiAddrs.1
  have hconf1 : RoConformsAt lkSfRtLiveMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconf1b : RoConformsAt lkSfAccHookMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconf3a : RoConformsAt lkSfIndLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _,
      hinf1, hinf1b, hinf2, hinf3a, hinf3b, hinfNb,
      hinfKb, hinfBv, hinfCec, hinfFd, hinfFdw, hinfAr, hinfLr, hinfOrd⟩ :=
    isInfixAt_multi hprog
  -- Pass 1: realize BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb` (`≤ 8,192 B`)!
  obtain ⟨hMv, hNb⟩ := lkSfMultiBinX64_pass1_both hwp (hwpNb ro hconfNb hMultiAddrs)
    (hnbExtAgree ro) hAddrs hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf3a hinf3b hinfNb
    hinfKb hinfBv hinfCec hinfFd hinfFdw hinfAr hinfLr hinfOrd
    (fun hca hcv => lkSf_csMv_of_singleton hca hcv) hpoly
  -- Pass 2 Stage 1 (`L1`, `≤ 1280 B`)
  have hL1Spec : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) 1280 0 := fun f hf => by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert lkSfRtX64_fns_nodup
      (hwp.hL1 ro hconf1 hAddrs) hinf1 hlblUniq
      (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk (fun hci => nomatch hci)
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (lkSfRtX64Cert.bound_le_max f.name)
      (by change 1280 + 8 ≤ 2 ^ 64; omega)
  -- Pass 2 Stage 1b (`L1b`, `indBudget := 8192 B`, dispatching `mode_v_cb` & `native_bin_cb`)
  have hL1bExt : ∀ p ∈ lkSfAccX64Ext0,
      lkSfRtX64Targ.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, has, hrs⟩, hble, hfitB⟩ := lkSfX64_hExt1bMem p hp
    rw [← hnm, ← has, ← hrs]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec f hf).mono_bound hble hfitB)
  have hL1bSpec : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) 8704 0 := fun f hf => by
    have hcs1b' : lkSfRtX64Targ.CodeSpecOk h ro (lkSfModeVAndNbCodeSpec Γplain Γnb ro)
        lkSfAccX64Ctx.indBudget 0 :=
      targetNoPostPair_codeSpecOk_iff.mpr (codeSpecOk_lkSfModeVAndNb hcaOk hMv hNb)
    have h1b := (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64Cert lkSfAccHookMod_fns_nodup
      (hwp.hL1b ro hconf1b hAddrs) hinf1b hlblUniq
      (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk (fun _ => hcs1b')
      hL1bExt lkSfX64_hExt1bEq lkSfX64_hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1b).mono_bound (lkSfAccX64Cert.bound_le_max f.name)
      (by change 8704 + 8 ≤ 2 ^ 64; omega)
  -- Pass 2 Stage 2 (`L2`, `≤ 18432 B` lifted across NON-EMPTY `.data.rel.ro` `ro.mem`)
  have hL2Ext : ∀ p ∈ lkSfTcX64ExtBounds,
      (targetNoPostPair x64Target).FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.restrict (frameRoEnv ro (Γ ro)) lkSfTcX64ExtSigs)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := lkSfX64_hExt2Mem p hp
    have hbase : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
        (fnSpec_frameRoSpec_of_fnSpecRo hbase))
  have hL2WfChunks : ∀ f ∈ sccChunksFnsTables lkSfTcX64SccCert.chunks, f.Wf := fun f hf =>
    lkSfTcX64BudgetMod_wf f (lkSfTcX64SccCert.fns_eq ▸ hf)
  have hL2Spec : ∀ f ∈ lkSfTcX64BudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) 18432 0 := fun f hf => by
    have h2raw := (lkSfTcX64SccCert.fnSpec h (frameRoEnv ro (Γ ro)) _ hinf2 hlblUniq
      lkSfX64_hExtSigs2Nodup lkSfX64_hL2DisjExt lkSfTcX64BudgetMod_wf hL2Ext lkSfX64_hExt2Eq
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    obtain ⟨has, hrs⟩ := lkSfTcX64BudgetMod_leg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw)
    have h2ro : x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs)
        (lkSfTcX64SccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed h2src fun xs m_mut Q X hdisj hΓ => by
        have hsem : lkSfTcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m_mut Q
            (fun _ _ _ _ => False) :=
          hwp.hL2Ref ro hconfAd hAddrs f hf xs m_mut Q _
            (hwp.hnoex ro _ _ _ _ _ _ _ _ hΓ)
        have hfr := semChunksTables_frame_ro ro.mem lkSfTcX64SccCert.chunks lkSfTcX64ExtSigs
          hL2WfChunks (env_le_unframe_frameRo ro (hwp.hnoex ro))
          f.name f.as f.rs xs m_mut Q (fun _ _ _ _ => False) hsem hdisj
        rw [xpost_false_sep_eq ro.mem] at hfr; exact hfr
    exact h2ro.mono_bound (lkSfTcX64SccCert.bound_le_max f.name)
      (by change 18432 + 8 ≤ 2 ^ 64; omega)
  -- Pass 2 Stage 3a (`L3a`, `≤ 22528 B`)
  have hL3aExt : ∀ p ∈ lkSfIndX64Ext0,
      lkSfAdX64Targ.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := lkSfX64_hExt3aMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2Spec f hf).mono_bound hble hfitB
  have hSplit3a : lkSfIndLayerMod.fns =
      lkSfIndHelperSrc_fns ++ (lkInd_fns ++ lkIndNested_fns ++ lkSfAddIndSrc_fns) := by
    dsimp only [lkSfIndLayerMod, lkSfIndLayer_fns]; simp only [List.append_assoc]
  have hL3aSpec : ∀ f ∈ lkSfIndLayerMod.fns,
      x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) 22528 0 := fun f hf => by
    have h3a := (directCertGen_split_fnSpecGen lkSfIndX64Cert hSplit3a lkSfIndX64_fns_nodup
      (hwp.hL3aPre ro hconf3a hAddrs) (hwp.hL3aPost ro hconf3a hAddrs) hinf3a hlblUniq
      (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk
      (fun hPre _ => targetNoPostPair_codeSpecOk_iff.mpr (lkSf_cs3a_of_indCbs hcaOk
        fun g hg => (targetNoPostPair_fnSpecRo_iff.mp
          (hPre g (lkSfIndCbFns_sub_helpers g hg))).mono_bound
          (lkSfIndCbX64_bounds g hg) (by change 19456 + 8 ≤ 2 ^ 64; omega)))
      hL3aExt lkSfX64_hExt3aEq lkSfX64_hExt3aDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h3a).mono_bound (lkSfIndX64Cert.bound_le_max f.name)
      (by change 22528 + 8 ≤ 2 ^ 64; omega)
  -- Pass 2 Stage 3b (`L3b`, `≤ 32,768 B = maxNativeStack`)
  have hL3bExt : ∀ p ∈ lkSfAdX64Ext0,
      lkSfAdX64Targ.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := lkSfX64_hExt3bMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1Spec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2Spec f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL3aSpec f hf).mono_bound hble hfitB
  have hSplit3b : lkSfAdLayerMod.fns =
      lkSfAdCbSrc_fns ++ (lkAddDecl_fns ++ lkSfModeVSrc_fns ++ lkSfEntrySrc_fns) := by
    dsimp only [lkSfAdLayerMod, lkSfAdLayer_fns]; simp only [List.append_assoc]
  have hAddInd3b : x64Target.FnSpecRo h ro "lk_sf_ad_add_inductive"
      (Γ ro "lk_sf_ad_add_inductive" lk_sf_ad_add_inductive.as lk_sf_ad_add_inductive.rs)
      24576 0 :=
    (hL3aSpec lk_sf_ad_add_inductive lk_sf_ad_add_inductive_mem_indLayer).mono_bound
      (by omega) (by change 24576 + 8 ≤ 2 ^ 64; omega)
  have hCoreVm3b : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 24576 0 :=
    (hL1Spec lk_sf_corevm_exec_cb lk_sf_corevm_exec_cb_mem_rtLive).mono_bound
      (by omega) (by change 24576 + 8 ≤ 2 ^ 64; omega)
  have hMv3b : x64Target.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) 24576 0 :=
    hMv.mono_bound (by omega) (by change 24576 + 8 ≤ 2 ^ 64; omega)
  have hfnSpecNp := (directCertGen_split_fnSpecGen lkSfAdX64Cert hSplit3b lkSfAdX64_fns_nodup
    (hwp.hL3bPre ro hconfAd hAddrs) (hwp.hL3bPost ro hconfAd hAddrs) hinf3b hlblUniq
    (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk
    (fun hPre _ => targetNoPostPair_codeSpecOk_iff.mpr (lkSf_cs3b_of_adCbs hcaOk
      (fun g hg => (targetNoPostPair_fnSpecRo_iff.mp (hPre g hg)).mono_bound
        (lkSfAdCbX64_bounds g hg) (by change 24576 + 8 ≤ 2 ^ 64; omega))
      hAddInd3b hCoreVm3b hMv3b))
    hL3bExt lkSfX64_hExt3bEq lkSfX64_hExt3bDisj hmemFn).2
  have hfnSpec := targetNoPostPair_fnSpecGen_iff.mp hfnSpecNp
  exact ⟨_, hfnSpec, fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
    hwp.hbody hmemFn ro hconfAd hAddrs _ m _
      (hbodySpec ro hconfNb hMultiAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj)⟩

/-! ## 8. Axiom Audit (`<= std3`, `0` `sorry`, `0` Custom Axioms) -/

theorem lkSfMultiBinX64Emit_std3_bundle : True := by
  let _ := @lkSfNbX64_hExtDisj
  let _ := @lkSfMultiBin_1514_namesNodup
  let _ := @multiSolver_disjoint_lkSfAndNb
  let _ := @lkSfMultiBin_total_fns
  let _ := @multiSolverMod_fns_length
  let _ := @multiSolverCert_bound_le
  let _ := @lkSfMultiNbX64_cb_bound_le_pass1
  let _ := @multiSolverCert_code_split
  let _ := @multiSolverCert_abiClean
  let _ := @multiSolverCert_noBareRel
  let _ := @lkSfMultiAllX64Code_abiClean
  let _ := @lkSfMultiAllX64Code_noBareRel
  let _ := @lkSfMultiRoExports_nodup
  let _ := @LkSfMultiCodeAddrsNonNull
  let _ := @ro_multi_codeAddrs_and_table_of_built
  let _ := @bvSolve_fnSpecRo_of_infix
  let _ := @cec_fnSpecRo_of_infixes
  let _ := @cecFd_fnSpecRo_of_infixes
  let _ := @arisca_fnSpecRo_of_infixes
  let _ := @lrat_fnSpecRo_of_infix
  let _ := @order_fnSpecRo_of_infix
  let _ := @Multi6AlignedSlabIndepHyp
  let _ := @lkSfMultiBinX64_cb_fnSpecRo
  let _ := @lkSfMultiBinX64_spec_byteSemRoRel
  let _ := @bvSolve_nonvacuous_empty
  let _ := @cec_nonvacuous_empty
  let _ := @cecFd_nonvacuous_empty
  let _ := @arisca_nonvacuous_empty
  let _ := @lrat_nonvacuous_empty
  let _ := @lkSfArenaEntrySym_mem_lkSfMultiRoExports
  let _ := @order_nonvacuous_unaligned1
  trivial

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfMultiBinX64Emit_std3_bundle
  , ``lkSfArenaEntrySym_mem_lkSfMultiRoExports
  , ``lkSfMultiBin_1514_namesNodup
  , ``multiSolver_disjoint_lkSfAndNb
  , ``lkSfMultiBin_total_fns
  , ``multiSolverMod_fns_length
  , ``multiSolverCert_bound_le
  , ``lkSfMultiNbX64_cb_bound_le_pass1
  , ``multiSolverCert_abiClean
  , ``multiSolverCert_noBareRel
  , ``lkSfMultiAllX64Code_abiClean
  , ``lkSfMultiAllX64Code_noBareRel
  , ``lkSfMultiRoExports_nodup
  , ``ro_multi_codeAddrs_and_table_of_built
  , ``bvSolve_fnSpecRo_of_infix
  , ``cec_fnSpecRo_of_infixes
  , ``cecFd_fnSpecRo_of_infixes
  , ``arisca_fnSpecRo_of_infixes
  , ``lrat_fnSpecRo_of_infix
  , ``order_fnSpecRo_of_infix
  , ``lkSfMultiBinX64_cb_fnSpecRo
  , ``lkSfMultiBinX64_spec_byteSemRoRel
  ]

#assert_std3 lkSfMultiBinX64Emit_std3_bundle
#assert_std3 lkSfNbX64_hExtDisj
#assert_std3 lkSfModeVAndNbCodeSpec

end LeanQbeTest.T.Lk4fSingleFileMultiBinX64Emit
