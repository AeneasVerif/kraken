/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertGen
public import LeanQbe.T.MainCertProof
public import LeanQbe.T.FlatLemmas
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
public import LeanQbeTest.T.Lk4fSfV4X64IndPlan
public import LeanQbeTest.T.Lk4fSfV4X64Cert
public import LeanQbeTest.T.Lk4fSfV4DeepX64Cert
public import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
public import LeanQbeTest.T.Lk4fSfV4DeepX64Img
public import LeanQbeTest.T.Lk3cFullKernelAssemble
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.RealizeRo
meta import LeanQbe.T.Examples.LeanKernel.FullKernelElf
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdCert
meta import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Lk4fSfV4X64IndPlan
meta import LeanQbeTest.T.Lk4fSfV4X64Cert
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Cert
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Emit
meta import LeanQbeTest.T.Lk4fSfV4DeepX64Img
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile Stage-4 Real-Repo `8 MiB` Cert & `1,598`-Fn `RoCodeImage` (`Lk4fSfV4RepoX64Cert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, zero proof-holes, zero heartbeat bumps:
1. Certifies ONLY the `+9` newly authored `KernelV4Repo` delta functions (`lkSfV4RepoX64Cert`,
   `CompileCtx.roInd [] [] ["lk_sf_corevm_exec_cb"] 8257536`, `maxBound = 8_388_608`), reusing
   `100%` of the `1,589` pre-certified `Lk4fSfV4DeepX64*` functions (`99.4%` reused).
2. Appends those `+9` functions to `lkSfV4DeepMultiBinX64CodeComp` (`1,598` fns total, `144`
   exports) and assembles + checks the closed `8 MiB` x86-64 `RoCodeImage` against
   `lkSfV4RepoMultiBinRoDefs` (`16 MiB` Kissat `.data.rel.ro` `maxWorkCap`, `12` relocations,
   `nxValid`, `relocsValid true`, `checkRoImgConformsAt`, `checkCodeOffsetsPosGen`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV4RepoX64Cert

open LeanQbe.T LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.ImageCheck
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4Core
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Deep
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV4Repo
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
open LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
open LeanQbeTest.T.Lk4fSfV4X64IndPlan
open LeanQbeTest.T.Lk4fSfV4X64Cert
open LeanQbeTest.T.Lk4fSfV4DeepX64Cert
open LeanQbeTest.T.Lk4fSfV4DeepX64Emit
open LeanQbeTest.T.Lk4fSfV4DeepX64Img

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV4RepoX64Cert"

public section

/-! ## 1. `9`-Fn `KernelV4Repo` Delta `DirectCertGen` Cert (`<= 8 MiB`) -/

/-- Every function in `lkSfV4RepoLayerMod` is well-formed (`Fn.Wf`). -/
theorem lkSfV4RepoLayerMod_fns_wf : ∀ f ∈ lkSfV4RepoLayerMod.fns, f.Wf :=
  lkSfV4RepoSrc_fns_wf

/-- The sole `.fnAddr` symbol taken by `lkSfV4RepoLayerMod` (`lk_sf_corevm_exec_cb`). -/
@[expose] def lkSfV4RepoFnAddrSyms : List Sym :=
  ["lk_sf_corevm_exec_cb"]

/-- `CompileCtx.roInd` context for `lkSfV4RepoLayerMod` (`indBudget = 8_257_536`). -/
@[expose] def lkSfV4RepoX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] lkSfV4RepoFnAddrSyms 8257536

/-- Per-extern stack bound map for `lkSfV4RepoLayerMod`. -/
@[expose] def lkSfV4RepoBoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfV3DecSrc_fns.map Fn.name).contains nm then 2048
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 4063232
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 8126464
  else if (lkSfV2NbHelper_fns.map Fn.name).contains nm then 8192
  else if (lkSfV3HfDriver_fns.map Fn.name).contains nm then
    (lkSfV3HfDriverX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536
  else if (lkSfV4Own_fns.map Fn.name).contains nm then
    (lkSfV4OwnX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536
  else if (lkSfV4DeepPre_fns.map Fn.name).contains nm then 8257536
  else if (lkSfV4DeepDrv_fns.map Fn.name).contains nm then
    (lkSfV4DeepDrvX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536
  else (lkSfV2AdX64AllBnds.find? (·.1 == nm)).map (·.2) |>.getD 8257536

/-- External signature-and-bound environment for `lkSfV4RepoLayerMod`. -/
@[expose] def lkSfV4RepoX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr
      (mkSfExtBoundsBy x64LegalTarget lkSfV4RepoLayerExterns lkSfV4RepoBoundOf)

run_cmd do
  let ns := `LeanQbeTest.T.Lk4fSfV4RepoX64Cert
  emitDirectPlan "lkSfV4RepoX64" ``lkSfV2AdX64Isa ``lkSfV4RepoX64Ctx
    ``lkSfV4RepoX64Ext0 (Lean.mkConst ``lkSfV4RepoLayerExterns)
    lkSfV2AdX64Isa lkSfV4RepoX64Ctx 8 lkSfV4RepoX64Ext0
    lkSfV4RepoSrc_fns 8388608 5
  emitDirectShard ns "lkSfV4RepoX64" ``lkSfV4RepoX64Ctx ``lkSfV2AdX64Isa 8
    (List.range 9)
  emitDirectAssemble ns "lkSfV4RepoX64" (fun _ => ns)
    ``lkSfV2AdX64Targ ``lkSfV4RepoX64Ctx ``lkSfV2AdX64Isa ``lkSfV4RepoX64Ext0
    ``lkSfV4RepoLayerMod ``lkSfV4RepoLayerMod_fns_wf 8 8388608 [(0, 5), (5, 9)]

/-- Exact bound lookup equation for `lkSfV4RepoX64Cert`. -/
theorem lkSfV4RepoX64Cert_bound_eq (nm : Sym) :
    lkSfV4RepoX64Cert.bound nm = (lookupFnBound lkSfV4RepoX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV4RepoX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

/-- All `9` `KernelV4Repo` x86-64 directives satisfy `abiClean`. -/
theorem lkSfV4RepoX64Code_abiClean : abiClean lkSfV4RepoX64AllCode = true := by
  have h0 : abiClean lkSfV4RepoX64_g0_code = true := by t_kernel_rfl
  have h1 : abiClean lkSfV4RepoX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_abiClean_append _ _ h0 h1

/-- All `9` `KernelV4Repo` x86-64 directives satisfy `noBareRelLabelProg`. -/
theorem lkSfV4RepoX64Code_noBareRel : noBareRelLabelProg lkSfV4RepoX64AllCode = true := by
  have h0 : noBareRelLabelProg lkSfV4RepoX64_g0_code = true := by t_kernel_rfl
  have h1 : noBareRelLabelProg lkSfV4RepoX64_g1_code = true := by t_kernel_rfl
  exact lkSfV2AdX64_noBareRel_append _ _ h0 h1

/-! ## 2. Closed `1,598`-Fn `8 MiB` Computable `RoCodeImage` (`16 MiB` Kissat Cap) -/

/-- Complete `144`-symbol export table (`135` `KernelV4Deep` + `9` `KernelV4Repo` syms). -/
@[expose] def lkSfV4RepoMultiBinRoExports : List Sym :=
  lkSfV4DeepMultiBinRoExports ++ lkSfV4RepoPublicSyms

/-- All `144` exported symbols are pairwise distinct. -/
theorem lkSfV4RepoMultiBinRoExports_nodup : lkSfV4RepoMultiBinRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfV4RepoMultiBinRoExports = true)

/-- Bit-exact computable `1,598`-fn x86-64 directive stream (`999` `KernelV4Repo` + `599`
6-solver fns). -/
@[expose] def lkSfV4RepoMultiBinX64CodeComp : List Kraken.X64.Directive :=
  lkSfV4DeepMultiBinX64CodeComp ++ lkSfV4RepoX64AllCode

end

#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  match assembleX64RoCodeImage {} lkSfV4RepoMultiBinRoExports
      lkSfV4RepoMultiBinX64CodeComp lkSfV4RepoMultiBinRoDefs with
  | Except.error e =>
      throwError "assembleX64RoCodeImage failed on 1598-fn Stage-4 real-repo image: {e}"
  | Except.ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfV4RepoMultiBinRoExports with
    | Except.error e => throwError "CodeImage.checkValid failed: {e}"
    | Except.ok _ => pure ()
    if !img.nxValid lkSfV4RepoMultiBinRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !img.relocsValid true then
      throwError "RoCodeImage.relocsValid true failed"
    if !checkRoImgConformsAt img lkSfV4RepoMultiBinRoDefs then
      throwError "checkRoImgConformsAt failed on lkSfV4RepoMultiBinRoDefs"
    if !checkCodeOffsetsPosGen img lkSfV4DeepAllFnAddrSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV4DeepAllFnAddrSyms"
    if !checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms then
      throwError "checkCodeOffsetsPosGen failed on lkSfV2MultiBinExtraCodeSyms"
    if img.roRelocs.length != 12 then
      throwError "expected 12 .data.rel.ro relocs, got {img.roRelocs.length}"
    IO.println s!"Lk4fSfV4RepoX64Cert OK: 1598 fns (6 solvers, Kissat maxWorkCap=16MiB, \
      144 exports, text={img.text.size}B, code={img.codeSize}B, \
      rodataOff={img.rodataOff}B, roRelocs={img.roRelocs.length}, asm={t1 - t0}ms)"

/-! ## 3. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV4RepoLayerMod_fns_wf
#assert_std3 lkSfV4RepoFnAddrSyms
#assert_std3 lkSfV4RepoX64Ctx
#assert_std3 lkSfV4RepoBoundOf
#assert_std3 lkSfV4RepoX64Ext0
#assert_std3 lkSfV4RepoX64Cert
#assert_std3 lkSfV4RepoX64Cert_code_eq
#assert_std3 lkSfV4RepoX64Cert_bound_eq
#assert_std3 lkSfV4RepoX64Code_abiClean
#assert_std3 lkSfV4RepoX64Code_noBareRel
#assert_std3 lkSfV4RepoMultiBinRoExports
#assert_std3 lkSfV4RepoMultiBinRoExports_nodup
#assert_std3 lkSfV4RepoMultiBinX64CodeComp

end LeanQbeTest.T.Lk4fSfV4RepoX64Cert
