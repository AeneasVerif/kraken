/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit
public import LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
public import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
public import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
import LeanQbeTest.T.Lk4fSfV3HighFuelX64Link
import LeanQbe.T.MainCertGen
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainLinkScc
import LeanQbe.T.FlatLemmas
import LeanQbe.T.RodataLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.Logic.MemLemmas
import Kraken.Separation
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
meta import LeanQbeTest.T.Lk4fSfV3HighFuelX64Link
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V3-HighFuel + 6-Solver `8 MiB` Realization (`Lk4fSfV3HighFuelX64Emit`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `sorry`, `0` `maxHeartbeats`:
links ALL **`1,534`** functions (`935` `KernelV3HighFuel` fns = `886` reused + `+49`
V3Nested/V3Opaque/V3HighFuel delta fns, PLUS `599` deduplicated 6-solver fns) with the
`6`-entry `.data.rel.ro` dispatch table (`lk_sf_native_bin_table`, `lk_sf_native_bin_count = 6`)
and baked-in `2,018 B` `mv_kissat` into a single `8 MiB` x86-64 `RoCodeImage` and proves the
master end-to-end 2-pass realization theorem `lkSfV3HighFuelMultiBinX64_spec_byteSemRoRel8M` on
`Amd64.Native.byteSemRoRel8M` (`maxNativeStack8M = 8_388_608`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.AsmV2.ImageCheck LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Engine
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.DecodeV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV3Nested
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3Opaque
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV3HighFuel
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbeTest.T.Lk3cFullKernelMeta LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcAbi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2MultiBinX64Solvers
open LeanQbeTest.T.Lk4fSfV2MultiBinX64Emit LeanQbeTest.T.Lk4fSfV3BudgetX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedPlan
open LeanQbeTest.T.Lk4fSfV3HighFuelX64NestedCert LeanQbeTest.T.Lk4fSfV3HighFuelX64Cert
open LeanQbeTest.T.Lk4fSfV3HighFuelX64Link

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV3HighFuelX64Emit"

private local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkGen lkSfV2AdX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkTables (targetNoPostPair x64Target) :=
  lkSfV2TcX64PostPairOkTables

public section

/-! ## 1. Exports, `.rodata` / `.data.rel.ro`, `1,534`-Fn Stream & Built Predicate -/

/-- All `14` Stage-3 + V3Opaque + V3HighFuel `.fnAddr` indirect-call callbacks (`4` `lk_sf_v3_ad_*`
+ `lk_sf_v3_add_inductive_budget` + `4` `lk_sf_v3o_ad_*` + `lk_sf_v3n_add_inductive_budget` +
`4` `lk_sf_v3hf_ad_*`). -/
@[expose] def lkSfV3HfNewFnAddrSyms : List Sym :=
  [ "lk_sf_v3_ad_check", "lk_sf_v3_ad_ensure_sort", "lk_sf_v3_ad_is_prop"
  , "lk_sf_v3_ad_is_def_eq", "lk_sf_v3_add_inductive_budget"
  , "lk_sf_v3o_ad_check", "lk_sf_v3o_ad_ensure_sort", "lk_sf_v3o_ad_is_prop"
  , "lk_sf_v3o_ad_is_def_eq", "lk_sf_v3n_add_inductive_budget"
  , "lk_sf_v3hf_ad_check", "lk_sf_v3hf_ad_ensure_sort", "lk_sf_v3hf_ad_is_prop"
  , "lk_sf_v3hf_ad_is_def_eq" ]

/-- All `21` `.fnAddr` indirect-call callbacks (`7` V2 + `14` Stage-3/Opaque/HighFuel). -/
@[expose] def lkSfV3HighFuelAllFnAddrSyms : List Sym :=
  lkSfV2AllFnAddrSyms ++ lkSfV3HfNewFnAddrSyms

/-- Complete `92`-symbol export table (`38` V2 multi-bin + `22` V3 + `7` V3/V3o callbacks +
`12` V3Opaque + `13` V3HighFuel). -/
@[expose] def lkSfV3HighFuelMultiBinRoExports : List Sym :=
  lkSfV2MultiBinRoExports ++ lkSfV3PublicSyms ++
  [ "lk_sf_v3_alloc_tc_budget", "lk_sf_v3_add_inductive_budget"
  , "lk_sf_v3o_alloc_tc", "lk_sf_v3o_ad_check", "lk_sf_v3o_ad_ensure_sort"
  , "lk_sf_v3o_ad_is_prop", "lk_sf_v3o_ad_is_def_eq" ] ++
  lkSfV3OpaquePublicSyms ++ lkSfV3HighFuelPublicSyms

/-- All `92` exported symbols are pairwise distinct. -/
theorem lkSfV3HighFuelMultiBinRoExports_nodup : lkSfV3HighFuelMultiBinRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfV3HighFuelMultiBinRoExports = true)

/-- Every `.fnAddr` callback symbol is present in `lkSfV3HighFuelMultiBinRoExports`. -/
theorem lkSfV3HighFuelAllFnAddrSyms_sub_roExports :
    ∀ s ∈ lkSfV3HighFuelAllFnAddrSyms, s ∈ lkSfV3HighFuelMultiBinRoExports := by
  have hchk : lkSfV3HighFuelAllFnAddrSyms.all
      (fun s => lkSfV3HighFuelMultiBinRoExports.contains s) = true := by t_kernel_rfl
  intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

/-- Every extra code symbol (`3` accelerator hooks + `6` solvers) is exported. -/
theorem lkSfV3HighFuelExtraCodeSyms_sub_roExports :
    ∀ s ∈ lkSfV2MultiBinExtraCodeSyms, s ∈ lkSfV3HighFuelMultiBinRoExports := by
  have hchk : lkSfV2MultiBinExtraCodeSyms.all
      (fun s => lkSfV3HighFuelMultiBinRoExports.contains s) = true := by t_kernel_rfl
  intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

/-- Non-null code-address witnesses for ALL `21` `.fnAddr` callbacks (`7` V2 + `14` V3/V3o/V3hf),
all `3` V2 accelerator hooks, and all `6` statically linked verified 3-`ByteArray` solvers. -/
@[expose] def LkSfV3HighFuelMultiBinCodeAddrsNonNull (ro : RoState) : Prop :=
  LkSfV2MultiBinCodeAddrsNonNull ro ∧
  ∀ s ∈ lkSfV3HfNewFnAddrSyms, ∃ p, ro.codeAddr s = some p ∧ p ≠ 0#64

/-- Complete `.rodata` + `.data.rel.ro` definitions (`6`-entry `lk_sf_native_bin_table` +
`lk_sf_native_bin_count = 6` + baked-in `2,018 B` `mv_kissat`). -/
@[expose] def lkSfV3HighFuelMultiBinRoDefs : List RodataDef :=
  lkSfV2MultiBinRoDefs

/-- Full V3-high-fuel module carrying `lkSfV3HighFuelMultiBinRoDefs`. -/
@[expose] def lkSfV3HighFuelMultiBinMod : LeanQbe.T.Module :=
  lkSfV3HighFuelFullModWithRodata "lk_sf_native_bin_table" multi6TableEntries

/-- Complete `1,534`-fn function list in exact topological emission order (`935` V3-high-fuel
kernel fns + `599` deduplicated 6-solver fns). -/
def lkSfV3HighFuelMultiBinAllFns : List Fn :=
  lkSfRtLiveMod.fns ++ lkSfV3DecMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
  lkSfV2NbHelperMod.fns ++ lkSfV3AdPre12Mod.fns ++ lkSfV3IndTcWrapMod.fns ++
  lkSfV3AdMid23Mod.fns ++ lkSfV3IndEntryMod.fns ++ lkSfV3NestedMod.fns ++
  lkSfV3GuardCbMod.fns ++ lkSfV3HfCbMod.fns ++ lkSfV3AdPost68Mod.fns ++
  lkSfV3OwnEntry10Mod.fns ++ lkSfV3HfDriverMod.fns ++ lkSfV2MultiSolverFns

/-- Complete `1,534`-fn x86-64 directive stream (`1,485` reused fns + `49` V3hf delta fns). -/
noncomputable def lkSfV3HighFuelMultiBinAllX64Code : List x64Target.Directive :=
  lkSfRtX64AllCode ++ lkSfV3DecX64Cert.code ++ lkSfAccX64AllCode ++ lkSfV2TcX64AllCode ++
  lkSfV2NbHelperX64AllCode ++ lkSfV3AdPre12X64AllCode ++ lkSfV3IndTcWrapX64Cert.code ++
  lkSfV3AdMid23X64AllCode ++ lkSfV3IndEntryX64Cert.code ++ lkSfV3NestedX64AllCode ++
  lkSfV3GuardCbX64Cert.code ++ lkSfV3HfCbX64AllCode ++ lkSfV3AdPost68X64AllCode ++
  lkSfV3OwnEntry10X64AllCode ++ lkSfV3HfDriverX64AllCode ++
  lkSfV2BvSolveFlatCode ++ lkSfV2MultiSolverTailCode

/-- Exact equality rewriting `lkSfV3HighFuelMultiBinAllX64Code` into its `17` certified
directive segments. -/
theorem lkSfV3HighFuelMultiBinAllX64Code_eq_certs :
    lkSfV3HighFuelMultiBinAllX64Code =
      @List.append x64Target.Directive
        (@List.append x64Target.Directive
          (@List.append x64Target.Directive
            (@List.append x64Target.Directive
              (@List.append x64Target.Directive
                (@List.append x64Target.Directive
                  (@List.append x64Target.Directive
                    (@List.append x64Target.Directive
                      (@List.append x64Target.Directive
                        (@List.append x64Target.Directive
                          (@List.append x64Target.Directive
                            (@List.append x64Target.Directive
                              (@List.append x64Target.Directive
                                (@List.append x64Target.Directive
                                  (@List.append x64Target.Directive
                                    (@List.append x64Target.Directive
                                      lkSfRtX64Cert.code lkSfV3DecX64Cert.code)
                                    lkSfV2AccX64Cert.code)
                                  lkSfV2TcX64SccCert.code)
                                lkSfV2NbHelperX64Cert.code)
                              lkSfV3AdPre12X64Cert.code)
                            lkSfV3IndTcWrapX64Cert.code)
                          lkSfV3AdMid23X64Cert.code)
                        lkSfV3IndEntryX64Cert.code)
                      lkSfV3NestedX64Cert.code)
                    lkSfV3GuardCbX64Cert.code)
                  lkSfV3HfCbX64Cert.code)
                lkSfV3AdPost68X64Cert.code)
              lkSfV3OwnEntry10X64Cert.code)
            lkSfV3HfDriverX64Cert.code)
          NativeBvSolve.bvSolveNativeCert.code)
        lkSfV2MultiSolverTailCode := by
  dsimp only [lkSfV3HighFuelMultiBinAllX64Code, lkSfV2BvSolveFlatCode]
  rw [lkSfRtX64Cert_code_eq, lkSfV2AccX64Cert_code_eq_acc, lkSfV2TcX64SccCert_code_eq,
    lkSfV2NbHelperX64Cert_code_eq, lkSfV3AdPre12X64Cert_code_eq,
    lkSfV3AdMid23X64Cert_code_eq, lkSfV3NestedX64Cert_code_eq,
    lkSfV3HfCbX64Cert_code_eq, lkSfV3AdPost68X64Cert_code_eq,
    lkSfV3OwnEntry10X64Cert_code_eq, lkSfV3HfDriverX64Cert_code_eq,
    NativeBvSolve.bvSolveCode_eq_flatten]
  rfl

/-- All-6-conjuncts build predicate for the closed `1,534`-fn V3-high-fuel NX `RoCodeImage`. -/
@[expose] def lkSfV3HighFuelMultiBinX64Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkSfV3HighFuelMultiBinRoExports lkSfV3HighFuelMultiBinAllX64Code
      lkSfV3HighFuelMultiBinRoDefs = .ok img ∧
  img.toCodeImage.checkValid lkSfV3HighFuelMultiBinRoExports = .ok img.toCodeImage ∧
  img.nxValid lkSfV3HighFuelMultiBinRoExports = true ∧
  checkRoImgConformsAt img lkSfV3HighFuelMultiBinRoDefs = true ∧
  checkCodeOffsetsPosGen img lkSfV3HighFuelAllFnAddrSyms = true ∧
  checkCodeOffsetsPosGen img lkSfV2MultiBinExtraCodeSyms = true

/-! ## 2. Pairwise-Distinct `1,534` Names, `abiClean`, & `noBareRelLabelProg` -/

private noncomputable def v3hfMulti1534NamesFlat : List String :=
  lkSfRtX64AllFlat.map TFlatFn.name ++ v3hfDecSigsLit.map Prod.fst ++
  lkSfV2AccX64AllFlat.map TFlatFn.name ++ lkSfTcEngine_fns.map Fn.name ++
  lkSfV2NbHelperX64AllFlat.map TFlatFn.name ++ lkSfV3AdPre12X64AllFlat.map TFlatFn.name ++
  v3hfIndTcWrapSigsLit.map Prod.fst ++ lkSfV3AdMid23X64AllFlat.map TFlatFn.name ++
  v3hfIndEntrySigsLit.map Prod.fst ++ lkSfV3NestedX64AllFlat.map TFlatFn.name ++
  v3hfGuardCbSigsLit.map Prod.fst ++ lkSfV3HfCbX64AllFlat.map TFlatFn.name ++
  lkSfV3AdPost68X64AllFlat.map TFlatFn.name ++ lkSfV3OwnEntry10X64AllFlat.map TFlatFn.name ++
  lkSfV3HfDriverX64AllFlat.map TFlatFn.name ++
  NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst ++ lkSfV2MultiSolverTailNames

private def v3hfMulti1534NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfRtLiveMod.fns.map Fn.name ++ lkSfV3DecMod.fns.map Fn.name ++
     lkSfAccHookMod.fns.map Fn.name ++ lkSfTcEngine_fns.map Fn.name ++
     lkSfV2NbHelperMod.fns.map Fn.name ++ lkSfV3AdPre12Mod.fns.map Fn.name ++
     lkSfV3IndTcWrapMod.fns.map Fn.name ++ lkSfV3AdMid23Mod.fns.map Fn.name ++
     lkSfV3IndEntryMod.fns.map Fn.name ++ lkSfV3NestedMod.fns.map Fn.name ++
     lkSfV3GuardCbMod.fns.map Fn.name ++ lkSfV3HfCbMod.fns.map Fn.name ++
     lkSfV3AdPost68Mod.fns.map Fn.name ++ lkSfV3OwnEntry10Mod.fns.map Fn.name ++
     lkSfV3HfDriverMod.fns.map Fn.name ++
     KEmitData.fns.map Fn.name ++ ["bv_solve_bytes_buf"] ++ lkSfV2MultiSolverTailNames)

private theorem v3hfMulti1534Names_eq_flat :
    lkSfV3HighFuelMultiBinAllFns.map Fn.name = v3hfMulti1534NamesFlat := by
  dsimp only [lkSfV3HighFuelMultiBinAllFns, v3hfMulti1534NamesFlat]
  simp only [List.map_append]
  rw [v3hfRt_fns_eq_flat, v3hf_map_name_of_sigs v3hfDec_sigs_eq, v3hfAcc_fns_eq_flat,
    v3hfNb_fns_eq_flat, v3hfPre12_fns_eq_flat, v3hf_map_name_of_sigs v3hfIndTcWrap_sigs_eq,
    v3hfMid23_fns_eq_flat, v3hf_map_name_of_sigs v3hfIndEntry_sigs_eq, v3hfNested_fns_eq_flat,
    v3hf_map_name_of_sigs v3hfGuardCb_sigs_eq, v3hfCb_fns_eq_flat, v3hfPost68_fns_eq_flat,
    v3hfOwnEntry10_fns_eq_flat, v3hfDriver_fns_eq_flat, lkSfV2MultiSolverFns_map_name]
  simp only [List.map_map, List.append_assoc]; rfl

/-- All `1,534` linked function names are pairwise distinct. -/
theorem lkSfV3HighFuelMultiBinAllX64_namesNodup :
    (lkSfV3HighFuelMultiBinAllFns.map Fn.name).Nodup := by
  rw [v3hfMulti1534Names_eq_flat]
  exact nodup_of_left_inv (fun s => v3hfMulti1534NamesBst.lookup s) _ 0 (by t_kernel_rfl)

/-- Exact total linked function count: `935 + 599 = 1,534`. -/
theorem lkSfV3HighFuelMultiBinAllX64_total_fns : lkSfV3HighFuelMultiBinAllFns.length = 1534 := by
  have hlen : v3hfMulti1534NamesFlat.length = 1534 := by t_kernel_rfl
  have hmap := congrArg List.length v3hfMulti1534Names_eq_flat
  simp only [List.length_map] at hmap; omega

/-- Complete `1,534`-fn directive stream satisfies `abiClean`. -/
theorem lkSfV3HighFuelMultiBinAllX64Code_abiClean :
    abiClean lkSfV3HighFuelMultiBinAllX64Code = true := by
  dsimp only [lkSfV3HighFuelMultiBinAllX64Code]
  simp only [abiClean_append, lkSfV2RtX64AllCode_abiClean, lkSfV3DecX64Code_abiClean,
    lkSfV2AccX64AllCode_abiClean, lkSfV2TcX64AllCode_abiClean, lkSfV2NbHelperX64AllCode_abiClean,
    lkSfV3AdPre12X64Code_abiClean, lkSfV3IndTcWrapX64Code_abiClean,
    lkSfV3AdMid23X64Code_abiClean, lkSfV3IndEntryX64Code_abiClean,
    lkSfV3NestedX64Code_abiClean, lkSfV3GuardCbX64Code_abiClean,
    lkSfV3HfCbX64Code_abiClean, lkSfV3AdPost68X64Code_abiClean,
    lkSfV3OwnEntry10X64Code_abiClean, lkSfV3HfDriverX64Code_abiClean,
    lkSfV2BvSolveFlatCode_abiClean, lkSfV2MultiSolverTailCode_abiClean, Bool.and_self]

/-- Complete `1,534`-fn directive stream has zero bare relative labels. -/
theorem lkSfV3HighFuelMultiBinAllX64Code_noBareRel :
    noBareRelLabelProg lkSfV3HighFuelMultiBinAllX64Code = true := by
  dsimp only [lkSfV3HighFuelMultiBinAllX64Code]
  simp only [noBareRelLabelProg_append, lkSfRtX64AllCode_noBareRel, lkSfV3DecX64Code_noBareRel,
    lkSfAccX64AllCode_noBareRel, lkSfV2TcX64AllCode_noBareRel,
    lkSfV2NbHelperX64AllCode_noBareRel, lkSfV3AdPre12X64Code_noBareRel,
    lkSfV3IndTcWrapX64Code_noBareRel, lkSfV3AdMid23X64Code_noBareRel,
    lkSfV3IndEntryX64Code_noBareRel, lkSfV3NestedX64Code_noBareRel,
    lkSfV3GuardCbX64Code_noBareRel, lkSfV3HfCbX64Code_noBareRel,
    lkSfV3AdPost68X64Code_noBareRel, lkSfV3OwnEntry10X64Code_noBareRel,
    lkSfV3HfDriverX64Code_noBareRel, lkSfV2BvSolveFlatCode_noBareRel,
    lkSfV2MultiSolverTailCode_noBareRel, Bool.and_self]

private theorem v3hfRt_fns_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  have h := lkSfV3HighFuelMultiBinAllX64_namesNodup
  dsimp only [lkSfV3HighFuelMultiBinAllFns] at h
  simp only [List.map_append, List.append_assoc] at h
  exact (List.nodup_append.mp h).1

/-! ## 3. Rodata + Non-Null Code-Address Extraction -/

private theorem v3hf_codeAddr_ne_zero_of_check {img : RoCodeImage} {syms : List Sym}
    (hchk : checkCodeOffsetsPosGen img syms = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∀ s ∈ syms, ∃ p : BitVec 64,
      (img.roStateAtWith baseAddr (fun _ => none)).codeAddr s = some p ∧ p ≠ 0#64 := by
  dsimp only [checkCodeOffsetsPosGen] at hchk
  obtain ⟨hszB, hallB⟩ := Bool.and_eq_true _ _ |>.mp hchk
  have hcodeLe : img.codeSize ≤ img.text.size := of_decide_eq_true hszB
  intro s hs; have hall := List.all_eq_true.mp hallB s hs
  cases he : img.entry? s with
  | none => rw [he] at hall; cases hall
  | some off =>
    rw [he] at hall; obtain ⟨h0, hlt⟩ := of_decide_eq_true hall
    refine ⟨baseAddr.toBitVec + BitVec.ofNat 64 off,
      by simp [RoCodeImage.roStateAtWith, RoCodeImage.codeAddrAt, he], fun hz => ?_⟩
    have htn := congrArg BitVec.toNat hz
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at htn
    have hbase : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    have hoff : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
    rw [hbase, hoff, Nat.mod_eq_of_lt (by omega)] at htn; omega

/-- From any built `1,534`-fn V3-high-fuel 6-solver `RoCodeImage`, extracts
`LkSfV3HighFuelMultiBinCodeAddrsNonNull`, `RoConformsAt lkSfV3HighFuelMultiBinMod ro`, and
spatially-disjoint `6`-entry table + count `6` + `2,018 B` `mv_kissat` in `ro.mem`. -/
theorem ro_v3HighFuelMultiBin_codeAddrs_and_rodata_of_built {img : RoCodeImage}
    (hbuilt : lkSfV3HighFuelMultiBinX64Built img)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro ∧ RoConformsAt lkSfV3HighFuelMultiBinMod ro ∧
    ∃ (tblPtr cntPtr mvPtr mvLenPtr : BitVec 64)
      (vals : List NativeBinEntryVal) (hlen : vals.length = 6) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((SfNativeBinTableMem ro multi6VerifiedBins tblPtr ⋆ cell64 cntPtr 6#64) ⋆
        (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem ∧
      (∀ i (hi : i < 6),
        let e := multi6TableEntries[i]'hi; let v := vals[i]'(hlen ▸ hi)
        ro.addr e.roNameSym = some v.trigPtr ∧
        v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
        ro.codeAddr e.fnSym = some v.fnPtr ∧ v.fnPtr ≠ 0#64 ∧
        v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧ v.outLen = 0#64) := by
  intro ro
  have hA := v3hf_codeAddr_ne_zero_of_check hbuilt.2.2.2.2.1 baseAddr hfit
  have hB := v3hf_codeAddr_ne_zero_of_check hbuilt.2.2.2.2.2 baseAddr hfit
  have hSubE : ∀ s ∈ lkSfV2ExtraCodeSyms, s ∈ lkSfV2MultiBinExtraCodeSyms := by
    have hc : lkSfV2ExtraCodeSyms.all
        (fun s => lkSfV2MultiBinExtraCodeSyms.contains s) = true := by t_kernel_rfl
    intro s hs; exact List.contains_iff_mem.mp (List.all_eq_true.mp hc s hs)
  have hAddrs : LkSfV3HighFuelMultiBinCodeAddrsNonNull ro :=
    ⟨⟨⟨fun s hs => hA s (List.mem_append_left _ hs), fun s hs => hB s (hSubE s hs)⟩,
      fun s hs => hB s (List.mem_append_right _ hs)⟩,
     fun s hs => hA s (List.mem_append_right _ hs)⟩
  have hconfV2 : RoConformsAt lkSfV2MultiBinMod ro :=
    (RoImgConformsAt.of_check hbuilt.2.2.2.1) baseAddr halign hfit
  have hconfV3 : RoConformsAt lkSfV3HighFuelMultiBinMod ro := by
    have hro : lkSfV3HighFuelMultiBinMod.rodata = lkSfV2MultiBinMod.rodata := by
      dsimp only [lkSfV3HighFuelMultiBinMod, lkSfV3HighFuelFullModWithRodata,
        lkSfV2MultiBinMod, lkSfV2FullModWithRodata]
    dsimp only [RoConformsAt, Module.roNames] at hconfV2 ⊢
    rw [hro]; exact hconfV2
  obtain ⟨tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
      haTbl, haCnt, haMv, haMvL, hmvLen, hm, hall⟩ :=
    rodataMemAt_extract_v2MultiBinTable_and_builtinMv hconfV2
  refine ⟨hAddrs, hconfV3, tblPtr, cntPtr, mvPtr, mvLenPtr, vals, hlen, R,
    haTbl, haCnt, haMv, haMvL, hmvLen, hm, fun i hi => ?_⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := hall i hi
  have hfnMem : (multi6TableEntries[i]'hi).fnSym ∈ multi6EntrySyms := by
    match i, hi with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ =>
      simp [multi6TableEntries, multi6EntrySyms, VerifiedNativeBin.toTableEntry,
        bvSolveVerifiedBin, cecVerifiedBin, cecFdVerifiedBin, ariscaVerifiedBin,
        lratVerifiedBin, orderVerifiedBin]
    | _ + 6, h => omega
  obtain ⟨_, hpFn, hpNe⟩ := hAddrs.1.2 _ hfnMem
  exact ⟨h1, h2, h3, (Option.some.inj (h3.symm.trans hpFn)) ▸ hpNe, h4, h5⟩

/-! ## 4. Stage-3 High-Fuel Multi-Binary `CodeSpecEnv` & Pass-1 Realization -/

/-- Layer-3b Pass-2 V3-high-fuel multi-binary indirect-call `CodeSpecEnv` (`≤ 8_257_536 B`):
covers ALL `7` V2 callbacks + `5` V3 callbacks + `lk_sf_v3n_add_inductive_budget` + ALL `10`
V3Opaque/V3HighFuel `lkSfV3HfCb_fns` callbacks + ALL `6` verified static 3-`ByteArray` solvers +
`Ψjit`! -/
@[expose] def lkSfV3HighFuelMultiBinAdCodeSpec (Γplain Γ : RoState → Env)
    (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    lkSfV2MultiBinAdCodeSpec Γplain Γ Ψjit ro p as bs xs m Q X ∨
    (∃ g ∈ lkSfV3AdCbSrc_fns, ro.codeAddr g.name = some p ∧
      ∃ (has : g.as = as) (hbs : g.rs = bs), Γ ro g.name g.as g.rs (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v3_add_inductive_budget" = some p ∧
      ∃ (has : lk_sf_v3_add_inductive_budget.as = as)
        (hbs : lk_sf_v3_add_inductive_budget.rs = bs),
        Γ ro "lk_sf_v3_add_inductive_budget"
          lk_sf_v3_add_inductive_budget.as lk_sf_v3_add_inductive_budget.rs
          (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v3n_add_inductive_budget" = some p ∧
      ∃ (has : lk_sf_v3n_add_inductive_budget.as = as)
        (hbs : lk_sf_v3n_add_inductive_budget.rs = bs),
        Γ ro "lk_sf_v3n_add_inductive_budget"
          lk_sf_v3n_add_inductive_budget.as lk_sf_v3n_add_inductive_budget.rs
          (has ▸ xs) m (hbs ▸ Q) X) ∨
    (∃ g ∈ lkSfV3HfCb_fns, ro.codeAddr g.name = some p ∧
      ∃ (has : g.as = as) (hbs : g.rs = bs), Γ ro g.name g.as g.rs (has ▸ xs) m (hbs ▸ Q) X)

private theorem v3hf_codeSpecOk_ad {h : x64Target.mach.Host} {ro : RoState}
    {Γplain Γ : RoState → Env} {Ψjit : RoState → CodeSpecEnv} (hca : x64Target.CodeAddrOk h ro)
    (hV2AdCbs : ∀ g ∈ lkSfV2AdCbSrc_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hV2AddInd : x64Target.FnSpecRo h ro "lk_sf_v2_ad_add_inductive"
      (Γ ro "lk_sf_v2_ad_add_inductive" lk_sf_v2_ad_add_inductive.as
        lk_sf_v2_ad_add_inductive.rs) 8257536 0)
    (hV3AdCbs : ∀ g ∈ lkSfV3AdCbSrc_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hV3AddInd : x64Target.FnSpecRo h ro "lk_sf_v3_add_inductive_budget"
      (Γ ro "lk_sf_v3_add_inductive_budget" lk_sf_v3_add_inductive_budget.as
        lk_sf_v3_add_inductive_budget.rs) 8257536 0)
    (hV3nAddInd : x64Target.FnSpecRo h ro "lk_sf_v3n_add_inductive_budget"
      (Γ ro "lk_sf_v3n_add_inductive_budget" lk_sf_v3n_add_inductive_budget.as
        lk_sf_v3n_add_inductive_budget.rs) 8257536 0)
    (hHfCbs : ∀ g ∈ lkSfV3HfCb_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 8257536 0)
    (hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 8257536 0)
    (hCbCore : x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0) :
    x64Target.CodeSpecOk h ro (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ Ψjit ro) 8257536 0 := by
  intro p as bs xs m Q X hcs s ra R hargs hra hspSt hm
  rcases hcs with hV2 | ⟨g, hg, hp, has, hbs, hG⟩ | ⟨hp, has, hbs, hG⟩ |
    ⟨hp, has, hbs, hG⟩ | ⟨g, hg, hp, has, hbs, hG⟩
  · rcases hV2 with ⟨g, hg, hp, has, hbs, hG⟩ | ⟨hp, has, hbs, hG⟩ | ⟨hp, has, hbs, hG⟩ |
        ⟨hp, has, hbs, hG⟩ | hCb
    · subst has; subst hbs
      exact v3hf_codeSpecOk_singleton hca (hV2AdCbs g hg) hp xs m Q X hG s ra R hargs hra hspSt hm
    · subst has; subst hbs
      exact v3hf_codeSpecOk_singleton hca hV2AddInd hp xs m Q X hG s ra R hargs hra hspSt hm
    · subst has; subst hbs
      exact v3hf_codeSpecOk_singleton hca hAcc hp xs m Q X hG s ra R hargs hra hspSt hm
    · subst has; subst hbs
      exact v3hf_codeSpecOk_singleton hca hCoreVm hp xs m Q X hG s ra R hargs hra hspSt hm
    · have hfn : x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p)
          (fun xs' m' Q' X' => lkSfV2MultiBinCbCoreCodeSpec Ψjit ro p as bs xs' m' Q' X') 4096 0 :=
        fun xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm' =>
          hCbCore p as bs xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm'
      exact (hfn.mono_bound (by omega : 4096 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
        xs m Q X hCb s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact v3hf_codeSpecOk_singleton hca (hV3AdCbs g hg) hp xs m Q X hG s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact v3hf_codeSpecOk_singleton hca hV3AddInd hp xs m Q X hG s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact v3hf_codeSpecOk_singleton hca hV3nAddInd hp xs m Q X hG s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact v3hf_codeSpecOk_singleton hca (hHfCbs g hg) hp xs m Q X hG s ra R hargs hra hspSt hm

private theorem lkSfV3HighFuelMultiBinX64_pass1_core
    {h : x64Target.mach.Host} {ro : RoState} {Γplain : RoState → Env} {Ψjit : RoState → CodeSpecEnv}
    (hnoexPlain : ∀ g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hSyncPlain : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hpolyMulti : ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)
    (hJitOk : x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    (hlblUniq : x64Target.LabelsUnique h) (hroOk : x64Target.RoAddrOk h ro)
    (hcaOk : x64Target.CodeAddrOk h ro)
    {k1 k1b k2 k2nb kPre12 kPost68 kbv ktail : Nat}
    (hinf1 : lkSfRtX64Cert.code.IsInfixAt (x64Target.mach.prog h) k1)
    (hinf1b : lkSfV2AccX64Cert.code.IsInfixAt (x64Target.mach.prog h) k1b)
    (hinf2 : lkSfV2TcX64SccCert.code.IsInfixAt (x64Target.mach.prog h) k2)
    (hinf2nb : lkSfV2NbHelperX64Cert.code.IsInfixAt (x64Target.mach.prog h) k2nb)
    (hinfPre12 : lkSfV3AdPre12X64Cert.code.IsInfixAt (x64Target.mach.prog h) kPre12)
    (hinfPost68 : lkSfV3AdPost68X64Cert.code.IsInfixAt (x64Target.mach.prog h) kPost68)
    (hinfBv : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) kbv)
    (hinfTail : lkSfV2MultiSolverTailCode.IsInfixAt (x64Target.mach.prog h) ktail) :
    x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 ∧
    x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0 := by
  have hL1 : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1280 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v3hfRt_fns_nodup hL1Plain hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) hf).2
      ).mono_bound (lkSfRtX64Cert.bound_le_max f.name) (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hCoreVmPlain : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v3hfRt_fns_nodup hL1Plain hinf1 hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp)
        lk_sf_corevm_exec_cb_mem_rtLive).2).mono_bound
      lkSfCoreVmX64_bound_le_indMv (by change 1024 + 8 ≤ 2 ^ 64; omega)
  have hMulti6 : x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro multi6VerifiedBins) 4096 0 :=
    lkSfV2MultiSolver_codeSpecOk_multi6 hcaOk hlblUniq hinfBv hinfTail hpolyMulti
  have hJit : x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0 := hJitOk hcaOk hCoreVmPlain
  have hcsCbCore : x64Target.CodeSpecOk h ro (lkSfV2MultiBinCbCoreCodeSpec Ψjit ro) 4096 0 := by
    intro p as bs xs m Q X hcs
    rcases hcs with hNb | hJ
    · exact hMulti6 p as bs xs m Q X hNb
    · exact hJit p as bs xs m Q X hJ
  have hExt0Eq : lkSfAccX64Ext0 = lkSfV2AccX64Ext0 := by t_kernel_rfl
  have hL1b : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1536 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup hL1bPlain
        (by rw [lkSfAccX64PlainCert_code_eq_v2Acc]; exact hinf1b) hlblUniq
        (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun p hp => by
          rw [hExt0Eq] at hp; obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := v3hf_hExt1bMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1 g hg).mono_bound hb hfit))
        (by rw [hExt0Eq]; exact v3hf_extEq (List.nodup_append.mp v3hfExt1b_nodup).1)
        (by rw [hExt0Eq]; exact v3hf_extDisj v3hfExt1b_nodup) hf).2).mono_bound
      (lkSfAccX64PlainCert.bound_le_max f.name) (by change 1536 + 8 ≤ 2 ^ 64; omega)
  have hL2PlainWf := v3hf_tcWf (fun f hf => lkSfV2TcX64PlainBudgetMod_fns_flat_eq ▸ hf)
  have hL2PlainLeg := v3hf_tcLeg (fun f hf => lkSfV2TcX64PlainBudgetMod_fns_flat_eq ▸ hf)
  have hL2 : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3932160 0 := fun f hf => by
    have h2raw := (lkSfV2TcX64PlainSccCert.fnSpec h (frameRoEnv ro (Γplain ro)) _
      (by rw [lkSfV2TcX64PlainSccCert_code_eq_tc]; exact hinf2) hlblUniq
      (List.nodup_append.mp v3hfL2AndExt_nodup).2.1
      (by
        rw [lkSfV2TcX64PlainBudgetMod_fns_flat_eq, List.map_map]
        exact fun x hx hy => (List.nodup_append.mp v3hfL2AndExt_nodup).2.2 x hx x hy rfl)
      hL2PlainWf
      (fun p hp => by
        obtain ⟨hsrc, has, hrs, huniq, hfit⟩ := v3hf_hExt2PlainMem p hp
        have hb : x64Target.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit
        exact targetNoPostPair_fnSpecGen_iff.mpr
          (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
            (fnSpec_frameRoSpec_of_fnSpecRo hb)))
      (by
        have hnd : (lkSfV2TcX64PlainExtBounds.map (·.1.1)).Nodup := by
          rw [show lkSfV2TcX64PlainExtBounds.map (·.1.1) = lkSfV2TcX64ExtSigs.map Prod.fst by
            t_kernel_rfl]
          exact (List.nodup_append.mp v3hfL2AndExt_nodup).2.1
        exact v3hf_extEq hnd)
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    obtain ⟨has, hrs⟩ := hL2PlainLeg f hf
    have h2ro : x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs)
        (lkSfV2TcX64PlainSccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed
        (fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m_mut Q X hdisj hG => by
          have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64PlainSccCert.chunks
            lkSfV2TcX64ExtSigs (fun k hk => hL2PlainWf k (lkSfV2TcX64PlainSccCert.fns_eq ▸ hk))
            (v3hf_env_le_unframe_frameRo ro hnoexPlain) f.name f.as f.rs xs m_mut Q
            (fun _ _ _ _ => False) (hL2PlainRef f hf xs m_mut Q _ (hnoexPlain _ _ _ _ _ _ _ hG))
            hdisj
          rwa [xpost_false_sep_eq ro.mem] at hfr
    exact h2ro.mono_bound (lkSfV2TcX64PlainSccCert.bound_le_max f.name)
      (by change 3932160 + 8 ≤ 2 ^ 64; omega)
  have hL2nb : ∀ f ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 8192 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert v3hfNb_fns_nodup
        hL2nbPlain hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := v3hf_hExt2nbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb, _⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit)
        (v3hf_extEq (List.nodup_append.mp v3hfExt2nb_nodup).1)
        (v3hf_extDisj v3hfExt2nb_nodup) hf).2).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max f.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, hinfSync⟩ := v3hf_isInfixAt_sub lkSfV3SyncX64PlainCert_sub hinfPre12
  have hSync : ∀ f ∈ lkSfV2SyncMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3936256 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2SyncX64PlainCert v3hfSync_fns_nodup hSyncPlain
        hinfSync hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := v3hf_hExtSyncMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2 g hg).mono_bound hb hfit)
        (v3hf_extEq (List.nodup_append.mp v3hfExtSync_nodup).1)
        (v3hf_extDisj v3hfExtSync_nodup) hf).2).mono_bound
      (lkSfV2SyncX64PlainCert.bound_le_max f.name) (by change 3936256 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, hinfCbCore⟩ := v3hf_isInfixAt_sub lkSfV3CbCoreX64Cert_sub hinfPost68
  have hCbCore : ∀ f ∈ lkSfV2CbCoreMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 4000000 0 := fun f hf =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2CbCoreX64Cert v3hfCbCore_fns_nodup hCbCorePlain
        hinfCbCore hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfit⟩ := v3hf_hExtCbCoreMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩ |
            ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩ | ⟨g, hg, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL1b g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2 g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hL2nb g hg).mono_bound hb hfit
          · rw [← hnm, ← ha, ← hr]; exact (hSync g hg).mono_bound hb hfit)
        (v3hf_extEq (List.nodup_append.mp v3hfExtCbCore_nodup).1)
        (v3hf_extDisj v3hfExtCbCore_nodup) hf).2).mono_bound
      (lkSfV2CbCoreX64Cert.bound_le_max f.name) (by change 4000000 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨_, hinfAccelCb⟩ := v3hf_isInfixAt_sub lkSfV3AccelCbX64Cert_sub hinfPost68
  have hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccelCbX64Cert v3hfAccelCb_fns_nodup hAccelCbPlain
        hinfAccelCb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨⟨g, hg, hnm, ha, hr, hb⟩, hfit⟩ := v3hf_hExtAccelCbMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hCbCore g hg).mono_bound hb hfit))
        (v3hf_extEq (List.nodup_append.mp v3hfExtAccelCb_nodup).1)
        (v3hf_extDisj v3hfExtAccelCb_nodup) (List.Mem.head _)).2).mono_bound
      lkSfV2AccelCbX64_bound_le_ind1b (by change 4060000 + 8 ≤ 2 ^ 64; omega)
  exact ⟨hAcc, hcsCbCore⟩

/-! ## 5. Master 2-Pass `8 MiB` Realization & `Amd64.Native.byteSemRoRel8M` Theorems -/

section V3HighFuelMultiBin8M

variable
  (img : RoCodeImage) (hbuilt : lkSfV3HighFuelMultiBinX64Built img)
  (Γplain Γ : RoState → Env)
  (hnoexPlain : ∀ ro g as bs xs m Q X,
    Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
  (hnoex : ∀ ro g as bs xs m Q X,
    Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
  (hL1Plain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1bPlain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL2PlainRef : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
  (hL2nbPlain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro)
          (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
  (hSyncPlain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
  (hL1 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hDecV3 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3DecMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hL1b : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
  (hL2Ref : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
  (hL2nb : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro)
          (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
  (hAdPre12 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3AdPre12Mod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hIndTcWrap : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3IndTcWrapMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hAdMid23 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3AdMid23Mod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hIndEntry : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3IndEntryMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hV3Nested : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3NestedMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hGuardCb : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3GuardCbMod.fns, ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
      Func.wp (Γ ro) f.body xs m P E)
  (hV3HfCb : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
    LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
    ∀ f ∈ lkSfV3HfCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
  (hpolyMulti : ∀ bin ∈ multi6VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
    Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
    ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc)

include hbuilt hnoexPlain hnoex hL1Plain hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain
  hAccelCbPlain hL1 hDecV3 hL1b hL2Ref hL2nb hAdPre12 hIndTcWrap hAdMid23 hIndEntry
  hV3Nested hGuardCb hV3HfCb hpolyMulti

/-- **Complete 2-Pass V3-HighFuel Multi-Binary `FnSpecGen` Realization (`≤ 8_388_608 =
maxNativeStack8M`, `<= std3`):** realizes ANY `f ∈ lkSfV3HfDriverMod.fns` (including
`lk_sf_v3hf_check_single_file_std3_budget` and `lk_sf_v3o_check_single_file_std3_budget`) over
ALL `6` verified 3-`ByteArray` solvers (`1,534` total fns) on `x64RoHostOfBuild`! -/
theorem lkSfV3HighFuelMultiBinX64_fnSpecGen_8M
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro)
            (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
    (hAdPost68 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3AdPost68Mod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hV3OwnEntry10 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3OwnEntry10Mod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hV3HfDriver : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3HfDriverMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64)
    {f : Fn} (hf : f ∈ lkSfV3HfDriverMod.fns) :
    let h := x64RoHostOfBuild {} lkSfV3HighFuelMultiBinRoExports lkSfV3HighFuelMultiBinAllX64Code
      lkSfV3HighFuelMultiBinRoDefs img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.Defined h f.name ∧
    x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h f.name)
      (Γ ro f.name f.as f.rs) (lkSfV3HfDriverX64Cert.bound f.name) 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfV3HighFuelMultiBinRoExports
    lkSfV3HighFuelMultiBinAllX64Code lkSfV3HighFuelMultiBinRoDefs img hbuilt.1
    lkSfV3HighFuelMultiBinAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  have ⟨hAddrs, hconf, _⟩ :=
    ro_v3HighFuelMultiBin_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  let c0 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1 : List x64Target.Directive := lkSfV3DecX64Cert.code
  let c2 : List x64Target.Directive := lkSfV2AccX64Cert.code
  let c3 : List x64Target.Directive := lkSfV2TcX64SccCert.code
  let c4 : List x64Target.Directive := lkSfV2NbHelperX64Cert.code
  let c5 : List x64Target.Directive := lkSfV3AdPre12X64Cert.code
  let c6 : List x64Target.Directive := lkSfV3IndTcWrapX64Cert.code
  let c7 : List x64Target.Directive := lkSfV3AdMid23X64Cert.code
  let c8 : List x64Target.Directive := lkSfV3IndEntryX64Cert.code
  let c9 : List x64Target.Directive := lkSfV3NestedX64Cert.code
  let c10 : List x64Target.Directive := lkSfV3GuardCbX64Cert.code
  let c11 : List x64Target.Directive := lkSfV3HfCbX64Cert.code
  let c12 : List x64Target.Directive := lkSfV3AdPost68X64Cert.code
  let c13 : List x64Target.Directive := lkSfV3OwnEntry10X64Cert.code
  let c14 : List x64Target.Directive := lkSfV3HfDriverX64Cert.code
  let c15 : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  let c16 : List x64Target.Directive := lkSfV2MultiSolverTailCode
  have hprog17 : x64Target.mach.prog h =
      c0 ++ c1 ++ c2 ++ c3 ++ c4 ++ c5 ++ c6 ++ c7 ++ c8 ++ c9 ++ c10 ++ c11 ++ c12 ++ c13 ++
      c14 ++ c15 ++ c16 ++ tail := by
    rw [hprog]
    dsimp only [c0, c1, c2, c3, c4, c5, c6, c7, c8, c9, c10, c11, c12, c13, c14, c15, c16]
    rw [lkSfV3HighFuelMultiBinAllX64Code_eq_certs]; rfl
  obtain ⟨⟨_, hinf1⟩, ⟨_, hinfDec⟩, ⟨_, hinf1b⟩, ⟨_, hinf2⟩, ⟨_, hinf2nb⟩, ⟨_, hinfPre12⟩,
    ⟨_, hinfIndTc⟩, ⟨_, hinfMid23⟩, ⟨_, hinfIndEnt⟩, ⟨_, hinfNested⟩, ⟨_, hinfGuardCb⟩,
    ⟨_, hinfHfCb⟩, ⟨_, hinfPost68⟩, ⟨_, hinfEntry10⟩, ⟨_, hinfDriver⟩,
    ⟨_, hinfBv⟩, ⟨_, hinfTail⟩⟩ := v3hf_isInfixAt_17 hprog17
  have ⟨hAcc, hcsCbCore⟩ := lkSfV3HighFuelMultiBinX64_pass1_core
    (Ψjit := lkSfCoreVmCodeSpec Γplain) (hnoexPlain ro)
    (hL1Plain ro hconf hAddrs) (hL1bPlain ro hconf hAddrs) (hL2PlainRef ro hconf hAddrs)
    (hL2nbPlain ro hconf hAddrs) (hSyncPlain ro hconf hAddrs) (hCbCorePlain ro hconf hAddrs)
    (hAccelCbPlain ro hconf hAddrs) hpolyMulti
    (fun hca hcv => lkSf_csMv_of_singleton hca
      (hcv.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega)))
    hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf2nb hinfPre12 hinfPost68 hinfBv hinfTail
  have hL1Spec : ∀ g ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 1280 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v3hfRt_fns_nodup (hL1 ro hconf hAddrs)
        hinf1 hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
        (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) (fun _ hp => nomatch hp) hg).2
      ).mono_bound (lkSfRtX64Cert.bound_le_max g.name) (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hDecSpec : ∀ g ∈ lkSfV3DecMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 2048 0 := fun g hg =>
    (v3hf_linkedCert_fnSpecRo lkSfV3DecX64Cert (hnoex ro) hinfDec hlblUniq v3hfDec_acyc
      lkSfV3DecMod_fns_wf v3hfDec_leg (hDecV3 ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨⟨k, hk, hnm, ha, hr, hb⟩, hfitB⟩ := v3hf_hExtDecMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3hfDec_extLegalUniq p hp
        exact ⟨by rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB,
          has, hrs, huniq⟩)
      ⟨v3hf_extEq (List.nodup_append.mp v3hfExtDec_nodup).1, v3hf_extDisj v3hfExtDec_nodup⟩
      g hg).mono_bound (lkSfV3DecX64Cert.bound_le_max g.name) (by change 2048 + 8 ≤ 2 ^ 64; omega)
  have hcsAcc : x64Target.CodeSpecOk h ro (lkSfV2AccelCodeSpec Γplain ro) 4060000 0 := by
    intro p as bs xs m Q X ⟨hp, has, hbs, hG⟩ s ra R hargs hra hspSt hm
    subst has; subst hbs
    exact v3hf_codeSpecOk_singleton hcaOk hAcc hp xs m Q X hG s ra R hargs hra hspSt hm
  have hL1bSpecRaw : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV2AccX64Cert.bound g.name) 0 := fun g hg =>
    targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccX64Cert lkSfAccHookMod_fns_nodup
        (hL1b ro hconf hAddrs) hinf1b hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsAcc)
        (fun p hp => by
          obtain ⟨⟨k, hk, hnm, ha, hr, hb⟩, hfitB⟩ := v3hf_hExt1bMem p hp
          rw [← hnm, ← ha, ← hr]
          exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec k hk).mono_bound hb hfitB))
        (v3hf_extEq (List.nodup_append.mp v3hfExt1b_nodup).1)
        (v3hf_extDisj v3hfExt1b_nodup) hg).2
  have hL1bSpec : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 4063232 0 := fun g hg =>
    (hL1bSpecRaw g hg).mono_bound (lkSfV2AccX64Cert.bound_le_max g.name)
      (by change 4063232 + 8 ≤ 2 ^ 64; omega)
  have hL2Wf := v3hf_tcWf (fun g hg => lkSfV2TcX64BudgetMod_fns_flat_eq ▸ hg)
  have hL2Leg := v3hf_tcLeg (fun g hg => lkSfV2TcX64BudgetMod_fns_flat_eq ▸ hg)
  have hL2Spec : ∀ g ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8126464 0 := fun g hg => by
    have h2raw := (lkSfV2TcX64SccCert.fnSpec h (frameRoEnv ro (Γ ro)) _
      hinf2 hlblUniq (List.nodup_append.mp v3hfL2AndExt_nodup).2.1
      (by
        rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]
        exact fun x hx hy => (List.nodup_append.mp v3hfL2AndExt_nodup).2.2 x hx x hy rfl)
      hL2Wf
      (fun p hp => by
        obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := v3hf_hExt2Mem p hp
        have hb : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
        exact targetNoPostPair_fnSpecGen_iff.mpr
          (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs
            (fnSpec_frameRoSpec_of_fnSpecRo hb)))
      (by
        have hnd : (lkSfV2TcX64ExtBounds.map (·.1.1)).Nodup := by
          rw [show lkSfV2TcX64ExtBounds.map (·.1.1) = lkSfV2TcX64ExtSigs.map Prod.fst by
            t_kernel_rfl]
          exact (List.nodup_append.mp v3hfL2AndExt_nodup).2.1
        exact v3hf_extEq hnd)
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hg).2
    obtain ⟨has, hrs⟩ := hL2Leg g hg
    have h2ro : x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV2TcX64SccCert.bound g.name) 0 :=
      fnSpecRo_of_fnSpec_framed
        (fnSpec_of_legalEnv_onlyFn has hrs (targetNoPostPair_fnSpecGen_iff.mp h2raw))
        fun xs m_mut Q X hdisj hG => by
          have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64SccCert.chunks
            lkSfV2TcX64ExtSigs (fun k hk => hL2Wf k (lkSfV2TcX64SccCert.fns_eq ▸ hk))
            (v3hf_env_le_unframe_frameRo ro (hnoex ro)) g.name g.as g.rs xs m_mut Q
            (fun _ _ _ _ => False) (hL2Ref ro hconf hAddrs g hg xs m_mut Q _
              (hnoex ro _ _ _ _ _ _ _ hG)) hdisj
          rwa [xpost_false_sep_eq ro.mem] at hfr
    exact h2ro.mono_bound (lkSfV2TcX64SccCert.bound_le_max g.name)
      (by change 8126464 + 8 ≤ 2 ^ 64; omega)
  have hL2nbSpec : ∀ g ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8192 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert v3hfNb_fns_nodup
        (hL2nb ro hconf hAddrs) hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExt2nbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, _, hb2⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpecRaw k hk).mono_bound hb2 hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExt2nb_nodup).1)
        (v3hf_extDisj v3hfExt2nb_nodup) hg).2).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max g.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  have hPre12Spec : ∀ g ∈ lkSfV3AdPre12Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3hfPre12BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3hfPre12Bnds_eq, ← lkSfV3AdPre12X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3AdPre12X64Cert v3hfPre12_fns_nodup
        (hAdPre12 ro hconf hAddrs) hinfPre12 hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExtPre12Mem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExtPre12_nodup).1)
        (v3hf_extDisj v3hfExtPre12_nodup) hg).2
  have hIndTcSpec : ∀ g ∈ lkSfV3IndTcWrapMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV3IndTcWrapX64Cert.bound g.name) 0 :=
    v3hf_linkedCert_fnSpecRo lkSfV3IndTcWrapX64Cert (hnoex ro) hinfIndTc hlblUniq v3hfIndTcWrap_acyc
      lkSfV3IndTcWrapMod_fns_wf v3hfIndTcWrap_leg (hIndTcWrap ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3hf_hExtIndTcWrapMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3hfIndTcWrap_extLegalUniq p hp
        have hsp : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
        exact ⟨hsp, has, hrs, huniq⟩)
      ⟨v3hf_extEq (List.nodup_append.mp v3hfExtIndTcWrap_nodup).1,
       v3hf_extDisj v3hfExtIndTcWrap_nodup⟩
  have hMid23Spec : ∀ g ∈ lkSfV3AdMid23Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3hfMid23BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3hfMid23Bnds_eq, ← lkSfV3AdMid23X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3AdMid23X64Cert v3hfMid23_fns_nodup
        (hAdMid23 ro hconf hAddrs) hinfMid23 hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExtMid23Mem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3hfIndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExtMid23_nodup).1)
        (v3hf_extDisj v3hfExtMid23_nodup) hg).2
  have hIndEntrySpecRaw : ∀ g ∈ lkSfV3IndEntryMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV3IndEntryX64Cert.bound g.name) 0 :=
    v3hf_linkedCert_fnSpecRo lkSfV3IndEntryX64Cert (hnoex ro) hinfIndEnt hlblUniq v3hfIndEntry_acyc
      lkSfV3IndEntryMod_fns_wf v3hfIndEntry_leg (hIndEntry ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3hf_hExtIndEntryMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3hfIndEntry_extLegalUniq p hp
        have hsp : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3hfIndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
        exact ⟨hsp, has, hrs, huniq⟩)
      ⟨v3hf_extEq (List.nodup_append.mp v3hfExtIndEntry_nodup).1,
       v3hf_extDisj v3hfExtIndEntry_nodup⟩
  have hIndEntrySpec8192 : ∀ g ∈ lkSfV3IndEntryMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8192000 0 := fun g hg => by
    have hmem : g = lk_sf_v3_add_inductive_budget := by
      simp only [lkSfV3IndEntryMod, lkSfV3IndEntrySrc_fns, List.mem_cons,
        List.not_mem_nil, or_false] at hg
      exact hg
    subst hmem
    exact (hIndEntrySpecRaw _ hg).mono_bound lkSfV3IndEntry_bound_le_8192000
      (by change 8192000 + 8 ≤ 2 ^ 64; omega)
  have hIndEntrySpec : ∀ g ∈ lkSfV3IndEntryMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0 := fun g hg =>
    (hIndEntrySpecRaw g hg).mono_bound (lkSfV3IndEntryX64Cert.bound_le_max g.name)
      (by change 8257536 + 8 ≤ 2 ^ 64; omega)
  have hNestedSpec : ∀ g ∈ lkSfV3NestedMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3NestedX64Cert v3hfNested_fns_nodup
        (hV3Nested ro hconf hAddrs) hinfNested hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h)
        hroOk hcaOk (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExtNestedMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3hfIndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hIndEntrySpec8192 k hk).mono_bound hb hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExtNested_nodup).1)
        (v3hf_extDisj v3hfExtNested_nodup) hg).2).mono_bound
      (lkSfV3NestedX64Cert.bound_le_max g.name) (by change 8257536 + 8 ≤ 2 ^ 64; omega)
  have hGuardCbSpec : ∀ g ∈ lkSfV3GuardCbMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV3GuardCbX64Cert.bound g.name) 0 :=
    v3hf_linkedCert_fnSpecRo lkSfV3GuardCbX64Cert (hnoex ro) hinfGuardCb hlblUniq v3hfGuardCb_acyc
      lkSfV3GuardCbMod_fns_wf v3hfGuardCb_leg (hGuardCb ro hconf hAddrs)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3hf_hExtGuardCbMem p hp
        obtain ⟨has, hrs, huniq⟩ := v3hfGuardCb_extLegalUniq p hp
        have hsp : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
        exact ⟨hsp, has, hrs, huniq⟩)
      ⟨v3hf_extEq (List.nodup_append.mp v3hfExtGuardCb_nodup).1,
       v3hf_extDisj v3hfExtGuardCb_nodup⟩
  have hHfCbSpec : ∀ g ∈ lkSfV3HfCbMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0 := fun g hg =>
    (targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3HfCbX64Cert v3hfHfCb_fns_nodup
        (hV3HfCb ro hconf hAddrs) hinfHfCb hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h)
        hroOk hcaOk (fun hci => by cases hci)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExtHfCbMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExtHfCb_nodup).1)
        (v3hf_extDisj v3hfExtHfCb_nodup) hg).2).mono_bound
      (lkSfV3HfCbX64Cert.bound_le_max g.name) (by change 8257536 + 8 ≤ 2 ^ 64; omega)
  have hV2AdCbMem : ∀ g ∈ lkSfV2AdCbSrc_fns, g ∈ lkSfV3AdMid23Mod.fns := fun g hg =>
    v3hf_mid23_fns_decomp ▸ List.mem_append_right _ hg
  have hV2AddIndMem : lk_sf_v2_ad_add_inductive ∈ lkSfV3AdMid23Mod.fns := by
    rw [v3hf_mid23_fns_decomp]
    refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ ?_))
    exact List.Mem.tail _ (List.Mem.tail _ (List.Mem.head _))
  have hV3nAddIndMem : lk_sf_v3n_add_inductive_budget ∈ lkSfV3NestedMod.fns := by
    dsimp only [lkSfV3NestedMod, lkSfSimpleInductV3NestedSrc_fns]
    exact List.mem_append_right _ (List.Mem.tail _ (List.Mem.head _))
  have hcsV3HfAd : x64Target.CodeSpecOk h ro
      (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro) 8257536 0 :=
    v3hf_codeSpecOk_ad hcaOk
      (fun g hg => by
        have hspec := hMid23Spec g (hV2AdCbMem g hg)
        rw [← v3hfMid23Bnds_eq, ← lkSfV3AdMid23X64Cert_bound_eq] at hspec
        exact hspec.mono_bound (lkSfV3AdMid23_adCb_bounds g hg)
          (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (by
        have hspec := hMid23Spec lk_sf_v2_ad_add_inductive hV2AddIndMem
        rw [← v3hfMid23Bnds_eq, ← lkSfV3AdMid23X64Cert_bound_eq] at hspec
        exact hspec.mono_bound lkSfV3AdMid23_addInd_bound_le
          (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (fun g hg => (hGuardCbSpec g (List.mem_append_right _ hg)).mono_bound
        (lkSfV3AdCb_bound_le g hg) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      (hIndEntrySpec lk_sf_v3_add_inductive_budget (List.Mem.head _))
      (hNestedSpec lk_sf_v3n_add_inductive_budget hV3nAddIndMem)
      hHfCbSpec
      (hAcc.mono_bound (by omega : 4060000 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      ((hL1Spec _ lk_sf_corevm_exec_cb_mem_rtLive).mono_bound (by omega : 1280 ≤ 8257536)
        (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      hcsCbCore
  have hPost68Spec : ∀ g ∈ lkSfV3AdPost68Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3hfPost68BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3hfPost68Bnds_eq, ← lkSfV3AdPost68X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3AdPost68X64Cert v3hfPost68_fns_nodup
        (hAdPost68 ro hconf hAddrs) hinfPost68 hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
        hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsV3HfAd)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExtPost68Mem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3hfIndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExtPost68_nodup).1)
        (v3hf_extDisj v3hfExtPost68_nodup) hg).2
  have hOwnEntry10Spec : ∀ g ∈ lkSfV3OwnEntry10Mod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        ((lookupFnBound v3hfOwnEntry10BndsLit g.name).getD 0) 0 := fun g hg => by
    rw [← v3hfOwnEntry10Bnds_eq, ← lkSfV3OwnEntry10X64Cert_bound_eq]
    exact targetNoPostPair_fnSpecRo_iff.mp
      (directCertGen_fnSpecGen_of_fnsOk lkSfV3OwnEntry10X64Cert v3hfOwnEntry10_fns_nodup
        (hV3OwnEntry10 ro hconf hAddrs) hinfEntry10 hlblUniq
        (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsV3HfAd)
        (fun p hp => by
          obtain ⟨hsrc, hfitB⟩ := v3hf_hExtOwnEntry10Mem p hp
          apply targetNoPostPair_fnSpecRo_iff.mpr
          rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
            ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
          · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hDecSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hIndTcSpec k hk).mono_bound
              (Nat.le_trans (v3hfIndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hIndEntrySpec k hk).mono_bound hb hfitB
          · rw [← hnm, ← ha, ← hr]
            exact (hGuardCbSpec k hk).mono_bound
              (Nat.le_trans (v3hfGuardCb_bound_le_lit k) (hnm ▸ hb)) hfitB
          · rw [← hnm, ← ha, ← hr]; exact (hPost68Spec k hk).mono_bound (hnm ▸ hb) hfitB)
        (v3hf_extEq (List.nodup_append.mp v3hfExtOwnEntry10_nodup).1)
        (v3hf_extDisj v3hfExtOwnEntry10_nodup) hg).2
  have hRes := directCertGen_fnSpecGen_of_fnsOk lkSfV3HfDriverX64Cert v3hfHfDriver_fns_nodup
      (hV3HfDriver ro hconf hAddrs) hinfDriver hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h)
      hroOk hcaOk (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsV3HfAd)
      (fun p hp => by
        obtain ⟨hsrc, hfitB⟩ := v3hf_hExtHfDriverMem p hp; apply targetNoPostPair_fnSpecRo_iff.mpr
        rcases hsrc with ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩ |
          ⟨k, hk, hnm, ha, hr, hb⟩ | ⟨k, hk, hnm, ha, hr, hb⟩
        · rw [← hnm, ← ha, ← hr]; exact (hL1Spec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hDecSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL2Spec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hPre12Spec k hk).mono_bound (hnm ▸ hb) hfitB
        · rw [← hnm, ← ha, ← hr]
          exact (hIndTcSpec k hk).mono_bound
            (Nat.le_trans (v3hfIndTcWrap_bound_le_lit k.name) (hnm ▸ hb)) hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hMid23Spec k hk).mono_bound (hnm ▸ hb) hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hIndEntrySpec8192 k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hNestedSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]
          exact (hGuardCbSpec k hk).mono_bound
            (Nat.le_trans (v3hfGuardCb_bound_le_lit k) (hnm ▸ hb)) hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hHfCbSpec k hk).mono_bound hb hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hPost68Spec k hk).mono_bound (hnm ▸ hb) hfitB
        · rw [← hnm, ← ha, ← hr]; exact (hOwnEntry10Spec k hk).mono_bound (hnm ▸ hb) hfitB)
      (v3hf_extEq (List.nodup_append.mp v3hfExtHfDriver_nodup).1)
      (v3hf_extDisj v3hfExtHfDriver_nodup) hf
  exact ⟨hRes.1, targetNoPostPair_fnSpecGen_iff.mp hRes.2⟩

/-- **Master End-to-End 2-Pass `Amd64.Native.byteSemRoRel8M` Realization (`1,534` fns,
`KernelV3HighFuel` + ALL `6` verified 3-`ByteArray` solvers, `0` `CodeSpecOk` hypotheses,
`<= std3`)!** -/
theorem lkSfV3HighFuelMultiBinX64_spec_byteSemRoRel8M
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro)
            (lkSfV2MultiBinCbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro) f.body xs m P E)
    (hAdPost68 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3AdPost68Mod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hV3OwnEntry10 : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3OwnEntry10Mod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hV3HfDriver : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ f ∈ lkSfV3HfDriverMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro)
            (lkSfV3HighFuelMultiBinAdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfV3HighFuelMultiBinRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : Fn.mk fn (nativeSig abi.args.toList) [i64] body ∈ lkSfV3HfDriverMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV3HighFuelMultiBinMod ro →
      LkSfV3HighFuelMultiBinCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Γ ro fn (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel8M dom fn abi post := by
  let hsp := assembleX64RoCodeImage_spec {} lkSfV3HighFuelMultiBinRoExports
    lkSfV3HighFuelMultiBinAllX64Code lkSfV3HighFuelMultiBinRoDefs img hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, _⟩
  have hok := RoImageOk.of_nxValid hbuilt.2.2.1
  refine spec_byteSemRoRel8M_of_fnSpecGen (nX := 0) (roDirs := hsp.choose)
    (hostOf := x64RoHostOfBuild {} lkSfV3HighFuelMultiBinRoExports lkSfV3HighFuelMultiBinAllX64Code
      lkSfV3HighFuelMultiBinRoDefs img hbuilt.1)
    harch hcr hrt hsz63 (lkSfV3HfDriverX64Cert.bound_le_max fn) hsw
    lkSfV3HighFuelMultiBinAllX64Code_noBareRel hdo (fun ins hdom =>
      x64_conformingCallRoRel8M_of_dom hcr hrt hsz63 (hok.entry_ok fn hfn) (Nat.le_refl _)
        ins (hdomArena ins hdom))
    fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded {} lkSfV3HighFuelMultiBinRoExports lkSfV3HighFuelMultiBinAllX64Code
      lkSfV3HighFuelMultiBinRoDefs img hbuilt.1 baseAddr hfit
  have ⟨hAddrs, hconf, _⟩ :=
    ro_v3HighFuelMultiBin_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  exact ⟨hprog, hcodeEnd, hload, _,
    (lkSfV3HighFuelMultiBinX64_fnSpecGen_8M img hbuilt Γplain Γ hnoexPlain hnoex hL1Plain hL1bPlain
      hL2PlainRef hL2nbPlain hSyncPlain hAccelCbPlain hL1 hDecV3 hL1b hL2Ref hL2nb hAdPre12
      hIndTcWrap hAdMid23 hIndEntry hV3Nested hGuardCb hV3HfCb hpolyMulti hCbCorePlain hAdPost68
      hV3OwnEntry10 hV3HfDriver baseAddr halign hfit hmemFn).2,
    fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
      hbodySpec _ hconf hAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj⟩

end V3HighFuelMultiBin8M

end

/-! ## 6. Direct `<= std3` Audit (`100%` Direct `#assert_std3`) -/

#assert_std3 lkSfV3HfNewFnAddrSyms
#assert_std3 lkSfV3HighFuelAllFnAddrSyms
#assert_std3 lkSfV3HighFuelMultiBinRoExports
#assert_std3 lkSfV3HighFuelMultiBinRoExports_nodup
#assert_std3 lkSfV3HighFuelAllFnAddrSyms_sub_roExports
#assert_std3 lkSfV3HighFuelExtraCodeSyms_sub_roExports
#assert_std3 LkSfV3HighFuelMultiBinCodeAddrsNonNull
#assert_std3 lkSfV3HighFuelMultiBinRoDefs
#assert_std3 lkSfV3HighFuelMultiBinMod
#assert_std3 lkSfV3HighFuelMultiBinAllFns
#assert_std3 lkSfV3HighFuelMultiBinAllX64Code
#assert_std3 lkSfV3HighFuelMultiBinAllX64Code_eq_certs
#assert_std3 lkSfV3HighFuelMultiBinX64Built
#assert_std3 lkSfV3HighFuelMultiBinAllX64_namesNodup
#assert_std3 lkSfV3HighFuelMultiBinAllX64_total_fns
#assert_std3 lkSfV3HighFuelMultiBinAllX64Code_abiClean
#assert_std3 lkSfV3HighFuelMultiBinAllX64Code_noBareRel
#assert_std3 ro_v3HighFuelMultiBin_codeAddrs_and_rodata_of_built
#assert_std3 lkSfV3HighFuelMultiBinAdCodeSpec
#assert_std3 lkSfV3HighFuelMultiBinX64_fnSpecGen_8M
#assert_std3 lkSfV3HighFuelMultiBinX64_spec_byteSemRoRel8M

end LeanQbeTest.T.Lk4fSfV3HighFuelX64Emit
