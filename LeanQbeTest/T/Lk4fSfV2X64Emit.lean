/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Native.ByteSemRo8M
public import LeanQbe.T.Amd64.Native.RealizeRo
public import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
public import LeanQbeTest.T.Lk4fSingleFileRoSpec
public import LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
public import LeanQbeTest.T.Lk4fSingleFileX64RtCert
public import LeanQbeTest.T.Lk4fSfV2X64TcPlan
public import LeanQbeTest.T.Lk4fSfV2X64TcFlat
public import LeanQbeTest.T.Lk4fSfV2X64TcCert
public import LeanQbeTest.T.Lk4fSfV2X64TcAbi
public import LeanQbeTest.T.Lk4fSfV2X64AdPlan
public import LeanQbeTest.T.Lk4fSfV2X64AdCert
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Tactic
import Kraken.Separation
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Amd64.Native.AbiClean
meta import LeanQbe.T.Amd64.Native.ByteSemDecodeCov
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileCommon
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Lk4fSfV2X64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Closed Option-B V2 `8 MiB` x86-64 Kissat+ModeV+JIT NX Realization (`Lk4fSfV2X64Emit`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` new `structure`/`inductive`/`class`/
`abbrev .*Hyp`, `0` `sorry`, `0` `maxHeartbeats`:
1. Links all **`1,345` functions** (`592` L1 + `13` L1b + `136` L2 V2 + `13` L2nb + `108` L3b V2
   + `483` Kissat/Bitblast `bvSolveNativeCert`, **ZERO** Layer-3a `Env/Inductive*`!) with baked-in
   `.rodata` `mv_kissat` (`2018` B) + `.data.rel.ro` `lk_sf_native_bin_table`
   (`[bvSolveVerifiedBin]`) in ONE NX `RoCodeImage` (`lkSfV2KissatX64Built`).
2. Proves pairwise-distinct names (`1,345` fns), `abiClean`, `noBareRelLabelProg`,
   `LkSfV2CodeAddrsNonNull`, and **spatially-disjoint (`⋆`)** `.rodata` extraction for BOTH
   `mv_kissat` (`2018` B + `lk_sf_v2_builtin_mv_len_val = 2018`) AND
   `SfNativeBinTableMem ro [bvSolveVerifiedBin]` (`+ lk_sf_native_bin_count = 1`).
3. Proves the complete **2-Pass `Amd64.Native.byteSemRoRel8M` (`8 MiB` = `8_388_608` B)**
   realization (`lkSfV2KissatX64_spec_byteSemRoRel8M`, `lkSfV2KissatX64_spec_byteSemRoRel8M_arena`,
   `lkSfV2KissatX64_spec_byteSemRoRel8M_withJit`, `lkSfV2KissatX64_fnSpecGen_8M`) via
   `ByteSemRo8M.x64_spec_byteSemRoRel8M_of_roBuild` and `NativeBinMulti.semChunksTables_frame_ro`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2X64Emit

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.SimpleInductV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KernelV2
open LeanQbe.T.Examples.LeanKernel.SingleFile.KissatWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinSpec
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileRoImgExistBase
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtFlat
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert
open LeanQbeTest.T.Lk4fSfV2X64TcAbi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan
open LeanQbeTest.T.Lk4fSfV2X64AdCert

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64Emit"

private local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkGen lkSfV2AdX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkTables (targetNoPostPair x64Target) :=
  lkSfV2TcX64PostPairOkTables

public section

/-! ## 1. V2 Export Table, Code-Address Predicate, & `1,345`-Fn Directive Stream -/

/-- All `7` `.fnAddr` indirect-call callbacks in V2 (`5` `LkAddDeclTcOps` + `lk_sf_corevm_exec_cb`
+ `lk_sf_v2_accel_cb`). -/
@[expose] def lkSfV2AllFnAddrSyms : List Sym :=
  [ "lk_sf_v2_ad_check", "lk_sf_v2_ad_ensure_sort", "lk_sf_v2_ad_is_prop"
  , "lk_sf_v2_ad_is_def_eq", "lk_sf_v2_ad_add_inductive"
  , "lk_sf_corevm_exec_cb", "lk_sf_v2_accel_cb" ]

/-- Extra exported accelerator / native-binary code symbols verified non-null. -/
@[expose] def lkSfV2ExtraCodeSyms : List Sym :=
  [ "lk_sf_v2_native_bin_cb", "lk_sf_v2_native_bin5_cb", "lk_sf_v2_mode_v_cb"
  , "bv_solve_bytes_buf" ]

/-- Complete `33`-symbol export table (`27` `lkSfV2PublicSyms` + `4` `lk_sf_v2_ad_*` +
`lk_sf_corevm_exec_cb` + `bv_solve_bytes_buf`). -/
@[expose] def lkSfV2RoExports : List Sym :=
  lkSfV2PublicSyms ++
    [ "lk_sf_v2_ad_check", "lk_sf_v2_ad_ensure_sort", "lk_sf_v2_ad_is_prop"
    , "lk_sf_v2_ad_is_def_eq", "lk_sf_corevm_exec_cb", "bv_solve_bytes_buf" ]

theorem lkSfV2RoExports_nodup : lkSfV2RoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfV2RoExports = true)

theorem lkSfV2PublicSyms_sub_roExports : ∀ s ∈ lkSfV2PublicSyms, s ∈ lkSfV2RoExports :=
  fun _ hs => List.mem_append_left _ hs

theorem lkSfV2AllFnAddrSyms_sub_roExports : ∀ s ∈ lkSfV2AllFnAddrSyms, s ∈ lkSfV2RoExports := by
  have hchk : lkSfV2AllFnAddrSyms.all (fun s => lkSfV2RoExports.contains s) = true := by
    t_kernel_rfl
  intro s hs
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

theorem lkSfV2ExtraCodeSyms_sub_roExports : ∀ s ∈ lkSfV2ExtraCodeSyms, s ∈ lkSfV2RoExports := by
  have hchk : lkSfV2ExtraCodeSyms.all (fun s => lkSfV2RoExports.contains s) = true := by
    t_kernel_rfl
  intro s hs
  exact List.contains_iff_mem.mp (List.all_eq_true.mp hchk s hs)

/-- Non-null code-address witnesses for ALL `7` `.fnAddr` callbacks plus `"lk_sf_v2_native_bin_cb"`,
`"lk_sf_v2_native_bin5_cb"`, `"lk_sf_v2_mode_v_cb"`, and `"bv_solve_bytes_buf"`. -/
@[expose] def LkSfV2CodeAddrsNonNull (ro : RoState) : Prop :=
  (∀ s ∈ lkSfV2AllFnAddrSyms, ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64) ∧
  (∀ s ∈ lkSfV2ExtraCodeSyms, ∃ p : BitVec 64, ro.codeAddr s = some p ∧ p ≠ 0#64)

/-- `.data.rel.ro` dispatch-table entry for `bv_solve_bytes_buf` (`bvSolveVerifiedBin`). -/
@[expose] def lkSfV2BvSolveTableEntry : NativeBinTableEntry :=
  bvSolveVerifiedBin.toTableEntry "lk_sf_nb_trig_bv_solve"

/-- Complete V2 `.rodata` + `.data.rel.ro` definitions: `lk_sf_nb_trig_bv_solve` +
`lk_sf_native_bin_table` (`[lkSfV2BvSolveTableEntry]`) + `lk_sf_native_bin_count` (`1`) +
baked-in `mv_kissat` (`2018` B) + `lk_sf_v2_builtin_mv_len_val` (`2018`). -/
@[expose] def lkSfV2KissatRoDefs : List RodataDef :=
  mkLkSfV2NativeBinRodataDefs "lk_sf_native_bin_table" [lkSfV2BvSolveTableEntry] mv_kissat

/-- Full V2 module carrying `lkSfV2KissatRoDefs`. -/
@[expose] def lkSfV2KissatMod : LeanQbe.T.Module :=
  lkSfV2FullModWithRodata "lk_sf_native_bin_table" [lkSfV2BvSolveTableEntry]

/-- Complete `1,345`-fn x86-64 directive stream (`592` L1 + `13` L1b + `136` L2 V2 + `13` L2nb +
`108` L3b V2 + `483` Kissat/Bitblast `bvSolveNativeCert`, ZERO Layer-3a `Ind`). -/
@[expose] noncomputable def lkSfV2KissatAllX64Code : List x64Target.Directive :=
  lkSfRtX64AllCode ++ lkSfAccX64AllCode ++ lkSfV2TcX64AllCode ++
    lkSfV2NbHelperX64AllCode ++ lkSfV2AdX64AllCode ++ lkSfV2BvSolveFlatCode

theorem lkSfV2KissatAllX64Code_eq_certs :
    lkSfV2KissatAllX64Code =
      @List.append x64Target.Directive
        (@List.append x64Target.Directive
          (@List.append x64Target.Directive
            (@List.append x64Target.Directive
              (@List.append x64Target.Directive
                lkSfRtX64Cert.code lkSfV2AccX64Cert.code)
              lkSfV2TcX64SccCert.code)
            lkSfV2NbHelperX64Cert.code)
          lkSfV2AdX64Cert.code)
        NativeBvSolve.bvSolveNativeCert.code := by
  dsimp only [lkSfV2KissatAllX64Code, lkSfV2BvSolveFlatCode]
  rw [lkSfRtX64Cert_code_eq, lkSfV2AccX64Cert_code_eq_acc, lkSfV2TcX64SccCert_code_eq,
    lkSfV2NbHelperX64Cert_code_eq, lkSfV2AdX64Cert_code_eq, NativeBvSolve.bvSolveCode_eq_flatten]
  rfl

/-- All-6-conjuncts build predicate for the closed `1,345`-fn V2 Kissat NX `RoCodeImage`. -/
@[expose] def lkSfV2KissatX64Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs = .ok img ∧
  img.toCodeImage.checkValid lkSfV2RoExports = .ok img.toCodeImage ∧
  img.nxValid lkSfV2RoExports = true ∧
  checkRoImgConformsAt img lkSfV2KissatRoDefs = true ∧
  checkCodeOffsetsPosGen img lkSfV2AllFnAddrSyms = true ∧
  checkCodeOffsetsPosGen img lkSfV2ExtraCodeSyms = true

/-! ## 2. Pairwise-Distinct `1,345` Names, `abiClean`, & `noBareRelLabelProg` -/

private theorem lkSfV2RtX64_fns_eq_flat_top :
    lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq

private theorem lkSfV2AccX64_fns_eq_flat_top :
    lkSfAccHookMod.fns = lkSfV2AccX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AccX64MatMod_fns_eq.symm.trans lkSfV2AccX64MatMod_fns_flat_eq

private theorem lkSfV2NbHelperX64_fns_eq_flat_top :
    lkSfV2NbHelperMod.fns = lkSfV2NbHelperX64AllFlat.map TFlatFn.toFn :=
  lkSfV2NbHelperX64MatMod_fns_eq.symm.trans lkSfV2NbHelperX64MatMod_fns_flat_eq

private theorem lkSfV2AdX64_fns_eq_flat_top :
    lkSfV2AdLayerCodeMod.fns = lkSfV2AdX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AdX64MatMod_fns_eq.symm.trans lkSfV2AdX64MatMod_fns_flat_eq

private noncomputable def v2All1345NamesFlat : List String :=
  lkSfRtX64AllFlat.map TFlatFn.name ++
  lkSfV2AccX64AllFlat.map TFlatFn.name ++
  lkSfTcEngine_fns.map Fn.name ++
  lkSfV2NbHelperX64AllFlat.map TFlatFn.name ++
  lkSfV2AdX64AllFlat.map TFlatFn.name ++
  NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst

private def v2All1345NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr ((lkSfV2FullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name)

private theorem v2All1345Names_eq_flat :
    (lkSfV2FullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name = v2All1345NamesFlat := by
  dsimp only [lkSfV2FullMod, v2All1345NamesFlat]
  change (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfV2NbHelperMod.fns ++ lkSfV2AdLayerCodeMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name = _
  simp only [List.map_append]
  rw [lkSfV2RtX64_fns_eq_flat_top, lkSfV2AccX64_fns_eq_flat_top,
      lkSfV2NbHelperX64_fns_eq_flat_top, lkSfV2AdX64_fns_eq_flat_top,
      ← NativeBvSolve.bvSolveNativeCert.bounds_names]
  simp only [List.map_map, List.append_assoc]
  rfl

theorem lkSfV2KissatAllX64_namesNodup :
    ((lkSfV2FullMod.fns ++ bvSolveBufUnit.mod.fns).map Fn.name).Nodup := by
  rw [v2All1345Names_eq_flat]
  exact nodup_of_left_inv (fun s => v2All1345NamesBst.lookup s) _ 0 (by t_kernel_rfl)

theorem lkSfV2KissatAllX64_total_fns :
    (lkSfV2FullMod.fns ++ bvSolveBufUnit.mod.fns).length = 1345 := by
  have hlen : v2All1345NamesFlat.length = 1345 := by t_kernel_rfl
  have hmap := congrArg List.length v2All1345Names_eq_flat
  simp only [List.length_map] at hmap
  omega

theorem lkSfV2KissatAllX64Code_abiClean : abiClean lkSfV2KissatAllX64Code = true := by
  dsimp only [lkSfV2KissatAllX64Code]
  simp only [abiClean_append, lkSfV2RtX64AllCode_abiClean, lkSfV2AccX64AllCode_abiClean,
    lkSfV2TcX64AllCode_abiClean, lkSfV2NbHelperX64AllCode_abiClean,
    lkSfV2AdX64AllCode_abiClean, lkSfV2BvSolveFlatCode_abiClean, Bool.and_self]

theorem lkSfV2KissatAllX64Code_noBareRel : noBareRelLabelProg lkSfV2KissatAllX64Code = true := by
  dsimp only [lkSfV2KissatAllX64Code]
  simp only [noBareRelLabelProg_append, lkSfRtX64AllCode_noBareRel, lkSfAccX64AllCode_noBareRel,
    lkSfV2TcX64AllCode_noBareRel, lkSfV2NbHelperX64AllCode_noBareRel,
    lkSfV2AdX64AllCode_noBareRel, lkSfV2BvSolveFlatCode_noBareRel, Bool.and_self]

/-! ## 3. Spatially-Disjoint `.rodata` Extraction (`mv_kissat` `⋆` `SfNativeBinTableMem`) -/

private theorem bv_toInt_take_v2 {w : Nat} (v : BitVec w) : v.toInt.take w = (v.toNat : Int) := by
  dsimp only [Int.take]
  have hlt : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
  have hnn : (0 : Int) ≤ (v.toNat : Int) := Int.natCast_nonneg _
  rw [BitVec.toInt]
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnn hlt

private theorem u64ToLeBytes_eq_int_toBytes_v2 (v : BitVec 64) :
    u64ToLeBytes v = Int.toBytes 8 v.toInt := by
  have hnat : u64ToLeBytes v = Int.toBytes 8 (v.toNat : Int) := by
    have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
    have hsh : ∀ n k : Nat, n >>> k = n / 2 ^ k := fun n k => Nat.shiftRight_eq_div_pow n k
    have hed : ∀ n : Nat, ((n : Int) / (256 : Int)) = ((n / 256 : Nat) : Int) := fun _ => rfl
    have hdiv : ∀ n k : Nat, n / 2 ^ k / 256 = n / 2 ^ (k + 8) := fun n k => by
      rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    simp only [u64ToLeBytes, Int.toBytes, Int.take, h255, hsh, hed]
    have h8 : v.toNat / 256 = v.toNat / 2 ^ 8 := rfl
    rw [h8, hdiv, hdiv, hdiv, hdiv, hdiv, hdiv]
    rfl
  rw [hnat, ← bv_toInt_take_v2 v]
  exact Int.toBytes_emod 8 v.toInt

private theorem eq_u64ToLeBytes_at_eq_cell64_v2 (p v : BitVec 64) :
    Eq ((u64ToLeBytes v).At p) = cell64 p v := by
  rw [u64ToLeBytes_eq_int_toBytes_v2]
  change Eq ((Int.toBytes 8 v.toInt).At p) =
    Eq ((Int.toBytes (i64.bytes) ((toBits i64 v).setWidth (8 * i64.bytes)).toInt).At p)
  rfl

private theorem evalBytesAt_single_bytes {roAddr : RoEnv} {ca : CodeAddrEnv}
    {nm : Sym} {al : Nat} {g : Bool} {ba : ByteArray} {bs : List UInt8}
    (h : ({ name := nm, align := al, items := [.bytes ba], isGlobal := g } :
      RodataDef).evalBytesAt roAddr ca = some bs) :
    bs = ba.data.toList := by
  unfold RodataDef.evalBytesAt at h
  simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure,
    List.append_nil, Option.some.injEq] at h
  exact h.symm

private theorem evalBytesAt_bvSolveEntry {ro : RoState} {bs : List UInt8}
    (h : RodataItem.listEvalBytesAt ro.addr ro.codeAddr
      (nativeBinEntryRodataItems lkSfV2BvSolveTableEntry) = some bs) :
    ∃ pTrig pFn : BitVec 64,
      ro.addr "lk_sf_nb_trig_bv_solve" = some pTrig ∧
      ro.codeAddr "bv_solve_bytes_buf" = some pFn ∧
      bs = u64ToLeBytes pTrig ++
           u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize) ++
           u64ToLeBytes pFn ++
           u64ToLeBytes (BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap) ++
           u64ToLeBytes 0#64 := by
  unfold nativeBinEntryRodataItems lkSfV2BvSolveTableEntry VerifiedNativeBin.toTableEntry
    bvSolveVerifiedBin at h
  simp only [RodataItem.listEvalBytesAt, RodataItem.evalBytesAt, bind, Option.bind, pure] at h
  cases htr : ro.addr "lk_sf_nb_trig_bv_solve" with
  | none => rw [htr] at h; simp at h
  | some pTrig =>
    rw [htr] at h; simp only [Option.map_some] at h
    cases hfn : ro.codeAddr "bv_solve_bytes_buf" with
    | none => rw [hfn] at h; simp at h
    | some pFn =>
      rw [hfn] at h; simp only [Option.map_some, Option.some.injEq] at h
      refine ⟨pTrig, pFn, rfl, rfl, ?_⟩
      simp only [Int64.toBitVec_zero, BitVec.add_zero, List.append_nil] at h
      simpa [bvSolveVerifiedBin, List.append_assoc] using h.symm

private theorem bvSolveEntryBytes_at_eq_tableMem (p : BitVec 64) (ev : NativeBinEntryVal) :
    Eq ((u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen ++ u64ToLeBytes ev.fnPtr ++
      u64ToLeBytes ev.maxWork ++ u64ToLeBytes ev.outLen).At p) =
    lkSfNativeBinTableMem p [ev] := by
  have h8 : ∀ v : BitVec 64, (u64ToLeBytes v).length = 8 := fun _ => rfl
  have h16 : (u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen).length = 16 := rfl
  have h24 : (u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen ++
      u64ToLeBytes ev.fnPtr).length = 24 := rfl
  have h32 : (u64ToLeBytes ev.trigPtr ++ u64ToLeBytes ev.trigLen ++
      u64ToLeBytes ev.fnPtr ++ u64ToLeBytes ev.maxWork).length = 32 := rfl
  rw [eq_append_At p _ _ (by rw [h32, h8]; decide), h32,
      eq_append_At p _ _ (by rw [h24, h8]; decide), h24,
      eq_append_At p _ _ (by rw [h16, h8]; decide), h16,
      eq_append_At p _ _ (by rw [h8, h8]; decide), h8,
      eq_u64ToLeBytes_at_eq_cell64_v2, eq_u64ToLeBytes_at_eq_cell64_v2,
      eq_u64ToLeBytes_at_eq_cell64_v2, eq_u64ToLeBytes_at_eq_cell64_v2,
      eq_u64ToLeBytes_at_eq_cell64_v2]
  simp only [lkSfNativeBinTableMem, lkSfNativeBinEntryMem, sep_emp]

private theorem rodataMemAt_cons_elim {roAddr : RoEnv} {ca : CodeAddrEnv}
    {d : RodataDef} {ds : List RodataDef} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (rodataMemAt roAddr ca (d :: ds) ⋆ R) m) :
    ∃ p bs, roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
      (Eq (bs.At p) ⋆ (rodataMemAt roAddr ca ds ⋆ R)) m := by
  dsimp only [rodataMemAt] at hm
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨p, bs, ha, he, _, _, _, h12⟩, hR⟩
  have hm' : ((Eq (bs.At p) ⋆ rodataMemAt roAddr ca ds) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, h12, hR⟩
  exact ⟨p, bs, ha, he, sep_cast hm' (sep_assoc _ _ _)⟩

private theorem mv_kissat_len_eq : mv_kissat.length = 2018 := by t_kernel_rfl

/-- **Joint Spatially-Disjoint `.rodata` Extraction Theorem (`<= std3`):**
From `RoConformsAt lkSfV2KissatMod ro`, simultaneously extracts BOTH
`SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64` AND
`bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64` **SPATIALLY DISJOINT (`⋆`)** inside `ro.mem`! -/
theorem rodataMemAt_extract_v2NativeBinTable_and_builtinMv {ro : RoState}
    (hconf : RoConformsAt lkSfV2KissatMod ro) :
    ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem := by
  obtain ⟨_, R0, hm0⟩ := hconf
  have hroEq : lkSfV2KissatMod.rodata =
      [ RodataDef.ofBytes "lk_sf_nb_trig_bv_solve"
          lkSfV2BvSolveTableEntry.triggerName.toUTF8 1 false
      , { name := "lk_sf_native_bin_table", align := 8
          items := nativeBinEntryRodataItems lkSfV2BvSolveTableEntry, isGlobal := true }
      , { name := "lk_sf_native_bin_count", align := 8
          items := [.bytes (ByteArray.mk (u64ToLeBytes 1#64).toArray)], isGlobal := true }
      , { name := "lk_sf_v2_builtin_mv_bytes", align := 8
          items := [.bytes (ByteArray.mk mv_kissat.toArray)], isGlobal := true }
      , { name := "lk_sf_v2_builtin_mv_len_val", align := 8
          items := [.bytes (ByteArray.mk (u64ToLeBytes 2018#64).toArray)]
          isGlobal := true } ] := by
    have hne : mv_kissat.isEmpty = false := by decide
    unfold lkSfV2KissatMod lkSfV2FullModWithRodata mkLkSfV2NativeBinRodataDefs
      mkNativeBinRodataDefs mkLkSfV2BuiltinMvRodataDefs
    dsimp only
    rw [hne, mv_kissat_len_eq]
    rfl
  rw [hroEq] at hm0
  obtain ⟨pStr, bsStr, haStr, heStr, hm1⟩ := rodataMemAt_cons_elim hm0
  obtain ⟨mStr, mRest1, hu1, hd1, hStr, hm1r⟩ := sep_iff.mp hm1
  obtain ⟨tblPtr, bsTbl, haTbl, heTbl, hm2⟩ := rodataMemAt_cons_elim hm1r
  obtain ⟨mTbl, mRest2, hu2, hd2, hTbl, hm2r⟩ := sep_iff.mp hm2
  obtain ⟨cntPtr, bsCnt, haCnt, heCnt, hm3⟩ := rodataMemAt_cons_elim hm2r
  obtain ⟨mCnt, mRest3, hu3, hd3, hCnt, hm3r⟩ := sep_iff.mp hm3
  obtain ⟨mvPtr, bsMv, haMv, heMv, hm4⟩ := rodataMemAt_cons_elim hm3r
  obtain ⟨mMv, mRest4, hu4, hd4, hMv, hm4r⟩ := sep_iff.mp hm4
  obtain ⟨mvLenPtr, bsMvL, haMvL, heMvL, hm5⟩ := rodataMemAt_cons_elim hm4r
  have hbsStr : bsStr = bvSolveVerifiedBin.triggerName.toUTF8.data.toList :=
    evalBytesAt_single_bytes heStr
  have hbsCnt : bsCnt = u64ToLeBytes 1#64 := evalBytesAt_single_bytes heCnt
  have hbsMv : bsMv = mv_kissat := evalBytesAt_single_bytes heMv
  have hbsMvL : bsMvL = u64ToLeBytes 2018#64 := evalBytesAt_single_bytes heMvL
  obtain ⟨pTrig, fnPtr, htrEq, hfnEq, hbsTbl⟩ := evalBytesAt_bvSolveEntry heTbl
  have hpTrigEq : pStr = pTrig := Option.some.inj (haStr.symm.trans htrEq)
  subst hpTrigEq; subst hbsStr; subst hbsCnt; subst hbsMv; subst hbsMvL; subst hbsTbl
  let ev : NativeBinEntryVal :=
    { trigPtr := pStr
      trigLen := BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize
      fnPtr := fnPtr
      maxWork := BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap
      outLen := 0#64 }
  have hTblMem : lkSfNativeBinTableMem tblPtr [ev] mTbl := by
    rw [← bvSolveEntryBytes_at_eq_tableMem tblPtr ev]; exact hTbl
  have hCntMem : cell64 cntPtr 1#64 mCnt := by
    rw [← eq_u64ToLeBytes_at_eq_cell64_v2]; exact hCnt
  have hMvLenMem :
      (cell64 mvLenPtr 2018#64 ⋆ (rodataMemAt ro.addr ro.codeAddr [] ⋆ R0)) mRest4 := by
    rw [← eq_u64ToLeBytes_at_eq_cell64_v2]; exact hm5
  have hFull :
      (bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆
       (lkSfNativeBinTableMem tblPtr [ev] ⋆
        (cell64 cntPtr 1#64 ⋆
         (bytes mvPtr mv_kissat ⋆
          (cell64 mvLenPtr 2018#64 ⋆
           (rodataMemAt ro.addr ro.codeAddr [] ⋆ R0)))))) ro.mem := by
    refine sep_iff.mpr ⟨mStr, mRest1, hu1, hd1, hStr, ?_⟩
    refine sep_iff.mpr ⟨mTbl, mRest2, hu2, hd2, hTblMem, ?_⟩
    refine sep_iff.mpr ⟨mCnt, mRest3, hu3, hd3, hCntMem, ?_⟩
    exact sep_iff.mpr ⟨mMv, mRest4, hu4, hd4, hMv, hMvLenMem⟩
  have hReassoc :
      (((lkSfNativeBinTableMem tblPtr [ev] ⋆
         (bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆ emp)) ⋆
        cell64 cntPtr 1#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆
       (rodataMemAt ro.addr ro.codeAddr [] ⋆ R0)) ro.mem := by
    have h' :
        (((lkSfNativeBinTableMem tblPtr [ev] ⋆
           bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList) ⋆
          cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆
         (rodataMemAt ro.addr ro.codeAddr [] ⋆ R0)) ro.mem := by
      framecalc using hFull
    rwa [sep_emp]
  have hImp : ∀ m,
      (lkSfNativeBinTableMem tblPtr [ev] ⋆
        (bytes pStr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆ emp)) m →
      SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr m := by
    intro m hm
    refine ⟨by decide, [(ev, bvSolveVerifiedBin.triggerName.toUTF8.data.toList)], rfl, ?_, hm⟩
    intro i hi hiE
    have hi0 : i = 0 := by simp at hi; omega
    subst hi0
    refine ⟨hfnEq, rfl, rfl, ?_, ?_⟩
    · change bvSolveVerifiedBin.triggerName.toUTF8.data.toList.length =
        (BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize).toNat
      decide
    · change (BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize).toNat < 2 ^ 64
      decide
  refine ⟨tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, rodataMemAt ro.addr ro.codeAddr [] ⋆ R0,
    haTbl, haCnt, hfnEq, haMv, haMvL, mv_kissat_len_eq, ?_⟩
  rcases sep_iff.mp hReassoc with ⟨mAB, mR, huAB, hdAB, hAB, hR⟩
  rcases sep_iff.mp hAB with ⟨mA, mB, huA, hdA, hA, hB⟩
  rcases sep_iff.mp hA with ⟨mA1, mA2, huA1, hdA1, hA1, hA2⟩
  exact sep_iff.mpr ⟨mAB, mR, huAB, hdAB,
    sep_iff.mpr ⟨mA, mB, huA, hdA,
      sep_iff.mpr ⟨mA1, mA2, huA1, hdA1, hImp mA1 hA1, hA2⟩, hB⟩, hR⟩

/-- Extract baked-in `mv_kissat` (`2018` B) + `lk_sf_v2_builtin_mv_len_val = 2018` from `ro.mem`. -/
theorem rodataMemAt_extract_v2BuiltinMv {ro : RoState} (hconf : RoConformsAt lkSfV2KissatMod ro) :
    ∃ (mvPtr mvLenPtr : BitVec 64) (R : Mem 64 → Prop),
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64 ⋆ R) ro.mem := by
  obtain ⟨tblPtr, cntPtr, _, mvPtr, mvLenPtr, R, _, _, _, haMv, haMvL, hlen, hmem⟩ :=
    rodataMemAt_extract_v2NativeBinTable_and_builtinMv hconf
  refine ⟨mvPtr, mvLenPtr,
    (SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆ R,
    haMv, haMvL, hlen, ?_⟩
  framecalc using hmem

/-- Extract `SfNativeBinTableMem ro [bvSolveVerifiedBin]` + `lk_sf_native_bin_count = 1`
from `ro.mem`. -/
theorem rodataMemAt_extract_v2NativeBinTable {ro : RoState}
    (hconf : RoConformsAt lkSfV2KissatMod ro) :
    ∃ (tblPtr cntPtr fnPtr : BitVec 64) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
      (SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64 ⋆ R) ro.mem := by
  obtain ⟨tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, R, haTbl, haCnt, hfn, _, _, _, hmem⟩ :=
    rodataMemAt_extract_v2NativeBinTable_and_builtinMv hconf
  refine ⟨tblPtr, cntPtr, fnPtr,
    (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R, haTbl, haCnt, hfn, ?_⟩
  framecalc using hmem

private theorem ro_codeAddr_ne_zero_of_checkCodeOffsetsPosGen {img : RoCodeImage} {syms : List Sym}
    (hpos : checkCodeOffsetsPosGen img syms = true) (baseAddr : Int64)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    ∀ s ∈ syms, ∃ p : BitVec 64,
      (img.roStateAtWith baseAddr (fun _ => none)).codeAddr s = some p ∧ p ≠ 0#64 := by
  dsimp only [checkCodeOffsetsPosGen] at hpos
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

/-- From `lkSfV2KissatX64Built img`, extract `LkSfV2CodeAddrsNonNull ro`,
`RoConformsAt lkSfV2KissatMod ro`, and spatially-disjoint table + count + `mv_kissat` + `mv_len`
in `ro.mem` at every 4 KiB-aligned non-wrapping `baseAddr`. -/
theorem ro_v2_codeAddrs_and_rodata_of_built {img : RoCodeImage}
    (hbuilt : lkSfV2KissatX64Built img)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    LkSfV2CodeAddrsNonNull ro ∧
    RoConformsAt lkSfV2KissatMod ro ∧
    ∃ (tblPtr cntPtr fnPtr mvPtr mvLenPtr : BitVec 64) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblPtr ∧
      ro.addr "lk_sf_native_bin_count" = some cntPtr ∧
      ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
      fnPtr ≠ 0#64 ∧
      ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr ∧
      ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr ∧
      mv_kissat.length = 2018 ∧
      ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
       (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ R) ro.mem := by
  intro ro
  have hA := ro_codeAddr_ne_zero_of_checkCodeOffsetsPosGen hbuilt.2.2.2.2.1 baseAddr hfit
  have hB := ro_codeAddr_ne_zero_of_checkCodeOffsetsPosGen hbuilt.2.2.2.2.2 baseAddr hfit
  have hAddrs : LkSfV2CodeAddrsNonNull ro := ⟨hA, hB⟩
  have hconfImg : RoImgConformsAt img lkSfV2KissatMod :=
    RoImgConformsAt.of_check hbuilt.2.2.2.1
  have hconf : RoConformsAt lkSfV2KissatMod ro := hconfImg baseAddr halign hfit
  obtain ⟨tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, R, haTbl, haCnt, hfn, haMv, haMvL, hlen, hm⟩ :=
    rodataMemAt_extract_v2NativeBinTable_and_builtinMv hconf
  have hBvMem : "bv_solve_bytes_buf" ∈ lkSfV2ExtraCodeSyms := by decide
  obtain ⟨fnPtr', hfn', hfnNe'⟩ := hB "bv_solve_bytes_buf" hBvMem
  have hfnEq : fnPtr = fnPtr' := Option.some.inj (hfn.symm.trans hfn')
  exact ⟨hAddrs, hconf, tblPtr, cntPtr, fnPtr, mvPtr, mvLenPtr, R,
    haTbl, haCnt, hfn, hfnEq ▸ hfnNe', haMv, haMvL, hlen, hm⟩

/-! ## 4. Extern-Resolution, `Nodup`, & Legality Proofs for the V2 8 MiB DAG -/

private def v2FlatAt? : List TFlatFn → Nat → Option TFlatFn
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => v2FlatAt? xs n

private theorem v2FlatAt?_mem : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    v2FlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (v2FlatAt?_mem h)

private theorem exists_fn_of_v2FlatAt? {fns : List Fn} {tfs : List TFlatFn}
    (hflat : fns = tfs.map TFlatFn.toFn) {e : SigEntry} {idx : Nat}
    (h : (match v2FlatAt? tfs idx with
          | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) e
          | none => false) = true) :
    ∃ f ∈ fns, f.name = e.1 ∧ f.as = e.2.1 ∧ f.rs = e.2.2 := by
  rw [hflat]
  cases hget : v2FlatAt? tfs idx with
  | none => rw [hget] at h; cases h
  | some tf =>
    rw [hget] at h
    have hsig : (tf.name, tf.as, tf.rs) = e := SigEntry.beq_iff_eq.mp h
    rcases e with ⟨nm, as, bs⟩
    cases hsig
    exact ⟨tf.toFn, List.mem_map.mpr ⟨tf, v2FlatAt?_mem hget, rfl⟩, rfl, rfl, rfl⟩

private def checkV2Zip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && checkV2Zip f as bs
  | _, _ => false

private theorem checkV2Zip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, checkV2Zip f xs ys = true → ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, y0 :: _, h, x, hx => by
    dsimp only [checkV2Zip] at h
    obtain ⟨h0, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y0, h0⟩
    · exact checkV2Zip_mem hr x hx'

private def checkSfV2FlatEntry (tfs : List TFlatFn) (b : Nat)
    (p : SigEntry × Nat) (idx : Nat) : Bool :=
  (Nat.ble b p.2 && Nat.ble p.2 8388608) &&
  (match v2FlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem checkSfV2FlatEntry_sound {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : checkSfV2FlatEntry tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [checkSfV2FlatEntry] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  obtain ⟨f, hf, hnm, has, hrs⟩ := exists_fn_of_v2FlatAt? hflat hsig
  have hleNat : p.2 ≤ 8388608 := Nat.le_of_ble_eq_true hle
  refine ⟨⟨f, hf, hnm, has, hrs, Nat.le_of_ble_eq_true hge⟩, ?_⟩
  change p.2 + 8 ≤ 2 ^ 64; omega

private theorem v2_disj_of_append_nodup {α : Type} {xs ys : List α}
    (h : (xs ++ ys).Nodup) : ∀ x ∈ xs, x ∉ ys :=
  fun x hx hy => (List.nodup_append.mp h).2.2 x hx x hy rfl

private theorem lkSfV2RtX64_fns_eq_flat :
    lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfV2RtX64_fns_eq_flat_top

private theorem v2_lkSfRtX64_fns_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [lkSfV2RtX64_fns_eq_flat, List.map_map]
  exact nodup_of_left_inv (fun s => lkSfRtX64NamesBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfV2AccX64_fns_eq_flat :
    lkSfAccHookMod.fns = lkSfV2AccX64AllFlat.map TFlatFn.toFn :=
  lkSfV2AccX64_fns_eq_flat_top

private theorem lkSfV2NbHelperX64_fns_eq_flat :
    lkSfV2NbHelperMod.fns = lkSfV2NbHelperX64AllFlat.map TFlatFn.toFn :=
  lkSfV2NbHelperX64_fns_eq_flat_top

private theorem lkSfV2SyncX64_fns_eq_flat :
    lkSfV2SyncMod.fns = lkSfV2SyncX64PlainAllFlat.map TFlatFn.toFn :=
  lkSfV2SyncX64PlainMatMod_fns_eq.symm.trans lkSfV2SyncX64PlainMatMod_fns_flat_eq

private theorem lkSfV2CbCoreX64_fns_eq_flat :
    lkSfV2CbCoreMod.fns = lkSfV2CbCoreX64AllFlat.map TFlatFn.toFn :=
  lkSfV2CbCoreX64MatMod_fns_eq.symm.trans lkSfV2CbCoreX64MatMod_fns_flat_eq

private theorem v2_lkSfAccX64Ext0_eq : lkSfAccX64Ext0 = lkSfV2AccX64Ext0 := by t_kernel_rfl

private theorem lkSfV2TcX64BudgetMod_wf : ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkSfV2TcX64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkSfV2TcX64PlainBudgetMod_wf :
    ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkSfV2TcX64PlainBudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkSfV2TcX64BudgetMod_leg :
    ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  have hchk : lkSfV2TcX64FlatFns.all (fun tf =>
      (x64LegalTarget.legalSig tf.as == tf.as) &&
      (x64LegalTarget.legalSig tf.rs == tf.rs)) = true := by t_kernel_rfl
  intro f hf
  rw [lkSfV2TcX64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp hf
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hchk tf htf)
  exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hr⟩

private theorem lkSfV2TcX64PlainBudgetMod_leg :
    ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  intro f hf
  rw [lkSfV2TcX64PlainBudgetMod_fns_flat_eq, ← lkSfV2TcX64BudgetMod_fns_flat_eq] at hf
  exact lkSfV2TcX64BudgetMod_leg f hf

private def v2L2AndExtBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst)

private theorem v2L2AndExt_nodup :
    (lkSfV2TcX64FlatFns.map TFlatFn.name ++ lkSfV2TcX64ExtSigs.map Prod.fst).Nodup :=
  nodup_of_left_inv (fun s => v2L2AndExtBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfV2X64_hExtSigs2Nodup : (lkSfV2TcX64ExtSigs.map Prod.fst).Nodup :=
  (List.nodup_append.mp v2L2AndExt_nodup).2.1

private theorem lkSfV2X64_hL2DisjExt :
    ∀ nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfV2TcX64ExtSigs.map Prod.fst := by
  rw [lkSfV2TcX64BudgetMod_fns_flat_eq, List.map_map]
  exact v2_disj_of_append_nodup v2L2AndExt_nodup

private theorem lkSfV2X64_hL2PlainDisjExt :
    ∀ nm ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfV2TcX64ExtSigs.map Prod.fst := by
  rw [lkSfV2TcX64PlainBudgetMod_fns_flat_eq, List.map_map]
  exact v2_disj_of_append_nodup v2L2AndExt_nodup

private theorem lkSfV2NbHelper_fns_nodup : (lkSfV2NbHelperMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV2NbHelperMod.fns.map Fn.name) = true)

private theorem lkSfV2Sync_fns_nodup : (lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV2SyncMod.fns.map Fn.name) = true)

private theorem lkSfV2CbCore_fns_nodup : (lkSfV2CbCoreMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV2CbCoreMod.fns.map Fn.name) = true)

private theorem lkSfV2AccelCb_fns_nodup : (lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup (lkSfV2AccelCbMod.fns.map Fn.name) = true)

private meta def mkV2ExtSrc1 (l1 : List String) (ext : List (SigEntry × Nat)) : List Nat :=
  ext.map fun p => (l1.findIdx? (· == p.1.1)).getD 0

private meta def mkV2ExtSrcPairs (l1 l1b l2 l2nb : List String)
    (ext : List (SigEntry × Nat)) : List (Nat × Nat) :=
  ext.map fun p =>
    match l1.findIdx? (· == p.1.1) with
    | some i => (0, i)
    | none => match l1b.findIdx? (· == p.1.1) with
      | some i => (1, i)
      | none => match l2.findIdx? (· == p.1.1) with
        | some i => (2, i)
        | none => (3, (l2nb.findIdx? (· == p.1.1)).getD 0)

private def v2Ext1bSrc : List Nat := by_elab
  return Lean.toExpr (mkV2ExtSrc1 (lkSfRtLive_fns.map Fn.name) lkSfV2AccX64Ext0)

private def v2Ext2nbSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkV2ExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name) [] [] lkSfV2NbHelperX64Ext0)

private def v2Ext2Src : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkV2ExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name) [] [] lkSfV2TcX64ExtBounds)

private def v2Ext2PlainSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkV2ExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name) [] [] lkSfV2TcX64PlainExtBounds)

private def v2ExtSyncSrc : List Nat := by_elab
  return Lean.toExpr (mkV2ExtSrc1 ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)
    lkSfV2SyncX64PlainExt0)

private def v2ExtCbCoreSrc : List (Nat × Nat) := by_elab
  let l1 := lkSfRtLive_fns.map Fn.name
  let l1b := lkSfAccHook_fns.map Fn.name
  let l2 := (sccOrder lkSfTcEngine_fns).flatten.map Fn.name
  let l2nb := lkSfV2NbHelper_fns.map Fn.name
  let sy := lkSfV2SyncMod.fns.map Fn.name
  let pairs := lkSfV2CbCoreX64Ext0.map fun p =>
    match l1.findIdx? (· == p.1.1) with
    | some i => (0, i)
    | none => match l1b.findIdx? (· == p.1.1) with
      | some i => (1, i)
      | none => match l2.findIdx? (· == p.1.1) with
        | some i => (2, i)
        | none => match l2nb.findIdx? (· == p.1.1) with
          | some i => (3, i)
          | none => (4, (sy.findIdx? (· == p.1.1)).getD 0)
  return Lean.toExpr pairs

private def v2ExtAccelCbSrc : List Nat := by_elab
  return Lean.toExpr (mkV2ExtSrc1 (lkSfV2CbCore_fns.map Fn.name) lkSfV2AccelCbX64Ext0)

private def v2Ext3bSrc : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkV2ExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name)
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)
    (lkSfV2NbHelper_fns.map Fn.name) lkSfV2AdX64Ext0)

private def v2Ext1bAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfV2AccX64Ext0.map fun p => p.1.1) ++ lkSfAccHook_fns.map Fn.name)

private def v2Ext2nbAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfV2NbHelperX64Ext0.map fun p => p.1.1) ++ lkSfV2NbHelper_fns.map Fn.name)

private def v2ExtCbCoreAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfV2CbCoreX64Ext0.map fun p => p.1.1) ++ lkSfV2CbCore_fns.map Fn.name)

private def v2Ext3bAndFnBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfV2AdX64Ext0.map fun p => p.1.1) ++ lkSfV2AdLayer_fns.map Fn.name)

private theorem v2Ext1b_nodup :
    ((lkSfV2AccX64Ext0.map fun p => p.1.1) ++ lkSfAccHookMod.fns.map Fn.name).Nodup :=
  nodup_of_left_inv (fun s => v2Ext1bAndFnBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem v2Ext2nb_nodup :
    ((lkSfV2NbHelperX64Ext0.map fun p => p.1.1) ++ lkSfV2NbHelperMod.fns.map Fn.name).Nodup :=
  nodup_of_left_inv (fun s => v2Ext2nbAndFnBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem v2ExtSync_nodup :
    ((lkSfV2SyncX64PlainExt0.map fun p => p.1.1) ++ lkSfV2SyncMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl)

private theorem v2ExtCbCore_nodup :
    ((lkSfV2CbCoreX64Ext0.map fun p => p.1.1) ++ lkSfV2CbCoreMod.fns.map Fn.name).Nodup :=
  nodup_of_left_inv (fun s => v2ExtCbCoreAndFnBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem v2ExtAccelCb_nodup :
    ((lkSfV2AccelCbX64Ext0.map fun p => p.1.1) ++ lkSfV2AccelCbMod.fns.map Fn.name).Nodup :=
  listNodup_nodup (by t_kernel_rfl)

private theorem v2Ext3b_nodup :
    ((lkSfV2AdX64Ext0.map fun p => p.1.1) ++ lkSfV2AdLayerCodeMod.fns.map Fn.name).Nodup :=
  nodup_of_left_inv (fun s => v2Ext3bAndFnBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem v2_hExt1bEq :
    ∀ p ∈ lkSfV2AccX64Ext0, ∀ q ∈ lkSfV2AccX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq heq => congrArg Prod.snd
    (eq_of_map_nodup_multi (List.nodup_append.mp v2Ext1b_nodup).1 p hp q hq heq)

private theorem v2_hExt1bDisj :
    ∀ p ∈ lkSfV2AccX64Ext0, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name :=
  fun p hp => v2_disj_of_append_nodup v2Ext1b_nodup p.1.1 (List.mem_map_of_mem hp)

private theorem v2_hExt2nbEq :
    ∀ p ∈ lkSfV2NbHelperX64Ext0, ∀ q ∈ lkSfV2NbHelperX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq heq => congrArg Prod.snd
    (eq_of_map_nodup_multi (List.nodup_append.mp v2Ext2nb_nodup).1 p hp q hq heq)

private theorem v2_hExt2nbDisj :
    ∀ p ∈ lkSfV2NbHelperX64Ext0, p.1.1 ∉ lkSfV2NbHelperMod.fns.map Fn.name :=
  fun p hp => v2_disj_of_append_nodup v2Ext2nb_nodup p.1.1 (List.mem_map_of_mem hp)

private theorem v2_hExtSyncEq :
    ∀ p ∈ lkSfV2SyncX64PlainExt0, ∀ q ∈ lkSfV2SyncX64PlainExt0, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq heq => congrArg Prod.snd
    (eq_of_map_nodup_multi (List.nodup_append.mp v2ExtSync_nodup).1 p hp q hq heq)

private theorem v2_hExtSyncDisj :
    ∀ p ∈ lkSfV2SyncX64PlainExt0, p.1.1 ∉ lkSfV2SyncMod.fns.map Fn.name :=
  fun p hp => v2_disj_of_append_nodup v2ExtSync_nodup p.1.1 (List.mem_map_of_mem hp)

private theorem v2_hExtCbCoreEq :
    ∀ p ∈ lkSfV2CbCoreX64Ext0, ∀ q ∈ lkSfV2CbCoreX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq heq => congrArg Prod.snd
    (eq_of_map_nodup_multi (List.nodup_append.mp v2ExtCbCore_nodup).1 p hp q hq heq)

private theorem v2_hExtCbCoreDisj :
    ∀ p ∈ lkSfV2CbCoreX64Ext0, p.1.1 ∉ lkSfV2CbCoreMod.fns.map Fn.name :=
  fun p hp => v2_disj_of_append_nodup v2ExtCbCore_nodup p.1.1 (List.mem_map_of_mem hp)

private theorem v2_hExtAccelCbEq :
    ∀ p ∈ lkSfV2AccelCbX64Ext0, ∀ q ∈ lkSfV2AccelCbX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq heq => congrArg Prod.snd
    (eq_of_map_nodup_multi (List.nodup_append.mp v2ExtAccelCb_nodup).1 p hp q hq heq)

private theorem v2_hExtAccelCbDisj :
    ∀ p ∈ lkSfV2AccelCbX64Ext0, p.1.1 ∉ lkSfV2AccelCbMod.fns.map Fn.name :=
  fun p hp => v2_disj_of_append_nodup v2ExtAccelCb_nodup p.1.1 (List.mem_map_of_mem hp)

private theorem v2_hExt3bEq :
    ∀ p ∈ lkSfV2AdX64Ext0, ∀ q ∈ lkSfV2AdX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  fun p hp q hq heq => congrArg Prod.snd
    (eq_of_map_nodup_multi (List.nodup_append.mp v2Ext3b_nodup).1 p hp q hq heq)

private theorem v2_hExt3bDisj :
    ∀ p ∈ lkSfV2AdX64Ext0, p.1.1 ∉ lkSfV2AdLayerCodeMod.fns.map Fn.name :=
  fun p hp => v2_disj_of_append_nodup v2Ext3b_nodup p.1.1 (List.mem_map_of_mem hp)

private theorem v2_hExt2Eq :
    ∀ p ∈ lkSfV2TcX64ExtBounds, ∀ q ∈ lkSfV2TcX64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd : (lkSfV2TcX64ExtBounds.map fun p => p.1.1).Nodup :=
    listNodup_nodup (by t_kernel_rfl)
  exact fun p hp q hq heq => congrArg Prod.snd (eq_of_map_nodup_multi hnd p hp q hq heq)

private theorem v2_hExt2PlainEq :
    ∀ p ∈ lkSfV2TcX64PlainExtBounds, ∀ q ∈ lkSfV2TcX64PlainExtBounds,
      p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd : (lkSfV2TcX64PlainExtBounds.map fun p => p.1.1).Nodup :=
    listNodup_nodup (by t_kernel_rfl)
  exact fun p hp q hq heq => congrArg Prod.snd (eq_of_map_nodup_multi hnd p hp q hq heq)

private theorem lkSfV2AccX64Cert_bound_eq (nm : Sym) :
    lkSfV2AccX64Cert.bound nm = (lookupFnBound lkSfV2AccX64AllBnds nm).getD 0 := by
  change (lookupFnBound (lkSfV2AccX64AllBnds ++ []) nm).getD 0 = _
  rw [List.append_nil]

private theorem v2_hExt1bMem :
    ∀ p ∈ lkSfV2AccX64Ext0,
      (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (checkSfV2FlatEntry lkSfRtX64AllFlat 1280)
      lkSfV2AccX64Ext0 v2Ext1bSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨idx, h⟩ := checkV2Zip_mem hchk p hp
  exact checkSfV2FlatEntry_sound lkSfV2RtX64_fns_eq_flat h

private theorem v2_hExt2nbMem :
    ∀ p ∈ lkSfV2NbHelperX64Ext0,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2 ∧
          lkSfV2AccX64Cert.bound f.name ≤ p.2)) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (fun p tag =>
      match tag.1 with
      | 0 => checkSfV2FlatEntry lkSfRtX64AllFlat 1280 p tag.2
      | _ => checkSfV2FlatEntry lkSfV2AccX64AllFlat 1536 p tag.2 &&
             Nat.ble ((lookupFnBound lkSfV2AccX64AllBnds p.1.1).getD 0) p.2)
      lkSfV2NbHelperX64Ext0 v2Ext2nbSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨tag, idx⟩, h⟩ := checkV2Zip_mem hchk p hp
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2RtX64_fns_eq_flat h
    exact ⟨Or.inl hf, hfit⟩
  | succ _ =>
    obtain ⟨h1, hble⟩ := Bool.and_eq_true _ _ |>.mp h
    obtain ⟨⟨f, hf, hnm, ha, hr, h1536⟩, hfit⟩ :=
      checkSfV2FlatEntry_sound lkSfV2AccX64_fns_eq_flat h1
    have hbd : lkSfV2AccX64Cert.bound f.name ≤ p.2 := by
      rw [hnm, lkSfV2AccX64Cert_bound_eq]
      exact Nat.le_of_ble_eq_true hble
    exact ⟨Or.inr ⟨f, hf, hnm, ha, hr, h1536, hbd⟩, hfit⟩

private theorem v2_hExt2PlainMem :
    ∀ p ∈ lkSfV2TcX64PlainExtBounds,
      ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧
      x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (fun p tag =>
      ((match tag.1 with
        | 0 => checkSfV2FlatEntry lkSfRtX64AllFlat 1280 p tag.2
        | _ => checkSfV2FlatEntry lkSfV2AccX64AllFlat 1536 p tag.2) &&
       (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
       (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2)) &&
      lkSfV2TcX64ExtSigs.all (fun s =>
        if s.1 == p.1.1 then (s.2.1 == p.1.2.1) && (s.2.2 == p.1.2.2) else true))
      lkSfV2TcX64PlainExtBounds v2Ext2PlainSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨tag, idx⟩, h⟩ := checkV2Zip_mem hchk p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h2, hrs⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨hsrc, has⟩ := Bool.and_eq_true _ _ |>.mp h2
  have huniq : ∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e hm heq
    have hs := List.all_eq_true.mp hall e hm
    rw [heq] at hs
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2RtX64_fns_eq_flat hsrc
    exact ⟨Or.inl hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩
  | succ _ =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2AccX64_fns_eq_flat hsrc
    exact ⟨Or.inr hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩

private theorem v2_hExt2Mem :
    ∀ p ∈ lkSfV2TcX64ExtBounds,
      ((∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
         f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧
      x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (fun p tag =>
      ((match tag.1 with
        | 0 => checkSfV2FlatEntry lkSfRtX64AllFlat 1280 p tag.2
        | _ => checkSfV2FlatEntry lkSfV2AccX64AllFlat 4063232 p tag.2) &&
       (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
       (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2)) &&
      lkSfV2TcX64ExtSigs.all (fun s =>
        if s.1 == p.1.1 then (s.2.1 == p.1.2.1) && (s.2.2 == p.1.2.2) else true))
      lkSfV2TcX64ExtBounds v2Ext2Src = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨tag, idx⟩, h⟩ := checkV2Zip_mem hchk p hp
  obtain ⟨h1, hall⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨h2, hrs⟩ := Bool.and_eq_true _ _ |>.mp h1
  obtain ⟨hsrc, has⟩ := Bool.and_eq_true _ _ |>.mp h2
  have huniq : ∀ e ∈ lkSfV2TcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e hm heq
    have hs := List.all_eq_true.mp hall e hm
    rw [heq] at hs
    simp only [beq_self_eq_true, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hs
    exact hs
  cases tag with
  | zero =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2RtX64_fns_eq_flat hsrc
    exact ⟨Or.inl hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩
  | succ _ =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2AccX64_fns_eq_flat hsrc
    exact ⟨Or.inr hf, beq_iff_eq.mp has, beq_iff_eq.mp hrs, huniq, hfit⟩

private theorem v2_hExtSyncMem :
    ∀ p ∈ lkSfV2SyncX64PlainExt0,
      (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (checkSfV2FlatEntry lkSfV2TcX64FlatFns 3932160)
      lkSfV2SyncX64PlainExt0 v2ExtSyncSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨idx, h⟩ := checkV2Zip_mem hchk p hp
  exact checkSfV2FlatEntry_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h

private theorem v2_hExtCbCoreMem :
    ∀ p ∈ lkSfV2CbCoreX64Ext0,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2) ∨
       (∃ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3932160 ≤ p.2) ∨
       (∃ f ∈ lkSfV2NbHelperMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2) ∨
       (∃ f ∈ lkSfV2SyncMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 3936256 ≤ p.2)) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (fun p tag =>
      match tag.1 with
      | 0 => checkSfV2FlatEntry lkSfRtX64AllFlat 1280 p tag.2
      | 1 => checkSfV2FlatEntry lkSfV2AccX64AllFlat 1536 p tag.2
      | 2 => checkSfV2FlatEntry lkSfV2TcX64FlatFns 3932160 p tag.2
      | 3 => checkSfV2FlatEntry lkSfV2NbHelperX64AllFlat 8192 p tag.2
      | _ => checkSfV2FlatEntry lkSfV2SyncX64PlainAllFlat 3936256 p tag.2)
      lkSfV2CbCoreX64Ext0 v2ExtCbCoreSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨tag, idx⟩, h⟩ := checkV2Zip_mem hchk p hp
  match tag with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2RtX64_fns_eq_flat h
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2AccX64_fns_eq_flat h
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2TcX64PlainBudgetMod_fns_flat_eq h
    exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | 3 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2NbHelperX64_fns_eq_flat h
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl hf))), hfit⟩
  | _ + 4 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2SyncX64_fns_eq_flat h
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inr hf))), hfit⟩

private theorem v2_hExtAccelCbMem :
    ∀ p ∈ lkSfV2AccelCbX64Ext0,
      (∃ f ∈ lkSfV2CbCoreMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4000000 ≤ p.2) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (checkSfV2FlatEntry lkSfV2CbCoreX64AllFlat 4000000)
      lkSfV2AccelCbX64Ext0 v2ExtAccelCbSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨idx, h⟩ := checkV2Zip_mem hchk p hp
  exact checkSfV2FlatEntry_sound lkSfV2CbCoreX64_fns_eq_flat h

private theorem v2_hExt3bMem :
    ∀ p ∈ lkSfV2AdX64Ext0,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4063232 ≤ p.2) ∨
       (∃ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8126464 ≤ p.2) ∨
       (∃ f ∈ lkSfV2NbHelperMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8192 ≤ p.2)) ∧
      p.2 + x64Target.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkV2Zip (fun p tag =>
      match tag.1 with
      | 0 => checkSfV2FlatEntry lkSfRtX64AllFlat 1280 p tag.2
      | 1 => checkSfV2FlatEntry lkSfV2AccX64AllFlat 4063232 p tag.2
      | 2 => checkSfV2FlatEntry lkSfV2TcX64FlatFns 8126464 p tag.2
      | _ => checkSfV2FlatEntry lkSfV2NbHelperX64AllFlat 8192 p tag.2)
      lkSfV2AdX64Ext0 v2Ext3bSrc = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨tag, idx⟩, h⟩ := checkV2Zip_mem hchk p hp
  match tag with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2RtX64_fns_eq_flat h
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2AccX64_fns_eq_flat h
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2TcX64BudgetMod_fns_flat_eq h
    exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | _ + 3 =>
    obtain ⟨hf, hfit⟩ := checkSfV2FlatEntry_sound lkSfV2NbHelperX64_fns_eq_flat h
    exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

/-! ## 5. V2 `CodeSpecEnv`s & 2-Pass `Amd64.Native.byteSemRoRel8M` Realization -/

/-- Pass-1 `CbCore` indirect-call `CodeSpecEnv`: dispatches `[bvSolveVerifiedBin]` (`≤ 2048 B`)
and parametric `Ψjit` (`lkSfCoreVmCodeSpec Γplain` or `JitWpX64`, `≤ 4096 B`). -/
@[expose] def lkSfV2CbCoreCodeSpec (Ψjit : RoState → CodeSpecEnv) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p as bs xs m Q X ∨
    Ψjit ro p as bs xs m Q X

/-- Pass-2 Layer-1b indirect-call `CodeSpecEnv`: dispatches unified `lk_sf_v2_accel_cb`
(`≤ 4_060_000 B`). -/
@[expose] def lkSfV2AccelCodeSpec (Γplain : RoState → Env) (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    ro.codeAddr "lk_sf_v2_accel_cb" = some p ∧
    ∃ (has : [i64, i64, i64, i64] = as) (hbs : [i64] = bs),
      Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] (has ▸ xs) m (hbs ▸ Q) X

/-- Layer-3b Pass-2 `Pre` prefix (`40` fns, `0` `callInd`): `SimpleInductV2` (`32` fns) +
`GuardSrc` (`4` fns) + `AdCbSrc` (`4` fns). -/
@[expose] def lkSfV2AdPre_fns : List Fn :=
  lkSfV2SimpleInd_fns ++ lkSfV2GuardSrc_fns ++ lkSfV2AdCbSrc_fns

/-- Layer-3b Pass-2 `Post` suffix (`68` fns): `AddDecl` (`29`) + `ModeV` (`7`) + `NbCb` (`10`) +
`NbRoAccessor` (`4`) + `Std3` (`5`) + `EntrySrc` (`13`). -/
@[expose] def lkSfV2AdPost_fns : List Fn :=
  lkAddDecl_fns ++ lkSfV2ModeVSrc_fns ++ lkSfV2NbCbSrc_fns ++ lkSfV2NbRoAccessor_fns ++
  lkSfV2Std3Src_fns ++ lkSfV2EntrySrc_fns

/-- Layer-3b Pass-2 `Post` indirect-call `CodeSpecEnv` covering all `5` `LkAddDeclTcOps` callbacks
(`≤ 8_257_536 B`), `lk_sf_v2_accel_cb` (`≤ 4_060_000 B`), `lk_sf_corevm_exec_cb` (`≤ 1280 B`),
and `lkSfV2CbCoreCodeSpec Ψjit` (`≤ 4096 B`). -/
@[expose] def lkSfV2AdCodeSpec (Γplain Γ : RoState → Env) (Ψjit : RoState → CodeSpecEnv)
    (ro : RoState) : CodeSpecEnv :=
  fun p as bs xs m Q X =>
    (∃ g ∈ lkSfV2AdCbSrc_fns, ro.codeAddr g.name = some p ∧
      ∃ (has : g.as = as) (hbs : g.rs = bs), Γ ro g.name g.as g.rs (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v2_ad_add_inductive" = some p ∧
      ∃ (has : lk_sf_v2_ad_add_inductive.as = as) (hbs : lk_sf_v2_ad_add_inductive.rs = bs),
        Γ ro "lk_sf_v2_ad_add_inductive" lk_sf_v2_ad_add_inductive.as lk_sf_v2_ad_add_inductive.rs
          (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_v2_accel_cb" = some p ∧
      ∃ (has : [i64, i64, i64, i64] = as) (hbs : [i64] = bs),
        Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64] (has ▸ xs) m (hbs ▸ Q) X) ∨
    (ro.codeAddr "lk_sf_corevm_exec_cb" = some p ∧
      ∃ (has : [i64, i64, i64, i64, i64, i64] = as) (hbs : [i32] = bs),
        Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]
          (has ▸ xs) m (hbs ▸ Q) X) ∨
    lkSfV2CbCoreCodeSpec Ψjit ro p as bs xs m Q X

private theorem isInfixAt_6 {α : Type _} {c1 c1b c2 c2nb c3b cbv tail p : List α}
    (hp : p = (((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) ++ cbv) ++ tail) :
    c1.IsInfixAt p 0 ∧
    c1b.IsInfixAt p c1.length ∧
    c2.IsInfixAt p (c1.length + c1b.length) ∧
    c2nb.IsInfixAt p (c1.length + (c1b.length + c2.length)) ∧
    c3b.IsInfixAt p (c1.length + (c1b.length + (c2.length + c2nb.length))) ∧
    cbv.IsInfixAt p (c1.length + (c1b.length + (c2.length + (c2nb.length + c3b.length)))) := by
  have hpR : p = c1 ++ (c1b ++ (c2 ++ (c2nb ++ (c3b ++ (cbv ++ tail))))) := by
    rw [hp]; simp only [List.append_assoc]
  rw [hpR]
  refine ⟨list_isInfixAt_self_prefix _ _,
    list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _),
    list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _)),
    list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_self_prefix _ _))),
    list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_self_prefix _ _)))),
    list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_append_right
        (list_isInfixAt_self_prefix _ _)))))⟩

private theorem codeSpecOk_singleton {h : x64Target.mach.Host} {ro : RoState} {nm : Sym}
    {as bs : List Ty} {S : Spec as bs} {b : Nat}
    (hca : x64Target.CodeAddrOk h ro) (hfn : x64Target.FnSpecRo h ro nm S b 0)
    {p : BitVec 64} (hp : ro.codeAddr nm = some p) :
    x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p) S b 0 := by
  have haddr : x64Target.mach.ofBits p = x64Target.mach.labelAddr h nm := by
    rw [← hca nm p hp, x64Target.mach.ofBits_addrBits (x64Target.mach.addrValid_labelAddr h nm)]
  rw [haddr]
  exact hfn

private theorem codeSpecOk_coreVm_4096 {h : x64Target.mach.Host} {ro : RoState}
    {Γplain : RoState → Env}
    (hca : x64Target.CodeAddrOk h ro)
    (hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0) :
    x64Target.CodeSpecOk h ro (lkSfCoreVmCodeSpec Γplain ro) 4096 0 :=
  lkSf_csMv_of_singleton hca
    (hCoreVm.mono_bound (by omega : 1024 ≤ 4096) (by change 4096 + 8 ≤ 2 ^ 64; omega))

private theorem codeSpecOk_v2CbCore {h : x64Target.mach.Host} {ro : RoState}
    {Ψjit : RoState → CodeSpecEnv}
    (hca : x64Target.CodeAddrOk h ro)
    (hBv : x64Target.FnSpecRo h ro "bv_solve_bytes_buf" (nativeBinRcSpec bvSolveVerifiedBin) 4096 0)
    (hJit : x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0) :
    x64Target.CodeSpecOk h ro (lkSfV2CbCoreCodeSpec Ψjit ro) 4096 0 := by
  intro p as bs xs m Q X hor s ra R hargs hra hspSt hm
  rcases hor with hnb | hjit
  · have hcsNb : x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
        4096 0 :=
      codeSpecOk_lkSfNativeBins hca fun bin hmem => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        subst hmem; exact hBv
    exact hcsNb p as bs xs m Q X hnb s ra R hargs hra hspSt hm
  · exact hJit p as bs xs m Q X hjit s ra R hargs hra hspSt hm

private theorem codeSpecOk_v2Accel {h : x64Target.mach.Host} {ro : RoState}
    {Γplain : RoState → Env}
    (hca : x64Target.CodeAddrOk h ro)
    (hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0) :
    x64Target.CodeSpecOk h ro (lkSfV2AccelCodeSpec Γplain ro) 4060000 0 := by
  intro p as bs xs m Q X ⟨hcaAcc, has, hbs, hsp⟩ s ra R hargs hra hspSt hm
  subst has; subst hbs
  exact codeSpecOk_singleton hca hAcc hcaAcc xs m Q X hsp s ra R hargs hra hspSt hm

private theorem codeSpecOk_v2Ad {h : x64Target.mach.Host} {ro : RoState}
    {Γplain Γ : RoState → Env} {Ψjit : RoState → CodeSpecEnv}
    (hca : x64Target.CodeAddrOk h ro)
    (hAdCbs : ∀ g ∈ lkSfV2AdCbSrc_fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8257536 0)
    (hAddInd : x64Target.FnSpecRo h ro "lk_sf_v2_ad_add_inductive"
      (Γ ro "lk_sf_v2_ad_add_inductive" lk_sf_v2_ad_add_inductive.as
        lk_sf_v2_ad_add_inductive.rs) 8257536 0)
    (hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 8257536 0)
    (hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 8257536 0)
    (hCbCore : x64Target.CodeSpecOk h ro (lkSfV2CbCoreCodeSpec Ψjit ro) 4096 0) :
    x64Target.CodeSpecOk h ro (lkSfV2AdCodeSpec Γplain Γ Ψjit ro) 8257536 0 := by
  intro p as bs xs m Q X hor s ra R hargs hra hspSt hm
  rcases hor with ⟨g, hg, hcaG, has, hbs, hsp⟩ | ⟨hcaI, has, hbs, hsp⟩ |
      ⟨hcaA, has, hbs, hsp⟩ | ⟨hcaC, has, hbs, hsp⟩ | hcb
  · subst has; subst hbs
    exact codeSpecOk_singleton hca (hAdCbs g hg) hcaG xs m Q X hsp s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact codeSpecOk_singleton hca hAddInd hcaI xs m Q X hsp s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact codeSpecOk_singleton hca hAcc hcaA xs m Q X hsp s ra R hargs hra hspSt hm
  · subst has; subst hbs
    exact codeSpecOk_singleton hca hCoreVm hcaC xs m Q X hsp s ra R hargs hra hspSt hm
  · have hfn : x64Target.FnSpecGen h (some ro) (x64Target.mach.ofBits p)
        (fun xs' m' Q' X' => lkSfV2CbCoreCodeSpec Ψjit ro p as bs xs' m' Q' X') 4096 0 :=
      fun xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm' =>
        hCbCore p as bs xs' m' Q' X' h' s' ra' R' ha' hr' hs' hm'
    have hbig := hfn.mono_bound (by omega : 4096 ≤ 8257536) (by change 8257536 + 8 ≤ 2 ^ 64; omega)
    exact hbig xs m Q X hcb s ra R hargs hra hspSt hm

private theorem lk_sf_v2_accel_cb_mem_mod : lk_sf_v2_accel_cb ∈ lkSfV2AccelCbMod.fns :=
  List.mem_cons_self

private theorem lk_sf_v2_ad_add_inductive_mem_pre :
    lk_sf_v2_ad_add_inductive ∈ lkSfV2AdPre_fns := by
  dsimp only [lkSfV2AdPre_fns]
  refine List.mem_append_left _ (List.mem_append_left _ ?_)
  dsimp only [lkSfV2SimpleInd_fns]
  refine List.mem_append_right _ ?_
  dsimp only [lkSfV2IndEntrySrc_fns]; simp

private theorem lk_sf_v2_adCb_sub_pre : ∀ g ∈ lkSfV2AdCbSrc_fns, g ∈ lkSfV2AdPre_fns :=
  fun _ hg => List.mem_append_right _ hg

private theorem v2_env_le_unframe_frameRo (ro : RoState) {Γ : Env}
    (hnoex : ∀ g a b xs m P E, Γ g a b xs m P E → Γ g a b xs m P (fun _ _ _ _ => False)) :
    Env.le Γ (unframeEnv ro.mem (frameRoEnv ro Γ)) := by
  intro f as bs xs m Q X hΓ hdisj
  refine ⟨m, Q, sep_cast (sep_iff.mpr ⟨m, ro.mem, rfl, hdisj, rfl, rfl⟩) (sep_comm _ _),
    hnoex f as bs xs m Q X hΓ, fun _ _ hm' => sep_cast hm' (sep_comm _ _)⟩

/-- Core Pass-1 realization of `lk_sf_v2_accel_cb` (`≤ 4_060_000 B`) plus `lkSfV2CbCoreCodeSpec`
(`≤ 4096 B`) on the closed `1,345`-fn V2 Kissat host at any 4 KiB-aligned `baseAddr`. -/
private theorem lkSfV2KissatX64_pass1_core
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
        Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
          f.body xs m P E)
    (hSyncPlain : ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) (lkSfV2CbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
      ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
        Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    (hcsJit : x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    (hlblUniq : x64Target.LabelsUnique h)
    (hroOk : x64Target.RoAddrOk h ro) (hcaOk : x64Target.CodeAddrOk h ro)
    {k1 k1b k2 k2nb k3b kbv : Nat}
    (hinf1 : lkSfRtX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1)
    (hinf1b : lkSfV2AccX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1b)
    (hinf2 : lkSfV2TcX64SccCert.code.IsInfixAt ((targetNoPostPair x64Target).mach.prog h) k2)
    (hinf2nb : lkSfV2NbHelperX64Cert.code.IsInfixAt (lkSfV2AdX64Targ.mach.prog h) k2nb)
    (hinf3b : lkSfV2AdX64Cert.code.IsInfixAt (lkSfV2AdX64Targ.mach.prog h) k3b)
    (hinfBv : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) kbv) :
    x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 ∧
    x64Target.CodeSpecOk h ro (lkSfV2CbCoreCodeSpec Ψjit ro) 4096 0 ∧
    x64Target.FnSpecRo h ro "bv_solve_bytes_buf" (nativeBinRcSpec bvSolveVerifiedBin) 4096 0 := by
  -- Pass-1 Stage 1: L1 (`≤ 1280 B`) + CoreVM (`≤ 1024 B`)
  have hL1 : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1280 0 := fun f hf => by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v2_lkSfRtX64_fns_nodup hL1Plain
      hinf1 hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
      (fun hci => by cases hci) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
      (fun _ hx => nomatch hx) hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (lkSfRtX64Cert.bound_le_max f.name)
      (by change 1280 + 8 ≤ 2 ^ 64; omega)
  have hCoreVm : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 := by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v2_lkSfRtX64_fns_nodup hL1Plain
      hinf1 hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
      (fun hci => by cases hci) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
      (fun _ hx => nomatch hx) lk_sf_corevm_exec_cb_mem_rtLive).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound lkSfCoreVmX64_bound_le_indMv
      (by change 1024 + 8 ≤ 2 ^ 64; omega)
  -- Pass-1 Stage 1b: L1bPlain (`≤ 1536 B`, sharing exact `lkSfV2AccX64Cert.code`!)
  have hinf1bP : lkSfAccX64PlainCert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1b := by
    rw [lkSfAccX64PlainCert_code_eq_v2Acc]; exact hinf1b
  have hL1bExt : ∀ p ∈ lkSfAccX64Ext0,
      lkSfRtX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    rw [v2_lkSfAccX64Ext0_eq] at hp
    obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := v2_hExt1bMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1 f hf).mono_bound hble hfitB)
  have hL1b : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1536 0 := fun f hf => by
    have h1b := (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup
      hL1bPlain hinf1bP hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
      (fun _ _ _ _ _ _ _ _ hF => False.elim hF)
      hL1bExt (v2_lkSfAccX64Ext0_eq ▸ v2_hExt1bEq) (v2_lkSfAccX64Ext0_eq ▸ v2_hExt1bDisj) hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1b).mono_bound
      (lkSfAccX64PlainCert.bound_le_max f.name)
      (by change 1536 + 8 ≤ 2 ^ 64; omega)
  -- Pass-1 Stage 2: L2Plain (`≤ 3_932_160 B`, framed across non-empty `ro.mem`!)
  have hinf2P : lkSfV2TcX64PlainSccCert.code.IsInfixAt
      ((targetNoPostPair x64Target).mach.prog h) k2 := by
    rw [lkSfV2TcX64PlainSccCert_code_eq_tc]; exact hinf2
  have hL2Ext : ∀ p ∈ lkSfV2TcX64PlainExtBounds,
      (targetNoPostPair x64Target).FnSpec h p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict (frameRoEnv ro (Γplain ro)) lkSfV2TcX64ExtSigs)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := v2_hExt2PlainMem p hp
    have hbase : x64Target.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1 f hf).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1b f hf).mono_bound hble hfitB
    have hfn := fnSpec_frameRoSpec_of_fnSpecRo hbase
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs hfn)
  have hL2Wf : ∀ f ∈ sccChunksFnsTables lkSfV2TcX64PlainSccCert.chunks, f.Wf := fun f hf =>
    lkSfV2TcX64PlainBudgetMod_wf f (lkSfV2TcX64PlainSccCert.fns_eq ▸ hf)
  have hL2 : ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3932160 0 := fun f hf => by
    have h2raw := (lkSfV2TcX64PlainSccCert.fnSpec h (frameRoEnv ro (Γplain ro)) _ hinf2P hlblUniq
      lkSfV2X64_hExtSigs2Nodup lkSfV2X64_hL2PlainDisjExt lkSfV2TcX64PlainBudgetMod_wf
      hL2Ext v2_hExt2PlainEq (fun _ hx => nomatch hx)
      (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    have h2 := targetNoPostPair_fnSpecGen_iff.mp h2raw
    obtain ⟨has, hrs⟩ := lkSfV2TcX64PlainBudgetMod_leg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs h2
    have h2ro : x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs)
        (lkSfV2TcX64PlainSccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed h2src fun xs m_mut Q X hdisj hΓ => by
        have hsem := hL2PlainRef f hf xs m_mut Q _ (hnoexPlain _ _ _ _ _ _ _ hΓ)
        have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64PlainSccCert.chunks
          lkSfV2TcX64ExtSigs hL2Wf (v2_env_le_unframe_frameRo ro hnoexPlain)
          f.name f.as f.rs xs m_mut Q (fun _ _ _ _ => False) hsem hdisj
        rw [xpost_false_sep_eq ro.mem] at hfr
        exact hfr
    exact h2ro.mono_bound (lkSfV2TcX64PlainSccCert.bound_le_max f.name)
      (by change 3932160 + 8 ≤ 2 ^ 64; omega)
  -- Pass-1 NativeBin `bv_solve_bytes_buf` (`≤ 4096 B`) + L2nb (`≤ 8192 B`)
  have hBv : x64Target.FnSpecRo h ro "bv_solve_bytes_buf"
      (nativeBinRcSpec bvSolveVerifiedBin) 4096 0 :=
    standalone_bin_fnSpecRo_of_infix bvSolveVerifiedBin rfl rfl (by change 4096 + 8 ≤ 2 ^ 64; omega)
      bvSolveBufFn_mem_unit NativeBvSolve.bvSolveNativeCert (by omega) hinfBv hlblUniq hpolyBv
  have hcsNb : x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) 4096 0 :=
    codeSpecOk_lkSfNativeBins hcaOk fun bin hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact hBv
  have hL2nbExt : ∀ p ∈ lkSfV2NbHelperX64Ext0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := v2_hExt2nbMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble, _⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1 f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1b f hf).mono_bound hble hfitB
  have hL2nb : ∀ f ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 8192 0 := fun f hf => by
    have hnb := (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert lkSfV2NbHelper_fns_nodup
      hL2nbPlain hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
      (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsNb)
      hL2nbExt v2_hExt2nbEq v2_hExt2nbDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hnb).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max f.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  -- Pass-1 SyncPlain (`≤ 3_936_256 B`, exact infix of `lkSfV2AdX64Cert.code`)
  obtain ⟨preS, sufS, hSyncEq⟩ := lkSfV2SyncX64PlainCert_sub
  have hinfSync : lkSfV2SyncX64PlainCert.code.IsInfixAt
      (lkSfV2AdX64Targ.mach.prog h) (k3b + preS.length) :=
    list_isInfixAt_of_split hSyncEq hinf3b
  have hSyncExt : ∀ p ∈ lkSfV2SyncX64PlainExt0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := v2_hExtSyncMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL2 f hf).mono_bound hble hfitB)
  have hSync : ∀ f ∈ lkSfV2SyncMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 3936256 0 := fun f hf => by
    have hsy := (directCertGen_fnSpecGen_of_fnsOk lkSfV2SyncX64PlainCert lkSfV2Sync_fns_nodup
      hSyncPlain hinfSync hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
      (fun hci => by cases hci) hSyncExt v2_hExtSyncEq v2_hExtSyncDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hsy).mono_bound
      (lkSfV2SyncX64PlainCert.bound_le_max f.name) (by change 3936256 + 8 ≤ 2 ^ 64; omega)
  -- Pass-1 CbCore (`17` fns `ModeV ++ NbCb`, `≤ 4_000_000 B`, exact infix of `lkSfV2AdX64Cert`)
  obtain ⟨preC, sufC, hCbEq⟩ := lkSfV2CbCoreX64Cert_sub
  have hinfCb : lkSfV2CbCoreX64Cert.code.IsInfixAt
      (lkSfV2AdX64Targ.mach.prog h) (k3b + preC.length) :=
    list_isInfixAt_of_split hCbEq hinf3b
  have hCbExt : ∀ p ∈ lkSfV2CbCoreX64Ext0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := v2_hExtCbCoreMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ |
        ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩ | ⟨f, hf, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1 f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1b f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2 f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2nb f hf).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hSync f hf).mono_bound hble hfitB
  have hcsCbCore : x64Target.CodeSpecOk h ro (lkSfV2CbCoreCodeSpec Ψjit ro) 4096 0 :=
    codeSpecOk_v2CbCore hcaOk hBv (hcsJit hcaOk hCoreVm)
  have hCbCore : ∀ f ∈ lkSfV2CbCoreMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 4000000 0 := fun f hf => by
    have hcb := (directCertGen_fnSpecGen_of_fnsOk lkSfV2CbCoreX64Cert lkSfV2CbCore_fns_nodup
      hCbCorePlain hinfCb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
      (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsCbCore)
      hCbExt v2_hExtCbCoreEq v2_hExtCbCoreDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hcb).mono_bound
      (lkSfV2CbCoreX64Cert.bound_le_max f.name) (by change 4000000 + 8 ≤ 2 ^ 64; omega)
  -- Pass-1 AccelCb (`lk_sf_v2_accel_cb`, `≤ 4_060_000 B`, exact infix of `lkSfV2AdX64Cert`)
  obtain ⟨preA, sufA, hAccEq⟩ := lkSfV2AccelCbX64Cert_sub
  have hinfAcc : lkSfV2AccelCbX64Cert.code.IsInfixAt
      (lkSfV2AdX64Targ.mach.prog h) (k3b + preA.length) :=
    list_isInfixAt_of_split hAccEq hinf3b
  have hAccExt : ∀ p ∈ lkSfV2AccelCbX64Ext0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := v2_hExtAccelCbMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hCbCore f hf).mono_bound hble hfitB)
  have hAccRaw := (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccelCbX64Cert lkSfV2AccelCb_fns_nodup
    hAccelCbPlain hinfAcc hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
    (fun hci => by cases hci) hAccExt v2_hExtAccelCbEq v2_hExtAccelCbDisj
    lk_sf_v2_accel_cb_mem_mod).2
  have hAcc : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp hAccRaw).mono_bound lkSfV2AccelCbX64_bound_le_ind1b
      (by change 4060000 + 8 ≤ 2 ^ 64; omega)
  exact ⟨hAcc, hcsCbCore, hBv⟩

/-- **Pass-1 `lk_sf_v2_accel_cb` Realization Theorem (`≤ 4_060_000 B`, `<= std3`):**
On any built `1,345`-fn V2 Kissat `RoCodeImage`, at every 4 KiB-aligned non-wrapping `baseAddr`,
`lk_sf_v2_accel_cb` realizes `Γplain ro` within `4_060_000 B` (`≤ lkSfV2AccX64Ctx.indBudget`)! -/
theorem lkSfV2KissatX64_accelCb_fnSpecRo
    (img : RoCodeImage) (hbuilt : lkSfV2KissatX64Built img)
    (Γplain : RoState → Env) (Ψjit : RoState → CodeSpecEnv)
    (hnoexPlain : ∀ ro g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hSyncPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2CbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    (hcsJit : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
        img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 4060000 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
    img hbuilt.1 lkSfV2KissatAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  have ⟨hAddrs, hconf, _⟩ := ro_v2_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  let c1 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1b : List x64Target.Directive := lkSfV2AccX64Cert.code
  let c2 : List x64Target.Directive := lkSfV2TcX64SccCert.code
  let c2nb : List x64Target.Directive := lkSfV2NbHelperX64Cert.code
  let c3b : List x64Target.Directive := lkSfV2AdX64Cert.code
  let cbv : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  have hprog6 : x64Target.mach.prog h =
      (((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) ++ cbv) ++ tail := by
    rw [hprog, lkSfV2KissatAllX64Code_eq_certs]; rfl
  obtain ⟨hinf1, hinf1b, hinf2, hinf2nb, hinf3b, hinfBv⟩ := isInfixAt_6 hprog6
  exact (lkSfV2KissatX64_pass1_core (hnoexPlain ro)
    (hL1Plain ro hconf hAddrs) (hL1bPlain ro hconf hAddrs) (hL2PlainRef ro hconf hAddrs)
    (hL2nbPlain ro hconf hAddrs) (hSyncPlain ro hconf hAddrs) (hCbCorePlain ro hconf hAddrs)
    (hAccelCbPlain ro hconf hAddrs) hpolyBv (hcsJit baseAddr halign hfit)
    hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf2nb hinf3b hinfBv).1

/-- **Complete 2-Pass `FnSpecGen` Realization (`≤ 8_388_608 = maxNativeStack8M`, `<= std3`):**
For ANY function `f ∈ lkSfV2AdLayerMod.fns` (including `lk_sf_v2_check_single_file_std3`,
`lk_sf_v2_check_arena_native`, AND `[i32]` `lk_sf_v2_check_file_mode_v_with_jit`!), realizes
`Γ ro f.name f.as f.rs` at `lkSfV2AdX64Cert.bound f.name ≤ 8_388_608` on `x64RoHostOfBuild`! -/
theorem lkSfV2KissatX64_fnSpecGen_8M
    (img : RoCodeImage) (hbuilt : lkSfV2KissatX64Built img)
    (Γplain Γ : RoState → Env) (Ψjit : RoState → CodeSpecEnv)
    (hnoexPlain : ∀ ro g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hnoex : ∀ ro g as bs xs m Q X,
      Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hSyncPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2CbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1 : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1b : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
    (hL2Ref : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
    (hL2nb : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hL3bPre : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AdCodeSpec Γplain Γ Ψjit ro) f.body xs m P E)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    (hcsJit : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
        img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    {f : Fn} (hf : f ∈ lkSfV2AdLayerMod.fns)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro) (x64Target.mach.labelAddr h f.name)
      (Γ ro f.name f.as f.rs) (lkSfV2AdX64Cert.bound f.name) 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
    img hbuilt.1 lkSfV2KissatAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  have ⟨hAddrs, hconf, _⟩ := ro_v2_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  let c1 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1b : List x64Target.Directive := lkSfV2AccX64Cert.code
  let c2 : List x64Target.Directive := lkSfV2TcX64SccCert.code
  let c2nb : List x64Target.Directive := lkSfV2NbHelperX64Cert.code
  let c3b : List x64Target.Directive := lkSfV2AdX64Cert.code
  let cbv : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  have hprog6 : x64Target.mach.prog h =
      (((((c1 ++ c1b) ++ c2) ++ c2nb) ++ c3b) ++ cbv) ++ tail := by
    rw [hprog, lkSfV2KissatAllX64Code_eq_certs]; rfl
  obtain ⟨hinf1, hinf1b, hinf2, hinf2nb, hinf3b, hinfBv⟩ := isInfixAt_6 hprog6
  obtain ⟨hAccP1, hcsCbCore, hBv⟩ := lkSfV2KissatX64_pass1_core (hnoexPlain ro)
    (hL1Plain ro hconf hAddrs) (hL1bPlain ro hconf hAddrs) (hL2PlainRef ro hconf hAddrs)
    (hL2nbPlain ro hconf hAddrs) (hSyncPlain ro hconf hAddrs) (hCbCorePlain ro hconf hAddrs)
    (hAccelCbPlain ro hconf hAddrs) hpolyBv (hcsJit baseAddr halign hfit)
    hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf2nb hinf3b hinfBv
  -- Pass-2 Stage 1: L1 (`≤ 1280 B`)
  have hL1Spec : ∀ g ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 1280 0 := fun g hg => by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert v2_lkSfRtX64_fns_nodup
      (hL1 ro hconf hAddrs) hinf1 hlblUniq (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk
      (fun hci => by cases hci) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx)
      (fun _ hx => nomatch hx) hg).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (lkSfRtX64Cert.bound_le_max g.name)
      (by change 1280 + 8 ≤ 2 ^ 64; omega)
  -- Pass-2 Stage 1b: L1b V2 (`≤ 4_063_232 B`, `indBudget = 4_060_000`)
  have hL1bExt : ∀ p ∈ lkSfV2AccX64Ext0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨g, hg, hnm, ha, hr, hble⟩, hfitB⟩ := v2_hExt1bMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL1Spec g hg).mono_bound hble hfitB)
  have hL1bSpecExact : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) (lkSfV2AccX64Cert.bound g.name) 0 :=
    fun g hg => by
      have hcs1b := targetNoPostPair_codeSpecOk_iff.mpr (codeSpecOk_v2Accel hcaOk hAccP1)
      have h1b := (directCertGen_fnSpecGen_of_fnsOk lkSfV2AccX64Cert lkSfAccHookMod_fns_nodup
        (hL1b ro hconf hAddrs) hinf1b hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
        (fun _ => hcs1b) hL1bExt v2_hExt1bEq v2_hExt1bDisj hg).2
      exact targetNoPostPair_fnSpecRo_iff.mp h1b
  have hL1bSpec : ∀ g ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 4063232 0 := fun g hg =>
    (hL1bSpecExact g hg).mono_bound (lkSfV2AccX64Cert.bound_le_max g.name)
      (by change 4063232 + 8 ≤ 2 ^ 64; omega)
  -- Pass-2 Stage 2: L2 V2 (`≤ 8_126_464 B`, framed across non-empty `ro.mem`!)
  have hL2Ext : ∀ p ∈ lkSfV2TcX64ExtBounds,
      (targetNoPostPair x64Target).FnSpec h p.1.1
        (legalEnv x64LegalTarget (Env.restrict (frameRoEnv ro (Γ ro)) lkSfV2TcX64ExtSigs)
          p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, has, hrs, huniq, hfitB⟩ := v2_hExt2Mem p hp
    have hbase : x64Target.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
      rcases hsrc with ⟨g, hg, hnm, ha, hr, hble⟩ | ⟨g, hg, hnm, ha, hr, hble⟩
      · rw [← hnm, ← ha, ← hr]; exact (hL1Spec g hg).mono_bound hble hfitB
      · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec g hg).mono_bound hble hfitB
    have hfn := fnSpec_frameRoSpec_of_fnSpecRo hbase
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs hfn)
  have hL2Wf : ∀ g ∈ sccChunksFnsTables lkSfV2TcX64SccCert.chunks, g.Wf := fun g hg =>
    lkSfV2TcX64BudgetMod_wf g (lkSfV2TcX64SccCert.fns_eq ▸ hg)
  have hL2Spec : ∀ g ∈ lkSfV2TcX64BudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8126464 0 := fun g hg => by
    have h2raw := (lkSfV2TcX64SccCert.fnSpec h (frameRoEnv ro (Γ ro)) _ hinf2 hlblUniq
      lkSfV2X64_hExtSigs2Nodup lkSfV2X64_hL2DisjExt lkSfV2TcX64BudgetMod_wf hL2Ext v2_hExt2Eq
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hg).2
    have h2 := targetNoPostPair_fnSpecGen_iff.mp h2raw
    obtain ⟨has, hrs⟩ := lkSfV2TcX64BudgetMod_leg g hg
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs h2
    have h2ro : x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs)
        (lkSfV2TcX64SccCert.bound g.name) 0 :=
      fnSpecRo_of_fnSpec_framed h2src fun xs m_mut Q X hdisj hΓ => by
        have hsem := hL2Ref ro hconf hAddrs g hg xs m_mut Q _ (hnoex ro _ _ _ _ _ _ _ hΓ)
        have hfr := semChunksTables_frame_ro ro.mem lkSfV2TcX64SccCert.chunks lkSfV2TcX64ExtSigs
          hL2Wf (v2_env_le_unframe_frameRo ro (hnoex ro))
          g.name g.as g.rs xs m_mut Q (fun _ _ _ _ => False) hsem hdisj
        rw [xpost_false_sep_eq ro.mem] at hfr
        exact hfr
    exact h2ro.mono_bound (lkSfV2TcX64SccCert.bound_le_max g.name)
      (by change 8126464 + 8 ≤ 2 ^ 64; omega)
  -- Pass-2 Stage 2nb: L2nb (`≤ 8192 B`, externs strictly L1!)
  have hcsNb : x64Target.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) 4096 0 :=
    codeSpecOk_lkSfNativeBins hcaOk fun bin hmem => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      subst hmem; exact hBv
  have hL2nbExt : ∀ p ∈ lkSfV2NbHelperX64Ext0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := v2_hExt2nbMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨g, hg, hnm, ha, hr, hble⟩ | ⟨g, hg, hnm, ha, hr, _, hbd⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1Spec g hg).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bSpecExact g hg).mono_bound hbd hfitB
  have hL2nbSpec : ∀ g ∈ lkSfV2NbHelperMod.fns,
      x64Target.FnSpecRo h ro g.name (Γ ro g.name g.as g.rs) 8192 0 := fun g hg => by
    have hnb := (directCertGen_fnSpecGen_of_fnsOk lkSfV2NbHelperX64Cert lkSfV2NbHelper_fns_nodup
      (hL2nb ro hconf hAddrs) hinf2nb hlblUniq (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
      (fun _ => targetNoPostPair_codeSpecOk_iff.mpr hcsNb)
      hL2nbExt v2_hExt2nbEq v2_hExt2nbDisj hg).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hnb).mono_bound
      (lkSfV2NbHelperX64Cert.bound_le_max g.name) (by change 8192 + 8 ≤ 2 ^ 64; omega)
  -- Pass-2 Stage 3b: L3b V2 (`108` fns, `≤ 8_388_608 = maxNativeStack8M`!)
  have hL3bExt : ∀ p ∈ lkSfV2AdX64Ext0,
      lkSfV2AdX64Targ.FnSpecRo h ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨hsrc, hfitB⟩ := v2_hExt3bMem p hp
    apply targetNoPostPair_fnSpecRo_iff.mpr
    rcases hsrc with ⟨g, hg, hnm, ha, hr, hble⟩ | ⟨g, hg, hnm, ha, hr, hble⟩ |
        ⟨g, hg, hnm, ha, hr, hble⟩ | ⟨g, hg, hnm, ha, hr, hble⟩
    · rw [← hnm, ← ha, ← hr]; exact (hL1Spec g hg).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL1bSpec g hg).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2Spec g hg).mono_bound hble hfitB
    · rw [← hnm, ← ha, ← hr]; exact (hL2nbSpec g hg).mono_bound hble hfitB
  have hSplit3b : lkSfV2AdLayerCodeMod.fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayerCodeMod, lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
  have hAcc3b : x64Target.FnSpecRo h ro "lk_sf_v2_accel_cb"
      (Γplain ro "lk_sf_v2_accel_cb" [i64, i64, i64, i64] [i64]) 8257536 0 :=
    hAccP1.mono_bound (by omega) (by change 8257536 + 8 ≤ 2 ^ 64; omega)
  have hCoreVm3b : x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
      (Γ ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 8257536 0 :=
    (hL1Spec _ lk_sf_corevm_exec_cb_mem_rtLive).mono_bound
      (by omega) (by change 8257536 + 8 ≤ 2 ^ 64; omega)
  have hfnSpecNp := (directCertGen_split_fnSpecGen lkSfV2AdX64Cert hSplit3b
    lkSfV2AdLayer_names_nodup
    (hL3bPre ro hconf hAddrs) (hL3bPost ro hconf hAddrs) hinf3b hlblUniq
    (Target.TablesOk_nil lkSfV2AdX64Targ h) hroOk hcaOk
    (fun hPre _ => targetNoPostPair_codeSpecOk_iff.mpr (codeSpecOk_v2Ad hcaOk
      (fun g hg =>
        (targetNoPostPair_fnSpecRo_iff.mp (hPre g (lk_sf_v2_adCb_sub_pre g hg))).mono_bound
          (lkSfV2AdCbX64_bounds g hg) (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      ((targetNoPostPair_fnSpecRo_iff.mp
        (hPre lk_sf_v2_ad_add_inductive lk_sf_v2_ad_add_inductive_mem_pre)).mono_bound
        lkSfV2AdAddInd_bound_le (by change 8257536 + 8 ≤ 2 ^ 64; omega))
      hAcc3b hCoreVm3b hcsCbCore))
    hL3bExt v2_hExt3bEq v2_hExt3bDisj hf).2
  exact targetNoPostPair_fnSpecGen_iff.mp hfnSpecNp

/-- **Parametric-JIT `8 MiB` `Amd64.Native.byteSemRoRel8M` Realization (`1,345` fns, `<= std3`):**
Lifts ANY `[i64]` V2 entrypoint `fn ∈ lkSfV2RoExports` in `lkSfV2AdLayerMod.fns` onto REAL
`Amd64.Native.byteSemRoRel8M` (`maxNativeStack8M = 8_388_608` B) for arbitrary `dom` and
parametric `Ψjit`! -/
theorem lkSfV2KissatX64_spec_byteSemRoRel8M_withJit
    (img : RoCodeImage) (hbuilt : lkSfV2KissatX64Built img)
    (Γplain Γ : RoState → Env) (Ψjit : RoState → CodeSpecEnv)
    (hnoexPlain : ∀ ro g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hnoex : ∀ ro g as bs xs m Q X,
      Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hSyncPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2CbCoreCodeSpec Ψjit ro) f.body xs m P E)
    (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1 : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1b : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
    (hL2Ref : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
    (hL2nb : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hL3bPre : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AdCodeSpec Γplain Γ Ψjit ro) f.body xs m P E)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    (hcsJit : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
        img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψjit ro) 4096 0)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfV2RoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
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
  let hsp := assembleX64RoCodeImage_spec {} lkSfV2RoExports lkSfV2KissatAllX64Code
    lkSfV2KissatRoDefs img hbuilt.1
  rcases hsp.choose_spec.choose_spec with ⟨hdo, _, _, harch, hcr, hrt, hsz63, _, _, _, _⟩
  have hok := RoImageOk.of_nxValid hbuilt.2.2.1
  have hconfEx : HostConfExRoRel x64Machine img (fun _ => none) fn abi dom maxNativeStack8M :=
    fun ins hdom =>
      x64_conformingCallRoRel8M_of_dom hcr hrt hsz63 (hok.entry_ok fn hfn) (Nat.le_refl _)
        ins (hdomArena ins hdom)
  refine spec_byteSemRoRel8M_of_fnSpecGen (nX := 0) (roDirs := hsp.choose)
    (hostOf := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      img hbuilt.1)
    harch hcr hrt hsz63 (lkSfV2AdX64Cert.bound_le_max fn) hsw lkSfV2KissatAllX64Code_noBareRel
    hdo hconfEx fun baseAddr halign hfit => ?_
  obtain ⟨hprog, _, hcodeEnd, hload, _⟩ :=
    x64RoHostOfBuild_loaded {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      img hbuilt.1 baseAddr hfit
  have ⟨hAddrs, hconf, _⟩ := ro_v2_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  have hfnSpec := lkSfV2KissatX64_fnSpecGen_8M img hbuilt Γplain Γ Ψjit
    hnoexPlain hnoex hL1Plain hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain hCbCorePlain
    hAccelCbPlain hL1 hL1b hL2Ref hL2nb hL3bPre hL3bPost hpolyBv hcsJit hmemFn
    baseAddr halign hfit
  exact ⟨hprog, hcodeEnd, hload, _, hfnSpec,
    fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
      hbodySpec _ hconf hAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj⟩

/-- **Master End-to-End 2-Pass `Amd64.Native.byteSemRoRel8M` Realization (`1,345` fns, `<= std3`,
`0` `CodeSpecOk` hypotheses!):**
Specializes `Ψjit := lkSfCoreVmCodeSpec Γplain` constructively so Phase 4 plugs V2 soundness and
memory safety for `lk_sf_v2_check_single_file_std3` or `lk_sf_v2_check_arena_native` straight onto
real `8 MiB` x86-64 machine-code bytes! -/
theorem lkSfV2KissatX64_spec_byteSemRoRel8M
    (img : RoCodeImage) (hbuilt : lkSfV2KissatX64Built img)
    (Γplain Γ : RoState → Env)
    (hnoexPlain : ∀ ro g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hnoex : ∀ ro g as bs xs m Q X,
      Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hSyncPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1 : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1b : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
    (hL2Ref : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
    (hL2nb : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hL3bPre : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfV2RoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Γ ro fn (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel8M dom fn abi post :=
  lkSfV2KissatX64_spec_byteSemRoRel8M_withJit img hbuilt Γplain Γ (lkSfCoreVmCodeSpec Γplain)
    hnoexPlain hnoex hL1Plain hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain hCbCorePlain
    hAccelCbPlain hL1 hL1b hL2Ref hL2nb hL3bPre hL3bPost hpolyBv
    (fun _ _ _ hca hcv => codeSpecOk_coreVm_4096 hca hcv)
    hfn body hmemFn hsw hdomArena hbodySpec

/-- **Direct `x64_spec_byteSemRoRel8M_of_roBuild` Wrapper for `nativeArenaDom abi maxBytes`**
(`maxBytes ≤ maxNativeArenaBytes`, `0` `CodeSpecOk` hypotheses!). -/
theorem lkSfV2KissatX64_spec_byteSemRoRel8M_arena
    (img : RoCodeImage) (hbuilt : lkSfV2KissatX64Built img)
    (Γplain Γ : RoState → Env)
    (hnoexPlain : ∀ ro g as bs xs m Q X,
      Γplain ro g as bs xs m Q X → Γplain ro g as bs xs m Q (fun _ _ _ _ => False))
    (hnoex : ∀ ro g as bs xs m Q X,
      Γ ro g as bs xs m Q X → Γ ro g as bs xs m Q (fun _ _ _ _ => False))
    (hL1Plain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1bPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL2PlainRef : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns,
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64PlainSccCert.sem (Γplain ro) f.name f.as f.rs xs m P E)
    (hL2nbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hSyncPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2SyncMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hCbCorePlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2CbCoreMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) (lkSfV2CbCoreCodeSpec (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hAccelCbPlain : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AccelCbMod.fns, f.Wf ∧
        ∀ xs m P E, Γplain ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γplain ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1 : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfRtLiveMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL1b : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfAccHookMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AccelCodeSpec Γplain ro) f.body xs m P E)
    (hL2Ref : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2TcX64BudgetMod.toModule.fns,
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          lkSfV2TcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m P E)
    (hL2nb : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2NbHelperMod.fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            f.body xs m P E)
    (hL3bPre : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPre_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec f.body xs m P E)
    (hL3bPost : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ f ∈ lkSfV2AdPost_fns, f.Wf ∧
        ∀ xs m P E, Γ ro f.name f.as f.rs xs m P E →
          Func.wpRoInd ro (Γ ro) (lkSfV2AdCodeSpec Γplain Γ (lkSfCoreVmCodeSpec Γplain) ro)
            f.body xs m P E)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    {fn : Sym} {abi : NativeAbi} {maxBytes : Nat} {post : NativePost}
    (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hfn : fn ∈ lkSfV2RoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfV2AdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfV2KissatMod ro → LkSfV2CodeAddrsNonNull ro →
      ∀ ins, nativeArenaDom abi maxBytes ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Γ ro fn (nativeSig abi.args.toList) [i64]
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel8M (nativeArenaDom abi maxBytes) fn abi post := by
  have hok := RoImageOk.of_nxValid hbuilt.2.2.1
  refine x64_spec_byteSemRoRel8M_of_roBuild (nX := 0) hbuilt.1 (lkSfV2AdX64Cert.bound_le_max fn)
    lkSfV2KissatAllX64Code_noBareRel hmax (hok.entry_ok fn hfn) hsw fun baseAddr halign hfit => ?_
  have ⟨hAddrs, hconf, _⟩ := ro_v2_codeAddrs_and_rodata_of_built hbuilt baseAddr halign hfit
  have hfnSpec := lkSfV2KissatX64_fnSpecGen_8M img hbuilt Γplain Γ (lkSfCoreVmCodeSpec Γplain)
    hnoexPlain hnoex hL1Plain hL1bPlain hL2PlainRef hL2nbPlain hSyncPlain hCbCorePlain
    hAccelCbPlain hL1 hL1b hL2Ref hL2nb hL3bPre hL3bPost hpolyBv
    (fun _ _ _ hca hcv => codeSpecOk_coreVm_4096 hca hcv) hmemFn baseAddr halign hfit
  exact ⟨_, hfnSpec, fun ins hdom inB scrB hin hscr hnwi hnws m hm hdisj =>
    hbodySpec _ hconf hAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj⟩

end

#assert_std3 lkSfV2AllFnAddrSyms
#assert_std3 lkSfV2ExtraCodeSyms
#assert_std3 lkSfV2RoExports
#assert_std3 lkSfV2RoExports_nodup
#assert_std3 lkSfV2PublicSyms_sub_roExports
#assert_std3 lkSfV2AllFnAddrSyms_sub_roExports
#assert_std3 lkSfV2ExtraCodeSyms_sub_roExports
#assert_std3 LkSfV2CodeAddrsNonNull
#assert_std3 lkSfV2BvSolveTableEntry
#assert_std3 lkSfV2KissatRoDefs
#assert_std3 lkSfV2KissatMod
#assert_std3 lkSfV2KissatAllX64Code
#assert_std3 lkSfV2KissatAllX64Code_eq_certs
#assert_std3 lkSfV2KissatX64Built
#assert_std3 lkSfV2KissatAllX64_namesNodup
#assert_std3 lkSfV2KissatAllX64_total_fns
#assert_std3 lkSfV2KissatAllX64Code_abiClean
#assert_std3 lkSfV2KissatAllX64Code_noBareRel
#assert_std3 rodataMemAt_extract_v2NativeBinTable_and_builtinMv
#assert_std3 rodataMemAt_extract_v2BuiltinMv
#assert_std3 rodataMemAt_extract_v2NativeBinTable
#assert_std3 ro_v2_codeAddrs_and_rodata_of_built
#assert_std3 lkSfV2CbCoreCodeSpec
#assert_std3 lkSfV2AccelCodeSpec
#assert_std3 lkSfV2AdPre_fns
#assert_std3 lkSfV2AdPost_fns
#assert_std3 lkSfV2AdCodeSpec
#assert_std3 lkSfV2KissatX64_accelCb_fnSpecRo
#assert_std3 lkSfV2KissatX64_fnSpecGen_8M
#assert_std3 lkSfV2KissatX64_spec_byteSemRoRel8M_withJit
#assert_std3 lkSfV2KissatX64_spec_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_spec_byteSemRoRel8M_arena

end LeanQbeTest.T.Lk4fSfV2X64Emit
