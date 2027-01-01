/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.MainLemmas
public import LeanQbe.T.MainCertGen
import LeanQbe.T.MainCertProof
import LeanQbe.T.MainCertScc
import LeanQbe.T.MainLinkScc
import LeanQbe.T.LinkBudgetLfp
import LeanQbe.T.LinkLfp
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.Ops
import LeanQbe.T.FlatLemmas
import LeanQbe.T.InlinePlan
import LeanQbe.T.Spill
import LeanQbe.T.Native.CertBridge
public import LeanQbe.T.Native.Qbe3Wp
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Amd64.Native.AbiClean
public import LeanQbe.T.Amd64.Native.RealizeRo
public import LeanQbe.T.Amd64.Examples.NativeCec.Chunks
import LeanQbe.T.Amd64.Examples.NativeCec.Check0
public import LeanQbe.T.Amd64.Examples.NativeBvSolve.Chunks
import LeanQbe.T.Amd64.Examples.NativeBvSolve.Check0
public import LeanQbe.T.Examples.Native.NativeBvSolveProc
import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
import LeanQbe.T.Examples.Arisca.Src.Module
import LeanQbe.T.Examples.Kissat.Build.Inl.Full
import LeanQbe.T.Examples.Bitblast.Src.Full
import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
import LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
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
meta import LeanQbe.T.Spill
meta import LeanQbe.T.MainGen
meta import LeanQbe.T.Amd64.Targ
meta import LeanQbe.T.Amd64.Native.AbiClean
meta import LeanQbe.T.Amd64.Native.ByteSemRo
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
meta import LeanQbe.T.Examples.Native.NativeBvSolveProc
meta import LeanQbe.T.Examples.Kissat.Build.Inl.Full
meta import LeanQbe.T.Examples.Bitblast.Src.Full
meta import LeanQbe.T.Examples.Bitblast.Build.Amd64.KEmitData
meta import LeanQbe.T.Examples.Cec.Src.Module
meta import LeanQbe.T.Examples.Arisca.Src.Module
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
# Closed x86-64 Static Link: `SingleFile` (`899` fns) + `lk_sf_native_bin_cb` (`16` fns) +
`bvSolveNativeCert.code` (`483` fns) = `1398` fns in ONE `RoCodeImage`

Strictly X64-isolated emitter/verifier (`checkEnvNoArm`, `LkSfX64EmitLeaf` & downstream `public`
exports for `Lk4fSingleFileUnivKissatX64SoundTest` and `Lk4fSingleFileUnivReducedX64SoundTest`,
`<= std3`, `0` `sorry`, `0` `maxHeartbeats`, **ZERO edits to `SingleFile/Kernel.lean` or
`Lk4fSingleFileX64Emit.lean`**):
1. **Parametric `.data.rel.ro` Instantiation (`bins = [bvSolveVerifiedBin]`):**
   Registers `bvSolveBufUnit` (`"bv_solve_bytes_buf"`, `483` fns, `maxBound = 2048 B`,
   `opsDet = true`, `externs = []`, `exits = []`) via `mkNativeBinRodataDefs` (`40` B/entry,
   `.roPtr` trigger string + `.fnPtr` code pointer).
2. **`DirectCertGen` Compilation of `lkSfNativeBinMod` (`16` fns):**
   Compiles `lkSfNativeBinMod` against Pass-1 `L1` (`1280`), `L1bPlain` (`1536`), `L2Plain`
   (`7168`), `SyncPlain` (`7424`) with inner binary `indBudget := 4096 B` (covering
   `bvSolveNativeCert` `2048`, `cecCert` `2072`, `ariscaX64Cert` `784` simultaneously!).
   Because `lk_sf_nb_run_bin` runs sequentially after `lk_sf_nb_check_proof`, Pass-1
   `lkSfNbX64Cert.bound "lk_sf_native_bin_cb" ≤ 8192 ≤ 10240 B`, plugging directly into
   existing unmodified Pass-2 `lkSfAccX64Cert` (`indBudget := 8192`, `lkSfAdX64Cert ≤ 32768 =
   maxNativeStack`) with **ZERO recompilation of ANY of the 899 SingleFile functions**!
3. **Zero-Collision `namesNodup`, Full `abiClean`, & Full `noBareRelLabelProg` (`1398` fns):**
   Proves pairwise uniqueness of all `1398` symbol names (`899 + 16 + 483`), explicit
   zero-collision of `bvSolveBufUnit.mod.fns` against `lkSfFullMod ++ lkSfNativeBinMod`, and
   full `abiClean` + `noBareRelLabelProg` over the entire concatenated x86-64 stream.
4. **Closed NX `RoCodeImage` + `CodeImage.checkValid` + `RoImgConformsAt` + Non-Null Code Addrs:**
   Assembles `lkSfNbAllX64Code` + `bvSolveTableRoDefs` with `33` exported symbols (`31`
   `lkSfRoExports` + `"lk_sf_native_bin_cb"` + `"bv_solve_bytes_buf"`), verifying
   `CodeImage.checkValid`, `nxValid`, `checkRoImgConformsAt` (`2` `.data.rel.ro` relocs),
   `LkSfCodeAddrsNonNull ro` for all `13` SingleFile callbacks + `"lk_sf_native_bin_cb"` +
   all `.data.rel.ro` table entries (`"bv_solve_bytes_buf"`), and
   `rodataMemAt_extract_nativeBinTable`.
5. **Non-Empty `.data.rel.ro` Layer-2 Frame Bridge (`frameRoSpec` + `semChunks_frame_ro`) &
   2-Pass `Amd64.Native.byteSemRoRel` Realization:**
   Lifts unmodified `lkSfTcX64{Plain,}SccCert` across non-empty `ro.mem` via Knaster-Tarski
   `lfp_le` + `Func.wp_frame`, proves `bvSolve_fnSpecRo_of_built`, `lkSfNativeBinX64_cb_fnSpecRo`
   (Pass-1 `≤ 8192 ≤ 10240 B`), and `lkSfNativeBinX64_spec_byteSemRoRel` (Pass-2 `≤ 32768 B`).
6. **Verified Multi-Binary `LinkedCert.append` Extension Point (`cecUnit` + `ariscaUnit` +
   `shippedAriscaWasmUnit`):**
   Constructs and verifies `bvSolvePlusCecCert := bvSolveNativeCert.append Core.cecCoreLC`
   (deduplicating shared `481`-fn `kbCoreCert`, `maxBound = 4096 B`), defines
   `bvSolvePlusCecPlusAriscaMod` (`+44` unique fns sharing `u64_mul128` from `kbCoreCert`, `566`
   total verified solver fns, `1481` pairwise-distinct symbols in `multi1481_namesNodup`) with the
   conditional `LinkedCert.append` recipe `bvSolvePlusCec_append_arisca_recipe` (`maxBound = 4096 B`
   `≤ lkSfNbX64Ctx.indBudget`!), and verifies the 4-entry `mkNativeBinRodataDefs` table including
   `shippedAriscaWasmUnit`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Amd64.Native
open LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbe.T.Examples.Native.BvSolve
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Build.Inl.Full
open LeanQbe.T.Examples.Bitblast.Src.Full
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Build.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveNested
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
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

/-! ## 1. Compile-Time Arch-Isolation Guard (`0` Arm64 Imports) & `bvSolveVerifiedBin` -/

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileNativeBinX64Emit"

public theorem bvSolveBufFn_mem_unit : bvSolveBufFn ∈ bvSolveBufUnit.mod.fns := by
  change bvSolveBufFn ∈ bvSolveUnit.mod.fns ++ [bvSolveBufFn]
  exact List.mem_append_right _ List.mem_cons_self

/-- Verified `bv_solve_bytes_buf` descriptor (`483` fns, `maxBound = 2048 B`, `opsDet = true`,
`externs = []`, `exits = []`, `rc`-only `outs = #[]`). -/
@[expose] public def bvSolveVerifiedBin : VerifiedNativeBin where
  triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_buf"
  unit := bvSolveBufUnit
  fn := "bv_solve_bytes_buf"
  maxWorkCap := 262144
  outLen := 0
  externs_nil := bvSolveBufUnit_externs
  exits_nil := bvSolveBufUnit_exits
  opsDet := bvSolveBufUnit_opsDet
  fn_mem := ⟨bvSolveBufFn.body, bvSolveBufFn_mem_unit⟩
  trigName_nonempty := by decide
  maxWorkCap_le := by unfold qbe3MaxBytes; decide
  outLen_zero := rfl

@[expose] public def bvSolveTableEntry : NativeBinTableEntry :=
  bvSolveVerifiedBin.toTableEntry "lk_sf_nb_trig_bv_solve"

@[expose] public def bvSolveTableRoDefs : List RodataDef :=
  mkNativeBinRodataDefs "lk_sf_native_bin_table" [bvSolveTableEntry]

public def lkSfNbModWithBvSolve : Module :=
  lkSfNativeBinModWithRodata "lk_sf_native_bin_table" [bvSolveTableEntry]

/-- Concrete non-vacuity witness: on empty inputs `(ByteArray.empty, ByteArray.empty, 0)` (the
exact counterexample that refutes fixed-contract `Qbe3WpAll`),
`NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 0` is inhabited
unconditionally! -/
public theorem bvSolve_alignedSlabIndep_empty :
    NativeBinAlignedSlabIndep bvSolveVerifiedBin
      ByteArray.empty ByteArray.empty 0 (0 : UInt64) := by
  refine ⟨by unfold qbe3MaxBytes; decide, bvSolveBufUnit.env, bvSolveBufFn.body,
    bvSolveBufUnit.modOk, bvSolveBufFn_mem_unit, ?_⟩
  intro p0 p1 p2 m _ _ _ _ _ _
  simp only [Func.wp, bvSolveBufFn, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
  refine ⟨fun _ => rfl, fun hnot => ?_⟩
  have hlt : (BitVec.ofNat 64 ByteArray.empty.size).ult 8 = true := by decide
  rw [hlt] at hnot; cases hnot

/-- Companion non-vacuity witness: `Qbe3WpSingleton` also holds on
`(ByteArray.empty, ByteArray.empty, 0)`. -/
theorem bvSolve_qbe3WpSingleton_empty :
    Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      ByteArray.empty ByteArray.empty (zeroByteArray 0) := by
  refine ⟨((0 : UInt64), ByteArray.empty, ByteArray.empty, ByteArray.empty),
    bvSolveBufUnit_externs, bvSolveVerifiedBin.noStackAlloc,
    by unfold qbe3MaxBytes; decide, bvSolveBufUnit.env, bvSolveBufFn.body,
    bvSolveBufUnit.modOk, bvSolveBufFn_mem_unit, ?_⟩
  simp only [Func.wp, bvSolveBufFn, qbe3Args, wp_let_cmp_eq, wp_jnz, wp_ret, vals_nil, vals_cons,
    Arg.val_var, Arg.val_imm, evalBits_ult_eq, liftCmp, cast_eq]
  refine ⟨fun _ => ?_, fun hnot => ?_⟩
  · refine ⟨((0 : UInt64), ByteArray.empty, ByteArray.empty, ByteArray.empty), ?_, rfl⟩
    unfold qbe3ReadOut
    have h0 : (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 0)).loadBytes
        qbe3P0 0 = some [] := by
      rw [mem_loadBytes_def]; rfl
    have h1 : (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 0)).loadBytes
        (qbe3P1 ByteArray.empty) 0 = some [] := by
      rw [mem_loadBytes_def]; rfl
    have h2 : (qbe3InitMem ByteArray.empty ByteArray.empty (zeroByteArray 0)).loadBytes
        (qbe3P2 ByteArray.empty ByteArray.empty) 0 = some [] := by
      rw [mem_loadBytes_def]; rfl
    have hs0 : ByteArray.empty.size = 0 := rfl
    have hs2 : (zeroByteArray 0).size = 0 := zeroByteArray_size 0
    rw [hs0, hs2, h0, h1, h2]
    rfl
  · have hlt : (BitVec.ofNat 64 ByteArray.empty.size).ult 8 = true := by decide
    rw [hlt] at hnot; cases hnot

/-! ## 2. `DirectCertGen` Compilation of `lkSfNativeBinMod` (`16` fns, `indBudget := 4096 B`) -/

private local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkGen lkSfAdX64Targ := postPairOkGen_noPostPair x64Target
private local instance : PostPairOkTables (targetNoPostPair x64Target) := lkSfX64PostPairOkTables

/-- Inner native-binary indirect-call stack budget (`4096 B`), simultaneously covering
`bvSolveNativeCert` (`2048 B`), `cecCert` (`2072 B`), and `ariscaX64Cert` (`784 B`) while keeping
Pass-1 `lk_sf_native_bin_cb ≤ 8192 B` (`= lkSfAccX64Ctx.indBudget ≤ 10240 B`)! -/
@[expose] public def lkSfNbX64Ctx : CompileCtx :=
  CompileCtx.roInd [] [] [] 4096

@[expose] public def lkSfNbX64BoundOf (nm : Sym) : Nat :=
  if lkSfRtLiveNames.contains nm then 1280
  else if (lkSfAccHook_fns.map Fn.name).contains nm then 1536
  else if (lkSfTcEngine_fns.map Fn.name).contains nm then 7168
  else 7424

@[expose] public def lkSfNbX64Ext0 : List (SigEntry × Nat) :=
  by_elab
    return Lean.toExpr (mkSfExtBoundsBy x64LegalTarget lkSfNativeBinExterns lkSfNbX64BoundOf)

@[expose] public def lkSfNbX64Hints : List lkSfAdX64Isa.Hints :=
  by_elab
    let hs := lkSfNativeBin_fns.map fun f => Spill.hints lkSfAdX64Isa f []
    return Lean.toExpr hs

@[expose] public def lkSfNbX64Raw : List Kraken.X64.Directive × List (Sym × Nat) :=
  by_elab
    match compileModuleGenDirectAux lkSfNbX64Ctx lkSfAdX64Isa lkSfAdX64Isa.frame.raBytes
        lkSfNbX64Ext0 [] 0 lkSfNativeBin_fns lkSfNbX64Hints with
    | .ok p => return Lean.toExpr p
    | .error e => throwError "lkSfNbX64Raw compile failed: {e}"

@[expose] public def lkSfNbX64Code : List Kraken.X64.Directive := lkSfNbX64Raw.1
@[expose] public def lkSfNbX64Bounds : List (Sym × Nat) := lkSfNbX64Raw.2

public theorem lkSfNbX64_direct_eq :
    compileModuleGenDirectAux lkSfNbX64Ctx lkSfAdX64Targ.toIsa lkSfAdX64Targ.frame.raBytes
      lkSfNbX64Ext0 [] 0 lkSfNativeBinMod.fns lkSfNbX64Hints =
      .ok (lkSfNbX64Code, lkSfNbX64Bounds) := by
  t_kernel_rfl

private theorem lkSfNbX64_bounds_le_8192 :
    ∀ p ∈ lkSfNbX64Bounds, p.2 ≤ 8192 := by
  have hchk : lkSfNbX64Bounds.all (fun p => Nat.ble p.2 8192) = true := by t_kernel_rfl
  intro p hp
  exact Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)

/-- Kernel-certified `DirectCertGen` for all 16 functions of `lkSfNativeBinMod`
(`indBudget := 4096`, `maxBound := 8192 ≤ 10240`, zero `Spill` at verification time, `<= std3`). -/
public def lkSfNbX64Cert :
    DirectCertGen lkSfAdX64Targ lkSfNbX64Ctx lkSfNativeBinMod lkSfNbX64Ext0 [] 0 8192 :=
  DirectCertGen.ofSingle lkSfNbX64Hints lkSfNbX64Code lkSfNbX64Bounds
    lkSfNbX64_direct_eq lkSfNbX64_bounds_le_8192

public theorem lkSfNbX64Cert_code_eq : lkSfNbX64Cert.code = lkSfNbX64Code :=
  List.append_nil _

theorem lkSfNbX64Cert_bound_le_8192 (nm : Sym) : lkSfNbX64Cert.bound nm ≤ 8192 :=
  lkSfNbX64Cert.bound_le_max nm

/-- Pass-1 stack bound of `lk_sf_native_bin_cb` fits strictly inside `8192 B`
(`= lkSfAccX64Ctx.indBudget` and well under the `10,240 B` Pass-1 budget ceiling). -/
theorem lkSfNbX64_cb_bound_le_pass1 :
    lkSfNbX64Cert.bound "lk_sf_native_bin_cb" ≤ 8192 ∧
    lkSfNbX64Cert.bound "lk_sf_native_bin_cb" ≤ 10240 :=
  ⟨lkSfNbX64Cert_bound_le_8192 _, Nat.le_trans (lkSfNbX64Cert_bound_le_8192 _) (by omega)⟩

theorem lkSfNbX64_abiClean : abiClean lkSfNbX64Code = true := by
  t_kernel_rfl

theorem lkSfNbX64_noBareRel : noBareRelLabelProg lkSfNbX64Code = true := by
  t_kernel_rfl

private meta def mkNbExtSrcPairs (l1 l1b l2 l3a : List String)
    (ext : List (SigEntry × Nat)) : List (Nat × Nat) :=
  let a1 := l1.toArray
  let a1b := l1b.toArray
  let a2 := l2.toArray
  let a3a := l3a.toArray
  ext.map fun p =>
    let nm := p.1.1
    match a1.findIdx? (· == nm) with
    | some i => (0, i)
    | none =>
      match a1b.findIdx? (· == nm) with
      | some i => (1, i)
      | none =>
        match a2.findIdx? (· == nm) with
        | some i => (2, i)
        | none =>
          match a3a.findIdx? (· == nm) with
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

private theorem eq_of_map_nodup_nb {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ p ∈ xs, ∀ q ∈ xs, f p = f q → p = q
  | [], _, _, hp, _, _, _ => nomatch hp
  | _ :: _, hnd, p, hp, q, hq, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (by rw [heq]; exact List.mem_map_of_mem hq') hnd.1
    · exact absurd (by rw [← heq]; exact List.mem_map_of_mem hp') hnd.1
    · exact eq_of_map_nodup_nb hnd.2 p hp' q hq' heq

private theorem sfFlatAt?_mem_nb : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    sfFlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (sfFlatAt?_mem_nb h)

private theorem checkSfZip_mem_nb {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, checkSfZip f xs ys = true → ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, y0 :: _, h, x, hx => by
    dsimp only [checkSfZip] at h
    obtain ⟨h0, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y0, h0⟩
    · exact checkSfZip_mem_nb hr x hx'

private theorem checkSfFlatEntry_sound_nb {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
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
    rcases p with ⟨⟨nm, as, bs⟩, bp⟩
    cases hsigEq
    have hleNat : bp ≤ 32768 := Nat.le_of_ble_eq_true hle
    refine ⟨⟨tf.toFn, hflat ▸ List.mem_map.mpr ⟨tf, sfFlatAt?_mem_nb hget, rfl⟩,
      rfl, rfl, rfl, Nat.le_of_ble_eq_true hge⟩, ?_⟩
    change bp + 8 ≤ 2 ^ 64; omega

private theorem lkSfRtLiveMod_fns_flat_nb :
    lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq

private theorem lkSfAccHookMod_fns_flat_nb :
    lkSfAccHookMod.fns = lkSfAccX64AllFlat.map TFlatFn.toFn :=
  lkSfAccX64MatMod_fns_eq.symm.trans lkSfAccX64MatMod_fns_flat_eq

private theorem lkSfSyncMod_fns_flat_nb :
    lkSfSyncMod.fns = lkSfSyncX64PlainAllFlat.map TFlatFn.toFn :=
  lkSfSyncX64PlainMatMod_fns_eq.symm.trans lkSfSyncX64PlainMatMod_fns_flat_eq

private theorem lkSfIndLayerMod_fns_flat_nb :
    lkSfIndLayerMod.fns = lkSfIndX64AllFlat.map TFlatFn.toFn :=
  lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq

private theorem lkSfAdLayerMod_fns_flat_nb :
    lkSfAdLayerMod.fns = lkSfAdX64AllFlat.map TFlatFn.toFn :=
  lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq

theorem lkSfNbX64_hExtMem :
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
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem_nb hchk p hp
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_nb lkSfRtLiveMod_fns_flat_nb hw
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_nb lkSfAccHookMod_fns_flat_nb hw
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_nb lkSfTcX64PlainBudgetMod_fns_flat_eq hw
    exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | _ + 3 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound_nb lkSfSyncMod_fns_flat_nb hw
    exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

theorem lkSfNbX64_hExtEq :
    ∀ p ∈ lkSfNbX64Ext0, ∀ q ∈ lkSfNbX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfNbExtAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup_nb hnd p hp q hq hnm)

public theorem lkSfNbX64_hExtDisj :
    ∀ p ∈ lkSfNbX64Ext0, p.1.1 ∉ lkSfNativeBinMod.fns.map Fn.name := by
  intro p hp hmem
  exact (List.nodup_append.mp lkSfNbExtAndFns_nodup).2.2 p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp) p.1.1 hmem rfl

public theorem lkSfNbX64Ext0_disj :
    ∀ p ∈ lkSfNbX64Ext0, p.1.1 ∉ lkSfNativeBinMod.fns.map Fn.name := lkSfNbX64_hExtDisj

/-! ## 3. Zero-Collision `namesNodup`, Full `abiClean`, & Full `noBareRelLabelProg` (`1398` fns) -/

private noncomputable def all1398NamesFlat : List String :=
  lkSfRtX64AllFlat.map TFlatFn.name ++
  lkSfAccX64AllFlat.map TFlatFn.name ++
  lkSfTcEngine_fns.map Fn.name ++
  lkSfIndX64AllFlat.map TFlatFn.name ++
  lkSfAdX64AllFlat.map TFlatFn.name ++
  lkSfNativeBin_fns.map Fn.name ++
  NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst

private def all1398NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfRtLive_fns.map Fn.name ++
     lkSfAccHook_fns.map Fn.name ++
     lkSfTcEngine_fns.map Fn.name ++
     lkSfIndLayer_fns.map Fn.name ++
     lkSfAdLayer_fns.map Fn.name ++
     lkSfNativeBin_fns.map Fn.name ++
     KEmitData.fns.map Fn.name ++
     ["bv_solve_bytes_buf"])

private theorem all1398NamesFlat_nodup : all1398NamesFlat.Nodup :=
  nodup_of_left_inv (fun s => all1398NamesBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem all1398Names_eq_flat :
    (lkSfFullMod.fns.map Fn.name ++ lkSfNativeBinMod.fns.map Fn.name ++
      bvSolveBufUnit.mod.fns.map Fn.name) = all1398NamesFlat := by
  dsimp only [lkSfFullMod, lkSfNativeBinMod, all1398NamesFlat]
  change (lkSfRtLiveMod.fns ++ lkSfAccHookMod.fns ++ lkSfTcEngine_fns ++
      lkSfIndLayerMod.fns ++ lkSfAdLayerMod.fns).map Fn.name ++
    lkSfNativeBin_fns.map Fn.name ++ bvSolveBufUnit.mod.fns.map Fn.name = _
  rw [lkSfRtLiveMod_fns_flat_nb, lkSfAccHookMod_fns_flat_nb,
      lkSfIndLayerMod_fns_flat_nb, lkSfAdLayerMod_fns_flat_nb,
      ← NativeBvSolve.bvSolveNativeCert.bounds_names]
  simp only [List.map_append, List.map_map, List.append_assoc]
  rfl

/-- All `1398` statically-linked symbols (`899` SingleFile + `16` NativeBinCb + `483`
`bvSolveBufUnit`) are pairwise distinct (`namesNodup`). -/
theorem lkSfNbBvSolve_namesNodup :
    (lkSfFullMod.fns.map Fn.name ++ lkSfNativeBinMod.fns.map Fn.name ++
      bvSolveBufUnit.mod.fns.map Fn.name).Nodup := by
  rw [all1398Names_eq_flat]
  exact all1398NamesFlat_nodup

/-- Explicit zero-symbol-collision theorem: `bvSolveNativeCert` (`483` fns) shares ZERO symbols
with `lkSfFullMod` (`899` fns) or `lkSfNativeBinMod` (`16` fns). -/
theorem bvSolve_disjoint_lkSfAndNb :
    ∀ s ∈ bvSolveBufUnit.mod.fns.map Fn.name,
      s ∉ lkSfFullMod.fns.map Fn.name ∧ s ∉ lkSfNativeBinMod.fns.map Fn.name := by
  have hnd := lkSfNbBvSolve_namesNodup
  have hdisj := (List.nodup_append.mp hnd).2.2
  intro s hs
  constructor
  · intro hsf
    exact hdisj s (List.mem_append_left _ hsf) s hs rfl
  · intro hnb
    exact hdisj s (List.mem_append_right _ hnb) s hs rfl

theorem lkSfNbBvSolve_total_fns :
    (lkSfFullMod.fns ++ lkSfNativeBinMod.fns ++ bvSolveBufUnit.mod.fns).length = 1398 := by
  have hlen : all1398NamesFlat.length = 1398 := by t_kernel_rfl
  have hmap := congrArg List.length all1398Names_eq_flat
  simp only [List.length_append, List.length_map] at hmap ⊢
  omega

/-- Flattened `483`-fn x86-64 directive stream for `bvSolveNativeCert.code` (reusing all 54
pre-validated shards `NativeCec.ds0..51` + `NativeBvSolve.ds52..53`). -/
@[expose] public noncomputable def bvSolveFlatCode : List x64Target.Directive :=
  [ NativeCec.ds0, NativeCec.ds1, NativeCec.ds2, NativeCec.ds3, NativeCec.ds4, NativeCec.ds5
  , NativeCec.ds6, NativeCec.ds7, NativeCec.ds8, NativeCec.ds9, NativeCec.ds10, NativeCec.ds11
  , NativeCec.ds12, NativeCec.ds13, NativeCec.ds14, NativeCec.ds15, NativeCec.ds16
  , NativeCec.ds17, NativeCec.ds18, NativeCec.ds19, NativeCec.ds20, NativeCec.ds21
  , NativeCec.ds22, NativeCec.ds23, NativeCec.ds24, NativeCec.ds25, NativeCec.ds26
  , NativeCec.ds27, NativeCec.ds28, NativeCec.ds29, NativeCec.ds30, NativeCec.ds31
  , NativeCec.ds32, NativeCec.ds33, NativeCec.ds34, NativeCec.ds35, NativeCec.ds36
  , NativeCec.ds37, NativeCec.ds38, NativeCec.ds39, NativeCec.ds40, NativeCec.ds41
  , NativeCec.ds42, NativeCec.ds43, NativeCec.ds44, NativeCec.ds45, NativeCec.ds46
  , NativeCec.ds47, NativeCec.ds48, NativeCec.ds49, NativeCec.ds50, NativeCec.ds51
  , NativeBvSolve.ds52, NativeBvSolve.ds53 ].flatten

public theorem bvSolveFlatCode_eq_cert :
    bvSolveFlatCode = NativeBvSolve.bvSolveNativeCert.code :=
  NativeBvSolve.bvSolveCode_eq_flatten.symm

private theorem clean4_nb {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 d2 d3 : Kraken.X64.Program}
    {rest : List Kraken.X64.Program} (h0 : p d0 = true) (h1 : p d1 = true)
    (h2 : p d2 = true) (h3 : p d3 = true) (hr : p rest.flatten = true) :
    p (d0 :: d1 :: d2 :: d3 :: rest).flatten = true := by
  simp only [List.flatten_cons, happ, h0, h1, h2, h3, hr]; rfl

private theorem clean2_nb {p : Kraken.X64.Program → Bool}
    (happ : ∀ a b, p (a ++ b) = (p a && p b)) {d0 d1 : Kraken.X64.Program}
    (hnil : p [] = true) (h0 : p d0 = true) (h1 : p d1 = true) :
    p [d0, d1].flatten = true := by
  simp only [List.flatten_cons, List.flatten_nil, happ, h0, h1, hnil]; rfl

theorem bvSolveFlatCode_abiClean : abiClean bvSolveFlatCode = true := by
  dsimp only [bvSolveFlatCode]
  open NativeCec in
  exact clean4_nb abiClean_append abiClean_ds0 abiClean_ds1 abiClean_ds2 abiClean_ds3
    (clean4_nb abiClean_append abiClean_ds4 abiClean_ds5 abiClean_ds6 abiClean_ds7
    (clean4_nb abiClean_append abiClean_ds8 abiClean_ds9 abiClean_ds10 abiClean_ds11
    (clean4_nb abiClean_append abiClean_ds12 abiClean_ds13 abiClean_ds14 abiClean_ds15
    (clean4_nb abiClean_append abiClean_ds16 abiClean_ds17 abiClean_ds18 abiClean_ds19
    (clean4_nb abiClean_append abiClean_ds20 abiClean_ds21 abiClean_ds22 abiClean_ds23
    (clean4_nb abiClean_append abiClean_ds24 abiClean_ds25 abiClean_ds26 abiClean_ds27
    (clean4_nb abiClean_append abiClean_ds28 abiClean_ds29 abiClean_ds30 abiClean_ds31
    (clean4_nb abiClean_append abiClean_ds32 abiClean_ds33 abiClean_ds34 abiClean_ds35
    (clean4_nb abiClean_append abiClean_ds36 abiClean_ds37 abiClean_ds38 abiClean_ds39
    (clean4_nb abiClean_append abiClean_ds40 abiClean_ds41 abiClean_ds42 abiClean_ds43
    (clean4_nb abiClean_append abiClean_ds44 abiClean_ds45 abiClean_ds46 abiClean_ds47
    (clean4_nb abiClean_append abiClean_ds48 abiClean_ds49 abiClean_ds50 abiClean_ds51
    (clean2_nb abiClean_append abiClean_nil
      NativeBvSolve.abiClean_ds52 NativeBvSolve.abiClean_ds53)))))))))))))

theorem bvSolveFlatCode_noBareRel : noBareRelLabelProg bvSolveFlatCode = true := by
  dsimp only [bvSolveFlatCode]
  open NativeCec in
  exact clean4_nb noBareRelLabelProg_append
      noBareRel_ds0 noBareRel_ds1 noBareRel_ds2 noBareRel_ds3
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds4 noBareRel_ds5 noBareRel_ds6 noBareRel_ds7
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds8 noBareRel_ds9 noBareRel_ds10 noBareRel_ds11
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds12 noBareRel_ds13 noBareRel_ds14 noBareRel_ds15
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds16 noBareRel_ds17 noBareRel_ds18 noBareRel_ds19
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds20 noBareRel_ds21 noBareRel_ds22 noBareRel_ds23
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds24 noBareRel_ds25 noBareRel_ds26 noBareRel_ds27
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds28 noBareRel_ds29 noBareRel_ds30 noBareRel_ds31
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds32 noBareRel_ds33 noBareRel_ds34 noBareRel_ds35
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds36 noBareRel_ds37 noBareRel_ds38 noBareRel_ds39
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds40 noBareRel_ds41 noBareRel_ds42 noBareRel_ds43
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds44 noBareRel_ds45 noBareRel_ds46 noBareRel_ds47
    (clean4_nb noBareRelLabelProg_append
      noBareRel_ds48 noBareRel_ds49 noBareRel_ds50 noBareRel_ds51
    (clean2_nb noBareRelLabelProg_append rfl
      NativeBvSolve.noBareRel_ds52 NativeBvSolve.noBareRel_ds53)))))))))))))

private theorem abiClean_append_true (a b : Kraken.X64.Program)
    (ha : abiClean a = true) (hb : abiClean b = true) : abiClean (a ++ b) = true := by
  rw [abiClean_append, ha, hb]; rfl

-- Chunked private `abiClean` proofs over all 5 SingleFile layers (low RSS, `0` `public` decls).
run_cmd do
  let ns ← Lean.getCurrNamespace
  let boolTy := Lean.mkConst ``Bool
  let trueE := Lean.mkConst ``Bool.true
  let abiC := Lean.mkConst ``Amd64.Native.abiClean
  let appC := Lean.mkConst ``abiClean_append_true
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
        let fi := flatIdx
        flatIdx := flatIdx + 1
        let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_code")
        let hNm ← addPrivEq (ns ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_abiClean")
          (Lean.mkApp abiC fc)
        chunkCodes := chunkCodes.push fc
        chunkPfs := chunkPfs.push (Lean.mkConst hNm)
      else
        let mut subCodes : Array Lean.Expr := #[]
        let mut subPfs : Array Lean.Expr := #[]
        for _ in [:nLeaves] do
          let fi := flatIdx
          flatIdx := flatIdx + 1
          let fc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_code")
          let hNm ← addPrivEq (ns ++ Lean.Name.mkSimple s!"lkSfTcX64_f{fi}_abiClean")
            (Lean.mkApp abiC fc)
          subCodes := subCodes.push fc
          subPfs := subPfs.push (Lean.mkConst hNm)
        let mut accCode := nilDir
        let mut accPf := nilC
        for revI in [:subCodes.size] do
          let idx := subCodes.size - 1 - revI
          let fc := subCodes[idx]!
          let fPf := subPfs[idx]!
          accPf := Lean.mkAppN appC #[fc, accCode, fPf, accPf]
          accCode := Lean.mkApp3 (Lean.mkConst ``List.append [.zero]) dirTy fc accCode
        let cc := Lean.mkConst (planNs ++ Lean.Name.mkSimple s!"lkSfTcX64_c{ci}_code")
        let cTy := Lean.mkApp3 (Lean.mkConst ``Eq [.one]) boolTy (Lean.mkApp abiC cc) trueE
        let cNm ← addPrivThm (ns ++ Lean.Name.mkSimple s!"lkSfTcX64_c{ci}_abiClean") cTy accPf
        chunkCodes := chunkCodes.push cc
        chunkPfs := chunkPfs.push (Lean.mkConst cNm)
      ci := ci + 1
    let mut allAcc := nilDir
    let mut allPf := nilC
    for revI in [:chunkCodes.size] do
      let idx := chunkCodes.size - 1 - revI
      let cc := chunkCodes[idx]!
      let cPf := chunkPfs[idx]!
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

private theorem lkSfAccX64AllCode_abiClean : abiClean lkSfAccX64AllCode = true := by
  t_kernel_rfl

theorem lkSfX64AllCode_abiClean : abiClean lkSfX64AllCode = true := by
  dsimp only [lkSfX64AllCode]
  simp only [abiClean_append, lkSfRtX64AllCode_abiClean, lkSfAccX64AllCode_abiClean,
    lkSfTcX64AllCode_abiClean, lkSfIndX64AllCode_abiClean, lkSfAdX64AllCode_abiClean,
    Bool.and_self]

/-- Complete `1398`-fn x86-64 directive stream statically linking SingleFile (`899` fns) +
`lkSfNativeBinMod` (`16` fns) + `bvSolveNativeCert` (`483` fns) in ONE image! -/
@[expose] public noncomputable def lkSfNbAllX64Code : List x64Target.Directive :=
  lkSfX64AllCode ++ lkSfNbX64Code ++ bvSolveFlatCode

public theorem lkSfNbAllX64Code_eq_certs :
    lkSfNbAllX64Code =
      @List.append x64Target.Directive
        (@List.append x64Target.Directive
          (@List.append x64Target.Directive
            (@List.append x64Target.Directive
              (@List.append x64Target.Directive
                (@List.append x64Target.Directive
                  lkSfRtX64Cert.code lkSfAccX64Cert.code)
                lkSfTcX64SccCert.code)
              lkSfIndX64Cert.code)
            lkSfAdX64Cert.code)
          lkSfNbX64Cert.code)
        NativeBvSolve.bvSolveNativeCert.code := by
  dsimp only [lkSfNbAllX64Code]
  rw [lkSfX64AllCode_eq, lkSfNbX64Cert_code_eq, NativeBvSolve.bvSolveCode_eq_flatten]
  rfl

theorem lkSfNbAllX64Code_abiClean : abiClean lkSfNbAllX64Code = true := by
  dsimp only [lkSfNbAllX64Code]
  simp only [abiClean_append, lkSfX64AllCode_abiClean, lkSfNbX64_abiClean,
    bvSolveFlatCode_abiClean, Bool.and_self]

theorem lkSfNbAllX64Code_noBareRel : noBareRelLabelProg lkSfNbAllX64Code = true := by
  dsimp only [lkSfNbAllX64Code]
  simp only [noBareRelLabelProg_append, lkSfX64AllCode_noBareRel, lkSfNbX64_noBareRel,
    bvSolveFlatCode_noBareRel, Bool.and_self]

/-! ## 4. Closed NX `RoCodeImage`, `CodeImage.checkValid`, `RoImgConformsAt`, & Non-Null Addrs -/

/-- Complete `33`-symbol export table (`31` `lkSfRoExports` + `"lk_sf_native_bin_cb"` +
`"bv_solve_bytes_buf"`). -/
@[expose] public def lkSfNbRoExports : List Sym :=
  lkSfRoExports ++ ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"]

public theorem lkSfArenaEntrySym_mem_lkSfNbRoExports :
    "lk_sf_check_arena_native" ∈ lkSfNbRoExports := by decide

theorem lkSfNbRoExports_nodup : lkSfNbRoExports.Nodup :=
  listNodup_nodup (by t_kernel_rfl : listNodup lkSfNbRoExports = true)

@[expose] public def checkCodeOffsetsPos (img : RoCodeImage) (syms : List Sym) : Bool :=
  decide (img.codeSize ≤ img.text.size) &&
  syms.all fun s =>
    match img.entry? s with
    | some off => decide (0 < off ∧ off < img.codeSize)
    | none => false

/-- Complete closed `RoCodeImage` build witness for the `1398`-fn statically-linked image with
relocated `.data.rel.ro` dispatch table (`bvSolveTableRoDefs`). -/
@[expose] public def lkSfNbX64Built (img : RoCodeImage) : Prop :=
  assembleX64RoCodeImage {} lkSfNbRoExports lkSfNbAllX64Code bvSolveTableRoDefs = .ok img ∧
  img.toCodeImage.checkValid lkSfNbRoExports = .ok img.toCodeImage ∧
  img.nxValid lkSfNbRoExports = true ∧
  checkRoImgConformsAt img bvSolveTableRoDefs = true ∧
  checkSfCbOffsetsPos img = true ∧
  checkCodeOffsetsPos img ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"] = true

-- Zero-relowering `MetaM` extractor turning each pre-compiled shard of `bvSolveNativeCert.code`
-- (`NativeCec.ds0..51` + `NativeBvSolve.ds52..53`) into a private `meta` `List _root_.Directive`
-- (`0` `compileModule`, `0` `unsafe`, exact bit-for-bit `bvSolveNativeCert.code`!).
private meta def mkOneShardExpr (nm : Lean.Name) : Lean.MetaM Lean.Expr := do
  let dirTy := Lean.mkConst ``Kraken.X64.Directive
  let nilE := Lean.mkApp (Lean.mkConst ``List.nil [.zero]) dirTy
  let consC := Lean.mkApp (Lean.mkConst ``List.cons [.zero]) dirTy
  let appC := Lean.mkApp (Lean.mkConst ``List.append [.zero]) dirTy
  let ds ← LeanQbe.T.AsmV2.ImageCheckElabCore.exprListOf "nb" "shard" (Lean.mkConst nm)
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
     , ``NativeCec.ds50, ``NativeCec.ds51, ``NativeBvSolve.ds52, ``NativeBvSolve.ds53 ]
  let mut sConsts : Array Lean.Expr := #[]
  for idx in [:nms.size] do
    let val ← Lean.Elab.Command.liftTermElabM (mkOneShardExpr nms[idx]!)
    let declNm ← Lean.Elab.Command.liftCoreM do
      let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ Lean.Name.mkSimple s!"nbBvS{idx}")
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
    let pnm := Lean.mkPrivateName (← Lean.getEnv) (ns ++ `nbBvSolveAllCode)
    let d := Lean.Declaration.defnDecl {
      name := pnm, levelParams := [], type := listDirTy, value := allVal,
      hints := .abbrev, safety := .safe }
    Lean.addAndCompile d

-- Verify closed x86-64 `RoCodeImage` assembly of ALL `1398` functions (`899` SingleFile +
-- `16` NativeBinCb + exact `483`-fn `bvSolveNativeCert.code`) + `.data.rel.ro` dispatch table:
-- `CodeImage.checkValid`, `nxValid`, `checkRoImgConformsAt`, `checkSfCbOffsetsPos`, non-null
-- table entries, and exact `2` `.data.rel.ro` relocations (`1` `.roPtr` + `1` `.fnPtr`)!
#eval show Lean.CoreM Unit from do
  let t0 ← IO.monoMsNow
  let bvCode : List Kraken.X64.Directive := nbBvSolveAllCode
  let code := lkSfX64AllCode ++ lkSfNbX64Code ++ bvCode
  match assembleX64RoCodeImage {} lkSfNbRoExports code bvSolveTableRoDefs with
  | .error e => throwError "assembleX64RoCodeImage failed on 1398-fn image: {e}"
  | .ok img =>
    let t1 ← IO.monoMsNow
    match img.toCodeImage.checkValid lkSfNbRoExports with
    | .error e => throwError "CodeImage.checkValid failed: {e}"
    | .ok _ => pure ()
    if !img.nxValid lkSfNbRoExports then
      throwError "RoCodeImage.nxValid failed"
    if !checkRoImgConformsAt img bvSolveTableRoDefs then
      throwError "checkRoImgConformsAt failed on bvSolveTableRoDefs"
    if !checkSfCbOffsetsPos img then
      throwError "checkSfCbOffsetsPos failed"
    if !checkCodeOffsetsPos img ["lk_sf_native_bin_cb", "bv_solve_bytes_buf"] then
      throwError "checkCodeOffsetsPos failed on lk_sf_native_bin_cb / bv_solve_bytes_buf"
    if img.roRelocs.length != 2 then
      throwError "expected 2 .data.rel.ro relocs (1 roPtr + 1 fnPtr), got {img.roRelocs.length}"
    if img.roEntry? "lk_sf_native_bin_table" |>.isNone then
      throwError "missing .data.rel.ro entry lk_sf_native_bin_table"
    let cbBnd := (lookupFnBound lkSfNbX64Bounds "lk_sf_native_bin_cb").getD 0
    if cbBnd > 8192 then
      throwError "lk_sf_native_bin_cb bound {cbBnd} > 8192"
    let roSz := img.text.size - img.rodataOff
    Lean.logInfo m!"Lk4fSingleFileNativeBinX64Emit OK: 1398 fns ({bvCode.length} bvSolve dirs, \
      asm={t1 - t0}ms), text={img.text.size} B, code={img.codeSize} B, rodata={roSz} B, \
      roRelocs={img.roRelocs.length}, lk_sf_native_bin_cb bound={cbBnd} B"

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

/-- Non-null code-address witness for ALL `13` SingleFile callbacks PLUS `"lk_sf_native_bin_cb"`
AND `"bv_solve_bytes_buf"` in `ro`. -/
@[expose] public def LkSfNbCodeAddrsNonNull (ro : RoState) : Prop :=
  LkSfCodeAddrsNonNull ro ∧
  (∃ p, ro.codeAddr "lk_sf_native_bin_cb" = some p ∧ p ≠ 0#64) ∧
  (∃ p, ro.codeAddr "bv_solve_bytes_buf" = some p ∧ p ≠ 0#64)

public theorem lkSfNbCodeAddrsNonNull_to_base {roS : RoState} :
    LkSfNbCodeAddrsNonNull roS → LkSfCodeAddrsNonNull roS := fun h => h.1

/-- At every 4 KiB-aligned non-wrapping `baseAddr`, a built `1398`-fn `RoCodeImage` satisfies:
1. `LkSfCodeAddrsNonNull ro` for all 13 SingleFile callbacks,
2. non-null code addresses for `"lk_sf_native_bin_cb"` and every `.data.rel.ro` table entry
   (`"bv_solve_bytes_buf"`),
3. `RoConformsAt lkSfNbModWithBvSolve ro`, and
4. concrete spatial `.data.rel.ro` dispatch table layout `lkSfNativeBinTableMem` at
   `ro.addr "lk_sf_native_bin_table"` containing `"bv_solve_bytes_buf"`'s non-null code pointer! -/
theorem ro_codeAddrs_and_table_of_built {img : RoCodeImage} (hbuilt : lkSfNbX64Built img)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    LkSfCodeAddrsNonNull ro ∧
    (∃ p, ro.codeAddr "lk_sf_native_bin_cb" = some p ∧ p ≠ 0#64) ∧
    (∃ p, ro.codeAddr "bv_solve_bytes_buf" = some p ∧ p ≠ 0#64) ∧
    RoConformsAt lkSfNbModWithBvSolve ro ∧
    (∃ (tblAddr fnPtr : BitVec 64) (vals : List NativeBinEntryVal) (R : Mem 64 → Prop),
      ro.addr "lk_sf_native_bin_table" = some tblAddr ∧
      ro.codeAddr "bv_solve_bytes_buf" = some fnPtr ∧
      fnPtr ≠ 0#64 ∧
      vals.length = 1 ∧
      (lkSfNativeBinTableMem tblAddr vals ⋆ R) ro.mem ∧
      ∃ ev, vals = [ev] ∧
        ro.addr "lk_sf_nb_trig_bv_solve" = some ev.trigPtr ∧
        ev.trigLen = BitVec.ofNat 64 bvSolveVerifiedBin.triggerName.utf8ByteSize ∧
        ev.fnPtr = fnPtr ∧
        ev.maxWork = BitVec.ofNat 64 bvSolveVerifiedBin.maxWorkCap ∧
        ev.outLen = 0#64 ∧
        ∃ Rstr : Mem 64 → Prop,
          (bytes ev.trigPtr bvSolveVerifiedBin.triggerName.toUTF8.data.toList ⋆ Rstr) ro.mem) := by
  intro ro
  have hsf := ro_codeAddr_ne_zero_of_checkSfCbOffsetsPos hbuilt.2.2.2.2.1 baseAddr hfit
  have hnb := ro_codeAddr_ne_zero_of_checkCodeOffsetsPos hbuilt.2.2.2.2.2 baseAddr hfit
  have hcb := hnb "lk_sf_native_bin_cb" List.mem_cons_self
  have hbv := hnb "bv_solve_bytes_buf" (List.mem_cons_of_mem _ List.mem_cons_self)
  have hconfImg : RoImgConformsAt img lkSfNbModWithBvSolve :=
    RoImgConformsAt.of_check hbuilt.2.2.2.1
  have hconf : RoConformsAt lkSfNbModWithBvSolve ro := hconfImg baseAddr halign hfit
  obtain ⟨tblAddr, vals, hlen, R, htblAddr, htblMem, hforall⟩ :=
    rodataMemAt_extract_nativeBinTable (by decide) hconf
  obtain ⟨fnPtr, hfnPtr, hfnNe⟩ := hbv
  rcases vals with _ | ⟨ev, _ | _⟩
  · simp at hlen
  · have h0 := hforall 0 (by simp)
    dsimp only [bvSolveTableEntry, VerifiedNativeBin.toTableEntry, List.getElem_cons_zero] at h0
    rcases h0 with ⟨hroN, htrigLen, hfnEq, hmaxW, houtL, Rstr, hstrMem⟩
    have hevFn : ev.fnPtr = fnPtr := by
      change ro.codeAddr "bv_solve_bytes_buf" = some ev.fnPtr at hfnEq
      change ro.codeAddr "bv_solve_bytes_buf" = some fnPtr at hfnPtr
      rw [hfnPtr] at hfnEq; exact (Option.some.inj hfnEq).symm
    exact ⟨hsf, hcb, ⟨fnPtr, hfnPtr, hfnNe⟩, hconf,
      ⟨tblAddr, fnPtr, [ev], R, htblAddr, hfnPtr, hfnNe, rfl, htblMem,
        ev, rfl, hroN, htrigLen, hevFn, hmaxW, houtL, Rstr, hstrMem⟩⟩
  · simp at hlen

/-! ## 5. Non-Empty `.data.rel.ro` Layer-2 Frame Bridge (`frameRoSpec` + `semChunks_frame_ro`) -/

/-- Frame `Eq ro.mem` into a plain `Spec` so `Target.FnSpecRo` transfers losslessly to
`Target.FnSpec` even when `ro.mem ≠ ∅` (non-empty `.data.rel.ro` dispatch table!). -/
private def frameRoSpec (ro : RoState) {as bs : List Ty} (S : Spec as bs) : Spec as bs :=
  fun args m Q _ =>
    ∃ (m_mut : Mem 64) (Q_mut : Post bs),
      (Eq ro.mem ⋆ Eq m_mut) m ∧
      S args m_mut Q_mut (fun _ _ _ _ => False) ∧
      (∀ rets m', (Eq ro.mem ⋆ Q_mut rets) m' → Q rets m')

private def frameRoEnv (ro : RoState) (Γ : Env) : Env :=
  fun f as bs => frameRoSpec ro (Γ f as bs)

/-- Unframed-heap projection of an `Env` relative to an immutable disjoint region `r`
(used as the post-fixed-point target for Knaster-Tarski `lfp_le`). -/
private def unframeEnv (r : Mem 64) (Γ₂ : Env) : Env :=
  fun f as bs xs m Q X =>
    m.inter r = ∅ →
      Γ₂ f as bs xs (m.union r)
        (fun vs m' => (Q vs ⋆ Eq r) m')
        (fun g cs ys m' => (X g cs ys ⋆ Eq r) m')

private theorem sep_eq_union_reassoc {a b : Mem 64} {P Q : Mem 64 → Prop} {m : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m) :
    ∀ {M : Mem 64}, (Eq m ⋆ P ⋆ Q) M → (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) M := by
  intro M hM
  rcases sep_iff.mp h1 with ⟨_, _, rfl, hab, rfl, rfl⟩
  have hM1 : ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) M := by
    have heq : Eq (a.union b) = (Eq a ⋆ Eq b) := by
      funext x; apply propext; constructor
      · rintro rfl; exact sep_iff.mpr ⟨a, b, rfl, hab, rfl, rfl⟩
      · intro h; rcases sep_iff.mp h with ⟨_, _, rfl, _, rfl, rfl⟩; rfl
    rw [← heq]; exact sep_cast hM (sep_assoc _ _ _)
  have hassoc : ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) = (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) := by
    rw [sep_comm (Eq a) (Eq b), sep_assoc (Eq b) (Eq a) (P ⋆ Q),
      ← sep_assoc (Eq a) P Q, sep_comm (Eq a) P, sep_assoc P (Eq a) Q,
      ← sep_assoc (Eq b) P (Eq a ⋆ Q)]
  exact sep_cast hM1 hassoc

private theorem sep_unreassoc_eq {a b : Mem 64} {P Q : Mem 64 → Prop} {M : Mem 64}
    (hM : (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) M) :
    a.inter b = ∅ ∧ (Eq (a.union b) ⋆ P ⋆ Q) M := by
  have hassoc : (Eq b ⋆ P ⋆ (Eq a ⋆ Q)) = ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) := by
    rw [sep_assoc (Eq b) P (Eq a ⋆ Q), ← sep_assoc P (Eq a) Q, sep_comm P (Eq a),
      sep_assoc (Eq a) P Q, ← sep_assoc (Eq b) (Eq a) (P ⋆ Q), sep_comm (Eq b) (Eq a)]
  have hM1 : ((Eq a ⋆ Eq b) ⋆ (P ⋆ Q)) M := sep_cast hM hassoc
  rcases sep_iff.mp hM1 with ⟨mab, mpq, rfl, hd1, hab, hpq⟩
  rcases sep_iff.mp hab with ⟨_, _, rfl, hdab, rfl, rfl⟩
  refine ⟨hdab, ?_⟩
  have h2 : (Eq (a.union b) ⋆ (P ⋆ Q)) ((a.union b).union mpq) :=
    sep_iff.mpr ⟨a.union b, mpq, rfl, hd1, rfl, hpq⟩
  exact sep_cast h2 (sep_assoc _ _ _).symm

/-- Lift ANY `Target.FnSpecRo` (with arbitrary non-empty `ro.mem`!) to a plain `Target.FnSpec`
on `frameRoSpec ro S`. -/
theorem fnSpec_frameRoSpec_of_fnSpecRo {T : Target} {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {S : Spec as bs} {n : Nat}
    (hf : T.FnSpecRo h ro sym S n 0) :
    T.FnSpec h sym (frameRoSpec ro S) n 0 := by
  intro args m Q X ⟨m_mut, Q_mut, hsplit, hS, hQimp⟩ s ra R hargs hra hsp hm
  have hm' := sep_eq_union_reassoc hsplit hm
  refine eventually_weaken _ _ _ _ ?_ (hf args m_mut Q_mut (fun _ _ _ _ => False) hS s ra R
    hargs hra hsp hm')
  rintro st (⟨hpc, rets, m_mut', hQm, hrets, hrest, hms⟩ | ⟨_, _, _, _, hF, _⟩)
  · obtain ⟨hd, hms'⟩ := sep_unreassoc_eq hms
    refine Or.inl ⟨hpc, rets, ro.mem.union m_mut', ?_, hrets, hrest, hms'⟩
    exact hQimp rets (ro.mem.union m_mut')
      (sep_iff.mpr ⟨ro.mem, m_mut', rfl, hd, rfl, hQm⟩)
  · exact False.elim hF

/-- Recover `Target.FnSpecRo` (with non-empty `ro.mem`!) from a plain `Target.FnSpec` whose
contract holds on `m_mut.union ro.mem` with `Eq ro.mem` preserved in the postcondition. -/
theorem fnSpecRo_of_fnSpec_framed {T : Target} {h : T.mach.Host} {ro : RoState}
    {sym : Sym} {as bs : List Ty} {S_mut S_full : Spec as bs} {n : Nat}
    (hf : T.FnSpec h sym S_full n 0)
    (himp : ∀ args m_mut Q X, m_mut.inter ro.mem = ∅ → S_mut args m_mut Q X →
      S_full args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
        (fun _ _ _ _ => False)) :
    T.FnSpecRo h ro sym S_mut n 0 := by
  intro args m_mut Q X hS s ra R hargs hra hsp hm
  obtain ⟨hd, hm'⟩ := sep_unreassoc_eq hm
  have hdSym : m_mut.inter ro.mem = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd ⊢
    intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    exact hd k (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)
  have hunion : ro.mem.union m_mut = m_mut.union ro.mem := by
    apply ExtHashMap.ext_getElem?
    intro k
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases h1 : k ∈ m_mut
    · have h2 : k ∉ ro.mem := fun hr =>
        ExtHashMap.eq_empty_iff_forall_not_mem.mp hd k
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hr, h1⟩)
      rw [ExtHashMap.getElem?_eq_none h2, Option.none_or]
      cases hget : m_mut[k]? with
      | none => rw [ExtHashMap.mem_iff_isSome_getElem?, hget] at h1; cases h1
      | some v => simp
    · rw [ExtHashMap.getElem?_eq_none h1, Option.none_or]
      cases hget : ro.mem[k]? <;> simp
  rw [hunion] at hm'
  refine eventually_weaken _ _ _ _ ?_
    (hf args (m_mut.union ro.mem) (fun rets m' => (Q rets ⋆ Eq ro.mem) m')
      (fun _ _ _ _ => False) (himp args m_mut Q X hdSym hS) s ra R hargs hra hsp hm')
  rintro st (⟨hpc, rets, m_full', hQfull, hrets, hrest, hms⟩ | ⟨_, _, _, _, hF, _⟩)
  · rcases sep_iff.mp hQfull with ⟨m_mut', _, rfl, hd', hQm', rfl⟩
    have hsplit : (Eq ro.mem ⋆ Eq m_mut') (m_mut'.union ro.mem) := by
      have hd'Sym : ro.mem.inter m_mut' = ∅ := by
        rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hd' ⊢
        intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
        exact hd' k (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)
      have hcomm : m_mut'.union ro.mem = ro.mem.union m_mut' := by
        apply ExtHashMap.ext_getElem?
        intro k
        simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
        by_cases h1 : k ∈ ro.mem
        · have h2 : k ∉ m_mut' := fun hm' =>
            ExtHashMap.eq_empty_iff_forall_not_mem.mp hd' k
              (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hm', h1⟩)
          rw [ExtHashMap.getElem?_eq_none h2, Option.none_or]
          cases hget : ro.mem[k]? with
          | none => rw [ExtHashMap.mem_iff_isSome_getElem?, hget] at h1; cases h1
          | some v => simp
        · rw [ExtHashMap.getElem?_eq_none h1, Option.none_or]
          cases hget : m_mut'[k]? <;> simp
      rw [hcomm]
      exact sep_iff.mpr ⟨ro.mem, m_mut', rfl, hd'Sym, rfl, rfl⟩
    exact Or.inl ⟨hpc, rets, m_mut', hQm', hrets, hrest, sep_eq_union_reassoc hsplit hms⟩
  · exact False.elim hF

private theorem env_le_unframe_frameRo (ro : RoState) {Γ : Env}
    (hnoex : ∀ g a b xs m P E E', Γ g a b xs m P E → Γ g a b xs m P E') :
    Env.le Γ (unframeEnv ro.mem (frameRoEnv ro Γ)) := by
  intro f as bs xs m Q X hΓ hdisj
  have hdisjSym : ro.mem.inter m = ∅ := by
    rw [ExtHashMap.eq_empty_iff_forall_not_mem] at hdisj ⊢
    intro k hk; rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    exact hdisj k (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hk.2, hk.1⟩)
  have hcomm : m.union ro.mem = ro.mem.union m := by
    apply ExtHashMap.ext_getElem?
    intro k
    simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    by_cases h1 : k ∈ ro.mem
    · have h2 : k ∉ m := fun hm =>
        ExtHashMap.eq_empty_iff_forall_not_mem.mp hdisj k
          (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hm, h1⟩)
      rw [ExtHashMap.getElem?_eq_none h2, Option.none_or]
      cases hget : ro.mem[k]? with
      | none => rw [ExtHashMap.mem_iff_isSome_getElem?, hget] at h1; cases h1
      | some v => simp
    · rw [ExtHashMap.getElem?_eq_none h1, Option.none_or]
      cases hget : m[k]? <;> simp
  refine ⟨m, Q, ?_, hnoex f as bs xs m Q X _ hΓ, fun rets m' hm' =>
    sep_cast hm' (sep_comm _ _)⟩
  rw [hcomm]
  exact sep_iff.mpr ⟨ro.mem, m, rfl, hdisjSym, rfl, rfl⟩

/-- Knaster-Tarski frame rule for acyclic `Env.semScc` (`<= std3`). -/
private theorem env_semScc_frame_ro (r : Mem 64) (M : Module) (hwf : ∀ f ∈ M.fns, f.Wf)
    {Γext₁ Γext₂ : Env} (hext : Env.le Γext₁ (unframeEnv r Γext₂)) :
    Env.le (Env.semScc M Γext₁) (unframeEnv r (Env.semScc M Γext₂)) := by
  refine Env.lfp_le (Φ := Env.sccOp M Γext₁) (G := unframeEnv r (Env.semScc M Γext₂)) ?_
  rintro f as bs xs m Q X ⟨hsig, fn, hfn, hnm, ha, hr, hwp⟩ hdisj
  have hfix : Env.semScc M Γext₂ = Env.sccOp M Γext₂ (Env.semScc M Γext₂) :=
    Env.lfp_fix (sccOp_mono M Γext₂)
  rw [hfix]
  refine ⟨hsig, fn, hfn, hnm, ha, hr, ?_⟩
  have hwpF := Func.wp_frame (r := r)
    (Γ₁ := Env.sccStep M (unframeEnv r (Env.semScc M Γext₂)) Γext₁)
    (Γ₂ := Env.sccStep M (Env.semScc M Γext₂) Γext₂)
    (fun g as' bs' args m₁ P E hd hc => by
      rcases hc with ⟨h1, hrec⟩ | ⟨h2, he⟩
      · exact Or.inl ⟨h1, hrec hd⟩
      · exact Or.inr ⟨h2, hext g as' bs' args m₁ P E he hd⟩)
    (hwf fn hfn) hdisj hwp
  cases ha; cases hr; exact hwpF

/-- Knaster-Tarski frame rule for budget-indexed `BudgetEnv.semScc` (`<= std3`). -/
private theorem budgetEnv_semScc_frame_ro (r : Mem 64) (M : BudgetModule)
    (hwf : ∀ bfn ∈ M.fns, bfn.toFn.Wf)
    {Γext₁ Γext₂ : Env} (hext : Env.le Γext₁ (unframeEnv r Γext₂)) :
    BudgetEnv.le (BudgetEnv.semScc M Γext₁)
      (fun sb => unframeEnv r (BudgetEnv.semScc M Γext₂ sb)) := by
  refine BudgetEnv.lfp_le (Φ := BudgetEnv.sccOp M Γext₁)
    (G := fun sb => unframeEnv r (BudgetEnv.semScc M Γext₂ sb)) ?_
  rintro sb f as bs xs m Q X ⟨bfn, hbfn, hnm, ha, hr, hmax, hmin, hwp⟩ hdisj
  have hfix := BudgetEnv.semScc_fix M Γext₂
  rw [hfix]
  refine ⟨bfn, hbfn, hnm, ha, hr, hmax, hmin, ?_⟩
  have hwpF := Func.wp_frame (r := r)
    (Γ₁ := BudgetEnv.callSlot M bfn (BudgetEnv.const Γext₁)
      (fun sb' => unframeEnv r (BudgetEnv.semScc M Γext₂ sb')) sb)
    (Γ₂ := BudgetEnv.callSlot M bfn (BudgetEnv.const Γext₂) (BudgetEnv.semScc M Γext₂) sb)
    (fun g as' bs' args m₁ P E hd hc => by
      rcases hc with ⟨h1, hrec⟩ | ⟨h2, he⟩
      · exact Or.inl ⟨h1, hrec hd⟩
      · exact Or.inr ⟨h2, hext g as' bs' args m₁ P E he hd⟩)
    (hwf bfn hbfn) hdisj hwp
  cases ha; cases hr; exact hwpF

private theorem chunk_frame_ro {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (r : Mem 64) (c : Chunk T lt exits nX) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env}
    (hwfC : ∀ f ∈ c.fns, f.Wf) (hle : Env.le Γ₁ (unframeEnv r Γ₂)) :
    Env.le (c.sem extSigs Γ₁) (unframeEnv r (c.sem extSigs Γ₂)) := by
  cases c with
  | acyc m =>
    rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
    · exact Or.inl ⟨h1, env_semScc_frame_ro r _ hwfC hle f as bs xs m0 Q X hrec hdisj⟩
    · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩
  | recBudgetSCC _ bfs _ maxB exportBounds _ =>
    have hwfB : ∀ bfn ∈ bfs, bfn.toFn.Wf := fun bfn hb =>
      hwfC bfn.toFn (List.mem_map_of_mem hb)
    rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
    · exact Or.inl ⟨h1, budgetEnv_semScc_frame_ro r _ hwfB hle _ f as bs xs m0 Q X hrec hdisj⟩
    · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩

/-- Universal frame rule for `LinkedCertScc.sem` (`semChunks`): lifts unmodified `LinkedCertScc`
across ANY non-empty `.data.rel.ro` `ro.mem`! -/
theorem semChunks_frame_ro {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (r : Mem 64) :
    ∀ (chunks : List (Chunk T lt exits nX)) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env},
      (∀ f ∈ sccChunksFns chunks, f.Wf) →
      Env.le Γ₁ (unframeEnv r Γ₂) →
      Env.le (semChunks extSigs Γ₁ chunks) (unframeEnv r (semChunks extSigs Γ₂ chunks))
  | [], _, _, _, _, hle => hle
  | c :: cs, extSigs, _, _, hwf, hle =>
    semChunks_frame_ro r cs (c.fns.map Fn.sig ++ extSigs)
      (fun f hf => hwf f (List.mem_append_right _ hf))
      (chunk_frame_ro r c extSigs (fun f hf => hwf f (List.mem_append_left _ hf)) hle)

/-- Universal frame rule for `LinkedCertSccTables.sem` (`semChunksTables`): lifts unmodified
`lkSfTcX64SccCert` & `lkSfTcX64PlainSccCert` across ANY non-empty `.data.rel.ro` `ro.mem`! -/
theorem semChunksTables_frame_ro {T : Target} {lt : LegalTarget} {tables : List CallTable}
    {exits : List Sym} {nX : Nat} (r : Mem 64) :
    ∀ (chunks : List (ChunkTables T lt tables exits nX)) (extSigs : List SigEntry) {Γ₁ Γ₂ : Env},
      (∀ f ∈ sccChunksFnsTables chunks, f.Wf) →
      Env.le Γ₁ (unframeEnv r Γ₂) →
      Env.le (semChunksTables extSigs Γ₁ chunks) (unframeEnv r (semChunksTables extSigs Γ₂ chunks))
  | [], _, _, _, _, hle => hle
  | c :: cs, extSigs, _, _, hwf, hle => by
    have hwfC : ∀ f ∈ c.fns, f.Wf := fun f hf => hwf f (List.mem_append_left _ hf)
    have hwfCs : ∀ f ∈ sccChunksFnsTables cs, f.Wf := fun f hf =>
      hwf f (List.mem_append_right _ hf)
    refine semChunksTables_frame_ro r cs (c.fns.map Fn.sig ++ extSigs) hwfCs ?_
    cases c with
    | legacy lc _ =>
      exact chunk_frame_ro r lc extSigs hwfC hle
    | acyc m =>
      rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
      · exact Or.inl ⟨h1, env_semScc_frame_ro r _ hwfC hle f as bs xs m0 Q X hrec hdisj⟩
      · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩
    | recBudgetSCC _ bfs _ maxB exportBounds _ =>
      have hwfB : ∀ bfn ∈ bfs, bfn.toFn.Wf := fun bfn hb =>
        hwfC bfn.toFn (List.mem_map_of_mem hb)
      rintro f as bs xs m0 Q X (⟨h1, hrec⟩ | ⟨h2, he⟩) hdisj
      · exact Or.inl ⟨h1, budgetEnv_semScc_frame_ro r _ hwfB hle _ f as bs xs m0 Q X hrec hdisj⟩
      · exact Or.inr ⟨h2, hle f as bs xs m0 Q X he hdisj⟩

private theorem xpost_false_sep_eq (r : Mem 64) :
    (fun (g : Sym) (cs : List Ty) (ys : Tup Val cs) (m' : Mem 64) =>
      ((fun _ _ _ _ => False) g cs ys ⋆ Eq r) m') = (fun _ _ _ _ => False) := by
  funext _ _ _ _; apply propext
  exact ⟨fun h => by rcases sep_iff.mp h with ⟨_, _, _, _, hF, _⟩; exact hF, False.elim⟩

/-! ## 6. End-to-End 2-Pass `byteSemRoRel` Realization (`bins = [bvSolveVerifiedBin]`) -/

/-- Lift `bvSolveNativeCert` (`483` fns, `maxBound = 2048 B`) at infix offset `k₀` onto any
x86-64 host with non-empty `.data.rel.ro` (`ro : RoState`), delivering `nativeBinRcSpec
bvSolveVerifiedBin` within `4096 B` (`≤ lkSfNbX64Ctx.indBudget`) from non-vacuous `rc`-only
8-byte-aligned placement independence (`NativeBinAlignedSlabIndep`)! -/
theorem bvSolve_fnSpecRo_of_infix
    {h : x64Target.mach.Host} {ro : RoState} {k₀ : Nat}
    (hc : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) k₀)
    (hu : x64Target.LabelsUnique h)
    (hpoly : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc) :
    x64Target.FnSpecRo h ro "bv_solve_bytes_buf" (nativeBinRcSpec bvSolveVerifiedBin) 4096 0 := by
  obtain ⟨Γ, hmodOk, hcoreWp⟩ :=
    nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin hpoly bvSolveBufFn_mem_unit
  let U' : QbeUnit := ⟨bvSolveBufUnit.mod, Γ, hmodOk⟩
  have hfn := (NativeBvSolve.bvSolveNativeCert.fnSpec h U'.bodyEnv k₀ hc hu
    (moduleOk_parts hmodOk).1 (fun f hf => U'.fn_wf hf) (fun f hf => U'.bodyEnv_wp hf)
    (fun _ hx => nomatch hx)
    ⟨(fun _ hx => nomatch hx), (fun _ hx => nomatch hx)⟩
    (fun _ hx => nomatch hx) bvSolveBufFn_mem_unit).2
  have hsig : ("bv_solve_bytes_buf", qbe3Sig, [i64]) ∈ bvSolveBufUnit.mod.sigs :=
    List.mem_append_left _ (List.mem_map_of_mem (f := Fn.sig) bvSolveBufFn_mem_unit)
  have hlegAs : x64LegalTarget.legalSig qbe3Sig = qbe3Sig := rfl
  have hlegRs : x64LegalTarget.legalSig [i64] = [i64] := rfl
  have hsrc := fnSpec_of_legalEnv_legalSig_eq hlegAs hlegRs hsig hfn
  have hcoreSpec : x64Target.FnSpec h "bv_solve_bytes_buf"
      (nativeBinRcSpecCore bvSolveVerifiedBin)
      (NativeBvSolve.bvSolveNativeCert.bound "bv_solve_bytes_buf") 0 := by
    refine Target.FnSpec.of_spec x64Target hsrc fun xs m Q X hcore => ?_
    have hwp : Func.wp U'.env bvSolveBufFn.body xs m Q (fun _ _ _ _ => False) :=
      hcoreWp xs m Q (fun _ _ _ _ => False) hcore
    have hns : U'.nativeSpec "bv_solve_bytes_buf"
        [.ptr 0, .len 0, .ptr 1, .len 1, .scratchPtr 0, .scratchLen 0] xs m Q X :=
      ⟨bvSolveBufFn.body, bvSolveBufFn_mem_unit, hwp⟩
    obtain ⟨_, _, hΓ⟩ := QbeUnit.bodyEnv_of_nativeSpec hns
      (fun g cs ys m' => X g (x64LegalTarget.legalSig cs) (encodeTup x64LegalTarget cs ys) m')
    exact hΓ
  have hroCore : x64Target.FnSpecRo h ro "bv_solve_bytes_buf"
      (nativeBinRcSpecCore bvSolveVerifiedBin) 4096 0 :=
    (Target.FnSpecRo.of_fnSpec x64Target hcoreSpec).mono_bound
      (Nat.le_trans (NativeBvSolve.bvSolveNativeCert.bound_le_max "bv_solve_bytes_buf") (by omega))
      (by change 4096 + 8 ≤ 2 ^ 64; omega)
  exact fnSpecRo_nativeBinRcSpec_of_core hroCore

/-- Combined Mode-V + parametric `NativeBinCb` Layer-1b indirect-call `CodeSpecEnv` supporting
BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb` simultaneously (`0` extra assumptions!). -/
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

private theorem isInfixAt_7 {α : Type _} {c1 c1b c2 c3a c3b cnb cbv tail p : List α}
    (hp : p = ((((((c1 ++ c1b) ++ c2) ++ c3a) ++ c3b) ++ cnb) ++ cbv) ++ tail) :
    c1.IsInfixAt p 0 ∧
    c1b.IsInfixAt p c1.length ∧
    c2.IsInfixAt p (c1.length + c1b.length) ∧
    c3a.IsInfixAt p (c1.length + (c1b.length + c2.length)) ∧
    c3b.IsInfixAt p (c1.length + (c1b.length + (c2.length + c3a.length))) ∧
    cnb.IsInfixAt p (c1.length + (c1b.length + (c2.length + (c3a.length + c3b.length)))) ∧
    cbv.IsInfixAt p
      (c1.length + (c1b.length + (c2.length + (c3a.length + (c3b.length + cnb.length))))) := by
  have hpR : p = c1 ++ (c1b ++ (c2 ++ (c3a ++ (c3b ++ (cnb ++ (cbv ++ tail)))))) := by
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
        (list_isInfixAt_self_prefix _ _))))),
    list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_append_right
      (list_isInfixAt_append_right (list_isInfixAt_append_right (list_isInfixAt_append_right
        (list_isInfixAt_self_prefix _ _))))))⟩

/-- Shared Pass-1 realization of BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb` (`≤ 8192 B`)
on a single closed `1398`-fn x86-64 host with NON-EMPTY `.data.rel.ro` (`ro.mem ≠ ∅`)! -/
private theorem lkSfNbX64_pass1_both
    {h : x64Target.mach.Host} {ro : RoState}
    {Γplain Γnb Γ : RoState → Env} {Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv}
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
      ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin]) g.body xs m P E)
    (hnbExtAgree : ∀ p ∈ lkSfNbX64Ext0,
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hAddrs : LkSfCodeAddrsNonNull ro)
    (hlblUniq : x64Target.LabelsUnique h)
    (hroOk : x64Target.RoAddrOk h ro) (hcaOk : x64Target.CodeAddrOk h ro)
    {k1 k1b k2 k3a k3b knb kbv : Nat}
    (hinf1 : lkSfRtX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1)
    (hinf1b : lkSfAccX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog h) k1b)
    (hinf2 : lkSfTcX64SccCert.code.IsInfixAt ((targetNoPostPair x64Target).mach.prog h) k2)
    (hinf3a : lkSfIndX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog h) k3a)
    (hinf3b : lkSfAdX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog h) k3b)
    (hinfNb : lkSfNbX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog h) knb)
    (hinfBv : NativeBvSolve.bvSolveNativeCert.code.IsInfixAt (x64Target.mach.prog h) kbv)
    (hcsMv : x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψmv ro) 1024 0)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc) :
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
  have hinf1bPlain :
      lkSfAccX64PlainCert.code.IsInfixAt ((targetNoPostPair x64Target).mach.prog h) k1b :=
    lkSfAccX64PlainCert_code_eq_acc ▸ hinf1b
  have hL1bPlainSpec : ∀ f ∈ lkSfAccHookMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 1536 0 := fun f hf => by
    have h1bp := (directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup
      (hwp.hL1bPlain ro hconf1b hAddrs) hinf1bPlain hlblUniq
      (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk (fun _ => codeSpecOk_lkSfBot)
      hL1bPlainExt lkSfX64_hExt1bEq lkSfX64_hExt1bDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1bp).mono_bound
      (lkSfAccX64PlainCert.bound_le_max f.name) (by change 1536 + 8 ≤ 2 ^ 64; omega)
  -- Layer 2 Plain lifted across NON-EMPTY `.data.rel.ro` `ro.mem` via `frameRoSpec` +
  -- `semChunksTables_frame_ro`!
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
    have hfn : x64Target.FnSpec h p.1.1 (frameRoEnv ro (Γplain ro) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
      fnSpec_frameRoSpec_of_fnSpecRo hbase
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs hfn)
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
    have h2 := targetNoPostPair_fnSpecGen_iff.mp h2raw
    obtain ⟨has, hrs⟩ := lkSfTcX64PlainBudgetMod_leg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs h2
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
        rw [xpost_false_sep_eq ro.mem] at hfr
        exact hfr
    exact h2ro.mono_bound (lkSfTcX64PlainSccCert.bound_le_max f.name)
      (by change 7168 + 8 ≤ 2 ^ 64; omega)
  obtain ⟨preS, sufS, hSyncEq⟩ := lkSfSyncX64PlainCert_sub
  have hinfSync : lkSfSyncX64PlainCert.code.IsInfixAt
      ((targetNoPostPair x64Target).mach.prog h) (k3a + preS.length) :=
    list_isInfixAt_of_split hSyncEq hinf3a
  have hSyncExt : ∀ p ∈ lkSfSyncX64PlainExt0,
      lkSfAdX64Targ.FnSpecRo h ro p.1.1 (Γplain ro p.1.1 p.1.2.1 p.1.2.2) p.2 0 := by
    intro p hp
    obtain ⟨⟨f, hf, hnm, ha, hr, hble⟩, hfitB⟩ := lkSfX64_hExtSyncMem p hp
    rw [← hnm, ← ha, ← hr]
    exact targetNoPostPair_fnSpecRo_iff.mpr ((hL2PlainSpec f hf).mono_bound hble hfitB)
  have hSyncSpec : ∀ f ∈ lkSfSyncMod.fns,
      x64Target.FnSpecRo h ro f.name (Γplain ro f.name f.as f.rs) 7424 0 := fun f hf => by
    have hsy := (directCertGen_fnSpecGen_of_fnsOk lkSfSyncX64PlainCert lkSfSyncMod_fns_nodup
      (hwp.hSyncPlain ro hconfSync hAddrs) hinfSync hlblUniq
      (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk (fun hci => nomatch hci)
      hSyncExt lkSfX64_hExtSyncEq lkSfX64_hExtSyncDisj hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp hsy).mono_bound
      (lkSfSyncX64PlainCert.bound_le_max f.name) (by change 7424 + 8 ≤ 2 ^ 64; omega)
  -- Mode-V callback (`lk_sf_mode_v_cb ≤ 8192`)
  obtain ⟨preM, sufM, hMvEq⟩ := lkSfModeVX64Cert_sub
  have hinfMv : lkSfModeVX64Cert.code.IsInfixAt
      ((targetNoPostPair x64Target).mach.prog h) (k3b + preM.length) :=
    list_isInfixAt_of_split hMvEq hinf3b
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
    (hwp.hModeV ro hconfMv hAddrs) hinfMv hlblUniq
    (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk (fun _ => hcsMv')
    hMvExt lkSfX64_hExtModeVEq lkSfX64_hExtModeVDisj lk_sf_mode_v_cb_mem_modeVMod).2
  have hMvOut : x64Target.FnSpecRo h ro "lk_sf_mode_v_cb"
      (Γplain ro "lk_sf_mode_v_cb" [i64, i64, i64, i64] [i64]) 8192 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp hmvRaw).mono_bound
      lkSfModeVX64_bound_le_ind1b (by change 8192 + 8 ≤ 2 ^ 64; omega)
  -- Parametric `NativeBinCb` (`≤ 8192 B`), calling `bv_solve_bytes_buf` (`≤ 4096 B`)!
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
  have hBvSpec : x64Target.FnSpecRo h ro "bv_solve_bytes_buf"
      (nativeBinRcSpec bvSolveVerifiedBin) 4096 0 :=
    bvSolve_fnSpecRo_of_infix hinfBv hlblUniq hpolyBv
  have hcsNb : lkSfAdX64Targ.CodeSpecOk h ro (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
      lkSfNbX64Ctx.indBudget 0 := by
    refine targetNoPostPair_codeSpecOk_iff.mpr
      (codeSpecOk_lkSfNativeBins (bins := [bvSolveVerifiedBin]) hcaOk fun b hb => ?_)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    subst hb
    exact hBvSpec
  have hnbRaw := (directCertGen_fnSpecGen_of_fnsOk lkSfNbX64Cert lkSfNativeBin_fns_nodup
    hwpNb hinfNb hlblUniq (Target.TablesOk_nil lkSfAdX64Targ h) hroOk hcaOk
    (fun _ => hcsNb) hNbExt lkSfNbX64_hExtEq lkSfNbX64_hExtDisj
    lk_sf_native_bin_cb_mem_mod).2
  have hNbOut : x64Target.FnSpecRo h ro "lk_sf_native_bin_cb"
      (Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64]) 8192 0 :=
    (targetNoPostPair_fnSpecRo_iff.mp hnbRaw).mono_bound
      lkSfNbX64_cb_bound_le_pass1.1 (by change 8192 + 8 ≤ 2 ^ 64; omega)
  exact ⟨hMvOut, hNbOut⟩

/-- **Pass-1 `lk_sf_native_bin_cb` Realization Theorem (`≤ 8192 ≤ 10240 B`, `<= std3`):**
On any built `1398`-fn `RoCodeImage`, at every 4 KiB-aligned non-wrapping `baseAddr`,
`lk_sf_native_bin_cb` realizes `Γnb ro` within Pass-1 stack budget `8192 B` with
`bv_solve_bytes_buf` (`≤ 2048 ≤ 4096 B`) dispatched through `codeSpecOk_lkSfNativeBins` and
non-null code-address witnesses for ALL 13 SingleFile callbacks + `"lk_sf_native_bin_cb"` +
`"bv_solve_bytes_buf"` (`LkSfNbCodeAddrsNonNull ro`) preserved into `hwpNb`! -/
theorem lkSfNativeBinX64_cb_fnSpecRo
    (img : RoCodeImage) (hbuilt : lkSfNbX64Built img)
    (Γplain Γnb Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ ro, RoConformsAt lkSfNbModWithBvSolve ro → LkSfNbCodeAddrsNonNull ro →
      ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
        ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            g.body xs m P E)
    (hnbExtAgree : ∀ ro p, p ∈ lkSfNbX64Ext0 →
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    (hcsMv : ∀ baseAddr : Int64, baseAddr.toUInt64.toNat % 4096 = 0 →
      baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64 →
      let h := x64RoHostOfBuild {} lkSfNbRoExports lkSfNbAllX64Code bvSolveTableRoDefs
        img hbuilt.1 baseAddr
      let ro := img.roStateAtWith baseAddr (fun _ => none)
      x64Target.CodeAddrOk h ro →
      x64Target.FnSpecRo h ro "lk_sf_corevm_exec_cb"
        (Γplain ro "lk_sf_corevm_exec_cb" [i64, i64, i64, i64, i64, i64] [i32]) 1024 0 →
      x64Target.CodeSpecOk h ro (Ψmv ro) 1024 0)
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfNbRoExports lkSfNbAllX64Code bvSolveTableRoDefs
      img hbuilt.1 baseAddr
    let ro := img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecRo h ro "lk_sf_native_bin_cb"
      (Γnb ro "lk_sf_native_bin_cb" [i64, i64, i64, i64] [i64]) 8192 0 := by
  intro h ro
  have hbuildOk := x64_roHostBuildOk {} lkSfNbRoExports lkSfNbAllX64Code bvSolveTableRoDefs
    img hbuilt.1 lkSfNbAllX64Code_noBareRel
  obtain ⟨⟨tail, hprog⟩, hlblUniq, hroOk, hcaOk⟩ := hbuildOk.host_loaded baseAddr halign hfit
  have ⟨hAddrs, hCbAddr, hBvAddr, hconfNb, _⟩ :=
    ro_codeAddrs_and_table_of_built hbuilt baseAddr halign hfit
  have hNbAddrs : LkSfNbCodeAddrsNonNull ro := ⟨hAddrs, hCbAddr, hBvAddr⟩
  let c1 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1b : List x64Target.Directive := lkSfAccX64Cert.code
  let c2 : List x64Target.Directive := lkSfTcX64SccCert.code
  let c3a : List x64Target.Directive := lkSfIndX64Cert.code
  let c3b : List x64Target.Directive := lkSfAdX64Cert.code
  let cnb : List x64Target.Directive := lkSfNbX64Cert.code
  let cbv : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  have hprog7 : x64Target.mach.prog h =
      ((((((c1 ++ c1b) ++ c2) ++ c3a) ++ c3b) ++ cnb) ++ cbv) ++ tail := by
    rw [hprog, lkSfNbAllX64Code_eq_certs]; rfl
  obtain ⟨hinf1, hinf1b, hinf2, hinf3a, hinf3b, hinfNb, hinfBv⟩ := isInfixAt_7 hprog7
  exact (lkSfNbX64_pass1_both hwp (hwpNb ro hconfNb hNbAddrs) (hnbExtAgree ro)
    hAddrs hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf3a hinf3b hinfNb hinfBv
    (hcsMv baseAddr halign hfit) hpolyBv).2

/-- **Master End-to-End 2-Pass `Amd64.Native.byteSemRoRel` Realization (`1398` fns, `<= std3`):**
Statically links `SingleFile` (`899` fns) + `lkSfNativeBinMod` (`16` fns, Pass-1 `≤ 8192 B`,
inner `indBudget := 4096 B`) + `bvSolveNativeCert` (`483` fns, `≤ 2048 B`) into ONE closed x86-64
`RoCodeImage` with relocated `.data.rel.ro` dispatch table (`bvSolveTableRoDefs`), lifting ALL 5
Pass-2 SingleFile stages (including Layer-2 `lkSfTcX64SccCert` across NON-EMPTY `ro.mem` via
`frameRoSpec` + `semChunks_frame_ro`, Pass-2 bound `≤ 32,768 B = maxNativeStack`) onto REAL
`Amd64.Native.byteSemRoRel`!

`lkSfModeVAndNbCodeSpec Γplain Γnb` supplies BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb`
constructively (`0` extra `CodeSpecOk` assumptions!) while threading `LkSfNbCodeAddrsNonNull ro`
(all 13 SingleFile callbacks + `"lk_sf_native_bin_cb"` + `"bv_solve_bytes_buf"`) and
`RoConformsAt lkSfNbModWithBvSolve ro` directly into BOTH `hwpNb` and `hbodySpec`! -/
public theorem lkSfNativeBinX64_spec_byteSemRoRel
    (img : RoCodeImage) (hbuilt : lkSfNbX64Built img)
    (Γplain Γnb Γ : RoState → Env)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (lkSfModeVAndNbCodeSpec Γplain Γnb)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hwpNb : ∀ ro, RoConformsAt lkSfNbModWithBvSolve ro → LkSfNbCodeAddrsNonNull ro →
      ∀ g ∈ lkSfNativeBinMod.fns, g.Wf ∧
        ∀ xs m P E, Γnb ro g.name g.as g.rs xs m P E →
          Func.wpRoInd ro (Γnb ro) (lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin])
            g.body xs m P E)
    (hnbExtAgree : ∀ ro p, p ∈ lkSfNbX64Ext0 →
      ∀ xs m Q X, Γnb ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X →
        Γplain ro p.1.1 p.1.2.1 p.1.2.2 xs m Q X)
    (hpolyBv : ∀ (b0 b1 : ByteArray) (workCap : Nat),
      Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1
        (zeroByteArray workCap) →
      ∃ rc : UInt64, NativeBinAlignedSlabIndep bvSolveVerifiedBin b0 b1 workCap rc)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfNbRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfNbModWithBvSolve ro → LkSfNbCodeAddrsNonNull ro →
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
  have hbuildOk := x64_roHostBuildOk {} lkSfNbRoExports lkSfNbAllX64Code bvSolveTableRoDefs
    img hbuilt.1 lkSfNbAllX64Code_noBareRel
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
  let h := x64RoHostOfBuild {} lkSfNbRoExports lkSfNbAllX64Code bvSolveTableRoDefs
    img hbuilt.1 baseAddr
  let ro := img.roStateAtWith baseAddr (fun _ => none)
  have ⟨hAddrs, hCbAddr, hBvAddr, hconfNb, _⟩ :=
    ro_codeAddrs_and_table_of_built hbuilt baseAddr halign hfit
  have hNbAddrs : LkSfNbCodeAddrsNonNull ro := ⟨hAddrs, hCbAddr, hBvAddr⟩
  have hconf1 : RoConformsAt lkSfRtLiveMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconf1b : RoConformsAt lkSfAccHookMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconf3a : RoConformsAt lkSfIndLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  have hconfAd : RoConformsAt lkSfAdLayerMod ro := roConformsAt_of_rodata_nil rfl ro
  let c1 : List x64Target.Directive := lkSfRtX64Cert.code
  let c1b : List x64Target.Directive := lkSfAccX64Cert.code
  let c2 : List x64Target.Directive := lkSfTcX64SccCert.code
  let c3a : List x64Target.Directive := lkSfIndX64Cert.code
  let c3b : List x64Target.Directive := lkSfAdX64Cert.code
  let cnb : List x64Target.Directive := lkSfNbX64Cert.code
  let cbv : List x64Target.Directive := NativeBvSolve.bvSolveNativeCert.code
  have hprog7 : x64Target.mach.prog h =
      ((((((c1 ++ c1b) ++ c2) ++ c3a) ++ c3b) ++ cnb) ++ cbv) ++ tail := by
    rw [hprog, lkSfNbAllX64Code_eq_certs]; rfl
  obtain ⟨hinf1, hinf1b, hinf2, hinf3a, hinf3b, hinfNb, hinfBv⟩ := isInfixAt_7 hprog7
  -- Pass 1: realize BOTH `lk_sf_mode_v_cb` AND `lk_sf_native_bin_cb` (`≤ 8192 B`)!
  obtain ⟨hMv, hNb⟩ := lkSfNbX64_pass1_both hwp (hwpNb ro hconfNb hNbAddrs) (hnbExtAgree ro)
    hAddrs hlblUniq hroOk hcaOk hinf1 hinf1b hinf2 hinf3a hinf3b hinfNb hinfBv
    (fun hca hcv => lkSf_csMv_of_singleton hca hcv) hpolyBv
  -- Pass 2 Stage 1 (`L1`, `≤ 1280 B`)
  have hL1Spec : ∀ f ∈ lkSfRtLiveMod.fns,
      x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) 1280 0 := fun f hf => by
    have h1 := (directCertGen_fnSpecGen_of_fnsOk lkSfRtX64Cert lkSfRtX64_fns_nodup
      (hwp.hL1 ro hconf1 hAddrs) hinf1 hlblUniq
      (Target.TablesOk_nil lkSfRtX64Targ h) hroOk hcaOk (fun hci => nomatch hci)
      (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) (fun _ hx => nomatch hx) hf).2
    exact (targetNoPostPair_fnSpecRo_iff.mp h1).mono_bound (lkSfRtX64Cert.bound_le_max f.name)
      (by change 1280 + 8 ≤ 2 ^ 64; omega)
  -- Pass 2 Stage 1b (`L1b`, `indBudget := 8192 B`, dispatching to `mode_v_cb` & `native_bin_cb`!)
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
  -- Pass 2 Stage 2 (`L2`, `≤ 18432 B` lifted across NON-EMPTY `.data.rel.ro` `ro.mem`!)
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
    have hfn : x64Target.FnSpec h p.1.1 (frameRoEnv ro (Γ ro) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
      fnSpec_frameRoSpec_of_fnSpecRo hbase
    exact targetNoPostPair_fnSpecGen_iff.mpr
      (fnSpec_legalEnv_restrict_of_id (fun _ _ _ _ _ _ _ _ h => h) huniq has hrs hfn)
  have hL2WfChunks : ∀ f ∈ sccChunksFnsTables lkSfTcX64SccCert.chunks, f.Wf := fun f hf =>
    lkSfTcX64BudgetMod_wf f (lkSfTcX64SccCert.fns_eq ▸ hf)
  have hL2Spec : ∀ f ∈ lkSfTcX64BudgetMod.toModule.fns,
      x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs) 18432 0 := fun f hf => by
    have h2raw := (lkSfTcX64SccCert.fnSpec h (frameRoEnv ro (Γ ro)) _ hinf2 hlblUniq
      lkSfX64_hExtSigs2Nodup lkSfX64_hL2DisjExt lkSfTcX64BudgetMod_wf hL2Ext lkSfX64_hExt2Eq
      (fun _ hx => nomatch hx) (Target.TablesOk_nil (targetNoPostPair x64Target) h) hf).2
    have h2 := targetNoPostPair_fnSpecGen_iff.mp h2raw
    obtain ⟨has, hrs⟩ := lkSfTcX64BudgetMod_leg f hf
    have h2src := fnSpec_of_legalEnv_onlyFn has hrs h2
    have h2ro : x64Target.FnSpecRo h ro f.name (Γ ro f.name f.as f.rs)
        (lkSfTcX64SccCert.bound f.name) 0 :=
      fnSpecRo_of_fnSpec_framed h2src fun xs m_mut Q X hdisj hΓ => by
        have hsem : lkSfTcX64SccCert.sem (Γ ro) f.name f.as f.rs xs m_mut Q
            (fun _ _ _ _ => False) :=
          hwp.hL2Ref ro hconfAd hAddrs f hf xs m_mut Q _ (hwp.hnoex ro _ _ _ _ _ _ _ _ hΓ)
        have hfr := semChunksTables_frame_ro ro.mem lkSfTcX64SccCert.chunks lkSfTcX64ExtSigs
          hL2WfChunks (env_le_unframe_frameRo ro (hwp.hnoex ro))
          f.name f.as f.rs xs m_mut Q (fun _ _ _ _ => False) hsem hdisj
        rw [xpost_false_sep_eq ro.mem] at hfr
        exact hfr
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
  -- Pass 2 Stage 3b (`L3b`, `≤ 32768 B = maxNativeStack`)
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
      (hbodySpec ro hconfNb hNbAddrs ins hdom inB scrB hin hscr hnwi hnws m hm hdisj)⟩

/-! ## 7. Verified Multi-Binary `LinkedCert.append` Extension Point (`cecUnit` + `ariscaUnit` +
`shippedAriscaWasmUnit`)

Because `lk_sf_native_bin_cb` and `NativeBinWp` are **100% parametric** over ANY `bins : List
VerifiedNativeBin` and ANY `.data.rel.ro` dispatch table emitted by `mkNativeBinRodataDefs`, adding
further verified binaries requires **ZERO edits or recompilation** of `SingleFile` (`899` fns) or
`lkSfNativeBinMod` (`16` fns):

1. **`cecUnit` (`cec_check_bytes`, `bound = 2072 ≤ 4096 B`):**
   `bvSolveNativeCert = (KLinked.kbCoreCert.append KEntry.kEntryLC).append bvSolveBufWrapCert` and
   `Cec.Build.Amd64.Linked.cecCert = KLinked.kbCoreCert.append Core.cecCoreLC` share the EXACT same
   `481`-fn Kissat+Bitblast core `KLinked.kbCoreCert`! Thus appending `Core.cecCoreLC` (`39` `cec_*`
   fns) directly onto `bvSolveNativeCert` via `LinkedCert.append` deduplicates all `481` core
   functions with ZERO duplicate symbols and `maxBound = Nat.max 2048 4096 = 4096 B ≤
   lkSfNbX64Ctx.indBudget`!
2. **`ariscaUnit` (`arisca_check_bytes`, `44` unique fns sharing `u64_mul128` from `kbCoreCert`,
   `bound = 784 ≤ 2048 B`):**
   `ariscaDedupMod` (`ariscaDedupFns`, `44` fns with `externs = [("u64_mul128", [i64, i64],
   [i64, i64])]`) is proven symbol-disjoint from `lkSfFullMod ++ lkSfNativeBinMod ++
   bvSolveBufUnit.mod ++ cecCoreModule` (`1481` pairwise-distinct total symbols in
   `multi1481_namesNodup`), and `bvSolvePlusCec_append_arisca_recipe` proves the conditional
   `LinkedCert.append` recipe producing a closed `566`-fn multi-solver `LinkedCert`
   (`maxBound = 4096 B ≤ lkSfNbX64Ctx.indBudget`) exporting `bv_solve_bytes_buf`, `cec_check_bytes`,
   and `arisca_check_bytes` simultaneously!
3. **`shippedAriscaWasmUnit` (`bv_solve_bytes_arisca_native`, `425` fns = `310` Wasm guest + `115`
   host):**
   Its host reuses `ariscaModule` (`45` fns) and `bbCoreFns` (already inside `kbCoreCert`), so
   deduplicating those shared chunks appends only the `310` Wasm guest functions
   (`GuestAll.guestX64Code`, `bound = 6288 B`) + unique host wrappers (`fullHostFns ++
   bvAriscaModule.fns ++ artSolverNativeFns`), and adds a 4th `40` B entry to
   `mkNativeBinRodataDefs`!
-/

/-- Combined `bv_solve_bytes_buf + cec_check_bytes` module deduplicating shared `kbCoreCert`
(`483 + 39 = 522` fns, `0` externs, `0` exits). -/
private def bvSolvePlusCecMod : Module where
  fns := bvSolveBufUnit.mod.fns ++ LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns
  externs := []
  exits := []

private def isCecNameNb (s : String) : Bool :=
  match s.toByteArray.data.toList with
  | b0 :: b1 :: b2 :: b3 :: _ =>
    b0.toBitVec.toNat == 99 && b1.toBitVec.toNat == 101 &&
    b2.toBitVec.toNat == 99 && b3.toBitVec.toNat == 95
  | _ => false

private theorem cecCoreLC_code_lt_61 :
    ((chunksCode LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks).map x64DirSize).sum <
      2 ^ 61 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem kEntry_code_lt_59 :
    ((chunksCode KEntry.kEntryLC.chunks).map x64DirSize).sum < 2 ^ 59 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem bvSolveWrap_code_lt_59 :
    ((chunksCode NativeBvSolve.bvSolveBufWrapCert.chunks).map x64DirSize).sum < 2 ^ 59 :=
  of_decide_eq_true (by t_kernel_rfl)

private theorem bvSolvePlusCec_code_sum_lt :
    ((chunksCode (NativeBvSolve.bvSolveNativeCert.chunks ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks)).map x64DirSize).sum <
      2 ^ 63 + 2 ^ 62 := by
  change ((chunksCode (((KLinked.kbCoreCert.chunks ++ KEntry.kEntryLC.chunks) ++
      NativeBvSolve.bvSolveBufWrapCert.chunks) ++
      LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks)).map x64DirSize).sum < _
  rw [SegChunks.chunksCode_append, SegChunks.chunksCode_append, SegChunks.chunksCode_append,
      List.map_append, List.map_append, List.map_append,
      List.sum_append, List.sum_append, List.sum_append]
  have h1 := KLinked.kbCore_code_lt
  have h2 := kEntry_code_lt_59
  have h3 := bvSolveWrap_code_lt_59
  have h4 := cecCoreLC_code_lt_61
  omega

private theorem x64ProgSmall_of_lt (p : Kraken.X64.Program) (h : (p.map x64DirSize).sum < 2 ^ 64) :
    x64Layout.progSmall (p ++ ([] : List Sym).map x64Target.frame.label) = true := by
  rw [List.map_nil, List.append_nil]
  exact decide_eq_true h

private theorem h_bvSolvePlusCec_link :
    checkLinkList x64Layout []
      (NativeBvSolve.bvSolveNativeCert.chunks ++
        LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks) =
      true := by
  refine KLinked.checkLinkList_append_disj
    NativeBvSolve.bvSolveNativeCert.chunks LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.chunks
    NativeBvSolve.bvSolveNativeCert.linkCheck
    LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.linkCheck
    (by t_kernel_rfl) ?_ ?_
  · rw [← NativeBvSolve.bvSolveNativeCert.fns_eq,
        ← LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC.fns_eq]
    intro s hs hmem
    rw [← NativeBvSolve.bvSolveNativeCert.bounds_names] at hmem
    have h1 : (NativeBvSolve.bvSolveNativeCert.bounds.map Prod.fst).all
        (fun nm => !isCecNameNb nm) = true := by t_kernel_rfl
    have h2 : (LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.map Fn.name).all
        isCecNameNb = true := by t_kernel_rfl
    have hnb := List.all_eq_true.mp h1 s hmem
    have hcb := List.all_eq_true.mp h2 s hs
    rw [hcb] at hnb; cases hnb
  · exact x64ProgSmall_of_lt _ (by have hlt := bvSolvePlusCec_code_sum_lt; omega)

/-- **Verified `LinkedCert.append` Extension Step 1 (`bvSolveNativeCert` + `Core.cecCoreLC`):**
deduplicates all `481` shared Kissat+Bitblast core functions and links `bv_solve_bytes_buf` +
`cec_check_bytes` (`522` fns, `maxBound = 4096 B ≤ lkSfNbX64Ctx.indBudget`) with ZERO recompilation!
-/
private noncomputable def bvSolvePlusCecCert :
    LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolvePlusCecMod [] [] 0 4096 :=
  NativeBvSolve.bvSolveNativeCert.append LeanQbe.T.Examples.Cec.Build.Amd64.Core.cecCoreLC
    rfl h_bvSolvePlusCec_link

theorem bvSolvePlusCecCert_bound_le (nm : Sym) : bvSolvePlusCecCert.bound nm ≤ 4096 :=
  bvSolvePlusCecCert.bound_le_max nm

/-- Deduplicated `ariscaModule` functions (`44` fns, excluding `u64_mul128` which is already
defined with identical `[i64, i64] → [i64, i64]` ABI inside `Bitblast`/`kbCoreCert`!). -/
private def ariscaDedupFns : List Fn :=
  LeanQbe.T.Examples.Arisca.Src.Module.ariscaModule.fns.filter (fun f => f.name != "u64_mul128")

private def ariscaDedupMod : Module where
  fns := ariscaDedupFns
  externs := [⟨"u64_mul128", [i64, i64], [i64, i64]⟩]
  exits := []

/-- Combined `bv_solve_bytes_buf + cec_check_bytes + arisca_check_bytes` module deduplicating
shared `kbCoreCert` (`481` fns) AND shared `u64_mul128` (`1` fn): `522 + 44 = 566` fns,
`0` externs, `0` exits! -/
private def bvSolvePlusCecPlusAriscaMod : Module where
  fns := bvSolvePlusCecMod.fns ++ ariscaDedupMod.fns
  externs := []
  exits := []

private def sfNbBvSolveCecNamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfRtLive_fns.map Fn.name ++
     lkSfAccHook_fns.map Fn.name ++
     lkSfTcEngine_fns.map Fn.name ++
     lkSfIndLayer_fns.map Fn.name ++
     lkSfAdLayer_fns.map Fn.name ++
     lkSfNativeBin_fns.map Fn.name ++
     KEmitData.fns.map Fn.name ++
     ["bv_solve_bytes_buf"] ++
     LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.map Fn.name)

private noncomputable def sfNbBvSolveCecNamesFlat : List String :=
  all1398NamesFlat ++ LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.map Fn.name

/-- All `1437` symbols across `SingleFile` (`899`) + `NativeBinCb` (`16`) + `bvSolveBufUnit` (`483`)
+ `cecCoreModule` (`39`) are pairwise distinct (`0` collisions!). -/
theorem sfNbBvSolveCec_1437_namesNodup : sfNbBvSolveCecNamesFlat.Nodup :=
  nodup_of_left_inv (fun s => sfNbBvSolveCecNamesBst.lookup s) _ 0 (by t_kernel_rfl)

private def multi1481NamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr
    (lkSfRtLive_fns.map Fn.name ++
     lkSfAccHook_fns.map Fn.name ++
     lkSfTcEngine_fns.map Fn.name ++
     lkSfIndLayer_fns.map Fn.name ++
     lkSfAdLayer_fns.map Fn.name ++
     lkSfNativeBin_fns.map Fn.name ++
     KEmitData.fns.map Fn.name ++
     ["bv_solve_bytes_buf"] ++
     LeanQbe.T.Examples.Cec.Src.Module.cecCoreModule.fns.map Fn.name ++
     ariscaDedupFns.map Fn.name)

private noncomputable def multi1481NamesFlat : List String :=
  sfNbBvSolveCecNamesFlat ++ ariscaDedupFns.map Fn.name

/-- All `1481` symbols across `SingleFile` (`899`) + `NativeBinCb` (`16`) + `bvSolveBufUnit` (`483`)
+ `cecCoreModule` (`39`) + deduplicated `ariscaDedupFns` (`44`, sharing `u64_mul128` from
`kbCoreCert`) are pairwise distinct (`0` collisions!). -/
theorem multi1481_namesNodup : multi1481NamesFlat.Nodup :=
  nodup_of_left_inv (fun s => multi1481NamesBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem bvSolvePlusCec_disj_ariscaDedup :
    ∀ s ∈ ariscaDedupMod.fns.map Fn.name,
      s ∉ bvSolvePlusCecMod.fns.map Fn.name := by
  have hnd := multi1481_namesNodup
  have hdisj := (List.nodup_append.mp hnd).2.2
  intro s hs hmem
  dsimp only [bvSolvePlusCecMod] at hmem
  rw [List.map_append, ← NativeBvSolve.bvSolveNativeCert.bounds_names] at hmem
  rcases List.mem_append.mp hmem with hbv | hcec
  · refine hdisj s (List.mem_append_left _ ?_) s hs rfl
    dsimp only [all1398NamesFlat]
    exact List.mem_append_right _ hbv
  · exact hdisj s (List.mem_append_right _ hcec) s hs rfl

/-- **Verified `LinkedCert.append` Extension Step 2 (`bvSolve + cec + ariscaDedup`, `566` fns,
`maxBound = 4096 B ≤ lkSfNbX64Ctx.indBudget`):**
Because `bvSolvePlusCec_disj_ariscaDedup` proves all `44` unique functions of `ariscaModule`
(sharing `u64_mul128` from `kbCoreCert`, with `1481` pairwise-distinct total symbols in
`multi1481_namesNodup`!) are symbol-disjoint from `bvSolvePlusCecMod`, appending a `44`-fn
`ariscaDedupCert` (`ext₀ = [("u64_mul128", [i64, i64], [i64, i64]), 0]`, `maxBound = 2048 B`) onto
`bvSolvePlusCecCert` (`522` fns, `maxBound = 4096 B`) via `LinkedCert.append` yields a closed
`566`-fn `LinkedCert` (`maxBound = 4096 B ≤ lkSfNbX64Ctx.indBudget`) with ZERO recompilation of
`SingleFile` or `lkSfNativeBinMod`! -/
theorem bvSolvePlusCec_append_arisca_recipe
    (ariscaDedupCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      ariscaDedupMod [(("u64_mul128", [i64, i64], [i64, i64]), 0)] [] 0 2048)
    (hcodeLt : ((chunksCode ariscaDedupCert.chunks).map x64DirSize).sum < 2 ^ 61)
    (hextChk : checkChunksExt (chunksNextExt [] bvSolvePlusCecCert.chunks)
      ariscaDedupCert.chunks = true) :
    Nonempty (LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean
      bvSolvePlusCecPlusAriscaMod [] [] 0 4096) := by
  have hlink : checkLinkList x64Layout []
      (bvSolvePlusCecCert.chunks ++ ariscaDedupCert.chunks) = true := by
    refine KLinked.checkLinkList_append_disj
      bvSolvePlusCecCert.chunks ariscaDedupCert.chunks
      bvSolvePlusCecCert.linkCheck ariscaDedupCert.linkCheck
      hextChk ?_ ?_
    · rw [← bvSolvePlusCecCert.fns_eq, ← ariscaDedupCert.fns_eq]
      exact bvSolvePlusCec_disj_ariscaDedup
    · refine x64ProgSmall_of_lt _ ?_
      rw [SegChunks.chunksCode_append, List.map_append, List.sum_append]
      have h1 : ((chunksCode bvSolvePlusCecCert.chunks).map x64DirSize).sum < 2 ^ 63 + 2 ^ 62 :=
        bvSolvePlusCec_code_sum_lt
      omega
  exact ⟨bvSolvePlusCecCert.append ariscaDedupCert rfl hlink⟩

/-- Parametric 4-binary `.data.rel.ro` dispatch table showcasing ALL FOUR verified binaries
(`bv_solve_bytes_buf`, `cec_check_bytes`, `arisca_check_bytes`, `bv_solve_bytes_arisca_native`)
at fixed `40` B/entry (`160` B table, `8` `.data.rel.ro` relocations: `4` `.roPtr` + `4` `.fnPtr`).
-/
private def multi4TableEntries : List NativeBinTableEntry :=
  [ bvSolveTableEntry
  , { roNameSym := "lk_sf_nb_trig_cec"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.cec_check_bytes"
    , fnSym := "cec_check_bytes"
    , maxWorkCap := 16777216
    , outLen := 0 }
  , { roNameSym := "lk_sf_nb_trig_arisca"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.arisca_check_bytes"
    , fnSym := "arisca_check_bytes"
    , maxWorkCap := 16777216
    , outLen := 0 }
  , { roNameSym := "lk_sf_nb_trig_arisca_wasm"
    , triggerName := "LeanQbe.Native.evalNativeBinRc.bv_solve_bytes_arisca_native"
    , fnSym := "bv_solve_bytes_arisca_native"
    , maxWorkCap := 16777216
    , outLen := 0 } ]

private def multi4TableRoDefs : List RodataDef :=
  mkNativeBinRodataDefs "lk_sf_native_bin_table" multi4TableEntries

#guard multi4TableRoDefs.length == 5
#guard (multi4TableRoDefs.getLast?.map RodataDef.byteSize) == some (4 * lkSfNativeBinEntryStride)

/-! ## 8. Axiom Audit (`<= std3`, `0` `sorry`, `0` Custom Axioms) -/

theorem lkSfNativeBinX64Emit_std3_bundle : True := by
  let _ := @bvSolve_alignedSlabIndep_empty
  let _ := @bvSolve_qbe3WpSingleton_empty
  let _ := @lkSfNbX64Cert_code_eq
  let _ := @lkSfNbX64Cert_bound_le_8192
  let _ := @lkSfNbX64_cb_bound_le_pass1
  let _ := @lkSfNbX64_abiClean
  let _ := @lkSfNbX64_noBareRel
  let _ := @lkSfNbX64_hExtMem
  let _ := @lkSfNbX64_hExtEq
  let _ := @lkSfNbX64_hExtDisj
  let _ := @lkSfNbBvSolve_namesNodup
  let _ := @bvSolve_disjoint_lkSfAndNb
  let _ := @lkSfNbBvSolve_total_fns
  let _ := @bvSolveFlatCode_abiClean
  let _ := @bvSolveFlatCode_noBareRel
  let _ := @lkSfX64AllCode_abiClean
  let _ := @lkSfNbAllX64Code_eq_certs
  let _ := @lkSfNbAllX64Code_abiClean
  let _ := @lkSfNbAllX64Code_noBareRel
  let _ := @lkSfNbRoExports_nodup
  let _ := @LkSfNbCodeAddrsNonNull
  let _ := @ro_codeAddrs_and_table_of_built
  let _ := @fnSpec_frameRoSpec_of_fnSpecRo
  let _ := @fnSpecRo_of_fnSpec_framed
  let _ := @semChunks_frame_ro
  let _ := @semChunksTables_frame_ro
  let _ := @bvSolve_fnSpecRo_of_infix
  let _ := @lkSfNativeBinX64_cb_fnSpecRo
  let _ := @lkSfNativeBinX64_spec_byteSemRoRel
  let _ := @bvSolvePlusCecCert_bound_le
  let _ := @sfNbBvSolveCec_1437_namesNodup
  let _ := @multi1481_namesNodup
  let _ := @lkSfArenaEntrySym_mem_lkSfNbRoExports
  let _ := @bvSolvePlusCec_append_arisca_recipe
  trivial

#eval LeanQbeTest.T.Common.AxiomAudit.checkAllowedAxioms
  [ ``lkSfNativeBinX64Emit_std3_bundle
  , ``lkSfArenaEntrySym_mem_lkSfNbRoExports
  , ``bvSolve_alignedSlabIndep_empty
  , ``bvSolve_qbe3WpSingleton_empty
  , ``lkSfNbX64Cert_bound_le_8192
  , ``lkSfNbX64_cb_bound_le_pass1
  , ``lkSfNbBvSolve_namesNodup
  , ``bvSolve_disjoint_lkSfAndNb
  , ``lkSfNbAllX64Code_abiClean
  , ``lkSfNbAllX64Code_noBareRel
  , ``ro_codeAddrs_and_table_of_built
  , ``bvSolve_fnSpecRo_of_infix
  , ``lkSfNativeBinX64_cb_fnSpecRo
  , ``lkSfNativeBinX64_spec_byteSemRoRel
  , ``sfNbBvSolveCec_1437_namesNodup
  , ``multi1481_namesNodup
  , ``bvSolvePlusCec_append_arisca_recipe
  ]

#assert_std3 bvSolveBufFn_mem_unit
#assert_std3 bvSolveVerifiedBin
#assert_std3 bvSolveTableEntry
#assert_std3 bvSolveTableRoDefs
#assert_std3 lkSfNbX64Ctx
#assert_std3 lkSfNbX64BoundOf
#assert_std3 lkSfNbX64Ext0
#assert_std3 lkSfNbX64Hints
#assert_std3 lkSfNbX64Raw
#assert_std3 lkSfNbX64Code
#assert_std3 lkSfNbX64Bounds
#assert_std3 lkSfNbX64_direct_eq
#assert_std3 lkSfNbX64Cert
#assert_std3 lkSfNbX64Cert_code_eq
#assert_std3 bvSolveFlatCode
#assert_std3 bvSolveFlatCode_eq_cert
#assert_std3 lkSfNbAllX64Code
#assert_std3 lkSfNbAllX64Code_eq_certs
#assert_std3 lkSfNbRoExports
#assert_std3 checkCodeOffsetsPos
#assert_std3 lkSfNativeBinX64Emit_std3_bundle
#assert_std3 lkSfNbX64_hExtDisj
#assert_std3 lkSfNbX64Ext0_disj
#assert_std3 lkSfNbCodeAddrsNonNull_to_base
#assert_std3 LkSfNbCodeAddrsNonNull
#assert_std3 lkSfNbX64Built
#assert_std3 lkSfModeVAndNbCodeSpec

end LeanQbeTest.T.Lk4fSingleFileNativeBinX64Emit
