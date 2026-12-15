/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbeTest.T.Lk4fSingleFileRoSpec
public import LeanQbeTest.T.Lk4fSingleFileX64RtCert
public import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
public import LeanQbeTest.T.Lk4fSingleFileX64TcFlat
public import LeanQbeTest.T.Lk4fSingleFileX64TcS0
public import LeanQbeTest.T.Lk4fSingleFileX64TcS1
public import LeanQbeTest.T.Lk4fSingleFileX64TcS2
public import LeanQbeTest.T.Lk4fSingleFileX64TcS3
public import LeanQbeTest.T.Lk4fSingleFileX64TcS4
public import LeanQbeTest.T.Lk4fSingleFileX64TcS5
public import LeanQbeTest.T.Lk4fSingleFileX64TcS6
public import LeanQbeTest.T.Lk4fSingleFileX64TcS7
public import LeanQbeTest.T.Lk4fSingleFileX64TcS8
public import LeanQbeTest.T.Lk4fSingleFileX64TcS9
public import LeanQbeTest.T.Lk4fSingleFileX64TcS10
public import LeanQbeTest.T.Lk4fSingleFileX64TcS11
public import LeanQbeTest.T.Lk4fSingleFileX64AdCert
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
public import LeanQbe.T.Amd64.Native.RealizeRo
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64.Cert
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
import LeanQbe.T.MainLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Scc
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileX64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64TcPlan
meta import LeanQbeTest.T.Lk4fSingleFileX64AdPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile 2-Pass 5-Stage `byteSemRoRel` Realization & ELF64 Emitter (`Lk4fSingleFileX64Emit`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`, **ZERO runtime `Spill`**,
**ZERO re-lowering**, **ZERO mock `NativeSem`**, **ZERO duplicated machine code**:
1. Combines all 2-pass non-reentrant dual-budget SingleFile DAG certificates (`861` fns, `0`
   `UpstreamEnv`) on ONE single machine-code stream:
   - Pass 1 (`Plain`, `hooks == NULL`): `L1` (`≤ 1280`, `lk_sf_corevm_exec_cb ≤ 1024`) ->
     `L1bPlain` (`indBudget := 0`, `≤ 1536`, same `AllCode`) -> `L2Plain` (`sccB := 6144`,
     `≤ 7168`, same `AllCode`) -> `SyncPlain` (`≤ 7424`, infix of `L3a`) -> `ModeV`
     (`indBudget := 1024`, `≤ 8192`, infix of `L3b`) => `lk_sf_mode_v_cb ≤ 8192`!
   - Pass 2 (`Mode-V`): `L1` (`≤ 1280`) -> `L1b` (`indBudget := 8192`, `≤ 8704`) ->
     `L2` (`sccB := 16384`, `≤ 18432`) -> `L3a` (`indBudget := 19456`, `≤ 22528`) ->
     `L3b` (`indBudget := 24576`, `≤ 32768 = maxNativeStack`).
2. Constructs unconditional `lkSfX64CompiledDag`, constructive zero-assumption
   `lkSfX64_codeSpecOk_{plain,modeV}`, `lkSfX64RealizationRoAt{,_plain,_modeV}` (targeting REAL
   `Amd64.Native.byteSemRoRel`), and `lkSfX64_byteSemRoRel_sound` (coupling REAL
   `Amd64.Native.byteSemRoRel` + REAL `JitWpX64.jitWpX64Backend`).
3. Proves `lkSfObj{1,2,3}X64_elf_sound` directly on `Cert.code` and defines `emitX64SingleFileObjs`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileX64Emit

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Amd64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Decode
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (LkSingleFileSeqStd3)
open LeanQbe.T.Examples.LeanKernel.Spec (VEnv TrEnv')
open LeanQbe.T.Examples.LeanKernel.Spec.Model (WFStd3StdHooks stdFalseName)
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (OmegaInaccessible)
open LeanQbe.T.Examples.LeanKernel.Core.Spec (LkExpr)
open LeanQbe.T.Examples.LeanKernel.Env.Spec (lkStrName1)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (TcCheckRule)
open LeanQbe.T.Examples.LeanKernel.Accel (CallSafe evalFuelFree callSafe_iff_exists_pow2_ok)
open LeanQbe.T.Examples.LeanKernel.Accel.JitWpX64 (jitWpX64Backend)
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileRoSpec
open LeanQbeTest.T.Lk4fSingleFileX64RtPlan
open LeanQbeTest.T.Lk4fSingleFileX64RtCert
open LeanQbeTest.T.Lk4fSingleFileX64TcPlan
open LeanQbeTest.T.Lk4fSingleFileX64TcFlat
open LeanQbeTest.T.Lk4fSingleFileX64AdPlan
open LeanQbeTest.T.Lk4fSingleFileX64AdCert
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble
open LeanQbeTest.T.Lk4fSingleFileSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSingleFileX64Emit"

private meta def mkSfExtSrc1 (l1 : List String) (ext : List (SigEntry × Nat)) : List Nat :=
  let a1 := l1.toArray
  ext.map fun p => (a1.findIdx? (· == p.1.1)).getD 0

private meta def mkSfExtSrcPairs (l1 l1b l2 l3a : List String)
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

local instance : PostPairOkGen lkSfRtX64Targ := postPairOkGen_noPostPair x64Target
local instance : PostPairOkGen lkSfAdX64Targ := postPairOkGen_noPostPair x64Target

public section

theorem lkSfX64PostPairOkTables : PostPairOkTables (targetNoPostPair x64Target) :=
  postPairOkTables_id (targetNoPostPair x64Target)

local instance : PostPairOkTables (targetNoPostPair x64Target) := lkSfX64PostPairOkTables

/-! ## 1. Layer 2 (`Tc` & `TcPlain`) Dual-Budget Tarjan-SCC Certificates (Same `AllCode`) -/

run_cmd do
  let tcShard (fi : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileX64TcS{sfTcShardOf fi}"
  emitSfSccAssembleDual `LeanQbeTest.T.Lk4fSingleFileX64TcPlan "lkSfTcX64" "lkSfTcX64" tcShard
    ``lkSfTcX64Target ``lkSfTcX64Isa ``lkSfTcX64Layout ``x64LegalTarget
    ``lkSfTcX64LabelClean ``lkSfTcX64ExtBounds ``lkSfTcX64ExtSigs
    ``lkSfTcX64ExportBounds 8 18432 lkSfTcX64PlanMeta
  emitSfSccAssembleDual `LeanQbeTest.T.Lk4fSingleFileX64TcPlan "lkSfTcX64" "lkSfTcX64Plain" tcShard
    ``lkSfTcX64Target ``lkSfTcX64Isa ``lkSfTcX64Layout ``x64LegalTarget
    ``lkSfTcX64LabelClean ``lkSfTcX64PlainExtBounds ``lkSfTcX64ExtSigs
    ``lkSfTcX64PlainExportBounds 8 7168 lkSfTcX64PlanMeta

theorem lkSfTcX64PlainSccCert_code_eq_tc :
    lkSfTcX64PlainSccCert.code = lkSfTcX64SccCert.code :=
  lkSfTcX64PlainSccCert_code_eq.trans lkSfTcX64SccCert_code_eq.symm

/-! ## 2. Layer Cardinalities, Ceilings, Cross-Layer & `indBudget` Bound Theorems (`<= std3`) -/

private theorem lkSfRtLiveMod_fns_flat :
    lkSfRtLiveMod.fns = lkSfRtX64AllFlat.map TFlatFn.toFn :=
  lkSfRtX64MatMod_fns_eq.symm.trans lkSfRtX64MatMod_fns_flat_eq

private theorem lkSfAccHookMod_fns_flat :
    lkSfAccHookMod.fns = lkSfAccX64AllFlat.map TFlatFn.toFn :=
  lkSfAccX64MatMod_fns_eq.symm.trans lkSfAccX64MatMod_fns_flat_eq

private theorem lkSfIndLayerMod_fns_flat :
    lkSfIndLayerMod.fns = lkSfIndX64AllFlat.map TFlatFn.toFn :=
  lkSfIndX64MatMod_fns_eq.symm.trans lkSfIndX64MatMod_fns_flat_eq

private theorem lkSfAdLayerMod_fns_flat :
    lkSfAdLayerMod.fns = lkSfAdX64AllFlat.map TFlatFn.toFn :=
  lkSfAdX64MatMod_fns_eq.symm.trans lkSfAdX64MatMod_fns_flat_eq

private theorem lkSfSyncMod_fns_flat :
    lkSfSyncMod.fns = lkSfSyncX64PlainAllFlat.map TFlatFn.toFn :=
  lkSfSyncX64PlainMatMod_fns_eq.symm.trans lkSfSyncX64PlainMatMod_fns_flat_eq

private theorem lkSfModeVMod_fns_flat :
    lkSfModeVMod.fns = lkSfModeVX64AllFlat.map TFlatFn.toFn :=
  lkSfModeVX64MatMod_fns_eq.symm.trans lkSfModeVX64MatMod_fns_flat_eq

theorem lkSfRtX64_len : lkSfRtLiveMod.fns.length = 554 := by
  rw [lkSfRtLiveMod_fns_flat, List.length_map]; t_kernel_rfl

theorem lkSfAccX64_len : lkSfAccHookMod.fns.length = 13 := by
  rw [lkSfAccHookMod_fns_flat, List.length_map]; t_kernel_rfl

theorem lkSfTcX64_len : lkSfTcX64BudgetMod.fns.length = 136 := by t_kernel_rfl

theorem lkSfTcX64Plain_len : lkSfTcX64PlainBudgetMod.fns.length = 136 := by t_kernel_rfl

theorem lkSfIndX64_len : lkSfIndLayerMod.fns.length = 108 := by
  rw [lkSfIndLayerMod_fns_flat, List.length_map]; t_kernel_rfl

theorem lkSfAdX64_len : lkSfAdLayerMod.fns.length = 50 := by
  rw [lkSfAdLayerMod_fns_flat, List.length_map]; t_kernel_rfl

theorem lkSfSyncX64Plain_len : lkSfSyncMod.fns.length = 1 := by
  rw [lkSfSyncMod_fns_flat, List.length_map]; t_kernel_rfl

theorem lkSfModeVX64_len : lkSfModeVMod.fns.length = 7 := by
  rw [lkSfModeVMod_fns_flat, List.length_map]; t_kernel_rfl

theorem lkSfRtX64_bound_le (nm : Sym) : lkSfRtX64Cert.bound nm ≤ 1280 :=
  lkSfRtX64Cert.bound_le_max nm

theorem lkSfAccX64Plain_bound_le (nm : Sym) : lkSfAccX64PlainCert.bound nm ≤ 1536 :=
  lkSfAccX64PlainCert.bound_le_max nm

theorem lkSfTcX64Plain_bound_le (nm : Sym) : lkSfTcX64PlainSccCert.bound nm ≤ 7168 :=
  lkSfTcX64PlainSccCert.bound_le_max nm

theorem lkSfSyncX64Plain_bound_le (nm : Sym) : lkSfSyncX64PlainCert.bound nm ≤ 7424 :=
  lkSfSyncX64PlainCert.bound_le_max nm

theorem lkSfModeVX64_bound_le (nm : Sym) : lkSfModeVX64Cert.bound nm ≤ 8192 :=
  lkSfModeVX64Cert.bound_le_max nm

theorem lkSfAccX64_bound_le (nm : Sym) : lkSfAccX64Cert.bound nm ≤ 8704 :=
  lkSfAccX64Cert.bound_le_max nm

theorem lkSfTcX64_bound_le (nm : Sym) : lkSfTcX64SccCert.bound nm ≤ 18432 :=
  lkSfTcX64SccCert.bound_le_max nm

theorem lkSfIndX64_bound_le (nm : Sym) : lkSfIndX64Cert.bound nm ≤ 22528 :=
  lkSfIndX64Cert.bound_le_max nm

theorem lkSfAdX64_bound_le (nm : Sym) : lkSfAdX64Cert.bound nm ≤ 32768 :=
  lkSfAdX64Cert.bound_le_max nm

theorem lkSfAccX64_ext_bounds_sound :
    ∀ p ∈ lkSfAccX64Ext0, lkSfRtX64Cert.bound p.1.1 ≤ p.2 := by
  intro p hp
  have hge : lkSfAccX64Ext0.all (fun q => Nat.ble 1280 q.2) = true := by t_kernel_rfl
  exact Nat.le_trans (lkSfRtX64_bound_le p.1.1)
    (Nat.le_of_ble_eq_true (List.all_eq_true.mp hge p hp))

theorem lkSfTcX64Plain_ext_bounds_sound :
    ∀ p ∈ lkSfTcX64PlainExtBounds,
      (if lkSfRtLiveNames.contains p.1.1
       then lkSfRtX64Cert.bound p.1.1
       else lkSfAccX64PlainCert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfTcX64PlainExtBounds.all
      (fun q => Nat.ble (if lkSfRtLiveNames.contains q.1.1 then 1280 else 1536) q.2) = true := by
    t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfAccX64Plain_bound_le p.1.1) hle

theorem lkSfSyncX64Plain_ext_bounds_sound :
    ∀ p ∈ lkSfSyncX64PlainExt0, lkSfTcX64PlainSccCert.bound p.1.1 ≤ p.2 := by
  intro p hp
  have hge : lkSfSyncX64PlainExt0.all (fun q => Nat.ble 7168 q.2) = true := by t_kernel_rfl
  exact Nat.le_trans (lkSfTcX64Plain_bound_le p.1.1)
    (Nat.le_of_ble_eq_true (List.all_eq_true.mp hge p hp))

theorem lkSfModeVX64_ext_bounds_sound :
    ∀ p ∈ lkSfModeVX64Ext0,
      (if lkSfRtLiveNames.contains p.1.1 then lkSfRtX64Cert.bound p.1.1
       else if (lkSfAccHook_fns.map Fn.name).contains p.1.1 then lkSfAccX64PlainCert.bound p.1.1
       else if (lkSfTcEngine_fns.map Fn.name).contains p.1.1 then lkSfTcX64PlainSccCert.bound p.1.1
       else lkSfSyncX64PlainCert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfModeVX64Ext0.all
      (fun q => Nat.ble (lkSfModeVX64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkSfModeVX64BoundOf] at hle
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkSfAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfAccX64Plain_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      by_cases h3 : (lkSfTcEngine_fns.map Fn.name).contains p.1.1
      · simp only [h3, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkSfTcX64Plain_bound_le p.1.1) hle
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkSfSyncX64Plain_bound_le p.1.1) hle

theorem lkSfTcX64_ext_bounds_sound :
    ∀ p ∈ lkSfTcX64ExtBounds,
      (if lkSfRtLiveNames.contains p.1.1
       then lkSfRtX64Cert.bound p.1.1
       else lkSfAccX64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfTcX64ExtBounds.all
      (fun q => Nat.ble (if lkSfRtLiveNames.contains q.1.1 then 1280 else 8704) q.2) = true := by
    t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfAccX64_bound_le p.1.1) hle

theorem lkSfIndX64_ext_bounds_sound :
    ∀ p ∈ lkSfIndX64Ext0,
      (if lkSfRtLiveNames.contains p.1.1 then lkSfRtX64Cert.bound p.1.1
       else if (lkSfAccHook_fns.map Fn.name).contains p.1.1 then lkSfAccX64Cert.bound p.1.1
       else lkSfTcX64SccCert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfIndX64Ext0.all
      (fun q => Nat.ble (lkSfIndX64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkSfIndX64BoundOf] at hle
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkSfAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfAccX64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfTcX64_bound_le p.1.1) hle

theorem lkSfAdX64_ext_bounds_sound :
    ∀ p ∈ lkSfAdX64Ext0,
      (if lkSfRtLiveNames.contains p.1.1 then lkSfRtX64Cert.bound p.1.1
       else if (lkSfAccHook_fns.map Fn.name).contains p.1.1 then lkSfAccX64Cert.bound p.1.1
       else if (lkSfTcEngine_fns.map Fn.name).contains p.1.1 then lkSfTcX64SccCert.bound p.1.1
       else lkSfIndX64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfAdX64Ext0.all
      (fun q => Nat.ble (lkSfAdX64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkSfAdX64BoundOf] at hle
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkSfAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfAccX64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      by_cases h3 : (lkSfTcEngine_fns.map Fn.name).contains p.1.1
      · simp only [h3, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkSfTcX64_bound_le p.1.1) hle
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkSfIndX64_bound_le p.1.1) hle

/-- Exhaustive Layer-3a `fnAddrSyms` budget soundness (all 6 `lk_sf_ind_*` `≤ 19456`). -/
theorem lkSfIndX64_fnAddr_bounds_sound :
    ∀ s ∈ lkSfIndX64Ctx.fnAddrSyms,
      lkSfIndX64Cert.bound s ≤ lkSfIndX64Ctx.indBudget := by
  have hchk : lkSfIndX64Ctx.fnAddrSyms.all
      (fun s => Nat.ble ((lookupFnBound lkSfIndX64AllBnds s).getD 0)
        lkSfIndX64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  have hbeq : lkSfIndX64Cert.bound s = (lookupFnBound lkSfIndX64AllBnds s).getD 0 := by
    change (lookupFnBound (lkSfIndX64AllBnds ++ []) s).getD 0 = _
    rw [List.append_nil]
  rw [hbeq]; exact hle

/-- Exhaustive Layer-3b `fnAddrSyms` budget soundness (ALL 7 symbols including `"lk_sf_mode_v_cb"`
via Pass-1 `lkSfModeVX64Cert ≤ 8192` and `"lk_sf_corevm_exec_cb"` via `lkSfRtX64Cert ≤ 1024`,
plus every symbol `≤ 24576` — ZERO silent omissions!). -/
theorem lkSfAdX64_fnAddr_bounds_sound :
    ∀ s ∈ lkSfAdX64Ctx.fnAddrSyms,
      (if s == "lk_sf_mode_v_cb" then lkSfModeVX64Cert.bound s
       else if s == "lk_sf_corevm_exec_cb" then lkSfRtX64Cert.bound s
       else if s == "lk_sf_ad_add_inductive" then lkSfIndX64Cert.bound s
       else lkSfAdX64Cert.bound s) ≤
      (if s == "lk_sf_mode_v_cb" then lkSfAccX64Ctx.indBudget
       else if s == "lk_sf_corevm_exec_cb" then lkSfModeVX64Ctx.indBudget
       else lkSfAdX64Ctx.indBudget) ∧
      (if s == "lk_sf_mode_v_cb" then lkSfModeVX64Cert.bound s
       else if s == "lk_sf_corevm_exec_cb" then lkSfRtX64Cert.bound s
       else if s == "lk_sf_ad_add_inductive" then lkSfIndX64Cert.bound s
       else lkSfAdX64Cert.bound s) ≤ lkSfAdX64Ctx.indBudget := by
  have hchk : lkSfAdX64Ctx.fnAddrSyms.all
      (fun s =>
        let b :=
          if s == "lk_sf_mode_v_cb" then (lookupFnBound lkSfModeVX64AllBnds s).getD 0
          else if s == "lk_sf_corevm_exec_cb" then (lookupFnBound lkSfRtX64AllBnds s).getD 0
          else if s == "lk_sf_ad_add_inductive" then (lookupFnBound lkSfIndX64AllBnds s).getD 0
          else (lookupFnBound lkSfAdX64AllBnds s).getD 0
        let cap :=
          if s == "lk_sf_mode_v_cb" then lkSfAccX64Ctx.indBudget
          else if s == "lk_sf_corevm_exec_cb" then lkSfModeVX64Ctx.indBudget
          else lkSfAdX64Ctx.indBudget
        Nat.ble b cap && Nat.ble b lkSfAdX64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  obtain ⟨h1, h2⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hchk s hs)
  have hle1 := Nat.le_of_ble_eq_true h1
  have hle2 := Nat.le_of_ble_eq_true h2
  by_cases hm : (s == "lk_sf_mode_v_cb") = true
  · simp only [hm, ↓reduceIte] at hle1 hle2 ⊢
    have hbeq : lkSfModeVX64Cert.bound s = (lookupFnBound lkSfModeVX64AllBnds s).getD 0 := by
      change (lookupFnBound (lkSfModeVX64AllBnds ++ []) s).getD 0 = _; rw [List.append_nil]
    rw [hbeq]; exact ⟨hle1, hle2⟩
  · simp only [hm, Bool.false_eq_true, ↓reduceIte] at hle1 hle2 ⊢
    by_cases hc : (s == "lk_sf_corevm_exec_cb") = true
    · simp only [hc, ↓reduceIte] at hle1 hle2 ⊢
      have hbeq : lkSfRtX64Cert.bound s = (lookupFnBound lkSfRtX64AllBnds s).getD 0 := by
        change (lookupFnBound (lkSfRtX64AllBnds ++ []) s).getD 0 = _; rw [List.append_nil]
      rw [hbeq]; exact ⟨hle1, hle2⟩
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at hle1 hle2 ⊢
      by_cases hi : (s == "lk_sf_ad_add_inductive") = true
      · simp only [hi, ↓reduceIte] at hle1 hle2 ⊢
        have hbeq : lkSfIndX64Cert.bound s = (lookupFnBound lkSfIndX64AllBnds s).getD 0 := by
          change (lookupFnBound (lkSfIndX64AllBnds ++ []) s).getD 0 = _; rw [List.append_nil]
        rw [hbeq]; exact ⟨hle1, hle2⟩
      · simp only [hi, Bool.false_eq_true, ↓reduceIte] at hle1 hle2 ⊢
        have hbeq : lkSfAdX64Cert.bound s = (lookupFnBound lkSfAdX64AllBnds s).getD 0 := by
          change (lookupFnBound (lkSfAdX64AllBnds ++ []) s).getD 0 = _; rw [List.append_nil]
        rw [hbeq]; exact ⟨hle1, hle2⟩

theorem lkSfIndCbX64_bounds :
    ∀ f ∈ lkSfIndCbFns, lkSfIndX64Cert.bound f.name ≤ 19456 := by
  intro f hf
  simp only [lkSfIndCbFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact lkSfIndX64_fnAddr_bounds_sound _ (by decide)

theorem lkSfAdCbX64_bounds :
    ∀ f ∈ lkSfAdCbSrc_fns, lkSfAdX64Cert.bound f.name ≤ 24576 := by
  intro f hf
  simp only [lkSfAdCbSrc_fns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl
  · change lkSfAdX64Cert.bound "lk_sf_ad_check" ≤ lkSfAdX64Ctx.indBudget
    simpa using (lkSfAdX64_fnAddr_bounds_sound "lk_sf_ad_check" (by decide)).2
  · change lkSfAdX64Cert.bound "lk_sf_ad_ensure_sort" ≤ lkSfAdX64Ctx.indBudget
    simpa using (lkSfAdX64_fnAddr_bounds_sound "lk_sf_ad_ensure_sort" (by decide)).2
  · change lkSfAdX64Cert.bound "lk_sf_ad_is_prop" ≤ lkSfAdX64Ctx.indBudget
    simpa using (lkSfAdX64_fnAddr_bounds_sound "lk_sf_ad_is_prop" (by decide)).2
  · change lkSfAdX64Cert.bound "lk_sf_ad_is_def_eq" ≤ lkSfAdX64Ctx.indBudget
    simpa using (lkSfAdX64_fnAddr_bounds_sound "lk_sf_ad_is_def_eq" (by decide)).2

/-! ## 3. Zero-PHOAS Cross-Layer Structural Proofs (`LkSf5StageCompiled`, `<= std3`) -/

@[expose] def sfFlatAt? : List TFlatFn → Nat → Option TFlatFn
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, n + 1 => sfFlatAt? xs n

private theorem sfFlatAt?_mem : ∀ {xs : List TFlatFn} {n : Nat} {x : TFlatFn},
    sfFlatAt? xs n = some x → x ∈ xs
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; exact List.mem_cons_self
  | _ :: _, _ + 1, _, h => List.mem_cons_of_mem _ (sfFlatAt?_mem h)

private theorem exists_fn_of_sfFlatAt? {fns : List Fn} {tfs : List TFlatFn}
    (hflat : fns = tfs.map TFlatFn.toFn) {e : SigEntry} {idx : Nat}
    (h : (match sfFlatAt? tfs idx with
          | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) e
          | none => false) = true) :
    ∃ f ∈ fns, f.name = e.1 ∧ f.as = e.2.1 ∧ f.rs = e.2.2 := by
  rw [hflat]
  cases hget : sfFlatAt? tfs idx with
  | none => rw [hget] at h; cases h
  | some tf =>
    rw [hget] at h
    have hsig : (tf.name, tf.as, tf.rs) = e := SigEntry.beq_iff_eq.mp h
    rcases e with ⟨nm, as, bs⟩
    cases hsig
    exact ⟨tf.toFn, List.mem_map.mpr ⟨tf, sfFlatAt?_mem hget, rfl⟩, rfl, rfl, rfl⟩

@[expose] def checkSfZip {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => f a b && checkSfZip f as bs
  | _, _ => false

private theorem checkSfZip_mem {α β : Type} {f : α → β → Bool} :
    ∀ {xs : List α} {ys : List β}, checkSfZip f xs ys = true → ∀ x ∈ xs, ∃ y, f x y = true
  | [], [], _, _, hx => nomatch hx
  | [], _ :: _, h, _, _ => by cases h
  | _ :: _, [], h, _, _ => by cases h
  | _ :: _, y0 :: _, h, x, hx => by
    dsimp only [checkSfZip] at h
    obtain ⟨h0, hr⟩ := Bool.and_eq_true _ _ |>.mp h
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨y0, h0⟩
    · exact checkSfZip_mem hr x hx'

@[expose] def checkSfFlatEntry (tfs : List TFlatFn) (b : Nat)
    (p : SigEntry × Nat) (idx : Nat) : Bool :=
  (Nat.ble b p.2 && Nat.ble p.2 32768) &&
  (match sfFlatAt? tfs idx with
   | some tf => SigEntry.beq (tf.name, tf.as, tf.rs) p.1
   | none => false)

private theorem checkSfFlatEntry_sound {fns : List Fn} {tfs : List TFlatFn} {b : Nat}
    (hflat : fns = tfs.map TFlatFn.toFn) {p : SigEntry × Nat} {idx : Nat}
    (h : checkSfFlatEntry tfs b p idx = true) :
    (∃ f ∈ fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ b ≤ p.2) ∧
    p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  dsimp only [checkSfFlatEntry] at h
  obtain ⟨hbnds, hsig⟩ := Bool.and_eq_true _ _ |>.mp h
  obtain ⟨hge, hle⟩ := Bool.and_eq_true _ _ |>.mp hbnds
  obtain ⟨f, hf, hnm, has, hrs⟩ := exists_fn_of_sfFlatAt? hflat hsig
  have hleNat : p.2 ≤ 32768 := Nat.le_of_ble_eq_true hle
  refine ⟨⟨f, hf, hnm, has, hrs, Nat.le_of_ble_eq_true hge⟩, ?_⟩
  change p.2 + 8 ≤ 2 ^ 64; omega

private theorem eq_of_map_nodup {α β : Type} {f : α → β} :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ p ∈ xs, ∀ q ∈ xs, f p = f q → p = q
  | [], _, _, hp, _, _, _ => nomatch hp
  | _ :: _, hnd, p, hp, q, hq, heq => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact absurd (by rw [heq]; exact List.mem_map_of_mem hq') hnd.1
    · exact absurd (by rw [← heq]; exact List.mem_map_of_mem hp') hnd.1
    · exact eq_of_map_nodup hnd.2 p hp' q hq' heq

private theorem disj_of_append_nodup {α : Type} {xs ys : List α}
    (h : (xs ++ ys).Nodup) : ∀ x ∈ xs, x ∉ ys :=
  fun x hx hy => (List.nodup_append.mp h).2.2 x hx x hy rfl

private def lkSfExt1bSrcX64 : List Nat := by_elab
  return Lean.toExpr (mkSfExtSrc1 (lkSfRtLive_fns.map Fn.name) lkSfAccX64Ext0)

private def lkSfExt2SrcX64 : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkSfExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name) [] [] lkSfTcX64ExtBounds)

private def lkSfExt2PlainSrcX64 : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkSfExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name) [] [] lkSfTcX64PlainExtBounds)

private def lkSfExtSyncSrcX64 : List Nat := by_elab
  return Lean.toExpr (mkSfExtSrc1 ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)
    lkSfSyncX64PlainExt0)

private def lkSfExtModeVSrcX64 : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkSfExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name)
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)
    (lkSfSyncMod.fns.map Fn.name) lkSfModeVX64Ext0)

private def lkSfExt3aSrcX64 : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkSfExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name)
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name) [] lkSfIndX64Ext0)

private def lkSfExt3bSrcX64 : List (Nat × Nat) := by_elab
  return Lean.toExpr (mkSfExtSrcPairs
    (lkSfRtLive_fns.map Fn.name) (lkSfAccHook_fns.map Fn.name)
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)
    (lkSfIndLayer_fns.map Fn.name) lkSfAdX64Ext0)

private def lkSfL2AndExtBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name ++ lkSfTcX64ExtSigs.map Prod.fst)

private def lkSfExt1bAndFnsBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfAccX64Ext0.map fun p => p.1.1) ++ lkSfAccHook_fns.map Fn.name)

private def lkSfExtSyncAndFnsBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfSyncX64PlainExt0.map fun p => p.1.1) ++ lkSfSyncMod.fns.map Fn.name)

private def lkSfExtModeVAndFnsBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfModeVX64Ext0.map fun p => p.1.1) ++ lkSfModeVMod.fns.map Fn.name)

private def lkSfExt3aAndFnsBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfIndX64Ext0.map fun p => p.1.1) ++ lkSfIndLayer_fns.map Fn.name)

private def lkSfExt3bAndFnsBstX64 : FastStrBst := by_elab
  return mkFastStrBstExpr
    ((lkSfAdX64Ext0.map fun p => p.1.1) ++ lkSfAdLayer_fns.map Fn.name)

private theorem lkSfL2AndExt_nodup :
    (lkSfTcX64FlatFns.map TFlatFn.name ++ lkSfTcX64ExtSigs.map Prod.fst).Nodup :=
  nodup_of_left_inv (fun s => lkSfL2AndExtBstX64.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfExt1bAndFns_nodup :
    ((lkSfAccX64Ext0.map fun p => p.1.1) ++ lkSfAccX64AllFlat.map TFlatFn.name).Nodup :=
  nodup_of_left_inv (fun s => lkSfExt1bAndFnsBstX64.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfExtSyncAndFns_nodup :
    ((lkSfSyncX64PlainExt0.map fun p => p.1.1) ++
      lkSfSyncX64PlainAllFlat.map TFlatFn.name).Nodup :=
  nodup_of_left_inv (fun s => lkSfExtSyncAndFnsBstX64.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfExtModeVAndFns_nodup :
    ((lkSfModeVX64Ext0.map fun p => p.1.1) ++ lkSfModeVX64AllFlat.map TFlatFn.name).Nodup :=
  nodup_of_left_inv (fun s => lkSfExtModeVAndFnsBstX64.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfExt3aAndFns_nodup :
    ((lkSfIndX64Ext0.map fun p => p.1.1) ++ lkSfIndX64AllFlat.map TFlatFn.name).Nodup :=
  nodup_of_left_inv (fun s => lkSfExt3aAndFnsBstX64.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfExt3bAndFns_nodup :
    ((lkSfAdX64Ext0.map fun p => p.1.1) ++ lkSfAdX64AllFlat.map TFlatFn.name).Nodup :=
  nodup_of_left_inv (fun s => lkSfExt3bAndFnsBstX64.lookup s) _ 0 (by t_kernel_rfl)

theorem lkSfRtX64_fns_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  rw [lkSfRtLiveMod_fns_flat, List.map_map]
  exact nodup_of_left_inv (fun s => lkSfRtX64NamesBst.lookup s) _ 0 (by t_kernel_rfl)

theorem lkSfIndX64_fns_nodup : (lkSfIndLayerMod.fns.map Fn.name).Nodup := by
  rw [lkSfIndLayerMod_fns_flat, List.map_map]
  exact (List.nodup_append.mp lkSfExt3aAndFns_nodup).2.1

theorem lkSfAdX64_fns_nodup : (lkSfAdLayerMod.fns.map Fn.name).Nodup := by
  rw [lkSfAdLayerMod_fns_flat, List.map_map]
  exact (List.nodup_append.mp lkSfExt3bAndFns_nodup).2.1

theorem lkSfTcX64BudgetMod_wf : ∀ f ∈ lkSfTcX64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkSfTcX64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

theorem lkSfTcX64PlainBudgetMod_wf : ∀ f ∈ lkSfTcX64PlainBudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkSfTcX64PlainBudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

theorem lkSfTcX64BudgetMod_leg :
    ∀ f ∈ lkSfTcX64BudgetMod.toModule.fns,
      x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  have hchk : lkSfTcX64FlatFns.all (fun tf =>
      (x64LegalTarget.legalSig tf.as == tf.as) &&
      (x64LegalTarget.legalSig tf.rs == tf.rs)) = true := by t_kernel_rfl
  intro f hf
  rw [lkSfTcX64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp hf
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hchk tf htf)
  exact ⟨beq_iff_eq.mp ha, beq_iff_eq.mp hr⟩

theorem lkSfTcX64PlainBudgetMod_leg :
    ∀ f ∈ lkSfTcX64PlainBudgetMod.toModule.fns,
      x64LegalTarget.legalSig f.as = f.as ∧ x64LegalTarget.legalSig f.rs = f.rs := by
  intro f hf
  rw [lkSfTcX64PlainBudgetMod_fns_flat_eq, ← lkSfTcX64BudgetMod_fns_flat_eq] at hf
  exact lkSfTcX64BudgetMod_leg f hf

theorem lkSfX64_hExtSigs2Nodup : (lkSfTcX64ExtSigs.map Prod.fst).Nodup :=
  (List.nodup_append.mp lkSfL2AndExt_nodup).2.1

theorem lkSfX64_hL2DisjExt :
    ∀ nm ∈ lkSfTcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfTcX64ExtSigs.map Prod.fst := by
  rw [lkSfTcX64BudgetMod_fns_flat_eq, List.map_map]
  exact disj_of_append_nodup lkSfL2AndExt_nodup

theorem lkSfX64_hL2PlainDisjExt :
    ∀ nm ∈ lkSfTcX64PlainBudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfTcX64ExtSigs.map Prod.fst := by
  rw [lkSfTcX64PlainBudgetMod_fns_flat_eq, List.map_map]
  exact disj_of_append_nodup lkSfL2AndExt_nodup

theorem lkSfX64_hExt1bMem :
    ∀ p ∈ lkSfAccX64Ext0,
      (∃ f ∈ lkSfRtLiveMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2) ∧
      1280 ≤ p.2 ∧ p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (checkSfFlatEntry lkSfRtX64AllFlat 1280)
      lkSfAccX64Ext0 lkSfExt1bSrcX64 = true := by t_kernel_rfl
  intro p hp
  obtain ⟨idx, hw⟩ := checkSfZip_mem hchk p hp
  obtain ⟨⟨f, hf, hnm, has, hrs, hge⟩, hfit⟩ :=
    checkSfFlatEntry_sound lkSfRtLiveMod_fns_flat hw
  exact ⟨⟨f, hf, hnm, has, hrs⟩, hge, hfit⟩

theorem lkSfX64_hExt1bEq :
    ∀ p ∈ lkSfAccX64Ext0, ∀ q ∈ lkSfAccX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfExt1bAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExt1bDisj :
    ∀ p ∈ lkSfAccX64Ext0, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name := by
  rw [lkSfAccHookMod_fns_flat, List.map_map]
  intro p hp
  exact disj_of_append_nodup lkSfExt1bAndFns_nodup p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp)

theorem lkSfX64_hExt2PlainMem :
    ∀ p ∈ lkSfTcX64PlainExtBounds,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1536 ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧
      x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfTcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (fun p (w : Nat × Nat) =>
      match w.1 with
      | 0 => checkSfFlatEntry lkSfRtX64AllFlat 1280 p w.2
      | _ => checkSfFlatEntry lkSfAccX64AllFlat 1536 p w.2)
      lkSfTcX64PlainExtBounds lkSfExt2PlainSrcX64 = true := by t_kernel_rfl
  have hleg : lkSfTcX64PlainExtBounds.all (fun p =>
      (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2)) = true := by t_kernel_rfl
  have hmap : lkSfTcX64PlainExtBounds.map Prod.fst = lkSfTcX64ExtSigs := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem hchk p hp
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hleg p hp)
  have huniq : ∀ e ∈ lkSfTcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e he hnm
    have hp1 : p.1 ∈ lkSfTcX64ExtSigs := by rw [← hmap]; exact List.mem_map_of_mem hp
    have heq := eq_of_map_nodup lkSfX64_hExtSigs2Nodup e he p.1 hp1 hnm
    rw [heq]; exact ⟨rfl, rfl⟩
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfRtLiveMod_fns_flat hw
    exact ⟨Or.inl hf, beq_iff_eq.mp ha, beq_iff_eq.mp hr, huniq, hfit⟩
  | _ + 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfAccHookMod_fns_flat hw
    exact ⟨Or.inr hf, beq_iff_eq.mp ha, beq_iff_eq.mp hr, huniq, hfit⟩

theorem lkSfX64_hExt2PlainEq :
    ∀ p ∈ lkSfTcX64PlainExtBounds, ∀ q ∈ lkSfTcX64PlainExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hmap : lkSfTcX64PlainExtBounds.map (fun p => p.1.1) = lkSfTcX64ExtSigs.map Prod.fst := by
    t_kernel_rfl
  have hnd : (lkSfTcX64PlainExtBounds.map (fun p => p.1.1)).Nodup := by
    rw [hmap]; exact lkSfX64_hExtSigs2Nodup
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExtSyncMem :
    ∀ p ∈ lkSfSyncX64PlainExt0,
      (∃ f ∈ lkSfTcX64PlainBudgetMod.toModule.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 7168 ≤ p.2) ∧
      p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (checkSfFlatEntry lkSfTcX64FlatFns 7168)
      lkSfSyncX64PlainExt0 lkSfExtSyncSrcX64 = true := by t_kernel_rfl
  intro p hp
  obtain ⟨idx, hw⟩ := checkSfZip_mem hchk p hp
  exact checkSfFlatEntry_sound lkSfTcX64PlainBudgetMod_fns_flat_eq hw

theorem lkSfX64_hExtSyncEq :
    ∀ p ∈ lkSfSyncX64PlainExt0, ∀ q ∈ lkSfSyncX64PlainExt0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfExtSyncAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExtSyncDisj :
    ∀ p ∈ lkSfSyncX64PlainExt0, p.1.1 ∉ lkSfSyncMod.fns.map Fn.name := by
  rw [lkSfSyncMod_fns_flat, List.map_map]
  intro p hp
  exact disj_of_append_nodup lkSfExtSyncAndFns_nodup p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp)

theorem lkSfX64_hExtModeVMem :
    ∀ p ∈ lkSfModeVX64Ext0,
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
      lkSfModeVX64Ext0 lkSfExtModeVSrcX64 = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem hchk p hp
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfRtLiveMod_fns_flat hw
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfAccHookMod_fns_flat hw
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfTcX64PlainBudgetMod_fns_flat_eq hw
    exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | _ + 3 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfSyncMod_fns_flat hw
    exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

theorem lkSfX64_hExtModeVEq :
    ∀ p ∈ lkSfModeVX64Ext0, ∀ q ∈ lkSfModeVX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfExtModeVAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExtModeVDisj :
    ∀ p ∈ lkSfModeVX64Ext0, p.1.1 ∉ lkSfModeVMod.fns.map Fn.name := by
  rw [lkSfModeVMod_fns_flat, List.map_map]
  intro p hp
  exact disj_of_append_nodup lkSfExtModeVAndFns_nodup p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp)

theorem lkSfX64_hExt2Mem :
    ∀ p ∈ lkSfTcX64ExtBounds,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8704 ≤ p.2)) ∧
      x64LegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧
      x64LegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfTcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (fun p (w : Nat × Nat) =>
      match w.1 with
      | 0 => checkSfFlatEntry lkSfRtX64AllFlat 1280 p w.2
      | _ => checkSfFlatEntry lkSfAccX64AllFlat 8704 p w.2)
      lkSfTcX64ExtBounds lkSfExt2SrcX64 = true := by t_kernel_rfl
  have hleg : lkSfTcX64ExtBounds.all (fun p =>
      (x64LegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (x64LegalTarget.legalSig p.1.2.2 == p.1.2.2)) = true := by t_kernel_rfl
  have hmap : lkSfTcX64ExtBounds.map Prod.fst = lkSfTcX64ExtSigs := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem hchk p hp
  obtain ⟨ha, hr⟩ := Bool.and_eq_true _ _ |>.mp (List.all_eq_true.mp hleg p hp)
  have huniq : ∀ e ∈ lkSfTcX64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e he hnm
    have hp1 : p.1 ∈ lkSfTcX64ExtSigs := by
      rw [← hmap]; exact List.mem_map_of_mem hp
    have heq := eq_of_map_nodup lkSfX64_hExtSigs2Nodup e he p.1 hp1 hnm
    rw [heq]; exact ⟨rfl, rfl⟩
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfRtLiveMod_fns_flat hw
    exact ⟨Or.inl hf, beq_iff_eq.mp ha, beq_iff_eq.mp hr, huniq, hfit⟩
  | _ + 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfAccHookMod_fns_flat hw
    exact ⟨Or.inr hf, beq_iff_eq.mp ha, beq_iff_eq.mp hr, huniq, hfit⟩

theorem lkSfX64_hExt2Eq :
    ∀ p ∈ lkSfTcX64ExtBounds, ∀ q ∈ lkSfTcX64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hmap : lkSfTcX64ExtBounds.map (fun p => p.1.1) = lkSfTcX64ExtSigs.map Prod.fst := by
    t_kernel_rfl
  have hnd : (lkSfTcX64ExtBounds.map (fun p => p.1.1)).Nodup := by
    rw [hmap]; exact lkSfX64_hExtSigs2Nodup
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExt3aMem :
    ∀ p ∈ lkSfIndX64Ext0,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8704 ≤ p.2) ∨
       (∃ f ∈ lkSfTcX64BudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 18432 ≤ p.2)) ∧
      p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (fun p (w : Nat × Nat) =>
      match w.1 with
      | 0 => checkSfFlatEntry lkSfRtX64AllFlat 1280 p w.2
      | 1 => checkSfFlatEntry lkSfAccX64AllFlat 8704 p w.2
      | _ => checkSfFlatEntry lkSfTcX64FlatFns 18432 p w.2)
      lkSfIndX64Ext0 lkSfExt3aSrcX64 = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem hchk p hp
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfRtLiveMod_fns_flat hw
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfAccHookMod_fns_flat hw
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | _ + 2 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfTcX64BudgetMod_fns_flat_eq hw
    exact ⟨Or.inr (Or.inr hf), hfit⟩

theorem lkSfX64_hExt3aEq :
    ∀ p ∈ lkSfIndX64Ext0, ∀ q ∈ lkSfIndX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfExt3aAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExt3aDisj :
    ∀ p ∈ lkSfIndX64Ext0, p.1.1 ∉ lkSfIndLayerMod.fns.map Fn.name := by
  rw [lkSfIndLayerMod_fns_flat, List.map_map]
  intro p hp
  exact disj_of_append_nodup lkSfExt3aAndFns_nodup p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp)

theorem lkSfX64_hExt3bMem :
    ∀ p ∈ lkSfAdX64Ext0,
      ((∃ f ∈ lkSfRtLiveMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 1280 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 8704 ≤ p.2) ∨
       (∃ f ∈ lkSfTcX64BudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 18432 ≤ p.2) ∨
       (∃ f ∈ lkSfIndLayerMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 22528 ≤ p.2)) ∧
      p.2 + x64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : checkSfZip (fun p (w : Nat × Nat) =>
      match w.1 with
      | 0 => checkSfFlatEntry lkSfRtX64AllFlat 1280 p w.2
      | 1 => checkSfFlatEntry lkSfAccX64AllFlat 8704 p w.2
      | 2 => checkSfFlatEntry lkSfTcX64FlatFns 18432 p w.2
      | _ => checkSfFlatEntry lkSfIndX64AllFlat 22528 p w.2)
      lkSfAdX64Ext0 lkSfExt3bSrcX64 = true := by t_kernel_rfl
  intro p hp
  obtain ⟨⟨lay, idx⟩, hw⟩ := checkSfZip_mem hchk p hp
  match lay with
  | 0 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfRtLiveMod_fns_flat hw
    exact ⟨Or.inl hf, hfit⟩
  | 1 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfAccHookMod_fns_flat hw
    exact ⟨Or.inr (Or.inl hf), hfit⟩
  | 2 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfTcX64BudgetMod_fns_flat_eq hw
    exact ⟨Or.inr (Or.inr (Or.inl hf)), hfit⟩
  | _ + 3 =>
    obtain ⟨hf, hfit⟩ := checkSfFlatEntry_sound lkSfIndLayerMod_fns_flat hw
    exact ⟨Or.inr (Or.inr (Or.inr hf)), hfit⟩

theorem lkSfX64_hExt3bEq :
    ∀ p ∈ lkSfAdX64Ext0, ∀ q ∈ lkSfAdX64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hnd := (List.nodup_append.mp lkSfExt3bAndFns_nodup).1
  intro p hp q hq hnm
  exact congrArg Prod.snd (eq_of_map_nodup hnd p hp q hq hnm)

theorem lkSfX64_hExt3bDisj :
    ∀ p ∈ lkSfAdX64Ext0, p.1.1 ∉ lkSfAdLayerMod.fns.map Fn.name := by
  rw [lkSfAdLayerMod_fns_flat, List.map_map]
  intro p hp
  exact disj_of_append_nodup lkSfExt3bAndFns_nodup p.1.1
    (List.mem_map_of_mem (f := fun q : SigEntry × Nat => q.1.1) hp)

/-! ## 4. Per-Layer `FnSpecGen` / `FnSpec` Theorems (`<= std3`) -/

theorem lkSfTcX64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkSfTcX64ExtBounds,
      x64Target.FnSpec lkSfTcX64SccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkSfTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkSfTcX64BudgetMod.toModule.fns) :
    x64Target.Defined lkSfTcX64SccCert.host f.name ∧
    x64Target.FnSpec lkSfTcX64SccCert.host f.name
      (legalEnv x64LegalTarget
        (Env.onlyFn f (lkSfTcX64SccCert.sem Γ₀))
        f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
      (lkSfTcX64SccCert.bound f.name) 0 := by
  have hext' : ∀ p ∈ lkSfTcX64ExtBounds,
      lkSfTcX64Target.FnSpec lkSfTcX64SccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkSfTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
    fun p hp => targetNoPostPair_fnSpecGen_iff.mpr (hext p hp)
  have hres := lkSfTcX64SccCert.fnSpec_linked Γ₀ lkSfX64_hExtSigs2Nodup lkSfX64_hL2DisjExt
    lkSfTcX64BudgetMod_wf hext' lkSfX64_hExt2Eq
    (Target.TablesOk_nil lkSfTcX64Target _) hf
  exact ⟨hres.1, targetNoPostPair_fnSpecGen_iff.mp hres.2⟩

theorem lkSfTcX64Plain_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkSfTcX64PlainExtBounds,
      x64Target.FnSpec lkSfTcX64PlainSccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkSfTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkSfTcX64PlainBudgetMod.toModule.fns) :
    x64Target.Defined lkSfTcX64PlainSccCert.host f.name ∧
    x64Target.FnSpec lkSfTcX64PlainSccCert.host f.name
      (legalEnv x64LegalTarget
        (Env.onlyFn f (lkSfTcX64PlainSccCert.sem Γ₀))
        f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
      (lkSfTcX64PlainSccCert.bound f.name) 0 := by
  have hext' : ∀ p ∈ lkSfTcX64PlainExtBounds,
      lkSfTcX64Target.FnSpec lkSfTcX64PlainSccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkSfTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
    fun p hp => targetNoPostPair_fnSpecGen_iff.mpr (hext p hp)
  have hres := lkSfTcX64PlainSccCert.fnSpec_linked Γ₀ lkSfX64_hExtSigs2Nodup
    lkSfX64_hL2PlainDisjExt lkSfTcX64PlainBudgetMod_wf hext' lkSfX64_hExt2PlainEq
    (Target.TablesOk_nil lkSfTcX64Target _) hf
  exact ⟨hres.1, targetNoPostPair_fnSpecGen_iff.mp hres.2⟩

theorem lkSfRtX64_all_fnSpecGen
    {host : lkSfRtX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfRtLiveMod)
    (hconf : RoState.ConformsAt lkSfRtLiveMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfRtX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog host) k₀)
    (hu : lkSfRtX64Targ.LabelsUnique host)
    (hro : lkSfRtX64Targ.RoAddrOk host ro) (hca : lkSfRtX64Targ.CodeAddrOk host ro)
    {f : Fn} (hf : f ∈ lkSfRtLiveMod.fns) :
    lkSfRtX64Targ.Defined host f.name ∧
      lkSfRtX64Targ.FnSpecGen host (some ro) (lkSfRtX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfRtX64Cert.bound f.name) 0 :=
  lkSfRtX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfRtX64Targ host) hro hca
    (fun hci => nomatch hci) (fun _ h => nomatch h) (fun _ h => nomatch h)
    (fun _ h => nomatch h) hf

theorem lkSfAccX64Plain_all_fnSpecGen
    {host : lkSfRtX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {k₀ : Nat}
    (hfns : ∀ g ∈ lkSfAccHookMod.fns, g.Wf ∧
      ∀ xs m P E, Γ ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec g.body xs m P E)
    (hc : lkSfAccX64PlainCert.code.IsInfixAt (lkSfRtX64Targ.mach.prog host) k₀)
    (hu : lkSfRtX64Targ.LabelsUnique host)
    (hro : lkSfRtX64Targ.RoAddrOk host ro) (hca : lkSfRtX64Targ.CodeAddrOk host ro)
    (hext : ∀ p ∈ lkSfAccX64Ext0,
      lkSfRtX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfAccX64Ext0, ∀ q ∈ lkSfAccX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfAccX64Ext0, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) :
    lkSfRtX64Targ.Defined host f.name ∧
      lkSfRtX64Targ.FnSpecGen host (some ro) (lkSfRtX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfAccX64PlainCert.bound f.name) 0 :=
  directCertGen_fnSpecGen_of_fnsOk lkSfAccX64PlainCert lkSfAccHookMod_fns_nodup hfns hc hu
    (Target.TablesOk_nil lkSfRtX64Targ host) hro hca (fun _ => codeSpecOk_lkSfBot)
    hext hext_eq hext_disj hf

theorem lkSfSyncX64Plain_all_fnSpecGen
    {host : lkSfAdX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {k₀ : Nat}
    (hfns : ∀ g ∈ lkSfSyncMod.fns, g.Wf ∧
      ∀ xs m P E, Γ ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (Γ ro) lkSfBotCodeSpec g.body xs m P E)
    (hc : lkSfSyncX64PlainCert.code.IsInfixAt (lkSfAdX64Targ.mach.prog host) k₀)
    (hu : lkSfAdX64Targ.LabelsUnique host)
    (hro : lkSfAdX64Targ.RoAddrOk host ro) (hca : lkSfAdX64Targ.CodeAddrOk host ro)
    (hext : ∀ p ∈ lkSfSyncX64PlainExt0,
      lkSfAdX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfSyncX64PlainExt0, ∀ q ∈ lkSfSyncX64PlainExt0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfSyncX64PlainExt0, p.1.1 ∉ lkSfSyncMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfSyncMod.fns) :
    lkSfAdX64Targ.Defined host f.name ∧
      lkSfAdX64Targ.FnSpecGen host (some ro) (lkSfAdX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfSyncX64PlainCert.bound f.name) 0 :=
  directCertGen_fnSpecGen_of_fnsOk lkSfSyncX64PlainCert lkSfSyncMod_fns_nodup hfns hc hu
    (Target.TablesOk_nil lkSfAdX64Targ host) hro hca (fun hci => nomatch hci)
    hext hext_eq hext_disj hf

theorem lkSfModeVX64_all_fnSpecGen
    {host : lkSfAdX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hfns : ∀ g ∈ lkSfModeVMod.fns, g.Wf ∧
      ∀ xs m P E, Γ ro g.name g.as g.rs xs m P E →
        Func.wpRoInd ro (Γ ro) (Ψ ro) g.body xs m P E)
    (hc : lkSfModeVX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog host) k₀)
    (hu : lkSfAdX64Targ.LabelsUnique host)
    (hro : lkSfAdX64Targ.RoAddrOk host ro) (hca : lkSfAdX64Targ.CodeAddrOk host ro)
    (hcs : lkSfAdX64Targ.CodeSpecOk host ro (Ψ ro) 1024 0)
    (hext : ∀ p ∈ lkSfModeVX64Ext0,
      lkSfAdX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfModeVX64Ext0, ∀ q ∈ lkSfModeVX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfModeVX64Ext0, p.1.1 ∉ lkSfModeVMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfModeVMod.fns) :
    lkSfAdX64Targ.Defined host f.name ∧
      lkSfAdX64Targ.FnSpecGen host (some ro) (lkSfAdX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfModeVX64Cert.bound f.name) 0 :=
  directCertGen_fnSpecGen_of_fnsOk lkSfModeVX64Cert lkSfModeVMod_fns_nodup hfns hc hu
    (Target.TablesOk_nil lkSfAdX64Targ host) hro hca (fun _ => hcs)
    hext hext_eq hext_disj hf

theorem lkSfAccX64_all_fnSpecGen
    {host : lkSfRtX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfAccHookMod)
    (hconf : RoState.ConformsAt lkSfAccHookMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfAccX64Cert.code.IsInfixAt (lkSfRtX64Targ.mach.prog host) k₀)
    (hu : lkSfRtX64Targ.LabelsUnique host)
    (hro : lkSfRtX64Targ.RoAddrOk host ro) (hca : lkSfRtX64Targ.CodeAddrOk host ro)
    (hcs : lkSfRtX64Targ.CodeSpecOk host ro (Ψ ro) 8192 0)
    (hext : ∀ p ∈ lkSfAccX64Ext0,
      lkSfRtX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfAccX64Ext0, ∀ q ∈ lkSfAccX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfAccX64Ext0, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) :
    lkSfRtX64Targ.Defined host f.name ∧
      lkSfRtX64Targ.FnSpecGen host (some ro) (lkSfRtX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfAccX64Cert.bound f.name) 0 :=
  lkSfAccX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfRtX64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkSfIndX64_all_fnSpecGen
    {host : lkSfAdX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfIndLayerMod)
    (hconf : RoState.ConformsAt lkSfIndLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfIndX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog host) k₀)
    (hu : lkSfAdX64Targ.LabelsUnique host)
    (hro : lkSfAdX64Targ.RoAddrOk host ro) (hca : lkSfAdX64Targ.CodeAddrOk host ro)
    (hcs : lkSfAdX64Targ.CodeSpecOk host ro (Ψ ro) 19456 0)
    (hext : ∀ p ∈ lkSfIndX64Ext0,
      lkSfAdX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfIndX64Ext0, ∀ q ∈ lkSfIndX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfIndX64Ext0, p.1.1 ∉ lkSfIndLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfIndLayerMod.fns) :
    lkSfAdX64Targ.Defined host f.name ∧
      lkSfAdX64Targ.FnSpecGen host (some ro) (lkSfAdX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfIndX64Cert.bound f.name) 0 :=
  lkSfIndX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfAdX64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkSfAdX64_all_fnSpecGen
    {host : lkSfAdX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfAdLayerMod)
    (hconf : RoState.ConformsAt lkSfAdLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfAdX64Cert.code.IsInfixAt (lkSfAdX64Targ.mach.prog host) k₀)
    (hu : lkSfAdX64Targ.LabelsUnique host)
    (hro : lkSfAdX64Targ.RoAddrOk host ro) (hca : lkSfAdX64Targ.CodeAddrOk host ro)
    (hcs : lkSfAdX64Targ.CodeSpecOk host ro (Ψ ro) 24576 0)
    (hext : ∀ p ∈ lkSfAdX64Ext0,
      lkSfAdX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfAdX64Ext0, ∀ q ∈ lkSfAdX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfAdX64Ext0, p.1.1 ∉ lkSfAdLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfAdLayerMod.fns) :
    lkSfAdX64Targ.Defined host f.name ∧
      lkSfAdX64Targ.FnSpecGen host (some ro) (lkSfAdX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfAdX64Cert.bound f.name) 0 :=
  lkSfAdX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfAdX64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

/-! ## 5. Combined Directive Stream, 2-Pass `RealizationRoAt`, & `byteSemRoRel` Packaging -/

/-- Complete 5-stage certified x86-64 directive stream (`861` fns, `0` `UpstreamEnv`). -/
@[expose] def lkSfX64AllCode : List x64Target.Directive :=
  lkSfRtX64AllCode ++ lkSfAccX64AllCode ++ lkSfTcX64AllCode ++
    lkSfIndX64AllCode ++ lkSfAdX64AllCode

theorem lkSfX64AllCode_eq :
    lkSfX64AllCode =
      @List.append x64Target.Directive
        (@List.append x64Target.Directive
          (@List.append x64Target.Directive
            (@List.append x64Target.Directive
              lkSfRtX64Cert.code lkSfAccX64Cert.code)
            lkSfTcX64SccCert.code)
          lkSfIndX64Cert.code)
        lkSfAdX64Cert.code := by
  dsimp only [lkSfX64AllCode]
  rw [lkSfRtX64Cert_code_eq, lkSfAccX64Cert_code_eq, lkSfTcX64SccCert_code_eq,
      lkSfIndX64Cert_code_eq, lkSfAdX64Cert_code_eq]
  rfl

theorem lkSfX64AllCode_noBareRel :
    Amd64.Native.noBareRelLabelProg lkSfX64AllCode = true := by
  dsimp only [lkSfX64AllCode]
  simp only [Amd64.Native.noBareRelLabelProg_append,
    lkSfRtX64AllCode_noBareRel, lkSfAccX64AllCode_noBareRel,
    lkSfTcX64AllCode_noBareRel, lkSfIndX64AllCode_noBareRel,
    lkSfAdX64AllCode_noBareRel, Bool.and_self]

/-- Unconditional 2-pass non-reentrant dual-budget 5-stage compiled x86-64 DAG (`<= std3`). -/
@[expose] noncomputable def lkSfX64CompiledDag :
    LkSf5StageCompiled x64Machine lkSfTcX64Layout x64LegalTarget lkSfTcX64LabelClean
      lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule lkSfTcX64BudgetMod.toModule
      lkSfRtX64Ctx lkSfAccX64PlainCtx lkSfSyncX64PlainCtx lkSfModeVX64Ctx
      lkSfAccX64Ctx lkSfIndX64Ctx lkSfAdX64Ctx
      lkSfAccX64Ext0 lkSfTcX64PlainExtBounds lkSfSyncX64PlainExt0 lkSfModeVX64Ext0
      lkSfTcX64ExtBounds lkSfIndX64Ext0 lkSfAdX64Ext0 lkSfTcX64ExtSigs
      1280 1536 7168 7424 8192 8704 18432 22528 32768
      1024 8192 19456 24576 where
  hL1Ro := rfl
  hL1Nodup := lkSfRtX64_fns_nodup
  hL3aNodup := lkSfIndX64_fns_nodup
  hL3bNodup := lkSfAdX64_fns_nodup
  hCoreVmMem := lk_sf_corevm_exec_cb_mem_rtLive
  hTbl1 := rfl
  hTbl1bPlain := rfl
  hTblSyncPlain := rfl
  hTblModeV := rfl
  hTbl1b := rfl
  hTbl3a := rfl
  hTbl3b := rfl
  hNoInd1 := rfl
  hNoIndSync := rfl
  hInd1bPlain := rfl
  hIndMv := rfl
  hInd1b := rfl
  hInd3a := rfl
  hInd3b := rfl
  hb1 := by change 1280 + 8 ≤ 2 ^ 64; omega
  hb1bPlain := by change 1536 + 8 ≤ 2 ^ 64; omega
  hb2Plain := by change 7168 + 8 ≤ 2 ^ 64; omega
  hbSyncPlain := by change 7424 + 8 ≤ 2 ^ 64; omega
  hbModeV := by change 8192 + 8 ≤ 2 ^ 64; omega
  hb1b := by change 8704 + 8 ≤ 2 ^ 64; omega
  hb2 := by change 18432 + 8 ≤ 2 ^ 64; omega
  hb3a := by change 22528 + 8 ≤ 2 ^ 64; omega
  hindMvFit := by change 1024 + 8 ≤ 2 ^ 64; omega
  hind1bFit := by change 8192 + 8 ≤ 2 ^ 64; omega
  hind3aFit := by change 19456 + 8 ≤ 2 ^ 64; omega
  hind3bFit := by change 24576 + 8 ≤ 2 ^ 64; omega
  hb1Le3b := by omega
  hind1bLe3b := by omega
  hb3aLe3b := by omega
  hb3bMax := Nat.le_refl 32768
  certL1 := lkSfRtX64Cert
  certL1bPlain := lkSfAccX64PlainCert
  certL2Plain := lkSfTcX64PlainSccCert
  certSyncPlain := lkSfSyncX64PlainCert
  certModeV := lkSfModeVX64Cert
  certL1b := lkSfAccX64Cert
  certL2 := lkSfTcX64SccCert
  certL3a := lkSfIndX64Cert
  certL3b := lkSfAdX64Cert
  hCode1bPlain := lkSfAccX64PlainCert_code_eq_acc
  hCode2Plain := lkSfTcX64PlainSccCert_code_eq_tc
  hSyncSub := lkSfSyncX64PlainCert_sub
  hModeVSub := lkSfModeVX64Cert_sub
  hCoreVmBound := lkSfCoreVmX64_bound_le_indMv
  hModeVBound := lkSfModeVX64_bound_le_ind1b
  hIndCbBounds := lkSfIndCbX64_bounds
  hAdCbBounds := lkSfAdCbX64_bounds
  hL2PlainWf := lkSfTcX64PlainBudgetMod_wf
  hL2PlainLeg := lkSfTcX64PlainBudgetMod_leg
  hL2PlainDisjExt := lkSfX64_hL2PlainDisjExt
  hL2Wf := lkSfTcX64BudgetMod_wf
  hL2Leg := lkSfTcX64BudgetMod_leg
  hExtSigs2Nodup := lkSfX64_hExtSigs2Nodup
  hL2DisjExt := lkSfX64_hL2DisjExt
  hExt1bMem := lkSfX64_hExt1bMem
  hExt1bEq := lkSfX64_hExt1bEq
  hExt1bDisj := lkSfX64_hExt1bDisj
  hExt2PlainMem := lkSfX64_hExt2PlainMem
  hExt2PlainEq := lkSfX64_hExt2PlainEq
  hExtSyncMem := lkSfX64_hExtSyncMem
  hExtSyncEq := lkSfX64_hExtSyncEq
  hExtSyncDisj := lkSfX64_hExtSyncDisj
  hExtModeVMem := lkSfX64_hExtModeVMem
  hExtModeVEq := lkSfX64_hExtModeVEq
  hExtModeVDisj := lkSfX64_hExtModeVDisj
  hExt2Mem := lkSfX64_hExt2Mem
  hExt2Eq := lkSfX64_hExt2Eq
  hExt3aMem := lkSfX64_hExt3aMem
  hExt3aEq := lkSfX64_hExt3aEq
  hExt3aDisj := lkSfX64_hExt3aDisj
  hExt3bMem := lkSfX64_hExt3bMem
  hExt3bEq := lkSfX64_hExt3bEq
  hExt3bDisj := lkSfX64_hExt3bDisj

/-- Assembled NX x86-64 `RoCodeImage` build witness for `lkSfX64AllCode` exporting all `31`
`lkSfRoExports` (`20` public entrypoints + all `13` `.fnAddr` callbacks), empty `.rodata`, and
verified strictly-positive in-bounds callback offsets (`checkSfCbOffsetsPos img = true`). -/
@[expose] def lkSfX64Built (img : RoCodeImage) : Prop :=
  Amd64.Native.assembleX64RoCodeImage {} lkSfRoExports lkSfX64AllCode [] = .ok img ∧
  img.rodataOff = img.text.size ∧
  checkSfCbOffsetsPos img = true

/-- Constructive Plain-mode `LkSf5StageCodeSpecOk` on `x64RoHostOfBuild` (`0` extra assumptions!).
-/
theorem lkSfX64_codeSpecOk_plain (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (Γplain Γ : RoState → Env) :
    LkSf5StageCodeSpecOk x64Target img
      (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
      Γplain Γ (lkSfCoreVmCodeSpec Γplain) (fun _ => lkSfBotCodeSpec)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ) 1024 8192 19456 24576 :=
  lkSf_codeSpecOk_plain

/-- Constructive Mode-V `LkSf5StageCodeSpecOk` on `x64RoHostOfBuild` (`0` extra assumptions!). -/
theorem lkSfX64_codeSpecOk_modeV (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (Γplain Γ : RoState → Env) :
    LkSf5StageCodeSpecOk x64Target img
      (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
      Γplain Γ (lkSfCoreVmCodeSpec Γplain) (lkSfModeVCodeSpec Γplain)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ) 1024 8192 19456 24576 :=
  lkSf_codeSpecOk_modeV

/-- **Master X64 2-Pass 5-Stage `RealizationRoAt Amd64.Native.byteSemRoRel` Builder
(`<= std3`, `0` mock `NativeSem`):** composes Pass 1 (`Plain`) + Pass 2 (`Mode-V`) on the SAME
assembled `RoCodeImage` host family `x64RoHostOfBuild` (`lkSfRoExports`, all `13` `.fnAddr`
callbacks exported!) onto REAL `Amd64.Native.byteSemRoRel`. -/
@[expose] noncomputable def lkSfX64RealizationRoAt
    (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk x64Target img
      (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
      Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b 1024 8192 19456 24576) :
    RealizationRoAt Amd64.Native.byteSemRoRel lkSfAdLayerMod Γ Ψ3b :=
  letI : PostPairOkTables (targetNoPostPair x64Machine.abi.T) :=
    postPairOkTables_id (targetNoPostPair x64Machine.abi.T)
  lkSf_realize5Stage_roAt
    (N := x64Machine) (L := x64LowInitOps) rfl x64LowInitOk
    lkSfX64CompiledDag lkSfRoExports lkSfX64AllCode lkSfX64AllCode_eq
    img hbuilt.2.1
    (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
    (Amd64.Native.x64_roHostBuildOk {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1
      lkSfX64AllCode_noBareRel)
    Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b hwp hcs

/-- Closed Plain-mode X64 `RealizationRoAt` with `0` `CodeSpecOk` hypotheses! -/
@[expose] noncomputable def lkSfX64RealizationRoAt_plain
    (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (Γplain Γ : RoState → Env)
    (hwp : LkSf5StageWpHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (fun _ => lkSfBotCodeSpec)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)) :
    RealizationRoAt Amd64.Native.byteSemRoRel lkSfAdLayerMod Γ (lkSfAdCodeSpec Γplain Γ) :=
  lkSfX64RealizationRoAt img hbuilt Γplain Γ _ _ _ _ hwp
    (lkSfX64_codeSpecOk_plain img hbuilt Γplain Γ)

/-- Closed Mode-V X64 `RealizationRoAt` with `0` `CodeSpecOk` hypotheses! -/
@[expose] noncomputable def lkSfX64RealizationRoAt_modeV
    (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (Γplain Γ : RoState → Env)
    (hwp : LkSf5StageWpHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (lkSfModeVCodeSpec Γplain)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀)) :
    RealizationRoAt Amd64.Native.byteSemRoRel lkSfAdLayerMod Γ (lkSfAdCodeSpec Γplain Γ) :=
  lkSfX64RealizationRoAt img hbuilt Γplain Γ _ _ _ _ hwp
    (lkSfX64_codeSpecOk_modeV img hbuilt Γplain Γ)

/-- Direct X64 `img.Spec` lifter threading `LkSfCodeAddrsNonNull ro` (all 13 `.fnAddr` callbacks
resolved to non-null code addresses!) into BOTH `hwp` AND `hbodySpec` (`<= std3`). -/
theorem lkSfX64_spec_of_entries
    (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (Γplain Γ : RoState → Env) (Ψmv Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk x64Target img
      (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
      Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b 1024 8192 19456 24576)
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (Ψ3b ro) body (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel dom fn abi post :=
  letI : PostPairOkTables (targetNoPostPair x64Machine.abi.T) :=
    postPairOkTables_id (targetNoPostPair x64Machine.abi.T)
  lkSf_realize5Stage_spec_of_entries
    (N := x64Machine) (L := x64LowInitOps) rfl x64LowInitOk
    lkSfX64CompiledDag lkSfRoExports lkSfX64AllCode lkSfX64AllCode_eq
    img hbuilt.2.1 hbuilt.2.2
    (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
    (Amd64.Native.x64_roHostBuildOk {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1
      lkSfX64AllCode_noBareRel)
    Γplain Γ Ψmv Ψ1b Ψ3a Ψ3b hwp hcs hfn body hmemFn hsw hdomArena hbodySpec

/-- Closed Plain-mode X64 `img.Spec` lifter (`0` `CodeSpecOk` hypotheses, `LkSfCodeAddrsNonNull`
threaded directly into `hwp` and `hbodySpec`!). -/
theorem lkSfX64_spec_of_entries_plain
    (img : RoCodeImage) (hbuilt : lkSfX64Built img) (Γplain Γ : RoState → Env)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (fun _ => lkSfBotCodeSpec)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro) body
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel dom fn abi post :=
  lkSfX64_spec_of_entries img hbuilt Γplain Γ _ _ _ _ hwp
    (lkSfX64_codeSpecOk_plain img hbuilt Γplain Γ) hfn body hmemFn hsw hdomArena hbodySpec

/-- Closed Mode-V X64 `img.Spec` lifter (`0` `CodeSpecOk` hypotheses, `LkSfCodeAddrsNonNull`
threaded directly into `hwp` and `hbodySpec`!). -/
theorem lkSfX64_spec_of_entries_modeV
    (img : RoCodeImage) (hbuilt : lkSfX64Built img) (Γplain Γ : RoState → Env)
    (hwp : LkSf5StageWpHypWithAddrs lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain Γ
      (lkSfCoreVmCodeSpec Γplain) (lkSfModeVCodeSpec Γplain)
      (lkSfIndCodeSpec Γ) (lkSfAdCodeSpec Γplain Γ)
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    {fn : Sym} {abi : NativeAbi} {dom : NativeDom} {post : NativePost}
    (hfn : fn ∈ lkSfRoExports)
    (body : Func (nativeSig abi.args.toList) [i64])
    (hmemFn : (⟨fn, nativeSig abi.args.toList, [i64], body⟩ : Fn) ∈ lkSfAdLayerMod.fns)
    (hsw : abi.scratchWellFormed = true)
    (hdomArena : ∀ ins, dom ins = true → nativeArenaDom abi maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ ro, RoConformsAt lkSfAdLayerMod ro → LkSfCodeAddrsNonNull ro →
      ∀ ins, dom ins = true → ∀ inBufs scrBufs,
        ArenaMatchesInputs inBufs ins → ArenaMatchesScratch scrBufs abi.scratch →
        ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
        ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
          Func.wpRoInd ro (Γ ro) (lkSfAdCodeSpec Γplain Γ ro) body
            (nativeArgs inBufs scrBufs abi.args.toList) m
            (fun rets m' => ∃ outs : NativeOutputs,
              ArenaReadsOuts m' scrBufs abi.outs outs ∧ post ins ⟨rets.1, outs⟩)
            (fun _ _ _ _ => False)) :
    img.Spec Amd64.Native.byteSemRoRel dom fn abi post :=
  lkSfX64_spec_of_entries img hbuilt Γplain Γ _ _ _ _ hwp
    (lkSfX64_codeSpecOk_modeV img hbuilt Γplain Γ) hfn body hmemFn hsw hdomArena hbodySpec

private theorem lkSf_nativeCertRoAt_dom {sem : RoNativeSem}
    (C : LkSingleFileWpCertBundleRoAt) (hMod : C.mod = lkSfAdLayerMod)
    (R : RealizationRoAt sem lkSfAdLayerMod C.env C.codeSpec)
    (hexp : C.entry ∈ R.exports) :
    (lkSf_nativeCertRoAt_of_realize C hMod R hexp).dom = C.dom := by
  rcases C with ⟨mod, env, cs, entry, abi, dom, declsOf, specB8, specStd3⟩
  dsimp only at hMod hexp R ⊢
  subst hMod
  rfl

/-- **Master Real x86-64 `byteSemRoRel` + `JitWpX64` SingleFile Soundness Theorem (`<= std3`):**
plugs `lkSfX64RealizationRoAt` + any `LkSingleFileWpCertBundleRoAt` over `lkSfAdLayerMod`
directly into `lkSf_nativeCertRoAt_of_realize` and `lkSingleFile_x64_byteSemRoRel_of_certs`
with REAL `Amd64.Native.byteSemRoRel` and REAL `JitWpX64.jitWpX64Backend`. -/
theorem lkSfX64_byteSemRoRel_sound
    (img : RoCodeImage) (hbuilt : lkSfX64Built img)
    (C : LkSingleFileWpCertBundleRoAt) (hMod : C.mod = lkSfAdLayerMod)
    (hEntry : C.entry ∈ lkSfPublicSyms)
    (Γplain : RoState → Env) (Ψmv Ψ1b Ψ3a : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHyp lkSfRtLiveMod lkSfTcX64PlainBudgetMod.toModule
      lkSfTcX64BudgetMod.toModule Γplain C.env Ψmv Ψ1b Ψ3a C.codeSpec
      (fun Γ₀ => lkSfTcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfTcX64SccCert.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk x64Target img
      (Amd64.Native.x64RoHostOfBuild {} lkSfRoExports lkSfX64AllCode [] img hbuilt.1)
      Γplain C.env Ψmv Ψ1b Ψ3a C.codeSpec 1024 8192 19456 24576)
    {ins : NativeInputs} (hdom : C.dom ins = true) :
    let R := lkSfX64RealizationRoAt img hbuilt Γplain C.env Ψmv Ψ1b Ψ3a C.codeSpec hwp hcs
    let N := lkSf_nativeCertRoAt_of_realize C hMod R (lkSfPublicSyms_sub_roExports C.entry hEntry)
    N.image.arch = .x86_64 ∧
    jitWpX64Backend.arch = .x86_64 ∧
    N.image.Spec Amd64.Native.byteSemRoRel N.dom N.entry N.abi
      (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec Amd64.Native.byteSemRoRel N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns Amd64.Native.byteSemRoRel N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns Amd64.Native.byteSemRoRel N.entry N.abi ins obs → obs.rc = 0#64 →
      LkSingleFileNativePostB8 N.declsOf ins obs) ∧
    (OmegaInaccessible → ∀ obs : NativeObs,
      N.image.Returns Amd64.Native.byteSemRoRel N.entry N.abi ins obs → obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr,
            TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen)
      (hdomB : jitWpX64Backend.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen
          ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        jitWpX64Backend.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  let R := lkSfX64RealizationRoAt img hbuilt Γplain C.env Ψmv Ψ1b Ψ3a C.codeSpec hwp hcs
  let hEntryRo : C.entry ∈ R.exports := lkSfPublicSyms_sub_roExports C.entry hEntry
  let N := lkSf_nativeCertRoAt_of_realize C hMod R hEntryRo
  have hdomN : N.dom ins = true :=
    (congrFun (lkSf_nativeCertRoAt_dom C hMod R hEntryRo) ins).trans hdom
  exact lkSingleFile_x64_byteSemRoRel_of_certs Amd64.Native.byteSemRoRel_arch
    jitWpX64Backend rfl N hdomN

/-! ## 6. End-to-End ELF64 Soundness Directly on Certified `Cert.code` (`<= std3`) -/

theorem lkSfObj1X64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray) (baseAddr : Int64)
    (hl : lowerDirectives lkSfObj1Spec.fnNames
      (lkSfRtX64Cert.code ++ lkSfAccX64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    (∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels
        (lkSfRtX64Cert.code ++ lkSfAccX64Cert.code) lm.labels lm.relocs 0 lm.bytes.size) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have hrel :=
    lowerDirectives_reloc_sound lkSfObj1Spec.fnNames
      (lkSfRtX64Cert.code ++ lkSfAccX64Cert.code) true true lm hl baseAddr
  have hwf := lkSingleFile_elf64_sound (toElf64Input lm) elf hs
  have htx := lkSingleFile_elf64_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2, hwf, htx⟩

theorem lkSfObj2X64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray) (baseAddr : Int64)
    (hl : lowerDirectives lkSfObj2Spec.fnNames
      lkSfTcX64SccCert.code true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    (∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels
        lkSfTcX64SccCert.code lm.labels lm.relocs 0 lm.bytes.size) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have hrel :=
    lowerDirectives_reloc_sound lkSfObj2Spec.fnNames
      lkSfTcX64SccCert.code true true lm hl baseAddr
  have hwf := lkSingleFile_elf64_sound (toElf64Input lm) elf hs
  have htx := lkSingleFile_elf64_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2, hwf, htx⟩

theorem lkSfObj3X64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray) (baseAddr : Int64)
    (hl : lowerDirectives lkSfObj3Spec.fnNames
      (lkSfIndX64Cert.code ++ lkSfAdX64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    (∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels
        (lkSfIndX64Cert.code ++ lkSfAdX64Cert.code) lm.labels lm.relocs 0 lm.bytes.size) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have hrel :=
    lowerDirectives_reloc_sound lkSfObj3Spec.fnNames
      (lkSfIndX64Cert.code ++ lkSfAdX64Cert.code) true true lm hl baseAddr
  have hwf := lkSingleFile_elf64_sound (toElf64Input lm) elf hs
  have htx := lkSingleFile_elf64_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2, hwf, htx⟩

/-! ## 7. Direct Certified ELF64 `ET_REL` Emission (`0` `Spill`, `0` Re-Lowering!) -/

/-- Emit all 3 verified X64 SingleFile ELF64 `.o` objects (`lk_sf_rt_core_env.o`,
`lk_sf_tc_engine.o`, `lk_sf_add_decl_ind.o`) directly from the computable certified directive
streams proven equal to `Cert.code` (`0` `PrintC`, `0` host `cc`, `0` re-lowering!). -/
def emitX64SingleFileObjs (outDir : System.FilePath) : IO (Nat × Nat × Nat) := do
  IO.FS.createDirAll outDir
  let obj1Dirs := lkSfRtX64AllCode ++ lkSfAccX64AllCode
  let obj2Dirs := lkSfTcX64AllCode
  let obj3Dirs := lkSfIndX64AllCode ++ lkSfAdX64AllCode
  let elf1 := assembleDirectivesToElf64 lkSfObj1Spec.fnNames obj1Dirs true true
  let elf2 := assembleDirectivesToElf64 lkSfObj2Spec.fnNames obj2Dirs true true
  let elf3 := assembleDirectivesToElf64 lkSfObj3Spec.fnNames obj3Dirs true true
  let sz1 ← writeElf64Checked (outDir / "lk_sf_rt_core_env.o") .x86_64 elf1
  let sz2 ← writeElf64Checked (outDir / "lk_sf_tc_engine.o") .x86_64 elf2
  let sz3 ← writeElf64Checked (outDir / "lk_sf_add_decl_ind.o") .x86_64 elf3
  pure (sz1, sz2, sz3)

end

end LeanQbeTest.T.Lk4fSingleFileX64Emit
