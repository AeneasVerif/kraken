/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSingleFileArm64RtCert
public import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
public import LeanQbeTest.T.Lk4fSingleFileArm64TcFlat
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS0
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS1
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS2
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS3
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS4
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS5
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS6
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS7
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS8
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS9
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS10
public import LeanQbeTest.T.Lk4fSingleFileArm64TcS11
public import LeanQbeTest.T.Lk4fSingleFileArm64AdCert
public import LeanQbeTest.T.Lk4fSingleFileCommon
public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Arm64.Native.RealizeRo
public import LeanQbe.T.Examples.LeanKernel.Accel.JitWpA64.Cert
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
import LeanQbe.T.MainLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelAssemble
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
meta import LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
meta import LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
meta import LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 SingleFile Verified Certificates, `byteSemRoRel` Realization & ELF64 Emitter

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`, **ZERO runtime `Spill`**,
**ZERO re-lowering**, **ZERO `UpstreamEnv`**, **ZERO mock `NativeSem`**:
1. Combines all 5 strictly stratified SingleFile DAG certificates directly on the REAL Lean 4.38.0
   source modules (`555 + 13 + 136 + 108 + 50 = 862` fns, `maxBound <= 32768 = maxNativeStack`):
   - Layer 1: `lkSfRtArm64Cert` (`lkSfRtLiveSwarMod`, `555` fns, `allowCallInd := false`, `<= 2048`)
   - Layer 1b: `lkSfAccArm64Cert` (`lkSfAccHookMod`, `13` fns, `indBudget := 2048`, `<= 4096`)
   - Layer 2: `lkSfTcArm64SccCert` (`lkSfTcArm64BudgetMod`, `136` fns, Tarjan SCC, `<= 16384`)
   - Layer 3a: `lkSfIndArm64Cert` (`lkSfIndLayerMod`, `108` fns, `indBudget := 18432`, `<= 22528`)
   - Layer 3b: `lkSfAdArm64Cert` (`lkSfAdLayerMod`, `50` fns, `indBudget := 24576`, `<= 32768`)
2. Constructs `lkSfArm64CompiledDag`, `lkSfArm64RealizationRoAt` onto REAL
   `Arm64.Native.byteSemRoRel`, and `lkSfArm64_byteSemRoRel_sound` paired with REAL
   `JitWpA64.jitWpA64Backend`.
3. Proves `lkSfObj{1,2,3}Arm64_elf_sound` directly on certified `Cert.code` and defines
   `emitArm64SingleFileObjs` writing `lk_sf_rt_core_env.o`, `lk_sf_tc_engine.o`, and
   `lk_sf_add_decl_ind.o`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSingleFileArm64Emit

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Arm64.AsmV2.NativeBridge
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Accel
open LeanQbe.T.Examples.LeanKernel.Accel.Cert
open LeanQbe.T.Examples.LeanKernel.Accel.JitWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.ByteSemBridge
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSingleFileSccElab
open LeanQbeTest.T.Lk4fSingleFileArm64RtPlan
open LeanQbeTest.T.Lk4fSingleFileArm64RtCert
open LeanQbeTest.T.Lk4fSingleFileArm64TcPlan
open LeanQbeTest.T.Lk4fSingleFileArm64TcFlat
open LeanQbeTest.T.Lk4fSingleFileArm64AdPlan
open LeanQbeTest.T.Lk4fSingleFileArm64AdCert
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelAssemble

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk4fSingleFileArm64Emit"

local instance : PostPairOkGen lkSfRtArm64Targ := postPairOkGen_noPostPair armTarget
local instance : PostPairOkGen lkSfAdArm64Targ := postPairOkGen_noPostPair armTarget
local instance : PostPairOkTables (targetNoPostPair armTarget) :=
  postPairOkTables_id (targetNoPostPair armTarget)

public section

/-! ## 1. Layer 2 (`Tc`) Tarjan-SCC Certificate (`SccCert.code = AllCode`) -/

run_cmd do
  let tcShard (fi : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSingleFileArm64TcS{sfTcShardOf fi}"
  emitSccAssemble `LeanQbeTest.T.Lk4fSingleFileArm64TcPlan "lkSfTcArm64" tcShard
    ``lkSfTcArm64Target ``lkSfTcArm64Isa ``lkSfTcArm64Layout ``armLegalTarget
    ``lkSfTcArm64LabelClean ``lkSfTcArm64ExtBounds ``lkSfTcArm64ExtSigs
    ``lkSfTcArm64ExportBounds 0 16384 lkSfTcArm64PlanMeta

/-! ## 2. Layer Cardinalities, Ceilings, Cross-Layer & `indBudget` Bounds (`<= std3`) -/

private theorem lkSfRtArm64Mod_fns_eq :
    lkSfRtLiveSwarMod.fns = lkSfRtArm64AllFlat.map TFlatFn.toFn :=
  lkSfRtArm64MatMod_fns_eq.symm.trans lkSfRtArm64MatMod_fns_flat_eq

private theorem lkSfAccArm64Mod_fns_eq :
    lkSfAccHookMod.fns = lkSfAccArm64AllFlat.map TFlatFn.toFn :=
  lkSfAccArm64MatMod_fns_eq.symm.trans lkSfAccArm64MatMod_fns_flat_eq

private theorem lkSfIndArm64Mod_fns_eq :
    lkSfIndLayerMod.fns = lkSfIndArm64AllFlat.map TFlatFn.toFn :=
  lkSfIndArm64MatMod_fns_eq.symm.trans lkSfIndArm64MatMod_fns_flat_eq

private theorem lkSfAdArm64Mod_fns_eq :
    lkSfAdLayerMod.fns = lkSfAdArm64AllFlat.map TFlatFn.toFn :=
  lkSfAdArm64MatMod_fns_eq.symm.trans lkSfAdArm64MatMod_fns_flat_eq

theorem lkSfRtArm64_len : lkSfRtLiveSwarMod.fns.length = 555 := by
  rw [lkSfRtArm64Mod_fns_eq, List.length_map]; t_kernel_rfl

theorem lkSfAccArm64_len : lkSfAccHookMod.fns.length = 13 := by
  rw [lkSfAccArm64Mod_fns_eq, List.length_map]; t_kernel_rfl

theorem lkSfTcArm64_len : lkSfTcArm64BudgetMod.fns.length = 136 := by t_kernel_rfl

theorem lkSfIndArm64_len : lkSfIndLayerMod.fns.length = 108 := by
  rw [lkSfIndArm64Mod_fns_eq, List.length_map]; t_kernel_rfl

theorem lkSfAdArm64_len : lkSfAdLayerMod.fns.length = 50 := by
  rw [lkSfAdArm64Mod_fns_eq, List.length_map]; t_kernel_rfl

theorem lkSfRtArm64_bound_le (nm : Sym) : lkSfRtArm64Cert.bound nm ≤ 2048 :=
  lkSfRtArm64Cert.bound_le_max nm

theorem lkSfAccArm64_bound_le (nm : Sym) : lkSfAccArm64Cert.bound nm ≤ 4096 :=
  lkSfAccArm64Cert.bound_le_max nm

theorem lkSfTcArm64_bound_le (nm : Sym) : lkSfTcArm64SccCert.bound nm ≤ 16384 :=
  lkSfTcArm64SccCert.bound_le_max nm

theorem lkSfIndArm64_bound_le (nm : Sym) : lkSfIndArm64Cert.bound nm ≤ 22528 :=
  lkSfIndArm64Cert.bound_le_max nm

theorem lkSfAdArm64_bound_le (nm : Sym) : lkSfAdArm64Cert.bound nm ≤ 32768 :=
  lkSfAdArm64Cert.bound_le_max nm

/-- Cross-layer bound compatibility: every Layer 1b extern bound (`2048`) dominates Layer 1's
proved compiled stack bound (`<= std3`). -/
theorem lkSfAccArm64_ext_bounds_sound :
    ∀ p ∈ lkSfAccArm64Ext0, lkSfRtArm64Cert.bound p.1.1 ≤ p.2 := by
  intro p hp
  have hge : lkSfAccArm64Ext0.all (fun q => Nat.ble 2048 q.2) = true := by t_kernel_rfl
  exact Nat.le_trans (lkSfRtArm64_bound_le p.1.1)
    (Nat.le_of_ble_eq_true (List.all_eq_true.mp hge p hp))

/-- Cross-layer bound compatibility: every Layer 2 extern bound (`2048` for Layer 1, `4096` for
Layer 1b) dominates its defining layer's proved stack bound (`<= std3`). -/
theorem lkSfTcArm64_ext_bounds_sound :
    ∀ p ∈ lkSfTcArm64ExtBounds,
      (if lkSfRtLiveNames.contains p.1.1
       then lkSfRtArm64Cert.bound p.1.1
       else lkSfAccArm64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfTcArm64ExtBounds.all
      (fun q => Nat.ble (if lkSfRtLiveNames.contains q.1.1 then 2048 else 4096) q.2) = true := by
    t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtArm64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfAccArm64_bound_le p.1.1) hle

/-- Cross-layer bound compatibility: every Layer 3a extern bound (`2048`/`4096`/`16384`) dominates
its defining layer's proved stack bound (`<= std3`). -/
theorem lkSfIndArm64_ext_bounds_sound :
    ∀ p ∈ lkSfIndArm64Ext0,
      (if lkSfRtLiveNames.contains p.1.1 then lkSfRtArm64Cert.bound p.1.1
       else if (lkSfAccHook_fns.map Fn.name).contains p.1.1 then lkSfAccArm64Cert.bound p.1.1
       else lkSfTcArm64SccCert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfIndArm64Ext0.all
      (fun q => Nat.ble (lkSfIndArm64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkSfIndArm64BoundOf] at hle
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtArm64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkSfAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfAccArm64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfTcArm64_bound_le p.1.1) hle

/-- Cross-layer bound compatibility: every Layer 3b extern bound (`2048`/`4096`/`16384`/`22528`)
dominates its defining layer's proved stack bound (`<= std3`). -/
theorem lkSfAdArm64_ext_bounds_sound :
    ∀ p ∈ lkSfAdArm64Ext0,
      (if lkSfRtLiveNames.contains p.1.1 then lkSfRtArm64Cert.bound p.1.1
       else if (lkSfAccHook_fns.map Fn.name).contains p.1.1 then lkSfAccArm64Cert.bound p.1.1
       else if (lkSfTcEngine_fns.map Fn.name).contains p.1.1 then lkSfTcArm64SccCert.bound p.1.1
       else lkSfIndArm64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkSfAdArm64Ext0.all
      (fun q => Nat.ble (lkSfAdArm64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkSfAdArm64BoundOf] at hle
  by_cases h1 : lkSfRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfRtArm64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkSfAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfAccArm64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      by_cases h3 : (lkSfTcEngine_fns.map Fn.name).contains p.1.1
      · simp only [h3, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkSfTcArm64_bound_le p.1.1) hle
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkSfIndArm64_bound_le p.1.1) hle

/-- `callInd` `fnAddrSyms` budget soundness for Layer 3a (`Ind`): every `lk_sf_ind_*` callback has
proved compiled stack bound `<= lkSfIndArm64Ctx.indBudget = 18432` (`<= std3`). -/
theorem lkSfIndArm64_fnAddr_bounds_sound :
    ∀ s ∈ lkSfIndArm64Ctx.fnAddrSyms,
      lkSfIndArm64Cert.bound s ≤ lkSfIndArm64Ctx.indBudget := by
  have hchk : lkSfIndArm64Ctx.fnAddrSyms.all
      (fun s => Nat.ble ((lookupFnBound lkSfIndArm64AllBnds s).getD 0)
        lkSfIndArm64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  have hbeq : lkSfIndArm64Cert.bound s = (lookupFnBound lkSfIndArm64AllBnds s).getD 0 := by
    change (lookupFnBound (lkSfIndArm64AllBnds ++ []) s).getD 0 = _
    rw [List.append_nil]
  rw [hbeq]; exact hle

/-- Indirect-call target set invoked inside Layer 3b (`Ad`) under `indBudget = 24576`. -/
@[expose] def lkSfAdArm64CallIndTargets : List Sym :=
  [ "lk_sf_ad_check", "lk_sf_ad_ensure_sort", "lk_sf_ad_is_prop"
  , "lk_sf_ad_is_def_eq", "lk_sf_ad_add_inductive", "lk_sf_corevm_exec_cb" ]

/-- `callInd` budget soundness for Layer 3b (`Ad`): every callback target invoked indirectly from
Layer 3b has proved compiled stack bound `<= lkSfAdArm64Ctx.indBudget = 24576` (`<= std3`). -/
theorem lkSfAdArm64_fnAddr_bounds_sound :
    ∀ s ∈ lkSfAdArm64CallIndTargets,
      (if s == "lk_sf_ad_add_inductive" then lkSfIndArm64Cert.bound s
       else if s == "lk_sf_corevm_exec_cb" then lkSfRtArm64Cert.bound s
       else lkSfAdArm64Cert.bound s) ≤ lkSfAdArm64Ctx.indBudget := by
  have hchk : lkSfAdArm64CallIndTargets.all
      (fun s => Nat.ble
        (if s == "lk_sf_ad_add_inductive" then 22528
         else if s == "lk_sf_corevm_exec_cb" then 2048
         else (lookupFnBound lkSfAdArm64AllBnds s).getD 0)
        lkSfAdArm64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  by_cases h1 : (s == "lk_sf_ad_add_inductive") = true
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkSfIndArm64_bound_le s) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (s == "lk_sf_corevm_exec_cb") = true
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkSfRtArm64_bound_le s) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      have hbeq : lkSfAdArm64Cert.bound s = (lookupFnBound lkSfAdArm64AllBnds s).getD 0 := by
        change (lookupFnBound (lkSfAdArm64AllBnds ++ []) s).getD 0 = _
        rw [List.append_nil]
      rw [hbeq]; exact hle

/-! ## 3. End-to-End `FnSpecGen` & `FnSpec` Layer Theorems (`<= std3`) -/

private theorem lkSfTcArm64BudgetMod_wf : ∀ f ∈ lkSfTcArm64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkSfTcArm64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkSfTcArm64BudgetMod_leg :
    ∀ f ∈ lkSfTcArm64BudgetMod.toModule.fns,
      armLegalTarget.legalSig f.as = f.as ∧ armLegalTarget.legalSig f.rs = f.rs := by
  intro f hf
  rw [lkSfTcArm64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, htf, rfl⟩ := List.mem_map.mp hf
  have hchk : lkSfTcArm64FlatFns.all
      (fun g => armLegalTarget.legalSig g.as == g.as &&
        armLegalTarget.legalSig g.rs == g.rs) = true := by t_kernel_rfl
  have h1 := List.all_eq_true.mp hchk tf htf
  simp only [Bool.and_eq_true, beq_iff_eq] at h1
  exact h1

private def lkSfTcArm64ExtNamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfTcArm64ExtSigs.map Prod.fst)

private theorem lkSfTcArm64ExtSigs_nodup : (lkSfTcArm64ExtSigs.map Prod.fst).Nodup :=
  nodup_of_left_inv (fun s => lkSfTcArm64ExtNamesBst.lookup s) _ 0 (by t_kernel_rfl)

private theorem lkSfTcArm64ExtBounds_map_fst :
    lkSfTcArm64ExtBounds.map Prod.fst = lkSfTcArm64ExtSigs := by
  t_kernel_rfl

private theorem eq_of_fst_eq_of_nodup_map_fst {α β : Type _} {xs : List (α × β)}
    (hnd : (xs.map Prod.fst).Nodup) {a b : α × β} (ha : a ∈ xs) (hb : b ∈ xs)
    (hfst : a.1 = b.1) : a = b := by
  induction xs with
  | nil => cases ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hfst ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hfst.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem ext_eq_of_nodup {ext : List (SigEntry × Nat)}
    (hnd : (ext.map (fun p => p.1.1)).Nodup) :
    ∀ p ∈ ext, ∀ q ∈ ext, p.1.1 = q.1.1 → p.2 = q.2 := by
  induction ext with
  | nil => intro _ hp; cases hp
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    intro p hp q hq hnm
    rcases List.mem_cons.mp hp with rfl | hp' <;> rcases List.mem_cons.mp hq with rfl | hq'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hq'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem hp'))
    · exact ih hnd.2 p hp' q hq' hnm

private theorem lkSfTcArm64ExtBounds_uniq :
    ∀ p ∈ lkSfTcArm64ExtBounds, ∀ q ∈ lkSfTcArm64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 :=
  ext_eq_of_nodup (by
    have h := lkSfTcArm64ExtSigs_nodup
    rw [← lkSfTcArm64ExtBounds_map_fst, List.map_map] at h
    exact h)

private theorem lkSfTcArm64_disj_ext :
    ∀ nm ∈ lkSfTcArm64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfTcArm64ExtSigs.map Prod.fst := by
  rw [lkSfTcArm64BudgetMod_fns_flat_eq, List.map_map]
  have hchk : (lkSfTcArm64FlatFns.map TFlatFn.name).all
      (fun nm => !(lkSfTcArm64ExtSigs.map Prod.fst).contains nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : (lkSfTcArm64ExtSigs.map Prod.fst).contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1
  cases h1

theorem lkSfTcArm64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkSfTcArm64ExtBounds,
      armTarget.FnSpec lkSfTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkSfTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkSfTcArm64BudgetMod.toModule.fns) :
    armTarget.Defined lkSfTcArm64SccCert.host f.name ∧
    armTarget.FnSpec lkSfTcArm64SccCert.host f.name
      (legalEnv armLegalTarget
        (Env.onlyFn f (lkSfTcArm64SccCert.sem Γ₀))
        f.name (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs))
      (lkSfTcArm64SccCert.bound f.name) 0 := by
  have hext' : ∀ p ∈ lkSfTcArm64ExtBounds,
      lkSfTcArm64Target.FnSpec lkSfTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkSfTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
    fun p hp => targetNoPostPair_fnSpecGen_iff.mpr (hext p hp)
  have hres := lkSfTcArm64SccCert.fnSpec_linked Γ₀ lkSfTcArm64ExtSigs_nodup lkSfTcArm64_disj_ext
    lkSfTcArm64BudgetMod_wf hext' lkSfTcArm64ExtBounds_uniq
    (Target.TablesOk_nil lkSfTcArm64Target _) hf
  exact ⟨hres.1, targetNoPostPair_fnSpecGen_iff.mp hres.2⟩

theorem lkSfRtArm64_all_fnSpecGen
    {host : lkSfRtArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfRtLiveSwarMod)
    (hconf : RoState.ConformsAt lkSfRtLiveSwarMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfRtArm64Cert.code.IsInfixAt (lkSfRtArm64Targ.mach.prog host) k₀)
    (hu : lkSfRtArm64Targ.LabelsUnique host)
    (hro : lkSfRtArm64Targ.RoAddrOk host ro) (hca : lkSfRtArm64Targ.CodeAddrOk host ro)
    {f : Fn} (hf : f ∈ lkSfRtLiveSwarMod.fns) :
    lkSfRtArm64Targ.Defined host f.name ∧
      lkSfRtArm64Targ.FnSpecGen host (some ro) (lkSfRtArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfRtArm64Cert.bound f.name) 0 :=
  lkSfRtArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfRtArm64Targ host) hro hca
    (fun h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hf

theorem lkSfAccArm64_all_fnSpecGen
    {host : lkSfRtArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfAccHookMod)
    (hconf : RoState.ConformsAt lkSfAccHookMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfAccArm64Cert.code.IsInfixAt (lkSfRtArm64Targ.mach.prog host) k₀)
    (hu : lkSfRtArm64Targ.LabelsUnique host)
    (hro : lkSfRtArm64Targ.RoAddrOk host ro) (hca : lkSfRtArm64Targ.CodeAddrOk host ro)
    (hcs : lkSfRtArm64Targ.CodeSpecOk host ro (Ψ ro) 2048 0)
    (hext : ∀ p ∈ lkSfAccArm64Ext0,
      lkSfRtArm64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfAccArm64Ext0, ∀ q ∈ lkSfAccArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfAccArm64Ext0, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfAccHookMod.fns) :
    lkSfRtArm64Targ.Defined host f.name ∧
      lkSfRtArm64Targ.FnSpecGen host (some ro) (lkSfRtArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfAccArm64Cert.bound f.name) 0 :=
  lkSfAccArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfRtArm64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkSfIndArm64_all_fnSpecGen
    {host : lkSfAdArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfIndLayerMod)
    (hconf : RoState.ConformsAt lkSfIndLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfIndArm64Cert.code.IsInfixAt (lkSfAdArm64Targ.mach.prog host) k₀)
    (hu : lkSfAdArm64Targ.LabelsUnique host)
    (hro : lkSfAdArm64Targ.RoAddrOk host ro) (hca : lkSfAdArm64Targ.CodeAddrOk host ro)
    (hcs : lkSfAdArm64Targ.CodeSpecOk host ro (Ψ ro) 18432 0)
    (hext : ∀ p ∈ lkSfIndArm64Ext0,
      lkSfAdArm64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfIndArm64Ext0, ∀ q ∈ lkSfIndArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfIndArm64Ext0, p.1.1 ∉ lkSfIndLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfIndLayerMod.fns) :
    lkSfAdArm64Targ.Defined host f.name ∧
      lkSfAdArm64Targ.FnSpecGen host (some ro) (lkSfAdArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfIndArm64Cert.bound f.name) 0 :=
  lkSfIndArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfAdArm64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkSfAdArm64_all_fnSpecGen
    {host : lkSfAdArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkSfAdLayerMod)
    (hconf : RoState.ConformsAt lkSfAdLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkSfAdArm64Cert.code.IsInfixAt (lkSfAdArm64Targ.mach.prog host) k₀)
    (hu : lkSfAdArm64Targ.LabelsUnique host)
    (hro : lkSfAdArm64Targ.RoAddrOk host ro) (hca : lkSfAdArm64Targ.CodeAddrOk host ro)
    (hcs : lkSfAdArm64Targ.CodeSpecOk host ro (Ψ ro) 24576 0)
    (hext : ∀ p ∈ lkSfAdArm64Ext0,
      lkSfAdArm64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkSfAdArm64Ext0, ∀ q ∈ lkSfAdArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkSfAdArm64Ext0, p.1.1 ∉ lkSfAdLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkSfAdLayerMod.fns) :
    lkSfAdArm64Targ.Defined host f.name ∧
      lkSfAdArm64Targ.FnSpecGen host (some ro) (lkSfAdArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkSfAdArm64Cert.bound f.name) 0 :=
  lkSfAdArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkSfAdArm64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

/-! ## 4. Unified Certified Code Stream, `LkSf5StageCompiled` & REAL `byteSemRoRel` Realization -/

/-- Complete certified AArch64 SingleFile directive stream (`862` fns across all 5 stages). -/
@[expose] def lkSfArm64AllCode : List armTarget.Directive :=
  lkSfRtArm64AllCode ++ lkSfAccArm64AllCode ++ lkSfTcArm64AllCode ++
  lkSfIndArm64AllCode ++ lkSfAdArm64AllCode

theorem lkSfArm64AllCode_eq :
    lkSfArm64AllCode =
      @List.append armTarget.Directive
        (@List.append armTarget.Directive
          (@List.append armTarget.Directive
            (@List.append armTarget.Directive
              lkSfRtArm64Cert.code lkSfAccArm64Cert.code)
            lkSfTcArm64SccCert.code)
          lkSfIndArm64Cert.code)
        lkSfAdArm64Cert.code := by
  unfold lkSfArm64AllCode
  rw [lkSfRtArm64Cert_code_eq, lkSfAccArm64Cert_code_eq, lkSfTcArm64SccCert_code_eq,
    lkSfIndArm64Cert_code_eq, lkSfAdArm64Cert_code_eq]
  rfl

private theorem noLitAddrProgRo_append_true {a b : List armTarget.Directive}
    (ha : Arm64.Native.noLitAddrProgRo a = true)
    (hb : Arm64.Native.noLitAddrProgRo b = true) :
    Arm64.Native.noLitAddrProgRo (a ++ b) = true := by
  unfold Arm64.Native.noLitAddrProgRo at ha hb ⊢
  rw [List.all_append, ha, hb]
  rfl

theorem lkSfArm64AllCode_noLit :
    Arm64.Native.noLitAddrProgRo lkSfArm64AllCode = true :=
  noLitAddrProgRo_append_true
    (noLitAddrProgRo_append_true
      (noLitAddrProgRo_append_true
        (noLitAddrProgRo_append_true lkSfRtArm64AllCode_noLit lkSfAccArm64AllCode_noLit)
        lkSfTcArm64AllCode_noLit)
      lkSfIndArm64AllCode_noLit)
    lkSfAdArm64AllCode_noLit

private inductive SigTree where
  | nil
  | single (s : SigEntry)
  | branch (lsz : Nat) (l r : SigTree)

private def SigTree.get? : SigTree → Nat → Option SigEntry
  | .nil, _ => none
  | .single s, i => if i == 0 then some s else none
  | .branch lsz l r, i => if i < lsz then l.get? i else r.get? (i - lsz)

private def SigTree.toListAcc : SigTree → List SigEntry → List SigEntry
  | .nil, acc => acc
  | .single s, acc => s :: acc
  | .branch _ l r, acc => l.toListAcc (r.toListAcc acc)

private theorem SigTree.mem_toListAcc_of_acc (t : SigTree) :
    ∀ {acc : List SigEntry} {x : SigEntry}, x ∈ acc → x ∈ t.toListAcc acc := by
  induction t with
  | nil => intro _ _ hx; exact hx
  | single s => intro _ _ hx; exact List.mem_cons_of_mem s hx
  | branch _ l r ihl ihr => intro _ _ hx; exact ihl (ihr hx)

private theorem SigTree.mem_toListAcc_of_get? (t : SigTree) :
    ∀ {acc : List SigEntry} {i : Nat} {x : SigEntry},
      t.get? i = some x → x ∈ t.toListAcc acc := by
  induction t with
  | nil => intro _ _ _ h; cases h
  | single s =>
    intro _ i x h
    dsimp only [SigTree.get?] at h
    split at h
    · cases h; exact List.mem_cons_self
    · cases h
  | branch lsz l r ihl ihr =>
    intro _ i x h
    dsimp only [SigTree.get?] at h
    split at h
    · exact ihl h
    · exact l.mem_toListAcc_of_acc (ihr h)

private def sigTreeMatches (tree : SigTree) (i : Nat) (e : SigEntry) : Bool :=
  match tree.get? i with
  | some s => SigEntry.beq s e
  | none => false

private theorem findFn_of_sigTree {fns : List Fn} {tfs : List TFlatFn} {tree : SigTree}
    (heq : fns = tfs.map TFlatFn.toFn)
    (htree : tree.toListAcc [] = tfs.map (fun tf => (tf.name, tf.as, tf.rs)))
    {i : Nat} {e : SigEntry} (hg : sigTreeMatches tree i e = true) :
    ∃ f ∈ fns, f.name = e.1 ∧ f.as = e.2.1 ∧ f.rs = e.2.2 := by
  unfold sigTreeMatches at hg
  cases hget : tree.get? i with
  | none => rw [hget] at hg; cases hg
  | some s =>
    rw [hget] at hg
    have hs : s = e := SigEntry.beq_iff_eq.mp hg
    subst hs
    have hmem : s ∈ tfs.map (fun tf => (tf.name, tf.as, tf.rs)) :=
      htree ▸ tree.mem_toListAcc_of_get? hget
    obtain ⟨tf, htf, hsig⟩ := List.mem_map.mp hmem
    rcases s with ⟨nm, as, bs⟩
    cases hsig
    exact ⟨tf.toFn, heq ▸ List.mem_map_of_mem htf, rfl, rfl, rfl⟩

private meta def mkSigTreeExpr (sigs : Array SigEntry) : Lean.Expr :=
  let rec go (fuel lo hi : Nat) : Lean.Expr :=
    match fuel with
    | 0 => Lean.mkConst ``SigTree.nil
    | f + 1 =>
      let len := hi - lo
      if len == 0 then Lean.mkConst ``SigTree.nil
      else if len == 1 then
        Lean.mkApp (Lean.mkConst ``SigTree.single) (Lean.toExpr sigs[lo]!)
      else
        let mid := lo + len / 2
        Lean.mkApp3 (Lean.mkConst ``SigTree.branch)
          (Lean.mkNatLit (mid - lo)) (go f lo mid) (go f mid hi)
  go (sigs.size + 1) 0 sigs.size

private def lkSfRtArm64SigTree : SigTree := by_elab
  return mkSigTreeExpr (lkSfRtLiveSwar_fns.map Fn.sig).toArray

private def lkSfAccArm64SigTree : SigTree := by_elab
  return mkSigTreeExpr (lkSfAccHook_fns.map Fn.sig).toArray

private def lkSfTcArm64SigTree : SigTree := by_elab
  return mkSigTreeExpr ((sccOrder lkSfTcEngine_fns).flatten.map Fn.sig).toArray

private def lkSfIndArm64SigTree : SigTree := by_elab
  return mkSigTreeExpr (lkSfIndLayer_fns.map Fn.sig).toArray

private def lkSfAccArm64IdxBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfAccHook_fns.map Fn.name)

private def lkSfTcArm64IdxBst : FastStrBst := by_elab
  return mkFastStrBstExpr ((sccOrder lkSfTcEngine_fns).flatten.map Fn.name)

private def lkSfIndArm64ExtNamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfIndArm64Ext0.map (fun p => p.1.1))

private def lkSfAdArm64ExtNamesBst : FastStrBst := by_elab
  return mkFastStrBstExpr (lkSfAdArm64Ext0.map (fun p => p.1.1))

private theorem lkSfRtArm64SigTree_eq :
    lkSfRtArm64SigTree.toListAcc [] =
      lkSfRtArm64AllFlat.map (fun tf => (tf.name, tf.as, tf.rs)) := by
  t_kernel_rfl

private theorem lkSfAccArm64SigTree_eq :
    lkSfAccArm64SigTree.toListAcc [] =
      lkSfAccArm64AllFlat.map (fun tf => (tf.name, tf.as, tf.rs)) := by
  t_kernel_rfl

private theorem lkSfTcArm64SigTree_eq :
    lkSfTcArm64SigTree.toListAcc [] =
      lkSfTcArm64FlatFns.map (fun tf => (tf.name, tf.as, tf.rs)) := by
  t_kernel_rfl

private theorem lkSfIndArm64SigTree_eq :
    lkSfIndArm64SigTree.toListAcc [] =
      lkSfIndArm64AllFlat.map (fun tf => (tf.name, tf.as, tf.rs)) := by
  t_kernel_rfl

theorem lkSfArm64_ext1b_mem :
    ∀ p ∈ lkSfAccArm64Ext0,
      (∃ f ∈ lkSfRtLiveSwarMod.fns, f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2) ∧
      2048 ≤ p.2 ∧ p.2 + arm64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : lkSfAccArm64Ext0.all (fun p =>
      sigTreeMatches lkSfRtArm64SigTree (lkSfRtArm64NamesBst.lookup p.1.1) p.1 &&
      Nat.ble 2048 p.2 && Nat.ble p.2 32768) = true := by t_kernel_rfl
  intro p hp
  have h := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true] at h
  have hle1 : 2048 ≤ p.2 := Nat.le_of_ble_eq_true h.1.2
  have hle2 : p.2 ≤ 32768 := Nat.le_of_ble_eq_true h.2
  refine ⟨findFn_of_sigTree lkSfRtArm64Mod_fns_eq lkSfRtArm64SigTree_eq h.1.1, hle1, ?_⟩
  change p.2 + 0 ≤ 2 ^ 64; omega

theorem lkSfArm64_ext1b_eq :
    ∀ p ∈ lkSfAccArm64Ext0, ∀ q ∈ lkSfAccArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2 := by
  have hchk : lkSfAccArm64Ext0.all (fun r => r.2 == 2048) = true := by t_kernel_rfl
  intro p hp q hq _
  have hp2 := beq_iff_eq.mp (List.all_eq_true.mp hchk p hp)
  have hq2 := beq_iff_eq.mp (List.all_eq_true.mp hchk q hq)
  rw [hp2, hq2]

theorem lkSfArm64_ext1b_disj :
    ∀ p ∈ lkSfAccArm64Ext0, p.1.1 ∉ lkSfAccHookMod.fns.map Fn.name := by
  rw [lkSfAccArm64Mod_fns_eq, List.map_map]
  have hchk : lkSfAccArm64Ext0.all
      (fun p => !(lkSfAccArm64AllFlat.map TFlatFn.name).contains p.1.1) = true := by
    t_kernel_rfl
  intro p hp hmem
  have h1 := List.all_eq_true.mp hchk p hp
  have h2 : (lkSfAccArm64AllFlat.map TFlatFn.name).contains p.1.1 = true :=
    List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

theorem lkSfArm64_ext2_mem :
    ∀ p ∈ lkSfTcArm64ExtBounds,
      ((∃ f ∈ lkSfRtLiveSwarMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4096 ≤ p.2)) ∧
      armLegalTarget.legalSig p.1.2.1 = p.1.2.1 ∧
      armLegalTarget.legalSig p.1.2.2 = p.1.2.2 ∧
      (∀ e ∈ lkSfTcArm64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2) ∧
      p.2 + arm64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : lkSfTcArm64ExtBounds.all (fun p =>
      ((sigTreeMatches lkSfRtArm64SigTree (lkSfRtArm64NamesBst.lookup p.1.1) p.1 &&
          Nat.ble 2048 p.2) ||
       (sigTreeMatches lkSfAccArm64SigTree (lkSfAccArm64IdxBst.lookup p.1.1) p.1 &&
          Nat.ble 4096 p.2)) &&
      (armLegalTarget.legalSig p.1.2.1 == p.1.2.1) &&
      (armLegalTarget.legalSig p.1.2.2 == p.1.2.2) &&
      Nat.ble p.2 32768) = true := by t_kernel_rfl
  intro p hp
  have h := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  have hleMax : p.2 ≤ 32768 := Nat.le_of_ble_eq_true h.2
  have hsrc :
      (∃ f ∈ lkSfRtLiveSwarMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
      (∃ f ∈ lkSfAccHookMod.fns,
        f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4096 ≤ p.2) := by
    rcases h.1.1.1 with ⟨hm, hb⟩ | ⟨hm, hb⟩
    · obtain ⟨f, hf, h1, h2, h3⟩ := findFn_of_sigTree lkSfRtArm64Mod_fns_eq lkSfRtArm64SigTree_eq hm
      exact Or.inl ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩
    · obtain ⟨f, hf, h1, h2, h3⟩ :=
        findFn_of_sigTree lkSfAccArm64Mod_fns_eq lkSfAccArm64SigTree_eq hm
      exact Or.inr ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩
  have huniq : ∀ e ∈ lkSfTcArm64ExtSigs, e.1 = p.1.1 → e.2.1 = p.1.2.1 ∧ e.2.2 = p.1.2.2 := by
    intro e he hnm
    have hpMem : p.1 ∈ lkSfTcArm64ExtSigs :=
      lkSfTcArm64ExtBounds_map_fst ▸ List.mem_map_of_mem hp
    have heq := eq_of_fst_eq_of_nodup_map_fst lkSfTcArm64ExtSigs_nodup he hpMem hnm
    rw [heq]; exact ⟨rfl, rfl⟩
  refine ⟨hsrc, h.1.1.2, h.1.2, huniq, ?_⟩
  change p.2 + 0 ≤ 2 ^ 64; omega

theorem lkSfArm64_ext3a_mem :
    ∀ p ∈ lkSfIndArm64Ext0,
      ((∃ f ∈ lkSfRtLiveSwarMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4096 ≤ p.2) ∨
       (∃ f ∈ lkSfTcArm64BudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 16384 ≤ p.2)) ∧
      p.2 + arm64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : lkSfIndArm64Ext0.all (fun p =>
      ((sigTreeMatches lkSfRtArm64SigTree (lkSfRtArm64NamesBst.lookup p.1.1) p.1 &&
          Nat.ble 2048 p.2) ||
       (sigTreeMatches lkSfAccArm64SigTree (lkSfAccArm64IdxBst.lookup p.1.1) p.1 &&
          Nat.ble 4096 p.2) ||
       (sigTreeMatches lkSfTcArm64SigTree (lkSfTcArm64IdxBst.lookup p.1.1) p.1 &&
          Nat.ble 16384 p.2)) &&
      Nat.ble p.2 32768) = true := by t_kernel_rfl
  intro p hp
  have h := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hleMax : p.2 ≤ 32768 := Nat.le_of_ble_eq_true h.2
  refine ⟨?_, by change p.2 + 0 ≤ 2 ^ 64; omega⟩
  rcases h.1 with (⟨hm, hb⟩ | ⟨hm, hb⟩) | ⟨hm, hb⟩
  · obtain ⟨f, hf, h1, h2, h3⟩ := findFn_of_sigTree lkSfRtArm64Mod_fns_eq lkSfRtArm64SigTree_eq hm
    exact Or.inl ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩
  · obtain ⟨f, hf, h1, h2, h3⟩ :=
      findFn_of_sigTree lkSfAccArm64Mod_fns_eq lkSfAccArm64SigTree_eq hm
    exact Or.inr (Or.inl ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩)
  · obtain ⟨f, hf, h1, h2, h3⟩ :=
      findFn_of_sigTree lkSfTcArm64BudgetMod_fns_flat_eq lkSfTcArm64SigTree_eq hm
    exact Or.inr (Or.inr ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩)

theorem lkSfArm64_ext3a_eq :
    ∀ p ∈ lkSfIndArm64Ext0, ∀ q ∈ lkSfIndArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  ext_eq_of_nodup (nodup_of_left_inv (fun s => lkSfIndArm64ExtNamesBst.lookup s) _ 0
    (by t_kernel_rfl))

theorem lkSfArm64_ext3a_disj :
    ∀ p ∈ lkSfIndArm64Ext0, p.1.1 ∉ lkSfIndLayerMod.fns.map Fn.name := by
  rw [lkSfIndArm64Mod_fns_eq, List.map_map]
  have hchk : lkSfIndArm64Ext0.all
      (fun p => !(lkSfIndArm64AllFlat.map TFlatFn.name).contains p.1.1) = true := by
    t_kernel_rfl
  intro p hp hmem
  have h1 := List.all_eq_true.mp hchk p hp
  have h2 : (lkSfIndArm64AllFlat.map TFlatFn.name).contains p.1.1 = true :=
    List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

theorem lkSfArm64_ext3b_mem :
    ∀ p ∈ lkSfAdArm64Ext0,
      ((∃ f ∈ lkSfRtLiveSwarMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 2048 ≤ p.2) ∨
       (∃ f ∈ lkSfAccHookMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 4096 ≤ p.2) ∨
       (∃ f ∈ lkSfTcArm64BudgetMod.toModule.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 16384 ≤ p.2) ∨
       (∃ f ∈ lkSfIndLayerMod.fns,
          f.name = p.1.1 ∧ f.as = p.1.2.1 ∧ f.rs = p.1.2.2 ∧ 22528 ≤ p.2)) ∧
      p.2 + arm64Machine.abi.T.frame.raBytes ≤ 2 ^ 64 := by
  have hchk : lkSfAdArm64Ext0.all (fun p =>
      ((sigTreeMatches lkSfRtArm64SigTree (lkSfRtArm64NamesBst.lookup p.1.1) p.1 &&
          Nat.ble 2048 p.2) ||
       (sigTreeMatches lkSfAccArm64SigTree (lkSfAccArm64IdxBst.lookup p.1.1) p.1 &&
          Nat.ble 4096 p.2) ||
       (sigTreeMatches lkSfTcArm64SigTree (lkSfTcArm64IdxBst.lookup p.1.1) p.1 &&
          Nat.ble 16384 p.2) ||
       (sigTreeMatches lkSfIndArm64SigTree (lkSfIndArm64NamesBst.lookup p.1.1) p.1 &&
          Nat.ble 22528 p.2)) &&
      Nat.ble p.2 32768) = true := by t_kernel_rfl
  intro p hp
  have h := List.all_eq_true.mp hchk p hp
  simp only [Bool.and_eq_true, Bool.or_eq_true] at h
  have hleMax : p.2 ≤ 32768 := Nat.le_of_ble_eq_true h.2
  refine ⟨?_, by change p.2 + 0 ≤ 2 ^ 64; omega⟩
  rcases h.1 with ((⟨hm, hb⟩ | ⟨hm, hb⟩) | ⟨hm, hb⟩) | ⟨hm, hb⟩
  · obtain ⟨f, hf, h1, h2, h3⟩ := findFn_of_sigTree lkSfRtArm64Mod_fns_eq lkSfRtArm64SigTree_eq hm
    exact Or.inl ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩
  · obtain ⟨f, hf, h1, h2, h3⟩ :=
      findFn_of_sigTree lkSfAccArm64Mod_fns_eq lkSfAccArm64SigTree_eq hm
    exact Or.inr (Or.inl ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩)
  · obtain ⟨f, hf, h1, h2, h3⟩ :=
      findFn_of_sigTree lkSfTcArm64BudgetMod_fns_flat_eq lkSfTcArm64SigTree_eq hm
    exact Or.inr (Or.inr (Or.inl ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩))
  · obtain ⟨f, hf, h1, h2, h3⟩ :=
      findFn_of_sigTree lkSfIndArm64Mod_fns_eq lkSfIndArm64SigTree_eq hm
    exact Or.inr (Or.inr (Or.inr ⟨f, hf, h1, h2, h3, Nat.le_of_ble_eq_true hb⟩))

theorem lkSfArm64_ext3b_eq :
    ∀ p ∈ lkSfAdArm64Ext0, ∀ q ∈ lkSfAdArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2 :=
  ext_eq_of_nodup (nodup_of_left_inv (fun s => lkSfAdArm64ExtNamesBst.lookup s) _ 0
    (by t_kernel_rfl))

theorem lkSfArm64_ext3b_disj :
    ∀ p ∈ lkSfAdArm64Ext0, p.1.1 ∉ lkSfAdLayerMod.fns.map Fn.name := by
  rw [lkSfAdArm64Mod_fns_eq, List.map_map]
  have hchk : lkSfAdArm64Ext0.all
      (fun p => !(lkSfAdArm64AllFlat.map TFlatFn.name).contains p.1.1) = true := by
    t_kernel_rfl
  intro p hp hmem
  have h1 := List.all_eq_true.mp hchk p hp
  have h2 : (lkSfAdArm64AllFlat.map TFlatFn.name).contains p.1.1 = true :=
    List.contains_iff_mem.mpr hmem
  rw [h2] at h1; cases h1

theorem lkSfArm64_L2_wf : ∀ f ∈ lkSfTcArm64BudgetMod.toModule.fns, f.Wf :=
  lkSfTcArm64BudgetMod_wf

theorem lkSfArm64_L2_leg :
    ∀ f ∈ lkSfTcArm64BudgetMod.toModule.fns,
      armLegalTarget.legalSig f.as = f.as ∧ armLegalTarget.legalSig f.rs = f.rs :=
  lkSfTcArm64BudgetMod_leg

theorem lkSfArm64_extSigs2_nodup : (lkSfTcArm64ExtSigs.map Prod.fst).Nodup :=
  lkSfTcArm64ExtSigs_nodup

theorem lkSfArm64_L2_disj_ext :
    ∀ nm ∈ lkSfTcArm64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkSfTcArm64ExtSigs.map Prod.fst :=
  lkSfTcArm64_disj_ext

theorem lkSfArm64_ext2_eq :
    ∀ p ∈ lkSfTcArm64ExtBounds, ∀ q ∈ lkSfTcArm64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 :=
  lkSfTcArm64ExtBounds_uniq

/-- Unconditional 5-stage compiled AArch64 SingleFile DAG (`<= std3`, `<= maxNativeStack`). -/
@[expose] noncomputable def lkSfArm64CompiledDag :
    LkSf5StageCompiled arm64Machine lkSfTcArm64Layout armLegalTarget lkSfTcArm64LabelClean
      lkSfRtLiveSwarMod lkSfTcArm64BudgetMod.toModule
      lkSfRtArm64Ctx lkSfAccArm64Ctx lkSfIndArm64Ctx lkSfAdArm64Ctx
      lkSfAccArm64Ext0 lkSfTcArm64ExtBounds lkSfIndArm64Ext0 lkSfAdArm64Ext0
      lkSfTcArm64ExtSigs 2048 4096 16384 22528 32768 where
  hL1Ro := rfl
  hTbl1 := rfl
  hTbl1b := rfl
  hTbl3a := rfl
  hTbl3b := rfl
  hNoInd1 := rfl
  hInd1b := rfl
  hInd3a := rfl
  hInd3b := rfl
  hb1 := by decide
  hb1b := by decide
  hb2 := by decide
  hb3a := by decide
  hb3bMax := by unfold maxNativeStack; decide
  certL1 := lkSfRtArm64Cert
  certL1b := lkSfAccArm64Cert
  certL2 := lkSfTcArm64SccCert
  certL3a := lkSfIndArm64Cert
  certL3b := lkSfAdArm64Cert
  hL2Wf := lkSfArm64_L2_wf
  hL2Leg := lkSfArm64_L2_leg
  hExtSigs2Nodup := lkSfArm64_extSigs2_nodup
  hL2DisjExt := lkSfArm64_L2_disj_ext
  hExt1bMem := lkSfArm64_ext1b_mem
  hExt1bEq := lkSfArm64_ext1b_eq
  hExt1bDisj := lkSfArm64_ext1b_disj
  hExt2Mem := lkSfArm64_ext2_mem
  hExt2Eq := lkSfArm64_ext2_eq
  hExt3aMem := lkSfArm64_ext3a_mem
  hExt3aEq := lkSfArm64_ext3a_eq
  hExt3aDisj := lkSfArm64_ext3a_disj
  hExt3bMem := lkSfArm64_ext3b_mem
  hExt3bEq := lkSfArm64_ext3b_eq
  hExt3bDisj := lkSfArm64_ext3b_disj

/-- Witness that `assembleArm64RoCodeImage` succeeded on the complete certified AArch64 SingleFile
directive stream (`862` fns, empty `.rodata`). -/
@[expose] def lkSfArm64Built (img : RoCodeImage) (ablob : Arm64.AsmV2.Arm64RoBlob) : Prop :=
  Arm64.Native.assembleArm64RoCodeImage lkSfPublicSyms lkSfArm64AllCode [] = .ok (img, ablob) ∧
  img.rodataOff = img.text.size

/-- **Master AArch64 SingleFile `RealizationRoAt Arm64.Native.byteSemRoRel` Builder (`<= std3`)**:
realizes all 5 certified stages (`862` fns) onto REAL `Arm64.Native.byteSemRoRel` (`0` mock
`NativeSem`, `0` `UpstreamEnv`)! -/
@[expose] noncomputable def lkSfArm64RealizationRoAt
    {img : RoCodeImage} {ablob : Arm64.AsmV2.Arm64RoBlob}
    (hbuilt : lkSfArm64Built img ablob)
    (Γ : RoState → Env) (Ψ1b Ψ3a Ψ3b : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHyp lkSfRtLiveSwarMod lkSfTcArm64BudgetMod.toModule
      Γ Ψ1b Ψ3a Ψ3b (fun Γ₀ => lkSfTcArm64SccCert.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk armTarget img
      (Arm64.Native.arm64RoHostOfBuild lkSfPublicSyms lkSfArm64AllCode [] img ablob hbuilt.1)
      Ψ1b Ψ3a Ψ3b 2048 18432 24576) :
    RealizationRoAt Arm64.Native.byteSemRoRel lkSfAdLayerMod Γ Ψ3b :=
  letI : PostPairOkTables (targetNoPostPair arm64Machine.abi.T) :=
    postPairOkTables_id (targetNoPostPair arm64Machine.abi.T)
  lkSf_realize5Stage_roAt (N := arm64Machine) rfl arm64LowInitOk
    lkSfArm64CompiledDag lkSfPublicSyms lkSfArm64AllCode lkSfArm64AllCode_eq
    img hbuilt.2
    (Arm64.Native.arm64RoHostOfBuild lkSfPublicSyms lkSfArm64AllCode [] img ablob hbuilt.1)
    (Arm64.Native.arm64_roHostBuildOk lkSfPublicSyms lkSfArm64AllCode [] img ablob hbuilt.1
      lkSfArm64AllCode_noLit)
    Γ Ψ1b Ψ3a Ψ3b hwp hcs

private theorem lkSf_nativeCertRoAt_dom {sem : RoNativeSem}
    (C : LkSingleFileWpCertBundleRoAt) (hMod : C.mod = lkSfAdLayerMod)
    (R : RealizationRoAt sem lkSfAdLayerMod C.env C.codeSpec)
    (hexp : C.entry ∈ R.exports) :
    (lkSf_nativeCertRoAt_of_realize C hMod R hexp).dom = C.dom := by
  rcases C with ⟨mod, env, cs, entry, abi, dom, declsOf, specB8, specStd3⟩
  dsimp only at hMod hexp R ⊢
  subst hMod
  rfl

/-- **Master AArch64 SingleFile `Arm64.Native.byteSemRoRel` + `JitWpA64.jitWpA64Backend` Soundness
Theorem (`<= std3`):** plugs `lkSfArm64RealizationRoAt` and any `LkSingleFileWpCertBundleRoAt` over
`lkSfAdLayerMod` directly into `lkSingleFile_arm64_byteSemRoRel_of_certs`! -/
theorem lkSfArm64_byteSemRoRel_sound
    {img : RoCodeImage} {ablob : Arm64.AsmV2.Arm64RoBlob}
    (hbuilt : lkSfArm64Built img ablob)
    (C : LkSingleFileWpCertBundleRoAt) (hMod : C.mod = lkSfAdLayerMod)
    (hEntry : C.entry ∈ lkSfPublicSyms)
    (Ψ1b Ψ3a : RoState → CodeSpecEnv)
    (hwp : LkSf5StageWpHyp lkSfRtLiveSwarMod lkSfTcArm64BudgetMod.toModule
      C.env Ψ1b Ψ3a C.codeSpec (fun Γ₀ => lkSfTcArm64SccCert.sem Γ₀))
    (hcs : LkSf5StageCodeSpecOk armTarget img
      (Arm64.Native.arm64RoHostOfBuild lkSfPublicSyms lkSfArm64AllCode [] img ablob hbuilt.1)
      Ψ1b Ψ3a C.codeSpec 2048 18432 24576)
    {ins : NativeInputs} (hdom : C.dom ins = true) :
    let R := lkSfArm64RealizationRoAt hbuilt C.env Ψ1b Ψ3a C.codeSpec hwp hcs
    let N := lkSf_nativeCertRoAt_of_realize C hMod R hEntry
    N.image.arch = .aarch64 ∧
    JitWpA64.jitWpA64Backend.arch = .aarch64 ∧
    N.image.Spec Arm64.Native.byteSemRoRel N.dom N.entry N.abi
      (LkSingleFileNativePostB8 N.declsOf) ∧
    (¬ N.image.Spec Arm64.Native.byteSemRoRel N.dom N.entry N.abi (fun _ _ => False)) ∧
    (∃ obs, N.image.Returns Arm64.Native.byteSemRoRel N.entry N.abi ins obs) ∧
    (∀ obs, N.image.Returns Arm64.Native.byteSemRoRel N.entry N.abi ins obs →
      obs.rc = 0#64 → LkSingleFileNativePostB8 N.declsOf ins obs) ∧
    (OmegaInaccessible → ∀ obs : NativeObs,
      N.image.Returns Arm64.Native.byteSemRoRel N.entry N.abi ins obs →
      obs.rc = 0#64 →
      ∃ lk' e',
        LkSingleFileSeqStd3 {} VEnv.empty (N.declsOf ins) lk' e' ∧
        WFStd3StdHooks e' ∧ e'.WFStd3 ∧ TrEnv' lk' e' ∧
        (e'.constants stdFalseName = some ⟨0, .sort .zero⟩ →
          (¬ ∃ t, e'.HasType 0 [] t (.const stdFalseName [])) ∧
          (¬ ∃ e : LkExpr,
            TcCheckRule e' lk' [] .empty e (.const (lkStrName1 "False") [])))) ∧
    (∀ prog inBuf scrLen (hsafe : CallSafe prog inBuf scrLen)
        (hdomB : JitWpA64.jitWpA64Backend.Dom prog inBuf scrLen),
      evalFuelFree prog inBuf scrLen
        ((callSafe_iff_exists_pow2_ok prog inBuf scrLen).mp hsafe) =
        JitWpA64.jitWpA64Backend.toSoundInterp.run prog inBuf scrLen hsafe hdomB) := by
  let R := lkSfArm64RealizationRoAt hbuilt C.env Ψ1b Ψ3a C.codeSpec hwp hcs
  let N := lkSf_nativeCertRoAt_of_realize C hMod R hEntry
  have hdomN : N.dom ins = true :=
    (congrFun (lkSf_nativeCertRoAt_dom C hMod R hEntry) ins).trans hdom
  exact lkSingleFile_arm64_byteSemRoRel_of_certs Arm64.Native.byteSemRoRel_arch
    JitWpA64.jitWpA64Backend rfl N hdomN

/-! ## 5. End-to-End ELF64 Soundness Directly on Certified `Cert.code` (`<= std3`) -/

theorem lkSfObj1Arm64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray)
    (hl : lowerDirectives lkSfObj1SwarSpec.fnNames
      (lkSfRtArm64Cert.code ++ lkSfAccArm64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∃ choices : RelaxChoices,
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob)
        (lkSfRtArm64Cert.code ++ lkSfAccArm64Cert.code) lm.relocs 0) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have ⟨choices, hrel⟩ :=
    lowerDirectives_reloc_sound lkSfObj1SwarSpec.fnNames
      (lkSfRtArm64Cert.code ++ lkSfAccArm64Cert.code) true true lm hl
  have hwf := lkSingleFile_elf64_sound (toElf64Input lm) elf hs
  have htx := lkSingleFile_elf64_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.2.2.2.2.2.2.1, ⟨choices, hrel.2.2.2.2.2.2.2.2.1⟩, hwf, htx⟩

theorem lkSfObj2Arm64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray)
    (hl : lowerDirectives lkSfObj2Spec.fnNames
      (lkSfTcArm64SccCert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∃ choices : RelaxChoices,
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob)
        (lkSfTcArm64SccCert.code) lm.relocs 0) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have ⟨choices, hrel⟩ :=
    lowerDirectives_reloc_sound lkSfObj2Spec.fnNames
      (lkSfTcArm64SccCert.code) true true lm hl
  have hwf := lkSingleFile_elf64_sound (toElf64Input lm) elf hs
  have htx := lkSingleFile_elf64_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.2.2.2.2.2.2.1, ⟨choices, hrel.2.2.2.2.2.2.2.2.1⟩, hwf, htx⟩

theorem lkSfObj3Arm64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray)
    (hl : lowerDirectives lkSfObj3Spec.fnNames
      (lkSfIndArm64Cert.code ++ lkSfAdArm64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∃ choices : RelaxChoices,
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob)
        (lkSfIndArm64Cert.code ++ lkSfAdArm64Cert.code) lm.relocs 0) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have ⟨choices, hrel⟩ :=
    lowerDirectives_reloc_sound lkSfObj3Spec.fnNames
      (lkSfIndArm64Cert.code ++ lkSfAdArm64Cert.code) true true lm hl
  have hwf := lkSingleFile_elf64_sound (toElf64Input lm) elf hs
  have htx := lkSingleFile_elf64_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.2.2.2.2.2.2.1, ⟨choices, hrel.2.2.2.2.2.2.2.2.1⟩, hwf, htx⟩

/-! ## 6. Direct Certified ELF64 `ET_REL` Emission (`0` `Spill`, `0` Re-Lowering!) -/

/-- Emit all 3 verified Arm64 SingleFile ELF64 `.o` objects into `outDir` directly from the
computable certified directive streams proven equal to `lkSfRtArm64Cert.code`,
`lkSfAccArm64Cert.code`, `lkSfTcArm64SccCert.code`, `lkSfIndArm64Cert.code`, and
`lkSfAdArm64Cert.code` (`0` `PrintC`, `0` host `cc`, `0` re-lowering!). -/
def emitArm64SingleFileObjs (outDir : System.FilePath) : IO (Nat × Nat × Nat) := do
  IO.FS.createDirAll outDir
  let obj1Dirs := lkSfRtArm64AllCode ++ lkSfAccArm64AllCode
  let obj2Dirs := lkSfTcArm64AllCode
  let obj3Dirs := lkSfIndArm64AllCode ++ lkSfAdArm64AllCode
  let elf1 := assembleDirectivesToElf64 lkSfObj1SwarSpec.fnNames obj1Dirs true true
  let elf2 := assembleDirectivesToElf64 lkSfObj2Spec.fnNames obj2Dirs true true
  let elf3 := assembleDirectivesToElf64 lkSfObj3Spec.fnNames obj3Dirs true true
  let sz1 ← writeElf64Checked (outDir / "lk_sf_rt_core_env.o") .aarch64 elf1
  let sz2 ← writeElf64Checked (outDir / "lk_sf_tc_engine.o") .aarch64 elf2
  let sz3 ← writeElf64Checked (outDir / "lk_sf_add_decl_ind.o") .aarch64 elf3
  pure (sz1, sz2, sz3)

end

end LeanQbeTest.T.Lk4fSingleFileArm64Emit
