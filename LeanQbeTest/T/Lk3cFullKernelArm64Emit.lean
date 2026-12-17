/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelArm64RtCert
public import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
public import LeanQbeTest.T.Lk3cFullKernelArm64TcFlat
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS0
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS1
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS2
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS3
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS4
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS5
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS6
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS7
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS8
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS9
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS10
public import LeanQbeTest.T.Lk3cFullKernelArm64TcS11
public import LeanQbeTest.T.Lk3cFullKernelArm64AdCert
public import LeanQbe.T.Arm64.AsmV2.ElfLower
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
import LeanQbe.T.MainLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# Arm64 Verified Full-Kernel Certificates & ELF64 Object Emitter (`Lk3cFullKernelArm64Emit`)

Strictly Arm64-isolated (`checkEnvNoX64`), `<= std3`, `0` `maxHeartbeats`, **ZERO runtime `Spill`**
(`Spill` is imported only transitively via `meta import` for elaboration), **ZERO re-lowering**:
1. Combines all 5 strictly stratified DAG certificates directly on the REAL Lean 4.38.0 (`c0++1`)
   source modules (`MatMod = SourceMod` and `BudgetMod.toModule.fns = (sccOrder
   lkFkTcEngine_fns).flatten` proved via `map_toFn_eq_of_reify_eq`):
   - Layer 1: `lkFkRtArm64Cert` (`lkFkRtLiveSwarMod`, `507` fns, `maxBound ≤ 4096`)
   - Layer 1b: `lkFkAccArm64Cert` (`lkFkAccHookMod`, `13` fns, `indBudget := 2048`, `≤ 8192`)
   - Layer 2: `lkFkTcArm64SccCert` (`lkFkTcArm64BudgetMod`, `135` fns, `maxBound ≤ 131072`)
   - Layer 3a: `lkFkIndArm64Cert` (`lkFkIndLayerMod`, `106` fns, `indBudget := 163840`, `≤ 262144`)
   - Layer 3b: `lkFkAdArm64Cert` (`lkFkAdLayerMod`, `57` fns, `indBudget := 278528`, `≤ 524288`)
2. Proves cross-layer bound compatibility, `callInd` `fnAddrSyms` budget compatibility,
   `FnSpecGen` / `FnSpec`, `checkCompileGenResult`, and `ElfLower.lowerDirectives_reloc_sound` +
   `fullKernelElf_sound` directly on the certified `Cert.code` streams.
3. `emitArm64FullKernelObjs` emits ELF64 `.o` bytes directly from the computable `AllCode`
   streams proven equal to `Cert.code` (`0` `PrintC`, `0` host `cc`, `0` re-lowering!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelArm64Emit

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Arm64 LeanQbe.T.Arm64.AsmV2
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelArm64RtPlan
open LeanQbeTest.T.Lk3cFullKernelArm64RtCert
open LeanQbeTest.T.Lk3cFullKernelArm64TcPlan
open LeanQbeTest.T.Lk3cFullKernelArm64TcFlat
open LeanQbeTest.T.Lk3cFullKernelArm64AdPlan
open LeanQbeTest.T.Lk3cFullKernelArm64AdCert
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoX64 "Lk3cFullKernelArm64Emit"

local instance : PostPairOkGen lkFkRtArm64Targ := postPairOkGen_noPostPair armTarget
local instance : PostPairOkGen lkFkAdArm64Targ := postPairOkGen_noPostPair armTarget

public section

/-! ## 1. Layer 2 (`Tc`) Tarjan-SCC Certificate (`SccCert.code = AllCode`) -/

run_cmd do
  let tcShard (fi : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelArm64TcS{fkTcShardOf fi}"
  emitSccAssemble `LeanQbeTest.T.Lk3cFullKernelArm64TcPlan "lkFkTcArm64" tcShard
    ``lkFkTcArm64Target ``lkFkTcArm64Isa ``lkFkTcArm64Layout ``armLegalTarget
    ``lkFkTcArm64LabelClean ``lkFkTcArm64ExtBounds ``lkFkTcArm64ExtSigs
    ``lkFkTcArm64ExportBounds 0 131072 lkFkTcArm64PlanMeta

/-! ## 2. Layer Cardinalities, Ceilings, Cross-Layer & `indBudget` Bound Theorems (`<= std3`) -/

theorem lkFkRtArm64_len : lkFkRtLiveSwarMod.fns.length = 507 := by t_kernel_rfl
theorem lkFkAccArm64_len : lkFkAccHookMod.fns.length = 13 := by t_kernel_rfl
theorem lkFkTcArm64_len : lkFkTcArm64BudgetMod.fns.length = 135 := by t_kernel_rfl
theorem lkFkIndArm64_len : lkFkIndLayerMod.fns.length = 106 := by t_kernel_rfl
theorem lkFkAdArm64_len : lkFkAdLayerMod.fns.length = 57 := by t_kernel_rfl

theorem lkFkRtArm64_bound_le (nm : Sym) : lkFkRtArm64Cert.bound nm ≤ 4096 :=
  lkFkRtArm64Cert.bound_le_max nm

theorem lkFkAccArm64_bound_le (nm : Sym) : lkFkAccArm64Cert.bound nm ≤ 8192 :=
  lkFkAccArm64Cert.bound_le_max nm

theorem lkFkTcArm64_bound_le (nm : Sym) : lkFkTcArm64SccCert.bound nm ≤ 131072 :=
  lkFkTcArm64SccCert.bound_le_max nm

theorem lkFkIndArm64_bound_le (nm : Sym) : lkFkIndArm64Cert.bound nm ≤ 262144 :=
  lkFkIndArm64Cert.bound_le_max nm

theorem lkFkAdArm64_bound_le (nm : Sym) : lkFkAdArm64Cert.bound nm ≤ 524288 :=
  lkFkAdArm64Cert.bound_le_max nm

/-- Cross-layer bound compatibility: every Layer 1b extern bound (`4096`) dominates Layer 1's
proved compiled stack bound (`<= std3`). -/
theorem lkFkAccArm64_ext_bounds_sound :
    ∀ p ∈ lkFkAccArm64Ext0, lkFkRtArm64Cert.bound p.1.1 ≤ p.2 := by
  intro p hp
  have hge : lkFkAccArm64Ext0.all (fun q => Nat.ble 4096 q.2) = true := by t_kernel_rfl
  exact Nat.le_trans (lkFkRtArm64_bound_le p.1.1)
    (Nat.le_of_ble_eq_true (List.all_eq_true.mp hge p hp))

/-- Cross-layer bound compatibility: every Layer 2 extern bound (`4096` for Layer 1, `8192` for
Layer 1b) dominates its defining layer's proved stack bound (`<= std3`). -/
theorem lkFkTcArm64_ext_bounds_sound :
    ∀ p ∈ lkFkTcArm64ExtBounds,
      (if lkFkRtLiveNames.contains p.1.1
       then lkFkRtArm64Cert.bound p.1.1
       else lkFkAccArm64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkFkTcArm64ExtBounds.all
      (fun q => Nat.ble (if lkFkRtLiveNames.contains q.1.1 then 4096 else 8192) q.2) = true := by
    t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  by_cases h1 : lkFkRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkRtArm64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkAccArm64_bound_le p.1.1) hle

/-- Cross-layer bound compatibility: every Layer 3a extern bound (`4096`/`8192`/`131072`) dominates
its defining layer's proved stack bound (`<= std3`). -/
theorem lkFkIndArm64_ext_bounds_sound :
    ∀ p ∈ lkFkIndArm64Ext0,
      (if lkFkRtLiveNames.contains p.1.1 then lkFkRtArm64Cert.bound p.1.1
       else if (lkFkAccHook_fns.map Fn.name).contains p.1.1 then lkFkAccArm64Cert.bound p.1.1
       else lkFkTcArm64SccCert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkFkIndArm64Ext0.all
      (fun q => Nat.ble (lkFkIndArm64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkFkIndArm64BoundOf] at hle
  by_cases h1 : lkFkRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkRtArm64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkFkAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkFkAccArm64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkFkTcArm64_bound_le p.1.1) hle

/-- Cross-layer bound compatibility: every Layer 3b extern bound (`4096`/`8192`/`131072`/`262144`)
dominates its defining layer's proved stack bound (`<= std3`). -/
theorem lkFkAdArm64_ext_bounds_sound :
    ∀ p ∈ lkFkAdArm64Ext0,
      (if lkFkRtLiveNames.contains p.1.1 then lkFkRtArm64Cert.bound p.1.1
       else if (lkFkAccHook_fns.map Fn.name).contains p.1.1 then lkFkAccArm64Cert.bound p.1.1
       else if (lkFkTcEngine_fns.map Fn.name).contains p.1.1 then lkFkTcArm64SccCert.bound p.1.1
       else lkFkIndArm64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkFkAdArm64Ext0.all
      (fun q => Nat.ble (lkFkAdArm64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkFkAdArm64BoundOf] at hle
  by_cases h1 : lkFkRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkRtArm64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkFkAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkFkAccArm64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      by_cases h3 : (lkFkTcEngine_fns.map Fn.name).contains p.1.1
      · simp only [h3, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkFkTcArm64_bound_le p.1.1) hle
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkFkIndArm64_bound_le p.1.1) hle

/-- `callInd` `fnAddrSyms` budget soundness for Layer 3a (`Ind`): every `lk_fk_ind_*` callback has
proved compiled stack bound `≤ lkFkIndArm64Ctx.indBudget = 163840` (`<= std3`). -/
theorem lkFkIndArm64_fnAddr_bounds_sound :
    ∀ s ∈ lkFkIndArm64Ctx.fnAddrSyms,
      lkFkIndArm64Cert.bound s ≤ lkFkIndArm64Ctx.indBudget := by
  have hchk : lkFkIndArm64Ctx.fnAddrSyms.all
      (fun s => Nat.ble ((lookupFnBound lkFkIndArm64AllBnds s).getD 0)
        lkFkIndArm64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  have hbeq : lkFkIndArm64Cert.bound s = (lookupFnBound lkFkIndArm64AllBnds s).getD 0 := by
    change (lookupFnBound (lkFkIndArm64AllBnds ++ []) s).getD 0 = _
    rw [List.append_nil]
  rw [hbeq]; exact hle

/-- `callInd` `fnAddrSyms` budget soundness for Layer 3b (`Ad`): every `lk_fk_ad_*` callback
(including external `lk_fk_ad_add_inductive` from Layer 3a) has proved compiled stack bound
`≤ lkFkAdArm64Ctx.indBudget = 278528` (`<= std3`). -/
theorem lkFkAdArm64_fnAddr_bounds_sound :
    ∀ s ∈ lkFkAdArm64Ctx.fnAddrSyms,
      (if s == "lk_fk_ad_add_inductive"
       then lkFkIndArm64Cert.bound s
       else lkFkAdArm64Cert.bound s) ≤ lkFkAdArm64Ctx.indBudget := by
  have hchk : lkFkAdArm64Ctx.fnAddrSyms.all
      (fun s => Nat.ble
        (if s == "lk_fk_ad_add_inductive"
         then (lookupFnBound lkFkIndArm64AllBnds s).getD 0
         else (lookupFnBound lkFkAdArm64AllBnds s).getD 0)
        lkFkAdArm64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  by_cases h1 : (s == "lk_fk_ad_add_inductive") = true
  · simp only [h1, ↓reduceIte] at hle ⊢
    have hbeq : lkFkIndArm64Cert.bound s = (lookupFnBound lkFkIndArm64AllBnds s).getD 0 := by
      change (lookupFnBound (lkFkIndArm64AllBnds ++ []) s).getD 0 = _
      rw [List.append_nil]
    rw [hbeq]; exact hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hbeq : lkFkAdArm64Cert.bound s = (lookupFnBound lkFkAdArm64AllBnds s).getD 0 := by
      change (lookupFnBound (lkFkAdArm64AllBnds ++ []) s).getD 0 = _
      rw [List.append_nil]
    rw [hbeq]; exact hle

/-! ## 3. End-to-End `FnSpecGen`, `FnSpec`, & `checkCompileGenResult` (`<= std3`) -/

private theorem lkFkTcArm64BudgetMod_wf : ∀ f ∈ lkFkTcArm64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkFkTcArm64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkFkTcArm64ExtBounds_uniq :
    ∀ p ∈ lkFkTcArm64ExtBounds, ∀ q ∈ lkFkTcArm64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq hnm
  have hchk : lkFkTcArm64ExtBounds.all
      (fun r => r.2 == lkFkTcArm64BoundOf r.1.1) = true := by t_kernel_rfl
  have hp2 := beq_iff_eq.mp (List.all_eq_true.mp hchk p hp)
  have hq2 := beq_iff_eq.mp (List.all_eq_true.mp hchk q hq)
  rw [hp2, hq2, hnm]

private theorem lkFkTcArm64ExtSigs_nodup : (lkFkTcArm64ExtSigs.map Prod.fst).Nodup := by
  decide

private theorem lkFkTcArm64_disj_ext :
    ∀ nm ∈ lkFkTcArm64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkFkTcArm64ExtSigs.map Prod.fst := by
  rw [lkFkTcArm64BudgetMod_fns_flat_eq, List.map_map]
  have hchk : (lkFkTcArm64FlatFns.map TFlatFn.name).all
      (fun nm => !(lkFkTcArm64ExtSigs.map Prod.fst).contains nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : (lkFkTcArm64ExtSigs.map Prod.fst).contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1
  cases h1

private theorem lkFkTcArm64Target_fnSpec_iff {host : armTarget.mach.Host} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    lkFkTcArm64Target.FnSpec host sym spec n nX ↔ armTarget.FnSpec host sym spec n nX := by
  have hsig : ∀ (ts : List Ty) (gs : List armIsa.Reg) (vs : List armIsa.VReg),
      lkFkTcArm64Isa.assignSig ts gs vs = armIsa.assignSig ts gs vs := by
    intro ts gs vs
    induction ts generalizing gs vs with
    | nil => rfl
    | cons t ts ih => cases t <;> cases gs <;> cases vs <;> simp [Isa.assignSig, ih]
  unfold Target.FnSpec Target.FnSpecGen Target.FnSpecAtStep Target.ArgsIn Target.Entry
    Target.Exit Target.Restored Target.RetsIn Target.Defined Isa.assignArgs Isa.assignRets
  dsimp only [lkFkTcArm64Target, lkFkTcArm64Isa, armTarget] at hsig ⊢
  simp only [hsig]

theorem lkFkTcArm64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkFkTcArm64ExtBounds,
      armTarget.FnSpec lkFkTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkFkTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkFkTcArm64BudgetMod.toModule.fns) :
    armTarget.Defined lkFkTcArm64SccCert.host f.name ∧
    armTarget.FnSpec lkFkTcArm64SccCert.host f.name
      (legalEnv armLegalTarget
        (Env.onlyFn f (lkFkTcArm64SccCert.sem Γ₀))
        f.name (armLegalTarget.legalSig f.as) (armLegalTarget.legalSig f.rs))
      (lkFkTcArm64SccCert.bound f.name) 0 := by
  have hext' : ∀ p ∈ lkFkTcArm64ExtBounds,
      lkFkTcArm64Target.FnSpec lkFkTcArm64SccCert.host p.1.1
        (legalEnv armLegalTarget
          (Env.restrict Γ₀ lkFkTcArm64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
    fun p hp => lkFkTcArm64Target_fnSpec_iff.mpr (hext p hp)
  have hres := lkFkTcArm64SccCert.fnSpec_linked Γ₀ lkFkTcArm64ExtSigs_nodup lkFkTcArm64_disj_ext
    lkFkTcArm64BudgetMod_wf hext' lkFkTcArm64ExtBounds_uniq
    (Target.TablesOk_nil lkFkTcArm64Target _) hf
  exact ⟨hres.1, lkFkTcArm64Target_fnSpec_iff.mp hres.2⟩

theorem lkFkRtArm64_all_fnSpecGen
    {host : lkFkRtArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkRtLiveSwarMod)
    (hconf : RoState.ConformsAt lkFkRtLiveSwarMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkRtArm64Cert.code.IsInfixAt (lkFkRtArm64Targ.mach.prog host) k₀)
    (hu : lkFkRtArm64Targ.LabelsUnique host)
    (hro : lkFkRtArm64Targ.RoAddrOk host ro) (hca : lkFkRtArm64Targ.CodeAddrOk host ro)
    (hcs : lkFkRtArm64Targ.CodeSpecOk host ro (Ψ ro) 0 0)
    {f : Fn} (hf : f ∈ lkFkRtLiveSwarMod.fns) :
    lkFkRtArm64Targ.Defined host f.name ∧
      lkFkRtArm64Targ.FnSpecGen host (some ro) (lkFkRtArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkRtArm64Cert.bound f.name) 0 := by
  obtain ⟨f', hf', hnm, has, hrs⟩ :=
    Lk3cFullKernelAssemble.mem_inlinePlan_of_mem lkFkRtArm64InlPlan hf
  have hmod' : ModuleOkRoInd Γ Ψ lkFkRtArm64InlMod :=
    Lk3cFullKernelAssemble.moduleOkRoInd_inlinePlan lkFkRtArm64InlPlan hmod
  have hconf' : RoState.ConformsAt lkFkRtArm64InlMod ro :=
    Lk3cFullKernelAssemble.conformsAt_inlinePlan lkFkRtArm64InlPlan hconf
  have hres := lkFkRtArm64Cert.fnSpecGen_of_moduleOkRoInd hmod' hconf' hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkRtArm64Targ host) hro hca
    (fun _ => hcs) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hf'
  rwa [hnm, has, hrs] at hres

theorem lkFkAccArm64_all_fnSpecGen
    {host : lkFkRtArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkAccHookMod)
    (hconf : RoState.ConformsAt lkFkAccHookMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkAccArm64Cert.code.IsInfixAt (lkFkRtArm64Targ.mach.prog host) k₀)
    (hu : lkFkRtArm64Targ.LabelsUnique host)
    (hro : lkFkRtArm64Targ.RoAddrOk host ro) (hca : lkFkRtArm64Targ.CodeAddrOk host ro)
    (hcs : lkFkRtArm64Targ.CodeSpecOk host ro (Ψ ro) 2048 0)
    (hext : ∀ p ∈ lkFkAccArm64Ext0,
      lkFkRtArm64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkFkAccArm64Ext0, ∀ q ∈ lkFkAccArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkFkAccArm64Ext0, p.1.1 ∉ lkFkAccHookMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkFkAccHookMod.fns) :
    lkFkRtArm64Targ.Defined host f.name ∧
      lkFkRtArm64Targ.FnSpecGen host (some ro) (lkFkRtArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkAccArm64Cert.bound f.name) 0 :=
  lkFkAccArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkRtArm64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkFkIndArm64_all_fnSpecGen
    {host : lkFkAdArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkIndLayerMod)
    (hconf : RoState.ConformsAt lkFkIndLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkIndArm64Cert.code.IsInfixAt (lkFkAdArm64Targ.mach.prog host) k₀)
    (hu : lkFkAdArm64Targ.LabelsUnique host)
    (hro : lkFkAdArm64Targ.RoAddrOk host ro) (hca : lkFkAdArm64Targ.CodeAddrOk host ro)
    (hcs : lkFkAdArm64Targ.CodeSpecOk host ro (Ψ ro) 163840 0)
    (hext : ∀ p ∈ lkFkIndArm64Ext0,
      lkFkAdArm64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkFkIndArm64Ext0, ∀ q ∈ lkFkIndArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkFkIndArm64Ext0, p.1.1 ∉ lkFkIndLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkFkIndLayerMod.fns) :
    lkFkAdArm64Targ.Defined host f.name ∧
      lkFkAdArm64Targ.FnSpecGen host (some ro) (lkFkAdArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkIndArm64Cert.bound f.name) 0 :=
  lkFkIndArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkAdArm64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkFkAdArm64_all_fnSpecGen
    {host : lkFkAdArm64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkAdLayerMod)
    (hconf : RoState.ConformsAt lkFkAdLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkAdArm64Cert.code.IsInfixAt (lkFkAdArm64Targ.mach.prog host) k₀)
    (hu : lkFkAdArm64Targ.LabelsUnique host)
    (hro : lkFkAdArm64Targ.RoAddrOk host ro) (hca : lkFkAdArm64Targ.CodeAddrOk host ro)
    (hcs : lkFkAdArm64Targ.CodeSpecOk host ro (Ψ ro) 278528 0)
    (hext : ∀ p ∈ lkFkAdArm64Ext0,
      lkFkAdArm64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkFkAdArm64Ext0, ∀ q ∈ lkFkAdArm64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkFkAdArm64Ext0, p.1.1 ∉ lkFkAdLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkFkAdLayerMod.fns) :
    lkFkAdArm64Targ.Defined host f.name ∧
      lkFkAdArm64Targ.FnSpecGen host (some ro) (lkFkAdArm64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkAdArm64Cert.bound f.name) 0 :=
  lkFkAdArm64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkAdArm64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

/-! ## 4. End-to-End ELF64 Soundness Directly on Certified `Cert.code` (`<= std3`) -/

theorem lkFkObj1Arm64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray)
    (hl : lowerDirectives lkFkRtCoreEnvSwarSpec.fnNames
      (lkFkRtArm64Cert.code ++ lkFkAccArm64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∃ choices : RelaxChoices,
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob)
        (lkFkRtArm64Cert.code ++ lkFkAccArm64Cert.code) lm.relocs 0) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have ⟨choices, hrel⟩ :=
    lowerDirectives_reloc_sound lkFkRtCoreEnvSwarSpec.fnNames
      (lkFkRtArm64Cert.code ++ lkFkAccArm64Cert.code) true true lm hl
  have hwf := fullKernelElf_sound (toElf64Input lm) elf hs
  have htx := fullKernelElf_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.2.2.2.2.2.2.1,
    ⟨choices, hrel.2.2.2.2.2.2.2.2.1⟩, hwf, htx⟩

theorem lkFkObj2Arm64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray)
    (hl : lowerDirectives lkFkTcEngineSpec.fnNames
      (lkFkTcArm64SccCert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∃ choices : RelaxChoices,
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob)
        (lkFkTcArm64SccCert.code) lm.relocs 0) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have ⟨choices, hrel⟩ :=
    lowerDirectives_reloc_sound lkFkTcEngineSpec.fnNames
      (lkFkTcArm64SccCert.code) true true lm hl
  have hwf := fullKernelElf_sound (toElf64Input lm) elf hs
  have htx := fullKernelElf_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.2.2.2.2.2.2.1,
    ⟨choices, hrel.2.2.2.2.2.2.2.2.1⟩, hwf, htx⟩

theorem lkFkObj3Arm64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray)
    (hl : lowerDirectives lkFkAddDeclIndSpec.fnNames
      (lkFkIndArm64Cert.code ++ lkFkAdArm64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∃ choices : RelaxChoices,
      Arm64RelocDirsSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob)
        (lkFkIndArm64Cert.code ++ lkFkAdArm64Cert.code) lm.relocs 0) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have ⟨choices, hrel⟩ :=
    lowerDirectives_reloc_sound lkFkAddDeclIndSpec.fnNames
      (lkFkIndArm64Cert.code ++ lkFkAdArm64Cert.code) true true lm hl
  have hwf := fullKernelElf_sound (toElf64Input lm) elf hs
  have htx := fullKernelElf_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.2.2.2.2.2.2.1,
    ⟨choices, hrel.2.2.2.2.2.2.2.2.1⟩, hwf, htx⟩

/-! ## 5. Direct Certified ELF64 `ET_REL` Emission (`0` `Spill`, `0` Re-Lowering!) -/

/-- Emit all 3 verified Arm64 ELF64 `.o` objects + `lk_full_kernel_abi.h` into `outDir` directly
from the computable certified directive streams proven equal to `lkFkRtArm64Cert.code`,
`lkFkAccArm64Cert.code`, `lkFkTcArm64SccCert.code`, `lkFkIndArm64Cert.code`, and
`lkFkAdArm64Cert.code` (`0` `PrintC`, `0` host `cc`, `0` re-lowering!). -/
def emitArm64FullKernelObjs (outDir : System.FilePath) : IO (Nat × Nat × Nat) := do
  writeFullKernelAbiHeader outDir
  let obj1Dirs := lkFkRtArm64AllCode ++ lkFkAccArm64AllCode
  let obj2Dirs := lkFkTcArm64AllCode
  let obj3Dirs := lkFkIndArm64AllCode ++ lkFkAdArm64AllCode
  let elf1 := assembleDirectivesToElf64 lkFkRtCoreEnvSwarSpec.fnNames obj1Dirs true true
  let elf2 := assembleDirectivesToElf64 lkFkTcEngineSpec.fnNames obj2Dirs true true
  let elf3 := assembleDirectivesToElf64 lkFkAddDeclIndSpec.fnNames obj3Dirs true true
  let sz1 ← writeElf64Checked (outDir / "lk_rt_core_env.o") .aarch64 elf1
  let sz2 ← writeElf64Checked (outDir / "lk_tc_engine.o") .aarch64 elf2
  let sz3 ← writeElf64Checked (outDir / "lk_add_decl_ind.o") .aarch64 elf3
  pure (sz1, sz2, sz3)

end

end LeanQbeTest.T.Lk3cFullKernelArm64Emit
