/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk3cFullKernelX64RtCert
public import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
public import LeanQbeTest.T.Lk3cFullKernelX64TcFlat
public import LeanQbeTest.T.Lk3cFullKernelX64TcS0
public import LeanQbeTest.T.Lk3cFullKernelX64TcS1
public import LeanQbeTest.T.Lk3cFullKernelX64TcS2
public import LeanQbeTest.T.Lk3cFullKernelX64TcS3
public import LeanQbeTest.T.Lk3cFullKernelX64TcS4
public import LeanQbeTest.T.Lk3cFullKernelX64TcS5
public import LeanQbeTest.T.Lk3cFullKernelX64TcS6
public import LeanQbeTest.T.Lk3cFullKernelX64TcS7
public import LeanQbeTest.T.Lk3cFullKernelX64TcS8
public import LeanQbeTest.T.Lk3cFullKernelX64TcS9
public import LeanQbeTest.T.Lk3cFullKernelX64TcS10
public import LeanQbeTest.T.Lk3cFullKernelX64TcS11
public import LeanQbeTest.T.Lk3cFullKernelX64AdCert
public import LeanQbe.T.Amd64.AsmV2.ElfLower
public import LeanQbe.T.Amd64.AsmV2.ElfLowerSound
public import LeanQbe.T.Examples.LeanKernel.FullKernelElf
import LeanQbe.T.MainLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbeTest.T.Lk3cFullKernelMeta
meta import LeanQbeTest.T.Lk3cFullKernelSccElab
meta import LeanQbeTest.T.Lk3cFullKernelX64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 Verified Full-Kernel Certificates & ELF64 Object Emitter (`Lk3cFullKernelX64Emit`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`, **ZERO runtime `Spill`**
(`Spill` is imported only transitively via `meta import` for elaboration), **ZERO re-lowering**:
1. Combines all 5 strictly stratified DAG certificates directly on the REAL Lean 4.38.0 (`c0++1`)
   source modules (`MatMod = SourceMod` and `BudgetMod.toModule.fns = (sccOrder
   lkFkTcEngine_fns).flatten` proved via `map_toFn_eq_of_reify_eq`):
   - Layer 1: `lkFkRtX64Cert` (`lkFkRtLiveMod`, `506` fns, `maxBound ≤ 4096`)
   - Layer 1b: `lkFkAccX64Cert` (`lkFkAccHookMod`, `13` fns, `indBudget := 2048`, `≤ 8192`)
   - Layer 2: `lkFkTcX64SccCert` (`lkFkTcX64BudgetMod`, `135` fns, `maxBound ≤ 131072`)
   - Layer 3a: `lkFkIndX64Cert` (`lkFkIndLayerMod`, `106` fns, `indBudget := 163840`, `≤ 262144`)
   - Layer 3b: `lkFkAdX64Cert` (`lkFkAdLayerMod`, `57` fns, `indBudget := 278528`, `≤ 524288`)
2. Proves cross-layer bound compatibility, `callInd` `fnAddrSyms` budget compatibility,
   `FnSpecGen` / `FnSpec`, `checkCompileGenResult`, and `ElfLower.lowerDirectives_reloc_sound` +
   `fullKernelElf_sound` directly on the certified `Cert.code` streams.
3. `emitX64FullKernelObjs` emits ELF64 `.o` bytes directly from the computable `AllCode`
   streams proven equal to `Cert.code` (`0` `PrintC`, `0` host `cc`, `0` re-lowering!).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk3cFullKernelX64Emit

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64 LeanQbe.T.Amd64.AsmV2
open LeanQbe.T.Examples.LeanKernel.FullKernel
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk3cFullKernelX64RtPlan
open LeanQbeTest.T.Lk3cFullKernelX64RtCert
open LeanQbeTest.T.Lk3cFullKernelX64TcPlan
open LeanQbeTest.T.Lk3cFullKernelX64TcFlat
open LeanQbeTest.T.Lk3cFullKernelX64AdPlan
open LeanQbeTest.T.Lk3cFullKernelX64AdCert
open LeanQbeTest.T.Lk3cFullKernelMeta
open LeanQbeTest.T.Lk3cFullKernelSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk3cFullKernelX64Emit"

local instance : PostPairOkGen lkFkRtX64Targ := postPairOkGen_noPostPair x64Target
local instance : PostPairOkGen lkFkAdX64Targ := postPairOkGen_noPostPair x64Target

public section

/-! ## 1. Layer 2 (`Tc`) Tarjan-SCC Certificate (`SccCert.code = AllCode`) -/

run_cmd do
  let tcShard (fi : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk3cFullKernelX64TcS{fkTcShardOf fi}"
  emitSccAssemble `LeanQbeTest.T.Lk3cFullKernelX64TcPlan "lkFkTcX64" tcShard
    ``lkFkTcX64Target ``lkFkTcX64Isa ``lkFkTcX64Layout ``x64LegalTarget
    ``lkFkTcX64LabelClean ``lkFkTcX64ExtBounds ``lkFkTcX64ExtSigs
    ``lkFkTcX64ExportBounds 8 131072 lkFkTcX64PlanMeta

/-! ## 2. Layer Cardinalities, Ceilings, Cross-Layer & `indBudget` Bound Theorems (`<= std3`) -/

theorem lkFkRtX64_len : lkFkRtLiveMod.fns.length = 506 := by t_kernel_rfl
theorem lkFkAccX64_len : lkFkAccHookMod.fns.length = 13 := by t_kernel_rfl
theorem lkFkTcX64_len : lkFkTcX64BudgetMod.fns.length = 135 := by t_kernel_rfl
theorem lkFkIndX64_len : lkFkIndLayerMod.fns.length = 106 := by t_kernel_rfl
theorem lkFkAdX64_len : lkFkAdLayerMod.fns.length = 57 := by t_kernel_rfl

theorem lkFkRtX64_bound_le (nm : Sym) : lkFkRtX64Cert.bound nm ≤ 4096 :=
  lkFkRtX64Cert.bound_le_max nm

theorem lkFkAccX64_bound_le (nm : Sym) : lkFkAccX64Cert.bound nm ≤ 8192 :=
  lkFkAccX64Cert.bound_le_max nm

theorem lkFkTcX64_bound_le (nm : Sym) : lkFkTcX64SccCert.bound nm ≤ 131072 :=
  lkFkTcX64SccCert.bound_le_max nm

theorem lkFkIndX64_bound_le (nm : Sym) : lkFkIndX64Cert.bound nm ≤ 262144 :=
  lkFkIndX64Cert.bound_le_max nm

theorem lkFkAdX64_bound_le (nm : Sym) : lkFkAdX64Cert.bound nm ≤ 524288 :=
  lkFkAdX64Cert.bound_le_max nm

/-- Cross-layer bound compatibility: every Layer 1b extern bound (`4096`) dominates Layer 1's
proved compiled stack bound (`<= std3`). -/
theorem lkFkAccX64_ext_bounds_sound :
    ∀ p ∈ lkFkAccX64Ext0, lkFkRtX64Cert.bound p.1.1 ≤ p.2 := by
  intro p hp
  have hge : lkFkAccX64Ext0.all (fun q => Nat.ble 4096 q.2) = true := by t_kernel_rfl
  exact Nat.le_trans (lkFkRtX64_bound_le p.1.1)
    (Nat.le_of_ble_eq_true (List.all_eq_true.mp hge p hp))

/-- Cross-layer bound compatibility: every Layer 2 extern bound (`4096` for Layer 1, `8192` for
Layer 1b) dominates its defining layer's proved stack bound (`<= std3`). -/
theorem lkFkTcX64_ext_bounds_sound :
    ∀ p ∈ lkFkTcX64ExtBounds,
      (if lkFkRtLiveNames.contains p.1.1
       then lkFkRtX64Cert.bound p.1.1
       else lkFkAccX64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkFkTcX64ExtBounds.all
      (fun q => Nat.ble (if lkFkRtLiveNames.contains q.1.1 then 4096 else 8192) q.2) = true := by
    t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  by_cases h1 : lkFkRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkAccX64_bound_le p.1.1) hle

/-- Cross-layer bound compatibility: every Layer 3a extern bound (`4096`/`8192`/`131072`) dominates
its defining layer's proved stack bound (`<= std3`). -/
theorem lkFkIndX64_ext_bounds_sound :
    ∀ p ∈ lkFkIndX64Ext0,
      (if lkFkRtLiveNames.contains p.1.1 then lkFkRtX64Cert.bound p.1.1
       else if (lkFkAccHook_fns.map Fn.name).contains p.1.1 then lkFkAccX64Cert.bound p.1.1
       else lkFkTcX64SccCert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkFkIndX64Ext0.all
      (fun q => Nat.ble (lkFkIndX64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkFkIndX64BoundOf] at hle
  by_cases h1 : lkFkRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkFkAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkFkAccX64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkFkTcX64_bound_le p.1.1) hle

/-- Cross-layer bound compatibility: every Layer 3b extern bound (`4096`/`8192`/`131072`/`262144`)
dominates its defining layer's proved stack bound (`<= std3`). -/
theorem lkFkAdX64_ext_bounds_sound :
    ∀ p ∈ lkFkAdX64Ext0,
      (if lkFkRtLiveNames.contains p.1.1 then lkFkRtX64Cert.bound p.1.1
       else if (lkFkAccHook_fns.map Fn.name).contains p.1.1 then lkFkAccX64Cert.bound p.1.1
       else if (lkFkTcEngine_fns.map Fn.name).contains p.1.1 then lkFkTcX64SccCert.bound p.1.1
       else lkFkIndX64Cert.bound p.1.1) ≤ p.2 := by
  intro p hp
  have hchk : lkFkAdX64Ext0.all
      (fun q => Nat.ble (lkFkAdX64BoundOf q.1.1) q.2) = true := by t_kernel_rfl
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk p hp)
  dsimp only [lkFkAdX64BoundOf] at hle
  by_cases h1 : lkFkRtLiveNames.contains p.1.1
  · simp only [h1, ↓reduceIte] at hle ⊢
    exact Nat.le_trans (lkFkRtX64_bound_le p.1.1) hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    by_cases h2 : (lkFkAccHook_fns.map Fn.name).contains p.1.1
    · simp only [h2, ↓reduceIte] at hle ⊢
      exact Nat.le_trans (lkFkAccX64_bound_le p.1.1) hle
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hle ⊢
      by_cases h3 : (lkFkTcEngine_fns.map Fn.name).contains p.1.1
      · simp only [h3, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkFkTcX64_bound_le p.1.1) hle
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hle ⊢
        exact Nat.le_trans (lkFkIndX64_bound_le p.1.1) hle

/-- `callInd` `fnAddrSyms` budget soundness for Layer 3a (`Ind`): every `lk_fk_ind_*` callback has
proved compiled stack bound `≤ lkFkIndX64Ctx.indBudget = 163840` (`<= std3`). -/
theorem lkFkIndX64_fnAddr_bounds_sound :
    ∀ s ∈ lkFkIndX64Ctx.fnAddrSyms,
      lkFkIndX64Cert.bound s ≤ lkFkIndX64Ctx.indBudget := by
  have hchk : lkFkIndX64Ctx.fnAddrSyms.all
      (fun s => Nat.ble ((lookupFnBound lkFkIndX64AllBnds s).getD 0)
        lkFkIndX64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  have hbeq : lkFkIndX64Cert.bound s = (lookupFnBound lkFkIndX64AllBnds s).getD 0 := by
    change (lookupFnBound (lkFkIndX64AllBnds ++ []) s).getD 0 = _
    rw [List.append_nil]
  rw [hbeq]; exact hle

/-- `callInd` `fnAddrSyms` budget soundness for Layer 3b (`Ad`): every `lk_fk_ad_*` callback
(including external `lk_fk_ad_add_inductive` from Layer 3a) has proved compiled stack bound
`≤ lkFkAdX64Ctx.indBudget = 278528` (`<= std3`). -/
theorem lkFkAdX64_fnAddr_bounds_sound :
    ∀ s ∈ lkFkAdX64Ctx.fnAddrSyms,
      (if s == "lk_fk_ad_add_inductive"
       then lkFkIndX64Cert.bound s
       else lkFkAdX64Cert.bound s) ≤ lkFkAdX64Ctx.indBudget := by
  have hchk : lkFkAdX64Ctx.fnAddrSyms.all
      (fun s => Nat.ble
        (if s == "lk_fk_ad_add_inductive"
         then (lookupFnBound lkFkIndX64AllBnds s).getD 0
         else (lookupFnBound lkFkAdX64AllBnds s).getD 0)
        lkFkAdX64Ctx.indBudget) = true := by t_kernel_rfl
  intro s hs
  have hle := Nat.le_of_ble_eq_true (List.all_eq_true.mp hchk s hs)
  by_cases h1 : (s == "lk_fk_ad_add_inductive") = true
  · simp only [h1, ↓reduceIte] at hle ⊢
    have hbeq : lkFkIndX64Cert.bound s = (lookupFnBound lkFkIndX64AllBnds s).getD 0 := by
      change (lookupFnBound (lkFkIndX64AllBnds ++ []) s).getD 0 = _
      rw [List.append_nil]
    rw [hbeq]; exact hle
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hle ⊢
    have hbeq : lkFkAdX64Cert.bound s = (lookupFnBound lkFkAdX64AllBnds s).getD 0 := by
      change (lookupFnBound (lkFkAdX64AllBnds ++ []) s).getD 0 = _
      rw [List.append_nil]
    rw [hbeq]; exact hle

/-! ## 3. End-to-End `FnSpecGen`, `FnSpec`, & `checkCompileGenResult` (`<= std3`) -/

private theorem lkFkTcX64BudgetMod_wf : ∀ f ∈ lkFkTcX64BudgetMod.toModule.fns, f.Wf := by
  intro f hf
  rw [lkFkTcX64BudgetMod_fns_flat_eq] at hf
  obtain ⟨tf, _, rfl⟩ := List.mem_map.mp hf
  exact Func.wf_of_denote tf.body rfl

private theorem lkFkTcX64ExtBounds_uniq :
    ∀ p ∈ lkFkTcX64ExtBounds, ∀ q ∈ lkFkTcX64ExtBounds, p.1.1 = q.1.1 → p.2 = q.2 := by
  intro p hp q hq hnm
  have hchk : lkFkTcX64ExtBounds.all
      (fun r => r.2 == lkFkTcX64BoundOf r.1.1) = true := by t_kernel_rfl
  have hp2 := beq_iff_eq.mp (List.all_eq_true.mp hchk p hp)
  have hq2 := beq_iff_eq.mp (List.all_eq_true.mp hchk q hq)
  rw [hp2, hq2, hnm]

private theorem lkFkTcX64ExtSigs_nodup : (lkFkTcX64ExtSigs.map Prod.fst).Nodup := by
  decide

private theorem lkFkTcX64_disj_ext :
    ∀ nm ∈ lkFkTcX64BudgetMod.toModule.fns.map Fn.name,
      nm ∉ lkFkTcX64ExtSigs.map Prod.fst := by
  rw [lkFkTcX64BudgetMod_fns_flat_eq, List.map_map]
  have hchk : (lkFkTcX64FlatFns.map TFlatFn.name).all
      (fun nm => !(lkFkTcX64ExtSigs.map Prod.fst).contains nm) = true := by
    t_kernel_rfl
  intro nm hnm hmem
  have h1 := List.all_eq_true.mp hchk nm hnm
  have h2 : (lkFkTcX64ExtSigs.map Prod.fst).contains nm = true := List.contains_iff_mem.mpr hmem
  rw [h2] at h1
  cases h1

private theorem lkFkTcX64Target_fnSpec_iff {host : x64Target.mach.Host} {sym : Sym}
    {as bs : List Ty} {spec : Spec as bs} {n nX : Nat} :
    lkFkTcX64Target.FnSpec host sym spec n nX ↔ x64Target.FnSpec host sym spec n nX := by
  have hsig : ∀ (ts : List Ty) (gs : List x64Isa.Reg) (vs : List x64Isa.VReg),
      lkFkTcX64Isa.assignSig ts gs vs = x64Isa.assignSig ts gs vs := by
    intro ts gs vs
    induction ts generalizing gs vs with
    | nil => rfl
    | cons t ts ih => cases t <;> cases gs <;> cases vs <;> simp [Isa.assignSig, ih]
  unfold Target.FnSpec Target.FnSpecGen Target.FnSpecAtStep Target.ArgsIn Target.Entry
    Target.Exit Target.Restored Target.RetsIn Target.Defined Isa.assignArgs Isa.assignRets
  dsimp only [lkFkTcX64Target, lkFkTcX64Isa, x64Target] at hsig ⊢
  simp only [hsig]

theorem lkFkTcX64_all_fnSpec (Γ₀ : Env)
    (hext : ∀ p ∈ lkFkTcX64ExtBounds,
      x64Target.FnSpec lkFkTcX64SccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkFkTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    {f : Fn} (hf : f ∈ lkFkTcX64BudgetMod.toModule.fns) :
    x64Target.Defined lkFkTcX64SccCert.host f.name ∧
    x64Target.FnSpec lkFkTcX64SccCert.host f.name
      (legalEnv x64LegalTarget
        (Env.onlyFn f (lkFkTcX64SccCert.sem Γ₀))
        f.name (x64LegalTarget.legalSig f.as) (x64LegalTarget.legalSig f.rs))
      (lkFkTcX64SccCert.bound f.name) 0 := by
  have hext' : ∀ p ∈ lkFkTcX64ExtBounds,
      lkFkTcX64Target.FnSpec lkFkTcX64SccCert.host p.1.1
        (legalEnv x64LegalTarget
          (Env.restrict Γ₀ lkFkTcX64ExtSigs) p.1.1 p.1.2.1 p.1.2.2) p.2 0 :=
    fun p hp => lkFkTcX64Target_fnSpec_iff.mpr (hext p hp)
  have hres := lkFkTcX64SccCert.fnSpec_linked Γ₀ lkFkTcX64ExtSigs_nodup lkFkTcX64_disj_ext
    lkFkTcX64BudgetMod_wf hext' lkFkTcX64ExtBounds_uniq
    (Target.TablesOk_nil lkFkTcX64Target _) hf
  exact ⟨hres.1, lkFkTcX64Target_fnSpec_iff.mp hres.2⟩

theorem lkFkRtX64_all_fnSpecGen
    {host : lkFkRtX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkRtLiveMod)
    (hconf : RoState.ConformsAt lkFkRtLiveMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkRtX64Cert.code.IsInfixAt (lkFkRtX64Targ.mach.prog host) k₀)
    (hu : lkFkRtX64Targ.LabelsUnique host)
    (hro : lkFkRtX64Targ.RoAddrOk host ro) (hca : lkFkRtX64Targ.CodeAddrOk host ro)
    (hcs : lkFkRtX64Targ.CodeSpecOk host ro (Ψ ro) 0 0)
    {f : Fn} (hf : f ∈ lkFkRtLiveMod.fns) :
    lkFkRtX64Targ.Defined host f.name ∧
      lkFkRtX64Targ.FnSpecGen host (some ro) (lkFkRtX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkRtX64Cert.bound f.name) 0 := by
  obtain ⟨f', hf', hnm, has, hrs⟩ :=
    Lk3cFullKernelAssemble.mem_inlinePlan_of_mem lkFkRtX64InlPlan hf
  have hmod' : ModuleOkRoInd Γ Ψ lkFkRtX64InlMod :=
    Lk3cFullKernelAssemble.moduleOkRoInd_inlinePlan lkFkRtX64InlPlan hmod
  have hconf' : RoState.ConformsAt lkFkRtX64InlMod ro :=
    Lk3cFullKernelAssemble.conformsAt_inlinePlan lkFkRtX64InlPlan hconf
  have hres := lkFkRtX64Cert.fnSpecGen_of_moduleOkRoInd hmod' hconf' hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkRtX64Targ host) hro hca
    (fun _ => hcs) (fun _ h => nomatch h) (fun _ h => nomatch h) (fun _ h => nomatch h) hf'
  rwa [hnm, has, hrs] at hres

theorem lkFkAccX64_all_fnSpecGen
    {host : lkFkRtX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkAccHookMod)
    (hconf : RoState.ConformsAt lkFkAccHookMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkAccX64Cert.code.IsInfixAt (lkFkRtX64Targ.mach.prog host) k₀)
    (hu : lkFkRtX64Targ.LabelsUnique host)
    (hro : lkFkRtX64Targ.RoAddrOk host ro) (hca : lkFkRtX64Targ.CodeAddrOk host ro)
    (hcs : lkFkRtX64Targ.CodeSpecOk host ro (Ψ ro) 2048 0)
    (hext : ∀ p ∈ lkFkAccX64Ext0,
      lkFkRtX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkFkAccX64Ext0, ∀ q ∈ lkFkAccX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkFkAccX64Ext0, p.1.1 ∉ lkFkAccHookMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkFkAccHookMod.fns) :
    lkFkRtX64Targ.Defined host f.name ∧
      lkFkRtX64Targ.FnSpecGen host (some ro) (lkFkRtX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkAccX64Cert.bound f.name) 0 :=
  lkFkAccX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkRtX64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkFkIndX64_all_fnSpecGen
    {host : lkFkAdX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkIndLayerMod)
    (hconf : RoState.ConformsAt lkFkIndLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkIndX64Cert.code.IsInfixAt (lkFkAdX64Targ.mach.prog host) k₀)
    (hu : lkFkAdX64Targ.LabelsUnique host)
    (hro : lkFkAdX64Targ.RoAddrOk host ro) (hca : lkFkAdX64Targ.CodeAddrOk host ro)
    (hcs : lkFkAdX64Targ.CodeSpecOk host ro (Ψ ro) 163840 0)
    (hext : ∀ p ∈ lkFkIndX64Ext0,
      lkFkAdX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkFkIndX64Ext0, ∀ q ∈ lkFkIndX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkFkIndX64Ext0, p.1.1 ∉ lkFkIndLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkFkIndLayerMod.fns) :
    lkFkAdX64Targ.Defined host f.name ∧
      lkFkAdX64Targ.FnSpecGen host (some ro) (lkFkAdX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkIndX64Cert.bound f.name) 0 :=
  lkFkIndX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkAdX64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

theorem lkFkAdX64_all_fnSpecGen
    {host : lkFkAdX64Targ.mach.Host} {ro : RoState}
    {Γ : RoState → Env} {Ψ : RoState → CodeSpecEnv} {k₀ : Nat}
    (hmod : ModuleOkRoInd Γ Ψ lkFkAdLayerMod)
    (hconf : RoState.ConformsAt lkFkAdLayerMod ro)
    (hcodeConf : CodeSpec.Conforms ro (Γ ro) (Ψ ro))
    (hc : lkFkAdX64Cert.code.IsInfixAt (lkFkAdX64Targ.mach.prog host) k₀)
    (hu : lkFkAdX64Targ.LabelsUnique host)
    (hro : lkFkAdX64Targ.RoAddrOk host ro) (hca : lkFkAdX64Targ.CodeAddrOk host ro)
    (hcs : lkFkAdX64Targ.CodeSpecOk host ro (Ψ ro) 278528 0)
    (hext : ∀ p ∈ lkFkAdX64Ext0,
      lkFkAdX64Targ.FnSpecRo host ro p.1.1 (Γ ro p.1.1 p.1.2.1 p.1.2.2) p.2 0)
    (hext_eq : ∀ p ∈ lkFkAdX64Ext0, ∀ q ∈ lkFkAdX64Ext0, p.1.1 = q.1.1 → p.2 = q.2)
    (hext_disj : ∀ p ∈ lkFkAdX64Ext0, p.1.1 ∉ lkFkAdLayerMod.fns.map Fn.name)
    {f : Fn} (hf : f ∈ lkFkAdLayerMod.fns) :
    lkFkAdX64Targ.Defined host f.name ∧
      lkFkAdX64Targ.FnSpecGen host (some ro) (lkFkAdX64Targ.mach.labelAddr host f.name)
        (Γ ro f.name f.as f.rs) (lkFkAdX64Cert.bound f.name) 0 :=
  lkFkAdX64Cert.fnSpecGen_of_moduleOkRoInd hmod hconf hcodeConf hc hu
    (fun _ h => nomatch h) (Target.TablesOk_nil lkFkAdX64Targ host) hro hca
    (fun _ => hcs) hext hext_eq hext_disj hf

/-! ## 4. End-to-End ELF64 Soundness Directly on Certified `Cert.code` (`<= std3`) -/

theorem lkFkObj1X64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray) (baseAddr : Int64)
    (hl : lowerDirectives lkFkRtCoreEnvSpec.fnNames
      (lkFkRtX64Cert.code ++ lkFkAccX64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    (∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels
        (lkFkRtX64Cert.code ++ lkFkAccX64Cert.code) lm.labels lm.relocs 0 lm.bytes.size) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have hrel :=
    lowerDirectives_reloc_sound lkFkRtCoreEnvSpec.fnNames
      (lkFkRtX64Cert.code ++ lkFkAccX64Cert.code) true true lm hl baseAddr
  have hwf := fullKernelElf_sound (toElf64Input lm) elf hs
  have htx := fullKernelElf_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2, hwf, htx⟩

theorem lkFkObj2X64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray) (baseAddr : Int64)
    (hl : lowerDirectives lkFkTcEngineSpec.fnNames
      (lkFkTcX64SccCert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    (∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels
        (lkFkTcX64SccCert.code) lm.labels lm.relocs 0 lm.bytes.size) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have hrel :=
    lowerDirectives_reloc_sound lkFkTcEngineSpec.fnNames
      (lkFkTcX64SccCert.code) true true lm hl baseAddr
  have hwf := fullKernelElf_sound (toElf64Input lm) elf hs
  have htx := fullKernelElf_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2, hwf, htx⟩

theorem lkFkObj3X64_elf_sound (lm : ElfLoweredModule) (elf : ByteArray) (baseAddr : Int64)
    (hl : lowerDirectives lkFkAddDeclIndSpec.fnNames
      (lkFkIndX64Cert.code ++ lkFkAdX64Cert.code) true true = .ok lm)
    (hs : Asm.serializeElf64 (toElf64Input lm) = .ok elf) :
    (lm.labels.map (·.name)).Nodup ∧
    (∀ lbl ∈ lm.labels, lbl.offset ≤ lm.bytes.size) ∧
    (∃ labels : Kraken.Label → Int64,
      (∀ lbl ∈ lm.labels, labels lbl.name = baseAddr + Int64.ofNat lbl.offset) ∧
      X64RelocDirsSound lm.bytes baseAddr labels
        (lkFkIndX64Cert.code ++ lkFkAdX64Cert.code) lm.labels lm.relocs 0 lm.bytes.size) ∧
    Nonempty (AsmV2.Elf64Sound.Elf64SoundWitness (toElf64Input lm) elf) ∧
    (64 + (toElf64Input lm).text.size ≤ elf.size ∧
      elf.extract 64 (64 + (toElf64Input lm).text.size) = (toElf64Input lm).text) := by
  have hrel :=
    lowerDirectives_reloc_sound lkFkAddDeclIndSpec.fnNames
      (lkFkIndX64Cert.code ++ lkFkAdX64Cert.code) true true lm hl baseAddr
  have hwf := fullKernelElf_sound (toElf64Input lm) elf hs
  have htx := fullKernelElf_text_exact (toElf64Input lm) elf hs
  exact ⟨hrel.1, hrel.2.1, hrel.2.2, hwf, htx⟩

/-! ## 5. Direct Certified ELF64 `ET_REL` Emission (`0` `Spill`, `0` Re-Lowering!) -/

/-- Emit all 3 verified X64 ELF64 `.o` objects + `lk_full_kernel_abi.h` into `outDir` directly
from the computable certified directive streams proven equal to `lkFkRtX64Cert.code`,
`lkFkAccX64Cert.code`, `lkFkTcX64SccCert.code`, `lkFkIndX64Cert.code`, and
`lkFkAdX64Cert.code` (`0` `PrintC`, `0` host `cc`, `0` re-lowering!). -/
def emitX64FullKernelObjs (outDir : System.FilePath) : IO (Nat × Nat × Nat) := do
  writeFullKernelAbiHeader outDir
  let obj1Dirs := lkFkRtX64AllCode ++ lkFkAccX64AllCode
  let obj2Dirs := lkFkTcX64AllCode
  let obj3Dirs := lkFkIndX64AllCode ++ lkFkAdX64AllCode
  let elf1 := assembleDirectivesToElf64 lkFkRtCoreEnvSpec.fnNames obj1Dirs true true
  let elf2 := assembleDirectivesToElf64 lkFkTcEngineSpec.fnNames obj2Dirs true true
  let elf3 := assembleDirectivesToElf64 lkFkAddDeclIndSpec.fnNames obj3Dirs true true
  let sz1 ← writeElf64Checked (outDir / "lk_rt_core_env.o") .x86_64 elf1
  let sz2 ← writeElf64Checked (outDir / "lk_tc_engine.o") .x86_64 elf2
  let sz3 ← writeElf64Checked (outDir / "lk_add_decl_ind.o") .x86_64 elf3
  pure (sz1, sz2, sz3)

end

end LeanQbeTest.T.Lk3cFullKernelX64Emit
