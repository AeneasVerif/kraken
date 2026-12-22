/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
public import LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelSoundL2Lift
import LeanQbe.T.Native.Std3Guard
import LeanQbeTest.T.Lk4fSingleFileSoundCommon
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 Real `8 MiB` Stack-Decoupled Arbitrary-Fuel TC API (`Lk4fSfV2X64StackFuelApi`)

Instantiates `MR 149` (`UnivTcStackFuelSoundTop`: arbitrary dynamic `fuel : Nat` decoupled from
physical call-stack depth `rdCap`, `ndCap`) directly onto BOTH real compiled `8 MiB` x86-64 Layer-2
TypeChecker certificates (`MR 131` `lkSfV2TcX64SccCert` & `lkSfV2TcX64PlainSccCert`), with BOTH
single-solver `[bvSolveVerifiedBin]` and `6`-solver `multi6VerifiedBins` (`MR 143`), and lifts
through `Amd64.Native.byteSemRoRel8M` onto the real `1,345`-fn compiled x86-64
`lkSfV2KissatX64Img` (`MR 127` / `MR 135`)!

Strictly X64-isolated (`checkEnvNoArm`, `0` Arm64 imports), `<= std3`, `100%` direct `#assert_std3`
on all public declarations, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, ZERO new open
hypothesis `structure`/`inductive`/`class`/`abbrev .*Hyp` declarations.

## Exact `8 MiB` Real Compiled x86-64 Stack-Decoupled Bounds (`stepCost = 1024 B`, `M = 0`)
1. **Pass-1 Plain (`lkSfV2TcX64PlainBudgetApi` on `lkSfV2TcX64PlainSccCert.sem`):**
   - `minFloor = 4_096 B`, `stepCost = 1_024 B`, `maxB = 3_670_016 B` (`≤ 8_388_608 B`), giving
     `3_580` stack steps (`26 * rdCap + 8 * ndCap ≤ 3_562`):
   - At standard `max_rec_depth = 64`: tight max **`(rdCap = 64, ndCap = 237)`**
     (`3_667_968 ≤ 3_670_016 B`; `ndCap = 238` gives `3_676_160 > 3_670_016 B`).
   - At `ndCap = 0`: exact saturating **`(rdCap = 137, ndCap = 0)`**
     (`3_670_016 = 3_670_016 B`, `0 B` slack; `rdCap = 138` gives `3_696_640 > 3_670_016 B`).
   - At `rdCap = 128`: tight max **`(rdCap = 128, ndCap = 29)`** (`3_667_968 ≤ 3_670_016 B`).
2. **Pass-2 Mode-V (`lkSfV2TcX64BudgetApi` on `lkSfV2TcX64SccCert.sem`):**
   - `minFloor = 4_194_304 B`, `stepCost = 1_024 B`, `maxB = 7_864_320 B` (`≤ 8_388_608 B`), giving
     `3_584` stack steps (`26 * rdCap + 8 * ndCap ≤ 3_566`):
   - At standard `max_rec_depth = 64`: tight max **`(rdCap = 64, ndCap = 237)`**
     (`7_858_176 ≤ 7_864_320 B`; `ndCap = 238` gives `7_866_368 > 7_864_320 B`).
   - At `ndCap = 0`: tight max **`(rdCap = 137, ndCap = 0)`**
     (`7_860_224 ≤ 7_864_320 B`; `rdCap = 138` gives `7_886_848 > 7_864_320 B`).
   - At `rdCap = 128`: tight max **`(rdCap = 128, ndCap = 29)`** (`7_858_176 ≤ 7_864_320 B`).
3. **Decoupling from Dynamic `fuel : Nat`:**
   - Old fuel-coupled `MR 123`/`MR 131` exceeds `maxB` already at `fl = 137` and requires
     `> 1.6 GiB` at `fl = 65536`. Under `MR 149`, EVERY `fl : Nat` — specifically `fl = 65536`
     AND `fl = 2^64 - 1` — holds inside `8 MiB` under the exact `sfTcStackExt` preconditions
     (`sfTcGuardMem` framing, `.mdata` depth bound `M`, vector-buffer disjointness, `noEta` /
     `lk_induct_val_has_eta = 0#32`, and runtime guards `maxRd.toNat - rd.toNat ≤ rdCap`,
     `sfTcNatDepthRem nd ≤ ndCap`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbeTest.T.Lk4fSfV2X64StackFuelApi

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Amd64 LeanQbe.T.Amd64.Native LeanQbe.T.Amd64.Examples
open LeanQbe.T.Examples.LeanKernel
open Core.Spec Env.Spec Spec Spec.Model Spec.ModelCast Spec.TcEnvMetaCastCore
open TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq TypeChecker.EngineWpCore
open TypeChecker.EngineWpCore2 TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState
open SingleFile SingleFile.Kernel SingleFile.SimpleInductV2 SingleFile.KernelV2 SingleFile.Wp
open SingleFile.KissatWitness SingleFile.NativeBinCb SingleFile.NativeBinWpCore
open SingleFile.NativeBinWp SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.FullWpL3Plain SingleFile.UnivArenaDriverWpPlain SingleFile.UnivArenaDriverWpExt
open SingleFile.UnivAddDeclIndWp SingleFile.UnivTcEnvBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open SingleFile.UnivTcCicRuntimeWpBase SingleFile.UnivTcDefEqDeltaWpBase
open SingleFile.UnivTcFullCicBase SingleFile.UnivTcFullCicCic SingleFile.UnivTcFullCicCic2
open SingleFile.UnivTcFullCicCic3 SingleFile.UnivTcFullCicClose SingleFile.UnivTcZeroAlgBase
open SingleFile.UnivCbBridgeWpBase SingleFile.UnivTcCbUnifiedBase
open SingleFile.UnivTcBudgetStepSoundBase SingleFile.UnivTcBudgetStepSoundScc
open SingleFile.UnivTcBudgetStepSoundLift SingleFile.UnivTcBudgetStepSoundTop
open SingleFile.UnivTcStackFuelSoundBase SingleFile.UnivTcStackFuelSoundLift
open SingleFile.UnivTcStackFuelSoundTop
open SingleFile.UnivV2AccelSoundL2Lift SingleFile.UnivV2AccelSoundTop
open SingleFile.UnivModeVRootedCbSafeGate4 (SfNativeBinTableMem)
open LeanQbe.T.Examples.Native.NativeBvSolveProc
open LeanQbeTest.T.Lk4fSingleFileCommon LeanQbeTest.T.Lk4fSingleFileSoundCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan LeanQbeTest.T.Lk4fSfV2X64TcFlat
open LeanQbeTest.T.Lk4fSfV2X64TcCert LeanQbeTest.T.Lk4fSfV2X64TcBudgetApi
open LeanQbeTest.T.Lk4fSfV2X64AdPlan LeanQbeTest.T.Lk4fSfV2X64AdCert
open LeanQbeTest.T.Lk4fSfV2X64Emit LeanQbeTest.T.Lk4fSfV2KissatImgBuilt
open LeanQbeTest.T.Lk4fSfV2SoundCapstoneBase
open scoped LeanQbe.T.FC

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64StackFuelApi"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb
  sfV2CanonΓ1bOf sfV2CanonΓ2Of sfV2CanonΓ2
  lkSfV2X64CanonΓPlain lkSfV2X64CanonΓPre lkSfV2X64CanonΓ
  lkSfV2TcX64SccCert lkSfV2TcX64PlainSccCert

private abbrev sfAll7TcNames : List Sym :=
  [ "lk_tc_whnf", "lk_tc_infer", "lk_tc_is_def_eq", "lk_tc_check"
  , "lk_tc_ensure_sort_core", "lk_tc_ensure_sort", "lk_tc_is_prop" ]

private theorem sfStack_tcScc_sub_flatten :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ (sccOrder lkSfTcEngine_fns).flatten := by
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with
    | nil => exact fun ha => nomatch ha
    | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem sfStack_tcScc_sub_budgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64BudgetMod.toModule.fns := fun f hf =>
  lkSfV2TcX64BudgetMod_fns_scc_eq ▸ sfStack_tcScc_sub_flatten f hf

private theorem sfStack_tcScc_sub_plainBudgetMod :
    ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns := fun f hf =>
  lkSfV2TcX64PlainBudgetMod_fns_scc_eq ▸ sfStack_tcScc_sub_flatten f hf

local macro "mlistSF" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem sfStack_all7_mem_sccMod {nm : Sym} (h : nm ∈ sfAll7TcNames) :
    nm ∈ lkSfTcEngineSccMod.fns.map Fn.name := by
  have hOf : ∀ f ∈ lkTcCoreRecFns, f.name ∈ lkSfTcEngineSccMod.fns.map Fn.name := fun f hf =>
    List.mem_map_of_mem (lkTcFullRecMod_fns_sub_l2 f (lkTcFullRecMod_mem_core hf))
  dsimp only [sfAll7TcNames] at h
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_whnf (by dsimp only [lkTcCoreRecFns]; mlistSF)
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_infer (by dsimp only [lkTcCoreRecFns]; mlistSF)
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_is_def_eq (by dsimp only [lkTcCoreRecFns]; mlistSF)
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_check (by dsimp only [lkTcCoreRecFns]; mlistSF)
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_ensure_sort_core (by dsimp only [lkTcCoreRecFns]; mlistSF)
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_ensure_sort (by dsimp only [lkTcCoreRecFns]; mlistSF)
  rcases List.mem_cons.mp h with rfl | h
  · exact hOf lk_tc_is_prop (by dsimp only [lkTcCoreRecFns]; mlistSF)
  exact nomatch h

private theorem sfStack_all7_mem_tcEngine {nm : Sym} (h : nm ∈ sfAll7TcNames) :
    nm ∈ lkSfTcEngine_fns.map Fn.name := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (sfStack_all7_mem_sccMod h)
  exact List.mem_map_of_mem (mem_of_mem_sccOrder_flatten (sfStack_tcScc_sub_flatten f hf))

private theorem sfStack_all7_mem_budgetMod {nm : Sym} (h : nm ∈ sfAll7TcNames) :
    nm ∈ lkSfV2TcX64BudgetMod.toModule.fns.map Fn.name := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (sfStack_all7_mem_sccMod h)
  exact List.mem_map_of_mem (sfStack_tcScc_sub_budgetMod f hf)

private theorem sfStack_all7_mem_plainBudgetMod {nm : Sym} (h : nm ∈ sfAll7TcNames) :
    nm ∈ lkSfV2TcX64PlainBudgetMod.toModule.fns.map Fn.name := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp (sfStack_all7_mem_sccMod h)
  exact List.mem_map_of_mem (sfStack_tcScc_sub_plainBudgetMod f hf)

private theorem sfStack_all7_disj_v2 :
    (∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2NbHelperMod.fns.map Fn.name) ∧
    (∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2AdPre_fns.map Fn.name) ∧
    (∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2AdPost_fns.map Fn.name) ∧
    (∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2SyncMod.fns.map Fn.name) ∧
    (∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2CbCoreMod.fns.map Fn.name) ∧
    (∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2AccelCbMod.fns.map Fn.name) := by
  have hnd := lkSfV2KissatAllX64_namesNodup
  dsimp only [lkSfV2FullMod] at hnd
  have hSplit : lkSfV2AdLayer_fns = lkSfV2AdPre_fns ++ lkSfV2AdPost_fns := by
    dsimp only [lkSfV2AdLayer_fns, lkSfV2AdPre_fns, lkSfV2AdPost_fns]
    simp only [List.append_assoc]
  rw [hSplit] at hnd
  simp only [List.map_append, List.append_assoc, List.nodup_append] at hnd
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨_, _, _⟩, _⟩, dTcRest⟩, _⟩, _⟩ := hnd
  have hNb : ∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2NbHelperMod.fns.map Fn.name := fun nm hm hIn =>
    dTcRest nm (sfStack_all7_mem_tcEngine hm) nm (List.mem_append_left _ hIn) rfl
  have hPre : ∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2AdPre_fns.map Fn.name := fun nm hm hIn =>
    dTcRest nm (sfStack_all7_mem_tcEngine hm) nm
      (List.mem_append_right _ (List.mem_append_left _ hIn)) rfl
  have hPost : ∀ nm ∈ sfAll7TcNames, nm ∉ lkSfV2AdPost_fns.map Fn.name := fun nm hm hIn =>
    dTcRest nm (sfStack_all7_mem_tcEngine hm) nm
      (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hIn))) rfl
  refine ⟨hNb, hPre, hPost, ?_, ?_, ?_⟩
  · intro nm hm hIn
    simp only [lkSfV2SyncMod, List.map_cons, List.map_nil, List.mem_singleton] at hIn
    have hnm : lk_sf_v2_sync_ctx_env.name = "lk_sf_v2_sync_ctx_env" := rfl
    rw [hnm] at hIn; rw [hIn] at hm; exact absurd hm (by decide)
  · intro nm hm hIn
    refine hPost nm hm ?_
    dsimp only [lkSfV2CbCoreMod, lkSfV2CbCore_fns, lkSfV2AdPost_fns] at hIn ⊢
    simp only [List.map_append, List.append_assoc, List.mem_append] at hIn ⊢
    rcases hIn with h1 | h2
    · exact Or.inr (Or.inl h1)
    · exact Or.inr (Or.inr (Or.inl h2))
  · intro nm hm hIn
    simp only [lkSfV2AccelCbMod, List.map_cons, List.map_nil, List.mem_singleton] at hIn
    have hnm : lk_sf_v2_accel_cb.name = "lk_sf_v2_accel_cb" := rfl
    rw [hnm] at hIn; rw [hIn] at hm; exact absurd hm (by decide)

private theorem sfStack_all7_lift_env {Frame : Type}
    {InBound bud env oc lkenv v okV tc invH rdCap ndCap fl}
    {Γ1 Γ2 : Env}
    (hLift : ∀ nm ∈ sfAll7TcNames, ∀ as bs xs m Q X,
      Γ1 nm as bs xs m Q (fun _ _ _ _ => False) → Γ2 nm as bs xs m Q X)
    (h : sfTcAll7StackCicIn (Frame := Frame) InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
      Γ1) :
    sfTcAll7StackCicIn (Frame := Frame) InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
      Γ2 := by
  rcases h with ⟨hW, hI, hD, hC, hES, hIP⟩
  refine ⟨fun hk hv hm hg hrd hnd hfp hSe hd hT =>
      hLift "lk_tc_whnf" (by decide) _ _ _ _ _ _ (hW hk hv hm hg hrd hnd hfp hSe hd hT),
    fun hk hv hm hg hrd hnd hfp hSe hd hlc hpre =>
      hLift "lk_tc_infer" (by decide) _ _ _ _ _ _ (hI hk hv hm hg hrd hnd hfp hSe hd hlc hpre),
    fun hk hv hm hg hrd hnd hfp hSt hSs ht hs hlt hls hct hcs htr hsr hpair =>
      hLift "lk_tc_is_def_eq" (by decide) _ _ _ _ _ _
        (hD hk hv hm hg hrd hnd hfp hSt hSs ht hs hlt hls hct hcs htr hsr hpair),
    fun hk hv hm hg hrd hnd hfp hSe hd hlp heq hlev =>
      hLift "lk_tc_check" (by decide) _ _ _ _ _ _ (hC hk hv hm hg hrd hnd hfp hSe hd hlp heq hlev),
    fun hk hv hm hg hrd hnd hfp hSe hSs hd hBw hx' heT =>
      let hPair := hES hk hv hm hg hrd hnd hfp hSe hSs hd hBw hx' heT
      ⟨hLift "lk_tc_ensure_sort_core" (by decide) _ _ _ _ _ _ hPair.1,
       hLift "lk_tc_ensure_sort" (by decide) _ _ _ _ _ _ hPair.2⟩,
    fun hk hv hm hg hrd hnd hfp hSe hd hlc hpre =>
      hLift "lk_tc_is_prop" (by decide) _ _ _ _ _ _
        (hIP hk hv hm hg hrd hnd hfp hSe hd hlc hpre)⟩

private theorem sfStack_lift_foldFnEnv {ro : RoState} {Ψ : CodeSpecEnv} {fns : List Fn}
    {Γ : Env} (hDisj : ∀ nm ∈ sfAll7TcNames, nm ∉ fns.map Fn.name)
    {nm : Sym} (hnm : nm ∈ sfAll7TcNames) {as bs xs m Q X}
    (h : Γ nm as bs xs m Q (fun _ _ _ _ => False)) :
    foldFnEnv ro Ψ Γ fns nm as bs xs m Q X := by
  rw [foldFnEnv_eq_of_not_mem (hDisj nm hnm)]
  exact h

public section

/-! ## 1. Exact `8 MiB` Real Compiled x86-64 Stack-Decoupled Budget Arithmetic -/

/-- Exact arithmetic characterization of the Pass-1 Plain `8 MiB` x86-64 TC cert
(`lkSfV2TcX64PlainBudgetApi`: `minFloor = 4_096`, `stepCost = 1_024`, `maxB = 3_670_016`) at
`.mdata` depth `M = 0` for arbitrary dynamic `fuel : Nat`:
`4096 + (sfTcNonRecDepth + kStackBudget 0 rdCap ndCap 6 0) * 1024 ≤ 3670016` iff
`26 * rdCap + 8 * ndCap ≤ 3562`. -/
theorem lkSfV2TcX64Plain_stackBudget_iff (rdCap ndCap : Nat) :
    4096 + (sfTcNonRecDepth + kStackBudget 0 rdCap ndCap 6 0) * 1024 ≤ 3670016 ↔
    26 * rdCap + 8 * ndCap ≤ 3562 := by
  unfold sfTcNonRecDepth kStackBudget; omega

/-- Exact arithmetic characterization of the Pass-2 Mode-V `8 MiB` x86-64 TC cert
(`lkSfV2TcX64BudgetApi`: `minFloor = 4_194_304`, `stepCost = 1_024`, `maxB = 7_864_320`) at
`.mdata` depth `M = 0` for arbitrary dynamic `fuel : Nat`:
`4194304 + (sfTcNonRecDepth + kStackBudget 0 rdCap ndCap 6 0) * 1024 ≤ 7864320` iff
`26 * rdCap + 8 * ndCap ≤ 3566`. -/
theorem lkSfV2TcX64_stackBudget_iff (rdCap ndCap : Nat) :
    4194304 + (sfTcNonRecDepth + kStackBudget 0 rdCap ndCap 6 0) * 1024 ≤ 7864320 ↔
    26 * rdCap + 8 * ndCap ≤ 3566 := by
  unfold sfTcNonRecDepth kStackBudget; omega

/-- Exact tight `8 MiB` stack-decoupled budget bounds on the REAL compiled x86-64 Pass-1 Plain TC
cert (`lkSfV2TcX64PlainBudgetApi`: `minFloor = 4_096`, `stepCost = 1_024`, `maxB = 3_670_016 ≤
8_388_608`): proves `(rdCap = 64, ndCap = 237)` (`3_667_968 B`), exact saturating `(rdCap = 137,
ndCap = 0)` (`3_670_016 B = maxB`), and `(rdCap = 128, ndCap = 29)` fit inside `maxB` (`≤ maxB`,
`0 B` slack for Plain) for ARBITRARY `fl : Nat`, proves strict tightness at `ndCap + 1` /
`rdCap + 1`, and proves old fuel-coupled `MR 123`/`MR 131` exceeds `maxB` at `fl = 137` and
exceeds `8 MiB` at `fl = 65536` and `fl = 2^64 - 1`. -/
theorem lkSfV2TcX64Plain_stackBudget_tight_8MiB :
    4096 + (sfTcNonRecDepth + kStackBudget 0 64 237 6 0) * 1024 = 3667968 ∧
    3667968 ≤ 3670016 ∧ 3670016 ≤ 8388608 ∧
    3670016 < 4096 + (sfTcNonRecDepth + kStackBudget 0 64 238 6 0) * 1024 ∧
    4096 + (sfTcNonRecDepth + kStackBudget 0 137 0 6 0) * 1024 = 3670016 ∧
    3670016 < 4096 + (sfTcNonRecDepth + kStackBudget 0 138 0 6 0) * 1024 ∧
    4096 + (sfTcNonRecDepth + kStackBudget 0 128 29 6 0) * 1024 = 3667968 ∧
    3670016 < 4096 + (sfTcNonRecDepth + kStackBudget 0 128 30 6 0) * 1024 ∧
    3670016 < 4096 + sfTcSoundBudgetC 0 * (137 + 1) * 1024 ∧
    8388608 < 4096 + sfTcSoundBudgetC 0 * (65536 + 1) * 1024 ∧
    8388608 < 4096 + sfTcSoundBudgetC 0 * ((2 ^ 64 - 1) + 1) * 1024 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  unfold sfTcSoundBudgetC; omega

/-- Exact tight `8 MiB` stack-decoupled budget bounds on the REAL compiled x86-64 Pass-2 Mode-V TC
cert (`lkSfV2TcX64BudgetApi`: `minFloor = 4_194_304`, `stepCost = 1_024`, `maxB = 7_864_320 ≤
8_388_608`): proves `(rdCap = 64, ndCap = 237)` (`7_858_176 B`), `(rdCap = 137, ndCap = 0)`
(`7_860_224 B`), and `(rdCap = 128, ndCap = 29)` fit strictly inside `maxB` for ARBITRARY
`fl : Nat`, proves strict tightness at `ndCap + 1` / `rdCap + 1`, and proves old fuel-coupled
`MR 123`/`MR 131` exceeds `maxB` at `fl = 137` and exceeds `8 MiB` at `fl = 65536` and
`fl = 2^64 - 1`. -/
theorem lkSfV2TcX64_stackBudget_tight_8MiB :
    4194304 + (sfTcNonRecDepth + kStackBudget 0 64 237 6 0) * 1024 = 7858176 ∧
    7858176 ≤ 7864320 ∧ 7864320 ≤ 8388608 ∧
    7864320 < 4194304 + (sfTcNonRecDepth + kStackBudget 0 64 238 6 0) * 1024 ∧
    4194304 + (sfTcNonRecDepth + kStackBudget 0 137 0 6 0) * 1024 = 7860224 ∧
    7864320 < 4194304 + (sfTcNonRecDepth + kStackBudget 0 138 0 6 0) * 1024 ∧
    4194304 + (sfTcNonRecDepth + kStackBudget 0 128 29 6 0) * 1024 = 7858176 ∧
    7864320 < 4194304 + (sfTcNonRecDepth + kStackBudget 0 128 30 6 0) * 1024 ∧
    7864320 < 4194304 + sfTcSoundBudgetC 0 * (137 + 1) * 1024 ∧
    8388608 < 4194304 + sfTcSoundBudgetC 0 * (65536 + 1) * 1024 ∧
    8388608 < 4194304 + sfTcSoundBudgetC 0 * ((2 ^ 64 - 1) + 1) * 1024 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, ?_⟩
  unfold sfTcSoundBudgetC; omega

/-- Pass-1 Plain `8 MiB` stack budget check for any `rdCap ≤ 64`, `ndCap ≤ 237` (`M = 0`). -/
theorem lkSfV2TcX64Plain_stackBudget_rd64_nd237 {rdCap ndCap : Nat}
    (hrd : rdCap ≤ 64) (hnd : ndCap ≤ 237) :
    4096 + (sfTcNonRecDepth + kStackBudget 0 rdCap ndCap 6 0) * 1024 ≤ 3670016 :=
  (lkSfV2TcX64Plain_stackBudget_iff rdCap ndCap).mpr (by omega)

/-- Pass-2 Mode-V `8 MiB` stack budget check for any `rdCap ≤ 64`, `ndCap ≤ 237` (`M = 0`). -/
theorem lkSfV2TcX64_stackBudget_rd64_nd237 {rdCap ndCap : Nat}
    (hrd : rdCap ≤ 64) (hnd : ndCap ≤ 237) :
    4194304 + (sfTcNonRecDepth + kStackBudget 0 rdCap ndCap 6 0) * 1024 ≤ 7864320 :=
  (lkSfV2TcX64_stackBudget_iff rdCap ndCap).mpr (by omega)

/-- Pass-1 Plain `8 MiB` stack budget check for any `rdCap ≤ 137` at `ndCap = 0` (`M = 0`). -/
theorem lkSfV2TcX64Plain_stackBudget_rd137_nd0 {rdCap : Nat} (hrd : rdCap ≤ 137) :
    4096 + (sfTcNonRecDepth + kStackBudget 0 rdCap 0 6 0) * 1024 ≤ 3670016 :=
  (lkSfV2TcX64Plain_stackBudget_iff rdCap 0).mpr (by omega)

/-- Pass-2 Mode-V `8 MiB` stack budget check for any `rdCap ≤ 137` at `ndCap = 0` (`M = 0`). -/
theorem lkSfV2TcX64_stackBudget_rd137_nd0 {rdCap : Nat} (hrd : rdCap ≤ 137) :
    4194304 + (sfTcNonRecDepth + kStackBudget 0 rdCap 0 6 0) * 1024 ≤ 7864320 :=
  (lkSfV2TcX64_stackBudget_iff rdCap 0).mpr (by omega)

/-! ## 2. Direct `MR 149` Instantiation on Both Real Compiled `8 MiB` x86-64 TC Certs -/

/-- Real compiled `8 MiB` x86-64 Pass-2 Mode-V Layer-2 environment (`sfCanonΓ2` on
`lkSfV2TcX64PlainSccCert` + `lkSfV2TcX64SccCert`). -/
@[expose] def lkSfV2X64StackΓ2 (ro : RoState) : Env :=
  sfCanonΓ2 lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) true ro

/-- Real compiled `8 MiB` x86-64 Pass-2 Mode-V NativeBin environment (`sfCanonΓWithNb` for any
`bins : List VerifiedNativeBin`, e.g. `[bvSolveVerifiedBin]` or `multi6VerifiedBins`). -/
@[expose] def lkSfV2X64StackΓWithNb (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) bins ro

/-- Real compiled `8 MiB` x86-64 Pass-2 Mode-V indirect `lk_sf_ad_*` callback table
(`sf3bAdCodeWithNb` for any `bins : List VerifiedNativeBin`). -/
@[expose] def lkSfV2X64StackAdCodeWithNb (bins : List VerifiedNativeBin) (ro : RoState) :
    CodeSpecEnv :=
  sf3bAdCodeWithNb lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) bins ro

/-- Real compiled `8 MiB` x86-64 Pass-2 Mode-V Layer-1b `CodeSpecEnv` (`sfCanonΨ1b`). -/
@[expose] def lkSfV2X64StackΨ1b (ro : RoState) : CodeSpecEnv :=
  sfCanonΨ1b lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) true ro

/-- Real compiled `8 MiB` x86-64 Pass-1 Plain Layer-2 environment (`sfCanonΓ2` on
`lkSfV2TcX64PlainSccCert`). -/
@[expose] def lkSfV2X64PlainStackΓ2 (ro : RoState) : Env :=
  sfCanonΓ2 lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64PlainBudgetMod.toModule
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) true ro

/-- Real compiled `8 MiB` x86-64 Pass-1 Plain NativeBin environment (`sfCanonΓWithNb` on
`lkSfV2TcX64PlainSccCert` for any `bins : List VerifiedNativeBin`). -/
@[expose] def lkSfV2X64PlainStackΓWithNb (bins : List VerifiedNativeBin) (ro : RoState) : Env :=
  sfCanonΓWithNb lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    lkSfV2TcX64PlainBudgetMod.toModule (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) bins ro

/-- Real compiled `8 MiB` x86-64 Pass-1 Plain indirect `lk_sf_ad_*` callback table
(`sf3bAdCodeWithNb` on `lkSfV2TcX64PlainSccCert`). -/
@[expose] def lkSfV2X64PlainStackAdCodeWithNb (bins : List VerifiedNativeBin) (ro : RoState) :
    CodeSpecEnv :=
  sf3bAdCodeWithNb lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
    lkSfV2TcX64PlainBudgetMod.toModule (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
    (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) bins ro

/-- **Mode-V Real Compiled `8 MiB` x86-64 All-`7/7` `lk_tc_*` Stack-Decoupled Arbitrary-Fuel CIC
Soundness (`MR 149` → `MR 131`):** directly instantiates
`lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb` on `lkSfV2TcX64BudgetApi` (`minFloor =
4_194_304`, `stepCost = 1_024`, `maxB = 7_864_320`) for ANY `bins : List VerifiedNativeBin` and
EVERY `fl : Nat`, preserving `sfTcStackExt` (`sfTcGuardMem` framing, `.mdata` bound `M`,
vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`) and runtime guards
(`maxRd.toNat - rd.toNat ≤ rdCap`, `sfTcNatDepthRem nd ≤ ndCap`) 1:1! -/
theorem lkSfV2X64_stackFuel_all7_compiled
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ))) :
    ∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64StackΓ2 ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64StackΓWithNb bins ro) :=
  lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    sfStack_tcScc_sub_budgetMod bins ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe rdCap ndCap hmd hB
    hmE hs hdI hdE

/-- **Mode-V Exact `8 MiB` Tight Cap `(M = 0, rdCap = 64, ndCap = 237)` All-`7/7` `lk_tc_*` for
BOTH `[bvSolveVerifiedBin]` AND `6`-solver `multi6VerifiedBins` (`∀ fl : Nat`, plus explicit
`fl = 65536` and `fl = 2^64 - 1`):** explicitly preserves `sfTcStackExt` (`noEta` / `ndCap ≤ 237`).
-/
theorem lkSfV2X64_stackFuel_all7_rd64_nd237_bv_and_multi6
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH mdOf}
    (ro : RoState) {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro)) (hmd : ∀ e, mdOf e ≤ 0)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ))) :
    (∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 fl
        (lkSfV2X64StackΓ2 ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 fl
        (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 fl
        (lkSfV2X64StackΓWithNb multi6VerifiedBins ro)) ∧
    (sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 65536
        (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 (2 ^ 64 - 1)
        (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 65536
        (lkSfV2X64StackΓWithNb multi6VerifiedBins ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 (2 ^ 64 - 1)
        (lkSfV2X64StackΓWithNb multi6VerifiedBins ro)) := by
  have hB := lkSfV2TcX64_stackBudget_rd64_nd237 (Nat.le_refl 64) (Nat.le_refl 237)
  have hBv := lkSfV2X64_stackFuel_all7_compiled [bvSolveVerifiedBin] ro hΨM hΨLe 64 237 hmd hB
    hmE hs hdI hdE
  have hM6 := lkSfV2X64_stackFuel_all7_compiled multi6VerifiedBins ro hΨM hΨLe 64 237 hmd hB
    hmE hs hdI hdE
  exact ⟨fun fl => ⟨(hBv fl).1, (hBv fl).2, (hM6 fl).2⟩,
    ⟨(hBv 65536).2, (hBv (2 ^ 64 - 1)).2, (hM6 65536).2, (hM6 (2 ^ 64 - 1)).2⟩⟩

/-- **Mode-V Exact `8 MiB` Max-Recursion Cap `(M = 0, rdCap = 137, ndCap = 0)` All-`7/7` `lk_tc_*`
at `fl = 65536` AND `fl = 2^64 - 1` for BOTH `[bvSolveVerifiedBin]` and `multi6VerifiedBins`!** -/
theorem lkSfV2X64_stackFuel_all7_rd137_nd0_fl65536_and_u64Max
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH mdOf}
    (ro : RoState) {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro)) (hmd : ∀ e, mdOf e ≤ 0)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ))) :
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 65536
      (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] ro) ∧
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 (2 ^ 64 - 1)
      (lkSfV2X64StackΓWithNb [bvSolveVerifiedBin] ro) ∧
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 65536
      (lkSfV2X64StackΓWithNb multi6VerifiedBins ro) ∧
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 (2 ^ 64 - 1)
      (lkSfV2X64StackΓWithNb multi6VerifiedBins ro) := by
  have hB := lkSfV2TcX64_stackBudget_rd137_nd0 (Nat.le_refl 137)
  have hBv := lkSfV2X64_stackFuel_all7_compiled [bvSolveVerifiedBin] ro hΨM hΨLe 137 0 hmd hB
    hmE hs hdI hdE
  have hM6 := lkSfV2X64_stackFuel_all7_compiled multi6VerifiedBins ro hΨM hΨLe 137 0 hmd hB
    hmE hs hdI hdE
  exact ⟨(hBv 65536).2, (hBv (2 ^ 64 - 1)).2, (hM6 65536).2, (hM6 (2 ^ 64 - 1)).2⟩

/-- **Mode-V Real Compiled `8 MiB` x86-64 All-`4/4` `lk_sf_ad_*` Adapters + All-`7/7` `lk_tc_*`
CIC Soundness (`MR 149` → `MR 131`):** directly instantiates
`sfStackFuel_all4_ad_cic_sound_in_withNb` on `lkSfV2TcX64BudgetApi` for arbitrary `fl : Nat` and
any `bins : List VerifiedNativeBin`, preserving `sfTcStackExt` / `noEta` / `ndCap` 1:1! -/
theorem lkSfV2X64_stackFuel_all4_ad_cic_sound_withNb
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro))
    (rdCap ndCap fl : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) K
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl Γs ∧
    sfAd4SpecsAt (lkSfV2X64StackΓWithNb bins ro) (lkSfV2X64StackAdCodeWithNb bins ro)
      pChk pES pIP pDE (Γs "lk_tc_check" [i64, i64, i64] [i64])
      (Γs "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γs "lk_tc_is_prop" [i64, i64] [i32]) (Γs "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfStackFuel_all4_ad_cic_sound_in_withNb lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    sfStack_tcScc_sub_budgetMod bins ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe rdCap ndCap fl hmd hB
    hmE hs hdI hdE hAd

/-- **Mode-V Direct All-`4/4` `lk_sf_ad_*` Adapter Specs in `lkSfV2X64StackΓWithNb` &
`lkSfV2X64StackAdCodeWithNb` (for ANY `fl : Nat`, including `65536` and `2^64 - 1`, and ANY
`bins` such as `[bvSolveVerifiedBin]` or `multi6VerifiedBins`)** without requiring caller-supplied
`TcLowerCicInvH` (lifts `sfStackFuel_all4_ad_in_sf3bAdCode` directly into `sfCanonΓWithNb`). -/
theorem lkSfV2X64_stackFuel_all4_ad_in_withNb (bins : List VerifiedNativeBin) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro))
    (tc : BitVec 64) (M rdCap ndCap fl : Nat) (mdOf : BitVec 64 → Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320)
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) K
    sfAd4SpecsAt (lkSfV2X64StackΓWithNb bins ro) (lkSfV2X64StackAdCodeWithNb bins ro)
      pChk pES pIP pDE (Γs "lk_tc_check" [i64, i64, i64] [i64])
      (Γs "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γs "lk_tc_is_prop" [i64, i64] [i32]) (Γs "lk_tc_is_def_eq" [i64, i64, i64] [i32]) := by
  have h3b := sfStackFuel_all4_ad_in_sf3bAdCode lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    sfStack_tcScc_sub_budgetMod true ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe tc M rdCap ndCap fl
    mdOf hmd hB hAd
  have hLiftΓ : Env.le
      (sfCanonΓ3bPre lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule lkSfV2TcX64BudgetMod.toModule
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) (fun Γ₀ => lkSfV2TcX64SccCert.sem Γ₀) true ro)
      (lkSfV2X64StackΓWithNb bins ro) := fun g a b x m P E h =>
    sfCanonΓ_le_withNb lkSfV2X64CanonDeps bins ro g a b x m P E
      (sfCanonΓ_of_L3bPre lkSfV2X64CanonDeps true ro g a b x m P E h)
  have hLiftΨ := sf3bAdCode_le_sf3bAdCodeWithNb lkSfV2X64CanonDeps bins ro
  exact ⟨⟨fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.1 _ _ _ _ hs),
      fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.1 _ _ _ _ hs),
      fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.2.1 _ _ _ _ hs),
      fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.2.2 _ _ _ _ hs)⟩,
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.2.2 _ _ _ _ hs)⟩

/-- **Pass-1 Plain Real Compiled `8 MiB` x86-64 All-`7/7` `lk_tc_*` Stack-Decoupled Arbitrary-Fuel
CIC Soundness (`MR 149` → `MR 131`):** directly instantiates
`lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb` on `lkSfV2TcX64PlainBudgetApi` (`minFloor =
4_096`, `stepCost = 1_024`, `maxB = 3_670_016`) for ANY `bins : List VerifiedNativeBin` and EVERY
`fl : Nat`, preserving `sfTcStackExt` / `noEta` / `ndCap` 1:1! -/
theorem lkSfV2X64Plain_stackFuel_all7_compiled
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4096 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 3670016)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ))) :
    ∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64PlainStackΓ2 ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64PlainStackΓWithNb bins ro) :=
  lkTcStackFuel_compiled_all7_sfCanonΓ2_and_withNb lkSfV2X64PlainCanonDeps
    lkSfV2TcX64PlainBudgetApi sfStack_tcScc_sub_plainBudgetMod bins ro
    (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE

/-- **Pass-1 Plain Exact `8 MiB` Tight Caps `(64, 237)` & Saturating `(137, 0)` All-`7/7` `lk_tc_*`
at `fl = 65536` AND `fl = 2^64 - 1` for BOTH `[bvSolveVerifiedBin]` and `multi6VerifiedBins`!** -/
theorem lkSfV2X64Plain_stackFuel_all7_tight_fl65536_and_u64Max
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH mdOf}
    (ro : RoState) {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro)) (hmd : ∀ e, mdOf e ≤ 0)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH 0
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc 0 mdOf (sfTcCompiledExtEnv Ψ))) :
    (sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 65536
        (lkSfV2X64PlainStackΓWithNb [bvSolveVerifiedBin] ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 (2 ^ 64 - 1)
        (lkSfV2X64PlainStackΓWithNb [bvSolveVerifiedBin] ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 65536
        (lkSfV2X64PlainStackΓWithNb multi6VerifiedBins ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 64 237 (2 ^ 64 - 1)
        (lkSfV2X64PlainStackΓWithNb multi6VerifiedBins ro)) ∧
    (sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 65536
        (lkSfV2X64PlainStackΓWithNb [bvSolveVerifiedBin] ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 (2 ^ 64 - 1)
        (lkSfV2X64PlainStackΓWithNb [bvSolveVerifiedBin] ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 65536
        (lkSfV2X64PlainStackΓWithNb multi6VerifiedBins ro) ∧
     sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH 137 0 (2 ^ 64 - 1)
        (lkSfV2X64PlainStackΓWithNb multi6VerifiedBins ro)) := by
  have hB1 := lkSfV2TcX64Plain_stackBudget_rd64_nd237 (Nat.le_refl 64) (Nat.le_refl 237)
  have hB2 := lkSfV2TcX64Plain_stackBudget_rd137_nd0 (Nat.le_refl 137)
  have h1Bv := lkSfV2X64Plain_stackFuel_all7_compiled [bvSolveVerifiedBin] ro hΨM hΨLe 64 237
    hmd hB1 hmE hs hdI hdE
  have h1M6 := lkSfV2X64Plain_stackFuel_all7_compiled multi6VerifiedBins ro hΨM hΨLe 64 237
    hmd hB1 hmE hs hdI hdE
  have h2Bv := lkSfV2X64Plain_stackFuel_all7_compiled [bvSolveVerifiedBin] ro hΨM hΨLe 137 0
    hmd hB2 hmE hs hdI hdE
  have h2M6 := lkSfV2X64Plain_stackFuel_all7_compiled multi6VerifiedBins ro hΨM hΨLe 137 0
    hmd hB2 hmE hs hdI hdE
  exact ⟨⟨(h1Bv 65536).2, (h1Bv (2 ^ 64 - 1)).2, (h1M6 65536).2, (h1M6 (2 ^ 64 - 1)).2⟩,
    ⟨(h2Bv 65536).2, (h2Bv (2 ^ 64 - 1)).2, (h2M6 65536).2, (h2M6 (2 ^ 64 - 1)).2⟩⟩

/-- **Pass-1 Plain Real Compiled `8 MiB` x86-64 All-`4/4` `lk_sf_ad_*` Adapters + All-`7/7`
`lk_tc_*` CIC Soundness (`MR 149` → `MR 131`):** directly instantiates
`sfStackFuel_all4_ad_cic_sound_in_withNb` on `lkSfV2TcX64PlainBudgetApi` (`maxB = 3_670_016`)
for arbitrary `fl : Nat` and any `bins : List VerifiedNativeBin`! -/
theorem lkSfV2X64Plain_stackFuel_all4_ad_cic_sound_withNb
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (bins : List VerifiedNativeBin) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro))
    (rdCap ndCap fl : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4096 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 3670016)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) K
    sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl Γs ∧
    sfAd4SpecsAt (lkSfV2X64PlainStackΓWithNb bins ro) (lkSfV2X64PlainStackAdCodeWithNb bins ro)
      pChk pES pIP pDE (Γs "lk_tc_check" [i64, i64, i64] [i64])
      (Γs "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γs "lk_tc_is_prop" [i64, i64] [i32]) (Γs "lk_tc_is_def_eq" [i64, i64, i64] [i32]) :=
  sfStackFuel_all4_ad_cic_sound_in_withNb lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    sfStack_tcScc_sub_plainBudgetMod bins ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe rdCap ndCap fl
    hmd hB hmE hs hdI hdE hAd

/-- **Pass-1 Plain Direct All-`4/4` `lk_sf_ad_*` Adapter Specs in `lkSfV2X64PlainStackΓWithNb` &
`lkSfV2X64PlainStackAdCodeWithNb` (for ANY `fl : Nat`, including `65536` and `2^64 - 1`, and ANY
`bins`)** without requiring caller-supplied `TcLowerCicInvH`. -/
theorem lkSfV2X64Plain_stackFuel_all4_ad_in_withNb (bins : List VerifiedNativeBin) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64StackΨ1b ro))
    (tc : BitVec 64) (M rdCap ndCap fl : Nat) (mdOf : BitVec 64 → Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4096 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 3670016)
    {pChk pES pIP pDE pAI : BitVec 64} (hAd : SfAdOpsRoMatch ro pChk pES pIP pDE pAI) :
    let K := kBudget M fl 6 0 + 1
    let Γs := sfStackBelowSpec tc rdCap ndCap M mdOf (sfTcCompiledExtEnv Ψ) K
    sfAd4SpecsAt (lkSfV2X64PlainStackΓWithNb bins ro) (lkSfV2X64PlainStackAdCodeWithNb bins ro)
      pChk pES pIP pDE (Γs "lk_tc_check" [i64, i64, i64] [i64])
      (Γs "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γs "lk_tc_is_prop" [i64, i64] [i32]) (Γs "lk_tc_is_def_eq" [i64, i64, i64] [i32]) := by
  have h3b := sfStackFuel_all4_ad_in_sf3bAdCode lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    sfStack_tcScc_sub_plainBudgetMod true ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe tc M rdCap ndCap
    fl mdOf hmd hB hAd
  have hLiftΓ : Env.le
      (sfCanonΓ3bPre lkSfRtLiveMod lkSfV2TcX64PlainBudgetMod.toModule
        lkSfV2TcX64PlainBudgetMod.toModule (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀)
        (fun Γ₀ => lkSfV2TcX64PlainSccCert.sem Γ₀) true ro)
      (lkSfV2X64PlainStackΓWithNb bins ro) := fun g a b x m P E h =>
    sfCanonΓ_le_withNb lkSfV2X64PlainCanonDeps bins ro g a b x m P E
      (sfCanonΓ_of_L3bPre lkSfV2X64PlainCanonDeps true ro g a b x m P E h)
  have hLiftΨ := sf3bAdCode_le_sf3bAdCodeWithNb lkSfV2X64PlainCanonDeps bins ro
  exact ⟨⟨fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.1 _ _ _ _ hs),
      fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.1 _ _ _ _ hs),
      fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.2.1 _ _ _ _ hs),
      fun _ _ _ _ hs => hLiftΓ _ _ _ _ _ _ _ (h3b.1.2.2.2 _ _ _ _ hs)⟩,
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.2.1 _ _ _ _ hs),
    fun _ _ _ _ hs => hLiftΨ _ _ _ _ _ _ _ (h3b.2.2.2.2 _ _ _ _ hs)⟩

/-! ## 3. Live V2 Kissat x86-64 Envs & `Amd64.Native.byteSemRoRel8M` Realization -/

/-- **Live V2 Pass-2 `lkSfV2X64CanonΓ2` All-`7/7` `lk_tc_*` Stack-Decoupled Arbitrary-Fuel CIC
Soundness:** lifts `lkTcStackFuel_all7_semL2` directly into `lkSfV2X64CanonΓ2 Ψexec ro` (with
LIVE `Ψ ≤ lkSfV2X64CanonΨ1b Ψexec ro`) for EVERY `fl : Nat` under `4_194_304 + (sfTcNonRecDepth +
kStackBudget M rdCap ndCap 6 0) * 1_024 ≤ 7_864_320`, preserving `sfTcStackExt` / `noEta` /
`ndCap` 1:1! -/
theorem lkSfV2X64_stackFuel_all7_in_v2CanonΓ2
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (Ψexec : CodeSpecEnv) (ro : RoState)
    {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2X64CanonΨ1b Ψexec ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ))) :
    ∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64CanonΓ2 Ψexec ro) := by
  have hBsplit : 4194304 + sfTcNonRecDepth * 1024 +
      kStackBudget M rdCap ndCap 6 0 * 1024 ≤ 7864320 := by
    rw [Nat.add_mul, ← Nat.add_assoc] at hB; exact hB
  have hCore := sfV2TcCompiledLiftCore lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    sfStack_tcScc_sub_budgetMod (lkSfV2X64CanonΨ1b Ψexec ro) ro
    (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfV2CanonΓ1bOf lkSfRtLiveMod (lkSfV2X64CanonΨ1b Ψexec ro) ro)
        (4194304 + sfTcNonRecDepth * 1024) lkSfV2TcX64SccCert.chunks
        ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) :=
    fun ex hex xs m Q he =>
      (hCore.2.1 (Nat.le_trans (Nat.le_add_right _ _) hBsplit)).2 ex hex xs m Q _ _ he
  have hSem := lkTcStackFuel_all7_semL2 lkSfV2TcX64BudgetApi (Nat.le_add_right 4194304 _) hmd
    hExt hBsplit hmE hs hdI hdE
  intro fl
  refine sfStack_all7_lift_env (fun nm hnm as bs xs m Q X h => ?_) (hSem fl)
  unfold lkSfV2X64CanonΓ2 sfV2CanonΓ2 sfV2CanonΓ2Of extendSemEnv
  rw [ite_eq_left (sfStack_all7_mem_budgetMod hnm)]
  exact h

/-- **Live `1,345`-fn `lkSfV2KissatX64Img` Pass-2 Environments (`lkSfV2X64CanonΓPre` &
`lkSfV2X64CanonΓ`) All-`7/7` `lk_tc_*` Stack-Decoupled Arbitrary-Fuel CIC Soundness:** lifts
`lkTcStackFuel_all7_semL2` directly into the EXACT `lkSfV2X64CanonΓPre ro` and `lkSfV2X64CanonΓ ro`
realized on `lkSfV2KissatX64Img` via `Amd64.Native.byteSemRoRel8M` (for EVERY `fl : Nat`,
including `65536` and `2^64 - 1`, preserving `sfTcStackExt` / `noEta` / `ndCap` 1:1)! -/
theorem lkSfV2X64_stackFuel_all7_in_kissatCanonΓ
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (ro : RoState) {Ψ : CodeSpecEnv} (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hΨLe : CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro))
    (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ))) :
    ∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64CanonΓPre ro) ∧
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64CanonΓ ro) := by
  have hBsplit : 4194304 + sfTcNonRecDepth * 1024 +
      kStackBudget M rdCap ndCap 6 0 * 1024 ≤ 7864320 := by
    rw [Nat.add_mul, ← Nat.add_assoc] at hB; exact hB
  let Ψ1b := lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro
  have hCore := sfV2TcCompiledLiftCore lkSfV2X64CanonDeps lkSfV2TcX64BudgetApi
    sfStack_tcScc_sub_budgetMod Ψ1b ro (fun _ _ _ _ _ _ _ h => h) hΨM hΨLe
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      sfTcCompiledExtEnv Ψ ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semChunksTablesAt 7864320 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfV2CanonΓ1bOf lkSfRtLiveMod Ψ1b ro)
        (4194304 + sfTcNonRecDepth * 1024) lkSfV2TcX64SccCert.chunks
        ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) :=
    fun ex hex xs m Q he =>
      (hCore.2.1 (Nat.le_trans (Nat.le_add_right _ _) hBsplit)).2 ex hex xs m Q _ _ he
  have hSem := lkTcStackFuel_all7_semL2 lkSfV2TcX64BudgetApi (Nat.le_add_right 4194304 _) hmd
    hExt hBsplit hmE hs hdI hdE
  obtain ⟨hNotNb, hNotPre, hNotPost, _, _, _⟩ := sfStack_all7_disj_v2
  intro fl
  have hPre : sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
      (lkSfV2X64CanonΓPre ro) := by
    refine sfStack_all7_lift_env (fun nm hnm as bs xs m Q X h => ?_) (hSem fl)
    unfold lkSfV2X64CanonΓPre
    refine sfStack_lift_foldFnEnv hNotPre hnm (sfStack_lift_foldFnEnv hNotNb hnm ?_)
    unfold extendSemEnv
    rw [ite_eq_left (sfStack_all7_mem_budgetMod hnm)]
    unfold sfV2CanonΓ1bOf at h
    exact h
  refine ⟨hPre, sfStack_all7_lift_env (fun nm hnm as bs xs m Q X h => ?_) hPre⟩
  unfold lkSfV2X64CanonΓ
  exact sfStack_lift_foldFnEnv hNotPost hnm h

/-- **Live `1,345`-fn `lkSfV2KissatX64Img` Pass-1 Plain Environment (`lkSfV2X64CanonΓPlain`)
All-`7/7` `lk_tc_*` Stack-Decoupled Arbitrary-Fuel CIC Soundness:** lifts
`lkTcStackFuel_all7_semL2` directly on `lkSfV2TcX64PlainBudgetApi` (`minFloor = 4_096`,
`maxB = 3_670_016`) into `lkSfV2X64CanonΓPlain ro` for EVERY `fl : Nat`! -/
theorem lkSfV2X64_stackFuel_all7_in_kissatCanonΓPlain
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
    (ro : RoState) (rdCap ndCap : Nat) (hmd : ∀ e, mdOf e ≤ M)
    (hB : 4096 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 3670016)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv sfBotCodeSpec)))
    (hdI : TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv sfBotCodeSpec)))
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
      (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv sfBotCodeSpec))) :
    ∀ fl : Nat,
      sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
        (lkSfV2X64CanonΓPlain ro) := by
  have hBsplit : 4096 + sfTcNonRecDepth * 1024 +
      kStackBudget M rdCap ndCap 6 0 * 1024 ≤ 3670016 := by
    rw [Nat.add_mul, ← Nat.add_assoc] at hB; exact hB
  have hΨM : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hCore := sfV2TcCompiledLiftCore lkSfV2X64PlainCanonDeps lkSfV2TcX64PlainBudgetApi
    sfStack_tcScc_sub_plainBudgetMod sfBotCodeSpec ro (fun _ _ _ _ _ _ _ h => h) hΨM
    (fun _ _ _ _ _ _ _ h => h)
  have hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q,
      sfTcCompiledExtEnv sfBotCodeSpec ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) →
      semChunksTablesAt 3670016 (lkSfTcEngineSccMod.externs.map Extern.sig)
        (sfV2CanonΓ1bOf lkSfRtLiveMod sfBotCodeSpec ro)
        (4096 + sfTcNonRecDepth * 1024) lkSfV2TcX64PlainSccCert.chunks
        ex.name ex.as ex.rs xs m Q (fun _ _ _ _ => False) :=
    fun ex hex xs m Q he =>
      (hCore.2.1 (Nat.le_trans (Nat.le_add_right _ _) hBsplit)).2 ex hex xs m Q _ _ he
  have hSem := lkTcStackFuel_all7_semL2 lkSfV2TcX64PlainBudgetApi (Nat.le_add_right 4096 _) hmd
    hExt hBsplit hmE hs hdI hdE
  obtain ⟨hNotNb, _, _, hNotSync, hNotCb, hNotAcc⟩ := sfStack_all7_disj_v2
  intro fl
  refine sfStack_all7_lift_env (fun nm hnm as bs xs m Q X h => ?_) (hSem fl)
  unfold lkSfV2X64CanonΓPlain
  refine sfStack_lift_foldFnEnv hNotAcc hnm
    (sfStack_lift_foldFnEnv hNotCb hnm
      (sfStack_lift_foldFnEnv hNotSync hnm
        (sfStack_lift_foldFnEnv hNotNb hnm ?_)))
  unfold sfCanonΓ2Plain sfCanonΓ1bPlain extendSemEnv
  rw [ite_eq_left (sfStack_all7_mem_plainBudgetMod hnm)]
  unfold sfV2CanonΓ1bOf at h
  exact h

/-- **Real `1,345`-fn `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Stack-Decoupled
Arbitrary-Fuel Capstone Lift (`nativeArenaDom`):** wraps
`lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M` + `lkSfV2KissatX64_v2Std3_returns_sound` and equips
the body WP directly with ALL `7/7` stack-decoupled arbitrary-fuel `lk_tc_*` CIC soundness specs
in `lkSfV2X64CanonΓ ro` (`∀ fl : Nat`, including `65536` and `2^64 - 1`, at exact tight `8 MiB`
cap `(M = 0, rdCap = 64, ndCap = 237)` and any `(M, rdCap, ndCap)` within `7_864_320 B`),
preserving `sfTcStackExt` (`sfTcGuardMem`, `.mdata` bound `M`, vector-buffer disjointness, `noEta`
/ `lk_induct_val_has_eta = 0#32`) and `ndCap` preconditions 1:1! -/
theorem lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M
    {slabLen maxBytes : Nat} {Q : NativePost} (hmax : maxBytes ≤ maxNativeArenaBytes)
    (hbodySpec : ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
      LkSfV2CodeAddrsNonNull ro →
      (∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
        {Ψ : CodeSpecEnv},
        (∀ p as bs, SpecMono (Ψ p as bs)) →
        CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
        ∀ rdCap ndCap, (∀ e, mdOf e ≤ M) →
        4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320 →
        TcCastMeta InBound bud env oc lkenv →
        TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
          (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
        TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
          (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
        TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
          (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
        ∀ fl : Nat,
          sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
            (lkSfV2X64CanonΓ ro)) →
      ∀ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro,
        ro.addr "lk_sf_native_bin_table" = some tblPtr →
        ro.addr "lk_sf_native_bin_count" = some cntPtr →
        ro.codeAddr "bv_solve_bytes_buf" = some fnPtr →
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr →
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr →
        mv_kissat.length = 2018 →
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem →
        ∀ ins, nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true →
          ∀ inBufs scrBufs,
            ArenaMatchesInputs inBufs ins →
            ArenaMatchesScratch scrBufs (v2Std3Abi slabLen).scratch →
            ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
            ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
              lkSfV2X64CanonΓ ro "lk_sf_v2_check_single_file_std3"
                (nativeSig (v2Std3Abi slabLen).args.toList) [i64]
                (nativeArgs inBufs scrBufs (v2Std3Abi slabLen).args.toList) m
                (fun rets m' => ∃ outs : NativeOutputs,
                  ArenaReadsOuts m' scrBufs (v2Std3Abi slabLen).outs outs ∧ Q ins ⟨rets.1, outs⟩)
                (fun _ _ _ _ => False)) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M
      (nativeArenaDom (v2Std3Abi slabLen) maxBytes)
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
    (∀ ins obs, nativeArenaDom (v2Std3Abi slabLen) maxBytes ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) := by
  have hwp : v2Std3ExtractedWpSpec slabLen (nativeArenaDom (v2Std3Abi slabLen) maxBytes) Q :=
    fun ro hconf hAddrs =>
      hbodySpec ro hconf hAddrs
        (fun hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE fl =>
          (lkSfV2X64_stackFuel_all7_in_kissatCanonΓ ro hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE
            fl).2)
  have hspec := lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M hmax hwp
  exact ⟨hspec, fun _ _ hdom hret => RoCodeImage.post_of_returns hspec hdom hret⟩

/-- **Custom-Domain `lkSfV2KissatX64Img` `Amd64.Native.byteSemRoRel8M` Stack-Decoupled
Arbitrary-Fuel Capstone Lift (`dom` + `Returns → Q`)** matching
`lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom`! -/
theorem lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M_dom
    {slabLen : Nat} {dom : NativeDom} {Q : NativePost}
    (hdomArena : ∀ ins, dom ins = true →
      nativeArenaDom (v2Std3Abi slabLen) maxNativeArenaBytes ins = true)
    (hbodySpec : ∀ (ro : RoState), RoConformsAt lkSfV2KissatMod ro →
      LkSfV2CodeAddrsNonNull ro →
      (∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
        {Ψ : CodeSpecEnv},
        (∀ p as bs, SpecMono (Ψ p as bs)) →
        CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
        ∀ rdCap ndCap, (∀ e, mdOf e ≤ M) →
        4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320 →
        TcCastMeta InBound bud env oc lkenv →
        TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
          (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
        TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
          (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
        TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
          (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
        ∀ fl : Nat,
          sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
            (lkSfV2X64CanonΓ ro)) →
      ∀ tblPtr cntPtr fnPtr mvPtr mvLenPtr Rro,
        ro.addr "lk_sf_native_bin_table" = some tblPtr →
        ro.addr "lk_sf_native_bin_count" = some cntPtr →
        ro.codeAddr "bv_solve_bytes_buf" = some fnPtr →
        ro.addr "lk_sf_v2_builtin_mv_bytes" = some mvPtr →
        ro.addr "lk_sf_v2_builtin_mv_len_val" = some mvLenPtr →
        mv_kissat.length = 2018 →
        ((SfNativeBinTableMem ro [bvSolveVerifiedBin] tblPtr ⋆ cell64 cntPtr 1#64) ⋆
         (bytes mvPtr mv_kissat ⋆ cell64 mvLenPtr 2018#64) ⋆ Rro) ro.mem →
        ∀ ins, dom ins = true →
          ∀ inBufs scrBufs,
            ArenaMatchesInputs inBufs ins →
            ArenaMatchesScratch scrBufs (v2Std3Abi slabLen).scratch →
            ArenaNoWrap inBufs → ArenaNoWrap scrBufs →
            ∀ m, (arenaMem inBufs ⋆ arenaMem scrBufs) m → ro.mem.inter m = ∅ →
              lkSfV2X64CanonΓ ro "lk_sf_v2_check_single_file_std3"
                (nativeSig (v2Std3Abi slabLen).args.toList) [i64]
                (nativeArgs inBufs scrBufs (v2Std3Abi slabLen).args.toList) m
                (fun rets m' => ∃ outs : NativeOutputs,
                  ArenaReadsOuts m' scrBufs (v2Std3Abi slabLen).outs outs ∧ Q ins ⟨rets.1, outs⟩)
                (fun _ _ _ _ => False)) :
    lkSfV2KissatX64Img.Spec Amd64.Native.byteSemRoRel8M dom
      "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) Q ∧
    (∀ ins obs, dom ins = true →
      lkSfV2KissatX64Img.Returns Amd64.Native.byteSemRoRel8M
        "lk_sf_v2_check_single_file_std3" (v2Std3Abi slabLen) ins obs → Q ins obs) :=
  lkSfV2KissatX64_v2Std3_spec_byteSemRoRel8M_dom hdomArena fun ro hconf hAddrs =>
    hbodySpec ro hconf hAddrs
      (fun hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE fl =>
        (lkSfV2X64_stackFuel_all7_in_kissatCanonΓ ro hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE
          fl).2)

/-- **Real `8 MiB` `x64Target.FnSpecGen` for `[i32] lk_sf_v2_check_file_mode_v_with_jit` on
`lkSfV2KissatX64Img` Paired with Stack-Decoupled Arbitrary-Fuel `7/7` `lk_tc_*` CIC Soundness**
in `lkSfV2X64CanonΓ ro` at that exact `ro = lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ =>
none)` (`∀ fl : Nat`, including `65536` and `2^64 - 1`, preserving `sfTcStackExt` / `noEta` /
`ndCap` 1:1)! -/
theorem lkSfV2KissatX64_modeVWithJit_stackFuel_fnSpecGen_8M
    (baseAddr : Int64) (halign : baseAddr.toUInt64.toNat % 4096 = 0)
    (hfit : baseAddr.toUInt64.toNat + lkSfV2KissatX64Img.text.size < 2 ^ 64) :
    let h := x64RoHostOfBuild {} lkSfV2RoExports lkSfV2KissatAllX64Code lkSfV2KissatRoDefs
      lkSfV2KissatX64Img lkSfV2KissatX64Img_built.1 baseAddr
    let ro := lkSfV2KissatX64Img.roStateAtWith baseAddr (fun _ => none)
    x64Target.FnSpecGen h (some ro)
      (x64Target.mach.labelAddr h "lk_sf_v2_check_file_mode_v_with_jit")
      (lkSfV2X64CanonΓ ro "lk_sf_v2_check_file_mode_v_with_jit"
        [i64, i64, i64, i64, i64, i64] [i32])
      (lkSfV2AdX64Cert.bound "lk_sf_v2_check_file_mode_v_with_jit") 0 ∧
    (∀ {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M mdOf}
      {Ψ : CodeSpecEnv},
      (∀ p as bs, SpecMono (Ψ p as bs)) →
      CodeSpecLe Ψ (lkSfV2AccelCodeSpec lkSfV2X64CanonΓPlain ro) →
      ∀ rdCap ndCap, (∀ e, mdOf e ≤ M) →
      4194304 + (sfTcNonRecDepth + kStackBudget M rdCap ndCap 6 0) * 1024 ≤ 7864320 →
      TcCastMeta InBound bud env oc lkenv →
      TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M
        (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
      TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
        (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
      TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH
        (sfTcStackExt tc M mdOf (sfTcCompiledExtEnv Ψ)) →
      ∀ fl : Nat,
        sfTcAll7StackCicIn InBound bud env oc lkenv v okV tc invH rdCap ndCap fl
          (lkSfV2X64CanonΓ ro)) :=
  ⟨lkSfV2KissatX64_modeVWithJit_fnSpecGen_8M baseAddr halign hfit,
   fun hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE fl =>
     (lkSfV2X64_stackFuel_all7_in_kissatCanonΓ _ hΨM hΨLe rdCap ndCap hmd hB hmE hs hdI hdE fl).2⟩

end

#assert_std3 lkSfV2TcX64Plain_stackBudget_iff
#assert_std3 lkSfV2TcX64_stackBudget_iff
#assert_std3 lkSfV2TcX64Plain_stackBudget_tight_8MiB
#assert_std3 lkSfV2TcX64_stackBudget_tight_8MiB
#assert_std3 lkSfV2TcX64Plain_stackBudget_rd64_nd237
#assert_std3 lkSfV2TcX64_stackBudget_rd64_nd237
#assert_std3 lkSfV2TcX64Plain_stackBudget_rd137_nd0
#assert_std3 lkSfV2TcX64_stackBudget_rd137_nd0
#assert_std3 lkSfV2X64StackΓ2
#assert_std3 lkSfV2X64StackΓWithNb
#assert_std3 lkSfV2X64StackAdCodeWithNb
#assert_std3 lkSfV2X64StackΨ1b
#assert_std3 lkSfV2X64PlainStackΓ2
#assert_std3 lkSfV2X64PlainStackΓWithNb
#assert_std3 lkSfV2X64PlainStackAdCodeWithNb
#assert_std3 lkSfV2X64_stackFuel_all7_compiled
#assert_std3 lkSfV2X64_stackFuel_all7_rd64_nd237_bv_and_multi6
#assert_std3 lkSfV2X64_stackFuel_all7_rd137_nd0_fl65536_and_u64Max
#assert_std3 lkSfV2X64_stackFuel_all4_ad_cic_sound_withNb
#assert_std3 lkSfV2X64_stackFuel_all4_ad_in_withNb
#assert_std3 lkSfV2X64Plain_stackFuel_all7_compiled
#assert_std3 lkSfV2X64Plain_stackFuel_all7_tight_fl65536_and_u64Max
#assert_std3 lkSfV2X64Plain_stackFuel_all4_ad_cic_sound_withNb
#assert_std3 lkSfV2X64Plain_stackFuel_all4_ad_in_withNb
#assert_std3 lkSfV2X64_stackFuel_all7_in_v2CanonΓ2
#assert_std3 lkSfV2X64_stackFuel_all7_in_kissatCanonΓ
#assert_std3 lkSfV2X64_stackFuel_all7_in_kissatCanonΓPlain
#assert_std3 lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M
#assert_std3 lkSfV2KissatX64_v2Std3_stackFuel_byteSemRoRel8M_dom
#assert_std3 lkSfV2KissatX64_modeVWithJit_stackFuel_fnSpecGen_8M

end LeanQbeTest.T.Lk4fSfV2X64StackFuelApi
