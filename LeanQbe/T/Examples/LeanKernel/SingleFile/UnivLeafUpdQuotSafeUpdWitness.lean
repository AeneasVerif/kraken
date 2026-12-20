/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivDeclStepTotalSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-Hypothesis (`isForall = false`) Concrete Non-Vacuity Witnesses for
`lk_env_update_clean_single` (`SingleFile/UnivLeafUpdQuotSafeUpdWitness`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) constructive non-vacuity
witnesses executing **REAL COMPILED `lk_env_update_clean_single`** inside the live
`sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` environment (`0` mocks, `0` `Env.override`) on a
concrete finite `Mem 64`:

1. **`wit_lkSfRtLiveMod_nodup` (`0` hyps, `isForall = false`):** proves
   `(lkSfRtLiveMod.fns.map Fn.name).Nodup` via 64-fn chunked `ModuleOk.ofCanonicalTrie` on
   `lkSfRtCoreEnv_fns`.
2. **`wit_sfCanonΓL1_has_env_update_clean_single_safe` (`0` hyps, `isForall = false`):**
   closed real-C0 `sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` `Has` proof for
   `"lk_env_update_clean_single"` at `lkEnvUpdateCleanSingleSafeSpec`.
3. **`wit_env_update_clean_single_safe_zero_hyp` (`0` hyps, `isForall = false`):**
   existential witness exhibiting `(ci, ciV, st, rest, d, F, m)` inhabiting `sfSafeEnvInv`,
   `LiveCInfoIn`, and `lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F`,
   executing real compiled `lk_env_update_clean_single` inside
   `sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` (`XPost := False`) and preserving `d'.bag = d.bag`,
   `sfSafeEnvInv`, and `lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F`
   (instantiated in the proof via `wit_stepSafe_delCap16_quotInitFalse_zero_hyp`).
4. **`wit_env_update_clean_single_hUpdSafe_zero_hyp` (`0` hyps, `isForall = false`):**
   concrete finite-`Mem 64` execution witness discharging the exact
   `SfAddDeclLeafTotalSafe.hUpdSafe` / `SfSafeSnapLeaf2Slot.hUpdSafe` contract via
   `lkEnvUpdateCleanSingleSafeSpec_hUpdSafe`! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open Core.Abstract Core.Name Core.Level Core.Expr Core.Spec Core.ExprMap
open Runtime.RbMap
open Env.Environment Env.Decl Env.Spec Env.ProofsEnv
open Env.Std3CleanCacheC0 Env.C0pp1Prelude Env.WhnfCore Env.Quot
open TypeChecker.LocalCtx Accel.Hook.DispatchWp Decode
open Kernel FullWpCanon
open UnivHeapDen hiding LkHeapDen
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivArenaDriverWpBase UnivArenaDriverWpModeV UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivDeclStepTotalSafeEnv UnivDeclStepTotalSafeWitnessBase UnivDeclStepTotalSafeWitness
open UnivLeafUpdQuotSafeUpd
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivLeafUpdQuotSafeUpdWitness leaked arch imports: {arch.toList}"

public section

/-! ## 1. Closed `0`-Hypothesis Live-Module `Has` Witness -/

private def stubFn (f : Fn) : Fn :=
  { name := f.name, as := [], rs := [], body := fun _ _ _ => .ret PUnit.unit }

private def stubExt (f : Fn) : Extern :=
  { name := f.name, as := [], rs := [] }

private def stubSpec (f : Fn) : SpecEntry :=
  { name := f.name, as := [], rs := [], spec := fun _ _ _ _ => False }

private theorem allFns_wf_stub : ∀ fs : List Fn, AllFns Fn.Wf (fs.map stubFn)
  | [] => trivial
  | _ :: fs => ⟨fun _ _ _ _ _ _ => Wf.ret TRel.nil, allFns_wf_stub fs⟩

private theorem tableImpl_stub (Γ : Env) :
    ∀ fs : List Fn, TableImpl Γ (fs.map stubFn) (fs.map stubSpec)
  | [] => trivial
  | _ :: fs => ⟨⟨⟨rfl, rfl, rfl⟩, fun _ _ _ _ h => False.elim h⟩, tableImpl_stub Γ fs⟩

private theorem pair_nodup (a b : List Fn)
    (hchk : ({ fns := b.map stubFn, externs := a.map stubExt, exits := [] } :
      LeanQbe.T.Module).checkAcyclicTrie = true) :
    (a.map Fn.name).Nodup ∧ (b.map Fn.name).Nodup ∧
      ∀ x ∈ a.map Fn.name, ∀ y ∈ b.map Fn.name, x ≠ y := by
  let M : LeanQbe.T.Module := { fns := b.map stubFn, externs := a.map stubExt, exits := [] }
  have hOk := ModuleOk.ofCanonicalTrie (M := M) (tbl := b.map stubSpec) hchk (allFns_wf_stub b)
    (by simp [M, stubFn, stubSpec, List.map_map, Function.comp_def])
    (fun Γ _ => tableImpl_stub Γ b)
  have hndBA : (b.map Fn.name ++ a.map Fn.name).Nodup := by
    have h := hOk.nodup
    simpa [Module.namesNodup, Module.names, M, stubFn, stubExt, List.map_map,
      Function.comp_def] using h
  rw [List.nodup_append] at hndBA
  exact ⟨hndBA.2.1, hndBA.1, fun x hx y hy hxy => hndBA.2.2 y hy x hx hxy.symm⟩

private def chunks64 : Nat → List Fn → List (List Fn)
  | 0, xs => [xs]
  | n + 1, xs =>
    match xs with
    | [] => []
    | _ => xs.take 64 :: chunks64 n (xs.drop 64)

private theorem chunks64_flatten : ∀ (n : Nat) (xs : List Fn), (chunks64 n xs).flatten = xs
  | 0, xs => by simp [chunks64]
  | n + 1, [] => rfl
  | n + 1, x :: xs => by
    change (x :: xs).take 64 ++ (chunks64 n ((x :: xs).drop 64)).flatten = x :: xs
    rw [chunks64_flatten n, List.take_append_drop]

private def checkChunksNodup : List (List Fn) → Bool
  | [] => true
  | c :: cs =>
    ({ fns := c.map stubFn, externs := [], exits := [] } : LeanQbe.T.Module).checkAcyclicTrie &&
    cs.all (fun c' =>
      ({ fns := c'.map stubFn, externs := c.map stubExt, exits := [] } :
        LeanQbe.T.Module).checkAcyclicTrie) &&
    checkChunksNodup cs

private theorem nodup_of_checkChunksNodup :
    ∀ {cs : List (List Fn)}, checkChunksNodup cs = true → (cs.flatten.map Fn.name).Nodup
  | [], _ => List.nodup_nil
  | c :: cs, h => by
    simp only [checkChunksNodup, Bool.and_eq_true, List.all_eq_true] at h
    rcases h with ⟨⟨hc, hall⟩, hrest⟩
    have hndC : (c.map Fn.name).Nodup := by
      have h1 := Module.fns_namesNodup_of_checkAcyclicTrie hc
      simpa [stubFn, List.map_map, Function.comp_def] using h1
    have hndCs : (cs.flatten.map Fn.name).Nodup := nodup_of_checkChunksNodup hrest
    rw [List.flatten_cons, List.map_append, List.nodup_append]
    refine ⟨hndC, hndCs, fun x hx y hy => ?_⟩
    simp only [List.mem_map, List.mem_flatten] at hy
    rcases hy with ⟨f, ⟨c', hc', hf⟩, rfl⟩
    exact (pair_nodup c c' (hall c' hc')).2.2 x hx f.name (List.mem_map_of_mem hf)

/-- Proves `(lkSfRtLiveMod.fns.map Fn.name).Nodup` with `0` hypotheses (`isForall = false`)
via 64-fn chunked `ModuleOk.ofCanonicalTrie` on trivial-body stubs (depth `<< 512`). -/
theorem wit_lkSfRtLiveMod_nodup : (lkSfRtLiveMod.fns.map Fn.name).Nodup := by
  have hchk : checkChunksNodup (chunks64 16 lkSfRtCoreEnv_fns) = true := by t_kernel_rfl
  have hCore : (lkSfRtCoreEnv_fns.map Fn.name).Nodup := by
    rw [← chunks64_flatten 16 lkSfRtCoreEnv_fns]
    exact nodup_of_checkChunksNodup hchk
  exact hCore.sublist (List.Sublist.map Fn.name List.filter_sublist)

/-- Closed `0`-hypothesis (`isForall = false`) `Has` proof for real compiled
`lk_env_update_clean_single` directly inside `sfCanonΓL1 lkSfRtLiveMod witStepSafeRo`! -/
theorem wit_sfCanonΓL1_has_env_update_clean_single_safe :
    (sfCanonΓL1 lkSfRtLiveMod witStepSafeRo).Has "lk_env_update_clean_single"
      lkEnvUpdateCleanSingleSafeSpec :=
  sfCanonΓL1_has_env_update_clean_single_safe witStepSafeRo wit_lkSfRtLiveMod_nodup

/-! ## 2. Concrete Finite-`Mem 64` `0`-Hypothesis (`isForall = false`) Execution Witnesses -/

/-- **Master `0`-Hypothesis Witness 1 (`wit_env_update_clean_single_safe_zero_hyp`,
`isForall = false`!):** existential witness exhibiting `(ci, ciV, st, rest, d, F, m)` satisfying
`sfSafeEnvInv st witEnvRaw d`, `LiveCInfoIn st.1 ci ciV`, and
`(lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m`, executing
**REAL COMPILED `lk_env_update_clean_single`** directly inside
`sfCanonΓL1 lkSfRtLiveMod witStepSafeRo` (`0` mocks, `0` `Env.override`, `XPost := False`) and
preserving `d'.bag = d.bag`, `sfSafeEnvInv st witEnvRaw d'`, and
`lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F` (constructed from the
concrete finite `Mem 64` in `wit_stepSafe_delCap16_quotInitFalse_zero_hyp`). -/
theorem wit_env_update_clean_single_safe_zero_hyp :
    ∃ (ci : BitVec 64) (ciV : LkConstInfo) (st : DecodeSt) (rest : Bag)
      (d : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
      sfSafeEnvInv st witEnvRaw d ∧
      LiveCInfoIn st.1 ci ciV ∧
      (lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m ∧
      sfCanonΓL1 lkSfRtLiveMod witStepSafeRo "lk_env_update_clean_single"
        [i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, ci, ()) m
        (fun (_, ()) m' =>
          ∃ d' : LkDecodeEnvData,
            d'.bag = d.bag ∧ sfSafeEnvInv st witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st (bagAdd d'.bag rest) ⋆ d'.mem st witEnvRaw ⋆ F) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨pMut, pAxDecl, pSlots, st, m, _, _, _, _, _, hEnv, _, _, hm⟩ :=
    wit_stepSafe_delCap16_quotInitFalse_zero_hyp
  let ed := witEnvData pSlots pAxDecl 0#32
  let td := LkDecodeTcStateData.init 1#64
    (TypeChecker.EngineWpState.lkTcEnvVerTag witEnvRaw 0#64)
  let rest := bagAdd td.bag (bagAdd (bagSingle pMut) (bagSingle pAxDecl))
  have hpSlotsNe : pSlots ≠ 0#64 := fun h0 => by
    have := hEnv.2.1 h0; simp [witEnvData] at this
  have hOccMem : (⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ : LkEnvSlot) ∈ ed.slots := by
    change _ ∈ (List.replicate 16 LkEnvSlot.empty).set witEnvSlotIdx _
    have hlt : witEnvSlotIdx < (List.replicate 16 LkEnvSlot.empty).length := by decide
    have hget : ((List.replicate 16 LkEnvSlot.empty).set witEnvSlotIdx
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩)[witEnvSlotIdx]'(by simpa using hlt) =
        ⟨1#64, LkName.anonymous.hash, pAxDecl, 1#64⟩ := List.getElem_set_self hlt
    rw [← hget]; exact List.getElem_mem _
  obtain ⟨_, ciV, _, _, hci, _⟩ :=
    (hEnv.2.2 hpSlotsNe).2.2.2.2.2.2.2.2.2.2.1 _ hOccMem (by decide : (1#64 &&& 3#64) = 1#64)
  refine ⟨pAxDecl, ciV, st, rest, ed, td.mem st witStRaw witRt 0#64 witEnvRaw, m,
    hEnv, hci, hm, ?_⟩
  exact wit_sfCanonΓL1_has_env_update_clean_single_safe _ _ _ _
    ⟨st, rest, ed, ciV, td.mem st witStRaw witRt 0#64 witEnvRaw, hEnv, hci, hm,
     fun _ d' _ hbag' hEnv' hm' => ⟨d', hbag', hEnv', hm'⟩⟩

/-- **Master `0`-Hypothesis Witness 2 (`wit_env_update_clean_single_hUpdSafe_zero_hyp`,
`isForall = false`!):** concrete finite `Mem 64` non-vacuity witness directly discharging the
exact `SfAddDeclLeafTotalSafe.hUpdSafe` / `SfSafeSnapLeaf2Slot.hUpdSafe` postcondition shape
(with `LkDecodePreservesReach` and `bagAdd ex' (bagAdd envData'.bag rest)`) via
`lkEnvUpdateCleanSingleSafeSpec_hUpdSafe`! -/
theorem wit_env_update_clean_single_hUpdSafe_zero_hyp :
    ∃ (ci : BitVec 64) (ciV : LkConstInfo) (st : DecodeSt) (rest : Bag)
      (d : LkDecodeEnvData) (F : Mem 64 → Prop) (m : Mem 64),
      sfSafeEnvInv st witEnvRaw d ∧
      LiveCInfoIn st.1 ci ciV ∧
      (lkDecodeModel.inv witRt st (bagAdd d.bag rest) ⋆ d.mem st witEnvRaw ⋆ F) m ∧
      sfCanonΓL1 lkSfRtLiveMod witStepSafeRo "lk_env_update_clean_single"
        [i64, i64, i64, i64] [i32] (witRt, 0#64, witEnvRaw, ci, ()) m
        (fun (_, ()) m' =>
          ∃ (st' : DecodeSt) (ex' : Bag) (d' : LkDecodeEnvData),
            LkDecodePreservesReach st st' rest (fun q => q = witEnvRaw ∨ ∀ mF, F mF → q ∈ mF) ∧
            sfSafeEnvInv st' witEnvRaw d' ∧
            (lkDecodeModel.inv witRt st' (bagAdd ex' (bagAdd d'.bag rest)) ⋆
             d'.mem st' witEnvRaw ⋆ F) m')
        (fun _ _ _ _ => False) := by
  obtain ⟨ci, ciV, st, rest, d, F, m, hEnv, hCi, hm, _⟩ :=
    wit_env_update_clean_single_safe_zero_hyp
  refine ⟨ci, ciV, st, rest, d, F, m, hEnv, hCi, hm, ?_⟩
  exact wit_sfCanonΓL1_has_env_update_clean_single_safe _ _ _ _
    (lkEnvUpdateCleanSingleSafeSpec_hUpdSafe hEnv hCi hm fun _ st' ex' d' _ hPr hEnv' hm' =>
      ⟨st', ex', d', hPr, hEnv', hm'⟩)

end

/-! ## 3. Compile-Time `0`-Hypothesis (`isForall = false`) & Direct `#assert_std3` Guards -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_lkSfRtLiveMod_nodup,
             ``wit_sfCanonΓL1_has_env_update_clean_single_safe,
             ``wit_env_update_clean_single_safe_zero_hyp,
             ``wit_env_update_clean_single_hUpdSafe_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

#assert_std3 wit_lkSfRtLiveMod_nodup
#assert_std3 wit_sfCanonΓL1_has_env_update_clean_single_safe
#assert_std3 wit_env_update_clean_single_safe_zero_hyp
#assert_std3 wit_env_update_clean_single_hUpdSafe_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafUpdQuotSafeUpdWitness
