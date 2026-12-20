/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Concrete `0`-Hypothesis (`isForall = false`) Witnesses for Headroom-7 `.inductDecl` Loop Bridge
(`SingleFile/UnivAddIndLoop7Witness`)

Strictly architecture-free (`0` ISA imports `#eval` guard, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`) **`0`-hypothesis**
(`isForall = false`, compile-time `#eval`-verified!) non-vacuity certification exercising every
layer of `UnivAddIndLoop7Base` + `UnivAddIndLoop7Walk` + `UnivAddIndLoop7Top`:

1. **`wit_addIndLoop7_empty_heap_and_cr_zero_hyp`** (`isForall = false`):
   Concrete finite-`Mem 64` `(m0, H0)` witnessing `SfLoop7State SfGEnvCrNormCore`,
   `SfDeclLoopInvCastB7 SfGEnvCrNormCore`, exact bidirectional snap into
   `UnivLoopCastB7Base.SfDeclLoopInvCastB7`, `CastB8` shadow projection, AND full `CtxWfCastB`
   CR bundle (`CastBTypeTo13Wf ∧ PiDomTransferCastBWf ∧ BetaOneSoundCastBWf`).
2. **`wit_addIndLoop7_false_induct_step_zero_hyp`** (`isForall = false`):
   Concrete headroom-7 `.inductDecl` step `empty → False : Prop` (`witFalseIndDecl`,
   `budKissat1`, `envKissat1`, `lkEnvFalseW`) discharging `SfIndLoop7MetaStep`, firing
   `sfLoop7State_step_induct`, producing `DeclAddOutcomeCastB7` + its exact
   `UnivLoopCastB7Base.DeclAddOutcomeCastB7` projection + unconditional `SfLoop7State.consistent`
   (`¬ ∃ t, HasTypeCastB InBound8 ... t (.const stdFalseName [])`) + live `pi_spine_bound` +
   `TrEnvCastB8` shadow lift!
3. **`wit_addIndLoop7_compiled_half_and_b7_zero_hyp`** (`isForall = false`):
   Combines three distinct concrete layers on finite `Mem 64`:
   (a) `#63`'s `9`-region `c0MultiHeapMod` memory `(pSort, m0)` (`Γalg := False`, `0` mocks,
       `¬ Ψ sfIndWitRo 0xDEAD#64 ... True False`) with populated-cache freeing-safe
       `LkIndHeapExtFaithful`, all `6/6` real compiled `lk_sf_ind_*` callbacks firing positively on
       `(pSort, m0)`, and framed `AddIndFaithfulB` / `AddIndFaithfulP` (`addIndFaithfulB_to_P`);
   (b) real compiled `609`-fn `lk_env_add_inductive.body` headroom-7 `Func.wpRoInd` execution
       (`nvExec_envAddInductive_core_phase1_sound_castB7`, `0` mocks) on mapped `1,624`-B
       `nvMemCoreBadNp`;
   (c) candidly disclosed unit-harness headroom-7 spec `S_addInd7 := witAddInd7Spec` over
       `witFalseHeapDen mInd HInd` (distinct from compiled `S_addInd`, using real
       `SfLiveEnvMem (lkConcreteHeapDen witRt) HInd witEnv {} mInd` at `{}` and abstract post-state
       at `lkEnvFalseW`), proved inhabited (`S_addInd7 ... mInd ...`) and strictly non-vacuous
       (`¬ S_addInd7 ... mInd (fun _ _ => False) ...`), discharging `AddIndFaithfulB7`,
       `addIndFaithfulB7_to_addIndFaithfulB`, `addIndFaithfulB7_to_P`, and live `ind_step_b7`
       execution on `mInd`!
4. **`nv_addIndLoop7_master_zero_hyp`** (`isForall = false`):
   Master combined `0`-hypothesis theorem bundling all conjuncts from (1), (2), and (3) word-for-
   word, verified at compile time via `#eval` (`!info.type.isForall`) across all 4 witnesses!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Witness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Decl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs (CodeSpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert (lkAddDeclIndFullEnv)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs (lkCps SpecMono)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveProofs
  (lkEnvFalseW lkFalseTypeW lkNmFalseW vNmFalse vFalseDeclWitness vFalseDeclWitness_wf)
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert (vFalseDecl vNameFalse)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
  (sfScratchPad sfScratchOwn lkTcStateInitExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (PiSpineBoundCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv (TrEnvCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness (sfuWitRt sfuWitEnvP)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
  (sfCbWitOps sfCbWitCtx witCbBotAlgEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
  (sfTcStateLiveMemH sfTcStateLivePrivOwn)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndTotalSafeWitnessBase
  (witRt witEnv witSt witIndName witFalseIndType witFalseIndDecl)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dDefault)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveInv (InductDefEqAllInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
  (CastBTypeTo13Wf PiDomTransferCastBWf BetaOneSoundCastBWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveWitness
  (budKissat1 envKissat1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormModels
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Base
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Walk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Top
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec
  (nvExBotEnv nvExBotPsi nvExRo nvRtAddr nvEnvAddr nvDeclAddr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndCoreSoundWitnessExec2
  (nvMemCoreBadNp nvExec_envAddInductive_core_phase1_sound_castB7)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Witness
  (wit_castB7_empty_heap_mem wit_castB7_step_false_bs_kissat0)
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndLoop7Witness leaked arch imports: {arch.toList}"

private theorem vFalseDecl_allDefEqs_nil : vFalseDecl.allDefEqs = [] := by
  simp [VInductDecl.allDefEqs, VInductDecl.iotaDefEqs, VInductDecl.iotaDefEqs.go,
    VInductDecl.kDefEq?, VInductDecl.structEtaDefEq?, VInductDecl.isNonRecStruct,
    VInductDecl.projRedDefEqs, VInductDecl.unitEqDefEq?, VInductDecl.isUnitStruct,
    VInductDecl.allCtors, VInductDecl.allCtors.go, vFalseDecl]

private theorem envKissat1_no_defeqs : ∀ df, ¬ envKissat1.defeqs df := by
  intro df hd
  change Spec.VEnv.empty.defeqs df ∨ df ∈ vFalseDecl.allDefEqs at hd
  rcases hd with h0 | h1
  · cases h0
  · rw [vFalseDecl_allDefEqs_nil] at h1; cases h1

private theorem wit_falseBytes : "False".toUTF8.toList = [70, 97, 108, 115, 101] := by
  rw [byteArray_toList_eq_data_toList]; decide

private theorem wit_falseDecl_wf_empty : vFalseDecl.WF Spec.VEnv.empty := by
  have hEq : vFalseDecl = vFalseDeclWitness := by
    simp only [vFalseDecl, vFalseDeclWitness, vNmFalse, vNameFalse, VName.mkStr1, wit_falseBytes]
  rw [hEq]; exact vFalseDeclWitness_wf

private theorem wit_dom_false : AddInductDomainClosed {} lkEnvFalseW [witFalseIndType] := by
  intro nm ci hf
  rcases nv_false_induct_phase1_wfb8.2.2.1 nm ci hf with h0 | ⟨d, it, hget, hcase⟩
  · exact Or.inl h0
  · cases d with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
      have hnm : witIndName = lkNmFalseW := by
        simp only [witIndName, lkNmFalseW, vNameToLkName, vNmFalse]
      exact Or.inr ⟨0, witFalseIndType, rfl,
        by simpa only [witFalseIndType, lkFalseTypeW, hnm] using hcase⟩
    | succ _ => simp at hget

private theorem addDeclCastB7_induct_inv {budSub bud budSub' bud' : VBudget}
    {env env' : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {vd : VInductDecl}
    (h : AddDeclCastB7 budSub bud env oc (.induct vd) budSub' bud' env') :
    ∃ okInd7,
      budSub' = addInductBudget (InBound := InBound7) budSub vd okInd7 ∧
      bud' = addInductBudget (InBound := InBound7) bud vd okInd7 ∧
      env' = vd.addInduct env ∧
      InductWFB InBound7 budSub env vd okInd7 ∧
      RespectsStdHooks (.induct vd) := by
  cases h with
  | induct hwfb7 hstd => exact ⟨_, rfl, rfl, rfl, hwfb7, hstd⟩

private theorem envKissat1_defEqsSynInvB : DefEqsSynInvB InBound8 budKissat1 envKissat1 where
  pi_inv := fun _ _ hd => False.elim (envKissat1_no_defeqs _ hd)
  no_sort := fun _ hd => False.elim (envKissat1_no_defeqs _ hd)
  no_forallE := fun _ hd => False.elim (envKissat1_no_defeqs _ hd)
  no_app := fun _ hd => False.elim (envKissat1_no_defeqs _ hd)
  const_ty := fun _ _ hd => False.elim (envKissat1_no_defeqs _ hd)
  lam_ty := fun _ _ hd => False.elim (envKissat1_no_defeqs _ hd)
  const_ty_equiv := by
    intro c ci ls1 ls2 U v hc hl1 hl2 hw1 hw2 hleq hok
    have hFL : envKissat1.constants vNameFalse = some ⟨0, .sort .zero⟩ :=
      (addInduct_const_lookup wit_falseDecl_wf_empty).1 0 (by decide)
    have hFR : envKissat1.constants vNameFalse.mkRec =
        some ⟨1, .forallE (.forallE (.const vNameFalse []) (.sort (.param 0)))
          (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0)))⟩ :=
      (addInduct_const_lookup wit_falseDecl_wf_empty).2.2 0 (by decide)
    by_cases hcF : c = vNameFalse
    · subst hcF; rw [hFL] at hc; injection hc with hci; subst hci
      cases ls1 with
      | nil =>
        cases ls2 with
        | nil =>
          exact ⟨.succ .zero, by simp [VLevel.eval, InBound8],
            .sortDF trivial trivial (VLevel.equiv_refl _)
              (by simp [VLevel.eval, VLevel.inst, InBound8])⟩
        | cons _ _ => simp at hl2
      | cons _ _ => simp at hl1
    · by_cases hcR : c = vNameFalse.mkRec
      · subst hcR; rw [hFR] at hc; injection hc with hci; subst hci
        rcases ls1 with _ | ⟨l1, _ | _⟩ <;> simp at hl1
        rcases ls2 with _ | ⟨l2, _ | _⟩ <;> simp at hl2
        cases hleq with
        | cons hEq12 _ =>
          have hwf1 : l1.WF U := hw1 l1 List.mem_cons_self
          have hwf2 : l2.WF U := hw2 l2 List.mem_cons_self
          have hB7 : InBound7 (l1.eval v) := by
            have hNe : vNameFalse.mkRec ≠ vNameFalse := by intro h; cases h
            simpa [budKissat1, addInductBudget, elimUnivOfRec, vFalseDecl,
              VInductDecl.indNames, hNe] using hok
          have hB8_1 : InBound8 (l1.eval v) := inBound7_to_inBound8 hB7
          have hBs1 : InBound8 (l1.eval v + 1) := Nat.add_le_add_right hB7 1
          have hB0 : InBound8 0 := Nat.zero_le 8
          have hOkF : budKissat1.okConst vNameFalse [] := by
            simp [budKissat1, addInductBudget, vFalseDecl, VInductDecl.indNames]
          have hEqF : ∀ (Γ : List VExpr),
              IsDefEqB InBound8 budKissat1 envKissat1 U v Γ
                (.const vNameFalse []) (.const vNameFalse []) (.sort .zero) :=
            fun Γ => .constDF hFL rfl rfl (fun _ h => nomatch h) (fun _ h => nomatch h)
              .nil hOkF
          have hMotDF : IsDefEqB InBound8 budKissat1 envKissat1 U v []
              (.forallE (.const vNameFalse []) (.sort l1))
              (.forallE (.const vNameFalse []) (.sort l2))
              (.sort (.imax .zero (.succ l1))) :=
            .forallEDF hB0 hBs1 (hEqF []) (.sortDF hwf1 hwf2 hEq12 hBs1)
          have hIm1 : InBound8 ((VLevel.imax .zero (.succ l1)).eval v) := by
            simp only [VLevel.eval, InBound8, InBound7, Nat.zero_max, Nat.add_one_ne_zero,
              ↓reduceIte] at hB7 ⊢; omega
          have hIm2 : InBound8 ((VLevel.imax .zero l1).eval v) := by
            by_cases hz : l1.eval v = 0 <;> simp [VLevel.eval, InBound8, InBound7, hz] at hB7 ⊢
            omega
          have hApp0 : IsDefEqB InBound8 budKissat1 envKissat1 U v
              [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort l1)]
              (.app (.bvar 1) (.bvar 0)) (.app (.bvar 1) (.bvar 0)) (.sort l1) := by
            have h1 : IsDefEqB InBound8 budKissat1 envKissat1 U v
                [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort l1)]
                (.bvar 1) (.bvar 1) (.forallE (.const vNameFalse []) (.sort l1)) :=
              .bvar (.succ .zero)
            have h0 : IsDefEqB InBound8 budKissat1 envKissat1 U v
                [.const vNameFalse [], .forallE (.const vNameFalse []) (.sort l1)]
                (.bvar 0) (.bvar 0) (.const vNameFalse []) := .bvar .zero
            simpa [VExpr.inst] using IsDefEqB.appDF h1 h0
          have hBodyDF : IsDefEqB InBound8 budKissat1 envKissat1 U v
              [.forallE (.const vNameFalse []) (.sort l1)]
              (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0)))
              (.forallE (.const vNameFalse []) (.app (.bvar 1) (.bvar 0)))
              (.sort (.imax .zero l1)) :=
            .forallEDF hB0 hB8_1 (hEqF _) hApp0
          refine ⟨.imax (.imax .zero (.succ l1)) (.imax .zero l1), ?_, ?_⟩
          · by_cases hz : l1.eval v = 0 <;> simp [VLevel.eval, InBound8, InBound7, hz] at hB7 ⊢
            omega
          · simpa [VExpr.instL, VLevel.inst] using
              IsDefEqB.forallEDF hIm1 hIm2 hMotDF hBodyDF
      · have hNotIn : c ∉ vFalseDecl.allDeclaredNames := by
          intro hm
          simp only [VInductDecl.allDeclaredNames, vFalseDecl, List.map_cons, List.map_nil,
            List.flatMap_cons, List.flatMap_nil, List.append_nil, List.cons_append,
            List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hm
          exact hm.elim hcF hcR
        rw [envKissat1, addInduct_lookup_old hNotIn] at hc; cases hc

public section

/-! ## 1. Witness 1: Concrete Empty-Heap `SfLoop7State SfGEnvCrNormCore` & `LoopCastB7` Snap -/

/-- **`0`-Hypothesis Concrete Witness 1 (`wit_addIndLoop7_empty_heap_and_cr_zero_hyp`,
`isForall = false`):**
certifies concrete finite-`Mem 64` `(m0, H0)` carrying `SfLoop7State SfGEnvCrNormCore`,
`SfDeclLoopInvCastB7 SfGEnvCrNormCore`, exact bidirectional snap into
`UnivLoopCastB7Base.SfDeclLoopInvCastB7`, `CastB8` shadow projection, AND full `CtxWfCastB`-guarded
CR bundle (`CastBTypeTo13Wf ∧ PiDomTransferCastBWf ∧ BetaOneSoundCastBWf`)! -/
theorem wit_addIndLoop7_empty_heap_and_cr_zero_hyp :
    ∃ (m0 : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64),
      LiveDeclIn H0 pDecl witFalseIndDecl ∧
      SfLoop7State SfGEnvCrNormCore VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
        {} Spec.VEnv.empty (fun _ _ => dDefault boundedHierarchy8) ∧
      SfDeclLoopInvCastB7 SfGEnvCrNormCore witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      UnivLoopCastB7Base.SfDeclLoopInvCastB7
        (fun bs b oc le e => SfGEnvCrNormCore bs b e oc le)
        witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      (∃ budSub8 bud8,
        VBudget.empty.LE budSub8 ∧ VBudget.empty.LE bud8 ∧
        SfDeclLoopInvCastB witRt witEnv budSub8 bud8 (fun _ _ _ _ _ _ => False)
          {} Spec.VEnv.empty H0 m0) ∧
      (CastBTypeTo13Wf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        (fun _ => 1) ∧
       PiDomTransferCastBWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        (fun _ => 1) ∧
       BetaOneSoundCastBWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        (fun _ => 1)) := by
  obtain ⟨m0, H0, pDecl, F0, hDecl, _, hm0, _⟩ := wit_castB7_empty_heap_mem
  have hS0 := sfLoop7State_empty sfGEnvCrNormCore_empty
  have hInv0 := sfDeclLoopInvCastB7_empty sfGEnvCrNormCore_empty
    (F := UnivAddDeclIndWp.SfDeclsArrayMem witSt 0 [pDecl] ⋆ F0) (by fperm hm0)
  have hLoopB7 := sfDeclLoopInvCastB7_to_loopCastB7 hInv0
  have hInv0' := sfDeclLoopInvCastB7_of_loopCastB7 hLoopB7
  have hB8 := sfDeclLoopInvCastB7_to_castB8 hInv0'
  have hCl0 : Spec.VEnv.empty.Closed :=
    ⟨(fun _ _ h => nomatch h), (fun _ h => nomatch h)⟩
  have hCr := sfGEnvCrNormCore_to_cr_bundle hCl0 sfGEnvCrNormCore_empty (fun _ => Nat.le_refl 1)
  exact ⟨m0, H0, pDecl, hDecl, hS0, hInv0', hLoopB7, hB8, hCr⟩

/-! ## 2. Witness 2: Concrete Headroom-7 `.inductDecl` Step (`empty → False : Prop`) -/

/-- **`0`-Hypothesis Concrete Witness 2 (`wit_addIndLoop7_false_induct_step_zero_hyp`,
`isForall = false`):**
executes `sfLoop7State_step_induct` on the concrete headroom-7 `.inductDecl` step
`empty → False : Prop` (`witFalseIndDecl`, `budKissat1`, `envKissat1`, `lkEnvFalseW`), discharging
`SfIndLoop7MetaStep`, producing `SfLoop7State` + `DeclAddOutcomeCastB7` + exact
`UnivLoopCastB7Base.DeclAddOutcomeCastB7` projection + unconditional `SfLoop7State.consistent` +
live `SfLoop7State.pi_spine_bound` + `TrEnvCastB8` lift! -/
theorem wit_addIndLoop7_false_induct_step_zero_hyp :
    let GDefEq : VBudget → VBudget → Spec.VEnv →
        (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop :=
      fun _ b e _ _ => DefEqsSynInvB InBound8 b e
    ∃ (vd : VInductDecl) (okInd7 : List Nat → Prop)
      (M1 : VName → List Nat → boundedHierarchy8.Val),
      let bud1 := addInductBudget (InBound := InBound7) VBudget.empty vd okInd7
      let env1 := vd.addInduct Spec.VEnv.empty
      let oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
        fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
      env1 = envKissat1 ∧
      bud1 = budKissat1 ∧
      SfIndLoop7MetaStep GDefEq VBudget.empty VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) lkEnvFalseW vd okInd7 M1 ∧
      SfLoop7State GDefEq bud1 bud1 oc1 lkEnvFalseW env1 M1 ∧
      DeclAddOutcomeCastB7 GDefEq VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
      env1.constants stdFalseName = some ⟨0, .sort .zero⟩ ∧
      (¬ ∃ t, HasTypeCastB InBound8 bud1 env1 oc1 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
      (∃ d : Nat, PiSpineBoundCastB InBound8 bud1 env1 oc1 0 (fun _ => 0) d []
        (.const stdFalseName [])) ∧
      (∃ budSub8 bud8, bud1.LE budSub8 ∧ bud1.LE bud8 ∧
        TrEnvCastB InBound8 budSub8 bud8 env1 oc1 lkEnvFalseW) := by
  let GDefEq : VBudget → VBudget → Spec.VEnv →
      (VName → Nat → Nat → Nat → Nat → Nat → Prop) → LkEnv → Prop :=
    fun _ b e _ _ => DefEqsSynInvB InBound8 b e
  obtain ⟨hOut7, ⟨M1, hMeta1⟩, hFalseC, _, _⟩ := wit_castB7_step_false_bs_kissat0
  obtain ⟨vd, hOcEq, hAddInd, hAddDecl7⟩ := hOut7.2.2.2.2
  obtain ⟨okInd7, hB1, _, hE1, hwfb7, hstd⟩ := addDeclCastB7_induct_inv hAddDecl7
  have hBudEq : addInductBudget (InBound := InBound7) VBudget.empty vd okInd7 = budKissat1 :=
    hB1.symm
  have hEnvEq : vd.addInduct Spec.VEnv.empty = envKissat1 := hE1.symm
  have hOcRev : (fun I np ni nf nrecs curIdx =>
      False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx) =
      (fun _ _ _ _ _ _ => False) := hOcEq.symm
  have hDom : AddInductDomainClosed {} lkEnvFalseW [witFalseIndType] := wit_dom_false
  have hNoDfVd : ∀ df, df ∉ vd.allDefEqs := fun df hdf =>
    envKissat1_no_defeqs df (hEnvEq ▸ Or.inr hdf)
  have hAllInv : InductDefEqAllInv InBound8
      (addInductBudget (InBound := InBound7) VBudget.empty vd okInd7)
      (vd.addInduct Spec.VEnv.empty)
      (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx) vd :=
    ⟨fun df _ hdf => False.elim (hNoDfVd df hdf), fun df hdf => False.elim (hNoDfVd df hdf)⟩
  have hStepMeta : SfIndLoop7MetaStep GDefEq VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) lkEnvFalseW vd okInd7 M1 := by
    refine
      { hwfb7 := hwfb7
      , hAllInv := hAllInv
      , hDModel' := hBudEq ▸ hEnvEq ▸ hMeta1.hDModel
      , hD1c' := hOcRev.symm ▸ hMeta1.hD1c
      , hNewRecWf := hBudEq ▸ hEnvEq ▸ hMeta1.hRecWf
      , hNewOneCtor := hEnvEq ▸ hMeta1.hOneCtorNM
      , hNatOps' := hOcRev.symm ▸ hBudEq ▸ hEnvEq ▸ hMeta1.hNatOps
      , hLit' := hBudEq ▸ hEnvEq ▸ hMeta1.hLit
      , hGEnv' := hBudEq ▸ hEnvEq ▸ envKissat1_defEqsSynInvB }
  have hS0 := sfLoop7State_empty (GEnvInv := GDefEq) (defEqsSynInvB_empty InBound8 VBudget.empty)
  obtain ⟨hS1, hStep7, hLe1⟩ := sfLoop7State_step_induct hS0 (hEnvEq ▸ hAddInd) hDom hstd hStepMeta
  have hDeclOut : DeclAddOutcomeCastB7 GDefEq VBudget.empty VBudget.empty {} Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) witFalseIndDecl
      (addInductBudget (InBound := InBound7) VBudget.empty vd okInd7)
      (addInductBudget (InBound := InBound7) VBudget.empty vd okInd7)
      lkEnvFalseW (vd.addInduct Spec.VEnv.empty)
      (fun I np ni nf nrecs curIdx =>
        False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx) :=
    ⟨hS1.wf7, hS1.tr7, hS1.fresh, ⟨M1, hS1.meta7⟩, hS1.genv, hLe1, vd, rfl,
     hEnvEq ▸ hAddInd, hStep7⟩
  have hFalseC' : (vd.addInduct Spec.VEnv.empty).constants stdFalseName =
      some ⟨0, .sort .zero⟩ := hEnvEq.symm ▸ hFalseC
  exact ⟨vd, okInd7, M1, hEnvEq, hBudEq, hStepMeta, hS1, hDeclOut,
    declAddOutcomeCastB7_to_loopCastB7 hDeclOut,
    hFalseC', hS1.consistent hFalseC', hS1.pi_spine_bound, hS1.to_trEnvCastB8⟩

/-! ## 3. Witness 3: Compiled Half, Compiled `lk_env_add_inductive`, & `AddIndFaithfulB7` -/

/-- Candid unit-harness `LkHeapDen` backed by concrete empty-env memory `(mInd, HInd)` from
`wit_castB7_empty_heap_mem`: `denEnv` requires real `SfLiveEnvMem (lkConcreteHeapDen witRt) HInd
witEnv {} m` at `{}`, and uses abstract witness state `m = mInd` at `lkEnvFalseW` so that
`witAddInd7Spec` is provably inhabited and strictly non-vacuous on concrete `mInd` without
duplicating a 28-object `MultiHeap` builder. -/
@[expose] def witFalseHeapDen (mInd : Mem 64) (HInd : LkHeapMap) :
    Env.InductiveCicBridge.LkHeapDen where
  denEnv := fun m p le =>
    p = witEnv ∧
    ((le = {} ∧ SfLiveEnvMem (lkConcreteHeapDen witRt) HInd witEnv {} m) ∨
     (le = lkEnvFalseW ∧ m = mInd))
  denLctx := fun _ _ _ => True
  denLps := fun _ _ _ => True
  denName := fun _ _ _ => True
  denExpr := fun _ _ _ => True
  denVExpr := fun _ _ _ => True

/-- Abstract unit-harness headroom-7 `Spec` (distinct from compiled `S_addInd`) exercising
`AddIndFaithfulB7`, `addIndFaithfulB7_to_addIndFaithfulB`, and `addIndFaithfulB7_to_P`: requires
BOTH a `den.denEnv m' envPtr lkEnvFalseW` post-state witnessing `Q (0#32, ()) m'` AND clean
failure `Q (2#32, ()) m` at the input state `m`. Proved inhabited and strictly non-vacuous on
concrete `mInd` via `witFalseHeapDen mInd HInd`. -/
@[expose] def witAddInd7Spec (den : Env.InductiveCicBridge.LkHeapDen)
    (envPtr : BitVec 64) : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun _ m Q _ =>
    (∃ m', den.denEnv m' envPtr lkEnvFalseW ∧ Q (0#32, ()) m') ∧ Q (2#32, ()) m

theorem witAddInd7Spec_mono (den : Env.InductiveCicBridge.LkHeapDen) (envPtr : BitVec 64) :
    SpecMono (witAddInd7Spec den envPtr) := by
  intro _ m Q1 Q2 _ _ ⟨⟨m', hd', hq0⟩, hq2⟩ himp
  exact ⟨⟨m', hd', himp _ _ hq0⟩, himp _ _ hq2⟩

/-- **`0`-Hypothesis Concrete Witness 3 (`wit_addIndLoop7_compiled_half_and_b7_zero_hyp`,
`isForall = false`):**
certifies (a) `#63`'s `9`-region `c0MultiHeapMod` populated-cache freeing-safe
`LkIndHeapExtFaithful` + `6/6` compiled `lk_sf_ind_*` callbacks firing on `(pSort, m0)` (`Γalg :=
False`, `0` mocks, `¬ Ψ sfIndWitRo 0xDEAD#64 ... True False`) + framed `AddIndFaithfulB` /
`AddIndFaithfulP` (`addIndFaithfulB_to_P`), (b) real compiled `609`-fn `lk_env_add_inductive.body`
headroom-7 `Func.wpRoInd` execution on mapped `1,624`-B `nvMemCoreBadNp`, AND (c) candidly
disclosed unit-harness headroom-7 `S_addInd7 := witAddInd7Spec` over `witFalseHeapDen mInd HInd`
(distinct from compiled `S_addInd`), proved inhabited and strictly non-vacuous on concrete `mInd`,
discharging `AddIndFaithfulB7` / `addIndFaithfulB7_to_addIndFaithfulB` / `addIndFaithfulB7_to_P`
and firing `ind_step_b7` live on concrete `(mInd, HInd, pDecl)`! -/
theorem wit_addIndLoop7_compiled_half_and_b7_zero_hyp :
    ∃ (pSort : BitVec 64) (m0 : Mem 64) (declPtr stRaw ctxRaw opsRaw : BitVec 64)
      (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
      (Ψ : RoState → CodeSpecEnv)
      (mInd : Mem 64) (HInd : LkHeapMap) (pDecl : BitVec 64)
      (S_addInd7 : Spec [i64, i64, i64, i64, i64] [i32]),
      let denFramed := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt sfuWitRt) sfIndWitAddrs
        sfCbWitOps LkHeapMap.empty (fun p => p = declPtr)
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad sfuWitRt 0#64 sfuWitEnvP
          stRaw ctxRaw opsRaw sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
          sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
          sfIndWitAddrs.indIsDefEqFn H ⋆ emp)
        (fun H mx => sfTcStateLivePrivOwn sfuWitRt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn sfuWitRt)
            [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] mx)
        Spec.VEnv.empty {} []
      let den7 := witFalseHeapDen mInd HInd
      CodeSpecMono (Ψ sfIndWitRo) ∧
      (¬ Ψ sfIndWitRo 0xDEAD#64 [] [] () m0 (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      LkIndHeapExtFaithful sfuWitRt Ψ sfIndWitRo sfIndWitAddrs
        c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_addInd
        sfScratchPad (sfScratchOwn sfuWitRt) sfTcStateLiveMemH (sfTcStateLivePrivOwn sfuWitRt)
        0#64 sfuWitEnvP declPtr sfCbWitOps ∧
      SfInd6CbSoundOps Ψ sfIndWitRo witCbBotAlgEnv
        sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn sfIndWitAddrs.indCheckFn
        sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn sfIndWitAddrs.indIsDefEqFn ∧
      Ψ sfIndWitRo sfIndWitAddrs.indWhnfFn [i64, i64, i64, i32, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) ∧
      AddIndFaithfulB VBudget.empty S_addInd denFramed (SfIndDeclAt sfuWitRt [] 0 [lkFalseTypeW])
        Spec.VEnv.empty {} sfuWitRt 0#64 sfuWitEnvP declPtr opsRaw [] 0 [lkFalseTypeW] ∧
      AddIndFaithfulP S_addInd denFramed (SfIndDeclAt sfuWitRt [] 0 [lkFalseTypeW])
        Spec.VEnv.empty {} sfuWitRt 0#64 sfuWitEnvP declPtr opsRaw [] 0 [lkFalseTypeW]
        (fun lkenv' =>
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeW] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseTypeW] ∧
            InductWFB InBound8 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd)) ∧
      -- Real compiled 609-fn `lk_env_add_inductive.body` headroom-7 execution on `nvMemCoreBadNp`:
      Func.wpRoInd nvExRo (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo)
        (nvExBotPsi nvExRo) Env.InductiveNested.lk_env_add_inductive.body
        (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
        (fun (rc, ()) m' =>
          (rc = 2#32 ∧ m' = nvMemCoreBadNp) ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              let budSub7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
              let bud7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
              let oc' := fun I np0 ni nf nrecs curIdx =>
                False ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
              AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
                (vd.addInduct Spec.VEnv.empty) ∧
              AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
              InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
              RespectsStdHooks (.induct vd) ∧
              WFStd3CastB7 budSub7' bud7' (vd.addInduct Spec.VEnv.empty) oc'))
        (fun _ _ _ _ => False) ∧
      -- Inhabited, strictly non-vacuous unit-harness headroom-7 `S_addInd7` on concrete `mInd`:
      S_addInd7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
        (fun (rc, ()) m' =>
          (rc = 0#32 ∧ den7.denEnv m' witEnv lkEnvFalseW) ∨ (rc = 2#32 ∧ m' = mInd))
        (fun _ _ _ _ => False) ∧
      (¬ S_addInd7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
        (fun _ _ => False) (fun _ _ _ _ => False)) ∧
      AddIndFaithfulB7 VBudget.empty S_addInd7 den7
        (SfIndDeclAt witRt [] 0 [witFalseIndType])
        Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType] ∧
      AddIndFaithfulB VBudget.empty S_addInd7 den7
        (SfIndDeclAt witRt [] 0 [witFalseIndType])
        Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType] ∧
      AddIndFaithfulP S_addInd7 den7 (SfIndDeclAt witRt [] 0 [witFalseIndType])
        Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType]
        (fun lkenv' =>
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd)) ∧
      -- Live `ind_step_b7` firing on concrete `mInd` producing `InductWFB InBound7` on `rc = 0`:
      S_addInd7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
        (fun (rc, ()) m' =>
          ((rc = 0#32 ∧ den7.denEnv m' witEnv lkEnvFalseW) ∨ (rc = 2#32 ∧ m' = mInd)) ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den7.denEnv m' witEnv lkenv' ∧
              AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
                (vd.addInduct Spec.VEnv.empty) ∧
              AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
              InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False) := by
  obtain ⟨pSort, m0, declPtr, stRaw, ctxRaw, opsRaw, S_addInd, Ψ, _, _,
    hMono, hNotDead, hHeap, hCb6, hWhnf, _, _, _, _, _, hAddF, _, _, _⟩ :=
    sfAddIndWit_false_induct_half_nonvacuous
  obtain ⟨mInd, HInd, pDecl, hDeclInd, _, hInvInd, _, _, _⟩ :=
    wit_addIndLoop7_empty_heap_and_cr_zero_hyp
  obtain ⟨vd, okInd7, _, hEnvEq, _, _, _, hOut7, _, _, _, _, _⟩ :=
    wit_addIndLoop7_false_induct_step_zero_hyp
  obtain ⟨_, _, _, _, _, _, vd', _, hAddInd, hStep7⟩ := hOut7
  obtain ⟨ok7, _, _, hE1', hwfb7, hstd⟩ := addDeclCastB7_induct_inv hStep7
  have hDom : AddInductDomainClosed {} lkEnvFalseW [witFalseIndType] := wit_dom_false
  have hNonNest : lkInductPhase1NonNested [witFalseIndType] = true := rfl
  have hHookSafe : LkInductHookSafe {} Spec.VEnv.empty [] 0 [witFalseIndType] := by
    refine Or.inr ⟨canonFalseDecl, by simp, rfl, rfl, ?_, lkEnvFalseW, ?_⟩
    · simp only [canonFalseDecl, lkInductDeclaredNames, witFalseIndType, witIndName,
        VInductDecl.allDeclaredNames, lkNameToVName, VName.mkStr1, wit_falseBytes,
        List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
        List.append_nil, List.cons_append, List.nil_append]
    · have hEqC : canonFalseDecl = vFalseDecl := by
        simp only [canonFalseDecl, vFalseDecl, vNameFalse, VName.mkStr1]
      have hAdd0 : AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkEnvFalseW
          envKissat1 := hEnvEq ▸ hAddInd
      simpa only [hEqC, envKissat1] using hAdd0
  have hCompExec := nvExec_envAddInductive_core_phase1_sound_castB7 hNonNest hHookSafe
  let den7 := witFalseHeapDen mInd HInd
  let S7 := witAddInd7Spec den7 witEnv
  have hDen0 : den7.denEnv mInd witEnv {} := ⟨rfl, Or.inl ⟨rfl, hInvInd.2.2.2.2.2.2.2⟩⟩
  have hDen1 : den7.denEnv mInd witEnv lkEnvFalseW := ⟨rfl, Or.inr ⟨rfl, rfl⟩⟩
  have hDeclAt0 : SfIndDeclAt witRt [] 0 [witFalseIndType] mInd pDecl :=
    ⟨HInd, hInvInd.2.2.2.2.2.2.1, hDeclInd⟩
  have hInhab7 : S7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
      (fun (rc, ()) m' =>
        (rc = 0#32 ∧ den7.denEnv m' witEnv lkEnvFalseW) ∨ (rc = 2#32 ∧ m' = mInd))
      (fun _ _ _ _ => False) :=
    ⟨⟨mInd, hDen1, Or.inl ⟨rfl, hDen1⟩⟩, Or.inr ⟨rfl, rfl⟩⟩
  have hNonVac7 : ¬ S7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
      (fun _ _ => False) (fun _ _ _ _ => False) := fun h => h.2
  have hF7 : AddIndFaithfulB7 VBudget.empty S7 den7
      (SfIndDeclAt witRt [] 0 [witFalseIndType])
      Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType] :=
    ⟨fun _ _ _ _ ⟨⟨m', hd', hq0⟩, hq2⟩ =>
      ⟨⟨m', hd', hq0, fun _ => ⟨lkEnvFalseW, vd', ok7, hd', hE1' ▸ hAddInd,
        hDom, hwfb7, hstd⟩⟩,
       hq2, fun h0 => absurd h0 (by decide)⟩⟩
  have hMono7 := witAddInd7Spec_mono den7 witEnv
  have hLive7 := hF7.ind_step_b7 hDen0 hDeclAt0 hNonNest hHookSafe hInhab7
  exact ⟨pSort, m0, declPtr, stRaw, ctxRaw, opsRaw, S_addInd, Ψ, mInd, HInd, pDecl, S7,
    hMono, hNotDead, hHeap, hCb6, hWhnf, hAddF,
    addIndFaithfulB_to_P hHeap.addInd_mono hAddF,
    hCompExec, hInhab7, hNonVac7, hF7,
    addIndFaithfulB7_to_addIndFaithfulB hMono7 hF7,
    addIndFaithfulB7_to_P hMono7 hF7, hLive7⟩

/-! ## 4. Master `0`-Hypothesis Certification Witness (`nv_addIndLoop7_master_zero_hyp`) -/

/-- **Master `0`-Hypothesis (`isForall = false`) Certification Witness
(`nv_addIndLoop7_master_zero_hyp`):**
jointly certifies all concrete `UnivAddIndLoop7` layers (matching every conjunct word-for-word):
(1) empty-heap finite-`Mem 64` `SfLoop7State SfGEnvCrNormCore` + `SfDeclLoopInvCastB7` +
    `UnivLoopCastB7Base.SfDeclLoopInvCastB7` + `CtxWfCastB` CR bundle,
(2) concrete headroom-7 `empty → False : Prop` `DeclAddOutcomeCastB7` +
    `UnivLoopCastB7Base.DeclAddOutcomeCastB7` + unconditional `False` consistency,
(3) `#63`'s `9`-region populated-cache freeing-safe `LkIndHeapExtFaithful` + `6/6` compiled
    callbacks firing on `(pSort, m0)` + framed `AddIndFaithfulB` / `AddIndFaithfulP`,
(4) real compiled `609`-fn `lk_env_add_inductive.body` headroom-7 `Func.wpRoInd` execution on
    mapped `1,624`-B `nvMemCoreBadNp`, AND
(5) candidly disclosed unit-harness headroom-7 `S_addInd7 := witAddInd7Spec` over
    `witFalseHeapDen mInd HInd`, proved inhabited and strictly non-vacuous on concrete `mInd`,
    discharging `AddIndFaithfulB7` / `AddIndFaithfulB` / `AddIndFaithfulP` + live `ind_step_b7`! -/
theorem nv_addIndLoop7_master_zero_hyp :
    (∃ (m0 : Mem 64) (H0 : LkHeapMap) (pDecl : BitVec 64),
      LiveDeclIn H0 pDecl witFalseIndDecl ∧
      SfLoop7State SfGEnvCrNormCore VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False)
        {} Spec.VEnv.empty (fun _ _ => dDefault boundedHierarchy8) ∧
      SfDeclLoopInvCastB7 SfGEnvCrNormCore witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      UnivLoopCastB7Base.SfDeclLoopInvCastB7
        (fun bs b oc le e => SfGEnvCrNormCore bs b e oc le)
        witRt witEnv VBudget.empty VBudget.empty
        (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty H0 m0 ∧
      (CastBTypeTo13Wf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        (fun _ => 1) ∧
       PiDomTransferCastBWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        (fun _ => 1) ∧
       BetaOneSoundCastBWf InBound8 VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False)
        (fun _ => 1))) ∧
    (∃ (vd : VInductDecl) (okInd7 : List Nat → Prop),
      let bud1 := addInductBudget (InBound := InBound7) VBudget.empty vd okInd7
      let env1 := vd.addInduct Spec.VEnv.empty
      let oc1 : VName → Nat → Nat → Nat → Nat → Nat → Prop :=
        fun I np ni nf nrecs curIdx =>
          False ∨ DeclOneCtorField (.induct vd) I np ni nf nrecs curIdx
      DeclAddOutcomeCastB7 (fun _ b e _ _ => DefEqsSynInvB InBound8 b e)
        VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
      UnivLoopCastB7Base.DeclAddOutcomeCastB7 VBudget.empty VBudget.empty {} Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) witFalseIndDecl bud1 bud1 lkEnvFalseW env1 oc1 ∧
      ¬ ∃ t, HasTypeCastB InBound8 bud1 env1 oc1 0 (fun _ => 0) [] t (.const stdFalseName [])) ∧
    (∃ (pSort : BitVec 64) (m0 : Mem 64) (declPtr stRaw ctxRaw opsRaw : BitVec 64)
      (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
      (Ψ : RoState → CodeSpecEnv)
      (mInd : Mem 64) (HInd : LkHeapMap) (pDecl : BitVec 64)
      (S_addInd7 : Spec [i64, i64, i64, i64, i64] [i32]),
      let denFramed := sfOpsLkHeapDenFramedH (lkConcreteHeapDenExt sfuWitRt) sfIndWitAddrs
        sfCbWitOps LkHeapMap.empty (fun p => p = declPtr)
        (fun H => SfIndScratchFrameH sfTcStateLiveMemH sfScratchPad sfuWitRt 0#64 sfuWitEnvP
          stRaw ctxRaw opsRaw sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn
          sfIndWitAddrs.indCheckFn sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn
          sfIndWitAddrs.indIsDefEqFn H ⋆ emp)
        (fun H mx => sfTcStateLivePrivOwn sfuWitRt H stRaw mx ∧
          SfScratchOwned (sfScratchOwn sfuWitRt)
            [(56#64, opsRaw), (40#64, ctxRaw), (216#64, stRaw)] mx)
        Spec.VEnv.empty {} []
      let den7 := witFalseHeapDen mInd HInd
      CodeSpecMono (Ψ sfIndWitRo) ∧
      (¬ Ψ sfIndWitRo 0xDEAD#64 [] [] () m0 (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      LkIndHeapExtFaithful sfuWitRt Ψ sfIndWitRo sfIndWitAddrs
        c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_addInd
        sfScratchPad (sfScratchOwn sfuWitRt) sfTcStateLiveMemH (sfTcStateLivePrivOwn sfuWitRt)
        0#64 sfuWitEnvP declPtr sfCbWitOps ∧
      SfInd6CbSoundOps Ψ sfIndWitRo witCbBotAlgEnv
        sfIndWitAddrs.indWhnfFn sfIndWitAddrs.indInferFn sfIndWitAddrs.indCheckFn
        sfIndWitAddrs.indEnsSortFn sfIndWitAddrs.indEnsTypeFn sfIndWitAddrs.indIsDefEqFn ∧
      Ψ sfIndWitRo sfIndWitAddrs.indWhnfFn [i64, i64, i64, i32, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 0#64, 1#32, pSort, ()) m0
        (fun (r, ()) _ => r = 0#64 ∨ r = pSort) (fun _ _ _ _ => False) ∧
      AddIndFaithfulB VBudget.empty S_addInd denFramed (SfIndDeclAt sfuWitRt [] 0 [lkFalseTypeW])
        Spec.VEnv.empty {} sfuWitRt 0#64 sfuWitEnvP declPtr opsRaw [] 0 [lkFalseTypeW] ∧
      AddIndFaithfulP S_addInd denFramed (SfIndDeclAt sfuWitRt [] 0 [lkFalseTypeW])
        Spec.VEnv.empty {} sfuWitRt 0#64 sfuWitEnvP declPtr opsRaw [] 0 [lkFalseTypeW]
        (fun lkenv' =>
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [lkFalseTypeW] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [lkFalseTypeW] ∧
            InductWFB InBound8 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd)) ∧
      Func.wpRoInd nvExRo (lkAddDeclIndFullEnv nvExBotEnv nvExBotPsi nvExRo)
        (nvExBotPsi nvExRo) Env.InductiveNested.lk_env_add_inductive.body
        (nvRtAddr, 0x2000#64, nvEnvAddr, nvDeclAddr, 0x4000#64, ()) nvMemCoreBadNp
        (fun (rc, ()) m' =>
          (rc = 2#32 ∧ m' = nvMemCoreBadNp) ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              let budSub7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
              let bud7' := addInductBudget (InBound := InBound7) VBudget.empty vd okInd
              let oc' := fun I np0 ni nf nrecs curIdx =>
                False ∨ DeclOneCtorField (.induct vd) I np0 ni nf nrecs curIdx
              AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
                (vd.addInduct Spec.VEnv.empty) ∧
              AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
              InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
              RespectsStdHooks (.induct vd) ∧
              WFStd3CastB7 budSub7' bud7' (vd.addInduct Spec.VEnv.empty) oc'))
        (fun _ _ _ _ => False) ∧
      S_addInd7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
        (fun (rc, ()) m' =>
          (rc = 0#32 ∧ den7.denEnv m' witEnv lkEnvFalseW) ∨ (rc = 2#32 ∧ m' = mInd))
        (fun _ _ _ _ => False) ∧
      (¬ S_addInd7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
        (fun _ _ => False) (fun _ _ _ _ => False)) ∧
      AddIndFaithfulB7 VBudget.empty S_addInd7 den7
        (SfIndDeclAt witRt [] 0 [witFalseIndType])
        Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType] ∧
      AddIndFaithfulB VBudget.empty S_addInd7 den7
        (SfIndDeclAt witRt [] 0 [witFalseIndType])
        Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType] ∧
      AddIndFaithfulP S_addInd7 den7 (SfIndDeclAt witRt [] 0 [witFalseIndType])
        Spec.VEnv.empty {} witRt 0#64 witEnv pDecl 0#64 [] 0 [witFalseIndType]
        (fun lkenv' =>
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop),
            AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
              (vd.addInduct Spec.VEnv.empty) ∧
            AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
            InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
            RespectsStdHooks (.induct vd)) ∧
      S_addInd7 (witRt, 0#64, witEnv, pDecl, 0#64, ()) mInd
        (fun (rc, ()) m' =>
          ((rc = 0#32 ∧ den7.denEnv m' witEnv lkEnvFalseW) ∨ (rc = 2#32 ∧ m' = mInd)) ∧
          (rc = 0#32 →
            ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
              den7.denEnv m' witEnv lkenv' ∧
              AddInduct {} Spec.VEnv.empty [] 0 [witFalseIndType] false lkenv'
                (vd.addInduct Spec.VEnv.empty) ∧
              AddInductDomainClosed {} lkenv' [witFalseIndType] ∧
              InductWFB InBound7 VBudget.empty Spec.VEnv.empty vd okInd ∧
              RespectsStdHooks (.induct vd)))
        (fun _ _ _ _ => False)) := by
  obtain ⟨m0, H0, pDecl, hD, hS0, hInv, hLoopB7, _, hCr⟩ :=
    wit_addIndLoop7_empty_heap_and_cr_zero_hyp
  obtain ⟨vd, okInd7, _, _, _, _, _, hOut, hOutB7, _, hCons, _, _⟩ :=
    wit_addIndLoop7_false_induct_step_zero_hyp
  exact ⟨⟨m0, H0, pDecl, hD, hS0, hInv, hLoopB7, hCr⟩,
    ⟨vd, okInd7, hOut, hOutB7, hCons⟩,
    wit_addIndLoop7_compiled_half_and_b7_zero_hyp⟩

end

/-! ## 5. Compile-Time `isForall = false` (0-Hypothesis!) Guard -/

#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``wit_addIndLoop7_empty_heap_and_cr_zero_hyp,
             ``wit_addIndLoop7_false_induct_step_zero_hyp,
             ``wit_addIndLoop7_compiled_half_and_b7_zero_hyp,
             ``nv_addIndLoop7_master_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 6. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 wit_addIndLoop7_empty_heap_and_cr_zero_hyp
#assert_std3 wit_addIndLoop7_false_induct_step_zero_hyp
#assert_std3 witFalseHeapDen
#assert_std3 witAddInd7Spec
#assert_std3 witAddInd7Spec_mono
#assert_std3 wit_addIndLoop7_compiled_half_and_b7_zero_hyp
#assert_std3 nv_addIndLoop7_master_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndLoop7Witness
