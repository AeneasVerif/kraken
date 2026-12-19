/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWitness
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 `0`-Hypothesis (`isForall = false`) 6-Layer Compiled + `TcSoundOpsBCast` Witness
(`SingleFile/UnivTcCbUnifiedWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`, `0` hypotheses!) concrete
finite-`Mem 64` non-vacuity certification for Wave-E5 `SF-E5-TcCbUnified`:

1. **`sfMaster_6layer_compiled_and_tcSoundOpsBCast_zero_hyp` (`0` hypotheses, `isForall = false`,
   verified at compile time!):**
   - **(0) Closed Zero-Mock Soundness & `34/34` Targets:**
     Proves `sfFullCompiledTcEnv_sound` (`1,225` entries / `614` unique fns),
     `sfMasterTcCbEnv_sound` (`725` unique real C0 fns across `sfMasterTcCbMod.fns`, `0` mocks,
     `0` shadowing!), `sfCbWrapperFns_disjoint_fullTc` (`t_kernel_rfl`), AND
     `sfMasterAll34Targets_mem_lkSfFullMod` + `sfMasterAll34Targets_mem_masterMod` (`34/34`
     Wave-E3 targets: `25` algebraic externs + `9` callback wrappers!).
   - **(1) ALL 6 Compiled Layers on ONE Shared Concrete Finite `m0 : Mem 64` inside Zero-Mock
     `Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv` (`Γrem := False`, `0` mocks, live
     Mode-V `hooks = sfuWitHooks ≠ 0#64`!):**
     - **Layer 1 (`SF-D3` / `SF-E1`):** `lk_tc_check_level` (`Level.zero`),
     - **Layer 2 (`AlgNatRec`):** `lk_nat_succ` (`0 → 1`), `lk_reduce_nat_binop` (`1 + 2 → 3`),
       `lk_tc_is_quot_name` (`.anonymous → 0#32`), `lk_expr_to_nat_val` (`Sort 0 → 0#64`),
     - **Layer 3 (`AlgExpr`):** `lk_level_mk_imax` (`imax 0 0 → 0`) + full 4-step chain
       `lk_tc_mk_dont_care` → `lk_expr_mk_bvar(0)` → `lk_expr_instantiate1(bvar 0, dontcare)` →
       `lk_expr_cheap_beta_reduce(dontcare)`,
     - **Layer 4 (`AlgLctx`):** real compiled `lk_lctx_mk_cdecl_fresh` pushing fresh `(fid0 :
       Sort 0)` onto `m0`'s live `LocalCtx` + `lkNameGenMem`, returning `LkLctxPushGeom` +
       `SfAlgLctxInvAt ... (VLCtx.empty.pushLam (some fid0) (.sort .zero))` + `LiveExprIn H' fv
       (.fvar fid0)`,
     - **Layer 5 (`AlgLevel`):** `lk_level_is_equivalent` (`0 ≡ 0`) & `lk_tc_level_list_equiv`
       (`[] ≡ []`),
     - **Layer 6 (`CbBridge`):** live post-`lk_sf_alloc_tc` `(tcL ≠ 0#64, cap = 128, m2s)`
       inhabiting `SfAssemblyInvLp0Diag` + real compiled `lk_sf_ad_check` on `m0` with live Mode-V
       `hooks = sfuWitHooks ≠ 0#64` (`0` mocks)!
   - **(2) Literal `TcSoundOpsBCast` on `SF-3a`'s Real `sfOpsLkHeapDenFramedWf` (`0` `→ False`
     smuggling!):**
     Lifts `SF-E3-CbBridge`'s zero-mock `SfCompiledCbBridgeH` into **`SfMasterCbBridgeH`** on
     `sfMasterTcCbClosedEnv sfCbWitRo Ψ` (with non-vacuous `(Γcb, Ψ)` and positive callability
     witnesses for all 4 `Ψ sfCbWitAddrs.{checkFn,ensureSortFn,isPropFn,isDefEqFn}`), fires
     **`sfMaster_tcSoundOpsBCast_of_compiled`** producing literal **`TcSoundOpsBCast`**, AND
     instantiates Obstruction 4 (`¬ SfAssemblyCallbackBridgeH ...`)!
   - **(3) Concrete `SfZeroAlgMetaInput` Inhabitation + Candid Structural-Wiring & Sharpness
     Obstructions:**
     - Concrete conditional `SfZeroAlgMetaInput` inhabitation (explicitly parameterized by the 4
       meta residuals `PiDomTransferCastB`, `forallE`-vs-`sort` disjointness, `CastBTypeTo13`, and
       `StrengthenLcUninh`) on non-empty `envMyIdOnly`/`budMyIdOnly` (`Sort 0..8`,
       `boundedHierarchy8`) AND `VEnv.empty`/`VBudget.top` (BOTH `Sort 0..8` AND unbounded
       `∀ Hsem : SemHierarchy (fun _ => True)`!),
     - Candidly labeled **abstract `Γtop` structural-wiring witness** (`SfZeroAlgRemExt` +
       `WhnfRecSpineMetaCastB`-free `21/21` `TcLowerDeepBetaSafeInvH`),
     - Candid `0`-hyp sharpness obstruction `obstruct_lamBetaSafeCastB_quot_sort8`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedWitness

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec (lkZoneCore_unpack lkZoneCore_pack)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkTwoZoneExtInv LkExtFramed
  lkExtFramed_empty)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Cert (envQuot)
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec (lkAccelHooksMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp (lkSfCtxMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (multiHeapInv_det_split)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (SfLowerCalleeEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcCaches sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
  (envOr sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState (sfu_checkLevel_ok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase (PiDomTransferCastB)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec (TcLowerDeepBetaSafeInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpWitness2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors (lkDontCareExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFresh
  (LkLctxPushGeom sfa_mkCdeclFresh_ok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
  (sfu_levelEquiv_twoZone_ok sfu_levelListEquiv_twoZone_ok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth (dDefault)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDefEq (CastBTypeTo13 StrengthenLcUninh)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicWitness
  (budMyIdOnly envMyIdOnly lkenvMyIdOnly)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObsSort8 (budQuot8Top)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBetaSafe
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitnessAux
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpWitness
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCbUnifiedWitness leaked arch imports: {arch.toList}"

private theorem witU_heap_props {pStr pNm pLp pSort pPi : BitVec 64} {H : LkHeapMap}
    (hH_pPi : H pPi = some (witCbPropPiObj pSort)) (hH_pSort : H pSort = some witCbSort0Obj)
    (hH_pLp : H pLp = some (witCbLpObj pNm)) (hH_pNm : H pNm = some (witCbNmObj pStr))
    (hH_pStr : H pStr = some witCbStrObj)
    (hH_cases : ∀ q o, H q = some o →
      (q = pPi ∧ o = witCbPropPiObj pSort) ∨ (q = pSort ∧ o = witCbSort0Obj) ∨
      (q = pLp ∧ o = witCbLpObj pNm) ∨ (q = pNm ∧ o = witCbNmObj pStr) ∨
      (q = pStr ∧ o = witCbStrObj)) :
    LkHeapTcWf 16 H ∧
    (∀ q o, H q = some o → LkObjCsSzWf o) ∧
    (∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100) ∧
    (∀ q o, H q = some o → o.hdr.tag ≠ 10#8) ∧
    (∀ ng : LkNameGenModel, LkHeapFVarsFreshForGen ng H) := by
  have hscNm : (scalarToBytes i64 (LkName.str .anonymous [117]).hash).length = 8 :=
    scalarToBytes_length i64 _
  have hscSort : (scalarToBytes i64 (LkExpr.sort .zero).data).length = 8 :=
    scalarToBytes_length i64 _
  have hscPi : (scalarToBytes i64 sfAsmPropPiExpr.data).length = 8 :=
    scalarToBytes_length i64 _
  have hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj, lkTagString]
  have hnd : LkHeapNoDanglingH H := fun q o hq c hc => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · simp only [witCbPropPiObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
      · exact Or.inr (Or.inr ⟨_, hH_pSort⟩)
    · simp only [witCbSort0Obj, LkObjPayload.children, List.mem_singleton] at hc
      subst hc; exact Or.inr (Or.inl (by decide))
    · simp only [witCbLpObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inr ⟨_, hH_pNm⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [witCbNmObj, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      rcases hc with rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨_, hH_pStr⟩)
    · simp [witCbStrObj, LkObjPayload.children] at hc
  have htc : LkHeapTcWf 16 H := by
    refine ⟨(fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
      hnd, fun q e he => ?_⟩
    have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H q e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ 16 ∧
        UnivTcCicRuntimeWpBase.LkExprEmptyMData e := by
      intro e; induction e with
      | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
        intro _ _; exact ⟨Nat.zero_le _, trivial⟩
      | app _ _ ihf iha =>
        intro _ ⟨fp, ap, _, hf, ha⟩; exact ⟨Nat.zero_le _, ⟨(ihf fp hf).2, (iha ap ha).2⟩⟩
      | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
        intro _ ⟨_, dp, bp, _, _, hd, hb⟩
        exact ⟨Nat.zero_le _, ⟨(ihd dp hd).2, (ihb bp hb).2⟩⟩
      | letE _ _ _ _ _ iht ihv ihb =>
        intro _ ⟨_, tp, vp, bp, _, _, ht', hv', hb'⟩
        exact ⟨Nat.zero_le _, ⟨(iht tp ht').2, (ihv vp hv').2, (ihb bp hb').2⟩⟩
      | proj _ _ _ ih =>
        intro _ ⟨_, _, ep, _, _, _, he'⟩; exact ⟨Nat.zero_le _, (ih ep he').2⟩
      | mdata _ _ _ =>
        intro q ⟨_, _, hc, _, _⟩; exfalso
        rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
        · exact hNoMData q o ho (by apply BitVec.eq_of_toNat_eq; simpa [lkExprTag] using htag)
        · cases hp
    exact hgo e q he
  have hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o := fun q o hq objs sc hpy => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbPropPiObj, hscPi], by simp [witCbPropPiObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbSort0Obj, hscSort], by decide⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbLpObj], by simp [witCbLpObj]⟩
    · injection hpy with h1 h2; subst h1; subst h2
      exact ⟨by simp [witCbNmObj, hscNm], by simp [witCbNmObj]⟩
    · cases hpy
  have hRc : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100 := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨by simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj],
             by simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj]⟩
  have hNoFvar : ∀ ng : LkNameGenModel, LkHeapFVarsFreshForGen ng H := by
    intro ng p eE he k
    have hgo : ∀ (e : LkExpr) (q : BitVec 64), LiveExprIn H q e →
        UnivTcInferCoreWpBase2.lkExprNoFVar (lkNgenAt ng k) e := by
      intro e; induction e with
      | bvar _ | mvar _ | sort _ | const _ _ | lit _ => intro _ _; trivial
      | fvar _ =>
        intro q ⟨_, ⟨_, _, htr⟩, _⟩
        rcases htr with ⟨o, ho, htag, hoth, _⟩ | ⟨_, hp, _⟩
        · rcases hH_cases q o ho with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
            simp [witCbPropPiObj, witCbSort0Obj, witCbLpObj, witCbNmObj, witCbStrObj,
              lkTagString] at htag hoth
        · cases hp
      | app _ _ ihf iha =>
        intro _ ⟨fp, ap, _, hf, ha⟩; exact ⟨ihf fp hf, iha ap ha⟩
      | lam _ _ _ _ ihd ihb | forallE _ _ _ _ ihd ihb =>
        intro _ ⟨_, dp, bp, _, _, hd, hb⟩; exact ⟨ihd dp hd, ihb bp hb⟩
      | letE _ _ _ _ _ iht ihv ihb =>
        intro _ ⟨_, tp, vp, bp, _, _, ht', hv', hb'⟩
        exact ⟨iht tp ht', ihv vp hv', ihb bp hb'⟩
      | proj _ _ _ ih => intro _ ⟨_, _, ep, _, _, _, he'⟩; exact ih ep he'
      | mdata _ _ ih => intro _ ⟨_, ep, _, _, he'⟩; exact ih ep he'
    exact hgo eE p he
  exact ⟨htc, hcs0, hRc, hNoMData, hNoFvar⟩

private theorem witU_lowerCalleeEnv_master (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    SfLowerCalleeEnv (sfMasterTcCbClosedEnv ro Ψ) Ψ :=
  let hLow := (sfAssemblyCore_compiledCalleeEnv Ψ).hLower
  let hL : ∀ {nm as bs} {S : Spec as bs},
      (sfAssemblyCoreCompiledEnv Ψ).Has nm S → (sfMasterTcCbClosedEnv ro Ψ).Has nm S :=
    fun h xs m Q X hs =>
      sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv _ _ _ xs m Q X
        (sfAssemblyCore_lift_full h xs m Q X hs)
  { hSetErr := hL hLow.hSetErr, hSyncEnv := hL hLow.hSyncEnv, hIsEager := hL hLow.hIsEager
    hToProj := hL hLow.hToProj, hChkNat := hL hLow.hChkNat, hChkLvl := hL hLow.hChkLvl
    hBoolT := hL hLow.hBoolT, hNatZ := hL hLow.hNatZ, hNatS := hL hLow.hNatS
    hUnfold := hL hLow.hUnfold, hSfUnfold := hL hLow.hSfUnfold, hQuot := hL hLow.hQuot
    hSfQuot := hL hLow.hSfQuot, hStrOfList := hL hLow.hStrOfList
    hStrToCtor := hL hLow.hStrToCtor, hLitTy := hL hLow.hLitTy, hMapIns := hL hLow.hMapIns
    hMapFind := hL hLow.hMapFind, hPsetIns := hL hLow.hPsetIns, hPsetCont := hL hLow.hPsetCont
    hIsLet := hL hLow.hIsLet, hFindFvar := hL hLow.hFindFvar, hCtorGet := hL hLow.hCtorGet
    hWhnfFvar := hL hLow.hWhnfFvar, hAccel := hL hLow.hAccel }

/-- Layer 6 helper (`CbBridge`): on `witCb_9reg_state_with_mh`'s `m0`, constructs live
post-`lk_sf_alloc_tc` `(tcL ≠ 0#64, cap = 128, m2s)` inhabiting `SfAssemblyInvLp0Diag` +
Obstruction 1 (`¬ SfAssemblyInvH`), and executes real compiled `lk_sf_ad_check` inside zero-mock
`sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv` with live Mode-V `hooks = sfuWitHooks ≠ 0#64`!
-/
private theorem witU_layer6_on_m0
    {pStr pNm pLp pSort pPi pMapBuf pIoBuf pPsetBuf : BitVec 64}
    {H : LkHeapMap} {regs : List RegionEntry} {m0 : Mem 64}
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hM0 : pMapBuf ≠ 0#64) (hI0 : pIoBuf ≠ 0#64) (hQ0 : pPsetBuf ≠ 0#64)
    (hNoOom120 : ¬ MultiMayOom regs 120)
    (hH_pSort : H pSort = some witCbSort0Obj) (hwfH : LkHeapWf H)
    (htcH : LkHeapTcWf 16 H) (hcs0H : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBndH : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMDataH : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hOkH : ∀ q o, H q = some o → witCbObjPayOk pStr pNm pSort o)
    (hrcH : LkRcInv H (fun p =>
      (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) p + 0 + rcUnit pNm p) +
        rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) p))
    (hRliveH : ∀ p, rcSupp (fun q =>
      (sfTcCachesMapRc (witCbInitCaches pMapBuf pIoBuf pPsetBuf) q + 0 + rcUnit pNm q) +
        rcFull (rcUnit pLp) (rcAdd1 (rcUnit pPi) pSort) q) p → LkLiveObjAtH H p)
    (hLiveNmH : LiveNameIn H pNm (.str .anonymous [117]))
    (hMh0 : ∃ live0 Rmh, (MultiHeapInv sfuWitRt regs live0 ⋆ Rmh) m0)
    (hm0 : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
       (((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128) ⋆
     lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆
     lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
       sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
       sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
     cell (t := i32) sfCbWitErr 0#32 ⋆
     lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
       0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64 ⋆
     lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
     cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
     (witCbInitCaches pMapBuf pIoBuf pPsetBuf).mem sfuWitSt ⋆
     cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
     lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64) m0) :
    let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    ∃ (tcL : BitVec 64) (htc8L : tcL + 8#64 ≠ 0#64) (m2s : Mem 64) (F_base : Mem 64 → Prop),
      let cfgL : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                    envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                    M := 16, tc8Ne := htc8L, rtNe := by decide },
          R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
      let FrL : SfAssemblyFrame :=
        ⟨⟨AllocMap.empty.insert tcL 128,
          region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
         none⟩
      tcL ≠ 0#64 ∧
      SfAssemblyInvLp0Diag cfgL sfMissCodeSpecEnv H H FrL .empty [] 100 m2s ∧
      ¬ SfAssemblyInvH cfgL sfMissCodeSpecEnv H FrL .empty [] 100 m2s ∧
      Γ "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0
        (fun (raw, ()) m4 =>
          ∃ (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64),
            BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H' ∧
            (raw ≠ 0#64 → FreshOwnedH H H' (fun p => p = pSort ∨ p = 1#64) raw ∧
              TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
                (fun _ => 0) H' .empty (.sort .zero) raw) ∧
            (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
               (allocMapUnion cs.bufLive AllocMap.empty) ⋆
             cell (t := i32) sfCbWitErr errW ⋆
             lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
             cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
             cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) ngP ngI ⋆
             cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
             lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
             (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
               SfUnifiedHooksMem
                 ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                              envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                              natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
                    R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
                   SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
                     (fun _ => 0) (fun _ => True))
                 sfMissCodeSpecEnv mH) ⋆
             F_base) m4)
        (fun _ _ _ _ => False) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
  let HooksMem : Mem 64 → Prop :=
    lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64
  let F_base : Mem 64 → Prop :=
    lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
      sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
      sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
    lkTypeCheckerMem sfuWitTc sfuWitSt 1#64 0#64 0#64 0#32 0#32 1#64 0#64 100#64 100#64
      0#32 0#32 0#64 0#64 0#64 sfuWitHooks 1024#64
  have hBuf3Eq : allocMapUnion cs0.bufLive AllocMap.empty =
      ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128 := by
    funext q; simp only [allocMapUnion, cs0, witCbInitCaches, witCbInitMap, witCbInitPset,
      sfuWitEmptyMap, sfuWitEmptyPset, SfTcCaches.bufLive, hM0, hI0, hQ0, AllocMap.empty,
      ↓reduceIte, AllocMap.insert]
    by_cases h1 : q = pPsetBuf
    · subst h1; simp
    · by_cases h2 : q = pIoBuf
      · subst h2; simp [h1]
      · by_cases h3 : q = pMapBuf
        · subst h3; simp [h1, h2]
        · simp [h1, h2, h3]
  have hEnvCov : ∀ mE, lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 mE →
      lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty mE := fun mE hmE => by
    have h1 := sfCb_lkEnvBlock_to_verCov (H := H) (R_env := rcUnit pLp) (envPtr := sfuWitEnvP)
      (es := 0#64) (cap := 0#64) (len := 0#64) (tomb := 0#64) (ver := 0#64) (upGen := 0#64)
      (qi := 0#32) (tl := 0#32) (slots := []) (lkenv := lkEnvEmpty)
      (by decide) rfl rfl rfl (fun h => absurd rfl h) (fun _ h => by cases h)
      (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h) (fun _ h => by cases h)
      (by rw [ite_eq_left rfl, sep_emp]; exact hmE)
    rw [ite_eq_left rfl, sep_emp] at h1; exact h1
  have hm0Pack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
       (allocMapUnion cs0.bufLive AllocMap.empty) ⋆
     cell (t := i32) sfCbWitErr 0#32 ⋆
     lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
     cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
     cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
     cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
     lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base) m0 := by
    rw [hBuf3Eq]
    have h1 := sep_mono hEnvCov (by fperm hm0 :
      (lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _) m0)
    dsimp only [cs0, HooksMem, F_base]; fperm h1
  have hTc8OfAl : ∀ (tc : BitVec 64), tc.toNat % 16 = 0 → tc + 8#64 ≠ 0#64 := fun tc hal h0 => by
    have h1 := congrArg BitVec.toNat h0
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have hlt := tc.isLt; omega
  have hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (htcAl : tc.toNat % 16 = 0)
      (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
      (_hA0 : AllocMap.empty tc = none) (hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         ((allocMapUnion cs0.bufLive AllocMap.empty).insert tc cap) ⋆
       lkTypeCheckerMem tc sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64
         (if (100#64 : BitVec 64) = 0#64 then 4096#64 else 100#64)
         (if (100#64 : BitVec 64) = 0#64 then 100000000#64 else 100#64)
         0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
       lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
       cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
       cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
       cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
       lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg' : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
            (fun _ => 0) (fun _ => True) :=
          { base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                      envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                      natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
            R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
        let Fr' : SfAssemblyFrame :=
          ⟨⟨AllocMap.empty.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
            (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg' sfMissCodeSpecEnv H H Fr' .empty [] k m2 := by
    intro tc cap _ htcAl _ _ _ hCs0Tc m2 hm2
    refine ⟨hTc8OfAl tc htcAl, 100, witCb_mk_lp0_diag (fl := 100#64) (err := 0#32)
      (hTc8OfAl tc htcAl) hCs0Tc rfl (by decide) hwfH htcH.2.1 hOkH hcs0H hrcH hRliveH
      (witCb_initCaches_wf hM0 hI0 hQ0) hLiveNmH (sfDiagDropSafe_zero H) ?_⟩
    rw [ite_eq_right (by decide : (100#64 : BitVec 64) ≠ 0#64),
      ite_eq_right (by decide : (100#64 : BitVec 64) ≠ 0#64)] at hm2
    exact hm2
  let Tail0 : Mem 64 → Prop :=
    cell (t := i32) sfCbWitErr 0#32 ⋆
    lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
    cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
    cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) pNm 0#64 ⋆
    cs0.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
    lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆ HooksMem ⋆ F_base
  have ⟨hDisjP0, hCore0Z⟩ := sep_pure_l.mp
    (by dsimp only [Tail0]; fperm hm0Pack :
      (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty (allocMapUnion cs0.bufLive AllocMap.empty) ⋆
        Tail0) m0)
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack
    (by fperm hCore0Z : (LkZoneCoreInv sfuWitRt H [] LkHeapMap.empty 0
      (allocMapUnion cs0.bufLive AllocMap.empty) 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ Tail0)) m0)
  have hRegsEq : w0.regs = regs := by
    obtain ⟨_, _, hmMh⟩ := hMh0
    obtain ⟨R1, hR1⟩ : ∃ R1, (MultiHeapInv sfuWitRt w0.regs w0.live ⋆ R1) m0 :=
      ⟨_, by dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW0; fperm hmW0⟩
    obtain ⟨mA1, mB1, hu1, hd1, hA1, _⟩ := sep_iff.mp hR1
    obtain ⟨mA2, mB2, hu2, hd2, hA2, _⟩ := sep_iff.mp hmMh
    exact (multiHeapInv_det_split
      (sep_iff.mpr ⟨mA1, mB1, hu1, hd1, hA1, rfl⟩)
      (sep_iff.mpr ⟨mA2, mB2, hu2, hd2, hA2, rfl⟩)).1
  obtain ⟨tcL, regs', m1s, htcL0, htcLAl, hLiveNone, _, hm1s⟩ :=
    witCb_malloc120_of_noOom (hRegsEq ▸ hNoOom120)
      (by dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem] at hmW0; fperm hmW0)
  have hCs0TcL : cs0.bufLive tcL = none := by
    cases h : cs0.bufLive tcL with
    | none => rfl
    | some c =>
      have hu : (allocMapUnion cs0.bufLive AllocMap.empty) tcL = some c := by
        simp [allocMapUnion, h]
      have hlv := w0.extra tcL c hu; rw [hLiveNone] at hlv; cases hlv
  have hSplit128 : region tcL 128 = (region tcL 120 ⋆ region (tcL + 120#64) (128 - 120)) :=
    (region_merge_eq (by decide : 120 + (128 - 120) = 128) (by decide)).symm
  rw [hSplit128] at hm1s
  obtain ⟨mTcL, hTcLMem, hTcLReg⟩ := witCb_dynTc_mem_ok tcL
  obtain ⟨m2s, hm2s⟩ := witCb_region_replace_w (by fperm hm1s : (region tcL 120 ⋆ _) m1s)
    mTcL hTcLMem hTcLReg
  have hm2Pack : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
       ((allocMapUnion cs0.bufLive AllocMap.empty).insert tcL 128) ⋆
     lkTypeCheckerMem tcL sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64
       0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
     region (tcL + 120#64) (128 - 120) ⋆ Tail0) m2s := by
    let w2 : Runtime.ProofsLeanObjDec.LkZoneCoreData sfuWitRt H [] LkHeapMap.empty 0
        ((allocMapUnion cs0.bufLive AllocMap.empty).insert tcL 128) 0 :=
      { regs := regs', live := w0.live.insert tcL 128, rm := w0.rm, addrs := w0.addrs,
        dsRest := w0.dsRest, dsCapBytes := w0.dsCapBytes, nd := w0.nd, qnd := w0.qnd,
        disjHQ := w0.disjHQ, domH := w0.domH, domQ := w0.domQ, delLen := w0.delLen,
        delLe := w0.delLe, hMinCap := w0.hMinCap, liveObjs := w0.liveObjs, cap0 := w0.cap0,
        capPos := fun hpos => by
          have hp0 := w0.capPos hpos
          have hne : w0.rm.delStack ≠ tcL := fun he => by
            rw [he, hLiveNone] at hp0; cases hp0.2.1
          exact ⟨hp0.1, by simp [AllocMap.insert, hne, hp0.2.1], hp0.2.2⟩,
        extra := fun p c hp => by
          by_cases hpt : p = tcL
          · subst hpt; simp only [AllocMap.insert, ↓reduceIte, Option.some.injEq] at hp ⊢; exact hp
          · simp only [AllocMap.insert, hpt, ↓reduceIte] at hp ⊢; exact w0.extra p c hp,
        objWf := fun p o hp => by
          have ho := w0.objWf p o hp
          have hpne : p ≠ tcL := fun he => by subst he; rw [hLiveNone] at ho; cases ho.2.2.2.2.1
          exact ⟨ho.1, ho.2.1, ho.2.2.1, ho.2.2.2.1, by simp [AllocMap.insert, hpne, ho.2.2.2.2.1],
            ho.2.2.2.2.2.1, fun mpD lcap hmp => by
              have hmp' := ho.2.2.2.2.2.2 mpD lcap hmp
              have hne : mpD ≠ tcL := fun he => by subst he; rw [hLiveNone] at hmp'; cases hmp'.2.2
              exact ⟨hmp'.1, hmp'.2.1, by simp [AllocMap.insert, hne, hmp'.2.2]⟩⟩,
        liveDom := fun p => by
          by_cases hpt : p = tcL
          · subst hpt
            exact ⟨fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨128, by simp [AllocMap.insert]⟩))),
              fun _ => ⟨128, by simp [AllocMap.insert]⟩⟩
          · simp only [AllocMap.insert, hpt, ↓reduceIte]; exact w0.liveDom p }
    have hCore2 := lkZoneCore_pack w2
      (by dsimp only [Runtime.ProofsLeanObjDec.LkZoneCoreData.mem]; fperm hm2s)
    have h2E : (LkTwoZoneExtInv sfuWitRt H LkPersistMap.empty
         ((allocMapUnion cs0.bufLive AllocMap.empty).insert tcL 128) ⋆
       (lkTypeCheckerMem tcL sfuWitSt 1#64 0#64 0#64 1#32 0#32 0#64 0#64 100#64 100#64
          0#32 0#32 0#64 0#64 0#64 sfuWitHooks 134217728#64 ⋆
        region (tcL + 120#64) (128 - 120) ⋆ Tail0)) m2s :=
      sep_pure_l.mpr ⟨hDisjP0, by dsimp only [Tail0]; fperm hCore2⟩
    fperm h2E
  have htc8L : tcL + 8#64 ≠ 0#64 := hTc8OfAl tcL htcLAl
  let cfgL : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
      (fun _ => 0) (fun _ => True) :=
    { base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                M := 16, tc8Ne := htc8L, rtNe := by decide },
      R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
  let FrL : SfAssemblyFrame :=
    ⟨⟨AllocMap.empty.insert tcL 128,
      region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
      (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩, none⟩
  have hInv2 : SfAssemblyInvLp0Diag cfgL sfMissCodeSpecEnv H H FrL .empty [] 100 m2s :=
    witCb_mk_lp0_diag (fl := 100#64) htc8L hCs0TcL rfl (by decide) hwfH htcH.2.1 hOkH hcs0H hrcH
      hRliveH (witCb_initCaches_wf hM0 hI0 hQ0) hLiveNmH (sfDiagDropSafe_zero H)
      (by dsimp only [Tail0] at hm2Pack; fperm hm2Pack)
  have hObs1 := obstruct_lkTcInit_lparams_zero_not_sfAssemblyInvH cfgL sfMissCodeSpecEnv H FrL
    .empty [] 100 m2s ⟨_, by unfold lkTypeCheckerMem at hm2Pack; fperm hm2Pack⟩
  refine ⟨tcL, htc8L, m2s, F_base, htcL0, hInv2, hObs1,
    sfCbFullEnv_sub_master sfCbWitRo sfMissCodeSpecEnv sfMasterBotRemEnv _ _ _ _ _ _ _ ?_⟩
  exact sfCb_real_ad_check_of_bundle
    (InBound := fun k => k ≤ 8) (bud := VBudget.top) (env := VEnv.empty) (oc := oc)
    (lkenv := lkEnvEmpty) (v := fun _ => 0) (okV := fun _ => True)
    (ro := sfCbWitRo) (Ψ := sfMissCodeSpecEnv) (Γalg := witCbBotAlgEnv)
    (rt := sfuWitRt) (pool := 0#64) (st := sfuWitSt) (envP := sfuWitEnvP) (envVer := 0#64)
    (ctx := sfCbWitCtx) (hooks := sfuWitHooks) (mrd := 100#64) (fuel := 100#64)
    (outErr := sfCbWitErr) (le := 0#32) (pad := 0#32) (safety := 1#32) (oldErr := 0#32)
    (natMax := 134217728#64) (M := 16) (R_env := rcUnit pLp)
    (H := H) (S := fun p => p = pSort ∨ p = 1#64) (A_base := AllocMap.empty)
    (HooksMem := HooksMem) (F_base := F_base) (lps := []) (e := pSort) (lp := 1#64)
    (eE := .sort .zero) (cs0 := cs0) (ngPfx0 := pNm) (ngIdx0 := 0#64) (m := m0)
    (X := fun _ _ _ _ => False)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (lkExtFramed_empty F_base) hEnter
    (fun tc cap _ _ _ _ _ hCs0Tc htc8 k m2 hm2 hInvIn =>
      witCb_hcheck_sort0 hE0 hEns hM0 hI0 hQ0 hH_pSort hwfH htcH hcs0H hRcBndH hNoMDataH hOkH
        hrcH hRliveH hLiveNmH hCs0Tc htc8 hm2 hInvIn)
    hm0Pack
    (fun mOom hmOom => by
      have hHks := sep_mono (P' := fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
          SfUnifiedHooksMem
            ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                         envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                         natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
               R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
              SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
                (fun _ => 0) (fun _ => True))
            sfMissCodeSpecEnv mH)
        (fun mH hmH => ⟨tcL, htc8L, Or.inr ⟨show sfuWitHooks ≠ 0#64 by decide, 0x90000#64, 0#64,
          0#32, 1#32, 0#64, 0#64, 0#64, hmH,
          sfUnifiedModeVAccelSound_miss_witness _ (show sfuWitHooks ≠ 0#64 by decide)⟩⟩)
        (by fperm hmOom : (HooksMem ⋆ _) mOom)
      exact ⟨15#32, H, cs0, pNm, 0#64, borrowStepH_of_heapExt (LkHeapExt.refl H),
        fun h => absurd rfl h, by fperm hHks⟩)
    (fun raw errW H' cs ngP ngI m4 hbr hok hm4 => ⟨errW, H', cs, ngP, ngI, hbr, hok, hm4⟩)

/-- Part (1) helper: executes ALL 6 compiled layers (`SF-D3` + `AlgNatRec` + `AlgExpr` + `AlgLctx`
+ `AlgLevel` + `CbBridge` live post-`lk_sf_alloc_tc` + live Mode-V `lk_sf_ad_check`) on ONE shared
concrete finite `m0 : Mem 64` inside zero-mock `sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv`!
-/
private theorem witU_all6layers_on_shared_m0 :
    let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    ∃ (pLp pSort tcL : BitVec 64) (htc8L : tcL + 8#64 ≠ 0#64) (H : LkHeapMap)
      (R0 : BitVec 64 → Nat) (m0 m2s : Mem 64) (F_base : Mem 64 → Prop),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                    envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                    natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide },
          R_env := rcUnit pLp, envPNe := by decide }
      let Ffr : Mem 64 → Prop :=
        lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
          sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
          sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
        (cell (t := i32) sfCbWitErr 0#32 ⋆
         lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32)
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, Ffr⟩, none⟩
      let ng0 : LkNameGenModel := ⟨.str .anonymous [117], 0⟩
      let fid0 := (lkNgenNextPure ng0).1
      let cfgL : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                    envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                    M := 16, tc8Ne := htc8L, rtNe := by decide },
          R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
      let FrL : SfAssemblyFrame :=
        ⟨⟨AllocMap.empty.insert tcL 128,
          region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
         none⟩
      SfAssemblyInvH cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 ∧
      SfAssemblyInvHCore cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 ∧
      SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng0 H (R0, AllocMap.empty, Ffr)
        .empty [] 100 m0 ∧
      Γ "lk_tc_check_level" [i64, i64] [i32] (sfuWitTc, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
            .empty [] 100 m' ∧
          (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u'))
        (fun _ _ _ _ => False) ∧
      Γ "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧ r = lkBox 1#64 ∧
          SfUnifiedTcInvAtLe cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if r = 0#64 then R0 else rcAdd1 R0 r, AllocMap.empty, Ffr) .empty [] 100 m' ∧
          LiveNatIn H' r 1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (res, ()) m' => ∃ H',
          SfAssemblyInvHCoreLe cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
          (res ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' res (.lit (.natVal 3))))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_quot_name" [i64] [i32] (1#64, ()) m0
        (fun (r, ()) m' => r = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_expr_to_nat_val" [i64] [i64] (pSort, ()) m0
        (fun (val, ()) m' => val = 0#64 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_level_mk_imax" [i64, i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
          SfAssemblyInvHCore cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
          (r ≠ 0#64 → LiveLevelIn H' r .zero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_mk_dont_care" [i64] [i64] (sfuWitRt, ()) m0
        (fun (rDc, ()) m1 => ∃ H1, H ⊆_heap H1 ∧
          SfAssemblyInvHCore cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (rDc ≠ 0#64 →
            LiveExprIn H1 rDc lkDontCareExpr ∧
            Γ "lk_expr_mk_bvar" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m1
              (fun (rBv, ()) m2 => ∃ H2, H1 ⊆_heap H2 ∧
                SfAssemblyInvHCore cfg sfMissCodeSpecEnv H2 Fr0 .empty [] 100 m2 ∧
                (rBv ≠ 0#64 →
                  Γ "lk_expr_instantiate1" [i64, i64, i64] [i64] (sfuWitRt, rBv, rDc, ()) m2
                    (fun (rInst, ()) m3 => ∃ H3, H2 ⊆_heap H3 ∧
                      SfAssemblyInvHCore cfg sfMissCodeSpecEnv H3 Fr0 .empty [] 100 m3 ∧
                      (rInst ≠ 0#64 →
                        LiveExprIn H3 rInst lkDontCareExpr ∧
                        Γ "lk_expr_cheap_beta_reduce" [i64, i64] [i64] (sfuWitRt, rInst, ()) m3
                          (fun (rB, ()) m4 => ∃ H4, H3 ⊆_heap H4 ∧
                            SfAssemblyInvHCore cfg sfMissCodeSpecEnv H4 Fr0 .empty [] 100 m4 ∧
                            (rB ≠ 0#64 → LiveExprIn H4 rB lkDontCareExpr))
                          (fun _ _ _ _ => False)))
                    (fun _ _ _ _ => False)))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1,
          (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
            (R0, AllocMap.empty, Ffr) .empty [] 100 m1) ∧
          (fv ≠ 0#64 → ∃ head head' dp fidp ngPfx,
            LkLctxPushGeom H H1 head head' dp fv fidp ngPfx ∧
            LiveExprIn H1 fv (.fvar fid0) ∧
            SfAlgLctxInvAt cfg sfMissCodeSpecEnv
              (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
              (lkNgenNextPure ng0).2 H1 (rcAdd1 R0 fv, AllocMap.empty, Ffr)
              (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m1))
        (fun _ _ _ _ => False) ∧
      Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
            .empty [] 100 m' ∧
          (r = 1#32 ∨ r = 2#32))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_level_list_equiv" [i64, i64, i64] [i32] (sfuWitTc, 1#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
            .empty [] 100 m' ∧
          (r = 1#32 → VLevel.ListEquiv [] []))
        (fun _ _ _ _ => False) ∧
      tcL ≠ 0#64 ∧
      SfAssemblyInvLp0Diag cfgL sfMissCodeSpecEnv H H FrL .empty [] 100 m2s ∧
      ¬ SfAssemblyInvH cfgL sfMissCodeSpecEnv H FrL .empty [] 100 m2s ∧
      Γ "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0
        (fun (raw, ()) m4 =>
          ∃ (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64),
            BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H' ∧
            (raw ≠ 0#64 → FreshOwnedH H H' (fun p => p = pSort ∨ p = 1#64) raw ∧
              TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
                (fun _ => 0) H' .empty (.sort .zero) raw) ∧
            (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
               (allocMapUnion cs.bufLive AllocMap.empty) ⋆
             cell (t := i32) sfCbWitErr errW ⋆
             lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
             cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
             cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) ngP ngI ⋆
             cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
             lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
             (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
               SfUnifiedHooksMem
                 ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                              envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                              natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
                    R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
                   SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
                     (fun _ => 0) (fun _ => True))
                 sfMissCodeSpecEnv mH) ⋆
             F_base) m4)
        (fun _ _ _ _ => False) := by
  let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  have hSubComp : EnvSub (sfFullCompiledTcEnv sfMissCodeSpecEnv) Γ :=
    sfFullCompiledTcEnv_sub_master sfCbWitRo sfMissCodeSpecEnv sfMissCodeSpecEnv_mono
      sfMasterBotRemEnv
  obtain ⟨pStr, pNm, pLp, pSort, pPi, pMapBuf, pIoBuf, pPsetBuf, H, regs, m0,
    hS0, hSns, hN0, hNns, hNS, hL0, hLns, hLS, hLN, hE0, hEns, _, hES, hEN, hEL,
    hP0, hPns, hPS, hPN, hPL, hPE,
    hM0, hMS, hMN, hML, hME, hMP, hI0, hIS, hIN, hIL, hIE, hIP, hIM,
    hQ0, hQS, hQN, hQL, hQE, hQP, hQM, hQI, hNoOom120,
    hH_pPi, hH_pSort, hH_pLp, hH_pNm, hH_pStr, hH_cases, hwfH, _, hMh0, hm0⟩ :=
    witCb_9reg_state_with_mh
  obtain ⟨htcH, hcs0H, hRcBndH, hNoMDataH, hFreshH⟩ :=
    witU_heap_props hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases
  have hOkH : ∀ q o, H q = some o → witCbObjPayOk pStr pNm pSort o := fun q o hq => by
    rcases hH_cases q o hq with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  obtain ⟨hrcH, hRliveH, hLiveNmH⟩ := witCb_base_rc_and_nm (pMapBuf := pMapBuf) (pIoBuf := pIoBuf)
    (pPsetBuf := pPsetBuf) hS0 hSns hN0 hNns hNS hL0 hLns hLS hLN hE0 hEns hES hEN hEL
    hP0 hPns hPS hPN hPL hPE hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases
  let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
      (fun _ => 0) (fun _ => True) :=
    { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16,
                rtNe := by decide, tc8Ne := by decide },
      R_env := rcUnit pLp, envPNe := by decide }
  let Ffr : Mem 64 → Prop :=
    lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
      sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
      sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
    (cell (t := i32) sfCbWitErr 0#32 ⋆
     lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32)
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, Ffr⟩, none⟩
  let ng0 : LkNameGenModel := ⟨.str .anonymous [117], 0⟩
  have hInvAsm : SfAssemblyInvH cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 :=
    witCb_assembly_inv_of_state hS0 hSns hN0 hNns hNS hL0 hLns hLS hLN hE0 hEns hES hEN hEL
      hP0 hPns hPS hPN hPL hPE hM0 hMS hMN hML hME hMP hI0 hIS hIN hIL hIE hIP hIM
      hQ0 hQS hQN hQL hQE hQP hQM hQI hH_pPi hH_pSort hH_pLp hH_pNm hH_pStr hH_cases hwfH
      (fun cfg' hhk mH hmH =>
        Or.inr ⟨by rw [hhk]; decide, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64,
          hhk.symm ▸ hmH, sfUnifiedModeVAccelSound_miss_witness cfg' (by rw [hhk]; decide)⟩)
      (by dsimp only [Ffr]; fperm hm0)
  let R0 : BitVec 64 → Nat := rcAdd1 (rcUnit pPi) pSort
  have hLctxInv0 : SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng0 H
      (R0, AllocMap.empty, Ffr) .empty [] 100 m0 := by
    let cs0 := witCbInitCaches pMapBuf pIoBuf pPsetBuf
    let dyn0 : UnivTcCicEnvWpInv.SfTcDyn :=
      ⟨1#64, 0#64, 0#32, 1#64, 0#64, 100#64, 100#64, 0#32, 0#32, 0#64, 0#64, 0#64⟩
    have hBuf3 : allocMapUnion cs0.bufLive AllocMap.empty =
        ((AllocMap.empty.insert pMapBuf 96).insert pIoBuf 96).insert pPsetBuf 128 := by
      funext q; simp only [allocMapUnion, cs0, witCbInitCaches, witCbInitMap, witCbInitPset,
        sfuWitEmptyMap, sfuWitEmptyPset, SfTcCaches.bufLive, hM0, hI0, hQ0, AllocMap.empty,
        ↓reduceIte, AllocMap.insert]
      by_cases h1 : q = pPsetBuf
      · subst h1; simp
      · by_cases h2 : q = pIoBuf
        · subst h2; simp [h1]
        · by_cases h3 : q = pMapBuf
          · subst h3; simp [h1, h2]
          · simp [h1, h2, h3]
    have hrc1 : LkRcInv H (fun p =>
        (rcUnit 1#64 p + rcUnit pNm p + sfTcCachesMapRc cs0 p + (fun _ => 0) p) +
          rcFull cfg.R_env R0 p) := by
      obtain ⟨addrs, hndA, hdomA, haccA⟩ := hrcH
      refine ⟨addrs, hndA, hdomA, fun p o hp => ?_⟩
      have hpNe1 : p ≠ 1#64 := fun h1 => by subst h1; exact absurd (hwfH 1#64 o hp).2 (by decide)
      have hEqAt : (rcUnit 1#64 p + rcUnit pNm p + sfTcCachesMapRc cs0 p + (fun _ => 0) p) +
          rcFull cfg.R_env R0 p =
        (sfTcCachesMapRc cs0 p + 0 + rcUnit pNm p) + rcFull (rcUnit pLp) R0 p := by
        have hrc0 : rcUnit 1#64 p = 0 := by unfold rcUnit; rw [ite_eq_right hpNe1]
        rw [hrc0]; dsimp only [cfg]; omega
      dsimp only; rw [hEqAt]; exact haccA p o hp
    have hRlive1 : ∀ p, rcSupp (fun q =>
        (rcUnit 1#64 q + rcUnit pNm q + sfTcCachesMapRc cs0 q + (fun _ => 0) q) +
          rcFull cfg.R_env R0 q) p → LkLiveObjAtH H p := by
      intro p hp
      by_cases hp1 : p = 1#64
      · subst hp1; exact Or.inr (Or.inl (by decide))
      · apply hRliveH p; unfold rcSupp at hp ⊢; dsimp only at hp ⊢
        have hrc0 : rcUnit 1#64 p = 0 := by unfold rcUnit; rw [ite_eq_right hp1]
        rw [hrc0] at hp; dsimp only [cfg, R0, cs0] at hp; omega
    have hEnvCov0 : ∀ mE, lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 mE →
        lkEnvLiveMemVerCov H (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty mE := fun mE hmE => by
      have h1 := sfCb_lkEnvBlock_to_verCov (H := H) (R_env := rcUnit pLp) (envPtr := sfuWitEnvP)
        (es := 0#64) (cap := 0#64) (len := 0#64) (tomb := 0#64) (ver := 0#64) (upGen := 0#64)
        (qi := 0#32) (tl := 0#32) (slots := []) (lkenv := lkEnvEmpty)
        (by decide) rfl rfl rfl (fun h => absurd rfl h) (fun _ h => by cases h)
        (fun _ _ h => by simp [LkEnv.find?, lkEnvEmpty] at h) (fun _ h => by cases h)
        (by rw [ite_eq_left rfl, sep_emp]; exact hmE)
      rw [ite_eq_left rfl, sep_emp] at h1; exact h1
    have hHooks0 : ∀ mH, lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 mH →
        SfUnifiedHooksMem cfg sfMissCodeSpecEnv mH := fun mH hmH =>
      Or.inr ⟨show sfuWitHooks ≠ 0#64 by decide, 0x90000#64, 0#64, 0#32, 1#32, 0#64, 0#64, 0#64,
        hmH, sfUnifiedModeVAccelSound_miss_witness cfg (show sfuWitHooks ≠ 0#64 by decide)⟩
    have hmL : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs0.bufLive
        AllocMap.empty) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn0.head dyn0.numIdx cfg.base.pool
        cfg.base.defSafety dyn0.er dyn0.lpP dyn0.recD dyn0.maxRecD dyn0.fl dyn0.err dyn0.pad
        dyn0.d1 dyn0.d2 dyn0.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ lkNameGenMem (cfg.base.st + 24#64) pNm 0#64 ⋆
      cs0.mem cfg.base.st ⋆ cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP
        cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkEnvEmpty ⋆
      SfUnifiedHooksMem cfg sfMissCodeSpecEnv ⋆ Ffr) m0 := by
      have h1 := sep_mono hEnvCov0 (by fperm hm0 :
        (lkEnvFullMem sfuWitEnvP 0#64 0#64 0#64 0#64 0#32 0#32 0#64 0#64 0#64 ⋆ _) m0)
      have h2 := sep_mono hHooks0 (by fperm h1 :
        (lkAccelHooksMem sfuWitHooks 0x90000#64 0#64 0#32 1#32 0#64 0#64 0#64 ⋆ _) m0)
      rw [hBuf3]; dsimp only [cfg, dyn0, cs0, Ffr]; fperm h2
    exact ⟨lkExtFramed_empty Ffr, dyn0, cs0, fun _ => 0, pNm, 0#64, fun _ => Or.inr rfl,
      hwfH, htcH.2.1, htcH,
      (fun q o _ _ _ _ _ hq hpy => by
        rcases hH_cases q o hq with
          ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> cases hpy),
      htcH.1, hcs0H, hrc1, hRlive1, witCb_initCaches_wf hM0 hI0 hQ0, (by decide),
      (fun _ _ _ h => nomatch h), sfFVarStorePrefCoh_empty, trivial, rfl, rfl, Or.inl rfl,
      hLiveNmH, rfl, (by decide), hFreshH ng0, (fun _ h => nomatch h), (fun _ _ h => nomatch h),
      hmL⟩
  have hUni0 : SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H (R0, AllocMap.empty, Ffr)
      .empty [] 100 m0 := hLctxInv0.to_unified
  have hCore0 : SfAssemblyInvHCore cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 :=
    SfAssemblyLctxCoreH.to_core ⟨hLctxInv0, fun _ hh => by cases hh⟩
  have hFr0 : LkExtFramed AllocMap.empty Ffr := lkExtFramed_empty Ffr
  have hLiveSort : LiveExprIn H pSort (.sort .zero) :=
    ⟨1#64, ⟨hE0, hEns, Or.inl ⟨witCbSort0Obj, hH_pSort, rfl, rfl, rfl⟩⟩, rfl,
      by simp [LkLevel.DepthBounded, LkLevel.structDepth, lkLevelMaxDepth]⟩
  have h0Nat : LiveNatIn H 1#64 0 := Or.inl (Or.inl ⟨by decide, rfl⟩)
  have h1Nat : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have h2Nat : LiveNatIn H 5#64 2 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hL1 : Γ "lk_tc_check_level" [i64, i64] [i32] (sfuWitTc, 1#64, ()) m0
      (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
        SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
          .empty [] 100 m' ∧
        (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u'))
      (fun _ _ _ _ => False) :=
    sfu_checkLevel_ok (witU_lowerCalleeEnv_master sfCbWitRo sfMissCodeSpecEnv
        sfMissCodeSpecEnv_mono) hUni0 (uE := .zero) rfl
      fun r H' m' hle hInv' hok => ⟨H', hle, hInv', hok⟩
  have hL2Succ : Γ "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, ()) m0
      (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧ r = lkBox 1#64 ∧
        SfUnifiedTcInvAtLe cfg sfMissCodeSpecEnv SfFVarStore.empty H'
          (if r = 0#64 then R0 else rcAdd1 R0 r, AllocMap.empty, Ffr) .empty [] 100 m' ∧
        LiveNatIn H' r 1)
      (fun _ _ _ _ => False) :=
    hSubComp _ _ _ _ _ _ _
      (sfuLe_natSucc_ok (sfFullCompiledTcEnv_algNatRec sfMissCodeSpecEnv).1
        (SfUnifiedTcInvAt.to_le hUni0) h0Nat
        fun p H' m' hle hInv' hp hsm =>
          have hEq : p = lkBox 1#64 := hsm (by unfold lkMaxSmallNat; decide)
          ⟨H', hle, hEq, hInv', (hp (by rw [hEq]; decide)).1⟩)
  have hL2Bin : Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
      (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
      (fun (res, ()) m' => ∃ H',
        SfAssemblyInvHCoreLe cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
        (res ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' res (.lit (.natVal 3))))
      (fun _ _ _ _ => False) :=
    hSubComp _ _ _ _ _ _ _
      (sfZeroAlg_reduceNatBinop_ok_le hFr0 hCore0.to_le h1Nat h2Nat fun res H' m' hInv' _ hok =>
        ⟨H', hInv', fun hr0 => let ⟨hle, _, hLit, _⟩ := hok hr0; ⟨hle, hLit (Or.inl rfl)⟩⟩)
  have hL2Quot : Γ "lk_tc_is_quot_name" [i64] [i32] (1#64, ()) m0
      (fun (r, ()) m' => r = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) := by
    apply hSubComp; apply (sfFullCompiledTcEnv_algNatRec sfMissCodeSpecEnv).2.2.2.2.2.2
    dsimp only [TypeChecker.EngineWpState2.lkTcIsQuotNameSpec]
    rw [ite_eq_left (by decide)]; exact ⟨rfl, rfl⟩
  have hL2ToNat : Γ "lk_expr_to_nat_val" [i64] [i64] (pSort, ()) m0
      (fun (val, ()) m' => val = 0#64 ∧ m' = m0) (fun _ _ _ _ => False) := by
    apply hSubComp
    refine sfZeroAlg_exprToNatVal_ok hInvAsm hLiveSort fun val hval => ⟨?_, rfl⟩
    by_cases hv0 : val = 0#64
    · exact hv0
    · obtain ⟨n, _, _, htr⟩ := hval hv0
      have heq := htr (.sort .zero) (.sort rfl)
      cases n <;> simp [trNatLit, vNatZero] at heq
  have hL3IMax : Γ "lk_level_mk_imax" [i64, i64, i64, i64] [i64]
      (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
      (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
        SfAssemblyInvHCore cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
        (r ≠ 0#64 → LiveLevelIn H' r .zero))
      (fun _ _ _ _ => False) :=
    hSubComp _ _ _ _ _ _ _
      (sfZeroAlg_levelMkIMax_ok hFr0 hCore0 (uE := .zero) (vE := .zero) rfl rfl
        (Nat.zero_le _) (Nat.zero_le _) fun r H' m' hle hInv' hr =>
          ⟨H', hle, hInv', fun hr0 => by
            simpa [LkLevel.mkIMax, LkLevel.isNeverZero] using (hr hr0).1⟩)
  have hL3Chain : Γ "lk_tc_mk_dont_care" [i64] [i64] (sfuWitRt, ()) m0
      (fun (rDc, ()) m1 => ∃ H1, H ⊆_heap H1 ∧
        SfAssemblyInvHCore cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
        (rDc ≠ 0#64 →
          LiveExprIn H1 rDc lkDontCareExpr ∧
          Γ "lk_expr_mk_bvar" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m1
            (fun (rBv, ()) m2 => ∃ H2, H1 ⊆_heap H2 ∧
              SfAssemblyInvHCore cfg sfMissCodeSpecEnv H2 Fr0 .empty [] 100 m2 ∧
              (rBv ≠ 0#64 →
                Γ "lk_expr_instantiate1" [i64, i64, i64] [i64] (sfuWitRt, rBv, rDc, ()) m2
                  (fun (rInst, ()) m3 => ∃ H3, H2 ⊆_heap H3 ∧
                    SfAssemblyInvHCore cfg sfMissCodeSpecEnv H3 Fr0 .empty [] 100 m3 ∧
                    (rInst ≠ 0#64 →
                      LiveExprIn H3 rInst lkDontCareExpr ∧
                      Γ "lk_expr_cheap_beta_reduce" [i64, i64] [i64] (sfuWitRt, rInst, ()) m3
                        (fun (rB, ()) m4 => ∃ H4, H3 ⊆_heap H4 ∧
                          SfAssemblyInvHCore cfg sfMissCodeSpecEnv H4 Fr0 .empty [] 100 m4 ∧
                          (rB ≠ 0#64 → LiveExprIn H4 rB lkDontCareExpr))
                        (fun _ _ _ _ => False)))
                  (fun _ _ _ _ => False)))
            (fun _ _ _ _ => False)))
      (fun _ _ _ _ => False) := by
    apply hSubComp
    refine sfZeroAlg_tcMkDontCare_ok hFr0 hCore0 fun rDc H1 m1 hle1 hCore1 hDc => ?_
    refine ⟨H1, hle1, hCore1, fun hrDc => ?_⟩
    obtain ⟨hLiveDc, _⟩ := hDc hrDc
    refine ⟨hLiveDc, hSubComp _ _ _ _ _ _ _ ?_⟩
    refine sfZeroAlg_exprMkBVar_ok hFr0 hCore1 (n := 0) (Or.inl (Or.inl ⟨Nat.zero_le _, rfl⟩))
      (by decide) fun rBv H2 m2 hle2 hCore2 hBv =>
        ⟨H2, hle2, hCore2, fun hrBv => hSubComp _ _ _ _ _ _ _ ?_⟩
    have hInstEq : (LkExpr.bvar 0).instantiatePure 0 [lkDontCareExpr] false = lkDontCareExpr := by
      simp [LkExpr.instantiatePure, lkDontCareExpr]
    refine sfZeroAlg_exprInstantiate1_ok hFr0 hCore2 (hBv hrBv) (liveExprIn_mono hle2 hLiveDc)
      (Nat.zero_le _) fun rInst H3 m3 hle3 hCore3 hInst => ⟨H3, hle3, hCore3, fun hrInst => ?_⟩
    have hLiveI : LiveExprIn H3 rInst lkDontCareExpr := hInstEq ▸ hInst hrInst
    refine ⟨hLiveI, hSubComp _ _ _ _ _ _ _
      (sfZeroAlg_exprCheapBetaReduce_ok hFr0 hCore3 hLiveI
        (by simp [lkDontCareExpr, Core.ProofsCoreAlgReplace.lkExprAppNumArgs])
        fun rB H4 m4 hle4 hCore4 hBeta => ⟨H4, hle4, hCore4, fun hrB => by
          simpa [lkDontCareExpr, Core.ProofsCoreAlgExprHelpers.lkExprCheapBetaReduce] using
            hBeta hrB⟩)⟩
  obtain ⟨_, _, _, _, _, _, hMetaTop, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ :=
    sfAsmWit_nonempty_5obj_inv_top
  have hL4Cdecl : Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort, 0#32, ()) m0
      (fun (fv, ()) m1 => ∃ H1,
        (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
          (R0, AllocMap.empty, Ffr) .empty [] 100 m1) ∧
        (fv ≠ 0#64 → ∃ head head' dp fidp ngPfx,
          LkLctxPushGeom H H1 head head' dp fv fidp ngPfx ∧
          LiveExprIn H1 fv (.fvar (lkNgenNextPure ng0).1) ∧
          SfAlgLctxInvAt cfg sfMissCodeSpecEnv
            (fun id => if id = (lkNgenNextPure ng0).1 then some (.cdecl (.sort .zero)) else none)
            (lkNgenNextPure ng0).2 H1 (rcAdd1 R0 fv, AllocMap.empty, Ffr)
            (VLCtx.empty.pushLam (some (lkNgenNextPure ng0).1) (.sort .zero)) [] 100 m1))
      (fun _ _ _ _ => False) := by
    apply hSubComp
    apply (sfFullCompiledTcEnv_algLctx sfMissCodeSpecEnv).1
    refine sfa_mkCdeclFresh_ok hMetaTop (show sfuWitSt + 24#64 ≠ 0#64 by decide) hLctxInv0
      (nm := .anonymous) rfl hLiveSort (bi := .default) rfl rfl
      (fun _ _ => ⟨fun _ _ h1 h2 => by cases h1; cases h2; exact .sort, trivial⟩)
      (.sort rfl) (uA := .succ .zero) (by decide)
      (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide))
      fun fv H1 m1 _ hOom hOk =>
        ⟨H1, fun h0 => let ⟨_, ng', _, hI'⟩ := hOom h0; ⟨ng', hI'⟩,
          fun hne =>
            let ⟨head, head', dp, _, fidp, ngPfx, _, _, _, _, hGeom, _, hI', _, _, _, _, _, _,
              hFv, _, _, _⟩ := hOk hne
            ⟨head, head', dp, fidp, ngPfx, hGeom, hFv, hI'⟩⟩
  have hL5Eqv : Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
      (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
        SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
          .empty [] 100 m' ∧
        (r = 1#32 ∨ r = 2#32))
      (fun _ _ _ _ => False) :=
    hSubComp _ _ _ _ _ _ _
      (sfu_levelEquiv_twoZone_ok (sfFullCompiledTcEnv_algLevel sfMissCodeSpecEnv).1 hUni0
        (lu1 := .zero) (lu2 := .zero) rfl rfl fun r H' m' hext hInv' hres _ =>
          ⟨H', hext, hInv', by simpa using hres⟩)
  have hL5List : Γ "lk_tc_level_list_equiv" [i64, i64, i64] [i32] (sfuWitTc, 1#64, 1#64, ()) m0
      (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
        SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
          .empty [] 100 m' ∧
        (r = 1#32 → VLevel.ListEquiv [] []))
      (fun _ _ _ _ => False) :=
    hSubComp _ _ _ _ _ _ _
      (sfu_levelListEquiv_twoZone_ok (sfFullCompiledTcEnv_algLevel sfMissCodeSpecEnv).2 hUni0
        (ls1 := []) (ls2 := []) rfl rfl fun r H' m' hext hInv' hres =>
          ⟨H', hext, hInv', fun hr1 => hres hr1 [] [] rfl rfl⟩)
  obtain ⟨tcL, htc8L, m2s, F_base, htcL0, hInv2, hObs1, hL6Run⟩ :=
    witU_layer6_on_m0 hE0 hEns hM0 hI0 hQ0 hNoOom120 hH_pSort hwfH htcH hcs0H hRcBndH hNoMDataH
      hOkH hrcH hRliveH hLiveNmH hMh0 hm0
  exact ⟨pLp, pSort, tcL, htc8L, H, R0, m0, m2s, F_base,
    hInvAsm, hCore0, hLctxInv0, hL1, hL2Succ, hL2Bin, hL2Quot, hL2ToNat, hL3IMax, hL3Chain,
    hL4Cdecl, hL5Eqv, hL5List, htcL0, hInv2, hObs1, hL6Run⟩

public section

/-! ## 1. `0`-Hypothesis 6-Layer Compiled + `TcSoundOpsBCast` + Meta Joint Witness -/

/-- **Wave-E5 Master `0`-Hypothesis 6-Layer Compiled + `TcSoundOpsBCast` Witness
(`sfMaster_6layer_compiled_and_tcSoundOpsBCast_zero_hyp`, `isForall = false`!):**
1. **(0) Closed Zero-Mock Soundness & `34/34` Targets:**
   Proves `sfFullCompiledTcEnv_sound`, `sfMasterTcCbEnv_sound` (`725` unique real C0 fns across
   `sfMasterTcCbMod.fns`, `0` mocks!), `sfCbWrapperFns_disjoint_fullTc` (`t_kernel_rfl`), AND
   `sfMasterAll34Targets_mem_lkSfFullMod` (`34/34` Wave-E3 targets in `lkSfFullMod.fns`)!
2. **(1) ALL 6 Compiled Layers Executed on ONE Shared Concrete Finite `m0 : Mem 64`** inside
   zero-mock **`Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv`** (`Γrem := False`, `0`
   mocks, live Mode-V `hooks = sfuWitHooks ≠ 0#64`!):
   - **Layer 1 (`SF-D3` / `SF-E1`):** `lk_tc_check_level` (`Level.zero`),
   - **Layer 2 (`AlgNatRec`):** `lk_nat_succ` (`0 → 1`), `lk_reduce_nat_binop` (`1 + 2 → 3`),
     `lk_tc_is_quot_name` (`.anonymous → 0#32`), `lk_expr_to_nat_val` (`Sort 0 → 0#64`),
   - **Layer 3 (`AlgExpr`):** `lk_level_mk_imax` (`imax 0 0 → 0`) + 4-step chain
     `lk_tc_mk_dont_care` → `lk_expr_mk_bvar(0)` → `lk_expr_instantiate1(bvar 0, dontcare)` →
     `lk_expr_cheap_beta_reduce(dontcare)`,
   - **Layer 4 (`AlgLctx`):** real compiled `lk_lctx_mk_cdecl_fresh` pushing fresh `(fid0 : Sort 0)`
     directly onto `m0`'s live `LocalCtx` + `lkNameGenMem`,
   - **Layer 5 (`AlgLevel`):** `lk_level_is_equivalent` (`0 ≡ 0`) & `lk_tc_level_list_equiv`
     (`[] ≡ []`),
   - **Layer 6 (`CbBridge`):** live post-`lk_sf_alloc_tc` `(tcL ≠ 0#64, cap = 128, m2s)` inhabiting
     `SfAssemblyInvLp0Diag` + real compiled `lk_sf_ad_check` on `m0` (live Mode-V `hooks ≠ 0#64`)!
3. **(2) Literal `TcSoundOpsBCast` on `SF-3a`'s Real `sfOpsLkHeapDenFramedWf` (`0` `→ False`
   smuggling!)**:
   Lifts zero-mock `SfCompiledCbBridgeH` into **`SfMasterCbBridgeH`** on `sfMasterTcCbClosedEnv`
   (retaining all 4 positive `Ψ sfCbWitAddrs.{checkFn,ensureSortFn,isPropFn,isDefEqFn}` callability
   witnesses) and fires **`sfMaster_tcSoundOpsBCast_of_compiled`** producing literal
   **`TcSoundOpsBCast`**!
4. **(3) Concrete `SfZeroAlgMetaInput` Inhabitation + Candid Structural-Wiring & Sharpness
   Obstructions:**
   - Concrete conditional `SfZeroAlgMetaInput` inhabitation (explicitly parameterized by the 4 meta
     residuals `PiDomTransferCastB`, `forallE`-vs-`sort` disjointness, `CastBTypeTo13`, and
     `StrengthenLcUninh`) on non-empty `envMyIdOnly`/`budMyIdOnly` (`Sort 0..8`) AND
     `VEnv.empty`/`VBudget.top` (BOTH `Sort 0..8` AND unbounded `∀ Hsem : SemHierarchy (fun _ =>
     True)`!),
   - Candidly labeled **abstract `Γtop` structural-wiring witness** (`SfZeroAlgRemExt` + `21/21`
     `TcLowerDeepBetaSafeInvH`),
   - Candid `0`-hyp sharpness obstruction `obstruct_lamBetaSafeCastB_quot_sort8`! -/
theorem sfMaster_6layer_compiled_and_tcSoundOpsBCast_zero_hyp :
    let Γ := sfMasterTcCbClosedEnv sfCbWitRo sfMissCodeSpecEnv
    let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
    -- (0) Closed zero-mock soundness (`614` + `725` unique fns), disjointness, & `34/34` targets
    (∀ ro nm as bs xs m Q X, sfFullCompiledTcEnv sfMissCodeSpecEnv nm as bs xs m Q X →
      ∃ f ∈ sfFullCompiledTcMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfFullCompiledTcEnv sfMissCodeSpecEnv) sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd sfCbWitRo Γ sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ sfMasterTcCbMod.fns) ∧
    -- (1) ALL 6 compiled layers executed on ONE shared concrete finite `m0 : Mem 64` in `Γ`
    -- (`Γrem := False`, `0` mocks, live Mode-V `hooks = sfuWitHooks ≠ 0#64`!)
    (∃ (pLp pSort tcL : BitVec 64) (htc8L : tcL + 8#64 ≠ 0#64) (H : LkHeapMap)
       (R0 : BitVec 64 → Nat) (m0 m2s : Mem 64) (F_base : Mem 64 → Prop),
      let cfg : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                    envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                    natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide },
          R_env := rcUnit pLp, envPNe := by decide }
      let Ffr : Mem 64 → Prop :=
        lkAddDeclTcOpsMem sfCbWitOps sfCbWitAddrs.checkFn sfCbWitAddrs.ensureSortFn
          sfCbWitAddrs.isPropFn sfCbWitAddrs.isDefEqFn sfCbWitAddrs.addIndFn
          sfCbWitAddrs.tcCtx 0#32 0#32 ⋆
        (cell (t := i32) sfCbWitErr 0#32 ⋆
         lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32)
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, Ffr⟩, none⟩
      let ng0 : LkNameGenModel := ⟨.str .anonymous [117], 0⟩
      let fid0 := (lkNgenNextPure ng0).1
      let cfgL : SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
          (fun _ => 0) (fun _ => True) :=
        { base := { tc := tcL, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                    envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32, natMax := 134217728#64,
                    M := 16, tc8Ne := htc8L, rtNe := by decide },
          R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide }
      let FrL : SfAssemblyFrame :=
        ⟨⟨AllocMap.empty.insert tcL 128,
          region (tcL + 120#64) (128 - 120) ⋆ cell (t := i32) sfCbWitErr 0#32 ⋆
          (lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆ F_base)⟩,
         none⟩
      SfAssemblyInvH cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 ∧
      SfAssemblyInvHCore cfg sfMissCodeSpecEnv H Fr0 .empty [] 100 m0 ∧
      SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng0 H (R0, AllocMap.empty, Ffr)
        .empty [] 100 m0 ∧
      -- Layer 1 (SF-D3 / SF-E1): `lk_tc_check_level` (`Level.zero`)
      Γ "lk_tc_check_level" [i64, i64] [i32] (sfuWitTc, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
            .empty [] 100 m' ∧
          (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u'))
        (fun _ _ _ _ => False) ∧
      -- Layer 2 (AlgNatRec): `lk_nat_succ` (`0 → 1`), `lk_reduce_nat_binop` (`1 + 2 → 3`),
      -- `lk_tc_is_quot_name` (`.anonymous → 0#32`), `lk_expr_to_nat_val` (`Sort 0 → 0#64`)
      Γ "lk_nat_succ" [i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧ r = lkBox 1#64 ∧
          SfUnifiedTcInvAtLe cfg sfMissCodeSpecEnv SfFVarStore.empty H'
            (if r = 0#64 then R0 else rcAdd1 R0 r, AllocMap.empty, Ffr) .empty [] 100 m' ∧
          LiveNatIn H' r 1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] [i64]
        (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (res, ()) m' => ∃ H',
          SfAssemblyInvHCoreLe cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
          (res ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' res (.lit (.natVal 3))))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_quot_name" [i64] [i32] (1#64, ()) m0
        (fun (r, ()) m' => r = 0#32 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_expr_to_nat_val" [i64] [i64] (pSort, ()) m0
        (fun (val, ()) m' => val = 0#64 ∧ m' = m0) (fun _ _ _ _ => False) ∧
      -- Layer 3 (AlgExpr): `lk_level_mk_imax` (`imax 0 0 → 0`) + 4-step chain
      -- `lk_tc_mk_dont_care` → `lk_expr_mk_bvar(0)` → `lk_expr_instantiate1` → `cheap_beta`
      Γ "lk_level_mk_imax" [i64, i64, i64, i64] [i64] (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', H ⊆_heap H' ∧
          SfAssemblyInvHCore cfg sfMissCodeSpecEnv H' Fr0 .empty [] 100 m' ∧
          (r ≠ 0#64 → LiveLevelIn H' r .zero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_mk_dont_care" [i64] [i64] (sfuWitRt, ()) m0
        (fun (rDc, ()) m1 => ∃ H1, H ⊆_heap H1 ∧
          SfAssemblyInvHCore cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (rDc ≠ 0#64 →
            LiveExprIn H1 rDc lkDontCareExpr ∧
            Γ "lk_expr_mk_bvar" [i64, i64] [i64] (sfuWitRt, 1#64, ()) m1
              (fun (rBv, ()) m2 => ∃ H2, H1 ⊆_heap H2 ∧
                SfAssemblyInvHCore cfg sfMissCodeSpecEnv H2 Fr0 .empty [] 100 m2 ∧
                (rBv ≠ 0#64 →
                  Γ "lk_expr_instantiate1" [i64, i64, i64] [i64] (sfuWitRt, rBv, rDc, ()) m2
                    (fun (rInst, ()) m3 => ∃ H3, H2 ⊆_heap H3 ∧
                      SfAssemblyInvHCore cfg sfMissCodeSpecEnv H3 Fr0 .empty [] 100 m3 ∧
                      (rInst ≠ 0#64 →
                        LiveExprIn H3 rInst lkDontCareExpr ∧
                        Γ "lk_expr_cheap_beta_reduce" [i64, i64] [i64] (sfuWitRt, rInst, ()) m3
                          (fun (rB, ()) m4 => ∃ H4, H3 ⊆_heap H4 ∧
                            SfAssemblyInvHCore cfg sfMissCodeSpecEnv H4 Fr0 .empty [] 100 m4 ∧
                            (rB ≠ 0#64 → LiveExprIn H4 rB lkDontCareExpr))
                          (fun _ _ _ _ => False)))
                    (fun _ _ _ _ => False)))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      -- Layer 4 (AlgLctx): real compiled `lk_lctx_mk_cdecl_fresh` on `m0`
      Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1,
          (fv = 0#64 → ∃ ng', SfAlgLctxInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty ng' H1
            (R0, AllocMap.empty, Ffr) .empty [] 100 m1) ∧
          (fv ≠ 0#64 → ∃ head head' dp fidp ngPfx,
            LkLctxPushGeom H H1 head head' dp fv fidp ngPfx ∧
            LiveExprIn H1 fv (.fvar fid0) ∧
            SfAlgLctxInvAt cfg sfMissCodeSpecEnv
              (fun id => if id = fid0 then some (.cdecl (.sort .zero)) else none)
              (lkNgenNextPure ng0).2 H1 (rcAdd1 R0 fv, AllocMap.empty, Ffr)
              (VLCtx.empty.pushLam (some fid0) (.sort .zero)) [] 100 m1))
        (fun _ _ _ _ => False) ∧
      -- Layer 5 (AlgLevel): `lk_level_is_equivalent` (`0 ≡ 0`) & `lk_tc_level_list_equiv` (`[]`)
      Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32] (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
            .empty [] 100 m' ∧
          (r = 1#32 ∨ r = 2#32))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_level_list_equiv" [i64, i64, i64] [i32] (sfuWitTc, 1#64, 1#64, ()) m0
        (fun (r, ()) m' => ∃ H', LkHeapExt H H' ∧
          SfUnifiedTcInvAt cfg sfMissCodeSpecEnv SfFVarStore.empty H' (R0, AllocMap.empty, Ffr)
            .empty [] 100 m' ∧
          (r = 1#32 → VLevel.ListEquiv [] []))
        (fun _ _ _ _ => False) ∧
      -- Layer 6 (CbBridge): live post-`lk_sf_alloc_tc` `m2s` + live Mode-V `hooks ≠ 0#64` +
      -- real compiled `lk_sf_ad_check` on `m0` (`Γrem := False`, `0` mocks!)
      tcL ≠ 0#64 ∧
      SfAssemblyInvLp0Diag cfgL sfMissCodeSpecEnv H H FrL .empty [] 100 m2s ∧
      ¬ SfAssemblyInvH cfgL sfMissCodeSpecEnv H FrL .empty [] 100 m2s ∧
      Γ "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSort, 1#64, sfCbWitErr, ()) m0
        (fun (raw, ()) m4 =>
          ∃ (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64),
            BorrowStepH (fun p => p = pSort ∨ p = 1#64) H H' ∧
            (raw ≠ 0#64 → FreshOwnedH H H' (fun p => p = pSort ∨ p = 1#64) raw ∧
              TcInferPostCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty []
                (fun _ => 0) H' .empty (.sort .zero) raw) ∧
            (LkTwoZoneExtInv sfuWitRt H' LkPersistMap.empty
               (allocMapUnion cs.bufLive AllocMap.empty) ⋆
             cell (t := i32) sfCbWitErr errW ⋆
             lkSfCtxMem sfCbWitCtx sfuWitSt sfuWitHooks 100#64 100#64 0#32 0#32 ⋆
             cell64 sfuWitSt sfuWitRt ⋆ cell64 (sfuWitSt + 8#64) 0#64 ⋆
             cell64 (sfuWitSt + 16#64) sfuWitEnvP ⋆ lkNameGenMem (sfuWitSt + 24#64) ngP ngI ⋆
             cs.mem sfuWitSt ⋆ cell64 (sfuWitSt + 208#64) (lkTcEnvVerTag sfuWitEnvP 0#64) ⋆
             lkEnvLiveMemVerCov H' (rcUnit pLp) sfuWitEnvP 0#64 lkEnvEmpty ⋆
             (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
               SfUnifiedHooksMem
                 ({ base := { tc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP,
                              envVer := 0#64, hooks := sfuWitHooks, defSafety := 1#32,
                              natMax := 134217728#64, M := 16, tc8Ne := htc8, rtNe := by decide },
                    R_env := rcUnit pLp, envPNe := show sfuWitEnvP ≠ 0#64 by decide } :
                   SfUnifiedTcCfg (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty
                     (fun _ => 0) (fun _ => True))
                 sfMissCodeSpecEnv mH) ⋆
             F_base) m4)
        (fun _ _ _ _ => False)) ∧
    -- (2) Literal `TcSoundOpsBCast` on `SF-3a`'s real `sfOpsLkHeapDenFramedWf` via
    -- `SfMasterCbBridgeH` + `sfMaster_tcSoundOpsBCast_of_compiled` (`0` mocks, `0` `→ False`!)
    (∃ (pLp pSortB pPiB : BitVec 64) (H : LkHeapMap) (mB : Mem 64)
       (budC : VBudget) (Ψ : CodeSpecEnv) (Γcb : Env),
      let cfgOf : (v : Nat → Nat) →
          SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty oc lkEnvEmpty v
            (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
              v = fun i => us.getD i 0) := fun _ =>
        { base :=
            { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64, envP := sfuWitEnvP
              envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks, natMax := 1024#64, M := 16
              rtNe := by decide, tc8Ne := by decide }
          R_env := rcUnit pLp
          envPNe := by decide }
      let ExtF := sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64
        (SfUnifiedHooksMem (cfgOf (fun _ => 0)) Ψ) emp
      let den := sfOpsLkHeapDenFramedWf sfuWitRt sfCbWitAddrs sfCbWitOps H (fun _ => True)
        ExtF sfCbKeepMeta VEnv.empty lkEnvEmpty [] false
      CodeSpecMono Ψ ∧
      CodeSpecAll Ψ ∧
      EnvSub Γcb (sfMasterTcCbClosedEnv sfCbWitRo Ψ) ∧
      CodeSpec.Conforms sfCbWitRo Γcb Ψ ∧
      (¬ Ψ 0xDEAD#64 [] [] () mB (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (¬ Ψ 0x90000#64 [i64, i64, i64, i64] [i64] (0#64, 0#64, 0#64, 0#64, ()) mB
        (fun _ _ => False) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSortB, 1#64, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSortB, pPiB, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSortB, sfCbWitErr, ()) mB
        (fun (r, ()) _ => r = 0#32) (fun _ _ _ _ => False)) ∧
      (Ψ sfCbWitAddrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (sfCbWitCtx, sfuWitEnvP, 1#32, pSortB, pSortB, sfCbWitErr, ()) mB
        (fun _ _ => True) (fun _ _ _ _ => False)) ∧
      SfMasterCbBridgeH (fun k => k ≤ 8) budC VEnv.empty oc (fun _ => True)
        sfCbWitRo Ψ Γcb sfMasterBotRemEnv sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs
        H (fun _ => True) ExtF sfCbKeepMeta lkEnvEmpty [] false ∧
      TcSoundOpsBCast (fun k => k ≤ 8) budC VEnv.empty oc (fun _ => True) den sfCbWitAddrs
        Ψ lkEnvEmpty sfuWitEnvP ∧
      (¬ SfAssemblyCallbackBridgeH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty oc
        (fun _ => True) sfCbWitRo Ψ witCbBotAlgEnv den sfCbWitAddrs lkEnvEmpty sfuWitEnvP sfuWitTc
        (fun v => SfAssemblyInvH (cfgOf v) Ψ))) ∧
    -- (3) Conditional concrete `SfZeroAlgMetaInput` on non-empty `envMyIdOnly`/`budMyIdOnly`
    -- (`Sort 0..8`) AND `VEnv.empty`/`VBudget.top` (BOTH `Sort 0..8` AND unbounded
    -- `∀ Hsem : SemHierarchy (fun _ => True)`!) + candidly labeled abstract `Γtop`
    -- structural-wiring witness + `Sort 8` `BetaSafe` sharpness obstruction!
    ((∃ M : VName → List Nat → boundedHierarchy8.Val,
       ∀ (v : Nat → Nat),
         PiDomTransferCastB (fun k => k ≤ 8) budMyIdOnly envMyIdOnly oc v →
         (∀ {U Γ0 e A B w},
           HasTypeCastB (fun k => k ≤ 8) budMyIdOnly envMyIdOnly oc U v Γ0 e (.forallE A B) →
           HasTypeCastB (fun k => k ≤ 8) budMyIdOnly envMyIdOnly oc U v Γ0 e (.sort w) → False) →
         SfZeroAlgBetaSafeMeta (fun k => k ≤ 8) budMyIdOnly budMyIdOnly envMyIdOnly oc
           lkenvMyIdOnly v ∧
         (CastBTypeTo13 (fun k => k ≤ 8) budMyIdOnly envMyIdOnly oc v →
          StrengthenLcUninh (fun k => k ≤ 8) budMyIdOnly envMyIdOnly oc lkenvMyIdOnly v →
          SfZeroAlgMetaInput (fun k => k ≤ 8) budMyIdOnly budMyIdOnly envMyIdOnly lkenvMyIdOnly v
            boundedHierarchy8 M)) ∧
     (∀ (v : Nat → Nat),
       PiDomTransferCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc v →
       (∀ {U Γ0 e A B w},
         HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc U v Γ0 e (.forallE A B) →
         HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty oc U v Γ0 e (.sort w) → False) →
       SfZeroAlgBetaSafeMeta (fun k => k ≤ 8) VBudget.top VBudget.top VEnv.empty oc lkEnvEmpty v ∧
       (CastBTypeTo13 (fun k => k ≤ 8) VBudget.top VEnv.empty oc v →
        StrengthenLcUninh (fun k => k ≤ 8) VBudget.top VEnv.empty oc lkEnvEmpty v →
        SfZeroAlgMetaInput (fun k => k ≤ 8) VBudget.top VBudget.top VEnv.empty lkEnvEmpty v
          boundedHierarchy8 (fun _ _ => dDefault boundedHierarchy8))) ∧
     (∀ (Hsem : SemHierarchy (fun _ => True)) (v : Nat → Nat),
       PiDomTransferCastB (fun _ => True) VBudget.top VEnv.empty oc v →
       (∀ {U Γ0 e A B w},
         HasTypeCastB (fun _ => True) VBudget.top VEnv.empty oc U v Γ0 e (.forallE A B) →
         HasTypeCastB (fun _ => True) VBudget.top VEnv.empty oc U v Γ0 e (.sort w) → False) →
       SfZeroAlgBetaSafeMeta (fun _ => True) VBudget.top VBudget.top VEnv.empty oc lkEnvEmpty v ∧
       (CastBTypeTo13 (fun _ => True) VBudget.top VEnv.empty oc v →
        StrengthenLcUninh (fun _ => True) VBudget.top VEnv.empty oc lkEnvEmpty v →
        SfZeroAlgMetaInput (fun _ => True) VBudget.top VBudget.top VEnv.empty lkEnvEmpty v Hsem
          (fun _ _ => dDefault Hsem))) ∧
     -- Abstract `Γtop` structural-wiring witness (`SfZeroAlgRemExt` + `21/21`
     -- `TcLowerDeepBetaSafeInvH`, candidly labeled!)
     (∃ (budC : VBudget) (ocS : VName → Nat → Nat → Nat → Nat → Nat → Prop)
        (pLp : BitVec 64) (Γtop : Env),
       let cfgS : SfUnifiedTcCfg (fun k => k ≤ 8) budC VEnv.empty ocS lkEnvEmpty (fun _ => 0)
           (fun _ => True) :=
         { base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                     envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                     natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide }
           R_env := rcUnit pLp, envPNe := by decide }
       SfZeroAlgStructExt cfgS sfMissCodeSpecEnv ∧
       SfZeroAlgRemExt cfgS sfMissCodeSpecEnv Γtop ∧
       TcLowerDeepBetaSafeInvH SfAssemblyFrame (fun k => k ≤ 8) budC VEnv.empty ocS lkEnvEmpty
         (fun _ => 0) (fun _ => True) sfuWitRt 0#64 sfuWitSt sfuWitTc
         (SfAssemblyInvH cfgS sfMissCodeSpecEnv) (sfFullTcExtEnv sfMissCodeSpecEnv Γtop)) ∧
     -- Candid `0`-hyp `Sort 8` `BetaSafe` sharpness obstruction
     (WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot oc ∧
      ¬ LamBetaSafeCastB (fun k => k ≤ 8) budQuot8Top envQuot oc (fun _ => 0))) := by
  let oc : VName → Nat → Nat → Nat → Nat → Nat → Prop := fun _ _ _ _ _ _ => False
  -- Part (2): `SfMasterCbBridgeH` + literal `sfMaster_tcSoundOpsBCast_of_compiled` (`0` mocks!)
  obtain ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, ΓcbB, hMonoB, hAllB, _, hConfB,
    hNotDeadB, hNot90000B, hPsiChkB, hPsiEnsB, hPsiIsPropB, hPsiIsDefEqB,
    hBridgeB, _, hObs4B⟩ :=
    sfCbWit_bridges_and_tcSoundOpsBCast_inhabited
  have hMasterBridgeB : SfMasterCbBridgeH (fun k => k ≤ 8) budCB VEnv.empty oc (fun _ => True)
      sfCbWitRo ΨB ΓcbB sfMasterBotRemEnv sfuWitRt 0#64 sfuWitSt sfuWitEnvP sfCbWitOps sfCbWitAddrs
      HB (fun _ => True)
      (sfCbStaticExtFrame sfuWitRt 0#64 sfuWitSt sfuWitTc sfuWitEnvP 0#64 sfCbWitCtx
        sfuWitHooks 100#64 100#64 0#32 1024#64
        (SfUnifiedHooksMem
          ({ base := { tc := sfuWitTc, st := sfuWitSt, rt := sfuWitRt, pool := 0#64,
                       envP := sfuWitEnvP, envVer := 0#64, defSafety := 0#32, hooks := sfuWitHooks,
                       natMax := 1024#64, M := 16, rtNe := by decide, tc8Ne := by decide },
             R_env := rcUnit pLpB, envPNe := by decide } :
            SfUnifiedTcCfg (fun k => k ≤ 8) budCB VEnv.empty oc lkEnvEmpty (fun _ => 0)
              (fun lps => ∃ us : List Nat, us.length = lps.length ∧ (fun _ => True) us ∧
                (fun _ => 0) = fun i => us.getD i 0)) ΨB) emp)
      sfCbKeepMeta lkEnvEmpty [] false :=
    SfMasterCbBridgeH.of_compiled hBridgeB
  have hTcOpsB :=
    sfMaster_tcSoundOpsBCast_of_compiled hBridgeB.uses_declared hBridgeB.hmE hMasterBridgeB
  -- Part (3): concrete conditional `SfZeroAlgMetaInput` (`envMyIdOnly`/`budMyIdOnly` + `VEnv.empty`
  -- at `Sort 0..8` & unbounded) + structural-wiring witness + `Sort 8` `BetaSafe` obstruction!
  obtain ⟨_, _, ⟨hMetaMyId, hMetaEmpty8, hMetaEmptyUnb⟩,
    ⟨budS, ocS, _, pLpS, _, _, _, ΓtopS, _, _, hStructS, _, _, _, _, _, _, hRemS, _, hBetaSafeS,
      _, _⟩, _⟩ := sfZeroAlg_meta_c0_joint_zero_hyp
  obtain ⟨hQuotWf, hNotLamBS, _⟩ := obstruct_lamBetaSafeCastB_quot_sort8
  exact ⟨fun ro => sfFullCompiledTcEnv_sound ro sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
    sfMasterTcCbEnv_sound sfCbWitRo sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
    sfCbWrapperFns_disjoint_fullTc, sfMasterAll34Targets_mem_lkSfFullMod,
    sfMasterAll34Targets_mem_masterMod,
    witU_all6layers_on_shared_m0,
    ⟨pLpB, pSortB, pPiB, HB, mB, budCB, ΨB, ΓcbB,
      hMonoB, hAllB, hMasterBridgeB.cb_sub_master, hConfB, hNotDeadB, hNot90000B,
      hPsiChkB, hPsiEnsB, hPsiIsPropB, hPsiIsDefEqB,
      hMasterBridgeB, hTcOpsB, hObs4B⟩,
    ⟨hMetaMyId, hMetaEmpty8, hMetaEmptyUnb, ⟨budS, ocS, pLpS, ΓtopS, hStructS, hRemS, hBetaSafeS⟩,
      ⟨hQuotWf, hNotLamBS⟩⟩⟩

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on our master witness!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let nm := ``sfMaster_6layer_compiled_and_tcSoundOpsBCast_zero_hyp
  let some info := env.find? nm | throwError "missing {nm}"
  if info.type.isForall then
    throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfMaster_6layer_compiled_and_tcSoundOpsBCast_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedWitness
