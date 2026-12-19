/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Bridge: Concrete `0`-Hypothesis Witness in `725`-Fn `sfMasterTcCbClosedEnv`
(`SingleFile/UnivTcStrictBridgeWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) concrete **`0`-hypothesis**
(`isForall = false`, compile-time `#eval`-checked!) witness inhabiting `SfStrictTcLctxInvH`,
`SfStrictTcInvH`, `SfStrictTcInvHLe`, and `LkAllStuck H0` on concrete finite `Mem 64` and firing
real compiled C0 specs across **ALL FOUR discharged groups** directly inside closed `725`-fn
**`sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv`** (`Γrem := sfMasterBotRemEnv`, `0` mocks,
`0` `Env.override`, `0` `Γtop`!):

1. **Master `47/47` (`51/51`) Zero-`Γrem` Certificate + Closed `725`-Fn `Func.wpRoInd` Soundness**,
2. **Group 1 (`CicRcBoundary`):** `lk_inc` (exact-RC + `FreshOwnedH`), `lk_dec` (stuck drop),
   `lk_tc_check_level`, `lk_level_mk_succ` (`ConsumingStep1H`), `lk_expr_mk_sort`
   (`ConsumingStep1H`), `lk_level_is_equivalent`, `lk_expr_map_find`, `lk_lctx_whnf_fvar`,
   `lk_tc_is_bool_true`, `lk_tc_is_nat_succ`, `lk_str_lit_to_ctor`,
3. **Group 2 (`DeltaAlgExt` + `15/15` `TcDeltaLowerOpsCastH`):** `lk_tc_level_list_equiv`,
   `lk_obj_tag`, `lk_expr_get_app_fn`, `lk_tc_is_delta`, `lk_expr_pset_contains`,
4. **Group 3 (`18/18` WHNF):** `lk_tc_is_constructor_app`, `lk_tc_is_quot_name`,
   `lk_expr_to_nat_val`, `lk_name_is_nat_op`, `lk_nat_succ` (unconditional `0`-`LkAllStuck`
   `BorrowStepH` & `FreshOwnedH`!), `lk_reduce_nat_binop` (`1 + 2 = 3`), `lk_lit_mk_nat` ->
   `lk_expr_mk_lit` (chained exact-RC `SfStrictTcInvHAt`), `lk_expr_mk_const` (`Consuming2To1H`),
   `lk_expr_mk_app` (`Consuming2To1H` & `ConsumingStepListH`), `lk_expr_instantiate_lparams`
   (`0`-param fast path), `lk_tc_mk_dont_care` -> `lk_expr_mk_bvar` -> `lk_expr_instantiate1` ->
   `cheap_beta_reduce`,
5. **Group 4 (`15/15` Struct):** **two-step `lk_tc_u64_vec_alloc` fresh `malloc` (`0 → raw1`) +
   byte-preserving `realloc` grow (`raw1 → raw2`)**, `lk_lctx_validate_fvars`, `mk_cdecl_fresh`
   with **`LkLctxPushBagSafeH`**, `lk_expr_instantiate_rev` (`objVecFrameF` & `u64VecFrameF`),
   `lk_tc_obj_vec_free`, `lk_tc_mk_app_slice`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase (Consuming2To1H)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (u64VecFrameF objVecFrameF objVecFrameF_nil u64VecFrameF_nil ConsumingStepListH
   LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors (lkDontCareExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore (LkExprListLiveBvr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
  (sfaWitFvars sfaWit_base_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeWitness leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem liveFootprint_liveObj_w {H : LkHeapMap} (hnd : LkHeapNoDanglingH H) :
    LiveFootprint H (LkLiveObjAtH H) :=
  ⟨(fun _ _ _ he => by
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
    · cases hp
    · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
    · cases hp),
   fun _ h => h⟩

private theorem stuckSubgraph_of_allStuck_w {H : LkHeapMap}
    (hnd : LkHeapNoDanglingH H) (hStuck : LkAllStuck H) {p : BitVec 64} (hp : LkLiveObjAtH H p) :
    StuckSubgraphH H p := fun q hq => by
  have hqL : LkLiveObjAtH H q := by
    induction hq with
    | root hrt => exact hrt ▸ hp
    | step _ he _ =>
      rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
          ⟨_, ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
      · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
      · cases hp'
      · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
      · cases hp'
  rcases hqL with rfl | hsc | ⟨oq, hoq⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨oq, hoq, hStuck q oq trivial hoq⟩)

private theorem sfStrictAt_add_scalar_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k sc m}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (hsc : isTaggedScalar sc = true) :
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R sc) Fr Δ lps k m := by
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hrc' : LkRcInv H (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q +
      rcUnit ngPfx q) + rcFull cfg.R_env (rcAdd1 R sc) q) := by
    obtain ⟨addrs, hndA, hdomA, hmA⟩ := hSt.2.2.2.2.2.2.1
    refine ⟨addrs, hndA, hdomA, fun q o hqo => ?_⟩
    have hqs : q ≠ sc := fun h => by subst h; rw [(hSt.1 q o hqo).2] at hsc; cases hsc
    have h1 := hmA q o hqo
    dsimp only at h1 ⊢; unfold rcFull at h1 ⊢; unfold rcAdd1
    rw [ite_eq_right hqs, Nat.add_zero]; exact h1
  have hRl' : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc cs r + R_pin r +
      rcUnit ngPfx r) + rcFull cfg.R_env (rcAdd1 R sc) r) q → LkLiveObjAtH H q := fun q hq => by
    by_cases hqs : q = sc
    · subst hqs; exact Or.inr (Or.inl hsc)
    · unfold rcSupp rcFull rcAdd1 at hq; dsimp only at hq
      rw [ite_eq_right hqs, Nat.add_zero] at hq
      exact hSt.2.2.2.2.2.2.2 q hq
  exact ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj,
    ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, hrc', hRl'⟩,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩

public section

/-- **Concrete `0`-Hypothesis (`isForall = false`) Master End-to-End Witness in `725`-Fn
`sfMasterTcCbClosedEnv`:**
1. Inhabits `SfStrictTcLctxInvH`, `SfStrictTcInvH`, `SfStrictTcInvHLe`, and `LkAllStuck H0` on
   concrete finite `Mem 64` (`m0`) with `SfStrictAll47Discharged` + closed `725`-fn `Func.wpRoInd`
   soundness (`sfMasterTcCbEnv_sound`, `Γrem := sfMasterBotRemEnv`, `0` mocks, `0` `Γtop`), AND
2. Fires real compiled C0 specs across **ALL FOUR discharged groups** directly in
   `sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv` — including `CicRcBoundary` (`inc`,
   `dec`, `checkLevel`, `levelMkSucc`, `exprMkSort`, `levelEquiv`, `mapFind`, `lctxWhnfFvar`,
   `isBoolTrue`, `isNatSucc`, `strLitToCtor`), `DeltaAlgExt` + `TcDeltaLowerOpsCastH`
   (`levelListEquiv`, `objTag`, `getAppFn`, `isDelta`, `psetContains`), `WhnfRemExt`
   (`isCtorApp`, `isQuotName`, `exprToNatVal`, `nameIsNatOp`, `natSucc` with unconditional
   `BorrowStepH` & `FreshOwnedH`, `reduceNatBinop` `1 + 2 = 3`, `litMkNat -> exprMkLit`,
   `exprMkConst`, `exprMkApp`, `exprInstLparams` fast path, `dontCare -> bvar -> inst1 -> beta`),
   and `StructAlgExt` (**two-step `u64VecAlloc` fresh malloc + realloc grow**, `lctxValidateFvars`,
   `mkCdeclFresh` with **`LkLctxPushBagSafeH`**, `instRev` on `objVec` & `u64Vec`, `objVecFree`,
   `mkAppSlice`)! -/
theorem sfStrict_masterCbClosed_all4Groups_witness :
    let Γ := sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv
    -- 0. Closed 725-fn `Func.wpRoInd` soundness (`0` mocks, `0` `Γrem`, `0` `Γtop`):
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
      let S0 := LkLiveObjAtH H0
      -- Core invariant inhabitation + Master 47/47 (51/51) certificate:
      SfStrictTcLctxInvH cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0 R0 Fr0
        .empty [] 100 m0 ∧
      SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 ∧
      SfStrictTcInvHLe cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 ∧
      LkAllStuck H0 ∧
      SfStrictAll47Discharged cfg sfMissCodeSpecEnv ∧
      -- Group 1 (`CicRcBoundary`): 11 live compiled calls directly in `Γ`!
      Γ "lk_inc" t1 [] (pSort0, ()) m0
        (fun () m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧ FreshOwnedH H0 H1 S0 pSort0 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_dec" t2 [i32] (sfuWitRt, pSort0, ()) m0
        (fun _ m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_check_level" t2 [i32] (sfuWitTc, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#32 → ∃ u', lkLevelToVLevel [] .zero = some u'))
        (fun _ _ _ _ => False) ∧
      Γ "lk_level_mk_succ" t2 t1 (sfuWitRt, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, ConsumingStep1H S0 H0 H1 1#64 r ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveLevelIn H1 r (.succ .zero)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_mk_sort" t2 t1 (sfuWitRt, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, ConsumingStep1H S0 H0 H1 1#64 r ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.sort .zero)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_level_is_equivalent" t4 [i32] (sfuWitRt, 0#64, 1#64, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 2#32 → r ≠ 0#32 → VLevel.zero.Equiv VLevel.zero))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_map_find" t4 t1 (sfuWitRt, 0#64, sfuWitSt + 40#64, pSort0, ()) m0
        (fun (_, ()) m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_lctx_whnf_fvar" t2 t1 (sfuWitTc + 8#64, pSort0, ()) m0
        (fun (r, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_bool_true" t1 [i32] (pSort0, ()) m0
        (fun (_, ()) m1 => SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_nat_succ" t2 t1 (sfuWitTc, pSort0, ()) m0
        (fun (r, ()) m1 => ∃ H1, SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
          (if r = 0#64 then R0 else rcAdd1 R0 r) Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_str_lit_to_ctor" t2 t1 (sfuWitRt, pSort0, ()) m0
        (fun (r, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → FreshOwnedH H0 H1 S0 r))
        (fun _ _ _ _ => False) ∧
      -- Group 2 (`DeltaAlgExt` + `15/15` `TcDeltaLowerOpsCastH`): 5 live calls in `Γ`!
      Γ "lk_tc_level_list_equiv" t3 [i32] (sfuWitTc, 1#64, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, LkHeapExt H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r = 1#32 → VLevel.ListEquiv [] []))
        (fun _ _ _ _ => False) ∧
      Γ "lk_obj_tag" t1 [i32] (pSort0, ()) m0
        (fun (t, ()) m1 => t = 3#32 ∧ m1 = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_expr_get_app_fn" t1 t1 (pSort0, ()) m0
        (fun (fn, ()) m1 => LiveExprIn H0 fn (.sort .zero) ∧ m1 = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_delta" t2 t1 (sfuWitTc, pSort0, ()) m0
        (fun (_, ()) m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_pset_contains" t5 [i32] (sfuWitRt, 0#64, sfuWitSt + 184#64, pSort0, pSort1, ()) m0
        (fun (_, ()) m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      -- Group 3 (`18/18` WHNF): 10 live calls in `Γ`!
      Γ "lk_tc_is_constructor_app" t2 [i32] (sfuWitTc, pSort0, ()) m0
        (fun (_, ()) m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_is_quot_name" t1 [i32] (1#64, ()) m0
        (fun (r, ()) m1 => (r ≠ 1#32 ∧ r ≠ 2#32 ∧ r ≠ 3#32) ∧ m1 = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_expr_to_nat_val" t1 t1 (pSort0, ()) m0
        (fun (_, ()) m1 => m1 = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_name_is_nat_op" t1 [i32] (1#64, ()) m0
        (fun (_, ()) m1 => m1 = m0) (fun _ _ _ _ => False) ∧
      Γ "lk_nat_succ" t3 t1 (sfuWitRt, 0#64, 1#64, ()) m0
        (fun (v1, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          SfStrictTcInvHLe cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (v1 ≠ 0#64 → FreshOwnedH H0 H1 S0 v1 ∧ LiveNatIn H1 v1 1))
        (fun _ _ _ _ => False) ∧
      Γ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1 (sfuWitRt, 0#64, 2#32, 3#64, 5#64, ()) m0
        (fun (res, ()) m1 => ∃ H1,
          SfStrictTcInvHLe cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (res ≠ 0#64 → H0 ⊆_heap H1 ∧ LiveExprIn H1 res (.lit (.natVal 3))))
        (fun _ _ _ _ => False) ∧
      Γ "lk_lit_mk_nat" t2 t1 (sfuWitRt, 3#64, ()) m0
        (fun (lit, ()) m1 => ∃ H1,
          SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if lit = 0#64 then R0 else rcAdd1 R0 lit) Fr0 .empty [] 100 m1 ∧
          (lit ≠ 0#64 → LiveLitIn H1 lit (.natVal 1) ∧
            Γ "lk_expr_mk_lit" t2 t1 (sfuWitRt, lit, ()) m1
              (fun (eLit, ()) m2 => ∃ H2,
                SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H2
                  (if eLit = 0#64 then R0 else rcAdd1 R0 eLit) Fr0 .empty [] 100 m2 ∧
                (eLit ≠ 0#64 → LiveExprIn H2 eLit (.lit (.natVal 1))))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_mk_const" t3 t1 (sfuWitRt, 1#64, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, Consuming2To1H S0 H0 H1 1#64 1#64 r ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.const .anonymous [])))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_mk_app" t3 t1 (sfuWitRt, pSort0, pSort1, ()) m0
        (fun (r, ()) m1 => ∃ H1, Consuming2To1H S0 H0 H1 pSort0 pSort1 r ∧
          ConsumingStepListH S0 H0 H1 [pSort0, pSort1] r ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.app (.sort .zero) (.sort (.succ .zero)))))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_instantiate_lparams" t5 t1 (sfuWitRt, 0#64, pSort0, 1#64, 1#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, LkHeapExt H0 H1 ∧ BorrowStepH S0 H0 H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.sort .zero)))
        (fun _ _ _ _ => False) ∧
      -- Group 4 (`15/15` Struct): two-step `u64VecAlloc` fresh+grow, `validateFvars`,
      -- `mkCdeclFresh`, `dontCare -> bvar -> inst1 -> beta`, `instRev`, `objVecFree`!
      Γ "lk_tc_u64_vec_alloc" t3 t1 (sfuWitRt, 0#64, 1#64, ()) m0
        (fun (raw1, ()) m1 =>
          (raw1 = 0#64 ∧ SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m1) ∨
          (raw1 ≠ 0#64 ∧ ∃ Fr1, objVecFrameF sfAssemblyFrameOps Fr0 raw1 1#64 [] Fr1 ∧
            SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr1 .empty [] 100 m1 ∧
            Γ "lk_tc_u64_vec_alloc" t3 t1 (sfuWitRt, raw1, 4#64, ()) m1
              (fun (raw2, ()) m2 =>
                (raw2 = 0#64 ∧ SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr1 .empty [] 100 m2) ∨
                (raw2 ≠ 0#64 ∧ ∃ Fr2, objVecFrameF sfAssemblyFrameOps Fr0 raw2 4#64 [] Fr2 ∧
                  SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr2 .empty [] 100 m2))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_lctx_validate_fvars" t3 [i32] (sfuWitTc + 8#64, 0#64, 0#64, ()) m0
        (fun (_, ()) m1 => SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
        (sfuWitRt, sfuWitTc + 8#64, sfuWitSt + 24#64, 1#64, pSort0, 0#32, ()) m0
        (fun (fv, ()) m1 => ∃ H1, BorrowStepH S0 H0 H1 ∧
          ((fv = 0#64 ∧ SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1) ∨
           (fv ≠ 0#64 ∧ FreshOwnedH H0 H1 S0 fv ∧
             ∃ cur' R' fid, (cell64 (sfuWitTc + 8#64) cur' ⋆ R') m1 ∧
               LkLctxPushBagSafeH H1 S0 1#64 cur' fv ∧ vLCtxFreshFVar .empty fid ∧
               LiveExprIn H1 fv (.fvar fid))))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_mk_dont_care" t1 t1 (sfuWitRt, ()) m0
        (fun (rDc, ()) m1 => ∃ H1, H0 ⊆_heap H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (rDc ≠ 0#64 → LiveExprIn H1 rDc lkDontCareExpr ∧
            Γ "lk_expr_mk_bvar" t2 t1 (sfuWitRt, 1#64, ()) m1
              (fun (rBv, ()) m2 => ∃ H2, H1 ⊆_heap H2 ∧
                SfStrictTcInvH cfg sfMissCodeSpecEnv H2 Fr0 .empty [] 100 m2 ∧
                (rBv ≠ 0#64 →
                  Γ "lk_expr_instantiate1" t3 t1 (sfuWitRt, rBv, rDc, ()) m2
                    (fun (rI, ()) m3 => ∃ H3, H2 ⊆_heap H3 ∧
                      SfStrictTcInvH cfg sfMissCodeSpecEnv H3 Fr0 .empty [] 100 m3 ∧
                      (rI ≠ 0#64 → LiveExprIn H3 rI lkDontCareExpr ∧
                        Γ "lk_expr_cheap_beta_reduce" t2 t1 (sfuWitRt, rI, ()) m3
                          (fun (rB, ()) m4 => ∃ H4, H3 ⊆_heap H4 ∧
                            SfStrictTcInvH cfg sfMissCodeSpecEnv H4 Fr0 .empty [] 100 m4 ∧
                            (rB ≠ 0#64 → LiveExprIn H4 rB lkDontCareExpr))
                          (fun _ _ _ _ => False)))
                    (fun _ _ _ _ => False)))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_instantiate_rev" t4 t1 (sfuWitRt, pSort0, 0#64, 0#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, H0 ⊆_heap H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.sort .zero)))
        (fun _ _ _ _ => False) ∧
      Γ "lk_expr_instantiate_rev" t4 t1 (sfuWitRt, pSort1, 0#64, 0#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, H0 ⊆_heap H1 ∧
          SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → LiveExprIn H1 r (.sort (.succ .zero))))
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_obj_vec_free" t3 [] (sfuWitRt, 0#64, 0#64, ()) m0
        (fun () m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1)
        (fun _ _ _ _ => False) ∧
      Γ "lk_tc_mk_app_slice" t5 t1 (sfuWitRt, pSort0, 0#64, 0#64, 0#64, ()) m0
        (fun (r, ()) m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (r ≠ 0#64 → H0 ⊆_heap H1 ∧ LiveExprIn H1 r (.sort .zero)))
        (fun _ _ _ _ => False) := by
  have hLift := sfStrict_lift_masterCbClosed RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono
  refine ⟨sfMasterTcCbEnv_sound RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono, ?_⟩
  obtain ⟨budC, oc, pSort0, pSort1, H0, m0, hMeta, hInv0, hStuck0, hS0, hS1, _⟩ := sfaWit_base_inv
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, none⟩
  let S0 := LkLiveObjAtH H0
  have hFr0 : LkExtFramed Fr0.tcFr.allocs Fr0.tcFr.mem := lkExtFramed_empty _
  have hLctx0 : SfStrictTcLctxInvH cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0 R0
      Fr0 .empty [] 100 m0 := ⟨hInv0, fun _ h => by cases h⟩
  have hAt0 : SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 :=
    hLctx0.to_strictAt
  have hSt0 : SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 := hAt0.to_invH
  have hLe0 : SfStrictTcInvHLe cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 := hSt0.to_le
  have hnd0 := hSt0.to_noDangling
  have hfp0 : LiveFootprint H0 S0 := liveFootprint_liveObj_w hnd0
  have hAll47 := sfStrict_all47_discharged_of_fullCompiled cfg sfMissCodeSpecEnv hMeta
  have hS0Live : LkLiveObjAtH H0 pSort0 := liveExprIn_liveObjAtH hS0
  have hS0Den : denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) [] (fun _ => 0) H0 .empty
      pSort0 (.sort .zero) :=
    ⟨.sort .zero, hS0, rfl, trExprCohSub_of_noProj trivial, .sort rfl⟩
  have hS0Ty : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have h0Nat : LiveNatIn H0 1#64 0 := Or.inl (Or.inl ⟨by decide, rfl⟩)
  have h1Nat : LiveNatIn H0 3#64 1 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have h2Nat : LiveNatIn H0 5#64 2 := Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; decide, rfl⟩)
  have hHead1 : ∃ Rcur, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rcur) m0 := by
    obtain ⟨_, _, ⟨_, dyn, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, hmem⟩, _⟩ := hSt0
    have hdyn1 : dyn.head = 1#64 := hch
    rw [hdyn1] at hmem; unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  refine ⟨budC, oc, pSort0, pSort1, H0, m0, hLctx0, hSt0, hLe0, hStuck0, hAll47, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- Group 1 (`CicRcBoundary`, 11 live calls):
  · exact hLift _ _ _ _ _ _ _ (sfStrict_inc_freshOwned_ok hSt0 hfp0 hS0Live
      (stuckSubgraph_of_allStuck_w hnd0 hStuck0 hS0Live)
      fun H1 m1 hbor hfr hm1 => ⟨H1, hbor, hfr, hm1⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_dec_drop_stuck_ok hSt0 hStuck0 hfp0
      (by rcases hS0Live with rfl | hsc | ⟨o, ho⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl hsc)
          · exact Or.inr (Or.inr (Or.inl ⟨o, ho, Or.inr (hStuck0 pSort0 o trivial ho)⟩)))
      fun _ H1 m1 _ hm1 => ⟨H1, hm1⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_checkLevel_ok hSt0 hfp0 (uE := .zero) rfl
      fun r H1 m1 hbor hm1 hok => ⟨H1, hbor, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_levelMkSucc_stuck_ok hSt0 hStuck0 hfp0 (uE := .zero) rfl
      (Nat.zero_le _) fun r H1 m1 hst hm1 hok => ⟨H1, hst, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_exprMkSort_stuck_ok hSt0 hStuck0 hfp0 (uE := .zero) rfl
      (Nat.zero_le _) fun r H1 m1 hst hm1 hok => ⟨H1, hst, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_levelEquiv_ok hSt0 hfp0 (u1E := .zero) (u2E := .zero)
      rfl rfl fun r H1 m1 _ hbor hm1 heqv =>
        ⟨H1, hbor, hm1, fun h2 h0 => heqv h2 h0 .zero .zero rfl rfl⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_mapFind_infer_sound (S := S0) hMeta.castMeta.inBound_wf hSt0
      hS0 (io := false) trivial rfl
      ⟨fun _ u' hl => by cases hl; decide, fun h => by cases h⟩
      fun _ H1 m1 _ hm1 _ => ⟨H1, hm1⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_lctxWhnfFvar_stuck_ok hMeta hSt0 hStuck0 hfp0 hS0Den
      fun r H1 m1 hbor hm1 hok => ⟨H1, hbor, hm1, fun hr0 => (hok hr0).1⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_isBoolTrue_sound hMeta hSt0 hS0Den
      fun _ m1 hm1 _ => hm1)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_isNatSucc_sound hMeta hAt0 hS0
      fun r H1 m1 _ hm1 _ => ⟨H1, hm1⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_strLitToCtor_sound hSt0 hfp0 hS0Den hS0Ty
      fun r H1 m1 hbor hm1 hok => ⟨H1, hbor, hm1, fun hr0 => (hok hr0).1⟩)
  -- Group 2 (`DeltaAlgExt` + `15/15` `TcDeltaLowerOpsCastH`, 5 live calls):
  · exact hLift _ _ _ _ _ _ _ (sfStrict_levelListEquiv_ok hSt0 (l1 := []) (l2 := []) rfl rfl
      fun r H1 m1 hext hm1 heq => ⟨H1, hext, hm1, fun hr1 => heq hr1 [] [] rfl rfl⟩)
  · exact hLift _ _ _ _ _ _ _ (hAll47.deltaOps.tag_expr_ok H0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      m0 _ hSt0 hS0 ⟨rfl, rfl⟩)
  · exact hLift _ _ _ _ _ _ _ (hAll47.deltaOps.getAppFn_ok H0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      m0 _ hSt0 hS0 fun _ hf => ⟨hf, rfl⟩)
  · exact hLift _ _ _ _ _ _ _ (hAll47.deltaOps.isDelta_ok H0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      m0 _ hSt0 hS0 fun _ H1 m1 _ hm1 _ => ⟨H1, hm1⟩)
  · exact hLift _ _ _ _ _ _ _ (hAll47.deltaOps.psetContains_fail_ok H0 Fr0 .empty [] 100 pSort0
      pSort1 (.sort .zero) (.sort (.succ .zero)) m0 _ hSt0
      (by obtain ⟨envP, R0, hP⟩ := hAll47.deltaOps.inv_ptrs hSt0
          exact ⟨cell64 (cfg.base.st + 16#64) envP ⋆ R0, by fperm hP⟩)
      hS0 hS1 fun _ H1 m1 _ hm1 => ⟨H1, hm1⟩)
  -- Group 3 (`18/18` WHNF, 10 live calls):
  · exact hLift _ _ _ _ _ _ _ (sfStrict_isCtorApp_ok hSt0 hfp0 hS0 fun _ H1 m1 _ hm1 _ => ⟨H1, hm1⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_isQuotName_ok hSt0 (nmN := .anonymous) rfl
      fun r h1 h2 h3 =>
        ⟨⟨(fun hr => by cases h1 hr), (fun hr => by cases h2 hr), (fun hr => by cases h3 hr)⟩, rfl⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_exprToNatVal_ok hSt0 hS0 fun _ _ => rfl)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_nameIsNatOp_ok hSt0 (nm := .anonymous) rfl
      fun _ _ _ _ _ _ => rfl)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_natSucc_ok_le hLe0 hfp0 h0Nat
      fun v1 H1 m1 hbor hm1 hok => ⟨H1, hbor, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_reduceNatBinop_ok_le hLe0 (op := 2#32) h1Nat h2Nat
      fun res H1 m1 hm1 _ hok =>
        ⟨H1, hm1, fun hr0 => let ⟨hle, _, hLit, _⟩ := hok hr0; ⟨hle, hLit (Or.inl rfl)⟩⟩)
  · refine hLift _ _ _ _ _ _ _ (sfStrict_litMkNat_owned_ok
      (sfStrictAt_add_scalar_w hAt0 (by decide)) h1Nat
      fun lit H1 m1 _ hm1 hlit => ⟨H1, hm1, fun hl0 => ⟨(hlit hl0).2.2, ?_⟩⟩)
    rw [ite_eq_right hl0] at hm1
    exact hLift _ _ _ _ _ _ _ (sfStrict_exprMkLit_owned_ok hm1 (hlit hl0).2.2
      fun eLit H2 m2 _ hm2 heLit => ⟨H2, hm2, fun he0 => (heLit he0).2.2⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_exprMkConst_stuck_ok hSt0 hStuck0 hfp0 (nmN := .anonymous)
      (us := []) rfl rfl (fun _ h => nomatch h)
      fun r H1 m1 hst hm1 hok => ⟨H1, hst, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_exprMkApp_stuck_ok hSt0 hStuck0 hfp0 hS0 hS1
      fun r H1 m1 h21 hls hm1 hok => ⟨H1, h21, hls, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_exprInstLparams_fast_ok (Or.inl rfl)
      (Nat.zero_le _) hAt0 hfp0 hS0 (lps0 := []) (us := []) rfl rfl
      fun r H1 m1 hext hbor hm1 hok => ⟨H1, hext, hbor, hm1.to_invH, hok⟩)
  -- Group 4 (`15/15` Struct: two-step `u64VecAlloc` fresh+grow, `validateFvars`, `mkCdeclFresh`,
  -- `dontCare -> bvar -> inst1 -> beta`, `instRev`, `objVecFree`!):
  · refine hLift _ _ _ _ _ _ _ (sfStrict_u64VecAlloc_grow_ok hFr0 (objVecFrameF_nil _ Fr0)
      (fun h => absurd rfl h) hSt0 (by decide) (Nat.zero_le _) (by decide) fun raw1 m1 hres1 => ?_)
    rcases hres1 with ⟨rfl, hm1⟩ | ⟨hr1, Fr1, hvec1, hm1⟩
    · exact Or.inl ⟨rfl, hm1⟩
    · refine Or.inr ⟨hr1, Fr1, hvec1, hm1, ?_⟩
      exact hLift _ _ _ _ _ _ _ (sfStrict_u64VecAlloc_grow_ok hFr0 hvec1 (fun _ => by decide) hm1
        (by decide) (Nat.zero_le _) (by decide) fun raw2 m2 hres2 => hres2)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_lctxValidateFvars_ok (objVecFrameF_nil _ Fr0) rfl
      (fun _ hi => by cases hi) hSt0 fun _ m1 hm1 => hm1)
  · refine hLift _ _ _ _ _ _ _ (sfStrict_mkCdeclFresh_ok (biE := .default) hMeta
      (show sfuWitSt + 24#64 ≠ 0#64 from by decide) hLctx0
      hHead1 hStuck0 hfp0 (Or.inr (Or.inl (by decide))) (nmN := .anonymous) rfl hS0 rfl rfl
      (fun _ _ => trExprCohSub_of_noProj trivial) (.sort rfl) (by decide) hS0Ty
      fun fv H1 m1 hbor hres => ⟨H1, hbor, ?_⟩)
    rcases hres with ⟨rfl, _, _, hm1⟩ |
        ⟨hfv0, hfr, cur', R', fid, hc', _, _, _, hbag, hfresh, hfvL, _⟩
    · exact Or.inl ⟨rfl, hm1.to_strict⟩
    · exact Or.inr ⟨hfv0, hfr, cur', R', fid, hc', hbag, hfresh, hfvL⟩
  · refine hLift _ _ _ _ _ _ _ (sfStrict_tcMkDontCare_ok hSt0 fun rDc H1 m1 hle1 hm1 hDc => ?_)
    refine ⟨H1, hle1, hm1, fun hrDc => ⟨(hDc hrDc).1, ?_⟩⟩
    refine hLift _ _ _ _ _ _ _ (sfStrict_exprMkBVar_ok hm1 (n := 0)
      (Or.inl (Or.inl ⟨by decide, rfl⟩)) (by decide) fun rBv H2 m2 hle2 hm2 hBv => ?_)
    refine ⟨H2, hle2, hm2, fun hrBv => ?_⟩
    have hDc2 : LiveExprIn H2 rDc lkDontCareExpr := liveExprIn_mono hle2 (hDc hrDc).1
    refine hLift _ _ _ _ _ _ _ (sfStrict_exprInstantiate1_ok hm2 (hBv hrBv) hDc2
      (Nat.zero_le _) fun rI H3 m3 hle3 hm3 hI => ?_)
    refine ⟨H3, hle3, hm3, fun hrI => ⟨hI hrI, ?_⟩⟩
    exact hLift _ _ _ _ _ _ _ (sfStrict_exprCheapBetaReduce_ok hm3 (hI hrI) (by decide)
      fun rB H4 m4 hle4 hm4 hB => ⟨H4, hle4, hm4, hB⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_instRev_objVec_ok (objVecFrameF_nil _ Fr0) hSt0 hS0
      (substEs := []) trivial rfl (by decide) (Nat.zero_le _) fun r H1 m1 hle1 hm1 hok =>
        ⟨H1, hle1, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_instRev_u64Vec_ok (u64VecFrameF_nil _ Fr0) hSt0 hS1
      (substEs := []) trivial rfl (by decide) (Nat.zero_le _) fun r H1 m1 hle1 hm1 hok =>
        ⟨H1, hle1, hm1, hok⟩)
  · exact hLift _ _ _ _ _ _ _ (sfStrict_tcObjVecFree_ok hFr0 (capB := 0) rfl
      (Or.inl ⟨rfl, rfl, hSt0⟩) fun H1 m1 hm1 => ⟨H1, hm1⟩)
  · have hOwn0 : SfStrictTcOwned cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 [pSort0] m0 := by
      refine ⟨.empty, rcUnit pSort1, ?_⟩
      have hReq : rcAddList (rcUnit pSort1) [pSort0] = R0 := by
        funext p; simp only [R0, rcAddList, rcAdd1, rcUnit]; omega
      rw [hReq]; exact hAt0
    exact hLift _ _ _ _ _ _ _ (sfStrict_structMkAppSlice_ok (objVecFrameF_nil _ Fr0) hOwn0 hS0
      (argEs := []) rfl rfl (fun _ hi => by cases hi) (by decide)
      fun r H1 m1 hm1 hok => ⟨H1, hm1, hok⟩)

end

-- Compile-time `isForall = false` check on `sfStrict_masterCbClosed_all4Groups_witness`!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``sfStrict_masterCbClosed_all4Groups_witness
    | throwError "missing sfStrict_masterCbClosed_all4Groups_witness"
  if info.type.isForall then
    throwError "sfStrict_masterCbClosed_all4Groups_witness must be 0-hypothesis"

/-! ## `#assert_std3` Axiom Hygiene Guard (100% Direct Public Coverage) -/

#assert_std3 sfStrict_masterCbClosed_all4Groups_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWitness
