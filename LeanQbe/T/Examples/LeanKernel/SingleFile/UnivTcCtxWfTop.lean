/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictNat
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictUnfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictLctx
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB` Unified `725`-Fn TypeChecker + `47/47` Strict Bridge + `AddDecl` Capstone
(`SingleFile/UnivTcCtxWfTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) Wave-E6 capstone bridging
`SF-E5-TcStrictBridge` (`47/47` zero-`Γrem`) + `SF-E5-MetaInd` (`CtxWfCastB`-guarded
`SfMetaIndWfMetaBundle` / `SfMetaIndState7` + `CrMetaBaseWf`) + `102`-fn cyclic `lkTcFullRecMod` +
`SF-E5-TcCbUnified` (`9/9` callback wrappers) inside ONE closed zero-mock **`725`-unique-fn** real
compiled C0 environment **`sfMasterTcCbClosedEnv ro Ψ`**:

1. **Exact `47/47` (`51/51`) Zero-`Γrem` Strict Bridge on `SfStrictCtxWfInvH*` (`0` raw `Γ`):**
   - `sfStrictCtxWfInvH*_eq_strict`: `propext` + `funext` equalities identifying
     `SfStrictCtxWfInvH*` with `SfStrictTcInvH*` via `liveVLCtxChainWfCastB_to_ctxWfCastB`.
   - `SfStrictCtxWfCicRcDischarged` (`16/16` self-closed from **`SfUnifiedCicMetaWf`** — ZERO
     unguarded `nat_succ_arg_ty`!), `SfStrictCtxWfStructAlgDischarged` (`15/15` with
     `mkCdeclFresh_ok` from **`TcCastMeta`** — ZERO `SfUnifiedCicMeta`!), and complete `47/47`
     (`51/51`) **`SfStrictCtxWfAll47Discharged`** directly discharged from:
     - `SfUnifiedCicMetaWf` (`sfStrictCtxWf_all47_of_cicMetaWf`),
     - `SfMetaIndWfMetaBundle` (`sfStrictCtxWf_all47_of_metaIndWf`), AND
     - `SfMetaIndState7` + `CrMetaBaseWf` (`sfStrictCtxWf_all47_of_state7`),
     plus upstream `sfStrict_all47_lift_ctxWf` compatibility lift!
2. **`CtxWfCastB`-Guarded Wave-D Meta & Lower-Layer Contracts (`0` raw-`Γ` `→ False` fields):**
   - **`SfCtxWfTcMetaBundle`**: ZERO unguarded `CastBTypeTo13`, ZERO unguarded
     `PiDomTransferCastB`, ZERO `PiDomEqCastB`, ZERO `hCast13`, ZERO `SfUnifiedCicMeta` —
     discharged directly from `SfMetaIndWfMetaBundle` (including unconditional `pi_spine_bound_wf`
     via `pi_spine_bound_of_dEnvModel_oc`!).
   - **`SfCtxWfLowerTriadH`** & **`SfCtxWfWaveDBridgeH`**: clean `CtxWfCastB`-guarded contract
     targeting **`invH := SfStrictCtxWfInvH cfg Ψ`** on closed zero-mock
     `sfFullTcExtEnv Ψ sfMasterBotRemEnv`.
3. **Closed `725`-Fn Cyclic `102`-Fn `lkTcFullRecMod` Soundness on `SfStrictCtxWfInvH`:**
   - `SfStrictCtxWfInvLp0` (`*(tc + 40#64) = 0#64` exact post-`lk_tc_init` state carrying
     `CtxWfCastB`), `sfCtxWf_lk_tc_ensure_sort_closed_sound`,
     `sfCtxWf_lk_tc_check_lp0_closed_sound`, and **`sfCtxWf_lkTcFullRec_masterClosed_sound`**
     (ALL `6 + 2` cyclic entry points directly inside closed `725`-fn `sfMasterTcCbClosedEnv ro Ψ`,
     `0` `Γrem`, `0` mocks, `0` shadowing!).
4. **Closed `725`-Fn `TcSoundOpsBCast` & Headline Capstone Theorems:**
   - `SfCtxWfCbBridgeH`, `sfCtxWf_tcSoundOpsBCast_of_metaIndWf`,
     `sfCtxWf_tcSoundOpsBCast_of_state7`, `sfCtxWf_addDeclStep_castB_sound_of_metaIndWf`,
   - **`sfCtxWf_tcSoundOpsBCast_and_addDeclStep_of_metaIndWf`** (**HEADLINE CAPSTONE**),
   - `sfCtxWf_tcSoundOpsBCast_and_addDeclStep_unbounded_of_metaIndWf`, and
   - `sfCtxWf_tcSoundOpsBCast_and_all47_of_state7`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap LkPersistMap)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt (LkTwoZoneExtInv LkExtFramed)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs (lkEnvRuntimeSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl (lk_env_add_decl)
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert hiding envOr
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs (lkTypeCheckerMem lkKernelDiagMem
  lkTcSetErrSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2 (lkTcCoreRecFns lkTcCoreStepEnv)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcStateClosedSpecs)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon (func_wp_to_wpRoInd)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (sep_cell64_replace)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcCaches SfCacheSlot SfPsetSlot)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
  (TcDeltaCastMeta TcDeltaLowerOpsCastH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (TcDefEqStructCastBMetaCore PiSpineBoundCastB LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase (vLCtxFreshFVar)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2 (TcLowerDeepInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3 (TcLowerDefEqInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicClose (lkTcFullCicH_ind)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3 hiding SfStrictPolyInstBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf hiding SfStrictPolyInstBridge
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop (SfCompiledCbBridgeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveDepth
  (pi_spine_bound_of_dEnvModel_oc)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveCrWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictLctx
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfTop leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

local macro "mlistT" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

private theorem cWrapExpE_mono_t {Γc : Env} {fn : Sym} {as : List Ty} {tc : BitVec 64}
    {mkArgs : BitVec 64 → Tup Val as} {m : Mem 64} {Q1 Q2 : Post [i64]} {X1 X2 : XPost}
    (h : cWrapExpE Γc fn as tc mkArgs m Q1 X1) (himp : ∀ r m', Q1 r m' → Q2 r m') :
    cWrapExpE Γc fn as tc mkArgs m Q2 X2 := by
  rcases h with ⟨st, R1, h1, rt, R2, h2, ⟨P, hcall, hk⟩⟩
  refine ⟨st, R1, h1, rt, R2, h2, P, hcall, fun ⟨ok, v, err, ⟨⟩⟩ m1 hp => ?_⟩
  have hstep := hk (ok, v, err, ()) m1 hp
  dsimp only at hstep ⊢
  cases ok
  · simp only [↓reduceIte] at hstep ⊢
    rcases hstep with ⟨cur, R3, h3, hbr⟩
    refine ⟨cur, R3, h3, ?_⟩; dsimp only at hbr ⊢
    by_cases hc : cur = 0#32 ∧ err ≠ 0#32
    · rw [ite_eq_left hc] at hbr ⊢
      rcases hbr with ⟨P2, hc2, hk2⟩
      exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩
    · rw [ite_eq_right hc] at hbr ⊢; exact himp _ _ hbr
  · simp only [Bool.true_eq_false, ↓reduceIte] at hstep ⊢
    rcases hstep with ⟨P2, hc2, hk2⟩
    exact ⟨P2, hc2, fun r m2 hp2 => himp _ _ (hk2 r m2 hp2)⟩

private theorem swap_cell64_exists_t {a v0 v1 : BitVec 64} {R : Mem 64 → Prop} {m0 : Mem 64}
    (hm0 : (cell64 a v0 ⋆ R) m0) :
    ∃ mR m1, (cell64 a v0 ⋆ Eq mR) m0 ∧ R mR ∧ (cell64 a v1 ⋆ Eq mR) m1 ∧
      (cell64 a v1 ⋆ R) m1 := by
  obtain ⟨mc0, mR, hu0, hd0, hc0, hR⟩ := sep_iff.mp hm0
  have hc0Eq : mc0 = (scalarToBytes i64 v0).At a := hc0.symm
  have hd1 : ((scalarToBytes i64 v1).At a).inter mR = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro q; rw [getElem?_empty]
    cases hq : (((scalarToBytes i64 v1).At a).inter mR)[q]? with
    | none => rfl
    | some _ =>
      have hmi : q ∈ ((scalarToBytes i64 v1).At a).inter mR :=
        Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [hq]; rfl)
      rw [inter_eq, mem_inter_iff] at hmi
      have hq0 : q ∈ mc0 := by
        rw [hc0Eq, mem_At_iff, scalarToBytes_length i64 v0]
        rw [mem_At_iff, scalarToBytes_length i64 v1] at hmi; exact hmi.1
      have hbad : q ∈ mc0.inter mR := by rw [inter_eq, mem_inter_iff]; exact ⟨hq0, hmi.2⟩
      rw [hd0] at hbad; exact absurd hbad (by simp)
  exact ⟨mR, ((scalarToBytes i64 v1).At a).union mR,
    sep_iff.mpr ⟨mc0, mR, hu0, hd0, hc0, rfl⟩, hR,
    sep_iff.mpr ⟨_, mR, rfl, hd1, rfl, rfl⟩,
    sep_iff.mpr ⟨_, mR, rfl, hd1, rfl, hR⟩⟩

public section

/-! ## 1. `SfStrictCtxWfInvH* = SfStrictTcInvH*` & Complete `47/47` Zero-`Γrem` Strict Bridge -/

theorem sfStrictCtxWfInvHAt_eq_strict {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfInvHAt cfg Ψ = SfStrictTcInvHAt cfg Ψ := by
  funext fvSt H R Fr Δ lps k m
  exact propext ⟨fun h => h.1, SfStrictCtxWfInvHAt.of_strict⟩

theorem sfStrictCtxWfInvHAtLe_eq_strict {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfInvHAtLe cfg Ψ = SfStrictTcInvHAtLe cfg Ψ := by
  funext fvSt H R Fr Δ lps k m
  exact propext ⟨fun h => h.1, fun h => ⟨h, SfStrictTcInvHAtLe.to_ctxWf h⟩⟩

theorem sfStrictCtxWfInvH_eq_strict {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfInvH cfg Ψ = SfStrictTcInvH cfg Ψ := by
  funext H Fr Δ lps k m
  exact propext sfStrictCtxWfInvH_iff_strict

theorem sfStrictCtxWfInvHLe_eq_strict {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfInvHLe cfg Ψ = SfStrictTcInvHLe cfg Ψ := by
  funext H Fr Δ lps k m
  exact propext ⟨fun h => h.1, SfStrictCtxWfInvHLe.of_strict⟩

theorem sfStrictCtxWfOwned_eq_strict {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfOwned cfg Ψ = SfStrictTcOwned cfg Ψ := by
  funext H Fr Δ lps k owned m
  exact propext ⟨fun h => h.1, SfStrictCtxWfOwned.of_strict⟩

theorem sfStrictCtxWfLctxInvH_eq_strict {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfLctxInvH cfg Ψ = SfStrictTcLctxInvH cfg Ψ := by
  funext fvSt ng H R Fr Δ lps k m
  exact propext ⟨fun h => h.1, SfStrictCtxWfLctxInvH.of_strict⟩

/-- **Complete `16/16` Self-Closed `SfStrictCtxWfCicRcDischarged`** directly on
`SfStrictCtxWfInvHAt` / `SfStrictCtxWfInvH` + `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` unguarded
`nat_succ_arg_ty` — discharged natively from `SfUnifiedCicMetaWf`!). -/
structure SfStrictCtxWfCicRcDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  inc_ok : ∀ fvSt H R S Fr Δ lps k o m (Q : Post []),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (rcAdd1 R o) Fr Δ lps k m' → Q () m') →
    sfFullCompiledTcEnv Ψ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_drop_owned_ok : ∀ fvSt H R Fr Δ lps k o m (Q : Post [i32]),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H (rcAdd1 R o) Fr Δ lps k m →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q r m') →
    sfFullCompiledTcEnv Ψ "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i32]),
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveLevelIn H u uE →
    (∀ r H' m', BorrowStepH S H H' → SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_check_level" t2 [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ fvSt H R Fr Δ lps k u uE m (Q : Post t1),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H (rcAdd1 R u) Fr Δ lps k m → LiveLevelIn H u uE →
    uE.DepthBounded →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_level_mk_succ" t2 t1 (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ fvSt H R Fr Δ lps k u uE m (Q : Post t1),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H (rcAdd1 R u) Fr Δ lps k m → LiveLevelIn H u uE →
    uE.DepthBounded →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ H S Fr Δ lps k u1 u2 u1E u2E m (Q : Post [i32]),
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveLevelIn H u1 u1E → LiveLevelIn H u2 u2E →
    (∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' → SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ u1' u2', lkLevelToVLevel lps u1E = some u1' →
        lkLevelToVLevel lps u2E = some u2' → u1'.Equiv u2') → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_level_is_equivalent" t4 [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ fvSt H R Fr Δ lps k (slot : SfCacheSlot) kE val m (Q : Post [i32]),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE val →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_map_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, val, ()) m Q
      (fun _ _ _ _ => False)
  psetInsert_ok : ∀ fvSt H R Fr Δ lps k (slot : SfPsetSlot) a b m (Q : Post [i32]),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot a b →
    (∀ r H' m', H ⊆_heap H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_pset_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, a, b, ()) m Q
      (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ H S Fr Δ lps k (io : Bool) e eE m (Q : Post t1),
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveExprIn H e eE → LkExprFVarsIn Δ eE → UnivTcFullCicBase.lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit H' m', BorrowStepH S H H' → SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_map_find" t4 t1
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  litType_ok : ∀ fvSt H R S Fr Δ lps k lit l m (Q : Post t1),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S → LiveLitIn H lit l →
    ((∃ n, l = .natVal n) → env.constants vNameNat ≠ none) →
    ((∃ bs, l = .strVal bs) → env.constants vNameString ≠ none) →
    (∀ ty H' m', BorrowStepH S H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if ty = 0#64 then R else rcAdd1 R ty) Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lit_type" t2 t1 (cfg.base.rt, lit, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ fvSt H R S Fr Δ lps k e e' m (Q : Post t1),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H' = H.incAtN r 1 ∧ LkLiveObjAtH H r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" t2 t1 (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ fvSt H R Fr Δ lps k e e' Aty m (Q : Post t1),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m → sfRcReach cfg H R e →
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded) →
    UnivTcStrictBridgeCic3.SfStrictPolyInstBridge cfg Ψ →
    (∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if nxt = 0#64 then R else rcAdd1 R nxt) Fr Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    (cfg.base.hooks = 0#64 →
      sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
        (fun _ _ _ _ => False))
  accel_plain_ok : ∀ fvSt H R Fr Δ lps k e m (Q : Post t1),
    cfg.base.hooks = 0#64 → SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    (∀ ar H' m', H' = H → m' = m → LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if ar = 0#64 then R else rcAdd1 R ar) Fr Δ lps k m' →
      ar = 0#64 → Q (ar, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ H Fr Δ lps k e e' m (Q : Post [i32]),
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ fvSt H R Fr Δ lps k e eE m (Q : Post t1),
    SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_is_nat_succ" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  strLitToCtor_sound : ∀ H S Fr Δ lps k e e' Aty m (Q : Post t1),
    SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ r H' m', BorrowStepH S H H' → SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False)

/-- Direct `0`-`Γrem` discharge of ALL `16/16` self-closed `SfStrictCtxWfCicRcDischarged`
functions directly on `sfFullCompiledTcEnv Ψ` from **`SfUnifiedCicMetaWf`** (**ZERO** unguarded
`nat_succ_arg_ty`!). -/
theorem sfStrictCtxWf_cicRcDischarged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv) :
    SfStrictCtxWfCicRcDischarged cfg Ψ where
  inc_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hfp ho hQ =>
    sfStrict_inc_ok hm.1 hfp ho fun H' m' he hb hm' => hQ H' m' he hb (.of_strict hm')
  dec_drop_owned_ok := fun _ _ _ _ _ _ _ _ _ _ hm hQ =>
    sfStrict_dec_drop_owned_ok hm.1 fun r H' m' hle hm' => hQ r H' m' hle (.of_strict hm')
  checkLevel_ok := fun _ _ _ _ _ _ _ _ _ _ hm hfp hu hQ =>
    sfStrict_checkLevel_ok hm.1 hfp hu fun r H' m' hb hm' hr => hQ r H' m' hb (.of_strict hm') hr
  levelMkSucc_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hu hdb hQ =>
    sfStrict_levelMkSucc_owned_ok hm.1 hu hdb fun r H' m' hle hm' hr =>
      hQ r H' m' hle (.of_strict hm') hr
  exprMkSort_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm hu hdb hQ =>
    sfStrict_exprMkSort_owned_ok hm.1 hu hdb fun r H' m' hle hm' hr =>
      hQ r H' m' hle (.of_strict hm') hr
  levelEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm hfp h1 h2 hQ =>
    sfStrict_levelEquiv_ok hm.1 hfp h1 h2 fun r H' m' he hb hm' hr =>
      hQ r H' m' he hb (.of_strict hm') hr
  mapInsert_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm hok hQ =>
    sfStrict_mapInsert_ok hm.1 hok fun r H' m' hle hm' => hQ r H' m' hle (.of_strict hm')
  psetInsert_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ hm hok hQ =>
    sfStrict_psetInsert_ok hm.1 hok fun r H' m' hle hm' => hQ r H' m' hle (.of_strict hm')
  mapFind_infer_sound := fun _ _ _ _ _ _ _ _ _ _ _ hm he hfv hlc hpre hQ =>
    sfStrict_mapFind_infer_sound hMeta.castMeta.inBound_wf hm.1 he hfv hlc hpre
      fun hit H' m' hb hm' hr => hQ hit H' m' hb (.of_strict hm') hr
  litType_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfCtxWf_litType_ok hMeta
  lctxWhnfFvar_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfCtxWf_lctxWhnfFvar_ok hMeta.castMeta
  unfoldDef_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfCtxWf_unfoldDef_sound hMeta
  accel_plain_ok := fun _ _ _ _ _ _ _ _ _ _ hh hm hQ =>
    sfStrict_accel_plain_at_sound hh hm.1 fun ar H' m' hH hm' hle hat har =>
      hQ ar H' m' hH hm' hle (.of_strict hat) har
  isBoolTrue_sound := fun _ _ _ _ _ _ _ _ _ => sfCtxWf_isBoolTrue_sound hMeta
  isNatSucc_sound := fun _ _ _ _ _ _ _ _ _ _ _ => sfCtxWf_isNatSucc_sound hMeta
  strLitToCtor_sound := fun _ _ _ _ _ _ _ _ _ _ _ hm hfp hd heT hQ =>
    sfStrict_strLitToCtor_sound hm.1 hfp hd heT fun r H' m' hb hm' hr =>
      hQ r H' m' hb (.of_strict hm') hr

/-- **Complete `15/15` `SfStrictCtxWfStructAlgDischarged`** directly on `SfStrictCtxWfInvH*` +
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `SfUnifiedCicMeta` — `mkCdeclFresh_ok` takes
`TcCastMeta` directly!). -/
structure SfStrictCtxWfStructAlgDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  base14 : SfStrictStructAlgDischarged cfg Ψ
  mkCdeclFresh_ok : ∀ fvSt ng H R Fr S Δ lps k cur bn nmN bd bi dE d' u m (biE : LkBinderInfo)
      (Q : Post t1),
    TcCastMeta InBound bud env oc lkenv → cfg.base.st + 24#64 ≠ 0#64 →
    SfStrictCtxWfLctxInvH cfg Ψ fvSt ng H R Fr Δ lps k m →
    (∃ Rcur, (cell64 (cfg.base.tc + 8#64) cur ⋆ Rcur) m) →
    LkAllStuck H → LiveFootprint H S → S cur → LiveNameIn H bn nmN →
    LiveExprIn H bd dE → bi = biE.toU8.setWidth 32 → UnivTcFullCicBase.lkExprLC dE →
    (∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE) →
    TrExprS env lkenv lps Δ dE d' → InBound (u.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
          SfStrictCtxWfLctxInvH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (cfg.base.tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxPushBagSafeH H' S cur cur' fv ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           SfStrictCtxWfLctxInvH cfg Ψ
             (fun id => if id = fid then some (.cdecl dE) else fvSt id)
             (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
             ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False)

theorem sfStrictCtxWf_structAlgDischarged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictCtxWfStructAlgDischarged cfg Ψ where
  base14 := sfStrict_structAlgDischarged_of_fullCompiled cfg Ψ
  mkCdeclFresh_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ biE _ =>
    sfCtxWf_mkCdeclFresh_ok (biE := biE)

/-- **Master `47/47` (`51/51`) Zero-`Γrem` `CtxWfCastB` Strict Bridge Certificate
(`SfStrictCtxWfAll47Discharged`):**
Bundles ALL `4` discharged extern boundaries simultaneously on `SfStrictCtxWfInvH*` +
`sfFullCompiledTcEnv Ψ` with **ZERO** `SfUnifiedCicMeta`, **ZERO** unguarded `nat_succ_arg_ty`,
**ZERO** `Γrem`, **ZERO** mocks, **ZERO** `Env.override`! -/
structure SfStrictCtxWfAll47Discharged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  cic : SfStrictCtxWfCicRcDischarged cfg Ψ
  delta : SfStrictDeltaAlgDischarged cfg Ψ
  deltaOps : TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
    (SfStrictCtxWfInvH cfg Ψ) (sfFullCompiledTcEnv Ψ)
  whnf : SfStrictWhnfAlgDischarged cfg Ψ
  struct : SfStrictCtxWfStructAlgDischarged cfg Ψ

/-- **Master `47/47` (`51/51`) Zero-`Γrem` Assembly directly from `SfUnifiedCicMetaWf`!** -/
theorem sfStrictCtxWf_all47_of_cicMetaWf {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv) :
    SfStrictCtxWfAll47Discharged cfg Ψ where
  cic := sfStrictCtxWf_cicRcDischarged_of_fullCompiled cfg Ψ hMeta
  delta := sfStrict_deltaAlgDischarged_of_fullCompiled cfg Ψ
  deltaOps := by
    rw [sfStrictCtxWfInvH_eq_strict]; exact sfStrict_tcDeltaLowerOpsCastH_of_compiled cfg Ψ
  whnf := sfStrict_whnfAlgDischarged_of_fullCompiled cfg Ψ
  struct := sfStrictCtxWf_structAlgDischarged_of_fullCompiled cfg Ψ

/-- Direct `47/47` (`51/51`) discharge from `SF-E5-MetaInd`'s `SfMetaIndWfMetaBundle`! -/
theorem sfStrictCtxWf_all47_of_metaIndWf {InBound budSub bud env lkenv v okV Hsem Msem}
    (cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV) (Ψ : CodeSpecEnv)
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    SfStrictCtxWfAll47Discharged cfg Ψ :=
  sfStrictCtxWf_all47_of_cicMetaWf cfg Ψ (SfMetaIndWfMetaBundle.to_cicMetaWf B)

/-- Direct `47/47` (`51/51`) discharge from `SfMetaIndState7` + `CrMetaBaseWf` (`Sort 0..8`
headroom-7)! -/
theorem sfStrictCtxWf_all47_of_state7 {budSub bud env lkenv v okV Msem}
    (cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV) (Ψ : CodeSpecEnv)
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hCr : ∀ v0, CrMetaBaseWf InBound8 bud env v0) :
    SfStrictCtxWfAll47Discharged cfg Ψ :=
  sfStrictCtxWf_all47_of_cicMetaWf cfg Ψ (sfMetaIndState7_to_cicMetaWf S hCr)

/-- Direct compatibility lift of upstream `SfStrictAll47Discharged` onto `SfStrictCtxWfInvH`! -/
theorem sfStrict_all47_lift_ctxWf {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (h47 : SfStrictAll47Discharged cfg Ψ) :
    TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfStrictCtxWfInvH cfg Ψ) (sfFullCompiledTcEnv Ψ) ∧
    (∀ {H Fr Δ lps k m}, SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m ↔
      SfStrictTcInvH cfg Ψ H Fr Δ lps k m) :=
  ⟨by rw [sfStrictCtxWfInvH_eq_strict]; exact h47.deltaOps, fun {_ _ _ _ _ _} =>
    sfStrictCtxWfInvH_iff_strict⟩

/-- **Master `47/47` (`51/51`) Zero-Mock `725`-Fn `CtxWfCastB` Soundness Certificate:**
combines `SfStrictCtxWfAll47Discharged cfg Ψ` (directly from `SfUnifiedCicMetaWf`!), the unshadowed
`EnvSub` embedding into `sfMasterTcCbClosedEnv ro Ψ`, AND closed `725`-fn `Func.wpRoInd` soundness
(`sfMasterTcCbEnv_sound`)! -/
theorem sfStrictCtxWf_all47_masterCbClosed_certified {InBound bud env oc lkenv v okV}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv) :
    SfStrictCtxWfAll47Discharged cfg Ψ ∧
    EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ) ∧
    (∀ nm as bs xs m Q X,
      sfMasterTcCbClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) :=
  ⟨sfStrictCtxWf_all47_of_cicMetaWf cfg Ψ hMeta,
   sfStrict_lift_masterCbClosed ro Ψ hΨM,
   sfMasterTcCbEnv_sound ro Ψ hΨM⟩

/-! ## 2. `CtxWfCastB`-Guarded Wave-D Meta & Lower-Layer Contracts (`0` Unguarded-`Γ` Fields!) -/

/-- **Wave-E6 `CtxWfCastB`-Guarded TypeChecker Metatheory Bundle (`SfCtxWfTcMetaBundle`):**
100% guarded by `CtxWfCastB` — **ZERO** unguarded-`Γ` `→ False` fields (`CastBTypeTo13`,
`PiDomTransferCastB`, `PiDomEqCastB`, `hCast13`, `SfUnifiedCicMeta`)! -/
structure SfCtxWfTcMetaBundle (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (lkenv : LkEnv) (v : Nat → Nat) : Prop
    where
  castMeta : TcCastMeta InBound bud env oc lkenv
  deltaMeta : TcDeltaCastMeta InBound bud env oc lkenv
  cicMetaWf : SfUnifiedCicMetaWf InBound bud env oc lkenv
  structMetaCore : TcDefEqStructCastBMetaCore InBound bud env oc lkenv v
  spineWf : WhnfRecSpineMetaCastBWf InBound bud env oc lkenv v
  betaOneWf : BetaOneSoundCastBWf InBound bud env oc v
  castBTypeTo13Wf : CastBTypeTo13Wf InBound bud env oc v
  strengthenLcUninhWf : StrengthenLcUninhWf InBound bud env oc lkenv v
  pi_spine_bound_wf : ∀ {U Γ T w},
    CtxWfCastB InBound bud env oc U v Γ →
    InBound (w.eval v) →
    HasTypeCastB InBound bud env oc U v Γ T (.sort w) →
    ∃ d : Nat, PiSpineBoundCastB InBound bud env oc U v d Γ T
  hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false

/-- Direct zero-residual projection `SfMetaIndWfMetaBundle → SfCtxWfTcMetaBundle` (discharging
`pi_spine_bound_wf` unconditionally via `pi_spine_bound_of_dEnvModel_oc`!). -/
theorem SfMetaIndWfMetaBundle.to_ctxWfTcMeta {InBound budSub bud env lkenv v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem) :
    SfCtxWfTcMetaBundle InBound bud env (fun _ _ _ _ _ _ => False) lkenv v where
  castMeta := SfMetaIndWfMetaBundle.to_castMeta B
  deltaMeta := SfMetaIndWfMetaBundle.to_deltaMeta B
  cicMetaWf := SfMetaIndWfMetaBundle.to_cicMetaWf B
  structMetaCore := B.to_structMetaCore
  spineWf := B.hSpineWf
  betaOneWf := B.hBetaOneWf
  castBTypeTo13Wf := B.h13Wf
  strengthenLcUninhWf := B.hUninhWf
  pi_spine_bound_wf := fun _ _ _ =>
    pi_spine_bound_of_dEnvModel_oc Hsem B.htrEnv.wf_cast.closed B.hDModel (fun h => False.elim h)
  hnoEta := B.hnoEta

/-- **Closed Zero-Mock `SF-C2` Lower Triad on `SfStrictCtxWfInvH` (`SfCtxWfLowerTriadH`):**
Runs directly on `invH := SfStrictCtxWfInvH cfg Ψ` + closed zero-mock
`Γext := sfFullTcExtEnv Ψ sfMasterBotRemEnv` (`0` `Γrem`, `0` mocks, `0` shadowing)! -/
structure SfCtxWfLowerTriadH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  cic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfStrictCtxWfInvH cfg Ψ) cfg.base.M
    (sfFullTcExtEnv Ψ sfMasterBotRemEnv)
  deep : TcLowerDeepInvH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfStrictCtxWfInvH cfg Ψ)
    (sfFullTcExtEnv Ψ sfMasterBotRemEnv)
  defeq : TcLowerDefEqInvH SfAssemblyFrame InBound bud env oc lkenv v okV
    cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfStrictCtxWfInvH cfg Ψ)
    (sfFullTcExtEnv Ψ sfMasterBotRemEnv)

/-- **Clean Wave-D `CtxWfCastB` Body Contract (`SfCtxWfWaveDBridgeH`):**
Parameterizes cleanly over `CtxWfCastB`-guarded Wave-D meta (`SfCtxWfTcMetaBundle`) + `47/47`
zero-`Γrem` strict bridge (`SfStrictCtxWfAll47Discharged`) → `SfCtxWfLowerTriadH` on
`SfStrictCtxWfInvH` + `sfFullTcExtEnv Ψ sfMasterBotRemEnv` (**ZERO** unguarded-`Γ` fields!). -/
abbrev SfCtxWfWaveDBridgeH {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  SfCtxWfTcMetaBundle InBound bud env oc lkenv v →
  SfStrictCtxWfAll47Discharged cfg Ψ →
  SfCtxWfLowerTriadH cfg Ψ

/-! ## 3. Closed `725`-Fn Cyclic `102`-Fn `lkTcFullRecMod` Soundness on `SfStrictCtxWfInvH` -/

/-- Null-`lparams` (`*(tc + 40#64) = 0#64`) post-`lk_tc_init` strict invariant carrying
`CtxWfCastB` directly on `Δ.toVCtx`. -/
@[expose] def SfStrictCtxWfInvLp0 {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  ∃ (lp0 : BitVec 64) (R : Mem 64 → Prop),
    (cell64 (cfg.base.tc + 40#64) 0#64 ⋆ R) m ∧
    (∀ m', (cell64 (cfg.base.tc + 40#64) lp0 ⋆ R) m' →
      SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m')

/-- Real compiled `lk_tc_ensure_sort` on `SfStrictCtxWfInvH` directly inside closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ` (`0` `Γrem`, `0` mocks, `0` shadowing)! -/
theorem sfCtxWf_lk_tc_ensure_sort_closed_sound {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv) (T : SfCtxWfLowerTriadH cfg Ψ)
    {H S Fr k Δ lps e s x' e' w m X} (hv : okV lps)
    (hm : SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hSs : s = 0#64 ∨ S s)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') (hBw : InBound (w.eval v))
    (hx : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w)) :
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_ensure_sort" t3 t1 (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X := by
  have hmem : lk_tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
  have hmemL : lean__tc_ensure_sort ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT)
  have hmemC : lean__tc_ensure_sort_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT)
  have hfull := lkTcFullCicH_ind hmE T.cic T.deep T.defeq k
  have hCore : lkTcFullRecEnv (sfFullTcExtEnv Ψ sfMasterBotRemEnv) (kBudget cfg.base.M k 3 0)
      "lean__tc_ensure_sort_core" t4 tExpE (cfg.base.rt, cfg.base.tc, e, s, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')))
      (fun _ _ _ _ => False) :=
    hfull.ensureSortCore_ok (Nat.le_refl k) hv hm hfp hSe hSs hd hBw heT
      fun _ _ _ H' _ hbr hm' hr => ⟨H', hbr, hm', fun hok =>
        let ⟨hfr, uE, u', hdu, huL, hBu, hdeq⟩ := hr hok
        ⟨hfr, uE, u', lkLevelToVLevel_wf huL, hdu, huL, hBu, .defeq hBw hdeq hx⟩⟩
  have hWrap : lkTcFullRecEnv (sfFullTcExtEnv Ψ sfMasterBotRemEnv) (kBudget cfg.base.M k 4 0)
      "lean__tc_ensure_sort" t4 tExpE (cfg.base.rt, cfg.base.tc, e, s, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u')))
      (fun _ _ _ _ => False) := by
    have hpos := kBudget_pos cfg.base.M k 4 0
    rw [show kBudget cfg.base.M k 4 0 = (kBudget cfg.base.M k 4 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro
      (fn := lean__tc_ensure_sort) (by dsimp only [lkTcCoreRecFns]; mlistT) ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    exact cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M)) hmemC hCore
  have hTop : lkTcFullRecEnv (sfFullTcExtEnv Ψ sfMasterBotRemEnv) (kBudget cfg.base.M k 5 0)
      "lk_tc_ensure_sort" t3 t1 (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X := by
    have hpos := kBudget_pos cfg.base.M k 5 0
    rw [show kBudget cfg.base.M k 5 0 = (kBudget cfg.base.M k 5 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_ensure_sort) hmem ?_
    dsimp only [lkTcCoreStepEnv, lkTcEnsureSortSpec]
    exact cWrapExpE_mono_t (X1 := fun _ _ _ _ => False) (X2 := X)
      (fullWrapExpEH T.cic (kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M))
        lean__tc_ensure_sort hmemL _ rfl hm hfp (fun _ H' _ hbr hm' hr => ⟨H', hbr, hm', hr⟩) hWrap)
      (fun _ _ h => h)
  exact sfFullTcEnv_sub_master ro Ψ sfMasterBotRemEnv _ _ _ _ _ _ _
    (sfAssemblyFullEnv_of_fullRec Ψ _ (lkTcFullRecMod_mem_core hmem) hTop)

/-- Real compiled `lk_tc_check` from null-`lparams` `SfStrictCtxWfInvLp0` directly inside closed
`725`-fn `sfMasterTcCbClosedEnv ro Ψ` (`0` `Γrem`, `0` mocks, `0` shadowing)! -/
theorem sfCtxWf_lk_tc_check_lp0_closed_sound {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv) (T : SfCtxWfLowerTriadH cfg Ψ)
    {H S Fr k Δ lps e lp eE m X} (hv : okV lps)
    (hm : SfStrictCtxWfInvLp0 cfg Ψ H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hSe : S e) (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE) :
    sfMasterTcCbClosedEnv ro Ψ "lk_tc_check" t3 t1 (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X := by
  have hmem : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
  have hmemL : lean__tc_check ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT)
  have hmemC : lean__tc_infer_type_core ∈ lkTcFullRecMod.fns :=
    lkTcFullRecMod_mem_core (by dsimp only [lkTcCoreRecFns]; mlistT)
  have hfull := lkTcFullCicH_ind hmE T.cic T.deep T.defeq k
  obtain ⟨lp0, R0, hm0, hR0Inv⟩ := hm
  obtain ⟨mR0, m_lp0, hm0Eq, _, hmlp0Eq, hmlp0⟩ := swap_cell64_exists_t (v1 := lp0) hm0
  have hInv0 := hR0Inv m_lp0 hmlp0
  have hSwapToLp : ∀ m1, (cell64 (cfg.base.tc + 40#64) lp ⋆ Eq mR0) m1 →
      SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m1 := fun m1 hm1 => by
    obtain ⟨prevLp, Rp, hprev, _, hupd, _⟩ :=
      T.cic.inv_lparams H Fr Δ lps lps lp k m_lp0 hInv0 hdlp rfl
    have hpeq : prevLp = lp0 :=
      Option.some.inj ((loadVal_cell64 hprev).symm.trans (loadVal_cell64 hmlp0Eq))
    subst hpeq
    have hrep := sep_cell64_replace (by fperm hprev) hmlp0Eq hm1
    exact hupd m1 (by fperm hrep)
  have hPtrs0 : (∃ R1, (cell64 cfg.base.tc cfg.base.st ⋆ R1) m) ∧
      (∃ R2, (cell64 cfg.base.st cfg.base.rt ⋆ R2) m) := by
    rcases hInv0.1 with ⟨_, _, ⟨⟨_, dyn0, cs0, _, ngPfx0, ngIdx0, _, _, _, _, _, _, _, _, _, _,
      _, hmem0⟩, _⟩⟩
    have h0 : (cell64 (cfg.base.tc + 40#64) dyn0.lpP ⋆
        (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
         LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
           (allocMapUnion cs0.bufLive Fr.tcFr.allocs) ⋆
         lkLocalCtxMem (cfg.base.tc + 8#64) dyn0.head dyn0.numIdx cfg.base.pool ⋆
         cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
         cell (t := i32) (cfg.base.tc + 36#64) dyn0.er ⋆
         cell64 (cfg.base.tc + 48#64) dyn0.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn0.maxRecD ⋆
         cell64 (cfg.base.tc + 64#64) dyn0.fl ⋆
         lkKernelDiagMem (cfg.base.tc + 72#64) dyn0.err dyn0.pad dyn0.d1 dyn0.d2 dyn0.dn ⋆
         cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
         cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
         cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
         SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m_lp0 := by
      unfold lkTypeCheckerMem at hmem0; fperm hmem0
    have hpeq : dyn0.lpP = lp0 :=
      Option.some.inj ((loadVal_cell64 h0).symm.trans (loadVal_cell64 hmlp0Eq))
    subst hpeq
    have hmRep := sep_cell64_replace (by fperm h0) hmlp0Eq hm0Eq
    exact ⟨⟨_, by fperm hmRep⟩, ⟨_, by fperm hmRep⟩⟩
  have hLeanChk : lkTcFullRecEnv (sfFullTcExtEnv Ψ sfMasterBotRemEnv) (kBudget cfg.base.M k 1 0)
      "lean__tc_check" t4 tExpE (cfg.base.rt, cfg.base.tc, e, lp, ()) m
      (fun (ok, r, _, ()) m' => ∃ H', BorrowStepH S H H' ∧
        SfStrictCtxWfInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (ok = true → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r))
      (fun _ _ _ _ => False) := by
    have hpos := kBudget_pos cfg.base.M k 1 0
    rw [show kBudget cfg.base.M k 1 0 = (kBudget cfg.base.M k 1 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro
      (fn := lean__tc_check) (by dsimp only [lkTcCoreRecFns]; mlistT) ?_
    dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64, mWr64]
    refine ⟨0#64, Eq mR0, hm0Eq, fun m1 hm1s => ?_⟩
    have hInv1 := hSwapToLp m1 hm1s
    refine cCall_fullRec_fn (kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M)) hmemC
      (hfull.cut.inferTypeCore_plain (Nat.le_refl k) hv hInv1 hfp hSe hd (fun hc => by cases hc)
        ⟨fun _ => hLvlB, fun hc => by cases hc⟩ fun ok r err H2 m2 hbr2 hm2 hok => ?_)
    rcases hm2.1 with ⟨fv2, R2, ⟨⟨hFr2, dyn2, cs2, Rpin2, ngPfx2, ngIdx2, pfxNm2, a1, a2, a3, afl,
      a4, a5, a6, a7, a8, a9, hmem2⟩, hp2⟩⟩
    let R2_noLp : Mem 64 → Prop :=
      LkTwoZoneExtInv cfg.base.rt H2 LkPersistMap.empty (allocMapUnion cs2.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆
      lkLocalCtxMem (cfg.base.tc + 8#64) dyn2.head dyn2.numIdx cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn2.er ⋆
      cell64 (cfg.base.tc + 48#64) dyn2.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn2.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn2.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn2.err dyn2.pad dyn2.d1 dyn2.d2 dyn2.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx2 ngIdx2 ⋆ cs2.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H2 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine ⟨dyn2.lpP, R2_noLp,
      by unfold lkTypeCheckerMem at hmem2; dsimp only [R2_noLp]; fperm hmem2,
      fun m3 hm3 => ⟨H2, hbr2, ⟨dyn2.lpP, R2_noLp, hm3, fun m1' hm1' =>
        .of_strict ⟨fv2, R2, ⟨⟨hFr2, dyn2, cs2, Rpin2, ngPfx2, ngIdx2, pfxNm2, a1, a2, a3, afl,
          a4, a5, a6, a7, a8, a9,
          by unfold lkTypeCheckerMem; dsimp only [R2_noLp] at hm1'; fperm hm1'⟩,
         fun h hh => by
          obtain ⟨Rh, hRh⟩ := hp2 h hh
          have hEq : h = dyn2.head :=
            Option.some.inj ((loadVal_cell64 hRh).symm.trans
              (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem2; fperm hmem2)))
          rw [hEq]; dsimp only [R2_noLp] at hm1'; unfold lkLocalCtxMem at hm1'
          exact ⟨_, by fperm hm1'⟩⟩⟩⟩, hok⟩⟩
  have hTop : lkTcFullRecEnv (sfFullTcExtEnv Ψ sfMasterBotRemEnv) (kBudget cfg.base.M k 2 0)
      "lk_tc_check" t3 t1 (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X := by
    have hpos := kBudget_pos cfg.base.M k 2 0
    rw [show kBudget cfg.base.M k 2 0 = (kBudget cfg.base.M k 2 0 - 1) + 1 by omega]
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmem ?_
    dsimp only [lkTcCoreStepEnv, lkTcCheckSpec, cWrapExpE, mTcRt]
    obtain ⟨⟨R1, h1⟩, ⟨R2, h2⟩⟩ := hPtrs0
    have hlt12 : kBudget cfg.base.M k 1 0 ≤ kBudget cfg.base.M k 2 0 - 1 :=
      kBudget_sub1_rank (by omega) (Nat.zero_le cfg.base.M)
    refine ⟨cfg.base.st, R1, h1, cfg.base.rt, R2, h2,
      cCall_fullRec_fn hlt12 hmemL hLeanChk |> fun hcc => ?_⟩
    rcases hcc with ⟨P, hcall, hk⟩
    refine ⟨P, hcall, fun ⟨ok, vR, err, ⟨⟩⟩ m1 hp => ?_⟩
    obtain ⟨H1, hbr1, hm1Lp0, hok⟩ := hk (ok, vR, err, ()) m1 hp
    dsimp only; cases ok
    · simp only [↓reduceIte]
      obtain ⟨lp1, R1p, hm10, hR1Inv⟩ := hm1Lp0
      obtain ⟨mR1, m1_lp, hm10Eq, _, hm1lpEq, hm1lp⟩ := swap_cell64_exists_t (v1 := lp1) hm10
      rcases (hR1Inv m1_lp hm1lp).1 with ⟨fv1, R1b, ⟨⟨hFr1, dyn1, cs1, Rpin1, ngPfx1, ngIdx1,
        pfxNm1, a1, a2, a3, afl, a4, a5, a6, a7, a8, a9, hmem1⟩, hp1⟩⟩
      have hlpEq1 : dyn1.lpP = lp1 :=
        Option.some.inj ((loadVal_cell64
          (by unfold lkTypeCheckerMem at hmem1; fperm hmem1)).symm.trans
          (loadVal_cell64 hm1lpEq))
      subst hlpEq1
      let R1_noLp : Mem 64 → Prop :=
        LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
          (allocMapUnion cs1.bufLive Fr.tcFr.allocs) ⋆
        cell64 cfg.base.tc cfg.base.st ⋆
        lkLocalCtxMem (cfg.base.tc + 8#64) dyn1.head dyn1.numIdx cfg.base.pool ⋆
        cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
        cell (t := i32) (cfg.base.tc + 36#64) dyn1.er ⋆
        cell64 (cfg.base.tc + 48#64) dyn1.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn1.maxRecD ⋆
        cell64 (cfg.base.tc + 64#64) dyn1.fl ⋆
        lkKernelDiagMem (cfg.base.tc + 72#64) dyn1.err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn ⋆
        cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
        cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆ cs1.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
      have hm1_0 : (cell64 (cfg.base.tc + 40#64) 0#64 ⋆ R1_noLp) m1 := by
        have h0 := sep_cell64_replace (P := R1_noLp)
          (by unfold lkTypeCheckerMem at hmem1; dsimp only [R1_noLp]; fperm hmem1) hm1lpEq hm10Eq
        fperm h0
      refine ⟨dyn1.err, _,
        by dsimp only [R1_noLp] at hm1_0; unfold lkKernelDiagMem at hm1_0; fperm hm1_0, ?_⟩
      dsimp only
      by_cases herr0 : dyn1.err = 0#32 ∧ err ≠ 0#32
      · rw [ite_eq_left herr0]
        have hSetErr : (sfFullTcExtEnv Ψ sfMasterBotRemEnv).Has "lk_tc_set_err" lkTcSetErrSpec :=
          lkTcStateFullCert_lift_ext (List.mem_append_right _
            (by dsimp only [lkTcStateClosedSpecs]; mlistT))
        have hExSet : Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [] ∈
            lkTcFullRecMod.externs := by
          dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
        refine cCall_fullRec_ext hExSet (hSetErr _ _ _ _ ?_)
        dsimp only [lkTcSetErrSpec]
        refine ⟨dyn1.err, dyn1.pad, dyn1.d1, dyn1.d2, dyn1.dn, _,
          by dsimp only [R1_noLp] at hm1_0; fperm hm1_0, ?_⟩
        rw [ite_eq_right (by simp [herr0.1])]
        intro m2 hm2
        simp only [ne_eq, not_true_eq_false, ↓reduceIte]
        let R2_noLp : Mem 64 → Prop :=
          LkTwoZoneExtInv cfg.base.rt H1 LkPersistMap.empty
            (allocMapUnion cs1.bufLive Fr.tcFr.allocs) ⋆
          cell64 cfg.base.tc cfg.base.st ⋆
          lkLocalCtxMem (cfg.base.tc + 8#64) dyn1.head dyn1.numIdx cfg.base.pool ⋆
          cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
          cell (t := i32) (cfg.base.tc + 36#64) dyn1.er ⋆
          cell64 (cfg.base.tc + 48#64) dyn1.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn1.maxRecD ⋆
          cell64 (cfg.base.tc + 64#64) dyn1.fl ⋆
          lkKernelDiagMem (cfg.base.tc + 72#64) err dyn1.pad dyn1.d1 dyn1.d2 dyn1.dn ⋆
          cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆
          cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx1 ngIdx1 ⋆ cs1.mem cfg.base.st ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          lkEnvLiveMemVerCov H1 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
          SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
        refine ⟨H1, hbr1, ⟨dyn1.lpP, R2_noLp, by dsimp only [R2_noLp]; fperm hm2, fun m2' hm2' =>
          .of_strict ⟨fv1, R1b, ⟨⟨hFr1, { dyn1 with err := err }, cs1, Rpin1, ngPfx1, ngIdx1,
            pfxNm1, a1, a2, a3, afl, a4, a5, a6, a7, a8, a9,
            by unfold lkTypeCheckerMem; dsimp only [R2_noLp] at hm2'; fperm hm2'⟩,
           fun h hh => by
            obtain ⟨Rh, hRh⟩ := hp1 h hh
            have hEq : h = dyn1.head :=
              Option.some.inj ((loadVal_cell64 hRh).symm.trans
                (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem1; fperm hmem1)))
            rw [hEq]; dsimp only [R2_noLp] at hm2'; unfold lkLocalCtxMem at hm2'
            exact ⟨_, by fperm hm2'⟩⟩⟩⟩, fun hc => hc.elim⟩
      · rw [ite_eq_right herr0]
        exact ⟨H1, hbr1, ⟨dyn1.lpP, R1p, hm10, hR1Inv⟩, fun hc => absurd rfl hc⟩
    · simp only [Bool.true_eq_false, ↓reduceIte]
      have hDec : (sfFullTcExtEnv Ψ sfMasterBotRemEnv).Has "lk_dec" lkDecCoreSpec :=
        lkTcStateFullCert_lift_ext (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
              (List.mem_append_right _ (by dsimp only [lkEnvRuntimeSpecs]; mlistT))))))))))
      have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
        dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
      refine cCall_fullRec_ext hExDec (hDec _ _ _ _ ?_)
      right; dsimp only [lkDecNonFreeSpec]; rw [ite_eq_left (Or.inr (by decide))]
      exact ⟨H1, hbr1, hm1Lp0, fun _ => hok rfl⟩
  exact sfFullTcEnv_sub_master ro Ψ sfMasterBotRemEnv _ _ _ _ _ _ _
    (sfAssemblyFullEnv_of_fullRec Ψ _ (lkTcFullRecMod_mem_core hmem) hTop)

/-- All `6 + 2` closed `725`-fn cyclic `lkTcFullRecMod` TypeChecker entry specs on
`SfStrictCtxWfInvH` / `SfStrictCtxWfInvLp0` inside `sfMasterTcCbClosedEnv ro Ψ`. -/
abbrev SfCtxWfMasterClosedEntries {InBound bud env oc lkenv v okV} (ro : RoState)
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  let Γ := sfMasterTcCbClosedEnv ro Ψ
  (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    Func.wpRoInd ro Γ Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
  (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    Func.wpRoInd ro Γ Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
  (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
    UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
    TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
    TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
    TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
    Func.wpRoInd ro Γ Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
  (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lpsOld k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
    lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
    Func.wpRoInd ro Γ Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
  (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    Func.wpRoInd ro Γ Ψ lk_tc_ensure_sort_core.body (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
  (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
    (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
      ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
    Func.wpRoInd ro Γ Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
      (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (res = 1#32 →
          (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
          ∃ e', TrExprS env lkenv lps Δ eE e' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X) ∧
  (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfStrictCtxWfInvH cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    Γ "lk_tc_ensure_sort" t3 t1 (cfg.base.tc, e, s, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvH cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
  (∀ {H S Fr k Δ lps e lp eE m X}, okV lps → SfStrictCtxWfInvLp0 cfg Ψ H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
    LkExprLevelsBound InBound bud env lps v eE →
    Γ "lk_tc_check" t3 t1 (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfStrictCtxWfInvLp0 cfg Ψ H' Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H' S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X)

/-- **Wave-E6 Master Closed `725`-Fn `102`-Fn Cyclic TypeChecker Soundness
(`sfCtxWf_lkTcFullRec_masterClosed_sound`):**
Proves ALL `6 + 2` top-level compiled TypeChecker entry points (`lk_tc_whnf`, `lk_tc_infer`,
`lk_tc_is_def_eq`, `lk_tc_check`, `lk_tc_ensure_sort_core`, `lk_tc_is_prop`, PLUS
`lk_tc_ensure_sort` and null-`lparams` `lk_tc_check` from `SfStrictCtxWfInvLp0`) directly on
**`SfStrictCtxWfInvH`** inside closed zero-mock **`725`-fn `sfMasterTcCbClosedEnv ro Ψ`**! -/
theorem sfCtxWf_lkTcFullRec_masterClosed_sound {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    (hmE : TcCastMeta InBound bud env oc lkenv) (T : SfCtxWfLowerTriadH cfg Ψ) :
    SfCtxWfMasterClosedEntries ro cfg Ψ := by
  have hSub := sfFullRec_envSub_full Ψ sfMasterBotRemEnv
  exact
    ⟨fun hv hm hfp hSe hd heT =>
       sfMasterTcCbEnv_lift_wpRoInd_fullTc (func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_whnf_sound hmE T.cic T.deep T.defeq hv hm hfp hSe hd heT))),
     fun hv hm hfp hSe hd hlc hpre =>
       sfMasterTcCbEnv_lift_wpRoInd_fullTc (func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_infer_sound hmE T.cic T.deep T.defeq hv hm hfp hSe hd hlc hpre))),
     fun hv hm hfp hSt hSs hdt hds hlct hlcs hcoht hcohs htrt htrs hpair =>
       sfMasterTcCbEnv_lift_wpRoInd_fullTc (func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_isDefEq_sound hmE T.cic T.deep T.defeq hv hm hfp hSt hSs hdt hds hlct hlcs
           hcoht hcohs htrt htrs hpair))),
     fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
       sfMasterTcCbEnv_lift_wpRoInd_fullTc (func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_check_sound hmE T.cic T.deep T.defeq hv hm hfp hSe hd hdlp hΔ hLvlB))),
     fun hv hm hfp hSe hSs hd hBw hx heT =>
       sfMasterTcCbEnv_lift_wpRoInd_fullTc (func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_ensureSort_sound hmE T.cic T.deep T.defeq hv hm hfp hSe hSs hd hBw hx heT))),
     fun hv hm hfp hSe hd hlc hpre =>
       sfMasterTcCbEnv_lift_wpRoInd_fullTc (func_wp_to_wpRoInd (wp_env_mono hSub _ _
         (lkTcFullH_isProp_sound hmE T.cic T.deep T.defeq hv hm hfp hSe hd hlc hpre))),
     fun hv hm hfp hSe hSs hd hBw hx heT =>
       sfCtxWf_lk_tc_ensure_sort_closed_sound hmE T hv hm hfp hSe hSs hd hBw hx heT,
     fun hv hm hfp hSe hd hdlp hLvlB =>
       sfCtxWf_lk_tc_check_lp0_closed_sound hmE T hv hm hfp hSe hd hdlp hLvlB⟩

/-- Directly lifts ALL `6 + 2` cyclic `102`-fn TypeChecker entry points inside closed `725`-fn
`sfMasterTcCbClosedEnv ro Ψ` from **`SfMetaIndWfMetaBundle`** + **`SfCtxWfWaveDBridgeH`**! -/
theorem sfCtxWf_lkTcFullRec_of_metaIndWf {ro : RoState} {InBound budSub bud env lkenv v okV Hsem
    Msem}
    {cfg : SfUnifiedTcCfg InBound bud env (fun _ _ _ _ _ _ => False) lkenv v okV} {Ψ : CodeSpecEnv}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem)
    (hD : SfCtxWfWaveDBridgeH cfg Ψ) :
    SfCtxWfMasterClosedEntries ro cfg Ψ :=
  sfCtxWf_lkTcFullRec_masterClosed_sound (ro := ro) (SfMetaIndWfMetaBundle.to_castMeta B)
    (hD (SfMetaIndWfMetaBundle.to_ctxWfTcMeta B) (sfStrictCtxWf_all47_of_metaIndWf cfg Ψ B))

/-! ## 4. Closed `725`-Fn `TcSoundOpsBCast`, `AddDecl`, & Headline Capstones -/

/-- Closed zero-mock (`Γrem := sfMasterBotRemEnv`) specialization of `SfMasterCbBridgeH`
targeting `725`-fn **`sfMasterTcCbClosedEnv ro Ψ`**! -/
abbrev SfCtxWfCbBridgeH (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (okVal : List Nat → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) (Γcb : Env)
    (rt pool st envPtr opsPtr : BitVec 64) (addrs : LkTcCallbackAddrs)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (lkenv : LkEnv) (lpsDecl : List LkName) (pinOn : Bool) : Prop :=
  SfMasterCbBridgeH InBound bud env oc okVal ro Ψ Γcb sfMasterBotRemEnv rt pool st envPtr opsPtr
    addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn

theorem SfCtxWfCbBridgeH.of_compiled {InBound bud env oc okVal ro Ψ Γcb rt pool st envPtr opsPtr
    addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn}
    (hB : SfCompiledCbBridgeH InBound bud env oc okVal ro Ψ Γcb sfMasterBotRemEnv rt pool st envPtr
      opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    SfCtxWfCbBridgeH InBound bud env oc okVal ro Ψ Γcb rt pool st envPtr opsPtr addrs H0 Roots
      ExtFrame KeepMeta lkenv lpsDecl pinOn :=
  SfMasterCbBridgeH.of_compiled hB

/-- **Direct `TcSoundOpsBCast` from `SfMetaIndWfMetaBundle`** (works for ANY `InBound`, both
`InBound8` AND unbounded `fun _ => True`, with **ZERO** unguarded-`Γ` fields!) on `SF-3a`'s real
`sfOpsLkHeapDenFramedWf` inside closed `725`-fn `sfMasterTcCbClosedEnv`! -/
theorem sfCtxWf_tcSoundOpsBCast_of_metaIndWf {InBound budSub bud env okVal ro Ψ Γcb rt pool st
    envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn v Hsem Msem}
    (B : SfMetaIndWfMetaBundle InBound budSub bud env lkenv v Hsem Msem)
    (hB : SfCtxWfCbBridgeH InBound bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr := by
  obtain ⟨_, _, _, _, _, _, hUses, _⟩ := wfStd3CastB_to_cum B.htrEnv.wf_cast
  exact sfMaster_tcSoundOpsBCast_of_compiled hUses (SfMetaIndWfMetaBundle.to_castMeta B) hB

/-- **Direct `TcSoundOpsBCast InBound8` from `SfMetaIndState7`** (**ZERO** Church-Rosser needed for
`TcSoundOpsBCast` itself!) on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`! -/
theorem sfCtxWf_tcSoundOpsBCast_of_state7 {budSub bud env okVal ro Ψ Γcb rt pool st envPtr opsPtr
    addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn Msem}
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hB : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr :=
  sfMaster_tcSoundOpsBCast_of_compiled S.hUses (sfMetaIndState7_to_castMeta S) hB

/-- Direct end-to-end `lk_env_add_decl.body` (`addDeclStep_castB_sound`) from
`SfMetaIndWfMetaBundle` (`InBound8`) + `SfCtxWfCbBridgeH`! -/
theorem sfCtxWf_addDeclStep_castB_sound_of_metaIndWf
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {v : Nat → Nat} {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (B : SfMetaIndWfMetaBundle InBound8 budSub bud env lkenv v Hsem Msem)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env (fun _ _ _ _ _ _ => False) decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound hΨm hcs B.htrEnv hal hpol
    (hstepNoTc (sfCtxWf_tcSoundOpsBCast_of_metaIndWf B hB)) hDen hPre

/-- **WAVE-E6 HEADLINE CAPSTONE (`sfCtxWf_tcSoundOpsBCast_and_addDeclStep_of_metaIndWf`):**
Consumes **`CtxWfCastB`-guarded `SfMetaIndWfMetaBundle`** (ZERO unguarded-`Γ` `→ False` fields!)
+ clean Wave-D `SfCtxWfWaveDBridgeH` + closed `725`-fn `SfCtxWfCbBridgeH` inside ONE closed
zero-mock **`725`-unique-fn `sfMasterTcCbClosedEnv ro (Ψ ro)`**, jointly proving:
1. Closed `725`-fn `sfMasterTcCbEnv_sound` (`0` mocks, `0` `Γrem`, `0` shadowing),
2. Three-way zero-shadowing disjointness (`sfCbWrapperFns_disjoint_fullTc`) & `34/34` targets
   in `lkSfFullMod.fns`,
3. Complete **`47/47` (`51/51`) `SfStrictCtxWfAll47Discharged`** on `SfStrictCtxWfInvH*` (`0`
   unguarded `nat_succ_arg_ty`, `0` `Γrem`!) + unshadowed `EnvSub` into `sfMasterTcCbClosedEnv`,
4. ALL **`6 + 2` cyclic `102`-fn `lkTcFullRecMod` TypeChecker entry points** on
   `SfStrictCtxWfInvH` / `SfStrictCtxWfInvLp0` inside closed `725`-fn `sfMasterTcCbClosedEnv`,
5. Literal **`TcSoundOpsBCast`** on `SF-3a`'s real `sfOpsLkHeapDenFramedWf`, AND
6. End-to-end **`lk_env_add_decl.body`** (`addDeclStep_castB_sound` → `DeclAddOutcomeCastB`)! -/
theorem sfCtxWf_tcSoundOpsBCast_and_addDeclStep_of_metaIndWf
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy InBound8} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBnd : ∀ v, SfMetaIndWfMetaBundle InBound8 budSub bud env lkenv v Hsem Msem)
    (hWaveD : ∀ v, SfCtxWfWaveDBridgeH (cfgOf v) (Ψ ro))
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud (fun _ _ _ _ _ _ => False) Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    ((∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
     (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
     (sfCbWrapperFns.map Fn.name).Nodup) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ v, SfStrictCtxWfAll47Discharged (cfgOf v) (Ψ ro)) ∧
    EnvSub (sfFullCompiledTcEnv (Ψ ro)) (sfMasterTcCbClosedEnv ro (Ψ ro)) ∧
    (∀ v,
      let Γ := sfMasterTcCbClosedEnv ro (Ψ ro)
      (∀ {H S Fr k Δ lps e e' A m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        denVOfHC InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx e' A →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_whnf.body ((cfgOf v).base.tc, e, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ r', denVOfHC InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v H' Δ r r' ∧
                IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx e' r' A)) X0) ∧
      (∀ {H S Fr k Δ lps e eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        TcInferPreCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_infer.body ((cfgOf v).base.tc, e, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0) ∧
      (∀ {H S Fr k Δ lps t s tE sE t' s' A m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S t → S s →
        LiveExprIn H t tE → LiveExprIn H s sE →
        UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
        TrExprCohSub InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ tE →
        TrExprCohSub InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ sE →
        TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
        TcDefEqPairCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps v Δ tE sE t' s' A →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_is_def_eq.body ((cfgOf v).base.tc, t, s, ()) m0
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (res = 1#32 → IsDefEqCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
              lps.length v Δ.toVCtx t' s' A)) X0) ∧
      (∀ {H S Fr k Δ lpsOld lps e lp eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lpsOld k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps → lps = lpsOld →
        LkExprLevelsBound InBound8 bud env lps v eE →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_check.body ((cfgOf v).base.tc, e, lp, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lpsOld k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        (s = 0#64 ∨ S s) →
        denVOfHC InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        InBound8 (w.eval v) →
        HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
        HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx e' (.sort w) →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_ensure_sort_core.body ((cfgOf v).base.tc, e, s, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ InBound8 (u'.eval v) ∧
                HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' (.sort u'))) X0) ∧
      (∀ {H S Fr k Δ lps e eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
        (TcInferPreCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ true eE ∨
          ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
        Func.wpRoInd ro Γ (Ψ ro) lk_tc_is_prop.body ((cfgOf v).base.tc, e, ()) m0
          (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (res = 1#32 →
              (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
              ∃ e', TrExprS env lkenv lps Δ eE e' ∧
                HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx e' (.sort .zero))) X0) ∧
      (∀ {H S Fr k Δ lps e s x' e' w m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        (s = 0#64 ∨ S s) →
        denVOfHC InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv lps v H Δ e e' →
        InBound8 (w.eval v) →
        HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False) lps.length v Δ.toVCtx x' e' →
        HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
          lps.length v Δ.toVCtx e' (.sort w) →
        Γ "lk_tc_ensure_sort" t3 t1 ((cfgOf v).base.tc, e, s, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvH (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
                lkLevelToVLevel lps uE = some u' ∧ InBound8 (u'.eval v) ∧
                HasTypeCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                  lps.length v Δ.toVCtx x' (.sort u'))) X0) ∧
      (∀ {H S Fr k Δ lps e lp eE m0 X0},
        (∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0) →
        SfStrictCtxWfInvLp0 (cfgOf v) (Ψ ro) H Fr Δ lps k m0 → LiveFootprint H S → S e →
        LiveExprIn H e eE → LiveLpsIn H lp lps →
        LkExprLevelsBound InBound8 bud env lps v eE →
        Γ "lk_tc_check" t3 t1 ((cfgOf v).base.tc, e, lp, ()) m0
          (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧
            SfStrictCtxWfInvLp0 (cfgOf v) (Ψ ro) H' Fr Δ lps k m' ∧
            (r ≠ 0#64 → FreshOwnedH H H' S r ∧
              TcInferPostCastB InBound8 bud env (fun _ _ _ _ _ _ => False)
                lkenv lps v H' Δ eE r)) X0)) ∧
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (budSub' bud' : VBudget) (lkenv' : LkEnv) (env' : Spec.VEnv)
            (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeCastB budSub bud lkenv env (fun _ _ _ _ _ _ => False) decl
              budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM,
   sfCbWrapperFns_disjoint_fullTc,
   sfMasterAll34Targets_mem_lkSfFullMod,
   fun v => sfStrictCtxWf_all47_of_metaIndWf (cfgOf v) (Ψ ro) (hBnd v),
   sfStrict_lift_masterCbClosed ro (Ψ ro) hΨM,
   fun v => sfCtxWf_lkTcFullRec_of_metaIndWf (ro := ro) (hBnd v) (hWaveD v),
   sfCtxWf_tcSoundOpsBCast_of_metaIndWf (hBnd (fun _ => 0)) hCb,
   sfCtxWf_addDeclStep_castB_sound_of_metaIndWf hΨm hcs (hBnd (fun _ => 0)) hal hpol hCb
     hstepNoTc hDen hPre⟩

/-- **Unbounded (`InBound := fun _ => True`, `0` `Sort 8` ceiling!) `CtxWfCastB` Capstone:**
Consumes unbounded `SfMetaIndWfMetaBundle (fun _ => True)` inside closed `725`-fn
`sfMasterTcCbClosedEnv`, jointly certifying `sfMasterTcCbEnv_sound`, `47/47`
`SfStrictCtxWfAll47Discharged`, ALL `6 + 2` cyclic `lkTcFullRecMod` entry points on
`SfStrictCtxWfInvH`, literal unbounded `TcSoundOpsBCast`, AND `lk_env_add_decl.body`
(`DeclAddOutcomeUnbounded`)! -/
theorem sfCtxWf_tcSoundOpsBCast_and_addDeclStep_unbounded_of_metaIndWf
    {budSub bud : VBudget} {Γext Γcb : Env} {Ψ : RoState → CodeSpecEnv}
    (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ ro p as bs))
    (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    {Hsem : SemHierarchy (fun _ => True)} {Msem : VName → List Nat → Hsem.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg (fun _ => True) bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (hBnd : ∀ v, SfMetaIndWfMetaBundle (fun _ => True) budSub bud env lkenv v Hsem Msem)
    (hWaveD : ∀ v, SfCtxWfWaveDBridgeH (cfgOf v) (Ψ ro))
    (htrStd3 : TrEnvStd3 lkenv env) (hhooks : WFStd3StdHooks env)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hCb : SfCtxWfCbBridgeH (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal ro (Ψ ro) Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithful false Γext Ψ ro
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs env lkenv rt pool envPtr declPtr opsPtr decl m)
    (hDen : (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
        pinOn).denEnv m envPtr lkenv)
    (hPre : lkAddDeclIndFullEnv Γext Ψ ro "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32]
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m Q (fun _ _ _ _ => False)) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro (Ψ ro) nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro (Ψ ro)) (Ψ ro) f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    (∀ v, SfStrictCtxWfAll47Discharged (cfgOf v) (Ψ ro)) ∧
    EnvSub (sfFullCompiledTcEnv (Ψ ro)) (sfMasterTcCbClosedEnv ro (Ψ ro)) ∧
    (∀ v, SfCtxWfMasterClosedEntries ro (cfgOf v) (Ψ ro)) ∧
    TcSoundOpsBCast (fun _ => True) bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs (Ψ ro) lkenv envPtr ∧
    Func.wpRoInd ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro) lk_env_add_decl.body
      (rt, pool, envPtr, declPtr, 1#32, opsPtr, ()) m
      (fun (rc, ()) m' =>
        Q (rc, ()) m' ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (env' : Spec.VEnv),
            (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl
              pinOn).denEnv m' envPtr lkenv' ∧
            DeclAddOutcomeUnbounded lkenv env decl lkenv' env'))
      (fun _ _ _ _ => False) :=
  let hTc := sfCtxWf_tcSoundOpsBCast_of_metaIndWf (hBnd (fun _ => 0)) hCb
  ⟨sfMasterTcCbEnv_sound ro (Ψ ro) hΨM,
   fun v => sfStrictCtxWf_all47_of_metaIndWf (cfgOf v) (Ψ ro) (hBnd v),
   sfStrict_lift_masterCbClosed ro (Ψ ro) hΨM,
   fun v => sfCtxWf_lkTcFullRec_of_metaIndWf (ro := ro) (hBnd v) (hWaveD v),
   hTc,
   lk_env_add_decl_tr_cic_sound_unbounded hΨm hcs htrStd3 hhooks hal hpol
     (hstepNoTc hTc) hDen hPre⟩

/-- **Direct Headroom-7 `SfMetaIndState7` + `CrMetaBaseWf` Capstone:**
Certifies closed `725`-fn `sfMasterTcCbEnv_sound`, `47/47` `SfStrictCtxWfAll47Discharged` (directly
from `SfMetaIndState7` + `CrMetaBaseWf`, ZERO `defn` upgrade needed!), `EnvSub`, AND literal
`TcSoundOpsBCast InBound8` (requiring `0` `CrMetaBaseWf`!) in ONE theorem! -/
theorem sfCtxWf_tcSoundOpsBCast_and_all47_of_state7
    {budSub bud : VBudget} {Γcb : Env} {Ψ : CodeSpecEnv} {ro : RoState}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool} {okVal : List Nat → Prop}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    (cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0))
    (S : SfMetaIndState7 budSub bud env (fun _ _ _ _ _ _ => False) lkenv Msem)
    (hCr : ∀ v0, CrMetaBaseWf InBound8 bud env v0)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb
      rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    (∀ nm as bs xs m0 Q0 X0, sfMasterTcCbClosedEnv ro Ψ nm as bs xs m0 Q0 X0 →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
          (has ▸ xs) m0 (fun r m' => Q0 (hrs ▸ r) m') X0) ∧
    (∀ v, SfStrictCtxWfAll47Discharged (cfgOf v) Ψ) ∧
    EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ) ∧
    TcSoundOpsBCast InBound8 bud env (fun _ _ _ _ _ _ => False) okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr :=
  ⟨sfMasterTcCbEnv_sound ro Ψ hΨM,
   fun v => sfStrictCtxWf_all47_of_state7 (cfgOf v) Ψ S hCr,
   sfStrict_lift_masterCbClosed ro Ψ hΨM,
   sfCtxWf_tcSoundOpsBCast_of_state7 S hCb⟩

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrictCtxWfInvHAt_eq_strict
#assert_std3 sfStrictCtxWfInvHAtLe_eq_strict
#assert_std3 sfStrictCtxWfInvH_eq_strict
#assert_std3 sfStrictCtxWfInvHLe_eq_strict
#assert_std3 sfStrictCtxWfOwned_eq_strict
#assert_std3 sfStrictCtxWfLctxInvH_eq_strict
#assert_std3 SfStrictCtxWfCicRcDischarged
#assert_std3 sfStrictCtxWf_cicRcDischarged_of_fullCompiled
#assert_std3 SfStrictCtxWfStructAlgDischarged
#assert_std3 sfStrictCtxWf_structAlgDischarged_of_fullCompiled
#assert_std3 SfStrictCtxWfAll47Discharged
#assert_std3 sfStrictCtxWf_all47_of_cicMetaWf
#assert_std3 sfStrictCtxWf_all47_of_metaIndWf
#assert_std3 sfStrictCtxWf_all47_of_state7
#assert_std3 sfStrict_all47_lift_ctxWf
#assert_std3 sfStrictCtxWf_all47_masterCbClosed_certified
#assert_std3 SfCtxWfTcMetaBundle
#assert_std3 SfMetaIndWfMetaBundle.to_ctxWfTcMeta
#assert_std3 SfCtxWfLowerTriadH
#assert_std3 SfCtxWfWaveDBridgeH
#assert_std3 SfStrictCtxWfInvLp0
#assert_std3 sfCtxWf_lk_tc_ensure_sort_closed_sound
#assert_std3 sfCtxWf_lk_tc_check_lp0_closed_sound
#assert_std3 SfCtxWfMasterClosedEntries
#assert_std3 sfCtxWf_lkTcFullRec_masterClosed_sound
#assert_std3 sfCtxWf_lkTcFullRec_of_metaIndWf
#assert_std3 SfCtxWfCbBridgeH
#assert_std3 SfCtxWfCbBridgeH.of_compiled
#assert_std3 sfCtxWf_tcSoundOpsBCast_of_metaIndWf
#assert_std3 sfCtxWf_tcSoundOpsBCast_of_state7
#assert_std3 sfCtxWf_addDeclStep_castB_sound_of_metaIndWf
#assert_std3 sfCtxWf_tcSoundOpsBCast_and_addDeclStep_of_metaIndWf
#assert_std3 sfCtxWf_tcSoundOpsBCast_and_addDeclStep_unbounded_of_metaIndWf
#assert_std3 sfCtxWf_tcSoundOpsBCast_and_all47_of_state7

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
