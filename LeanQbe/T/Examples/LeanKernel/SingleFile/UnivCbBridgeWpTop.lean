/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Master Callback Bridge: Real Compiled `lk_sf_ad_*` & Formal Obstruction 4
(`UnivCbBridgeWpTop`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on all public declarations, `0` `sorry`) top-level discharge
connecting `SF-E1`'s unified zero-shadowing `438 + 804`-fn TypeChecker (`sfAssemblyFullEnv Ψ Γalg`
+ `SfAssemblyInvH`) directly into `SF-3a`'s `sfOpsLkHeapDenFramedWf` (`TcSoundOpsBCast` &
`addDeclStep_castB_sound`) and `SF-3b`'s `lk_sf_ind_is_def_eq`:

1. **Real Compiled C0 Dynamic-`tc` Callback Bridge (`SfCompiledCbBridgeH`)**:
   - Uses literal `sfCbWrapperFns ⊆ lkSfFullMod.fns` (`lk_sf_tc_err_to_ad_err`,
     `lk_sf_sync_ctx_env`, `lk_sf_alloc_tc`, `lk_sf_free_tc`, `lk_sf_ind_is_def_eq`,
     `lk_sf_ad_check`, `lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`, `lk_sf_ad_is_def_eq`) in
     zero-shadowing `sfCbFullEnv ro Ψ Γalg` via `CodeSpec.Conforms` + `CodeSpecAll` (`0` mocks,
     `0` `Env.override` shadowing!),
   - Executes real `lk_sf_alloc_tc` → `lk_tc_check` / `lk_tc_is_def_eq` (with single-owned
     `HooksMem` disjoint from `F_base` and diag-safe `SfAssemblyInvLp0Diag`) →
     `lk_sf_tc_err_to_ad_err` → `*outErr` / `ctx->last_err` → `lk_sf_free_tc`,
   - Directly discharges:
     - `sfCb_real_ad_check_of_bundle` (end-to-end real compiled `lk_sf_ad_check` preserving
       `SfAssemblyInvLp0Diag` with single-owned `HooksMem`, non-vacuously witnessed on live Mode-V
       in `UnivCbBridgeWpWitness`),
     - `sfCb_tcSoundOpsBCast_of_compiled_wrappers` (`UnivTcFullCicCastEnv.TcSoundOpsBCast`),
     - `sfCb_addDeclStep_castB_sound_of_compiled_wrappers`
       (`UnivTcFullCicCastEnv.addDeclStep_castB_sound` on `SF-3a`'s `sfOpsLkHeapDenFramedWf`),
     - `sfCb_ind_is_def_eq_of_compiled_wrapper` (real compiled `lk_sf_ind_is_def_eq` for `SF-3b`)!
2. **Formal Obstruction 4 (`obstruct_sfAssemblyCallbackBridgeH_lps_uninhabited`)**:
   - Proves (`0` hypotheses!) that verbatim `UnivTcFullAssemblyWpTop.SfAssemblyCallbackBridgeH`
     with `invH := fun v => SfAssemblyInvH (cfgOf v) Ψ` is provably uninhabitable on EVERY
     callable state for `ensureSortFn`, `isPropFn`, or `isDefEqFn` (forcing `*(tc + 40#64)` to
     simultaneously satisfy `LiveLpsIn H lpP []` and `LiveLpsIn H lpP [.anonymous]`), certifying
     why `SfCompiledCbBridgeH` + `SfAssemblyInvLp0Diag` is the true non-vacuous compiled bridge!
3. **Zero-Mock Real Compiled C0 Executions (`sfCb_exec_{tc_check,ad_check,ad_is_prop}_sort0`)**:
   - Directly execute real compiled `lk_tc_check`, `lk_sf_ad_check`, and `lk_sf_ad_is_prop` on
     `Sort 0` inside zero-shadowing `sfCbFullEnv ro Ψ Γalg` with `Γalg := False` (`0` mocks)!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack lkZoneCore_update_hdr LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel (lkLevelMemAt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.AddDecl
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclFullCert
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge (EnvFreshAligned Std3DeclPolicy)
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
  (lk_tc_ensure_sort lk_tc_ensure_sort_core lean__tc_ensure_sort_core lean__tc_ensure_sort
   lk_tc_is_prop lean__tc_is_prop)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
  (lk_tc_check lean__tc_check lean__tc_infer_type_core lk_tc_infer lean__tc_infer)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
  (lk_tc_is_def_eq lean__tc_is_def_eq lean__tc_is_def_eq_core lean__tc_quick_is_def_eq)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase (sep_cell64_replace)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkLevelCheckStructuralLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
  (lkHeapExt_of_incAtN lkRcGt_of_decRc1_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound (isDefEqCastB_wf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivCbBridgeWpTop leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local macro "mlistT" : tactic =>
  `(tactic| repeat first | exact List.Mem.head _ | apply List.Mem.tail)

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
  let m1 : Mem 64 := ((scalarToBytes i64 v1).At a).union mR
  exact ⟨mR, m1, sep_iff.mpr ⟨mc0, mR, hu0, hd0, hc0, rfl⟩, hR,
    sep_iff.mpr ⟨(scalarToBytes i64 v1).At a, mR, rfl, hd1, rfl, rfl⟩,
    sep_iff.mpr ⟨(scalarToBytes i64 v1).At a, mR, rfl, hd1, rfl, hR⟩⟩

/-- Read-only cell extraction & exact recovery: if `A mA` holds and `mA` contains `cell64 a v`,
split `mA` as `cell64 a v ⋆ Eq mR` so ANY subsequent state with `(cell64 a v ⋆ Eq mR ⋆ P) m'`
immediately recovers `(A ⋆ P) m'` verbatim! -/
private theorem sep_cell64_read_recover {A P : Mem 64 → Prop} {a v : BitVec 64} {m : Mem 64}
    (hm : (A ⋆ P) m) (hCell : ∀ mA, A mA → ∃ R, (cell64 a v ⋆ R) mA) :
    ∃ mR : Mem 64, (cell64 a v ⋆ Eq mR ⋆ P) m ∧
      ∀ {Q : Mem 64 → Prop} {m' : Mem 64}, (cell64 a v ⋆ Eq mR ⋆ Q) m' → (A ⋆ Q) m' := by
  obtain ⟨mA, mP, hu, hd, hA, hP⟩ := sep_iff.mp hm
  obtain ⟨R, hR⟩ := hCell mA hA
  obtain ⟨mC, mR, huR, hdR, hC, _⟩ := sep_iff.mp hR
  have hAt : (cell64 a v ⋆ Eq mR) mA := sep_iff.mpr ⟨mC, mR, huR, hdR, hC, rfl⟩
  have h1 : ((cell64 a v ⋆ Eq mR) ⋆ P) m := sep_iff.mpr ⟨mA, mP, hu, hd, hAt, hP⟩
  refine ⟨mR, by fperm h1, fun {Q} {m'} hm' => ?_⟩
  have h2 : ((cell64 a v ⋆ Eq mR) ⋆ Q) m' := by fperm hm'
  refine sep_mono (fun m1 hm1 => ?_) h2
  obtain ⟨mC', mR', hu', _, hC', hR'⟩ := sep_iff.mp hm1
  subst hR'
  have hEqC : mC' = mC := hC'.symm.trans hC
  have hEqM : m1 = mA := by rw [← hu', hEqC, huR]
  exact hEqM ▸ hA

public section

/-! ## 1. `CodeSpecAll` & `SfAssemblyInvLp0` Liveness / Determinism Helpers -/

/-- Universal (non-empty indexed) conjunction on a deterministic `CodeSpecEnv`: combines any
non-empty family of valid postconditions `Q i` (e.g., over all valid universe valuations `us` +
the caller's `hSpec : Ψ ... m Q False`) into a single postcondition `∀ i, Q i`! -/
@[expose] def CodeSpecAll (Ψ : CodeSpecEnv) : Prop :=
  ∀ {ι : Type} [Nonempty ι] {p : BitVec 64} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Qs : ι → Post bs} {X : XPost},
    (∀ i, Ψ p as bs xs m (Qs i) X) →
    Ψ p as bs xs m (fun r m' => ∀ i, Qs i r m') X

theorem codeSpecAll_to_conj_noExit {Ψ : CodeSpecEnv}
    (hMono : CodeSpecMono Ψ) (hAll : CodeSpecAll Ψ) :
    ∀ p as bs xs m Q1 Q2,
      Ψ p as bs xs m Q1 (fun _ _ _ _ => False) →
      Ψ p as bs xs m Q2 (fun _ _ _ _ => False) →
      Ψ p as bs xs m (fun r m' => Q1 r m' ∧ Q2 r m') (fun _ _ _ _ => False) := by
  intro p as bs xs m Q1 Q2 h1 h2
  have h := hAll (ι := Bool) (Qs := fun b => if b then Q1 else Q2)
    (fun b => by cases b <;> assumption)
  exact hMono p as bs xs m _ _ h (fun r m' hf => ⟨hf true, hf false⟩)

/-- Direct binary + universal conjunction combinator under `CodeSpecMono Ψ` and `CodeSpecAll Ψ`. -/
theorem codeSpecAll_pair_forall {Ψ : CodeSpecEnv}
    (hMono : CodeSpecMono Ψ) (hAll : CodeSpecAll Ψ)
    {ι : Type} [Nonempty ι] {p : BitVec 64} {as bs : List Ty} {xs : Tup Val as}
    {m : Mem 64} {Q : Post bs} {Ps : ι → Post bs}
    (hQ : Ψ p as bs xs m Q (fun _ _ _ _ => False))
    (hPs : ∀ i, Ψ p as bs xs m (Ps i) (fun _ _ _ _ => False)) :
    Ψ p as bs xs m (fun r m' => Q r m' ∧ ∀ i, Ps i r m') (fun _ _ _ _ => False) := by
  have hComb : Ψ p as bs xs m
      (fun r m' => ∀ s : Option ι, (match s with | none => Q | some i => Ps i) r m')
      (fun _ _ _ _ => False) :=
    hAll (ι := Option ι) (Qs := fun s => match s with | none => Q | some i => Ps i)
      (fun s => match s with | none => hQ | some i => hPs i)
  exact hMono p as bs xs m _ _ hComb (fun r m' h => ⟨h none, fun i => h (some i)⟩)

/-- Unconditional live-heap extraction from `SfAssemblyInvLp0`: since `LkTwoZoneExtInv` is
disjoint from `cell64 (tc + 40#64)`, `LkLiveHeapInv cfg.base.rt H m` holds literally on `m`! -/
theorem sfAssemblyInvLp0_to_liveHeapInv {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H Fr Δ lps k m} (hm : SfAssemblyInvLp0 cfg Ψ H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m := by
  obtain ⟨lp, R, h0, hInv⟩ := hm
  obtain ⟨mR, m1, h0Eq, _, h1Eq, h1⟩ := swap_cell64_exists_t (v1 := lp) h0
  rcases hInv m1 h1 with ⟨_, _, ⟨dyn, cs, _, ngP, ngI, _, _, _, _, _, _, _, hcs0, _, _, _, _, _, _,
    _, _, _, _, _, hmem1⟩, _, _⟩
  have hlpEq : dyn.lpP = lp :=
    Option.some.inj ((loadVal_cell64 (by unfold lkTypeCheckerMem at hmem1; fperm hmem1)).symm.trans
      (loadVal_cell64 h1Eq))
  subst hlpEq
  have hRep := sep_cell64_replace (P :=
      LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      cell64 cfg.base.tc cfg.base.st ⋆
      lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆
      cell (t := i32) (cfg.base.tc + 32#64) cfg.base.defSafety ⋆
      cell (t := i32) (cfg.base.tc + 36#64) dyn.er ⋆
      cell64 (cfg.base.tc + 48#64) dyn.recD ⋆ cell64 (cfg.base.tc + 56#64) dyn.maxRecD ⋆
      cell64 (cfg.base.tc + 64#64) dyn.fl ⋆
      lkKernelDiagMem (cfg.base.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.base.tc + 104#64) cfg.base.hooks ⋆ cell64 (cfg.base.tc + 112#64) cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngP ngI ⋆ cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)
    (by unfold lkTypeCheckerMem at hmem1; fperm hmem1) h1Eq h0Eq
  exact lkTwoZoneExt_to_liveHeapInv (by fperm hRep) hcs0

/-- Unconditional `LiveExprIn` determinism across two `SfAssemblyInvLp0` states sharing the same
`tc` and `lp` witness (direct 2-line corollary of `SF-E1`'s `sfAssemblyInvH_expr_det`!). -/
theorem sfAssemblyInvLp0_expr_det_sameLp {InBound bud env oc lkenv v1 v2 okV1 okV2}
    {cfg1 : SfUnifiedTcCfg InBound bud env oc lkenv v1 okV1}
    {cfg2 : SfUnifiedTcCfg InBound bud env oc lkenv v2 okV2}
    {Ψ1 Ψ2 H1 H2 Fr1 Fr2 Δ1 Δ2 lps1 lps2 k1 k2 m p lp e1 e2} {R1 R2 : Mem 64 → Prop}
    (htc : cfg1.base.tc = cfg2.base.tc)
    (h10 : (cell64 (cfg1.base.tc + 40#64) 0#64 ⋆ R1) m)
    (h1Inv : ∀ m1, (cell64 (cfg1.base.tc + 40#64) lp ⋆ R1) m1 →
      SfAssemblyInvH cfg1 Ψ1 H1 Fr1 Δ1 lps1 k1 m1)
    (h20 : (cell64 (cfg2.base.tc + 40#64) 0#64 ⋆ R2) m)
    (h2Inv : ∀ m2, (cell64 (cfg2.base.tc + 40#64) lp ⋆ R2) m2 →
      SfAssemblyInvH cfg2 Ψ2 H2 Fr2 Δ2 lps2 k2 m2)
    (he1 : LiveExprIn H1 p e1) (he2 : LiveExprIn H2 p e2) : e1 = e2 := by
  obtain ⟨mR1, m1, h1Eq, _, h1LpEq, h1Lp⟩ := swap_cell64_exists_t (v1 := lp) h10
  rw [← htc] at h20 h2Inv
  have h2Lp : (cell64 (cfg1.base.tc + 40#64) lp ⋆ R2) m1 := by
    have hrep := sep_cell64_replace (by fperm h20) h1Eq h1LpEq
    fperm hrep
  exact sfAssemblyInvH_expr_det (h1Inv m1 h1Lp) (h2Inv m1 h2Lp) he1 he2

/-! ## 2. Track 1: Real Compiled C0 Dynamic-`tc` Callback Bridge (`SfCompiledCbBridgeH`) -/

/-- **Direct End-to-End Real Compiled `lk_sf_ad_check` Theorem (`sfCb_real_ad_check_of_bundle`)**:
Executes literal `lk_sf_ad_check ∈ lkSfFullMod.fns` inside zero-shadowing `sfCbFullEnv ro Ψ Γalg`
(`lk_sf_alloc_tc` → `lk_tc_check` preserving `SfAssemblyInvLp0Diag` → `lk_sf_tc_err_to_ad_err`
→ `*outErr := err` → `lk_sf_free_tc`) with single-owned `HooksMem` disjoint from `F_base`
(habitable for both `hooks = 0#64` and live Mode-V `hooks ≠ 0#64`) and automatic cache framing via
`sfUnifiedCachesWf_extFramed` + `hFrBase`! -/
theorem sfCb_real_ad_check_of_bundle {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel outErr : BitVec 64}
    {le pad safety oldErr : BitVec 32} {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop}
    {lps : List LkName} {e lp : BitVec 64} {eE : LkExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hout0 : outErr ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base)
    (hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) outErr oldErr ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
          { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                      tc8Ne := htc8, rtNe := hrtNe },
            R_env, envPNe := henv }
        let Fr : SfAssemblyFrame :=
          ⟨⟨A_base.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
            (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2)
    (hCheck : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none)
        (htc8 : tc + 8#64 ≠ 0#64) (k : Nat) (m2 : Mem 64),
      let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
        { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                    tc8Ne := htc8, rtNe := hrtNe },
          R_env, envPNe := henv }
      let Fr : SfAssemblyFrame :=
        ⟨⟨A_base.insert tc cap,
          region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
          (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
         none⟩
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       cell (t := i32) outErr oldErr ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2 →
      sfAssemblyFullEnv Ψ Γalg "lk_tc_check" t3 t1 (tc, e, lp, ()) m2
        (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
          SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr .empty lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H_cl .empty eE r))
        (fun _ _ _ _ => False))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
      cell (t := i32) outErr oldErr ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       cell (t := i32) outErr 15#32 ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (raw : BitVec 64) (errW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (raw ≠ 0#64 → FreshOwnedH H H' S raw ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE raw) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell (t := i32) outErr errW ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H' R_env envP envVer lkenv ⋆
       (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
         SfUnifiedHooksMem
           ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                        tc8Ne := htc8, rtNe := hrtNe },
              R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ mH) ⋆
       F_base) m4 →
      Q (raw, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, e, lp, outErr, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).2.1
  dsimp only [lkSfAdExprCbSpec, lkCps]
  obtain ⟨mRenv, hmVer, hRecEnv⟩ := sep_cell64_read_recover (a := envP + 40#64) (v := envVer)
    (by fperm hm : (lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ _) m)
    (fun _ h => h.2.1)
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hmVer) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨cap, htc0, htcAl, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
    have hm1' := hRecEnv (by fperm hm1)
    exact ⟨oldErr, _, by fperm hm1', fun m2 hm2 => hOomQ m2 (by fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hA0 : A_base tc = none := by
      cases h : A_base tc with
      | none => rfl
      | some c =>
        have hu : allocMapUnion cs0.bufLive A_base tc = none := hExtN
        simp only [allocMapUnion] at hu
        cases hc : cs0.bufLive tc with
        | none => rw [hc, h] at hu; cases hu
        | some c0 => rw [hc] at hu; cases hu
    have hCs0Tc : cs0.bufLive tc = none := by
      cases hc : cs0.bufLive tc with
      | none => rfl
      | some c0 =>
        have hu : allocMapUnion cs0.bufLive A_base tc = none := hExtN
        simp only [allocMapUnion, hc] at hu; cases hu
    have hm1' := hRecEnv (by fperm hm1)
    have hm1P : (LkTwoZoneExtInv rt H LkPersistMap.empty
        ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
        lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
          (if mrd = 0#64 then 4096#64 else mrd)
          (if fuel = 0#64 then 100000000#64 else fuel)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        region (tc + 120#64) (cap - 120) ⋆
        cell (t := i32) outErr oldErr ⋆
        lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
        lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
        cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m1 := by fperm hm1'
    obtain ⟨htc8, k, hLp0Init⟩ :=
      hEnter tc cap htc0 htcAl h120 hfit hA0 hCs0Tc m1 hm1P
    let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
      { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                  tc8Ne := htc8, rtNe := hrtNe },
        R_env, envPNe := henv }
    let Fr : SfAssemblyFrame :=
      ⟨⟨A_base.insert tc cap,
        region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
        (lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base)⟩,
       none⟩
    have hChk := hCheck tc cap htc0 htcAl h120 hfit hA0 hCs0Tc htc8 k m1 hm1P hLp0Init
    refine sfAsmCallSpec_check_mono Ψ Γalg _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      hChk ?_
    rintro ⟨raw, ⟨⟩⟩ m2 ⟨H', H_cl, hbr, hm2Lp0, hraw⟩
    refine sfCb_teardown_invLp0_u64 (cfg := cfg) (Fr := Fr) (A_base := A_base)
      (F_base := lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base) (oldErr := oldErr)
      htc0 h120 hfit rfl rfl hout0 hA0 (lkExtFramed_sep_right hFrBase) hm2Lp0
      fun te cs _ ngP ngI _ m4 _ _ _ _ hm4 =>
        hQ raw (if raw = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32 else lkSfTcErrToAdErr te)
          H_cl cs ngP ngI m4 hbr hraw ?_
    have hHook : (SfUnifiedHooksMem cfg Ψ ⋆
        (LkTwoZoneExtInv rt H_cl LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
         cell (t := i32) outErr
           (if raw = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32 else lkSfTcErrToAdErr te) ⋆
         lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
         lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
         cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkEnvLiveMemVerCov H_cl R_env envP envVer lkenv ⋆ F_base)) m4 := by fperm hm4
    have hHook' := sep_mono
      (P' := fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
        SfUnifiedHooksMem
          ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                       tc8Ne := htc8, rtNe := hrtNe },
             R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ mH)
      (fun _ h => ⟨tc, htc8, h⟩) hHook
    fperm hHook'

/-- **Track-1 Compiled Dynamic-`tc` Callback Bridge (`SfCompiledCbBridgeH`)**:
Connects ALL `4` real compiled C0 `LkAddDeclTcOps` wrapper functions (`lk_sf_ad_check`,
`lk_sf_ad_ensure_sort`, `lk_sf_ad_is_prop`, `lk_sf_ad_is_def_eq` ∈ `lkSfFullMod.fns`) inside
zero-shadowing `sfCbFullEnv ro Ψ Γalg` directly to `SF-3a`'s `sfOpsLkHeapDenFramedWf`! -/
structure SfCompiledCbBridgeH (InBound : Nat → Prop) (bud : VBudget) (env : Spec.VEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (okVal : List Nat → Prop)
    (ro : RoState) (Ψ : CodeSpecEnv) (Γcb Γalg : Env)
    (rt pool st envPtr opsPtr : BitVec 64) (addrs : LkTcCallbackAddrs)
    (H0 : LkHeapMap) (Roots : BitVec 64 → Prop) (ExtFrame KeepMeta : Mem 64 → Prop)
    (lkenv : LkEnv) (lpsDecl : List LkName) (pinOn : Bool) : Prop where
  codeSpec_mono : CodeSpecMono Ψ
  codeSpec_all : CodeSpecAll Ψ
  cb_sub_compiled :
    ∀ f as bs xs m Q X, Γcb f as bs xs m Q X → sfCbFullEnv ro Ψ Γalg f as bs xs m Q X
  codeSpec_conforms : CodeSpec.Conforms ro Γcb Ψ
  uses_declared : EnvUsesOnlyDeclared env
  okVal_nonempty : ∀ lps : List LkName, ∃ us, us.length = lps.length ∧ okVal us
  hmE : TcCastMeta InBound bud env oc lkenv
  ro_check : ro.codeAddr "lk_sf_ad_check" = some addrs.checkFn
  ro_ensureSort : ro.codeAddr "lk_sf_ad_ensure_sort" = some addrs.ensureSortFn
  ro_isProp : ro.codeAddr "lk_sf_ad_is_prop" = some addrs.isPropFn
  ro_isDefEq : ro.codeAddr "lk_sf_ad_is_def_eq" = some addrs.isDefEqFn
  check_compiled :
    ∀ {lps : List LkName} {eE : LkExpr} {ePtr lpsPtr errPtr : BitVec 64}
      {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denLps m lpsPtr lps → den.denExpr m ePtr eE →
      lps.Nodup → lkCheckNoMVarNoFVarPure eE = 0 → lkCheckNoLooseBVarsPure eE = true →
      (∀ us, us.length = lps.length → okVal us →
        LkExprLevelsBound InBound bud env lps (fun i => us.getD i 0) eE) →
      Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∃ (H : LkHeapMap) (S : BitVec 64 → Prop),
        LiveFootprint H S ∧ S ePtr ∧ LiveExprIn H ePtr eE ∧ LiveLpsIn H lpsPtr lps ∧
        (∀ us, us.length = lps.length → okVal us →
          TrExprCohSub InBound bud env oc lkenv lps (fun i => us.getD i 0) .empty eE) ∧
        ∀ us, us.length = lps.length → okVal us →
          Γcb "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
            (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
            (fun (raw, ()) m1 =>
              (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
                ∃ H' rE, BorrowStepH S H H' ∧ LiveExprIn H' raw rE ∧
                  (∀ H'' rE', BorrowStepH S H H'' → LiveExprIn H'' raw rE' →
                    (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → rE' = rE) ∧
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                  (∀ r', TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                  TcInferPostCastB InBound bud env oc lkenv lps
                    (fun i => us.getD i 0) H' .empty eE raw ∧
                  den.denEnv m1 envPtr lkenv ∧
                  den.denOwn m1 envPtr lkenv (raw :: os) ∧
                  (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                  (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
            (fun _ _ _ _ => False)
  ensureSort_compiled :
    ∀ {lps : List LkName} {eE : LkExpr} {e' sortE' : VExpr}
      {sortEPtr tyPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i64]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      TrExprS env lkenv lps .empty eE e' →
      (∀ us, us.length = lps.length → okVal us →
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] e' sortE' ∧
        ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
          HasTypeCastB InBound bud env oc lps.length
            (fun i => us.getD i 0) [] sortE' (.sort w)) →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∀ us, us.length = lps.length → okVal us →
        Γcb "lk_sf_ad_ensure_sort" [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H' uE u', u'.WF lps.length ∧
                LiveExprIn H' raw (.sort uE) ∧
                (∀ H'' uE', LiveExprIn H'' raw (.sort uE') →
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → uE' = uE) ∧
                (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                lkLevelToVLevel lps uE = some u' ∧
                InBound (u'.eval (fun i => us.getD i 0)) ∧
                HasTypeCastB InBound bud env oc lps.length
                  (fun i => us.getD i 0) [] e' (.sort u') ∧
                den.denVExpr m1 raw (.sort u') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False)
  isProp_compiled :
    ∀ {lps : List LkName} {tyE : LkExpr} {ty' : VExpr} {u : VLevel}
      {tyPtr errPtr : BitVec 64} {m : Mem 64} {Q : Post [i32]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      UnivTcFullCicBase.lkExprLC tyE → TrExprS env lkenv lps .empty tyE ty' →
      (∀ us, us.length = lps.length → okVal us →
        InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] ty' (.sort u)) →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∀ us, us.length = lps.length → okVal us →
        Γcb "lk_sf_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              HasTypeCastB InBound bud env oc lps.length
                (fun i => us.getD i 0) [] ty' (.sort .zero) ∧
              den.denEnv m1 envPtr lkenv ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e))
          (fun _ _ _ _ => False)
  isDefEq_compiled :
    ∀ {lps : List LkName} {val' t' s' : VExpr} {u : VLevel}
      {tPtr sPtr errPtr : BitVec 64} {m : Mem 64} {os : List (BitVec 64)} {Q : Post [i32]},
      let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
        lpsDecl pinOn
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      (∀ us, us.length = lps.length → okVal us →
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] val' t' ∧
        ∃ w, InBound (w.eval (fun i => us.getD i 0)) ∧
          HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] t' (.sort w)) →
      (∀ us, us.length = lps.length → okVal us →
        InBound (u.eval (fun i => us.getD i 0)) ∧
        HasTypeCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] s' (.sort u)) →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      ∀ us, us.length = lps.length → okVal us →
        Γcb "lk_sf_ad_is_def_eq" [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              IsDefEqCastB InBound bud env oc lps.length (fun i => us.getD i 0) [] t' s' (.sort u) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False)

/-- **Track-1 Master `TcSoundOpsBCast` Theorem (`sfCb_tcSoundOpsBCast_of_compiled_wrappers`)**:
Directly discharges ALL `4` declaration-checker callbacks (`check_cast`, `ensure_sort_cast`,
`is_prop_cast`, `is_def_eq_cast`) of `UnivTcFullCicCastEnv.TcSoundOpsBCast` on `SF-3a`'s
`sfOpsLkHeapDenFramedWf` from the REAL compiled C0 wrappers `lk_sf_ad_{check,ensure_sort,is_prop,
is_def_eq} ∈ lkSfFullMod.fns` (refined via `Γcb ≤ sfCbFullEnv ro Ψ Γalg`)! -/
theorem sfCb_tcSoundOpsBCast_of_compiled_wrappers {InBound bud env oc okVal ro Ψ Γcb Γalg
    rt pool st envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn}
    (hB : SfCompiledCbBridgeH InBound bud env oc okVal ro Ψ Γcb Γalg rt pool st envPtr opsPtr addrs
      H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    TcSoundOpsBCast InBound bud env oc okVal
      (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
      addrs Ψ lkenv envPtr where
  codeSpec_mono := hB.codeSpec_mono
  check_cast := fun {lps eE ePtr lpsPtr errPtr m os Q}
      hEnv hOwn hLps hExpr hnd hmv hlb hLvlB hSpec => by
    obtain ⟨H, S, hfp, hSe, hdE, hdlp, hcohE, hRunAll⟩ :=
      hB.check_compiled hEnv hOwn hLps hExpr hnd hmv hlb hLvlB hSpec
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.checkFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, ePtr, lpsPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H' rE, BorrowStepH S H H' ∧ LiveExprIn H' raw rE ∧
                (∀ H'' rE', BorrowStepH S H H'' → LiveExprIn H'' raw rE' →
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → rE' = rE) ∧
                (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                (∀ r', TrExprS env lkenv lps .empty rE r' → den.denVExpr m1 raw r') ∧
                TcInferPostCastB InBound bud env oc lkenv lps
                  (fun j => i.1.getD j 0) H' .empty eE raw ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_check" addrs.checkFn hB.ro_check _ _ _ m _ _
        (hRunAll us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨H0', rE0, hbr0, hdr0, hdet0, hcval0, hDenR0, hpost0, hEnv1, hOwn1, hExpr1, hVExpr1⟩ :=
      hAll ⟨us0, hlen0, hok0⟩ herr hraw
    obtain ⟨rE0', e', ty', u0, hdr0', _, _, _, htrE, htrR, hT0, _, hty0S⟩ := hpost0
    have hr0Eq : rE0' = rE0 := hdet0 H0' rE0' hbr0 hdr0' hcval0
    subst hr0Eq
    have hwfE := (isDefEqCastB_wf hB.hmE.metaCast.closed hT0).1
    have hwfTy := (isDefEqCastB_wf hB.hmE.metaCast.closed hty0S).1
    have huseE :=
      (IsDefEqCastB.usesOnlyDeclared hB.uses_declared (fun _ h => (List.not_mem_nil h).elim) hT0).1
    have huseTy :=
      (IsDefEqCastB.usesOnlyDeclared hB.uses_declared
        (fun _ h => (List.not_mem_nil h).elim) hty0S).1
    have hDenR : den.denVExpr m1 raw ty' := hDenR0 ty' htrR
    refine ⟨e', ty', htrE, hDenR, hwfE, hwfTy, huseE, huseTy, ?_, hEnv1, hOwn1, hExpr1, hVExpr1⟩
    intro us hlen hok
    obtain ⟨H1', rE1, hbr1, hdr1, _, hcval1, _, hpost1, _, _, _, _⟩ :=
      hAll ⟨us, hlen, hok⟩ herr hraw
    obtain ⟨rE1', e1', ty1', u1, hdr1', _, hcohR1, _, htrE1, htrR1, hT1, hBu1, hty1S⟩ := hpost1
    have hrEq : rE1' = rE0' := hdet0 H1' rE1' hbr1 hdr1' hcval1
    have htrR' : TrExprS env lkenv lps .empty rE1' ty' := hrEq ▸ htrR
    have hEqE := hB.hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty)
      htrE1 htrE ((hcohE us hlen hok).top e1' e' htrE1 htrE) hT1
    have hEqR := hB.hmE.metaCast.tr_defeq (p := 0#64) trivial (VLCtxDefEqCastB.refl .empty)
      htrR1 htrR' (hcohR1.top ty1' ty' htrR1 htrR') hty1S
    exact ⟨.defeq hBu1 hEqR (IsDefEqCastB.refl_r hEqE), u1, hBu1, IsDefEqCastB.refl_r hEqR⟩
  ensure_sort_cast := fun {lps eE e' sortE' sortEPtr tyPtr errPtr m os Q} hEnv hOwn hSort hTy
      htrE hHasT hSpec => by
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
          (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m
          (fun (raw, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → raw ≠ 0#64 →
              ∃ H' uE u', u'.WF lps.length ∧
                LiveExprIn H' raw (.sort uE) ∧
                (∀ H'' uE', LiveExprIn H'' raw (.sort uE') →
                  (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H'' → uE' = uE) ∧
                (lkConcreteHeapDen rt).cvalHeapOf opsPtr m1 H' ∧
                lkLevelToVLevel lps uE = some u' ∧
                InBound (u'.eval (fun j => i.1.getD j 0)) ∧
                HasTypeCastB InBound bud env oc lps.length
                  (fun j => i.1.getD j 0) [] e' (.sort u') ∧
                den.denVExpr m1 raw (.sort u') ∧
                den.denEnv m1 envPtr lkenv ∧
                den.denOwn m1 envPtr lkenv (raw :: os) ∧
                (∀ p e, den.denExpr m p e → den.denExpr m1 p e) ∧
                (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_ensure_sort" addrs.ensureSortFn hB.ro_ensureSort _ _ _ m _ _
        (hB.ensureSort_compiled hEnv hOwn hSort hTy htrE hHasT hSpec us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨raw, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hraw => ?_⟩
    obtain ⟨H0', uE0, u', hwfU, hdu0, hdet0, hcval0, huL0, _, _, hDenS, hEnv1, hOwn1, hExpr1,
      hVExpr1⟩ := hAll ⟨us0, hlen0, hok0⟩ herr hraw
    refine ⟨u', hwfU, fun us hlen hok => ?_, hDenS, hEnv1, hOwn1, hExpr1, hVExpr1⟩
    obtain ⟨H1', uE1, u1', _, hdu1, _, hcval1, huL1, hBu1, hT1, _, _, _, _, _⟩ :=
      hAll ⟨us, hlen, hok⟩ herr hraw
    have huEq : uE1 = uE0 := hdet0 H1' uE1 hdu1 hcval1
    subst huEq; rw [huL0] at huL1; injection huL1 with hEqU; subst hEqU
    exact ⟨hBu1, hT1⟩
  is_prop_cast := fun {lps tyE ty' u tyPtr errPtr m Q} hEnv hTy hlcTy htrTy hTySort hSpec => by
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              HasTypeCastB InBound bud env oc lps.length
                (fun j => i.1.getD j 0) [] ty' (.sort .zero) ∧
              den.denEnv m1 envPtr lkenv ∧
              (∀ p e, den.denExpr m p e → den.denExpr m1 p e))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_is_prop" addrs.isPropFn hB.ro_isProp _ _ _ m _ _
        (hB.isProp_compiled hEnv hTy hlcTy htrTy hTySort hSpec us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨_, hEnv1, hExpr1⟩ := hAll ⟨us0, hlen0, hok0⟩ herr hr0
    exact ⟨fun us hlen hok => (hAll ⟨us, hlen, hok⟩ herr hr0).1, hEnv1, hExpr1⟩
  is_def_eq_cast := fun {lps val' t' s' u tPtr sPtr errPtr m os Q} hEnv hOwn hT hS hvalT hsSort
      hSpec => by
    obtain ⟨us0, hlen0, hok0⟩ := hB.okVal_nonempty lps
    let ValIx := { us : List Nat // us.length = lps.length ∧ okVal us }
    haveI : Nonempty ValIx := ⟨⟨us0, hlen0, hok0⟩⟩
    let den := sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv
      lpsDecl pinOn
    have hPsiAll : ∀ i : ValIx,
        Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
          (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m
          (fun (r, ()) m1 =>
            (∃ R, (cell (t := i32) errPtr 0#32 ⋆ R) m1) → r ≠ 0#32 →
              IsDefEqCastB InBound bud env oc lps.length
                (fun j => i.1.getD j 0) [] t' s' (.sort u) ∧
              den.denEnv m1 envPtr lkenv ∧
              den.denOwn m1 envPtr lkenv os ∧
              (∀ p v, den.denVExpr m p v → den.denVExpr m1 p v))
          (fun _ _ _ _ => False) := fun ⟨us, hlen, hok⟩ =>
      hB.codeSpec_conforms "lk_sf_ad_is_def_eq" addrs.isDefEqFn hB.ro_isDefEq _ _ _ m _ _
        (hB.isDefEq_compiled hEnv hOwn hT hS hvalT hsSort hSpec us hlen hok)
    refine hB.codeSpec_mono _ _ _ _ _ _ _ (codeSpecAll_pair_forall hB.codeSpec_mono hB.codeSpec_all
      hSpec hPsiAll) ?_
    rintro ⟨r, ⟨⟩⟩ m1 ⟨hQ, hAll⟩
    refine ⟨hQ, fun herr hr0 => ?_⟩
    obtain ⟨_, hEnv1, hOwn1, hVExpr1⟩ := hAll ⟨us0, hlen0, hok0⟩ herr hr0
    exact ⟨fun us hlen hok => ⟨u, (hsSort us hlen hok).1, (hAll ⟨us, hlen, hok⟩ herr hr0).1⟩,
      hEnv1, hOwn1, hVExpr1⟩

/-- **Track-1 End-to-End `AddDecl` Step Soundness from Real Compiled Wrappers
(`sfCb_addDeclStep_castB_sound_of_compiled_wrappers`)**:
Directly snaps `sfCb_tcSoundOpsBCast_of_compiled_wrappers` (literal `lk_sf_ad_* ∈ lkSfFullMod.fns`)
into `UnivTcFullCicCastEnv.addDeclStep_castB_sound` on `SF-3a`'s `sfOpsLkHeapDenFramedWf`! -/
theorem sfCb_addDeclStep_castB_sound_of_compiled_wrappers
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {Γext Γcb Γalg : Env} {Ψ : RoState → CodeSpecEnv} (hΨm : ∀ ro, CodeSpecMono (Ψ ro))
    {ro : RoState} (hcs : CodeSpec.Conforms ro (lkAddDeclIndFullEnv Γext Ψ ro) (Ψ ro))
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv}
    {rt pool st envPtr declPtr opsPtr : BitVec 64}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {decl : LkDecl} {lpsDecl : List LkName} {pinOn : Bool}
    {okVal : List Nat → Prop} {m : Mem 64} {Q : Post [i32]}
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env oc lkenv)
    (hal : EnvFreshAligned lkenv env) (hpol : Std3DeclPolicy env lkenv decl)
    (hB : SfCompiledCbBridgeH (fun k => k ≤ 8) bud env oc okVal ro (Ψ ro) Γcb Γalg rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn)
    (hstepNoTc :
      TcSoundOpsBCast (fun k => k ≤ 8) bud env oc okVal
        (sfOpsLkHeapDenFramedWf rt addrs opsPtr H0 Roots ExtFrame KeepMeta env lkenv lpsDecl pinOn)
        addrs (Ψ ro) lkenv envPtr →
      AddDeclStepFaithfulCastB budSub bud oc Γext Ψ ro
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
            DeclAddOutcomeCastB budSub bud lkenv env oc decl budSub' bud' lkenv' env' oc'))
      (fun _ _ _ _ => False) :=
  addDeclStep_castB_sound hΨm hcs htr hal hpol
    (hstepNoTc (sfCb_tcSoundOpsBCast_of_compiled_wrappers hB)) hDen hPre

/-- **Real Compiled `SF-3b` `lk_sf_ind_is_def_eq` Soundness**
(`sfCb_ind_is_def_eq_of_compiled_wrapper`):
Executes literal `lk_sf_ind_is_def_eq ∈ lkSfFullMod.fns` inside zero-shadowing
`sfCbFullEnv ro Ψ Γalg` (`lk_sf_alloc_tc` → `lk_tc_is_def_eq` via `SfLp0ReadOnlyTransfer`
preserving `SfAssemblyInvLp0Diag` → `lk_sf_tc_err_to_ad_err` → `ctx->last_err` → `lk_sf_free_tc`)
for `lctx == NULL`, with single-owned `HooksMem` disjoint from `F_base`! -/
theorem sfCb_ind_is_def_eq_of_compiled_wrapper {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop}
    {lps : List LkName} {t s : BitVec 64} {tE sE : LkExpr} {t' s' A : VExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base)
    (hv : okV lps) (hfp : LiveFootprint H S) (hSt : S t) (hSs : S s)
    (hdtE : LiveExprIn H t tE) (hdsE : LiveExprIn H s sE)
    (hlcT : UnivTcFullCicBase.lkExprLC tE) (hlcS : UnivTcFullCicBase.lkExprLC sE)
    (hcohT : TrExprCohSub InBound bud env oc lkenv lps v .empty tE)
    (hcohS : TrExprCohSub InBound bud env oc lkenv lps v .empty sE)
    (htrT : TrExprS env lkenv lps .empty tE t') (htrS : TrExprS env lkenv lps .empty sE s')
    (hpair : TcDefEqPairCastB InBound bud env oc lps v .empty tE sE t' s' A)
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfLp0ReadOnlyTransfer
        ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                     tc8Ne := htc8, rtNe := hrtNe },
           R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ Γalg)
    (hEnter : ∀ (tc : BitVec 64) (cap : Nat) (_htc0 : tc ≠ 0#64) (_htcAl : tc.toNat % 16 = 0)
        (_h120 : 120 ≤ cap) (_hfit : cap ≤ 2 ^ 64)
        (_hA0 : A_base tc = none) (_hCs0Tc : cs0.bufLive tc = none) (m2 : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ((allocMapUnion cs0.bufLive A_base).insert tc cap) ⋆
       lkTypeCheckerMem tc st 1#64 0#64 pool safety 0#32 0#64 0#64
         (if mrd = 0#64 then 4096#64 else mrd)
         (if fuel = 0#64 then 100000000#64 else fuel)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       region (tc + 120#64) (cap - 120) ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 →
      ∃ (htc8 : tc + 8#64 ≠ 0#64) (k : Nat),
        let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
          { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                      tc8Ne := htc8, rtNe := hrtNe },
            R_env, envPNe := henv }
        let Fr : SfAssemblyFrame :=
          ⟨⟨A_base.insert tc cap,
            region (tc + 120#64) (cap - 120) ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base⟩,
           none⟩
        SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
      cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m)
    (hOomQ : ∀ m2,
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       lkSfCtxMem ctx st hooks mrd fuel 15#32 pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (2#32, ()) m2)
    (hQ : ∀ (res leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches) (ngP ngI : BitVec 64)
        (m4 : Mem 64),
      BorrowStepH S H H' →
      (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v [] t' s' A) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       lkSfCtxMem ctx st hooks mrd fuel leW pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
       lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkEnvLiveMemVerCov H' R_env envP envVer lkenv ⋆
       (fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
         SfUnifiedHooksMem
           ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                        tc8Ne := htc8, rtNe := hrtNe },
              R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ mH) ⋆
       F_base) m4 →
      Q (res, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
      (ctx, envP, 0#64, safety, t, s, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).1
  dsimp only [lkSfIndIsDefEqSpec, lkCps]
  obtain ⟨mRenv, hmVer, hRecEnv⟩ := sep_cell64_read_recover (a := envP + 40#64) (v := envVer)
    (by fperm hm : (lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ _) m)
    (fun _ h => h.2.1)
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hmVer) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ |
    ⟨cap, htc0, htcAl, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl, ite_eq_right hctx]
    have hm1' := hRecEnv (by fperm hm1)
    exact ⟨le, _, by unfold lkSfCtxMem at hm1'; fperm hm1',
      fun m2 hm2 => hOomQ m2 (by unfold lkSfCtxMem; fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hA0 : A_base tc = none := by
      cases h : A_base tc with
      | none => rfl
      | some c =>
        have hu : allocMapUnion cs0.bufLive A_base tc = none := hExtN
        simp only [allocMapUnion] at hu
        cases hc : cs0.bufLive tc with
        | none => rw [hc, h] at hu; cases hu
        | some c0 => rw [hc] at hu; cases hu
    have hCs0Tc : cs0.bufLive tc = none := by
      cases hc : cs0.bufLive tc with
      | none => rfl
      | some c0 =>
        have hu : allocMapUnion cs0.bufLive A_base tc = none := hExtN
        simp only [allocMapUnion, hc] at hu; cases hu
    have hm1' := hRecEnv (by fperm hm1)
    obtain ⟨htc8, k, hLp0Init⟩ :=
      hEnter tc cap htc0 htcAl h120 hfit hA0 hCs0Tc m1 (by fperm hm1')
    let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
      { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                  tc8Ne := htc8, rtNe := hrtNe },
        R_env, envPNe := henv }
    let Fr : SfAssemblyFrame :=
      ⟨⟨A_base.insert tc cap,
        region (tc + 120#64) (cap - 120) ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base⟩,
       none⟩
    have hDeq := (hLp0 tc htc8).isDefEq_lp0 (X := fun _ _ _ _ => False) hv hLp0Init hfp hSt hSs
      hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hpair
    refine sfAsmCallSpec_isDefEq_mono Ψ Γalg _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      hDeq ?_
    rintro ⟨res, ⟨⟩⟩ m2 ⟨H', H_cl, hbr, hm2Lp0, hres1⟩
    refine sfCb_teardown_invLp0_ind_u32 (cfg := cfg) (Fr := Fr) (A_base := A_base)
      (F_base := F_base) (ctx := ctx) (mrd := mrd) (fuel := fuel) (oldLe := le) (pad := pad)
      htc0 h120 hfit rfl rfl hA0 hFrBase hm2Lp0
      fun leW cs _ ngP ngI _ m4 _ _ _ _ hm4 => hQ res leW H_cl cs ngP ngI m4 hbr hres1 ?_
    have hHook : (SfUnifiedHooksMem cfg Ψ ⋆
        (LkTwoZoneExtInv rt H_cl LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
         lkSfCtxMem ctx st hooks mrd fuel leW pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
         lkNameGenMem (st + 24#64) ngP ngI ⋆ cs.mem st ⋆
         cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkEnvLiveMemVerCov H_cl R_env envP envVer lkenv ⋆ F_base)) m4 := by fperm hm4
    have hHook' := sep_mono
      (P' := fun mH => ∃ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
        SfUnifiedHooksMem
          ({ base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                       tc8Ne := htc8, rtNe := hrtNe },
             R_env, envPNe := henv } : SfUnifiedTcCfg InBound bud env oc lkenv v okV) Ψ mH)
      (fun _ h => ⟨tc, htc8, h⟩) hHook
    fperm hHook'

/-! ## 3. Formal Obstruction 4 (Refuting Verbatim `SfAssemblyCallbackBridgeH`) -/

/-- **Formal Obstruction 4 (`obstruct_sfAssemblyCallbackBridgeH_lps_uninhabited`, `0` Hyps!)**:
Verbatim `UnivTcFullAssemblyWpTop.SfAssemblyCallbackBridgeH` instantiated with real
`invH := fun v => SfAssemblyInvH (cfgOf v) Ψ` is **provably uninhabitable** on ANY valid call
state `(m, ...)` for `ensureSortFn`, `isPropFn`, OR `isDefEqFn`!
Reason: those `3` fields universally quantify over `{lps : List LkName}` WITHOUT constraining `lps`
in their premises, yet require `SfAssemblyInvH (cfgOf v) Ψ H Fr .empty lps k m` (which pins
`*(tc + 40#64)` to `LiveLpsIn H dyn.lpP lps`: `1#64` for `lps = []`, vs a non-scalar heap pointer
for `lps = [.anonymous]`).
This formally certifies WHY Track 1 (`SfCompiledCbBridgeH` + `SfAssemblyInvLp0`, where
`*(tc + 40#64) = 0#64` is `lps`-independent and `TrExprS`/`HasTypeCastB` constrain `lps`) is the
exact non-vacuous compiled callback bridge! -/
theorem obstruct_sfAssemblyCallbackBridgeH_lps_uninhabited {InBound bud env oc okVal ro Ψ Γalg
    den addrs lkenv envPtr tc}
    {cfgOf : (v : Nat → Nat) →
      SfUnifiedTcCfg InBound bud env oc lkenv v
        (fun lps => ∃ us, us.length = lps.length ∧ okVal us ∧ v = fun i => us.getD i 0)}
    (hTc : ∀ v, (cfgOf v).base.tc = tc)
    (hcb : SfAssemblyCallbackBridgeH SfAssemblyFrame InBound bud env oc okVal ro Ψ Γalg den addrs
      lkenv envPtr tc (fun v => SfAssemblyInvH (cfgOf v) Ψ)) :
    (∀ {eE sortE' sortEPtr tyPtr errPtr m os Q},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m sortEPtr sortE' → den.denExpr m tyPtr eE →
      Ψ addrs.ensureSortFn [i64, i64, i32, i64, i64, i64] [i64]
        (addrs.tcCtx, envPtr, 1#32, sortEPtr, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      False) ∧
    (∀ {tyE tyPtr errPtr m Q},
      den.denEnv m envPtr lkenv → den.denExpr m tyPtr tyE →
      Ψ addrs.isPropFn [i64, i64, i32, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tyPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      False) ∧
    (∀ {t' s' tPtr sPtr errPtr m os Q},
      den.denEnv m envPtr lkenv → den.denOwn m envPtr lkenv os →
      den.denVExpr m tPtr t' → den.denVExpr m sPtr s' →
      Ψ addrs.isDefEqFn [i64, i64, i32, i64, i64, i64] [i32]
        (addrs.tcCtx, envPtr, 1#32, tPtr, sPtr, errPtr, ()) m Q (fun _ _ _ _ => False) →
      False) := by
  have hConflict : ∀ {m : Mem 64} {H1 H2 : LkHeapMap} {Fr1 Fr2 : SfAssemblyFrame} {k1 k2 : Nat}
      {v1 v2 : Nat → Nat},
      SfAssemblyInvH (cfgOf v1) Ψ H1 Fr1 .empty [] k1 m →
      SfAssemblyInvH (cfgOf v2) Ψ H2 Fr2 .empty [.anonymous] k2 m → False := by
    intro m H1 H2 Fr1 Fr2 k1 k2 v1 v2 hm1 hm2
    rcases hm1 with ⟨_, _, ⟨d1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlp1,
      _, hmem1⟩, _, _⟩
    rcases hm2 with ⟨_, _, ⟨d2, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlp2,
      _, hmem2⟩, _, _⟩
    have h1eq : d1.lpP = 1#64 := hlp1
    rcases hlp2 with ⟨_, _, ⟨_, hns2, _⟩, _, _⟩
    rw [hTc v1] at hmem1; rw [hTc v2] at hmem2
    have hld1 : loadVal m i64 (tc + 40#64) = some d1.lpP :=
      loadVal_cell64 (by unfold lkTypeCheckerMem at hmem1; fperm hmem1)
    have hld2 : loadVal m i64 (tc + 40#64) = some d2.lpP :=
      loadVal_cell64 (by unfold lkTypeCheckerMem at hmem2; fperm hmem2)
    have hEq : d2.lpP = 1#64 := (Option.some.inj (hld2.symm.trans hld1)).trans h1eq
    rw [hEq] at hns2; exact absurd hns2 (by decide)
  obtain ⟨us0, hl0, ho0⟩ := hcb.okVal_nonempty []
  obtain ⟨us1, hl1, ho1⟩ := hcb.okVal_nonempty [.anonymous]
  refine ⟨fun hEnv hOwn hSort hTy hPsi => ?_, fun hEnv hTy hPsi => ?_,
    fun hEnv hOwn hT hS hPsi => ?_⟩
  · obtain ⟨H1, _, Fr1, k1, _, hm1, _⟩ := hcb.ensureSort_cb (lps := []) hEnv hOwn hSort hTy hPsi
    obtain ⟨H2, _, Fr2, k2, _, hm2, _⟩ :=
      hcb.ensureSort_cb (lps := [.anonymous]) hEnv hOwn hSort hTy hPsi
    exact hConflict (hm1 us0 hl0 ho0) (hm2 us1 hl1 ho1)
  · obtain ⟨H1, _, Fr1, k1, hm1, _⟩ := hcb.isProp_cb (lps := []) hEnv hTy hPsi
    obtain ⟨H2, _, Fr2, k2, hm2, _⟩ := hcb.isProp_cb (lps := [.anonymous]) hEnv hTy hPsi
    exact hConflict (hm1 us0 hl0 ho0) (hm2 us1 hl1 ho1)
  · obtain ⟨H1, _, Fr1, k1, _, _, hm1, _⟩ := hcb.isDefEq_cb (lps := []) hEnv hOwn hT hS hPsi
    obtain ⟨H2, _, Fr2, k2, _, _, hm2, _⟩ :=
      hcb.isDefEq_cb (lps := [.anonymous]) hEnv hOwn hT hS hPsi
    exact hConflict (hm1 us0 hl0 ho0) (hm2 us1 hl1 ho1)

/-! ## 4. Real Compiled `lk_sf_ad_check` & `lk_sf_ad_is_prop` Executions (`0` Mocks!) -/

private theorem sfCb_sort0_map_insert4 {Ψ Γalg} {io : Bool}
    {rt st envP envVer hooks tc lpV mrd fuel pSort pBuf su tOk : BitVec 64}
    {capS capT : Nat} {safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m7 : Mem 64} {kErr : BitVec 32 → Mem 64 → Prop} {kOk : Mem 64 → Prop}
    (hB0 : pBuf ≠ 0#64) (htcH : LkHeapTcWf 16 H)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hpSort : H pSort = some oSort) (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hsu0 : su ≠ 0#64) (hsuNs : isTaggedScalar su = false) (hHsuN : H su = none)
    (htNeSu : tOk ≠ su) (hHtN : H tOk = none)
    (hCsS : LkObjCsSzWf
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩)
    (hCsT : LkObjCsSzWf
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩)
    (hFrTc15 : LkExtFramed ext
      (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F))
    (hm7Ext :
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m7)
    (hOomIns : ∀ (H' : LkHeapMap) mE,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      (H' = H ∨ H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } }) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd (fuel - 1#64)
          15#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) mE →
      kErr 15#32 mE)
    (hOkIns : ∀ (esM' : List LkExprMapEntryVal) m12,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      let H3 := (H2.incAtN pSort 1).incAtN tOk 1
      (∃ dst < 4, esM' = (List.replicate 4 LkExprMapEntryVal.empty).set dst
        ⟨pSort, tOk, lkDataHash (LkExpr.sort .zero).data, 1#32⟩) →
      esM'.length = 4 →
      ((esM'.headD LkExprMapEntryVal.empty).key = 0#64 ∨
        (esM'.headD LkExprMapEntryVal.empty).key = pSort) →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 0#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (if io = true then st + 64#64 else st + 40#64) pBuf 4#64 1#64 ⋆
        lkExprMapBufFoot pBuf 4#64 esM' 96 ⋆ F)) m12 →
      kOk m12) :
    cCall1 (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) "lk_expr_map_insert"
      [i64, i64, i64, i64, i64] i32
      (rt, 0#64, if io = true then st + 64#64 else st + 40#64, pSort, tOk, ())
      (fun ins m5 =>
        if ins = 2#32 then
          mTcFailOom (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) tc
            (fun ec => cDec (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 0) rt tOk
              (scopedRecDepthExit tc (fun m'' => kErr ec m''))) m5
        else scopedRecDepthExit tc (fun m'' => kOk m'') m5) m7 := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
  have hExIns : Extern.mk "lk_expr_map_insert" [i64, i64, i64, i64, i64] [i32] ∈
      lkTcFullRecMod.externs := by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
  let cacheP := if io = true then st + 64#64 else st + 40#64
  let oS : LkHeapObj :=
    ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
  let oT : LkHeapObj :=
    ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
  let H2 := (H.insert su oS).insert tOk oT
  have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
  have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
  have hH2sort : H2 pSort = some oSort := by
    have h1 : pSort ≠ su := fun h => by rw [h, hHsuN] at hpSort; cases hpSort
    have h2 : pSort ≠ tOk := fun h => by rw [h, hHtN] at hpSort; cases hpSort
    simp [H2, LkHeapMap.insert, h1, h2, hpSort]
  obtain ⟨hLeH2, htcH2⟩ := sfCb_sort0_htcH2 htcH hNoMData hHsuN hHtN htNeSu
  have hcsH2 : ∀ q o, H2 q = some o → LkObjCsSzWf o := fun q o hq => by
    by_cases hqt : q = tOk
    · subst q; rw [hH2t] at hq; injection hq with e; subst e; exact hCsT
    · by_cases hqs : q = su
      · subst q; rw [hH2su] at hq; injection hq with e; subst e; exact hCsS
      · simp only [H2, LkHeapMap.insert, hqt, hqs, ↓reduceIte] at hq; exact hcs0 q o hq
  refine cCall_fullRec_ext hExIns ?_
  apply sfAssemblyCore_lift_ext hC.hMapInsRc
  dsimp only [lkExprMapInsertRcLiveSpec]
  dsimp only at hm7Ext
  refine ⟨pBuf, 4#64, 0#64, _, by fperm hm7Ext, ?_⟩
  rw [ite_eq_right (by decide : (4#64 : BitVec 64) ≠ 0#64),
    ite_eq_right (by decide : ¬ ((4#64 : BitVec 64).ult ((0#64 + 1#64) * 2#64) = true))]
  dsimp only [lkExprMapInsertAfterRcLiveSpec]
  rcases sep_pure_l.mp hm7Ext with ⟨hDisjP2, hm7Core⟩
  obtain ⟨w2, hmW2⟩ := lkZoneCore_unpack (by fperm hm7Core :
    (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m7)
  have hwfM2 : LkMapHeapRcWf 16 w2.live H2 w2.addrs :=
    ⟨w2.nd, w2.domH, htcH2, fun p o hp =>
      let hw := w2.objWf p o (Or.inl hp)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hcsH2 p o hp,
       hw.2.2.2.2.2.2⟩⟩
  obtain ⟨mMH2, mR2, hu2, hd2, hmMH2, hmR2⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW2; fperm hmW2 :
    (MultiHeapInv rt w2.regs w2.live ⋆
     (lkRtMetaMem rt w2.rm ⋆ lkHeapObjsMem H2 w2.addrs ⋆
      lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆
      (lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F))) m7)
  have hRepack2 : ∀ regs' m', SameRegionsGeom w2.regs regs' →
      (MultiHeapInv rt regs' w2.live ⋆ Eq mR2) m' →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m' :=
    fun regs' m' _ hm' => by
      have h1 := sep_mono (fun _ hx => hx ▸ hmR2) (by fperm hm' : (Eq mR2 ⋆ _) m')
      have hCore : (LkZoneCoreInv rt H2 [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆
           lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpV 1#64 mrd (fuel - 1#64)
             0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
           cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
           cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           lkExprMapHdrMem cacheP pBuf 4#64 0#64 ⋆
           lkExprMapBufFoot pBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) m' :=
        lkZoneCore_pack { w2 with regs := regs' } (by dsimp only [LkZoneCoreData.mem]; fperm h1)
      exact sep_pure_l.mpr ⟨hDisjP2, by fperm hCore⟩
  refine ⟨16, H2, fun _ => .sort .zero, .sort .zero, w2.regs, w2.live, w2.rm, w2.addrs,
    pBuf, 4#64, 0#64, List.replicate 4 LkExprMapEntryVal.empty, 96, _, mR2,
    hwfM2, by decide, hB0, by simp, by decide,
    sep_iff.mpr ⟨mMH2, mR2, hu2, hd2, hmMH2, rfl⟩, hmR2, liveExprIn_mono hLeH2 hLiveSort,
    fun e he hne => by simp [LkExprMapEntryVal.empty] at he; subst he; exact absurd rfl hne,
    fun regs' m8 hgeom hm8 => ?_,
    fun dst hdst regs' m8 _ hgeom hm8 => ?_,
    fun dst hdst _ _ hstE => by
      have hmem := List.getElem_mem hdst
      simp only [List.mem_replicate] at hmem
      exact absurd (congrArg LkExprMapEntryVal.state hmem.2) hstE⟩
  · have hm8Tc := hRepack2 regs' m8 hgeom hm8
    rw [ite_eq_left rfl]
    refine sfCb_tc_set_err_oom (by unfold lkTypeCheckerMem at hm8Tc; fperm hm8Tc) fun m8e hm8e => ?_
    dsimp only [cDec]
    refine cCall_fullRec_ext hExDec ?_
    apply sfAssemblyCore_lift_ext hC.hDecExt
    exact sfCb_drop_sort1_oom hFrTc15 hH2t hH2su (Ne.symm htNeSu) hsu0 hsuNs
      (by simp [oT, lkMkCtorHdr, lkRcIsLastRef]) (by simp [oS, lkMkCtorHdr, lkRcIsLastRef])
      (by simp [oT, LkObjPayload.children]) (by simp [oS, LkObjPayload.children])
      (by dsimp only [cacheP] at hm8e; unfold lkTypeCheckerMem; fperm hm8e)
      fun H' m8d hH' hm8d => by
        dsimp only [scopedRecDepthExit, mUpd64]
        refine ⟨1#64, _, by unfold lkTypeCheckerMem at hm8d; fperm hm8d, fun m8x hm8x => ?_⟩
        rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl] at hm8x
        have hEr2 : H2.erase tOk = H.insert su oS := by
          funext q; by_cases hqt : q = tOk
          · subst q; simp [LkHeapMap.erase, LkHeapMap.insert, htNeSu, hHtN]
          · simp [H2, LkHeapMap.erase, LkHeapMap.insert, hqt]
        have hH'Eq :
            H' = H ∨ H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } } := by
          rw [hEr2] at hH'
          rcases hH' with rfl | rfl
          · left; funext q; by_cases hqs : q = su
            · subst q; simp [LkHeapMap.erase, hHsuN]
            · simp [LkHeapMap.erase, LkHeapMap.insert, hqs]
          · right; funext q; by_cases hqs : q = su
            · subst q; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqs]
        exact hOomIns H' m8x hH'Eq (by unfold lkTypeCheckerMem; fperm hm8x)
  · have hm8Tc := hRepack2 regs' m8 hgeom hm8
    dsimp only [lkCps]
    refine lkTwoZoneExt_inc_step hm8Tc (Or.inr (Or.inr ⟨oSort, hH2sort⟩)) fun m9 hm9 => ?_
    refine ⟨_, by fperm hm9, ?_⟩
    have hH2t' : (H2.incAtN pSort 1) tOk = some oT := by
      have hne : tOk ≠ pSort := fun h => by rw [h, hpSort] at hHtN; cases hHtN
      simp [LkHeapMap.incAtN, hH2sort, LkHeapMap.insert, hne, hH2t]
    refine lkTwoZoneExt_inc_step hm9 (Or.inr (Or.inr ⟨oT, hH2t'⟩)) fun m10 hm10 => ?_
    refine ⟨_, by fperm hm10, fun m11 hm11 => ?_⟩
    rw [ite_eq_right (by decide : (1#32 : BitVec 32) ≠ 2#32)]
    dsimp only [scopedRecDepthExit, mUpd64]
    refine ⟨1#64, _, by unfold lkTypeCheckerMem at hm11; fperm hm11, fun m12 hm12 => ?_⟩
    rw [show (1#64 : BitVec 64) - 1#64 = 0#64 from rfl] at hm12
    let esM' := (List.replicate 4 LkExprMapEntryVal.empty).set dst
      ⟨pSort, tOk, lkDataHash (LkExpr.sort .zero).data, 1#32⟩
    have hHead : (esM'.headD LkExprMapEntryVal.empty).key = 0#64 ∨
        (esM'.headD LkExprMapEntryVal.empty).key = pSort := by
      cases dst with | zero => exact Or.inr rfl | succ _ => exact Or.inl rfl
    exact hOkIns esM' m12 ⟨dst, by simpa using hdst, rfl⟩ (by simp [esM']) hHead
      (by unfold lkTypeCheckerMem; fperm hm12)

/-- **Real Compiled `lk_tc_check` Execution on `pSort = Sort .zero` (`0` Mocks, Arbitrary `Ψ, Γalg`,
including `Γalg := False`!)**: executes literal `lk_tc_check ∈ lkTcCoreRecFns` inside
`sfAssemblyFullEnv Ψ Γalg` directly on an initialized dynamic `tc` (`*(tc + 40#64) = 0#64`),
covering ALL `3` paths (success `tOk` with `mInfer` updated at `dst < 4` and `d1 = d2 = dn = 0#64`,
OOM with `d1 = d2 = dn = 0#64`, and diagnostic error with `dn` zero/scalar or `lk_inc`'d)! -/
theorem sfCb_exec_tc_check_sort0 {Ψ Γalg}
    {rt st envP envVer tc hooks mrd fuel pSort pMapBuf : BitVec 64}
    {safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (henv : envP ≠ 0#64) (hM0 : pMapBuf ≠ 0#64)
    (hmrdPos : 0 < mrd.toNat) (hfuelPos : 0 < fuel.toNat)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hpSort : H pSort = some oSort) (hpNs : isTaggedScalar pSort = false)
    (hpHdr : oSort.hdr.tag = 3#8 ∧ oSort.hdr.other = 1#8)
    (hpPay : oSort.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data))
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hExtFr : ∀ (errW : BitVec 32) (recW mrdW fuelW lpW dnW : BitVec 64),
      LkExtFramed ext
        (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 lpW recW mrdW fuelW errW 0#32
           0#64 0#64 dnW hooks 134217728#64 ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
         lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd fuel
        0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) m)
    (hErrQ : ∀ (errC : BitVec 32) (dn : BitVec 64) (H' : LkHeapMap) (mE : Mem 64),
      errC ≠ 0#32 →
      (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧
        (H' = H ∨
         ∃ su capS, su ≠ 0#64 ∧ isTaggedScalar su = false ∧ H su = none ∧
           let oS : LkHeapObj :=
             ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
           LkObjCsSzWf oS ∧
           H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } })) ∨
       (∃ oU, H dn = some oU ∧ H' = H.incAtN dn 1 ∧
          0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
         errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) mE →
      Q (0#64, ()) mE)
    (hOkQ : ∀ (su tOk : BitVec 64) (capS capT dst : Nat)
        (esM' : List LkExprMapEntryVal) (mE : Mem 64),
      su ≠ 0#64 → isTaggedScalar su = false → su ≠ 1#64 → H su = none →
      tOk ≠ 0#64 → isTaggedScalar tOk = false → tOk ≠ su → H tOk = none →
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H3 := (((H.insert su oS).insert tOk oT).incAtN pSort 1).incAtN tOk 1
      LkObjCsSzWf oS → LkObjCsSzWf oT →
      dst < 4 →
      esM' = (List.replicate 4 LkExprMapEntryVal.empty).set dst
        ⟨pSort, tOk, lkDataHash (LkExpr.sort .zero).data, 1#32⟩ →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
       lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd (fuel - 1#64)
         0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆ F) mE →
      Q (tOk, ()) mE) :
    sfAssemblyFullEnv Ψ Γalg "lk_tc_check" t3 t1 (tc, pSort, 1#64, ()) m Q X := by
  have hmemLk : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
  have hmemLn : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
  have hmemInf : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by
    dsimp only [lkTcCoreRecFns]; mlistT
  have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
    dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
  have hUnwind : ∀ {errC : BitVec 32} {dn : BitVec 64} {H' : LkHeapMap} {mE : Mem 64},
      errC ≠ 0#32 →
      (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧
        (H' = H ∨
         ∃ su capS, su ≠ 0#64 ∧ isTaggedScalar su = false ∧ H su = none ∧
           let oS : LkHeapObj :=
             ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
           LkObjCsSzWf oS ∧
           H' = H.insert su { oS with hdr := { oS.hdr with rc := lkRcStuckSt } })) ∨
       (∃ oU, H dn = some oU ∧ H' = H.incAtN dn 1 ∧
          0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 1#64 0#64 mrd (fuel - 1#64)
          errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
        lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)) mE →
      mWr64 (tc + 40#64) 0#64 (fun mE2 =>
        ∃ e0 Re, (cell (t := i32) (tc + 72#64) e0 ⋆ Re) mE2 ∧
        if e0 = 0#32 ∧ errC ≠ 0#32 then
          cCall0 (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 2) "lk_tc_set_err"
            [i64, i32, i64, i64, i64] (tc, errC, 0#64, 0#64, 0#64, ())
            (fun mE3 => Q (0#64, ()) mE3) mE2
        else Q (0#64, ()) mE2) mE := fun {errC dn H' mE} hec hdn hmE => by
    dsimp only [mWr64]
    refine ⟨1#64, _, by unfold lkTypeCheckerMem at hmE; fperm hmE, fun mE2 hmE2 => ?_⟩
    refine ⟨errC, _, by unfold lkKernelDiagMem at hmE2; fperm hmE2, ?_⟩
    rw [ite_eq_right (fun h => hec h.1)]
    exact hErrQ errC dn H' mE2 hec hdn (by unfold lkTypeCheckerMem; fperm hmE2)
  refine sfAssemblyFullEnv_of_fullRec Ψ Γalg (k := 3) (fn := lk_tc_check)
    (lkTcFullRecMod_mem_core hmemLk) ?_
  refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmemLk ?_
  dsimp only [lkTcCoreStepEnv, lkTcCheckSpec, cWrapExpE]
  refine ⟨st, _, by unfold lkTypeCheckerMem at hm; fperm hm, rt, _, by fperm hm, ?_⟩
  refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemLn) ?_
  refine lkTcFullRecEnv_core_intro (fn := lean__tc_check) hmemLn ?_
  dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64]
  refine ⟨0#64, _, by unfold lkTypeCheckerMem at hm; fperm hm, fun m2 hm2 => ?_⟩
  refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemInf) ?_
  refine sfCb_infer_sort0_step1 (io := false) (entries := pMapBuf) (cap := 4#64)
    (es := List.replicate 4 LkExprMapEntryVal.empty) (allocCap := 96) (F := F)
    hrt0 henv hmrdPos hfuelPos (fun _ => rfl) htcH hcs0 hRcBnd hpSort hpNs hpHdr hpPay hLiveSort
    (fun _ _ => ⟨by simp, by decide⟩)
    (fun e he => by simp [LkExprMapEntryVal.empty] at he; subst he; rfl)
    (by
      rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
      exact fun q c hq mF hmF =>
        hExtFr 0#32 1#64 mrd (fuel - 1#64) 1#64 0#64 q c hq mF (by fperm hmF))
    (by rw [ite_eq_right (by decide : (false : Bool) ≠ true)]; unfold lkTypeCheckerMem; fperm hm2)
    (fun errC dn H' mE hec hdn hmE => by
      rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hmE
      exact hUnwind hec (hdn.imp (fun ⟨hs, he⟩ => ⟨hs, Or.inl he⟩) id) hmE)
    (fun mE hmE => by
      rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hmE
      exact hUnwind (by decide) (Or.inl ⟨Or.inl rfl, Or.inl rfl⟩) hmE)
    (fun su tOk capS capT m7 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN hCsS hCsT hm7Ext => ?_)
  refine sfCb_sort0_map_insert4 (io := false) hM0 htcH hNoMData hcs0 hpSort hLiveSort
    hsu0 hsuNs hHsuN htNeSu hHtN hCsS hCsT
    (by
      rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
      exact fun q c hq mF hmF =>
        hExtFr 15#32 1#64 mrd (fuel - 1#64) 1#64 0#64 q c hq mF (by fperm hmF))
    hm7Ext
    (fun H' mE hH' hmE => by
      rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hmE
      exact hUnwind (by decide)
        (Or.inl ⟨Or.inl rfl, hH'.imp id fun h => ⟨su, capS, hsu0, hsuNs, hHsuN, hCsS, h⟩⟩) hmE)
    (fun esM' m12 ⟨dst, hdst, hesEq⟩ _ _ hm12 => ?_)
  rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hm12
  dsimp only [mWr64]
  refine ⟨1#64, _, by unfold lkTypeCheckerMem at hm12; fperm hm12, fun m13 hm13 => ?_⟩
  simp only [Bool.true_eq_false, ↓reduceIte]
  refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg ?_)
  exact hOkQ su tOk capS capT dst esM' m13 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN
    hCsS hCsT hdst hesEq (by unfold lkTypeCheckerMem; fperm hm13)

/-- **Real Compiled `lk_sf_ad_check` Execution on `(pSort = Sort .zero, 1#64 = [])` (`0` Mocks,
Arbitrary `ro, Ψ, Γalg`, including `Γalg := False`!)**! -/
theorem sfCb_exec_ad_check_sort0 {ro Ψ Γalg}
    {rt st envP envVer ctx hooks mrd fuel pSort pMapBuf outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64)
    (hout0 : outErr ≠ 0#64) (hM0 : pMapBuf ≠ 0#64)
    (hmrdPos : 0 < (if mrd = 0#64 then 4096#64 else mrd).toNat)
    (hfuelPos : 0 < (if fuel = 0#64 then 100000000#64 else fuel).toNat)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hpSort : H pSort = some oSort) (hpNs : isTaggedScalar pSort = false)
    (hpHdr : oSort.hdr.tag = 3#8 ∧ oSort.hdr.other = 1#8)
    (hpPay : oSort.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data))
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hExtFr : ∀ (errW : BitVec 32) (len' : BitVec 64) (esM' : List LkExprMapEntryVal),
      esM'.length = 4 →
      LkExtFramed ext
        (cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 len' ⋆
         lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) m)
    (hOomQ : ∀ (H' : LkHeapMap) (errW : BitVec 32) m4,
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) m4 →
      Q (0#64, ()) m4)
    (hOkQ : ∀ (su tOk : BitVec 64) (capS capT : Nat) (esM' : List LkExprMapEntryVal) m4,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      let H3 := (H2.incAtN pSort 1).incAtN tOk 1
      su ≠ 0#64 → isTaggedScalar su = false → su ≠ 1#64 → H su = none →
      tOk ≠ 0#64 → isTaggedScalar tOk = false → tOk ≠ su → H tOk = none →
      LkObjCsSzWf oS → LkObjCsSzWf oT →
      esM'.length = 4 →
      (esM'.headD LkExprMapEntryVal.empty).key = 0#64 ∨
        (esM'.headD LkExprMapEntryVal.empty).key = pSort →
      (LkTwoZoneExtInv rt H3 LkPersistMap.empty ext ⋆
       cell (t := i32) outErr 0#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆ F) m4 →
      Q (tOk, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ad_check" [i64, i64, i32, i64, i64, i64] [i64]
      (ctx, envP, safety, pSort, 1#64, outErr, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).2.1
  dsimp only [lkSfAdExprCbSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
    exact ⟨oldErr, _, by fperm hm1, fun m2 hm2 => hOomQ H 15#32 m2 (by fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext (cap := cap) hExtN
    let mrd' := if mrd = 0#64 then 4096#64 else mrd
    let fuel' := if fuel = 0#64 then 100000000#64 else fuel
    let F1 : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F
    have hFrTc : ∀ (ec : BitVec 32), LkExtFramed (ext.insert tc cap)
        (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 1#64 1#64 mrd' (fuel' - 1#64)
           ec 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
         lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F1) := by
      intro ec q c hq mF hmF
      by_cases hqt : q = tc
      · subst q
        obtain ⟨m1a, m2a, rfl, _, h1a, _⟩ := sep_iff.mp (by
          unfold lkTypeCheckerMem at hmF; fperm hmF : (cell64 tc st ⋆ _) mF)
        rw [← h1a, union_eq, mem_union_iff]
        exact Or.inl ((mem_At_iff _ _ _).mpr ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩)
      · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
        obtain ⟨m1a, m2a, rfl, _, h1a, _⟩ := sep_iff.mp (by
          dsimp only [F1] at hmF; fperm hmF :
          ((cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
            cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
            cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
            lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
            lkExprMapBufFoot pMapBuf 4#64
              (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) ⋆ _) mF)
        rw [union_eq, mem_union_iff]
        exact Or.inl (hExtFr oldErr 0#64 _ List.length_replicate q c hq m1a h1a)
    have hmemLk : lk_tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemLn : lean__tc_check ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemInf : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistT
    have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
    have hUnwind : ∀ {errC : BitVec 32} {dn : BitVec 64} {H' H0 : LkHeapMap} {mE : Mem 64},
        errC ≠ 0#32 →
        (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H' = H0) ∨
         (∃ oU, H0 dn = some oU ∧ H' = H0.incAtN dn 1 ∧
            0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext.insert tc cap) ⋆
         (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 1#64 0#64 mrd' (fuel' - 1#64)
            errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F1)) mE →
        mWr64 (tc + 40#64) 0#64 (fun mE2 =>
          ∃ e0 Re, (cell (t := i32) (tc + 72#64) e0 ⋆ Re) mE2 ∧
          if e0 = 0#32 ∧ errC ≠ 0#32 then
            cCall0 (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 2) "lk_tc_set_err"
              [i64, i32, i64, i64, i64] (tc, errC, 0#64, 0#64, 0#64, ())
              (fun mE3 => ∃ te R, (cell (t := i32) (tc + 72#64) te ⋆ R) mE3 ∧
                sfWriteOptU32 outErr
                  (if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
                   else lkSfTcErrToAdErr te) mE3
                  (fun m3 => sfCbFreeTcSpec (tc, ()) m3 (fun () m4 => Q (0#64, ()) m4)
                    (fun _ _ _ _ => False))) mE2
          else
            ∃ te R, (cell (t := i32) (tc + 72#64) te ⋆ R) mE2 ∧
            sfWriteOptU32 outErr
              (if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr te = 0#32 then 13#32
               else lkSfTcErrToAdErr te) mE2
              (fun m3 => sfCbFreeTcSpec (tc, ()) m3 (fun () m4 => Q (0#64, ()) m4)
                (fun _ _ _ _ => False))) mE := fun {errC _ _ H0 _} hec hdn hmE => by
      dsimp only [mWr64]
      refine ⟨1#64, _, by unfold lkTypeCheckerMem at hmE; fperm hmE, fun mE2 hmE2 => ?_⟩
      refine ⟨errC, _, by unfold lkKernelDiagMem at hmE2; fperm hmE2, ?_⟩
      rw [ite_eq_right (fun h => hec h.1)]
      refine ⟨errC, _, by unfold lkKernelDiagMem at hmE2; fperm hmE2, ?_⟩
      let errW := if (0#64 : BitVec 64) = 0#64 ∧ lkSfTcErrToAdErr errC = 0#32 then 13#32
        else lkSfTcErrToAdErr errC
      dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
      refine ⟨oldErr, _, by dsimp only [F1] at hmE2; fperm hmE2, fun mE3 hmE3 => ?_⟩
      refine sfCb_free_tc_with_dn
        (F := cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pMapBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF =>
          hExtFr errW 0#64 _ List.length_replicate q c hq mF (by fperm hmF))
        hdn (by unfold lkTypeCheckerMem; fperm hmE3) fun m4 hm4 => ?_
      rw [hEr] at hm4; exact hOomQ H0 errW m4 (by fperm hm4)
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ Γalg (k := 3) (fn := lk_tc_check)
      (lkTcFullRecMod_mem_core hmemLk) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_check) hmemLk ?_
    dsimp only [lkTcCoreStepEnv, lkTcCheckSpec, cWrapExpE]
    refine ⟨st, _, by unfold lkTypeCheckerMem at hm1; fperm hm1, rt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemLn) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_check) hmemLn ?_
    dsimp only [lkTcCoreStepEnv, leanTcCheckSpec, mUpd64]
    refine ⟨0#64, _, by unfold lkTypeCheckerMem at hm1; fperm hm1, fun m2 hm2 => ?_⟩
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemInf) ?_
    refine sfCb_infer_sort0_step1 (io := false) (entries := pMapBuf) (cap := 4#64)
      (es := List.replicate 4 LkExprMapEntryVal.empty) (allocCap := 96) (F := F1)
      hrt0 henv hmrdPos hfuelPos (fun _ => rfl) htcH hcs0 hRcBnd hpSort hpNs hpHdr hpPay hLiveSort
      (fun _ _ => ⟨by simp, by decide⟩)
      (fun e he => by simp [LkExprMapEntryVal.empty] at he; subst he; rfl)
      (by rw [ite_eq_right (by decide : (false : Bool) ≠ true)]; exact hFrTc 0#32)
      (by rw [ite_eq_right (by decide : (false : Bool) ≠ true)]
          dsimp only [F1, mrd', fuel']; unfold lkTypeCheckerMem; fperm hm2)
      (fun errC dn H' mE hec hdn hmE => by
        rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hmE
        exact hUnwind hec hdn hmE)
      (fun mE hmE => by
        rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hmE
        exact hUnwind (by decide) (Or.inl ⟨Or.inl rfl, rfl⟩) hmE)
      (fun su tOk capS capT m7 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN hCsS hCsT hm7Ext => ?_)
    refine sfCb_sort0_map_insert4 (io := false) hM0 htcH hNoMData hcs0 hpSort hLiveSort
      hsu0 hsuNs hHsuN htNeSu hHtN hCsS hCsT
      (by rw [ite_eq_right (by decide : (false : Bool) ≠ true)]; exact hFrTc 15#32)
      hm7Ext
      (fun H' mE _ hmE => by
        rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hmE
        exact hUnwind (by decide) (Or.inl ⟨Or.inl rfl, rfl⟩) hmE)
      (fun esM' m12 _ hLen hHead hm12 => ?_)
    rw [ite_eq_right (by decide : (false : Bool) ≠ true)] at hm12
    dsimp only [mWr64]
    refine ⟨1#64, _, by unfold lkTypeCheckerMem at hm12; fperm hm12, fun m13 hm13 => ?_⟩
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg ?_)
    have hm13Tc : (LkTwoZoneExtInv rt (((H.insert su
        ⟨lkMkCtorHdr 1 1 8, capS,
          .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩).insert
        tOk ⟨lkMkCtorHdr 3 1 8, capT,
          .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩).incAtN
        pSort 1 |>.incAtN tOk 1)
        LkPersistMap.empty (ext.insert tc cap) ⋆
        lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd' (fuel' - 1#64)
          0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
        region (tc + 120#64) (cap - 120) ⋆
        cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
        cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 1#64 ⋆
        lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆ F) m13 := by
      dsimp only [F1] at hm13; unfold lkTypeCheckerMem; fperm hm13
    refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm13Tc; fperm hm13Tc, ?_⟩
    have hfb : (if tOk = 0#64 ∧ lkSfTcErrToAdErr 0#32 = 0#32 then (13#32 : BitVec 32)
        else lkSfTcErrToAdErr 0#32) = 0#32 := by simp [ht0, lkSfTcErrToAdErr]
    dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0, hfb]
    refine ⟨oldErr, _, by fperm hm13Tc, fun m14 hm14 => ?_⟩
    refine sfCb_free_tc_twoZoneExt
      (F := cell (t := i32) outErr 0#32 ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
        cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
        cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
        lkExprMapHdrMem (st + 40#64) pMapBuf 4#64 1#64 ⋆
        lkExprMapBufFoot pMapBuf 4#64 esM' 96 ⋆ F)
      htc0 h120 hfit (AllocMap.insert_self _ _ _)
      (by rw [hEr]; exact fun q c hq mF hmF =>
        hExtFr 0#32 1#64 esM' hLen q c hq mF (by fperm hmF))
      (by fperm hm14) fun m15 hm15 => ?_
    rw [hEr] at hm15
    exact hOkQ su tOk capS capT esM' m15 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN
      hCsS hCsT hLen hHead (by fperm hm15)

/-- **Real Compiled `lk_sf_ad_is_prop` Execution on `pSort = Sort .zero` (`0` Mocks,
Arbitrary `ro, Ψ, Γalg`, including `Γalg := False`!)**: returns `0#32` (`false`, since
`Sort 0 : Sort 1` is NOT a `Prop`!) in EVERY branch (both normal `outErr = 0#32` and OOM
`outErr = 15#32`)! -/
theorem sfCb_exec_ad_is_prop_sort0 {ro Ψ Γalg}
    {rt st envP envVer ctx hooks mrd fuel pSort pIoBuf outErr : BitVec 64}
    {safety le pad oldErr : BitVec 32} {H : LkHeapMap} {ext : AllocMap} {oSort : LkHeapObj}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hrt0 : rt ≠ 0#64) (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64)
    (hout0 : outErr ≠ 0#64) (hI0 : pIoBuf ≠ 0#64)
    (hmrdPos : 0 < (if mrd = 0#64 then 4096#64 else mrd).toNat)
    (hfuelPos : 0 < (if fuel = 0#64 then 100000000#64 else fuel).toNat)
    (htcH : LkHeapTcWf 16 H) (hcs0 : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hRcBnd : ∀ q o, H q = some o → 0 < o.hdr.rc.toNat ∧ o.hdr.rc.toNat < 100)
    (hNoMData : ∀ q o, H q = some o → o.hdr.tag ≠ 10#8)
    (hpSort : H pSort = some oSort) (hpNs : isTaggedScalar pSort = false)
    (hpHdr : oSort.hdr.tag = 3#8 ∧ oSort.hdr.other = 1#8)
    (hpPay : oSort.pay = .ctor [1#64] (scalarToBytes i64 (LkExpr.sort .zero).data))
    (hLiveSort : LiveExprIn H pSort (.sort .zero))
    (hExtFr : ∀ (errW : BitVec 32) (len' : BitVec 64) (esI' : List LkExprMapEntryVal),
      esI'.length = 4 →
      LkExtFramed ext
        (cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 len' ⋆
         lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 0#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) m)
    (hOomQ : ∀ (H' : LkHeapMap) (errW : BitVec 32) m4,
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 0#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F) m4 →
      Q (0#32, ()) m4)
    (hDoneQ : ∀ (su tOk : BitVec 64) (capS capT : Nat) (esI' : List LkExprMapEntryVal)
        (errW : BitVec 32) m4,
      let oS : LkHeapObj :=
        ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
      let oT : LkHeapObj :=
        ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
      let H2 := (H.insert su oS).insert tOk oT
      let H5 := H2.incAtN pSort 1
      su ≠ 0#64 → isTaggedScalar su = false → su ≠ 1#64 → H su = none →
      tOk ≠ 0#64 → isTaggedScalar tOk = false → tOk ≠ su → H tOk = none →
      esI'.length = 4 →
      (esI'.headD LkExprMapEntryVal.empty).key = 0#64 ∨
        (esI'.headD LkExprMapEntryVal.empty).key = pSort →
      (LkTwoZoneExtInv rt H5 LkPersistMap.empty ext ⋆
       cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
       cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
       cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
       lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 1#64 ⋆
       lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F) m4 →
      Q (0#32, ()) m4) :
    sfCbFullEnv ro Ψ Γalg "lk_sf_ad_is_prop" [i64, i64, i32, i64, i64] [i32]
      (ctx, envP, safety, pSort, outErr, ()) m Q X := by
  apply (sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg).2.2.2.1
  dsimp only [lkSfAdIsPropSpec, lkCps]
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, _, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
  · rw [ite_eq_left rfl]; dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
    exact ⟨oldErr, _, by fperm hm1, fun m2 hm2 => hOomQ H 15#32 m2 (by fperm hm2)⟩
  · rw [ite_eq_right htc0]
    have hfit : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hEr := sfCb_erase_ins_eq ext (cap := cap) hExtN
    let mrd' := if mrd = 0#64 then 4096#64 else mrd
    let fuel' := if fuel = 0#64 then 100000000#64 else fuel
    let F1 : Mem 64 → Prop :=
      region (tc + 120#64) (cap - 120) ⋆ cell (t := i32) outErr oldErr ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F
    have hFrTcGen : ∀ (rd' : BitVec 64) (ec : BitVec 32) (len' : BitVec 64)
        (esI' : List LkExprMapEntryVal), esI'.length = 4 →
        LkExtFramed (ext.insert tc cap)
          (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 rd' mrd' (fuel' - 1#64)
             ec 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
           cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
           cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 len' ⋆
           lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F1) := by
      intro rd' ec len' esI' hlI q c hq mF hmF
      by_cases hqt : q = tc
      · subst q
        obtain ⟨m1a, m2a, rfl, _, h1a, _⟩ := sep_iff.mp (by
          unfold lkTypeCheckerMem at hmF; fperm hmF : (cell64 tc st ⋆ _) mF)
        rw [← h1a, union_eq, mem_union_iff]
        exact Or.inl ((mem_At_iff _ _ _).mpr ⟨0, by rw [Int.toBytes_length]; omega, by simp⟩)
      · simp only [AllocMap.insert, hqt, ↓reduceIte] at hq
        obtain ⟨m1a, m2a, rfl, _, h1a, _⟩ := sep_iff.mp (by
          dsimp only [F1] at hmF; fperm hmF :
          ((cell (t := i32) outErr oldErr ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
            cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
            cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
            lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 len' ⋆
            lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F) ⋆ _) mF)
        rw [union_eq, mem_union_iff]
        exact Or.inl (hExtFr oldErr len' esI' hlI q c hq m1a h1a)
    have hC := sfAssemblyCore_compiledCalleeEnv Ψ
    have hmemLkP : lk_tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemLnP : lean__tc_is_prop ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemLkI : lk_tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemLnI : lean__tc_infer ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemInf : lean__tc_infer_type_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistT
    have hmemEs : lean__tc_ensure_sort ∈ lkTcCoreRecFns := by dsimp only [lkTcCoreRecFns]; mlistT
    have hmemEsC : lean__tc_ensure_sort_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]; mlistT
    have hExTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
    have hExGet : Extern.mk "lk_ctor_get" [i64, i32] t1 ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
    have hExInc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
    have hExDec : Extern.mk "lk_dec" t2 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
    have hExNZ : Extern.mk "lk_level_normalizes_to_zero" t2 [i32] ∈ lkTcFullRecMod.externs := by
      dsimp only [lkTcFullRecMod, lkTcFullRecExterns]; mlistT
    have hUnwindErr : ∀ {onOk : BitVec 64 → Mem 64 → Prop} {errC : BitVec 32} {dn : BitVec 64}
        {H' H0 : LkHeapMap} {mE : Mem 64},
        errC ≠ 0#32 →
        (((dn = 0#64 ∨ isTaggedScalar dn = true) ∧ H' = H0) ∨
         (∃ oU, H0 dn = some oU ∧ H' = H0.incAtN dn 1 ∧
            0 < oU.hdr.rc.toNat ∧ oU.hdr.rc.toNat < 100)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty (ext.insert tc cap) ⋆
         (lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd' (fuel' - 1#64)
            errC 0#32 0#64 0#64 dn hooks 134217728#64 ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F1)) mE →
        mTcEnsureErr (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 2) tc errC
          (fun mE1 => mAdoptTcRes (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 3) rt tc 0#64
            (fun ec mE2 => mTcEnsureErr (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 4) tc ec
              (fun mE3 =>
                if (2#32 : BitVec 32) = 2#32 then
                  ∃ te R, (cell (t := i32) (tc + 72#64) te ⋆ R) mE3 ∧
                  let e0 := lkSfTcErrToAdErr te
                  sfWriteOptU32 outErr (if e0 = 0#32 then 13#32 else e0) mE3
                    (fun m3 => sfCbFreeTcSpec (tc, ()) m3 (fun () m4 => Q (0#32, ()) m4)
                      (fun _ _ _ _ => False))
                else
                  sfWriteOptU32 outErr 0#32 mE3
                    (fun m3 => sfCbFreeTcSpec (tc, ()) m3
                      (fun () m4 => Q (if (2#32 : BitVec 32) = 1#32 then 1#32 else 0#32, ()) m4)
                      (fun _ _ _ _ => False))) mE2)
            onOk mE1) mE := fun {_ errC _ _ _ _} hec hdn hmE => by
      dsimp only [mTcEnsureErr, mAdoptTcRes, mRd32]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      rw [ite_eq_right (fun h => hec h.1)]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      simp only [ne_eq, hec, not_false_eq_true, ↓reduceIte]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      rw [ite_eq_right (fun h => hec h.1)]
      refine ⟨errC, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmE; fperm hmE, ?_⟩
      let errW :=
        if lkSfTcErrToAdErr errC = 0#32 then (13#32 : BitVec 32) else lkSfTcErrToAdErr errC
      dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
      refine ⟨oldErr, _, by dsimp only [F1] at hmE; fperm hmE, fun mE4 hmE4 => ?_⟩
      refine sfCb_free_tc_with_dn
        (F := cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 0#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 (List.replicate 4 LkExprMapEntryVal.empty) 96 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF =>
          hExtFr errW 0#64 _ List.length_replicate q c hq mF (by fperm hmF))
        hdn (by fperm hmE4) fun m4 hm4 => ?_
      rw [hEr] at hm4; exact hOomQ _ errW m4 (by fperm hm4)
    dsimp only [sfAsmCallSpec]
    refine sfAssemblyFullEnv_of_fullRec Ψ Γalg (k := 5) (fn := lk_tc_is_prop)
      (lkTcFullRecMod_mem_core hmemLkP) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_is_prop) hmemLkP ?_
    dsimp only [lkTcCoreStepEnv, TypeChecker.EngineWpCore.lkTcIsPropSpec, cWrapExpB]
    refine ⟨st, _, by unfold lkTypeCheckerMem at hm1; fperm hm1, rt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 4) (Nat.le_refl 4) (lkTcFullRecMod_mem_core hmemLnP) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_is_prop) hmemLnP ?_
    dsimp only [lkTcCoreStepEnv, leanTcIsPropSpec]
    refine cCall_fullRec_fn (j := 3) (Nat.le_refl 3) (lkTcFullRecMod_mem_core hmemLkI) ?_
    refine lkTcFullRecEnv_core_intro (fn := lk_tc_infer) hmemLkI ?_
    dsimp only [lkTcCoreStepEnv, lkTcInferSpec, cWrapExpE]
    refine ⟨st, _, by unfold lkTypeCheckerMem at hm1; fperm hm1, rt, _, by fperm hm1, ?_⟩
    refine cCall_fullRec_fn (j := 2) (Nat.le_refl 2) (lkTcFullRecMod_mem_core hmemLnI) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_infer) hmemLnI ?_
    dsimp only [lkTcCoreStepEnv, leanTcInferSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemInf) ?_
    refine sfCb_infer_sort0_step1 (io := true) (entries := pIoBuf) (cap := 4#64)
      (es := List.replicate 4 LkExprMapEntryVal.empty) (allocCap := 96) (F := F1)
      hrt0 henv hmrdPos hfuelPos (fun h => by cases h) htcH hcs0 hRcBnd hpSort hpNs hpHdr hpPay
      hLiveSort (fun _ _ => ⟨by simp, by decide⟩)
      (fun e he => by simp [LkExprMapEntryVal.empty] at he; subst he; rfl)
      (by rw [ite_eq_left rfl]; exact hFrTcGen 1#64 0#32 0#64 _ List.length_replicate)
      (by rw [ite_eq_left rfl]; dsimp only [F1, mrd', fuel']; fperm hm1)
      (fun errC dn H' mE hec hdn hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]; exact hUnwindErr hec hdn hmE)
      (fun mE hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        exact hUnwindErr (by decide) (Or.inl ⟨Or.inl rfl, rfl⟩) hmE)
      (fun su tOk capS capT m7 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN hCsS hCsT hm7Ext => ?_)
    refine sfCb_sort0_map_insert4 (io := true) hI0 htcH hNoMData hcs0 hpSort hLiveSort
      hsu0 hsuNs hHsuN htNeSu hHtN hCsS hCsT
      (by rw [ite_eq_left rfl]; exact hFrTcGen 1#64 15#32 0#64 _ List.length_replicate)
      hm7Ext
      (fun H' mE _ hmE => by
        rw [ite_eq_left rfl] at hmE; simp only [↓reduceIte]
        exact hUnwindErr (by decide) (Or.inl ⟨Or.inl rfl, rfl⟩) hmE)
      (fun esI' m12 _ hLen hHead hm12 => ?_)
    rw [ite_eq_left rfl] at hm12
    simp only [Bool.true_eq_false, ↓reduceIte]
    refine cCall_fullRec_ext hExDec (sfCb_has_dec_one Ψ Γalg ?_)
    dsimp only [mAdoptTcRes, mRd32]
    refine ⟨0#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hm12; fperm hm12, ?_⟩
    rw [ite_eq_right (fun h => h rfl), ite_eq_right ht0]
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
    let H2 := (H.insert su oS).insert tOk oT
    let H3 := (H2.incAtN pSort 1).incAtN tOk 1
    have htNeSort : tOk ≠ pSort := fun h => by rw [h, hpSort] at hHtN; cases hHtN
    have hsuNeSort : su ≠ pSort := fun h => by rw [h, hpSort] at hHsuN; cases hHsuN
    have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
    have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
    have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
        M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
      unfold LkHeapMap.incAtN; rw [h]
    have hH2sort : H2 pSort = some oSort := by
      simp [H2, LkHeapMap.insert, Ne.symm hsuNeSort, Ne.symm htNeSort, hpSort]
    have hH2p_t : (H2.incAtN pSort 1) tOk = some oT := by
      rw [hIncEq H2 pSort oSort hH2sort]; simp [LkHeapMap.insert, htNeSort, hH2t]
    have hH3t : H3 tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
      dsimp only [H3]; rw [hIncEq _ tOk oT hH2p_t]; simp [LkHeapMap.insert]
    have hOT_hdr : oT.hdr = lkMkCtorHdr 3 1 8 := rfl
    refine cCall_fullRec_fn (j := 2) (by decide) (lkTcFullRecMod_mem_core hmemEs) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort) hmemEs ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_core hmemEsC) ?_
    refine lkTcFullRecEnv_core_intro (fn := lean__tc_ensure_sort_core) hmemEsC ?_
    dsimp only [lkTcCoreStepEnv, leanTcEnsureSortCoreSpec, cTag, cInc]
    obtain ⟨Rt12, hRt12⟩ := sfCb_twoZoneExt_extract_obj hH3t hm12
    unfold LkHeapObj.atPtr at hRt12
    refine cCall_fullRec_ext hExTag ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.tag_has
    dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [htNs]; decide)]
    refine ⟨lkIncRcN oT.hdr 1, _, by fperm hRt12, ?_⟩
    have hTag3 : (lkIncRcN oT.hdr 1).tag.setWidth 32 = 3#32 := by rw [hOT_hdr]; decide
    rw [hTag3, ite_eq_left rfl]
    refine cCall_fullRec_ext hExInc ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.inc_has
    refine lkTwoZoneExt_inc_step hm12 (Or.inr (Or.inr ⟨_, hH3t⟩)) fun m13 hm13 => ?_
    simp only [Bool.true_eq_false, ↓reduceIte]
    dsimp only [cGet]
    have hH4t : (H3.incAtN tOk 1) tOk = some { oT with hdr := lkIncRcN (lkIncRcN oT.hdr 1) 1 } := by
      rw [hIncEq H3 tOk _ hH3t]; simp [LkHeapMap.insert]
    have hH4su : (H3.incAtN tOk 1) su = some oS := by
      rw [hIncEq H3 tOk _ hH3t]; simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
      dsimp only [H3]; rw [hIncEq _ tOk oT hH2p_t]
      simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
      rw [hIncEq H2 pSort oSort hH2sort]; simp only [LkHeapMap.insert, hsuNeSort, ↓reduceIte, hH2su]
    obtain ⟨Rt13, hRt13⟩ := sfCb_twoZoneExt_extract_obj hH4t hm13
    unfold LkHeapObj.atPtr LkObjPayload.atPtr at hRt13
    simp only [oT, array64_cons, array64_nil, sep_emp] at hRt13
    refine cCall_fullRec_ext hExGet ?_
    apply sfAssemblyCore_lift_ext hC.hLower.hCtorGet
    dsimp only [lkCtorGetSpec]
    refine ⟨su, _, by rw [show tOk + 8#64 + ((0#32 : BitVec 32).setWidth 64 <<< 3) =
      tOk + 8#64 by simp]; fperm hRt13, ?_⟩
    refine cCall_fullRec_ext hExNZ ?_
    apply sfAssemblyCore_lift_ext hC.hRtCore.normZero_has
    dsimp only [lkLevelNormalizesToZeroSpec, lkLevelIsAlwaysZeroSpec]
    let H4 := H3.incAtN tOk 1
    let Tail13 : Mem 64 → Prop :=
      lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd' (fuel' - 1#64)
        0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
      lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 1#64 ⋆
      lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F1
    rcases sep_pure_l.mp
      (hm13 : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext.insert tc cap) ⋆ Tail13) m13)
      with ⟨hDisjP4, hm13Core⟩
    obtain ⟨w4, hmW4⟩ := lkZoneCore_unpack (by fperm hm13Core :
      (LkZoneCoreInv rt H4 [] LkHeapMap.empty 0 (ext.insert tc cap) 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ Tail13)) m13)
    obtain ⟨mMH4, mR4, hu4, hd4, hmMH4, hmR4⟩ := sep_iff.mp (by
      dsimp only [LkZoneCoreData.mem] at hmW4; fperm hmW4 :
      (MultiHeapInv rt w4.regs w4.live ⋆
       (lkRtMetaMem rt w4.rm ⋆ lkHeapObjsMem H4 w4.addrs ⋆
        lkDelStackMem w4.rm [] w4.dsRest w4.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
        LkPersistMem LkPersistMap.empty ⋆ Tail13)) m13)
    have hSuMem : lkLevelMemAt (fun _ _ => False) mR4 (.succ .zero) su := by
      have hmemSu : su ∈ w4.addrs := (w4.domH su).mp ⟨oS, hH4su⟩
      have hExSu : ∀ (as : List (BitVec 64)) (mO : Mem 64), su ∈ as → lkHeapObjsMem H4 as mO →
          ∃ R, (oS.atPtr su ⋆ R) mO := by
        intro as; induction as with
        | nil => intro _ h; cases h
        | cons a rest ih =>
          intro mO hmA hO; dsimp only [lkHeapObjsMem] at hO
          rcases List.mem_cons.mp hmA with rfl | hrest
          · rw [show H4 su = some oS from hH4su] at hO; exact ⟨_, hO⟩
          · obtain ⟨m1a, m2a, hua, hda, _, h2a⟩ := sep_iff.mp hO
            obtain ⟨Ra, hRa⟩ := ih m2a hrest h2a
            have h0 : (Eq m1a ⋆ (oS.atPtr su ⋆ Ra)) mO := sep_iff.mpr ⟨m1a, m2a, hua, hda, rfl, hRa⟩
            exact ⟨Eq m1a ⋆ Ra, by fperm h0⟩
      obtain ⟨mO, mF, huO, hdO, hO, _⟩ :=
        sep_iff.mp (by fperm hmR4 : (lkHeapObjsMem H4 w4.addrs ⋆ _) mR4)
      obtain ⟨R1, hR1⟩ := hExSu w4.addrs mO hmemSu hO
      have h1 : (oS.atPtr su ⋆ (R1 ⋆ Eq mF)) mR4 := by
        have h0 : ((oS.atPtr su ⋆ R1) ⋆ Eq mF) mR4 := sep_iff.mpr ⟨mO, mF, huO, hdO, hR1, rfl⟩
        fperm h0
      unfold LkHeapObj.atPtr LkObjPayload.atPtr at h1
      simp only [oS, array64_cons, array64_nil, sep_emp, List.length_cons, List.length_nil] at h1
      have h16 : su + BitVec.ofNat 64 (8 + (0 + 1) * 8) = su + 16#64 := rfl
      rw [h16] at h1
      change (LeanObjHdr.bytesRep.atPtr su (lkMkCtorHdr 1 1 8) ⋆
        (cell64 (su + 8#64) 1#64 ⋆ cell64 (su + 16#64) (LkLevel.succ .zero).data ⋆ _) ⋆ _) mR4 at h1
      exact ⟨hsuNs, lkMkCtorHdr 1 1 8, 1#64, _, by decide, by decide, by fperm h1, rfl⟩
    refine ⟨fun _ _ => False, .succ .zero, w4.regs, w4.live, mR4,
      sep_iff.mpr ⟨mMH4, mR4, hu4, hd4, hmMH4, rfl⟩, hSuMem, fun z regs' m14 _ hm14 hz => ?_⟩
    have hm14Tc : (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext.insert tc cap) ⋆ Tail13) m14 := by
      have h1 := sep_mono (fun _ hx => hx ▸ hmR4) (by fperm hm14 : (Eq mR4 ⋆ _) m14)
      have hCore : (LkZoneCoreInv rt H4 [] LkHeapMap.empty 0 (ext.insert tc cap) 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆ Tail13)) m14 :=
        lkZoneCore_pack { w4 with regs := regs' } (by dsimp only [LkZoneCoreData.mem]; fperm h1)
      exact sep_pure_l.mpr ⟨hDisjP4, by fperm hCore⟩
    have hrc21 : lkDecRc1 (lkIncRcN (lkIncRcN oT.hdr 1) 1) = lkIncRcN oT.hdr 1 := by
      rw [hOT_hdr]; decide
    have hrc10 : lkDecRc1 (lkIncRcN oT.hdr 1) = oT.hdr := by rw [hOT_hdr]; decide
    have hDec1 : H4.decSharedAt tOk = H3 := by
      funext q; unfold LkHeapMap.decSharedAt; rw [show H4 tOk = _ from hH4t]
      by_cases hqt : q = tOk
      · subst q; rw [hH3t]; simp only [LkHeapMap.insert, ↓reduceIte, hrc21]
      · simp only [LkHeapMap.insert, hqt, ↓reduceIte]; dsimp only [H4]
        rw [hIncEq H3 tOk _ hH3t]; simp only [LkHeapMap.insert, hqt, ↓reduceIte]
    have hDec2Eq : (H4.decSharedAt tOk).decSharedAt tOk = H2.incAtN pSort 1 := by
      rw [hDec1]; funext q; unfold LkHeapMap.decSharedAt; rw [hH3t]
      by_cases hqt : q = tOk
      · subst q; rw [hH2p_t]; simp only [LkHeapMap.insert, ↓reduceIte, hrc10]
      · simp only [LkHeapMap.insert, hqt, ↓reduceIte]; dsimp only [H3]
        rw [hIncEq _ tOk oT hH2p_t]; simp only [LkHeapMap.insert, hqt, ↓reduceIte]
    have hDrop2 : ∀ (ec : BitVec 32) {mA : Mem 64} {kA : Mem 64 → Prop},
        (LkTwoZoneExtInv rt H4 LkPersistMap.empty (ext.insert tc cap) ⋆
         lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd' (fuel' - 1#64)
           ec 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 1#64 ⋆
         lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F1) mA →
        (∀ mC, (LkTwoZoneExtInv rt (H2.incAtN pSort 1) LkPersistMap.empty (ext.insert tc cap) ⋆
           lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd' (fuel' - 1#64)
             ec 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
           cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
           cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
           lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 1#64 ⋆
           lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F1) mC → kA mC) →
        cDec (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 3) rt tOk
          (cDec (lkTcFullStepPrev (sfAssemblyExtEnv Ψ Γalg) 3) rt tOk kA) mA :=
      fun ec {_ _} hmA hkA => by
        dsimp only [cDec]
        refine cCall_fullRec_ext hExDec ?_
        apply sfAssemblyCore_lift_ext hC.hDecExt
        refine lkTwoZoneExt_dec_nonfree_step (hFrTcGen 0#64 ec 1#64 esI' hLen) (by fperm hmA)
          (Or.inr (Or.inr ⟨_, hH4t, by dsimp only; rw [hOT_hdr]; decide⟩)) fun mB hmB => ?_
        refine cCall_fullRec_ext hExDec ?_
        apply sfAssemblyCore_lift_ext hC.hDecExt
        have hB3 : (H4.decSharedAt tOk) tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
          rw [hDec1]; exact hH3t
        refine lkTwoZoneExt_dec_nonfree_step (hFrTcGen 0#64 ec 1#64 esI' hLen) (by fperm hmB)
          (Or.inr (Or.inr ⟨_, hB3, by dsimp only; rw [hOT_hdr]; decide⟩)) fun mC hmC => ?_
        rw [hDec2Eq] at hmC; exact hkA mC (by fperm hmC)
    have hFinish : ∀ (ec errW : BitVec 32) {mC : Mem 64},
        (LkTwoZoneExtInv rt (H2.incAtN pSort 1) LkPersistMap.empty (ext.insert tc cap) ⋆
         lkTypeCheckerMem tc st 1#64 0#64 0#64 safety 0#32 0#64 0#64 mrd' (fuel' - 1#64)
           ec 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
         cell64 st rt ⋆ cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
         cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
         lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 1#64 ⋆
         lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F1) mC →
        sfWriteOptU32 outErr errW mC
          (fun m3 => sfCbFreeTcSpec (tc, ()) m3 (fun () m4 => Q (0#32, ()) m4)
            (fun _ _ _ _ => False)) := fun ec errW {_} hmC => by
      dsimp only [sfWriteOptU32]; rw [ite_eq_right hout0]
      refine ⟨oldErr, _, by dsimp only [F1] at hmC; fperm hmC, fun mD hmD => ?_⟩
      refine sfCb_free_tc_twoZoneExt
        (F := cell (t := i32) outErr errW ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 (st + 8#64) 0#64 ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆
          lkExprMapHdrMem (st + 64#64) pIoBuf 4#64 1#64 ⋆
          lkExprMapBufFoot pIoBuf 4#64 esI' 96 ⋆ F)
        htc0 h120 hfit (AllocMap.insert_self _ _ _)
        (by rw [hEr]; exact fun q c hq mF hmF =>
          hExtFr errW 1#64 esI' hLen q c hq mF (by fperm hmF))
        (by fperm hmD) fun m4 hm4 => ?_
      rw [hEr] at hm4
      exact hDoneQ su tOk capS capT esI' errW m4 hsu0 hsuNs hsuNe1 hHsuN ht0 htNs htNeSu hHtN
        hLen hHead (by fperm hm4)
    have hazF : (LkLevel.succ .zero).isAlwaysZero = false := rfl
    rw [hazF, ite_eq_right (by decide : (false : Bool) ≠ true)] at hz
    rcases hz with rfl | rfl
    · rw [ite_eq_right (by decide : (0#32 : BitVec 32) ≠ 2#32)]
      refine hDrop2 0#32 (by dsimp only [Tail13] at hm14Tc; fperm hm14Tc) fun mC hmC => ?_
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
        show (0#32 : BitVec 32) ≠ 2#32 by decide, show (0#32 : BitVec 32) ≠ 1#32 by decide]
      exact hFinish 0#32 0#32 hmC
    · rw [ite_eq_left rfl]
      refine sfCb_tc_set_err_oom
        (by dsimp only [Tail13] at hm14Tc; unfold lkTypeCheckerMem at hm14Tc; fperm hm14Tc)
        fun m14e hm14e => ?_
      refine hDrop2 15#32 (by unfold lkTypeCheckerMem; fperm hm14e) fun mC hmC => ?_
      dsimp only [mTcEnsureErr, mRd32]
      refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmC; fperm hmC, ?_⟩
      rw [ite_eq_right (by decide)]
      refine ⟨15#32, _, by unfold lkTypeCheckerMem lkKernelDiagMem at hmC; fperm hmC, ?_⟩
      have h15 : (if lkSfTcErrToAdErr 15#32 = 0#32 then (13#32 : BitVec 32)
          else lkSfTcErrToAdErr 15#32) = 15#32 := by decide
      rw [h15]; exact hFinish 15#32 15#32 hmC

private theorem sfCb_heapReach_one_eq {H : LkHeapMap} {x : BitVec 64}
    (hx : HeapReach H (fun p => p = 1#64) x) : x = 1#64 := by
  induction hx with
  | root h => exact h
  | @step _ _ _ he ih =>
    subst ih; rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
      exact absurd hns (by decide)

private theorem sfCb_not_reach_from_sort0 {pSort q : BitVec 64} {H : LkHeapMap}
    {sc : List UInt8} (hSortPay : ∀ o, H pSort = some o → o.pay = .ctor [1#64] sc)
    (hqS : q ≠ pSort) (hq1 : q ≠ 1#64) {R : BitVec 64 → Prop}
    (hR : ∀ p, R p → p = pSort ∨ p = 1#64) : ¬ HeapReach H R q := by
  intro hr
  have hSub : ∀ x, HeapReach H R x → x = pSort ∨ x = 1#64 := fun x hx => by
    induction hx with
    | root h => exact hR _ h
    | @step _ _ _ he ih =>
      rcases ih with rfl | rfl
      · rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨_, ⟨_, _, ⟨o, _, ho, _, hp⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
        · rw [hSortPay o ho] at hp; injection hp with h1 _
          rw [← h1] at hm; exact Or.inr (List.mem_singleton.mp hm)
        · cases hp
        · rw [hSortPay o ho] at hp; cases hp
        · cases hp
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
  rcases hSub q hr with h | h
  · exact hqS h
  · exact hq1 h

private theorem sfCb_not_reach_sort0_from_sort1 {pSort su tOk : BitVec 64} {H : LkHeapMap}
    (hT : ∀ o, H tOk = some o →
      o.pay = .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data))
    (hS : ∀ o, H su = some o →
      o.pay = .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data))
    (htNeS : tOk ≠ pSort) (hsuNeS : su ≠ pSort) (hpNe1 : pSort ≠ 1#64) :
    ¬ HeapReach H (fun p => p = tOk) pSort := by
  intro hr
  have hSub : ∀ x, HeapReach H (fun p => p = tOk) x → x = tOk ∨ x = su ∨ x = 1#64 := fun x hx => by
    induction hx with
    | root h => exact Or.inl h
    | @step _ _ _ he ih =>
      rcases ih with rfl | rfl | rfl
      · rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨_, ⟨_, _, ⟨o, _, ho, _, hp⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
        · rw [hT o ho] at hp; injection hp with h1 _; rw [← h1] at hm
          exact Or.inr (Or.inl (List.mem_singleton.mp hm))
        · cases hp
        · rw [hT o ho] at hp; cases hp
        · cases hp
      · rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hp⟩ | ⟨_, hp, _⟩⟩, hm⟩ |
            ⟨_, ⟨_, _, ⟨o, _, ho, _, hp⟩ | ⟨_, _, _, hp, _⟩⟩, _⟩
        · rw [hS o ho] at hp; injection hp with h1 _; rw [← h1] at hm
          exact Or.inr (Or.inr (List.mem_singleton.mp hm))
        · cases hp
        · rw [hS o ho] at hp; cases hp
        · cases hp
      · rcases he with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
  rcases hSub pSort hr with h | h | h
  · exact htNeS h.symm
  · exact hsuNeS h.symm
  · exact hpNe1 h

private theorem sfCb_decAt_wf_nd {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (ho : H p = some o) (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) :
    LkHeapWf (H.insert p { o with hdr := lkDecRc1 o.hdr }) ∧
    LkHeapNoDanglingH (H.insert p { o with hdr := lkDecRc1 o.hdr }) := by
  refine ⟨fun q oq hq => ?_, fun q oq hq c hc => ?_⟩
  · by_cases hqp : q = p
    · subst q; exact hwf p o ho
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q oq hq
  · have hEx : c = 0#64 ∨ isTaggedScalar c = true ∨ ∃ oc, H c = some oc := by
      by_cases hqp : q = p
      · subst q; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact hnd p o ho c hc
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hnd q oq hq c hc
    rcases hEx with rfl | hsc | ⟨oc, hoc⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · by_cases hcp : c = p
      · subst c
        exact Or.inr (Or.inr ⟨{ o with hdr := lkDecRc1 o.hdr }, by simp [LkHeapMap.insert]⟩)
      · exact Or.inr (Or.inr ⟨oc, by simp [LkHeapMap.insert, hcp, hoc]⟩)

/-- Fresh-ownership proof (`FreshOwnedH`) for the newly allocated `Sort 1` return handle `tOk`
produced by real compiled `lk_tc_check` on `Sort 0` (cached with `rc := 2` in `mInfer`). -/
public theorem sfCb_freshOwned_sort1 {pSort su tOk : BitVec 64} {capS capT : Nat}
    {H : LkHeapMap} {oSort : LkHeapObj} {scS : List UInt8}
    (hH_pSort : H pSort = some oSort) (hPayS : oSort.pay = .ctor [1#64] scS)
    (hE0 : pSort ≠ 0#64) (hEns : isTaggedScalar pSort = false)
    (hHsuN : H su = none) (hHtN : H tOk = none) (htNeSu : tOk ≠ su)
    (hsuNs : isTaggedScalar su = false) (htNs : isTaggedScalar tOk = false) :
    let oS : LkHeapObj :=
      ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
    let oT : LkHeapObj :=
      ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
    let H3 := (((H.insert su oS).insert tOk oT).incAtN pSort 1).incAtN tOk 1
    FreshOwnedH H H3 (fun p => p = pSort ∨ p = 1#64) tOk := by
  let oS : LkHeapObj :=
    ⟨lkMkCtorHdr 1 1 8, capS, .ctor [1#64] (scalarToBytes i64 (LkLevel.succ .zero).data)⟩
  let oT : LkHeapObj :=
    ⟨lkMkCtorHdr 3 1 8, capT, .ctor [su] (scalarToBytes i64 (LkExpr.sort (.succ .zero)).data)⟩
  let H2 := (H.insert su oS).insert tOk oT
  let H_pre := H2.incAtN pSort 1
  let H3 := H_pre.incAtN tOk 1
  have hsuNeS : su ≠ pSort := fun h => by rw [h, hH_pSort] at hHsuN; cases hHsuN
  have htNeS : tOk ≠ pSort := fun h => by rw [h, hH_pSort] at hHtN; cases hHtN
  have hpNe1 : pSort ≠ 1#64 := fun h => by rw [h] at hEns; exact absurd hEns (by decide)
  have hsuNe1 : su ≠ 1#64 := fun h => by rw [h] at hsuNs; exact absurd hsuNs (by decide)
  have htNe1 : tOk ≠ 1#64 := fun h => by rw [h] at htNs; exact absurd htNs (by decide)
  have hH2t : H2 tOk = some oT := by simp [H2, LkHeapMap.insert]
  have hH2su : H2 su = some oS := by simp [H2, LkHeapMap.insert, Ne.symm htNeSu]
  have hH2s : H2 pSort = some oSort := by
    simp [H2, LkHeapMap.insert, Ne.symm hsuNeS, Ne.symm htNeS, hH_pSort]
  have hIncEq : ∀ (M : LkHeapMap) (p : BitVec 64) (o : LkHeapObj), M p = some o →
      M.incAtN p 1 = M.insert p { o with hdr := lkIncRcN o.hdr 1 } := fun M p o h => by
    unfold LkHeapMap.incAtN; rw [h]
  have hPreT : H_pre tOk = some oT := by
    dsimp only [H_pre]; rw [hIncEq H2 pSort oSort hH2s]; simp [LkHeapMap.insert, htNeS, hH2t]
  have hH3t : H3 tOk = some { oT with hdr := lkIncRcN oT.hdr 1 } := by
    dsimp only [H3]; rw [hIncEq H_pre tOk oT hPreT]; simp [LkHeapMap.insert]
  have hH3su : H3 su = some oS := by
    dsimp only [H3]; rw [hIncEq H_pre tOk oT hPreT]
    simp only [LkHeapMap.insert, Ne.symm htNeSu, ↓reduceIte]
    dsimp only [H_pre]; rw [hIncEq H2 pSort oSort hH2s]
    simp only [LkHeapMap.insert, hsuNeS, ↓reduceIte, hH2su]
  have hExtPre : LkHeapExt H H_pre :=
    (lkHeapExt_of_alloc hHsuN).trans
      ((lkHeapExt_of_alloc (by simp [LkHeapMap.insert, htNeSu, hHtN])).trans
        (lkHeapExt_of_incAtN H2 pSort))
  have hExt1 : LkHeapExt H H3 := hExtPre.trans (lkHeapExt_of_incAtN H_pre tOk)
  have hgtT : lkRcGt 1 (lkIncRcN oT.hdr 1).rc := by simp [oT, lkMkCtorHdr, lkIncRcN, lkRcGt]
  refine ⟨borrowStepH_of_heapExt hExt1, Or.inr (Or.inr (Or.inl ⟨_, hH3t, hgtT⟩)), ?_⟩
  intro S0 hs1 hs2 _ _ hhsS hhs
  have hDecExt : ∀ {Hc Hc_dec H0 H' : LkHeapMap} {oT' o0 o' : LkHeapObj},
      (∀ p, p ≠ tOk → Hc_dec p = Hc p) →
      Hc tOk = some oT' → lkRcGt 1 oT'.hdr.rc →
      Hc_dec tOk = some { oT' with hdr := lkDecRc1 oT'.hdr } →
      LkHeapExt Hc H0 → H0 tOk = some o0 →
      (∀ p op, p ≠ tOk → H0 p = some op → H' p = some op) →
      H' tOk = some o' → o'.pay = o0.pay → o'.hdr = lkDecRc1 o0.hdr →
      LkHeapExt Hc_dec H' := by
    intro Hc Hc_dec H0 H' oT' o0 o' hEq hTc hgtC hTcD hext0 ho0 hOth ho' hpay' hhdr'
    obtain ⟨o0', ho0', hp0, ht0, hoth0, hcs0⟩ := hext0.1 tOk oT' trivial hTc
    rw [ho0] at ho0'; injection ho0' with e; subst e
    have hDF : ∀ h : LeanObjHdr, (lkDecRc1 h).tag = h.tag ∧ (lkDecRc1 h).other = h.other ∧
        (lkDecRc1 h).csSz = h.csSz := fun h => by
      unfold lkDecRc1; split; · exact ⟨rfl, rfl, rfl⟩
      split <;> exact ⟨rfl, rfl, rfl⟩
    refine ⟨fun p op _ hp => ?_, fun p op op' n hp hp' hrc => ?_⟩
    · by_cases hpt : p = tOk
      · subst p; rw [hTcD] at hp; injection hp with hp; subst hp
        exact ⟨o', ho', hpay'.trans hp0, by rw [hhdr', (hDF _).1, ht0, (hDF _).1],
          by rw [hhdr', (hDF _).2.1, hoth0, (hDF _).2.1],
          by rw [hhdr', (hDF _).2.2, hcs0, (hDF _).2.2]⟩
      · rw [hEq p hpt] at hp
        obtain ⟨op0, hop0, rest⟩ := hext0.1 p op trivial hp
        exact ⟨op0, hOth p op0 hpt hop0, rest⟩
    · by_cases hpt : p = tOk
      · subst p; rw [hTcD] at hp; injection hp with hp; subst hp
        rw [ho'] at hp'; injection hp' with hp'; subst hp'; rw [hhdr']
        exact lkRcGt_of_decRc1 (hext0.2 tOk oT' o0 (n + 1) hTc ho0 (lkRcGt_of_decRc1_inv hgtC hrc))
      · rw [hEq p hpt] at hp
        obtain ⟨op0, hop0, _⟩ := hext0.1 p op trivial hp
        have hEq' := hOth p op0 hpt hop0
        rw [hEq'] at hp'; injection hp' with hp'; subst hp'; exact hext0.2 p op op0 n hp hop0 hrc
  have hGo : ∀ (xs : List (BitVec 64)) (Hc Hc_dec : LkHeapMap),
      (∀ x ∈ xs ++ hs2, x = pSort ∨ x = 1#64) →
      (∀ x ∈ xs ++ hs2, LkLiveObjAtH Hc_dec x) →
      (∀ p, p ≠ tOk → Hc_dec p = Hc p) →
      (∃ oT', Hc tOk = some oT' ∧ oT'.pay = oT.pay ∧ lkRcGt 1 oT'.hdr.rc ∧
        Hc_dec tOk = some { oT' with hdr := lkDecRc1 oT'.hdr }) →
      (∃ oS', Hc su = some oS' ∧ oS'.pay = oS.pay) →
      (pSort ∈ xs ++ hs2 → ∃ o, Hc pSort = some o ∧ o.pay = .ctor [1#64] scS) →
      LkHandlesSafe Hc_dec S0 (xs ++ hs2) →
      LkHandlesSafe Hc S0 (xs ++ tOk :: hs2) := by
    intro xs; induction xs with
    | nil =>
      intro Hc Hc_dec _ _ hEq ⟨oT', hTc, _, hgtC, hTcD⟩ _ _ hSafeDec H0 _ _ hext0
      obtain ⟨o0, ho0, _, _, _, _⟩ := hext0.1 tOk oT' trivial hTc
      have hgt0 : lkRcGt 1 o0.hdr.rc := hext0.2 tOk oT' o0 1 hTc ho0 hgtC
      refine ⟨Or.inr (Or.inr (Or.inl ⟨o0, ho0, hgt0⟩)), fun H' _ _ hst => ?_⟩
      obtain ⟨hOth, o', ho', hhdr'⟩ := hst.2.2.2.1 o0 ho0 hgt0
      exact lkHandlesSafe_mono_ext
        (hDecExt hEq hTc hgtC hTcD hext0 ho0 hOth ho' (hst.2.1 tOk o0 o' ho0 ho') hhdr') hSafeDec
    | cons a rest ih =>
      intro Hc Hc_dec hxs hLiveXs hEq ⟨oT', hTc, hTpay, hgtC, hTcD⟩ ⟨oS', hSu, hSpay⟩
        hSortPay hSafeDec H0 hwf0 hnd0 hext0
      have haS : a = pSort ∨ a = 1#64 := hxs a List.mem_cons_self
      have hRestS : ∀ x ∈ rest ++ hs2, x = pSort ∨ x = 1#64 :=
        fun x hx => hxs x (List.mem_cons_of_mem a hx)
      obtain ⟨o0, ho0, hpay0, _, _, _⟩ := hext0.1 tOk oT' trivial hTc
      obtain ⟨oS0, hoS0, hpayS0, _, _, _⟩ := hext0.1 su oS' trivial hSu
      have hgt0 : lkRcGt 1 o0.hdr.rc := hext0.2 tOk oT' o0 1 hTc ho0 hgtC
      let H0_dec := H0.insert tOk { o0 with hdr := lkDecRc1 o0.hdr }
      have hExtDec0 : LkHeapExt Hc_dec H0_dec :=
        hDecExt (o' := { o0 with hdr := lkDecRc1 o0.hdr }) hEq hTc hgtC hTcD hext0 ho0
          (fun p _ hp h0 => by simp [H0_dec, LkHeapMap.insert, hp, h0])
          (by simp [H0_dec, LkHeapMap.insert]) rfl rfl
      obtain ⟨hwf0D, hnd0D⟩ := sfCb_decAt_wf_nd ho0 hwf0 hnd0
      obtain ⟨hDropA, hRestA⟩ := hSafeDec H0_dec hwf0D hnd0D hExtDec0
      have hNoR : ∀ (q : BitVec 64), q ≠ pSort → q ≠ 1#64 → ¬ HeapReach H0 (fun p => p = a) q := by
        intro q hqS hq1
        rcases haS with ha | ha
        · subst a
          obtain ⟨oc, hcs, hcpay⟩ := hSortPay List.mem_cons_self
          obtain ⟨o0s, ho0s, hp0s, _⟩ := hext0.1 pSort oc trivial hcs
          exact sfCb_not_reach_from_sort0
            (fun o ho => by rw [ho0s] at ho; injection ho with e; subst e; exact hp0s.trans hcpay)
            hqS hq1 (fun _ h => Or.inl h)
        · subst a; exact fun hr => hq1 (sfCb_heapReach_one_eq hr)
      have hDropBig : LkDecDropSafe H0
          (HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ tOk :: hs2, p = x)) a := by
        rcases haS with ha | ha
        · subst a
          obtain ⟨oc, hcs, hcpay⟩ := hSortPay List.mem_cons_self
          obtain ⟨o0s, ho0s, hp0s, _⟩ := hext0.1 pSort oc trivial hcs
          have hp0Pay : o0s.pay = .ctor [1#64] scS := hp0s.trans hcpay
          have h0Ds : H0_dec pSort = some o0s := by
            simp [H0_dec, LkHeapMap.insert, htNeS.symm, ho0s]
          rcases hDropA with h0 | hsc | ⟨od, hod, hgt⟩ | ⟨eo, steps, hEo, hLast, hWork⟩
          · exact Or.inl h0
          · exact Or.inr (Or.inl hsc)
          · rw [h0Ds] at hod; injection hod with e; subst e
            exact Or.inr (Or.inr (Or.inl ⟨o0s, ho0s, hgt⟩))
          · rw [h0Ds] at hEo; injection hEo with e; subst e
            have hNotSmall :
                ¬ HeapReach H0_dec (fun p => S0 p ∨ ∃ x ∈ rest ++ hs2, p = x) pSort := by
              intro hIn
              have hCh : o0s.pay.children = [1#64] := by rw [hp0Pay]; rfl
              have hStEr : LkDecStep
                  (HeapReach H0_dec (fun p => S0 p ∨ ∃ x ∈ rest ++ hs2, p = x))
                  pSort H0_dec (H0_dec.erase pSort) := by
                cases steps <;>
                  (unfold LkWorklistDropOomSafe LkDecChildrenOomPost at hWork; rw [hCh] at hWork
                   simp only [LkDecChildrenOomPost] at hWork)
                · exact hWork.2.2
                · rcases hWork with h1 | ⟨_, _, _, hnil, _⟩
                  · exact h1.2.2
                  · exact False.elim
                      (List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _) hnil.symm)
              obtain ⟨o', ho', _⟩ := hStEr.1 pSort o0s hIn h0Ds
              simp [LkHeapMap.erase] at ho'
            have hNotBig :
                ¬ HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ tOk :: hs2, p = x) pSort := by
              intro hBig
              have hSplit : ∀ q, HeapReach H0 (fun u => S0 u ∨ ∃ x ∈ rest ++ tOk :: hs2, u = x) q →
                  HeapReach H0 (fun u => S0 u ∨ ∃ x ∈ rest ++ hs2, u = x) q ∨
                  HeapReach H0 (fun u => u = tOk) q := fun q hB => by
                induction hB with
                | root hr =>
                  rcases hr with hS | ⟨x, hx, hxq⟩
                  · exact Or.inl (TwoZoneReach.root (Or.inl hS))
                  · simp only [List.mem_append, List.mem_cons] at hx
                    rcases hx with hr1 | hxEq | hr2
                    · exact Or.inl (TwoZoneReach.root (Or.inr ⟨x, List.mem_append_left _ hr1, hxq⟩))
                    · exact Or.inr (TwoZoneReach.root (hxq.trans hxEq))
                    · exact Or.inl (TwoZoneReach.root
                        (Or.inr ⟨x, List.mem_append_right _ hr2, hxq⟩))
                | step _ he ihR =>
                  exact ihR.imp (fun h => TwoZoneReach.step h he) (fun h => TwoZoneReach.step h he)
              rcases hSplit pSort hBig with h1 | h2
              · exact hNotSmall ((heapReach_eq_of_decAt ho0 _ pSort).mpr h1)
              · exact sfCb_not_reach_sort0_from_sort1
                  (fun o ho => by
                    rw [ho0] at ho; injection ho with e; subst e; exact hpay0.trans hTpay)
                  (fun o ho => by
                    rw [hoS0] at ho; injection ho with e; subst e; exact hpayS0.trans hSpay)
                  htNeS hsuNeS hpNe1 h2
            refine Or.inr (Or.inr (Or.inr ⟨o0s, 0, ho0s, hLast, ?_⟩))
            unfold LkWorklistDropOomSafe LkDecChildrenOomPost
            rw [hp0Pay]; simp only [LkObjPayload.children, LkDecChildrenOomPost]
            refine ⟨rfl, rfl, fun p op hSp hp =>
                ⟨op, by simp [LkHeapMap.erase, show p ≠ pSort from fun h => hNotBig (h ▸ hSp), hp],
                  rfl, rfl, rfl, rfl⟩,
              fun p x x' hx hx' => by
                by_cases hps : p = pSort
                · subst p; simp [LkHeapMap.erase] at hx'
                · simp only [LkHeapMap.erase, hps, ↓reduceIte] at hx'
                  rw [hx] at hx'; injection hx' with e; rw [e],
              fun p op hp hnr => by
                simp [LkHeapMap.erase, show p ≠ pSort from fun h => hnr (TwoZoneReach.root h), hp],
              fun oA hA hgt1 => by
                rw [ho0s] at hA; injection hA with e; subst e; exfalso
                unfold lkRcIsLastRef at hLast; unfold lkRcGt at hgt1
                simp only [Bool.or_eq_true, beq_iff_eq] at hLast
                rcases hLast with h1 | h1 <;> rw [h1] at hgt1 <;> rcases hgt1 with ⟨h2, h3⟩ | h2
                · exact absurd h2 (by decide)
                · exact absurd h2 (by decide)
                · exact absurd h3 (by decide)
                · exact absurd h2 (by decide),
              fun p op hp hst => by
                have hne : p ≠ pSort := fun h => by
                  subst p; rw [ho0s] at hp; injection hp with e; subst e
                  rw [hst] at hLast; exact absurd hLast (by decide)
                simp [LkHeapMap.erase, hne, hp]⟩
        · subst a; exact lkDecDropSafe_one H0 _
      refine ⟨hDropBig, fun H' hwf' hnd' hst => ?_⟩
      have hH't : H' tOk = some o0 := hst.2.2.1 tOk o0 ho0 (hNoR tOk htNeS htNe1)
      have hH'su : H' su = some oS0 := hst.2.2.1 su oS0 hoS0 (hNoR su hsuNeS hsuNe1)
      let H'_dec := H'.insert tOk { o0 with hdr := lkDecRc1 o0.hdr }
      obtain ⟨hwf'D, hnd'D⟩ := sfCb_decAt_wf_nd hH't hwf' hnd'
      have hstD : LkDecStep
          (HeapReach H0_dec (fun p => S0 p ∨ ∃ x ∈ rest ++ hs2, p = x)) a H0_dec H'_dec := by
        refine ⟨fun p op hSp hp => ?_, fun p x x' hx hx' => ?_, fun p op hp hnr => ?_,
          fun oA hA hgt1 => ?_, fun p op hp hst0 => ?_⟩
        · by_cases hpt : p = tOk
          · subst p; simp only [H0_dec, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp
            subst hp; exact ⟨_, by simp [H'_dec, LkHeapMap.insert], rfl, rfl, rfl, rfl⟩
          · simp only [H0_dec, LkHeapMap.insert, hpt, ↓reduceIte] at hp
            have hBig : HeapReach H0 (fun p => S0 p ∨ ∃ x ∈ rest ++ tOk :: hs2, p = x) p := by
              have hMono : ∀ q, HeapReach H0 (fun u => S0 u ∨ ∃ x ∈ rest ++ hs2, u = x) q →
                  HeapReach H0 (fun u => S0 u ∨ ∃ x ∈ rest ++ tOk :: hs2, u = x) q := fun q hM => by
                induction hM with
                | root hq =>
                  refine TwoZoneReach.root (hq.imp id fun ⟨x, hx, he⟩ => ⟨x, ?_, he⟩)
                  simp only [List.mem_append, List.mem_cons] at hx ⊢
                  rcases hx with h1 | h2
                  · exact Or.inl h1
                  · exact Or.inr (Or.inr h2)
                | step _ he ihR => exact TwoZoneReach.step ihR he
              exact hMono p ((heapReach_eq_of_decAt ho0 _ p).mp hSp)
            obtain ⟨op', hop', restP⟩ := hst.1 p op hBig hp
            exact ⟨op', by simp [H'_dec, LkHeapMap.insert, hpt, hop'], restP⟩
        · by_cases hpt : p = tOk
          · subst p; simp only [H0_dec, H'_dec, LkHeapMap.insert, ↓reduceIte,
              Option.some.injEq] at hx hx'; subst hx; subst hx'; rfl
          · simp only [H0_dec, H'_dec, LkHeapMap.insert, hpt, ↓reduceIte] at hx hx'
            exact hst.2.1 p x x' hx hx'
        · by_cases hpt : p = tOk
          · subst p; simp only [H0_dec, H'_dec, LkHeapMap.insert, ↓reduceIte,
              Option.some.injEq] at hp ⊢; exact hp
          · simp only [H0_dec, H'_dec, LkHeapMap.insert, hpt, ↓reduceIte] at hp ⊢
            exact hst.2.2.1 p op hp (fun hr => hnr ((heapReach_eq_of_decAt ho0 _ p).mpr hr))
        · have haNeT : a ≠ tOk := fun h => by
            rcases haS with ha | ha
            · exact htNeS (ha ▸ h).symm
            · exact htNe1 (ha ▸ h).symm
          simp only [H0_dec, LkHeapMap.insert, haNeT, ↓reduceIte] at hA
          obtain ⟨hOth, oA', hoA', hhdr'⟩ := hst.2.2.2.1 oA hA hgt1
          refine ⟨fun p op hpa hp => ?_, oA',
            by simp [H'_dec, LkHeapMap.insert, haNeT, hoA'], hhdr'⟩
          by_cases hpt : p = tOk
          · subst p; simp only [H0_dec, H'_dec, LkHeapMap.insert, ↓reduceIte,
              Option.some.injEq] at hp ⊢; exact hp
          · simp only [H0_dec, H'_dec, LkHeapMap.insert, hpt, ↓reduceIte] at hp ⊢
            exact hOth p op hpa hp
        · by_cases hpt : p = tOk
          · subst p; simp only [H0_dec, H'_dec, LkHeapMap.insert, ↓reduceIte,
              Option.some.injEq] at hp ⊢; exact hp
          · simp only [H0_dec, H'_dec, LkHeapMap.insert, hpt, ↓reduceIte] at hp ⊢
            exact hst.2.2.2.2 p op hp hst0
      have hSafeRest := hRestA H'_dec hwf'D hnd'D hstD
      have hLiveRest : ∀ x ∈ rest ++ hs2, LkLiveObjAtH H'_dec x := fun x hx =>
        lkLiveObjAtH_mono_on hstD.1 (TwoZoneReach.root (Or.inr ⟨x, hx, rfl⟩))
          (lkLiveObjAtH_mono_on (S := fun _ => True) hExtDec0.1.to_on trivial
            (hLiveXs x (List.mem_cons_of_mem a hx)))
      have hSortPay' : pSort ∈ rest ++ hs2 → ∃ o, H' pSort = some o ∧ o.pay = .ctor [1#64] scS := by
        intro hMem
        obtain ⟨oc, hcs, hcpay⟩ := hSortPay (List.mem_cons_of_mem a hMem)
        obtain ⟨o0s, ho0s, hp0s, _⟩ := hext0.1 pSort oc trivial hcs
        rcases haS with ha | ha
        · subst a
          rcases hLiveRest pSort hMem with h0 | hsc | ⟨o', ho'⟩
          · exact absurd h0 hE0
          · rw [hEns] at hsc; cases hsc
          · simp only [H'_dec, LkHeapMap.insert, htNeS.symm, ↓reduceIte] at ho'
            exact ⟨o', ho', (hst.2.1 pSort o0s o' ho0s ho').trans (hp0s.trans hcpay)⟩
        · subst a
          exact ⟨o0s, hst.2.2.1 pSort o0s ho0s (fun hr => hpNe1 (sfCb_heapReach_one_eq hr)),
            hp0s.trans hcpay⟩
      exact ih H' H'_dec hRestS hLiveRest (fun p hp => by simp [H'_dec, LkHeapMap.insert, hp])
        ⟨o0, hH't, hpay0.trans hTpay, hgt0, by simp [H'_dec, LkHeapMap.insert]⟩
        ⟨oS0, hH'su, hpayS0.trans hSpay⟩ hSortPay' hSafeRest
  refine hGo hs1 H3 H_pre hhsS
    (fun x hx => by
      rcases hhsS x hx with hxEq | hxEq
      · rw [hxEq]; obtain ⟨o', ho', _⟩ := hExtPre.1 pSort oSort trivial hH_pSort
        exact Or.inr (Or.inr ⟨o', ho'⟩)
      · rw [hxEq]; exact Or.inr (Or.inl (by decide)))
    (fun p hp => by dsimp only [H3]; rw [hIncEq H_pre tOk oT hPreT]; simp [LkHeapMap.insert, hp])
    ⟨_, hH3t, rfl, hgtT, by
      have hId : lkDecRc1 (lkIncRcN oT.hdr 1) = oT.hdr := by
        simp [oT, lkMkCtorHdr, lkIncRcN, lkDecRc1]
      rw [hId]; exact hPreT⟩
    ⟨oS, hH3su, rfl⟩
    (fun _ => by
      obtain ⟨o', ho', hp, _⟩ := hExt1.1 pSort oSort trivial hH_pSort
      exact ⟨o', ho', hp.trans hPayS⟩)
    (lkHandlesSafe_mono_ext hExtPre hhs)

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 CodeSpecAll
#assert_std3 codeSpecAll_to_conj_noExit
#assert_std3 codeSpecAll_pair_forall
#assert_std3 sfAssemblyInvLp0_to_liveHeapInv
#assert_std3 sfAssemblyInvLp0_expr_det_sameLp
#assert_std3 sfCb_real_ad_check_of_bundle
#assert_std3 SfCompiledCbBridgeH
#assert_std3 sfCb_tcSoundOpsBCast_of_compiled_wrappers
#assert_std3 sfCb_addDeclStep_castB_sound_of_compiled_wrappers
#assert_std3 sfCb_ind_is_def_eq_of_compiled_wrapper
#assert_std3 obstruct_sfAssemblyCallbackBridgeH_lps_uninhabited
#assert_std3 sfCb_exec_tc_check_sort0
#assert_std3 sfCb_exec_ad_check_sort0
#assert_std3 sfCb_exec_ad_is_prop_sort0
#assert_std3 sfCb_freshOwned_sort1

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
