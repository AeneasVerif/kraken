/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Concrete `0`-Hypothesis Live Mode-V Witness in `725`-Fn `sfMasterTcCbClosedEnv`
(`SingleFile/UnivModeVAccelStrictWitness`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) concrete **`0`-hypothesis**
(`isForall = false`, compile-time `#eval`-verified!) finite-`Mem 64` witness executing BOTH real
compiled **`lk_tc_accel_dispatch`** AND **`lk_sf_tc_unfold_definition`** with **live Mode-V
`hooks ≠ 0#64`** (`sfuWitHooks = 0x107D0#64 ≠ 0#64`, `cb ≠ 0#64`, `wpMode = 1#32`, `inHook = 0#32`)
directly inside closed `725`-fn **`sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv`**
(`0` mocks, `0` `Γrem`, `0` `Env.override`):

1. **Non-Vacuous `Fr0.headPin = some 1#64` + Live `lkNameGenMem (sfuWitSt + 24#64)`**:
   Explicitly verifies BOTH `lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx` (`LiveNameIn H' ngPfx
   pfxNm`) AND `cell64 (sfuWitTc + 8#64) 1#64` (`Fr0.headPin = some 1#64`) survive EVERY call
   inside FULL **`SfStrictTcInvHAt`** (ZERO downgrade to `SfUnifiedTcInvAt`!).
2. **Direct Live Mode-V Calls on `pSort0` (`.sort .zero`)**:
   Fires BOTH real compiled `lk_tc_accel_dispatch` AND `lk_sf_tc_unfold_definition` directly on
   `m0` with `cfg.base.hooks ≠ 0#64`.
3. **Full Ground-`.app` Mode-V Callback Path (`malloc(96)` → `lk_cpp0_try_reduce_accel_gated` →
   `sfMissCodeSpecEnv` → `free(96)`)**:
   Constructs well-typed ground `.app (.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default)
   (.sort .zero)` (`lkDataIsGround = true`) in `m0` via real compiled `lk_expr_mk_bvar` →
   `lk_expr_mk_lam` → `lk_expr_mk_app`, then fires BOTH real compiled **`lk_tc_accel_dispatch`**
   AND **`lk_sf_tc_unfold_definition`** on that ground `.app`, preserving **`SfStrictTcInvHAt`**
   (`lkNameGenMem (st+24)` + `Fr0.headPin = some 1#64` intact)!
4. **`SF-D1b` + `SF-4a` Native-Binary Connection**:
   Pairs `multi5_universal_alignedSlabIndep` + concrete positive `bvSolveVerifiedBin` `rc = 0` via
   `bvSolve_universal_alignedSlabIndep` + closed `ModuleOk` / `nativeBinRcSpecCore` realization!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (SfFVarStore)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (sfMissCodeSpecEnv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfMissCodeSpecEnv_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpWitness
  (sfuWitRt sfuWitSt sfuWitTc sfuWitHooks sfuWitCfgModeV)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcAdd1 rcSupp rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase (SfAssemblyFrame)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpWitness (sfaWitFvars sfaWit_base_inv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic (sfStrict_inc_ok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3 (SfStrictPolyInstBridge)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf (sfStrict_exprMkApp_owned_ok)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
  (sfStrict_exprMkBVar_ok sfStrict_exprMkLam_owned_ok sfStrict_lift_masterCbClosed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinMulti
  (bvSolveVerifiedBin bvSolve_nonvacuous_empty)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepBitblast
  (bvSolve_universal_alignedSlabIndep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivNativeBinSlabIndepAll
  (multi5VerifiedBins multi5_universal_alignedSlabIndep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictDispatch
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivModeVAccelStrictWitness leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)

private theorem mvWit_liveFootprint_liveObj {H : LkHeapMap} (hnd : LkHeapNoDanglingH H) :
    LiveFootprint H (LkLiveObjAtH H) :=
  ⟨(fun _ _ _ he => by
    rcases he with ⟨_, _, _, ⟨_, _, ⟨o, ho, _, _, hpay⟩ | ⟨_, hp, _⟩⟩, hmem⟩ |
        ⟨_, ⟨_, _, ⟨o, _, ho, _, hpay⟩ | ⟨_, _, _, hp, _⟩⟩, hmem⟩
    · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
    · cases hp
    · exact hnd _ o ho _ (by rw [hpay]; exact hmem)
    · cases hp),
   fun _ h => h⟩

private theorem mvWit_add_scalar {InBound bud env oc lkenv v okV}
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

private theorem mvWit_extract_ng_and_pin {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k m}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) {h0 : BitVec 64}
    (hpin : Fr.headPin = some h0) :
    (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H ngPfx pfxNm ∧
      (lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ Rng) m) ∧
    (∃ Rh, (cell64 (cfg.base.tc + 8#64) h0 ⋆ Rh) m) := by
  refine ⟨?_, hm.2 h0 hpin⟩
  rcases hm with ⟨⟨_, _, _, _, ngPfx, ngIdx, pfxNm, _, _, _, _, _, _, _, _, _, hng, hmem⟩, _⟩
  exact ⟨ngPfx, ngIdx, pfxNm, _, hng, by fperm hmem⟩

/-- Concrete well-typed ground `.app` expression `(fun _ : Sort 1 => #0) (Sort 0)` exercising the
full Mode-V `tag = 5#8` + `lkDataIsGround = true` callback path (`malloc(96)` →
`lk_cpp0_try_reduce_accel_gated` → `sfMissCodeSpecEnv` → `free(96)`). -/
@[expose] public def mvWitIdSort0Lk : LkExpr :=
  .app (.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default) (.sort .zero)

private def mvWitIdSort0V : VExpr :=
  .app (.lam (.sort (.succ .zero)) (.bvar 0)) (.sort .zero)

private def mvWitIdSort0Ty : VExpr :=
  ((VExpr.sort (.succ .zero)).liftN 1 0).inst (.sort .zero) 0

private theorem mvWit_idSort0_hasType {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
    HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      mvWitIdSort0V mvWitIdSort0Ty := by
  have hS0 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hS1 : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort (.succ .zero)) (.sort (.succ (.succ .zero))) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hBv : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0)
      [.sort (.succ .zero)] (.bvar 0) ((VExpr.sort (.succ .zero)).liftN 1 0) :=
    IsDefEqCastB.bvar .zero
  have hLam : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.lam (.sort (.succ .zero)) (.bvar 0))
      (.forallE (.sort (.succ .zero)) ((VExpr.sort (.succ .zero)).liftN 1 0)) :=
    IsDefEqCastB.lamDF (by decide) hS1 hBv
  exact IsDefEqCastB.appDF hLam hS0

private theorem mvWit_idSort0_tr {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {H : LkHeapMap} {p : BitVec 64}
    (hp : LiveExprIn H p mvWitIdSort0Lk) :
    denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) [] (fun _ => 0) H .empty
      p mvWitIdSort0V := by
  have hlc : lkExprLC mvWitIdSort0Lk := by
    simp [lkExprLC, mvWitIdSort0Lk, LkExpr.structLooseBVarRange]
  have hcoh : TrExprCohSub (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) [] (fun _ => 0) .empty
      mvWitIdSort0Lk :=
    trExprCohSub_of_noProj ⟨⟨trivial, trivial⟩, trivial⟩
  have htr : TrExprS VEnv.empty ({} : LkEnv) [] .empty mvWitIdSort0Lk mvWitIdSort0V :=
    TrExprS.app (TrExprS.lam (TrExprS.sort rfl) (TrExprS.bvar rfl)) (TrExprS.sort rfl)
  exact ⟨mvWitIdSort0Lk, hp, hlc, hcoh, htr⟩

private theorem mvWit_empty_polyBridge {budC : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} :
    SfStrictPolyInstBridge (sfuWitCfgModeV budC oc) sfMissCodeSpecEnv := by
  intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨nm, dv, hfind, _⟩
  simp [UnivTcCicUnifiedWp.lkEnvEmpty, LkEnv.find?] at hfind

public section

/-- **Concrete `0`-Hypothesis (`isForall = false`) Live Mode-V Witness in `725`-Fn
`sfMasterTcCbClosedEnv`:**
1. Certifies closed `725`-fn `Func.wpRoInd` soundness of `Γ := sfMasterTcCbClosedEnv RoState.empty
   sfMissCodeSpecEnv` (`0` mocks, `0` `Γrem`, `0` `Env.override`).
2. Inhabits concrete finite `m0 : Mem 64` with **live Mode-V `hooks = sfuWitHooks ≠ 0#64`**,
   **non-trivial `Fr0.headPin = some 1#64`**, live `lkNameGenMem (sfuWitSt + 24#64)`,
   `SfStrictModeVAccelSound cfg sfMissCodeSpecEnv`, and full `SfStrictModeVAllClosedBundle`.
3. Executes BOTH real compiled **`lk_tc_accel_dispatch`** AND **`lk_sf_tc_unfold_definition`**
   on `pSort0` directly in `Γ` with `cfg.base.hooks ≠ 0#64`, returning FULL **`SfStrictTcInvHAt`**
   with BOTH `lkNameGenMem (sfuWitSt + 24#64)` AND `cell64 (sfuWitTc + 8#64) 1#64` (`Fr0.headPin`)
   explicitly preserved!
4. Builds a **real well-typed ground `.app`** (`lkDataIsGround = true`!) via real compiled
   `lk_expr_mk_bvar` → `lk_expr_mk_lam` → `lk_expr_mk_app` in `Γ` and executes BOTH real compiled
   **`lk_tc_accel_dispatch`** (exercising the full `malloc(96)` → `lk_cpp0_try_reduce_accel_gated` →
   `sfMissCodeSpecEnv` callback → `free(96)` Mode-V path!) AND **`lk_sf_tc_unfold_definition`** on
   it, preserving FULL **`SfStrictTcInvHAt`** (`lkNameGenMem (st+24)` + `Fr0.headPin = some 1#64`)!
5. Connects `SF-D1b`'s unconditional `multi5_universal_alignedSlabIndep` + concrete positive
   `bvSolveVerifiedBin` `rc = 0` (`bvSolve_universal_alignedSlabIndep`) + `ModuleOk` /
   `nativeBinRcSpecCore` realization! -/
theorem sfStrict_modeV_accel_unfold_zero_hyp_witness :
    let Γ := sfMasterTcCbClosedEnv RoState.empty sfMissCodeSpecEnv
    -- 0. Closed 725-fn `Func.wpRoInd` soundness (`0` mocks, `0` `Γrem`, `0` `Env.override`):
    (∀ nm as bs xs m Q X, Γ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd RoState.empty Γ sfMissCodeSpecEnv f.body
          (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) ∧
    -- 1. Unconditional `5/6` `SF-D1b` universal slab-indep + positive `bvSolve` `rc = 0`:
    ((∀ bin ∈ multi5VerifiedBins, ∀ (b0 b1 : ByteArray) (workCap : Nat),
        Qbe3WpSingleton bin.unit.mod bin.fn b0 b1 (zeroByteArray workCap) →
        ∃ rc : UInt64, NativeBinAlignedSlabIndep bin b0 b1 workCap rc) ∧
      (∃ rc : UInt64, rc = 0 ∧
        NativeBinAlignedSlabIndep bvSolveVerifiedBin ByteArray.empty ByteArray.empty 0 rc ∧
        Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
          ByteArray.empty ByteArray.empty (zeroByteArray 0)) ∧
      (∀ (body : Func qbe3Sig [i64]),
        (⟨bvSolveVerifiedBin.fn, qbe3Sig, [i64], body⟩ : Fn) ∈ bvSolveVerifiedBin.unit.mod.fns →
        ∃ Γb : Env, ModuleOk Γb bvSolveVerifiedBin.unit.mod ∧
          ∀ xs m Q X, nativeBinRcSpecCore bvSolveVerifiedBin xs m Q X →
            Func.wp Γb body xs m Q X)) ∧
    -- 2. Concrete finite-`Mem 64` live Mode-V (`hooks ≠ 0#64`, `headPin = some 1#64`) witness:
    ∃ (budC : VBudget) (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
      (pSort0 pSort1 : BitVec 64) (H0 : LkHeapMap) (m0 : Mem 64),
      let cfg := sfuWitCfgModeV budC oc
      let R0 := rcAdd1 (rcUnit pSort0) pSort1
      let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
      cfg.base.hooks ≠ 0#64 ∧
      Fr0.headPin = some 1#64 ∧
      lkDataIsGround mvWitIdSort0Lk.data = true ∧
      SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 ∧
      SfStrictModeVAccelSound cfg sfMissCodeSpecEnv ∧
      SfStrictModeVAllClosedBundle RoState.empty cfg sfMissCodeSpecEnv ∧
      -- 2a. Direct real compiled `lk_tc_accel_dispatch` (live Mode-V `hooks ≠ 0`) on `pSort0`:
      Γ "lk_tc_accel_dispatch" t2 t1 (sfuWitTc, pSort0, ()) m0
        (fun (ar, ()) m1 => ∃ H1,
          LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
          SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if ar = 0#64 then R0 else rcAdd1 R0 ar) Fr0 .empty [] 100 m1 ∧
          (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H1 ngPfx pfxNm ∧
            (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆ Rng) m1) ∧
          (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m1))
        (fun _ _ _ _ => False) ∧
      -- 2b. Real compiled `lk_sf_tc_unfold_definition` (live Mode-V `hooks ≠ 0`) on `pSort0`:
      Γ "lk_sf_tc_unfold_definition" t2 t1 (sfuWitTc, pSort0, ()) m0
        (fun (nxt, ()) m1 => ∃ H1,
          LkHeapLeOn (sfRcReach cfg H0 R0) H0 H1 ∧
          SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H1
            (if nxt = 0#64 then R0 else rcAdd1 R0 nxt) Fr0 .empty [] 100 m1 ∧
          (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H1 ngPfx pfxNm ∧
            (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆ Rng) m1) ∧
          (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m1))
        (fun _ _ _ _ => False) ∧
      -- 2c. Full ground-`.app` Mode-V path (`mk_bvar -> mk_lam -> mk_app -> accel & unfoldDef`!):
      Γ "lk_expr_mk_bvar" t2 t1 (sfuWitRt, 1#64, ()) m0
        (fun (rBv, ()) m1 => ∃ H1, SfStrictTcInvH cfg sfMissCodeSpecEnv H1 Fr0 .empty [] 100 m1 ∧
          (rBv ≠ 0#64 →
            Γ "lk_inc" t1 [] (pSort1, ()) m1
              (fun () m1a =>
                Γ "lk_inc" t1 [] (rBv, ()) m1a
                  (fun () m1b =>
                    Γ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1
                      (sfuWitRt, 1#64, pSort1, rBv, 0#32, ()) m1b
                      (fun (rLam, ()) m2 => ∃ H2,
                        SfStrictTcInvH cfg sfMissCodeSpecEnv H2 Fr0 .empty [] 100 m2 ∧
                        (rLam ≠ 0#64 →
                          Γ "lk_inc" t1 [] (pSort0, ()) m2
                            (fun () m2a =>
                              Γ "lk_inc" t1 [] (rLam, ()) m2a
                                (fun () m2b =>
                                  Γ "lk_expr_mk_app" t3 t1 (sfuWitRt, rLam, pSort0, ()) m2b
                                    (fun (rApp, ()) m3 => ∃ H3,
                                      SfStrictTcInvH cfg sfMissCodeSpecEnv H3 Fr0 .empty [] 100 m3 ∧
                                      (rApp ≠ 0#64 →
                                        LiveExprIn H3 rApp mvWitIdSort0Lk ∧
                                        -- Live Mode-V `lk_tc_accel_dispatch` on ground `.app`!
                                        Γ "lk_tc_accel_dispatch" t2 t1 (sfuWitTc, rApp, ()) m3
                                          (fun (_, ()) m4 => ∃ H4,
                                            SfStrictTcInvH cfg sfMissCodeSpecEnv H4 Fr0
                                              .empty [] 100 m4 ∧
                                            (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H4 ngPfx pfxNm ∧
                                              (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆
                                                Rng) m4) ∧
                                            (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m4))
                                          (fun _ _ _ _ => False) ∧
                                        -- Live Mode-V `lk_sf_tc_unfold_definition` on `.app`!
                                        Γ "lk_sf_tc_unfold_definition" t2 t1 (sfuWitTc, rApp, ()) m3
                                          (fun (_, ()) m4 => ∃ H4,
                                            SfStrictTcInvH cfg sfMissCodeSpecEnv H4 Fr0
                                              .empty [] 100 m4 ∧
                                            (∃ ngPfx ngIdx pfxNm Rng, LiveNameIn H4 ngPfx pfxNm ∧
                                              (lkNameGenMem (sfuWitSt + 24#64) ngPfx ngIdx ⋆
                                                Rng) m4) ∧
                                            (∃ Rh, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rh) m4))
                                          (fun _ _ _ _ => False)))
                                    (fun _ _ _ _ => False))
                                (fun _ _ _ _ => False))
                            (fun _ _ _ _ => False)))
                      (fun _ _ _ _ => False))
                  (fun _ _ _ _ => False))
              (fun _ _ _ _ => False)))
        (fun _ _ _ _ => False) := by
  have hLift := sfStrict_lift_masterCbClosed RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono
  obtain ⟨hsiEmpty, hwpEmpty⟩ := bvSolve_nonvacuous_empty
  obtain ⟨rcU, hsiU⟩ :=
    bvSolve_universal_alignedSlabIndep ByteArray.empty ByteArray.empty 0 hwpEmpty
  have hrcEq : rcU = 0 :=
    (evalNativeBinRc_eq_of_alignedSlabIndep hsiU hwpEmpty).symm.trans
      (evalNativeBinRc_eq_of_alignedSlabIndep hsiEmpty hwpEmpty)
  refine ⟨sfMasterTcCbEnv_sound RoState.empty sfMissCodeSpecEnv sfMissCodeSpecEnv_mono,
    ⟨multi5_universal_alignedSlabIndep, ⟨rcU, hrcEq, hsiU, hwpEmpty⟩, fun body hmem =>
      nativeBinRcSpecCore_of_alignedSlabIndep bvSolveVerifiedBin
        bvSolve_universal_alignedSlabIndep hmem⟩, ?_⟩
  obtain ⟨budC, oc, pSort0, pSort1, H0, m0, hMeta, hInv0, _, hS0, hS1, _⟩ := sfaWit_base_inv
  let cfg := sfuWitCfgModeV budC oc
  let R0 := rcAdd1 (rcUnit pSort0) pSort1
  let Fr0 : SfAssemblyFrame := ⟨⟨AllocMap.empty, cell64 sfaWitFvars 0#64⟩, some 1#64⟩
  have hHooksNe : cfg.base.hooks ≠ 0#64 := show sfuWitHooks ≠ 0#64 from by decide
  have hLctx0None : SfStrictTcLctxInvH cfg sfMissCodeSpecEnv SfFVarStore.empty ⟨.anonymous, 0⟩ H0 R0
      ⟨Fr0.tcFr, none⟩ .empty [] 100 m0 := ⟨hInv0, fun _ h => by cases h⟩
  have hAt0None := hLctx0None.to_strictAt
  have hHead1 : ∃ Rcur, (cell64 (sfuWitTc + 8#64) 1#64 ⋆ Rcur) m0 := by
    obtain ⟨⟨_, dyn, _, _, _, _, _, _, _, _, _, _, _, hch, _, _, _, hmem⟩, _⟩ := hAt0None
    have hdyn1 : dyn.head = 1#64 := hch
    rw [hdyn1] at hmem; unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  have hAt0 : SfStrictTcInvHAt cfg sfMissCodeSpecEnv SfFVarStore.empty H0 R0 Fr0 .empty [] 100 m0 :=
    ⟨hAt0None.1, fun h hh => by injection hh with hEq; subst hEq; exact hHead1⟩
  have hSt0 : SfStrictTcInvH cfg sfMissCodeSpecEnv H0 Fr0 .empty [] 100 m0 := hAt0.to_invH
  have hModeV : SfStrictModeVAccelSound cfg sfMissCodeSpecEnv :=
    sfStrictModeVAccelSound_miss_witness cfg hHooksNe
  have hBundle : SfStrictModeVAllClosedBundle RoState.empty cfg sfMissCodeSpecEnv :=
    sfStrict_modeV_allClosed_masterCbClosed_certified RoState.empty cfg sfMissCodeSpecEnv
      sfMissCodeSpecEnv_mono hMeta hModeV
  have hS0Den : denVOfHC (fun k => k ≤ 8) budC VEnv.empty oc ({} : LkEnv) [] (fun _ => 0) H0 .empty
      pSort0 (.sort .zero) :=
    ⟨.sort .zero, hS0, rfl, trExprCohSub_of_noProj trivial, .sort rfl⟩
  have hS0Ty : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
      (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hS0Reach : sfRcReach cfg H0 R0 pSort0 :=
    TwoZoneReach.root (by unfold rcSupp rcFull R0 rcAdd1 rcUnit; rw [ite_eq_left rfl]; omega)
  have hEmptySmall : ∀ nm dv, ({} : LkEnv).find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64 := fun _ _ h => by simp [LkEnv.find?] at h
  have hEmptyBvr : ∀ nm dv, ({} : LkEnv).find? nm = some (.defnInfo dv) →
      dv.value.BVarRangeBounded := fun _ _ h => by simp [LkEnv.find?] at h
  have hPoly0 : SfStrictPolyInstBridge cfg sfMissCodeSpecEnv := mvWit_empty_polyBridge
  have hS0Spine : ∀ fn revA, hS0Den.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64) := by
    intro fn revA hsp
    have hEq : hS0Den.choose = .sort .zero :=
      liveExprIn_func hSt0.to_heapWf hS0Den.choose_spec.1 hS0
    rw [hEq] at hsp
    have hNil : revA = [] := by
      cases hr : revA.reverse with
      | nil => exact List.reverse_eq_nil_iff.mp hr
      | cons y yr =>
        rw [← List.reverse_reverse revA, hr] at hsp
        simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at hsp
        cases hsp
    subst hNil
    have hFn : fn = .sort .zero := by simpa [lkMkAppSpine] using hsp.symm
    exact ⟨by decide, fun _ _ hc => by rw [hFn] at hc; cases hc⟩
  refine ⟨budC, oc, pSort0, pSort1, H0, m0, hHooksNe, rfl, by decide, hAt0, hModeV, hBundle,
    ?_, ?_, ?_⟩
  -- 2a. Real compiled `lk_tc_accel_dispatch` (live Mode-V `hooks ≠ 0`) on `pSort0`:
  · exact hBundle.accel_modeV_at SfFVarStore.empty H0 R0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      (.sort (.succ .zero)) m0 _ trivial hAt0 hS0Den hS0Ty fun ar H1 m1 hle1 hat1 _ =>
        let ⟨hng1, hpin1⟩ := mvWit_extract_ng_and_pin hat1 rfl
        ⟨H1, hle1, hat1, hng1, hpin1⟩
  -- 2b. Real compiled `lk_sf_tc_unfold_definition` (live Mode-V `hooks ≠ 0`) on `pSort0`:
  · exact hBundle.unfoldDef_modeV_at SfFVarStore.empty H0 R0 Fr0 .empty [] 100 pSort0 (.sort .zero)
      (.sort (.succ .zero)) m0 _ trivial hAt0 hS0Reach hS0Den hS0Ty hEmptySmall hS0Spine hEmptyBvr
      hPoly0 fun nxt H1 m1 hle1 hat1 _ =>
        let ⟨hng1, hpin1⟩ := mvWit_extract_ng_and_pin hat1 rfl
        ⟨H1, hle1, hat1, hng1, hpin1⟩
  -- 2c. Full ground-`.app` Mode-V path (`mk_bvar -> mk_lam -> mk_app -> accel & unfoldDef`):
  · refine hLift _ _ _ _ _ _ _ (sfStrict_exprMkBVar_ok hSt0 (n := 0)
      (Or.inl (Or.inl ⟨by decide, rfl⟩)) (by decide) fun rBv H1 m1 hle01 hSt1 hBv => ?_)
    refine ⟨H1, hSt1, fun hrBv => ?_⟩
    obtain ⟨fv1, R1, hat1⟩ := hSt1
    have hS0_1 : LiveExprIn H1 pSort0 (.sort .zero) := liveExprIn_mono hle01 hS0
    have hS1_1 : LiveExprIn H1 pSort1 (.sort (.succ .zero)) := liveExprIn_mono hle01 hS1
    have hBv1 : LiveExprIn H1 rBv (.bvar 0) := hBv hrBv
    have hfp1 := mvWit_liveFootprint_liveObj hat1.to_invH.to_noDangling
    refine hLift _ _ _ _ _ _ _ (sfStrict_inc_ok hat1 hfp1 (liveExprIn_liveObjAtH hS1_1)
      fun H1a m1a he1a _ hat1a => ?_)
    have hBv1a : LiveExprIn H1a rBv (.bvar 0) := liveExprIn_mono he1a.1 hBv1
    have hS0_1a : LiveExprIn H1a pSort0 (.sort .zero) := liveExprIn_mono he1a.1 hS0_1
    have hS1_1a : LiveExprIn H1a pSort1 (.sort (.succ .zero)) := liveExprIn_mono he1a.1 hS1_1
    have hfp1a := mvWit_liveFootprint_liveObj hat1a.to_invH.to_noDangling
    refine hLift _ _ _ _ _ _ _ (sfStrict_inc_ok hat1a hfp1a (liveExprIn_liveObjAtH hBv1a)
      fun H1b m1b he1b _ hat1b => ?_)
    have hS0_1b : LiveExprIn H1b pSort0 (.sort .zero) := liveExprIn_mono he1b.1 hS0_1a
    have hS1_1b : LiveExprIn H1b pSort1 (.sort (.succ .zero)) := liveExprIn_mono he1b.1 hS1_1a
    have hBv1b : LiveExprIn H1b rBv (.bvar 0) := liveExprIn_mono he1b.1 hBv1a
    have hOwn1b : SfStrictTcOwned cfg sfMissCodeSpecEnv H1b Fr0 .empty [] 100
        [1#64, pSort1, rBv] m1b := by
      refine ⟨fv1, R1, ?_⟩
      have hReq : rcAddList R1 [1#64, pSort1, rBv] = rcAdd1 (rcAdd1 (rcAdd1 R1 pSort1) rBv) 1#64 :=
        by funext q; simp only [rcAddList, rcAdd1]; omega
      rw [hReq]; exact mvWit_add_scalar hat1b (by decide)
    refine hLift _ _ _ _ _ _ _ (sfStrict_exprMkLam_owned_ok (nm := .anonymous) (biE := .default)
      hOwn1b rfl hS1_1b hBv1b (by decide) fun rLam H2 m2 hSt2 hLam => ?_)
    refine ⟨H2, hSt2, fun hrLam => ?_⟩
    obtain ⟨hle12, hLam2⟩ := hLam hrLam
    obtain ⟨fv2, R2, hat2⟩ := hSt2
    have hS0_2 : LiveExprIn H2 pSort0 (.sort .zero) := liveExprIn_mono hle12 hS0_1b
    have hfp2 := mvWit_liveFootprint_liveObj hat2.to_invH.to_noDangling
    refine hLift _ _ _ _ _ _ _ (sfStrict_inc_ok hat2 hfp2 (liveExprIn_liveObjAtH hS0_2)
      fun H2a m2a he2a _ hat2a => ?_)
    have hS0_2a : LiveExprIn H2a pSort0 (.sort .zero) := liveExprIn_mono he2a.1 hS0_2
    have hLam2a : LiveExprIn H2a rLam (.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default) :=
      liveExprIn_mono he2a.1 hLam2
    have hfp2a := mvWit_liveFootprint_liveObj hat2a.to_invH.to_noDangling
    refine hLift _ _ _ _ _ _ _ (sfStrict_inc_ok hat2a hfp2a (liveExprIn_liveObjAtH hLam2a)
      fun H2b m2b he2b _ hat2b => ?_)
    have hS0_2b : LiveExprIn H2b pSort0 (.sort .zero) := liveExprIn_mono he2b.1 hS0_2a
    have hLam2b : LiveExprIn H2b rLam (.lam .anonymous (.sort (.succ .zero)) (.bvar 0) .default) :=
      liveExprIn_mono he2b.1 hLam2a
    refine hLift _ _ _ _ _ _ _ (sfStrict_exprMkApp_owned_ok hat2b hLam2b hS0_2b
      fun rApp H3 m3 _ hat3 hApp => ?_)
    refine ⟨H3, hat3.to_invH, fun hrApp => ?_⟩
    rw [ite_eq_right hrApp] at hat3
    obtain ⟨_, _, hApp3⟩ := hApp hrApp
    have hAppDen := mvWit_idSort0_tr (budC := budC) (oc := oc) hApp3
    have hAppTy : HasTypeCastB (fun k => k ≤ 8) budC VEnv.empty oc 0 (fun _ => 0) []
        mvWitIdSort0V mvWitIdSort0Ty := mvWit_idSort0_hasType
    have hAppReach : sfRcReach cfg H3 (rcAdd1 R2 rApp) rApp :=
      TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; rw [ite_eq_left rfl]; omega)
    have hAppSpine : ∀ fn revA, hAppDen.choose = lkMkAppSpine fn revA →
        revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64) := by
      intro fn revA hsp
      have hEq : hAppDen.choose = mvWitIdSort0Lk :=
        liveExprIn_func hat3.to_invH.to_heapWf hAppDen.choose_spec.1 hApp3
      rw [hEq] at hsp
      cases hr : revA.reverse with
      | nil =>
        have hNil : revA = [] := List.reverse_eq_nil_iff.mp hr
        subst hNil
        have hFn : fn = mvWitIdSort0Lk := by simpa [lkMkAppSpine] using hsp.symm
        exact ⟨by decide, fun _ _ hc => by rw [hFn] at hc; cases hc⟩
      | cons a rest =>
        rw [← List.reverse_reverse revA, hr] at hsp
        simp only [List.reverse_cons, lkMkAppSpine, List.foldl_append, List.foldl_cons,
          List.foldl_nil] at hsp
        injection hsp with hfnEq _
        cases rest with
        | nil =>
          simp only [List.reverse_nil, List.foldl_nil] at hfnEq
          have hLen : revA.length = 1 := by
            have h1 := congrArg List.length hr; simp at h1; exact h1
          exact ⟨by omega, fun _ _ hc => by rw [← hfnEq] at hc; cases hc⟩
        | cons b rest2 =>
          simp only [List.reverse_cons, List.foldl_append, List.foldl_cons,
            List.foldl_nil] at hfnEq
          cases hfnEq
    refine ⟨hApp3, ?_, ?_⟩
    · exact hBundle.accel_modeV_at fv2 H3 (rcAdd1 R2 rApp) Fr0 .empty [] 100 rApp mvWitIdSort0V
        mvWitIdSort0Ty m3 _ trivial hat3 hAppDen hAppTy fun ar H4 m4 _ hat4 _ =>
          let ⟨hng4, hpin4⟩ := mvWit_extract_ng_and_pin hat4 rfl
          ⟨H4, hat4.to_invH, hng4, hpin4⟩
    · exact hBundle.unfoldDef_modeV_at fv2 H3 (rcAdd1 R2 rApp) Fr0 .empty [] 100 rApp mvWitIdSort0V
        mvWitIdSort0Ty m3 _ trivial hat3 hAppReach hAppDen hAppTy hEmptySmall hAppSpine hEmptyBvr
        hPoly0 fun nxt H4 m4 _ hat4 _ =>
          let ⟨hng4, hpin4⟩ := mvWit_extract_ng_and_pin hat4 rfl
          ⟨H4, hat4.to_invH, hng4, hpin4⟩

end

-- Compile-time `isForall = false` check on `sfStrict_modeV_accel_unfold_zero_hyp_witness`!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``sfStrict_modeV_accel_unfold_zero_hyp_witness
    | throwError "missing sfStrict_modeV_accel_unfold_zero_hyp_witness"
  if info.type.isForall then
    throwError "sfStrict_modeV_accel_unfold_zero_hyp_witness must be 0-hypothesis"

/-! ## `#assert_std3` Axiom Hygiene Guard (100% Direct Public Coverage) -/

#assert_std3 mvWitIdSort0Lk
#assert_std3 sfStrict_modeV_accel_unfold_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictWitness
