/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
import LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
import LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Bridge: Direct `0`-`Γrem` Discharge of ALL `16/16` `CicRcBoundary`
(`SingleFile/UnivTcStrictBridgeCic`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) direct **`0`-`Γrem`**
discharge of **ALL `16/16` `SfAssemblyCicRcBoundary` functions** on `SfStrictTcInvH` /
`SfStrictTcInvHAt` inside `sfFullCompiledTcEnv Ψ` (`0` mocks, `0` `Env.override`!):
- `inc_ok` (`sfStrict_inc_ok` + `sfStrict_inc_freshOwned_ok` under `StuckSubgraphH`/`LkAllStuck`),
- `dec_drop_ok` (`sfStrict_dec_drop_owned_ok`, `sfStrict_dec_drop_owned_step_ok`, AND
  `sfStrict_dec_drop_stuck_ok` under `LkAllStuck`),
- `checkLevel_ok` (`sfStrict_checkLevel_ok`: **100% verbatim**, `0` extra hyps!),
- `levelMkSucc_ok` (`sfStrict_levelMkSucc_owned_ok` + `sfStrict_levelMkSucc_stuck_ok` with literal
  `ConsumingStep1H`),
- `exprMkSort_ok` (`sfStrict_exprMkSort_owned_ok` + `sfStrict_exprMkSort_stuck_ok` with literal
  `ConsumingStep1H`),
- `levelEquiv_ok` (`sfStrict_levelEquiv_ok`: **100% verbatim**, `0` extra hyps, `0`
  `lkLevelSize < 2^60`!),
- `mapInsert_ok` (`sfStrict_mapInsert_ok`), `psetInsert_ok` (`sfStrict_psetInsert_ok`),
- `mapFind_infer_sound` (`sfStrict_mapFind_infer_sound`: direct same-heap on `SfStrictTcInvH`!),
- `litType_ok` (`sfStrict_litType_ok`: **unconditional `BorrowStepH` & `FreshOwnedH`,
  `0` `LkAllStuck`!**),
- `lctxWhnfFvar_ok` (`sfStrict_lctxWhnfFvar_ok` + `sfStrict_lctxWhnfFvar_stuck_ok`),
- `unfoldDef_sound` (`sfStrict_unfoldDef_sound`: BOTH `lk_tc_unfold_definition` AND
  `lk_sf_tc_unfold_definition`, monomorphic `0`-param real C0, polymorphic parameterized ONLY on
  `SfUnifiedPolyInstBridge`),
- `accel_sound` (`sfStrict_accel_plain_sound` on `SfStrictTcInvH` + `sfStrict_accel_sound`
  covering Plain AND Live Mode-V),
- `isBoolTrue_sound` (`sfStrict_isBoolTrue_sound`: direct same-heap on `SfStrictTcInvH`!),
- `isNatSucc_sound` (`sfStrict_isNatSucc_sound`),
- `strLitToCtor_sound` (`sfStrict_strLitToCtor_sound`: **unconditional `BorrowStepH` &
  `FreshOwnedH`, `0` `LkAllStuck`!**).

(`DeltaAlgExt` + `15/15` `TcDeltaLowerOpsCastH` + the 4 `0`-hypothesis sharpness obstructions live
in `SingleFile/UnivTcStrictBridgeDelta.lean`.)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Spec.Slab (allocCap)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj2 (lkMkStringHdr)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (lkLevel_data_invariant)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors (lkLevelSuccData)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors (lkExprSortData)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprGetAppFnSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp (lkTcAccelDispatchSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf LkDecNonFreeAt lkHeapTcWf_incAtN lkObjCsSzWf_incAtN
   liveLevelIn_liveObjAt lkLiveObjAt_ne_of_fresh lkHeapTcWf_of_fresh_insert)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfCacheSlot SfPsetSlot SfMapState SfMapSemOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
  (sfGetMap sfSetMap sfRestMapMem sfTcCaches_map_focus sfTcCaches_map_unfocus lkExpr_eqv_symm)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_inc_step lkTwoZoneExt_dec_nonfree_step
   lkTwoZoneExt_dec_free_step lkTwoZoneExt_unpack_mh lkDecExtCoreSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps (lkLitTypeLiveSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc (LkMapHeapRcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
  (liveVLCtxChainWfCastB_to_chainAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCache
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp lkInDeg rc_le_add1 rcSupp_sub_add1 rcAdd1_self_pos
   heapReach_mono_root)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf LkRcDropPost lkRcInv_inc lkRcInv_weaken_R lkRcAcc_dec_shared
   lkRcAcc_drop_oom_safe lkEnvLiveMemCov_to_liveMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
  (LkAlgLevelHeapInv lkTempState_to_heapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeCic leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem headPin_preserve_sb {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hPres : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' :=
  fun h hh => hPres h (hp h hh)

private theorem headCell_eq_dyn_sb {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H A F}
    {dyn : SfTcDyn} {cs : SfTcCaches} {ngPfx ngIdx h : BitVec 64} {m : Mem 64}
    (hmem : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m)
    (hc : ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) : h = dyn.head := by
  obtain ⟨R0, hR0⟩ := hc
  have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨_, hR1⟩ := h1
  exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))

private theorem rcAdd1_eq_sb (R_loc R_env R : BitVec 64 → Nat) (o : BitVec 64) :
    rcAdd1 (fun p => R_loc p + rcFull R_env R p) o =
    (fun p => R_loc p + rcFull R_env (rcAdd1 R o) p) := by
  funext p; simp only [rcAdd1, rcFull]; omega

private theorem rcAdd1_ite_eq_sb (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (if r = 0#64 then (fun p => R_loc p + rcFull R_env R p)
     else rcAdd1 (fun p => R_loc p + rcFull R_env R p) r) =
    (fun p => R_loc p + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) p) := by
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; exact rcAdd1_eq_sb R_loc R_env R r

private theorem lkAlgRcState_incAtN_sb {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {o : BitVec 64} (hSt : LkAlgRcState M H R) (ho : LkLiveObjAtH H o) :
    LkAlgRcState M (H.incAtN o 1) (rcAdd1 R o) := by
  have hle := lkHeapLe_of_incAtN H o 1
  have hwf' : LkHeapWf (H.incAtN o 1) := fun p op hp => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hSt.1 p op hp
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; exact hSt.1 p ox hx
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hSt.1 p op hp
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  have hnd' : LkHeapNoDanglingH (H.incAtN o 1) := fun p op hp c hc => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hup c (hSt.2.1 p op hp c hc)
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hup c (hSt.2.1 p ox hx c hc)
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hup c (hSt.2.1 p op hp c hc)
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN o 1) := fun p op a s d ls c hp hpay => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hSt.2.2.2.1 p op a s d ls c hp hpay
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hSt.2.2.2.1 p ox a s d ls c hx hpay
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp
        exact hSt.2.2.2.1 p op a s d ls c hp hpay
  have hmpzB' : LkHeapMpzBoundWf (H.incAtN o 1) := fun p op a s d ls c hp hpay => by
    unfold LkHeapMap.incAtN at hp; cases hx : H o with
    | none => rw [hx] at hp; exact hSt.2.2.2.2.1 p op a s d ls c hp hpay
    | some ox =>
      rw [hx] at hp; by_cases hpo : p = o
      · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
        exact hSt.2.2.2.2.1 p ox a s d ls c hx hpay
      · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp
        exact hSt.2.2.2.2.1 p op a s d ls c hp hpay
  have hRlive' : ∀ p, rcSupp (rcAdd1 R o) p → LkLiveObjAtH (H.incAtN o 1) p := fun p hp => by
    by_cases hpo : p = o
    · subst hpo; exact hup p ho
    · apply hup p (hSt.2.2.2.2.2.2.2 p ?_)
      unfold rcSupp at hp ⊢; unfold rcAdd1 at hp; rw [ite_eq_right hpo] at hp; omega
  exact ⟨hwf', hnd', lkHeapTcWf_incAtN hSt.2.2.1 o 1, hmpz', hmpzB',
    lkObjCsSzWf_incAtN hSt.2.2.2.2.2.1 o 1, lkRcInv_inc hSt.2.2.2.2.2.2.1 o, hRlive'⟩

private theorem lkWorklistDropOomSafe_and_sb {Hp : LkPersistMap} {P1 P2 : LkHeapMap → Prop} :
    ∀ (k1 k2 : Nat) {o eo H Q Hq},
      LkWorklistDropOomSafe Hp P1 k1 o eo H Q Hq →
      LkWorklistDropOomSafe Hp P2 k2 o eo H Q Hq →
      LkWorklistDropOomSafe Hp (fun H' => P1 H' ∧ P2 H') (min k1 k2) o eo H Q Hq := by
  have hChAnd : ∀ {H Hq Q c} {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      LkDecChildOomPost H Hq Hp Q c R1 → LkDecChildOomPost H Hq Hp Q c R2 →
      LkDecChildOomPost H Hq Hp Q c (fun a b d => R1 a b d ∧ R2 a b d) := by
    intro H Hq Q c R1 R2 h1 h2; unfold LkDecChildOomPost at h1 h2 ⊢
    by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
    · simp only [hsc, ↓reduceIte] at h1 h2 ⊢; exact ⟨h1, h2⟩
    · simp only [hsc, ↓reduceIte] at h1 h2 ⊢
      cases hP : Hp c with
      | some _ => rw [hP] at h1 h2; exact ⟨h1, h2⟩
      | none =>
        rw [hP] at h1 h2; cases hH : H c with
        | none => rw [hH] at h1; exact False.elim h1
        | some eo =>
          rw [hH] at h1 h2; by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · simp only [hl, ↓reduceIte] at h1 h2 ⊢; exact ⟨⟨h1.1, h2.1⟩, ⟨h1.2, h2.2⟩⟩
          · simp only [hl] at h1 h2 ⊢; exact ⟨h1, h2⟩
  have hChMono : ∀ {H Hq Q c} {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ a b d, R1 a b d → R2 a b d) → LkDecChildOomPost H Hq Hp Q c R1 →
      LkDecChildOomPost H Hq Hp Q c R2 := by
    intro H Hq Q c R1 R2 hR h; unfold LkDecChildOomPost at h ⊢
    by_cases hsc : c = 0#64 ∨ isTaggedScalar c = true
    · simp only [hsc, ↓reduceIte] at h ⊢; exact hR _ _ _ h
    · simp only [hsc, ↓reduceIte] at h ⊢
      cases hP : Hp c with
      | some _ => rw [hP] at h; exact hR _ _ _ h
      | none =>
        rw [hP] at h; cases hH : H c with
        | none => rw [hH] at h; exact False.elim h
        | some eo =>
          rw [hH] at h; by_cases hl : lkRcIsLastRef eo.hdr.rc = true
          · simp only [hl, ↓reduceIte] at h ⊢; exact ⟨hR _ _ _ h.1, hR _ _ _ h.2⟩
          · simp only [hl] at h ⊢; exact hR _ _ _ h
  have hChsMono : ∀ (cs : List (BitVec 64)) {H Q Hq}
      {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      (∀ a b d, R1 a b d → R2 a b d) → LkDecChildrenOomPost Hp H Q Hq cs R1 →
      LkDecChildrenOomPost Hp H Q Hq cs R2 := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ _ hR h; exact hR _ _ _ h
    | cons _ rest ih => intro _ _ _ _ _ hR h; exact hChMono (fun _ _ _ h' => ih hR h') h
  have hChsAnd : ∀ (cs : List (BitVec 64)) {H Q Hq}
      {R1 R2 : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop},
      LkDecChildrenOomPost Hp H Q Hq cs R1 → LkDecChildrenOomPost Hp H Q Hq cs R2 →
      LkDecChildrenOomPost Hp H Q Hq cs (fun a b d => R1 a b d ∧ R2 a b d) := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ _ h1 h2; exact ⟨h1, h2⟩
    | cons _ rest ih =>
      intro _ _ _ _ _ h1 h2
      exact hChMono (fun _ _ _ ⟨ha, hb⟩ => ih ha hb) (hChAnd h1 h2)
  intro k1; induction k1 with
  | zero =>
    intro k2 o eo H Q Hq h1 h2; simp only [Nat.zero_min, LkWorklistDropOomSafe]
    cases k2 with
    | zero =>
      exact hChsMono _ (fun _ _ _ ⟨⟨hq1, he1, hp1⟩, ⟨_, _, hp2⟩⟩ => ⟨hq1, he1, hp1, hp2⟩)
        (hChsAnd _ h1 h2)
    | succ _ =>
      exact hChsMono _ (fun _ _ _ ⟨⟨hq1, he1, hp1⟩, hbr⟩ => by
        rcases hbr with ⟨_, _, hp2⟩ | ⟨_, _, _, hqEq, _, _⟩
        · exact ⟨hq1, he1, hp1, hp2⟩
        · rw [hq1] at hqEq; cases (List.append_eq_nil_iff.mp hqEq.symm).2) (hChsAnd _ h1 h2)
  | succ k1 ih =>
    intro k2 o eo H Q Hq h1 h2; cases k2 with
    | zero =>
      simp only [Nat.min_zero, LkWorklistDropOomSafe]
      exact hChsMono _ (fun _ _ _ ⟨hbr, ⟨hq2, he2, hp2⟩⟩ => by
        rcases hbr with ⟨_, _, hp1⟩ | ⟨_, _, _, hqEq, _, _⟩
        · exact ⟨hq2, he2, hp1, hp2⟩
        · rw [hq2] at hqEq; cases (List.append_eq_nil_iff.mp hqEq.symm).2) (hChsAnd _ h1 h2)
    | succ k2 =>
      simp only [Nat.succ_min_succ, LkWorklistDropOomSafe]
      exact hChsMono _ (fun _ _ _ ⟨hbr1, hbr2⟩ => by
        rcases hbr1 with ⟨hq1, he1, hp1⟩ | ⟨Q1', nxt1, o1, hq1, ho1, hw1⟩
        · rcases hbr2 with ⟨_, _, hp2⟩ | ⟨_, _, _, hq2, _, _⟩
          · exact Or.inl ⟨hq1, he1, hp1, hp2⟩
          · rw [hq1] at hq2; cases (List.append_eq_nil_iff.mp hq2.symm).2
        · rcases hbr2 with ⟨hq2, _, _⟩ | ⟨Q2', nxt2, o2, hq2, ho2, hw2⟩
          · rw [hq2] at hq1; cases (List.append_eq_nil_iff.mp hq1.symm).2
          · rw [hq1] at hq2
            have hlen : Q1'.length = Q2'.length := by
              have h := congrArg List.length hq2; simp at h; exact h
            have ⟨hQeq, hnxEq⟩ := List.append_inj hq2 hlen
            subst hQeq; injection hnxEq with hnx; subst hnx
            rw [ho1] at ho2; injection ho2 with hoEq; subst hoEq
            exact Or.inr ⟨Q1', nxt1, o1, hq1, ho1, ih k2 hw1 hw2⟩) (hChsAnd _ h1 h2)

private theorem sfStrict_setErr_inc1_sb {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e1' m} {Q : Post []}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (he' : LkLiveObjAtH H e1')
    (hK : ∀ H1 m1, LkHeapExt H H1 → SfStrictTcInvHAt cfg Ψ fvSt H1 R Fr Δ lps k m1 → Q () m1) :
    (if e1' ≠ 0#64 then lkCps lkIncSpec (e1', ()) (fun () m1 => Q () m1) m else Q () m) := by
  by_cases h0 : e1' ≠ 0#64
  · rw [ite_eq_left h0]
    rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
      hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
    let Frest : Mem 64 → Prop :=
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
    refine lkTwoZoneExt_inc_step (F := Frest) (by dsimp only [Frest]; fperm hmem) he'
      fun m1 hm1 => ?_
    have hext := lkHeapExt_of_incAtN H e1'
    have hle := hext.1
    have hSt1 := lkAlgRcState_incAtN_sb hSt he'
    let R_pin' : BitVec 64 → Nat := fun p => R_pin p + rcUnit e1' p
    have hEqR : rcAdd1 (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p +
          rcUnit ngPfx p) + rcFull cfg.R_env R p) e1' =
        (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin' p + rcUnit ngPfx p) +
          rcFull cfg.R_env R p) := by
      funext p; dsimp only [R_pin']; unfold rcAdd1 rcUnit
      by_cases hpe : p = e1' <;> simp [hpe] <;> omega
    have hcs1 := sfUnifiedCachesWf_mono_Rpin (R2 := R_pin') (fun _ => Nat.le_add_right _ _)
      (sfUnifiedCachesWf_mono_on hSt.2.1
        (fun q hq => hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega))
        hle.to_on hcs)
    have hrlp1 :
        dyn.lpP = 1#64 ∨ HeapReach (H.incAtN e1' 1) (rcSupp (fun q => R_pin' q + cfg.R_env q))
          dyn.lpP :=
      hrlp.imp id fun hhr =>
        UnivTcCicEnvWpCacheBase.heapReach_mono_on hle.to_on
          (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_pin'] at hq ⊢; omega) dyn.lpP hhr
    have hmEnv : (lkEnvLiveMemVerCov (H.incAtN e1' 1) cfg.R_env cfg.base.envP cfg.base.envVer
        lkenv ⋆ (LkTwoZoneExtInv cfg.base.rt (H.incAtN e1' 1) LkPersistMap.empty
           (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
         lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
           cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
           dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
         cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
         cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
         lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
         cs.mem cfg.base.st ⋆
         cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
         SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem)) m1 :=
      sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hSt.2.1
        (fun p hp0 => hSt.2.2.2.2.2.2.2 p (by
          unfold rcSupp at hp0 ⊢; dsimp only at hp0 ⊢; unfold rcFull; omega))
        hle.to_on hx) (by dsimp only [Frest] at hm1; fperm hm1)
    have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh =>
      headCell_eq_dyn_sb hmem (hp h hh)
    exact hK (H.incAtN e1' 1) m1 hext
      ⟨⟨hFr, dyn, cs, R_pin', ngPfx, ngIdx, pfxNm, hdisj, hEqR ▸ hSt1, hcs1, hfl, hcompat, hndV,
        liveVLCtxChainWfCastB_mono_on hle (heapClosed_true H) trivial hch,
        liveLpsIn_mono hle hlp, hrlp1, liveNameIn_mono hle hng, by fperm hmEnv⟩,
       fun h hh => by rw [hHeadEq h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv
                      exact ⟨_, by fperm hmEnv⟩⟩
  · rw [ite_eq_right h0]; exact hK H m (LkHeapExt.refl H) hm

private theorem sfStrict_setErr_ext_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k c e1 e2 nm m} {Q : Post []}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (he1 : LkLiveObjAtH H e1) (he2 : LkLiveObjAtH H e2) (hnm : LkLiveObjAtH H nm)
    (hQ : ∀ H' m', LkHeapExt H H' → SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, e1, e2, nm, ()) m Q (fun _ _ _ _ => False) := by
  have hdiagP : ∀ {Ha ma}, SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k ma →
      ∃ err pad d1 d2 dn Rd,
        (lkKernelDiagMem (cfg.base.tc + 72#64) err pad d1 d2 dn ⋆ Rd) ma ∧
        ∀ err' d1' d2' dn' mb,
          (lkKernelDiagMem (cfg.base.tc + 72#64) err' pad d1' d2' dn' ⋆ Rd) mb →
          SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k mb := fun {Ha ma} hma => by
    rcases hma with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
      hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩
    have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh =>
      headCell_eq_dyn_sb hmem (hp h hh)
    refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
      by unfold lkTypeCheckerMem at hmem; fperm hmem, fun e' d1' d2' dn' mb hmb =>
        ⟨⟨hFr, { dyn with err := e', d1 := d1', d2 := d2', dn := dn' }, cs, R_pin, ngPfx, ngIdx,
          pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng,
          by unfold lkTypeCheckerMem; dsimp only; fperm hmb⟩,
         fun h hh => by rw [hHeadEq h hh]; unfold lkLocalCtxMem at hmb; exact ⟨_, by fperm hmb⟩⟩⟩
  have hslotP : ∀ {Ha ma}, SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k ma →
      (∃ old1 R1, (cell64 (cfg.base.tc + 80#64) old1 ⋆ R1) ma ∧
        ∀ v' mb, (cell64 (cfg.base.tc + 80#64) v' ⋆ R1) mb →
          SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k mb) ∧
      (∃ old2 R2, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R2) ma ∧
        ∀ v' mb, (cell64 (cfg.base.tc + 88#64) v' ⋆ R2) mb →
          SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k mb) ∧
      (∃ old3 R3, (cell64 (cfg.base.tc + 96#64) old3 ⋆ R3) ma ∧
        ∀ v' mb, (cell64 (cfg.base.tc + 96#64) v' ⋆ R3) mb →
          SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k mb) := fun {Ha ma} hma => by
    obtain ⟨err, pad, d1, d2, dn, Rd, hdiag, hre⟩ := hdiagP hma
    have ha80 : cfg.base.tc + 72#64 + 8#64 = cfg.base.tc + 80#64 := by rw [BitVec.add_assoc]; rfl
    have ha88 : cfg.base.tc + 72#64 + 16#64 = cfg.base.tc + 88#64 := by rw [BitVec.add_assoc]; rfl
    have ha96 : cfg.base.tc + 72#64 + 24#64 = cfg.base.tc + 96#64 := by rw [BitVec.add_assoc]; rfl
    unfold lkKernelDiagMem at hdiag; rw [ha80, ha88, ha96] at hdiag
    refine ⟨⟨d1, _, by fperm hdiag, fun v' mb hmb => hre err v' d2 dn mb (by
        unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hmb)⟩,
      ⟨d2, _, by fperm hdiag, fun v' mb hmb => hre err d1 v' dn mb (by
        unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hmb)⟩,
      ⟨dn, _, by fperm hdiag, fun v' mb hmb => hre err d1 d2 v' mb (by
        unfold lkKernelDiagMem; rw [ha80, ha88, ha96]; fperm hmb)⟩⟩
  have hliveUp : ∀ {Ha Hb : LkHeapMap} {x : BitVec 64},
      LkHeapExt Ha Hb → LkLiveObjAtH Ha x → LkLiveObjAtH Hb x := fun he hx =>
    lkLiveObjAtH_mono_on he.1 trivial hx
  let kNm : Mem 64 → Prop := fun m5 =>
    if nm ≠ 0#64 then
      lkIncSpec (nm, ()) m5
        (fun () m6 => ∃ oldN R6, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R6) m6 ∧
          ∀ m7, (cell64 (cfg.base.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
        (fun _ _ _ _ => False)
    else Q () m5
  let kE2 : Mem 64 → Prop := fun m3 =>
    if e2 ≠ 0#64 then
      lkIncSpec (e2, ()) m3
        (fun () m4 => ∃ old2 R4, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R4) m4 ∧
          ∀ m5, (cell64 (cfg.base.tc + 88#64) e2 ⋆ R4) m5 → kNm m5)
        (fun _ _ _ _ => False)
    else kNm m3
  have doNm : ∀ {Hb mb}, LkHeapExt H Hb → SfStrictTcInvHAt cfg Ψ fvSt Hb R Fr Δ lps k mb →
      kNm mb := fun {Hb mb} heB hmB => by
    dsimp only [kNm]; by_cases hnm0 : nm ≠ 0#64
    · rw [ite_eq_left hnm0]
      have hInc := sfStrict_setErr_inc1_sb hmB (hliveUp heB hnm)
        (Q := fun () m6 => ∃ oldN R6, (cell64 (cfg.base.tc + 96#64) oldN ⋆ R6) m6 ∧
          ∀ m7, (cell64 (cfg.base.tc + 96#64) nm ⋆ R6) m7 → Q () m7)
        fun H6 m6 he6 hm6 => by
          obtain ⟨_, _, oldN, R6, h6, hupd6⟩ := hslotP hm6
          exact ⟨oldN, R6, h6, fun m7 hm7 => hQ H6 m7 (heB.trans he6) (hupd6 nm m7 hm7)⟩
      rw [ite_eq_left hnm0] at hInc; exact hInc
    · rw [ite_eq_right hnm0]; exact hQ Hb mb heB hmB
  have doE2 : ∀ {Ha ma}, LkHeapExt H Ha → SfStrictTcInvHAt cfg Ψ fvSt Ha R Fr Δ lps k ma →
      kE2 ma := fun {Ha ma} heA hmA => by
    dsimp only [kE2]; by_cases he20 : e2 ≠ 0#64
    · rw [ite_eq_left he20]
      have hInc := sfStrict_setErr_inc1_sb hmA (hliveUp heA he2)
        (Q := fun () m4 => ∃ old2 R4, (cell64 (cfg.base.tc + 88#64) old2 ⋆ R4) m4 ∧
          ∀ m5, (cell64 (cfg.base.tc + 88#64) e2 ⋆ R4) m5 → kNm m5)
        fun H4 m4 he4 hm4 => by
          obtain ⟨_, ⟨old2, R4, h4, hupd4⟩, _⟩ := hslotP hm4
          exact ⟨old2, R4, h4, fun m5 hm5 => doNm (heA.trans he4) (hupd4 e2 m5 hm5)⟩
      rw [ite_eq_left he20] at hInc; exact hInc
    · rw [ite_eq_right he20]; exact doNm heA hmA
  obtain ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, hre⟩ := hdiagP hm
  refine ⟨curErr, curPad, curE1, curE2, curNm, Rd, hdiag, ?_⟩
  by_cases herr : curErr ≠ 0#32
  · rw [ite_eq_left herr]; exact hQ H m (LkHeapExt.refl H) hm
  · rw [ite_eq_right herr]; intro m1 hm1
    have hm1At := hre c curE1 curE2 curNm m1 hm1
    by_cases he10 : e1 ≠ 0#64
    · rw [ite_eq_left he10]
      have hInc := sfStrict_setErr_inc1_sb hm1At he1
        (Q := fun () m2 => ∃ old1 R2, (cell64 (cfg.base.tc + 80#64) old1 ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.base.tc + 80#64) e1 ⋆ R2) m3 → kE2 m3)
        fun H2 m2 he2' hm2 => by
          obtain ⟨⟨old1, R2, h2, hupd2⟩, _, _⟩ := hslotP hm2
          exact ⟨old1, R2, h2, fun m3 hm3 => doE2 he2' (hupd2 e1 m3 hm3)⟩
      rw [ite_eq_left he10] at hInc; exact hInc
    · rw [ite_eq_right he10]; exact doE2 (LkHeapExt.refl H) hm1At

private theorem ctor1_u64_wf_cs_sb (c0 val : BitVec 64) (tag : Nat) (htag : tag ≤ lkMaxCtorTag)
    {cap : Nat} (h24 : 24 ≤ cap) (hcap : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 1 8, cap := cap, pay := .ctor [c0] (scalarToBytes i64 val) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧ eo.hdr.rc ≠ 0#32 ∧
      eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 1 := by
  dsimp only
  have hlt256 : tag < 256 := Nat.lt_of_le_of_lt htag (by decide)
  have hlen8 : (scalarToBytes i64 val).length = 8 := scalarToBytes_length i64 val
  have htagN : (lkMkCtorHdr tag 1 8).tag.toNat = tag := by
    unfold lkMkCtorHdr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt256]
  have hothN : (lkMkCtorHdr tag 1 8).other.toNat = 1 := by unfold lkMkCtorHdr; rfl
  have hcsN : (lkMkCtorHdr tag 1 8).csSz.toNat = 24 := by unfold lkMkCtorHdr; rfl
  have hrcNe : (lkMkCtorHdr tag 1 8).rc ≠ 0#32 := by
    unfold lkMkCtorHdr; exact (by decide : (1#32 : BitVec 32) ≠ 0#32)
  refine ⟨⟨by rw [htagN]; exact htag, by simp [hothN],
      by unfold lkMaxCtorNumObjs; simp only [List.length_singleton]; decide,
      by rw [List.length_singleton, hlen8]; omega, hcap⟩,
    fun objs sc hpay => by cases hpay; simp [hcsN, hlen8]; exact h24,
    hrcNe, htagN, hothN⟩

private theorem ctor1_u64_pay_atPtr_sb (p c0 val : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [c0] (scalarToBytes i64 val)).atPtr p cap =
    (cell64 (p + 8#64) c0 ⋆ cell64 (p + 16#64) val ⋆ region (p + 24#64) (cap - 24)) := by
  funext m
  have hlen8 : (scalarToBytes i64 val).length = 8 := scalarToBytes_length i64 val
  have hbytes : bytes (p + 16#64) (scalarToBytes i64 val) = cell64 (p + 16#64) val := rfl
  simp only [LkObjPayload.atPtr, array64, List.length_singleton, hlen8]
  rw [show p + BitVec.ofNat 64 (8 + 1 * 8) = p + 16#64 from rfl,
    show p + BitVec.ofNat 64 (8 + 1 * 8 + 8) = p + 24#64 from rfl, hbytes, sep_emp]

private theorem lkAlgRcState_alloc_steal1_sb {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {u p : BitVec 64} {eo : LkHeapObj}
    (hSt : LkAlgRcState M H (rcAdd1 R u)) (huLive : LkLiveObjAtH H u)
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hfresh : H p = none)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = [u])
    (hnonMpz : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c) (heoCs : LkObjCsSzWf eo)
    (hExprP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e) :
    LkAlgRcState M (H.insert p eo) (rcAdd1 R p) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have huNe : u ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hpns huLive
  have hRlive : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R u q hq)
  have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; exact ⟨hp0, hpns⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
  have hchLive : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc => by
    rw [hch] at hc; simp only [List.mem_singleton] at hc; subst hc; exact huLive
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    lkLiveObjAtH_mono_on hle trivial hq
  have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact hup c (hchLive c hc)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hSt.2.1 q o hq c hc)
  have htc' : LkHeapTcWf M (H.insert p eo) :=
    lkHeapTcWf_of_fresh_insert hSt.2.2.1 hfresh hp0 hpns hnonMpz hchLive hExprP
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hp => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact absurd hp (hnonMpz a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.1 q o a s d ls c hq hp
  have hmpzB' : LkHeapMpzBoundWf (H.insert p eo) := fun q o a s d ls c hq hp => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact absurd hp (hnonMpz a s d ls c)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact hSt.2.2.2.2.1 q o a s d ls c hq hp
  have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact heoCs
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.2.2.1 q o hq
  obtain ⟨addrs, hacc⟩ := hSt.2.2.2.2.2.2.1
  have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R p) :=
    ⟨p :: addrs, lkRcAcc_alloc_steal1 hacc hSt.2.1 hRlive hp0 hpns hfresh hrc1 hch huNe⟩
  have hRlive' : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
    by_cases hqp : q = p
    · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
    · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
      exact hup q (hRlive q hq)
  exact ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩

private theorem lkExprSortData_eq_sb {uE : LkLevel} (hb : uE.DepthBounded) :
    lkExprSortData uE.data = (LkExpr.sort uE).data := by
  have hi := lkLevel_data_invariant uE hb
  dsimp only [lkExprSortData, LkExpr.data]
  rw [hi.1, hi.2.1]; cases uE.structHasMVar <;> cases uE.structHasParam <;> rfl

private theorem lkLevelSuccData_eq_sb {uE : LkLevel} (_hb : uE.DepthBounded)
    (hlt : uE.structDepth + 1 ≤ lkLevelMaxDepth) :
    lkLevelSuccData uE.data = (LkLevel.succ uE).data ∧ (LkLevel.succ uE).DepthBounded :=
  ⟨rfl, hlt⟩

private theorem liveExprIn_insert_tag1_or_3_sb {M : Nat} {H : LkHeapMap} {p : BitVec 64}
    {eo : LkHeapObj} (htag : eo.hdr.tag.toNat = 1 ∨ eo.hdr.tag.toNat = 3)
    {e : LkExpr} (he : LiveExprIn (H.insert p eo) p e) :
    lkMDataDepth e ≤ M ∧ LkExprEmptyMData e := by
  have hBad : ∀ {t : Nat} {os sc}, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc →
      t ≠ 1 → t ≠ 3 → False := fun hc h1 h3 => by
    rcases hc with ⟨_, _, ⟨o', ho', ht', _, _⟩ | ⟨_, hp', _⟩⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
      rcases htag with h | h <;> omega
    · cases hp'
  cases e with
  | fvar _ | sort _ => exact ⟨Nat.zero_le _, trivial⟩
  | bvar _ | mvar _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))

private theorem lkAlgRcState_of_decDrop_sb {M : Nat} {H H' : LkHeapMap} {R : BitVec 64 → Nat}
    {o : BitVec 64} (hSt : LkAlgRcState M H (rcAdd1 R o))
    (hPost : LkRcDropPost H R H') : LkAlgRcState M H' R := by
  obtain ⟨hwf', hnd', hrc', hsub, hleRc⟩ := hPost
  have hleRev : H' ⊆_heap H := fun p o' _ hp' =>
    let ⟨o0, ho0, hp1, ht1, ho1, hcs1, _⟩ := hsub p o' hp'
    ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
  have htc' : LkHeapTcWf M H' :=
    ⟨fun p o' a s d ls c hp' hpy =>
      let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'; hSt.2.2.1.1 p o0 a s d ls c ho0 (hpEq ▸ hpy),
     hnd', fun p e he => hSt.2.2.1.2.2 p e (liveExprIn_mono hleRev he)⟩
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf H' := fun p o' a s d ls c hp' hpy =>
    let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'; hSt.2.2.2.1 p o0 a s d ls c ho0 (hpEq ▸ hpy)
  have hmpzB' : LkHeapMpzBoundWf H' := fun p o' a s d ls c hp' hpy =>
    let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'; hSt.2.2.2.2.1 p o0 a s d ls c ho0 (hpEq ▸ hpy)
  have hcs' : ∀ p o', H' p = some o' → LkObjCsSzWf o' := fun p o' hp' os sc hpy =>
    let ⟨o0, ho0, hpEq, _, _, hcsEq, hcapEq⟩ := hsub p o' hp'
    by have h0 := hSt.2.2.2.2.2.1 p o0 ho0 os sc (hpEq ▸ hpy); rw [hcsEq, hcapEq]; exact h0
  have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH H' p := fun p hp =>
    lkLiveObjAtH_mono_on hleRc (TwoZoneReach.root hp)
      (hSt.2.2.2.2.2.2.2 p (rcSupp_sub_add1 R o p hp))
  exact ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩

private theorem lkAlgRcState_decShared_sb {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {o : BitVec 64} {eo : LkHeapObj}
    (hSt : LkAlgRcState M H (rcAdd1 R o)) (heo : H o = some eo)
    (hnf : lkRcIsLastRef eo.hdr.rc = false) :
    LkAlgRcState M (H.decSharedAt o) R := by
  have hle := lkHeapLe_of_decSharedAt H o
  have hsub : ∀ p o', H.decSharedAt o p = some o' → ∃ o0, H p = some o0 ∧
      o'.pay = o0.pay ∧ o'.hdr.tag = o0.hdr.tag ∧ o'.hdr.other = o0.hdr.other ∧
      o'.hdr.csSz = o0.hdr.csSz ∧ o'.cap = o0.cap := fun p o' hp' => by
    unfold LkHeapMap.decSharedAt at hp'; rw [heo] at hp'
    by_cases hpo : p = o
    · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp'; subst hp'
      have hf : (lkDecRc1 eo.hdr).tag = eo.hdr.tag ∧ (lkDecRc1 eo.hdr).other = eo.hdr.other ∧
          (lkDecRc1 eo.hdr).csSz = eo.hdr.csSz := by
        unfold lkDecRc1; split <;> (try split) <;> exact ⟨rfl, rfl, rfl⟩
      exact ⟨eo, heo, rfl, hf.1, hf.2.1, hf.2.2, rfl⟩
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; exact ⟨o', hp', rfl, rfl, rfl, rfl, rfl⟩
  have hleRev : H.decSharedAt o ⊆_heap H := fun p o' _ hp' =>
    let ⟨o0, ho0, hp1, ht1, ho1, hcs1, _⟩ := hsub p o' hp'
    ⟨o0, ho0, hp1.symm, ht1.symm, ho1.symm, hcs1.symm⟩
  have hwf' : LkHeapWf (H.decSharedAt o) := fun p o' hp' =>
    let ⟨o0, ho0, _⟩ := hsub p o' hp'; hSt.1 p o0 ho0
  have hnd' : LkHeapNoDanglingH (H.decSharedAt o) := fun p o' hp' c hc =>
    let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'
    lkLiveObjAtH_mono_on hle trivial (hSt.2.1 p o0 ho0 c (hpEq ▸ hc))
  have htc' : LkHeapTcWf M (H.decSharedAt o) :=
    ⟨fun p o' a s d ls c hp' hpy =>
      let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'; hSt.2.2.1.1 p o0 a s d ls c ho0 (hpEq ▸ hpy),
     hnd', fun p e he => hSt.2.2.1.2.2 p e (liveExprIn_mono hleRev he)⟩
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.decSharedAt o) :=
    fun p o' a s d ls c hp' hpy =>
      let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'; hSt.2.2.2.1 p o0 a s d ls c ho0 (hpEq ▸ hpy)
  have hmpzB' : LkHeapMpzBoundWf (H.decSharedAt o) := fun p o' a s d ls c hp' hpy =>
    let ⟨o0, ho0, hpEq, _⟩ := hsub p o' hp'; hSt.2.2.2.2.1 p o0 a s d ls c ho0 (hpEq ▸ hpy)
  have hcs' : ∀ p o', H.decSharedAt o p = some o' → LkObjCsSzWf o' := fun p o' hp' os sc hpy =>
    let ⟨o0, ho0, hpEq, _, _, hcsEq, hcapEq⟩ := hsub p o' hp'
    by have h0 := hSt.2.2.2.2.2.1 p o0 ho0 os sc (hpEq ▸ hpy); rw [hcsEq, hcapEq]; exact h0
  obtain ⟨addrs, hacc⟩ := hSt.2.2.2.2.2.2.1
  have hRlive' : ∀ p, rcSupp R p → LkLiveObjAtH (H.decSharedAt o) p := fun p hp =>
    lkLiveObjAtH_mono_on hle trivial (hSt.2.2.2.2.2.2.2 p (rcSupp_sub_add1 R o p hp))
  exact ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', ⟨addrs, lkRcAcc_dec_shared hacc heo hnf⟩, hRlive'⟩

private theorem sfStrict_repack_leOn_sb {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R' A F Δ lps k}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName} {m m' : Mem 64}
    (hFr : LkExtFramed A F) (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hndH : LkHeapNoDanglingH H)
    (hRlive : ∀ q, rcSupp (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p +
      rcUnit ngPfx p) + rcFull cfg.R_env R' p) q → LkLiveObjAtH H q)
    (hcs : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H R_pin cs)
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head)
    (hleTot : LkHeapLeOn (HeapReach H (rcSupp (fun p => (rcUnit dyn.head p +
      sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R' p))) H H')
    (hSt' : LkAlgRcState cfg.base.M H' (fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p +
      R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R' p))
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ F) m') :
    SfStrictTcBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' ∧
    (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') := by
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R' p
  have hleCs : LkHeapLeOn (HeapReach H (rcSupp (fun q => sfTcCachesMapRc cs q + R_pin q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; omega)
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hleCs hcs
  have hheadR : HeapReach H (rcSupp R_tot) dyn.head :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hch' := liveVLCtxChainWfCastB_mono_on hleTot (heapClosed_reach H _) hheadR hch
  have hngR : HeapReach H (rcSupp R_tot) ngPfx :=
    TwoZoneReach.root (by
      unfold rcSupp; dsimp only [R_tot, R_loc]; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  have hng' := liveNameIn_mono_on hleTot (heapClosed_reach H _) hngR hng
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hfpPinEnv : UnivTcWhnfDeepWpBase.LiveFootprint H
      (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    let h := liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
    ⟨h.2, h.1⟩
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hhr
    · cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hhr hlp
  have hrlp' :
      dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPinEnv hlePinEnv
        (fun _ hp0 => TwoZoneReach.root hp0) dyn.lpP hhr
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hleTot.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_tot, R_loc] at hq ⊢; unfold rcFull; omega)
  have hmEnv : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
         dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp0 => hRlive p (by
        unfold rcSupp at hp0 ⊢; dsimp only at hp0 ⊢; unfold rcFull; omega))
      hleEnv hx) (by fperm hm')
  refine ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV, hch',
    hlp', hrlp', hng', by fperm hmEnv⟩, fun h hc => ?_⟩
  rw [hHeadM h hc]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv; exact ⟨_, by fperm hmEnv⟩

private theorem sfStrict_dec_core_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k o m} {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R o) Fr Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q r m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Frest) m := by dsimp only [Frest]; fperm hmem
  have hEqIn : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R o) p) = rcAdd1 R_tot o := by
    funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, rcAdd1]; omega
  have hStIn : LkAlgRcState cfg.base.M H (rcAdd1 R_tot o) := hEqIn ▸ hSt
  have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hStIn.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_tot o q hq)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_sb hmem
  have hSubReach : ∀ q, sfRcReach cfg H R q → HeapReach H (rcSupp R_tot) q :=
    heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot] at hq ⊢; omega
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hSt.1 0#64 eo ho).1 rfl)
        · rw [(hSt.1 o eo ho).2] at hsc; cases hsc
    have hEqH : H.decSharedAt o = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (hskip.elim Or.inl (Or.inr ∘ Or.inl))
      fun m' hm' => ?_
    rw [hEqH] at hm'
    have hSt' : LkAlgRcState cfg.base.M H R_tot :=
      ⟨hStIn.1, hStIn.2.1, hStIn.2.2.1, hStIn.2.2.2.1, hStIn.2.2.2.2.1, hStIn.2.2.2.2.2.1,
       lkRcInv_weaken_R (rc_le_add1 R_tot o) hStIn.2.2.2.2.2.2.1, hRtotLive⟩
    obtain ⟨hb', hPres⟩ := sfStrict_repack_leOn_sb hFr hdisj hStIn.2.1 hRtotLive hcs hfl hcompat
      hndV hch hlp hrlp hng hHeadM (LkHeapLeOn.refl _ H) hSt'
      (by dsimp only [Frest] at hm'; fperm hm')
    exact hQ (0#32, ()) H m' (LkHeapLeOn.refl _ H) ⟨hb', headPin_preserve_sb hp hPres⟩
  · have hoLive : LkLiveObjAtH H o := hStIn.2.2.2.2.2.2.2 o (rcAdd1_self_pos R_tot o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hStIn.2.2.2.2.2.2.1
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdropRc := lkRcAcc_drop_oom_safe hStIn.1 hStIn.2.1 hacc heo hlast
      refine lkTwoZoneExt_dec_free_step hExtFr hmTZ heo hlast hdropRc fun H' m' hPost hm' => ?_
      have hSt' := lkAlgRcState_of_decDrop_sb hStIn hPost
      obtain ⟨hb', hPres⟩ := sfStrict_repack_leOn_sb hFr hdisj hStIn.2.1 hRtotLive hcs hfl hcompat
        hndV hch hlp hrlp hng hHeadM hPost.2.2.2.2 hSt' (by dsimp only [Frest] at hm'; fperm hm')
      exact hQ (1#32, ()) H' m' (hPost.2.2.2.2.anti hSubReach) ⟨hb', headPin_preserve_sb hp hPres⟩
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
        fun m' hm' => ?_
      have hSt' := lkAlgRcState_decShared_sb hStIn heo hnf
      obtain ⟨hb', hPres⟩ := sfStrict_repack_leOn_sb hFr hdisj hStIn.2.1 hRtotLive hcs hfl hcompat
        hndV hch hlp hrlp hng hHeadM hle.to_on hSt' (by dsimp only [Frest] at hm'; fperm hm')
      exact hQ (0#32, ()) (H.decSharedAt o) m' hle.to_on ⟨hb', headPin_preserve_sb hp hPres⟩

private theorem sfStrict_dec_stuck_spec {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k o m} {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hStuck : LkAllStuck H) (ho : LkLiveObjAtH H o)
    (hQ : ∀ r m', SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m' → Q r m') :
    lkDecExtCoreSpec (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  have hnf : LkDecNonFreeAt H o := by
    rcases ho with rfl | hsc | ⟨eo, heo⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨eo, heo, by rw [hStuck o eo trivial heo]; decide⟩)
  have hEqH : H.decSharedAt o = H := by
    rcases ho with rfl | hsc | ⟨eo, heo⟩
    · have hnone : H 0#64 = none := by
        cases h : H 0#64 with | none => rfl | some e => exact False.elim ((hSt.1 0#64 e h).1 rfl)
      unfold LkHeapMap.decSharedAt; rw [hnone]
    · have hnone : H o = none := by
        cases h : H o with | none => rfl | some e => rw [(hSt.1 o e h).2] at hsc; cases hsc
      unfold LkHeapMap.decSharedAt; rw [hnone]
    · funext q; unfold LkHeapMap.decSharedAt; rw [heo]
      have hdec : lkDecRc1 eo.hdr = eo.hdr := by
        unfold lkDecRc1; simp [hStuck o eo trivial heo, lkRcStuckSt, lkRcStickyDrop]
      by_cases hqo : q = o
      · subst hqo; simp [LkHeapMap.insert, hdec, heo]
      · simp [LkHeapMap.insert, hqo]
  refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ hnf fun m' hm' => ?_
  rw [hEqH] at hm'
  obtain ⟨hb', hPres⟩ := hRepack R H m' (LkHeapLeOn.refl _ H) hSt hm'
  exact hQ (0#32, ()) m' ⟨hb', headPin_preserve_sb hp hPres⟩

public section

/-! ## 1. ALL `16/16` `SfAssemblyCicRcBoundary` Discharges (`sfFullCompiledTcEnv Ψ`, `0` `Γrem`) -/

/-- **Boundary 1/16a (`inc_ok`, exact-RC):** real compiled `lk_inc` on `SfStrictTcInvHAt`
(`R ↦ rcAdd1 R o`, unconditional `LkHeapExt H (H.incAtN o 1)` & `BorrowStepH`, `0` `Γrem`!). -/
theorem sfStrict_inc_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R S Fr Δ lps k o m} {Q : Post []}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (_hfp : LiveFootprint H S) (ho : LkLiveObjAtH H o)
    (hQ : ∀ H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (rcAdd1 R o) Fr Δ lps k m' → Q () m') :
    sfFullCompiledTcEnv Ψ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  refine lkTwoZoneExt_inc_step hmTZ ho fun m' hm' => ?_
  have hext := lkHeapExt_of_incAtN H o
  have hSt' : LkAlgRcState cfg.base.M (H.incAtN o 1)
      (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R o) p) :=
    rcAdd1_eq_sb R_loc cfg.R_env R o ▸ lkAlgRcState_incAtN_sb hSt ho
  obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R o) (H.incAtN o 1) m' hext.1.to_on hSt' hm'
  exact hQ (H.incAtN o 1) m' hext (borrowStepH_of_heapExt hext) ⟨hb', headPin_preserve_sb hp hPres⟩

/-- **Boundary 1/16b (`inc_ok` + `FreshOwnedH`):** under `StuckSubgraphH H o` (e.g. `LkAllStuck H`),
`sfStrict_inc_ok` discharges verbatim `SfAssemblyCicRcBoundary.inc_ok` (`BorrowStepH` +
`FreshOwnedH`) directly on `SfStrictTcInvH` (`0` `Γrem`!). -/
theorem sfStrict_inc_freshOwned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k o m} {Q : Post []}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (_hfp : LiveFootprint H S) (ho : LkLiveObjAtH H o) (hStuck : StuckSubgraphH H o)
    (hQ : ∀ H' m', BorrowStepH S H H' → FreshOwnedH H H' S o →
      SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' → Q () m') :
    sfFullCompiledTcEnv Ψ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  have hFrO := freshOwnedH_of_incAtN_stuck (S := S) hStuck
  obtain ⟨hb, hp⟩ := hat
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.inc_has
  refine lkTwoZoneExt_inc_step hmTZ ho fun m' hm' => ?_
  have hext := lkHeapExt_of_incAtN H o
  have hSt' : LkAlgRcState cfg.base.M (H.incAtN o 1)
      (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R o) p) :=
    rcAdd1_eq_sb R_loc cfg.R_env R o ▸ lkAlgRcState_incAtN_sb hSt ho
  obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R o) (H.incAtN o 1) m' hext.1.to_on hSt' hm'
  exact hQ (H.incAtN o 1) m' hFrO.1 hFrO ⟨fvSt, rcAdd1 R o, hb', headPin_preserve_sb hp hPres⟩

/-- **Boundary 2/16a (`dec_drop_ok`, exact-RC `SfStrictTcOwned [o]`):** unconditional OOM-safe real
compiled `lk_dec` (`rcAdd1 R o ↦ R`, **ZERO `LkDecDropSafe`**, **ZERO `LkAllStuck`**, `0` `Γrem`!).
-/
theorem sfStrict_dec_drop_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k o m} {Q : Post [i32]}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R o) Fr Δ lps k m)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q r m') :
    sfFullCompiledTcEnv Ψ "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False) :=
  sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt _ _ _ _
    (sfStrict_dec_core_spec hm hQ)

/-- **Boundary 2/16b (`dec_drop_ok` + `LkDecStep`):** on `SfStrictTcOwned [o]` + `LkDecDropSafe`,
fires real compiled `lk_dec` returning BOTH `LkDecStep S o H H'` AND `SfStrictTcInvH` (`0` `Γrem`!).
-/
theorem sfStrict_dec_drop_owned_step_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k o m} {Q : Post [i32]}
    (hm : SfStrictTcOwned cfg Ψ H Fr Δ lps k [o] m)
    (_hfp : LiveFootprint H S) (hDrop : LkDecDropSafe H S o)
    (hQ : ∀ r H' m', LkDecStep S o H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' → Q r m') :
    sfFullCompiledTcEnv Ψ "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩ := hm
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hmTZ : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Frest) m := by dsimp only [Frest]; fperm hmem
  have hEqIn : (fun p => R_loc p + rcFull cfg.R_env (rcAddList R [o]) p) = rcAdd1 R_tot o := by
    funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, rcAddList, rcAdd1]; omega
  have hStIn : LkAlgRcState cfg.base.M H (rcAdd1 R_tot o) := hEqIn ▸ hSt
  have hRtotLive : ∀ q, rcSupp R_tot q → LkLiveObjAtH H q := fun q hq =>
    hStIn.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R_tot o q hq)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_sb hmem
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  by_cases hskip : o = 0#64 ∨ isTaggedScalar o = true
  · have hnone : H o = none := by
      cases ho : H o with
      | none => rfl
      | some eo =>
        rcases hskip with rfl | hsc
        · exact False.elim ((hStIn.1 0#64 eo ho).1 rfl)
        · rw [(hStIn.1 o eo ho).2] at hsc; cases hsc
    have hEqH : H.decSharedAt o = H := by unfold LkHeapMap.decSharedAt; rw [hnone]
    refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (hskip.elim Or.inl (Or.inr ∘ Or.inl))
      fun m' hm' => ?_
    rw [hEqH] at hm'
    have hSt' : LkAlgRcState cfg.base.M H R_tot :=
      ⟨hStIn.1, hStIn.2.1, hStIn.2.2.1, hStIn.2.2.2.1, hStIn.2.2.2.2.1, hStIn.2.2.2.2.2.1,
       lkRcInv_weaken_R (rc_le_add1 R_tot o) hStIn.2.2.2.2.2.2.1, hRtotLive⟩
    obtain ⟨hb', hPres⟩ := sfStrict_repack_leOn_sb hFr hdisj hStIn.2.1 hRtotLive hcs hfl hcompat
      hndV hch hlp hrlp hng hHeadM (LkHeapLeOn.refl _ H) hSt'
      (by dsimp only [Frest] at hm'; fperm hm')
    have hStep0 : LkDecStep S o H H :=
      ⟨LkHeapLeOn.refl S H, fun _ _ _ h1 h2 => (by rw [h1] at h2; cases h2; rfl),
       fun _ _ h _ => h, fun _ h _ => (by rw [hnone] at h; cases h), fun _ _ h _ => h⟩
    exact hQ (0#32, ()) H m' hStep0 ⟨fvSt, R, hb', headPin_preserve_sb hp hPres⟩
  · have hoLive : LkLiveObjAtH H o := hStIn.2.2.2.2.2.2.2 o (rcAdd1_self_pos R_tot o)
    obtain ⟨eo, heo⟩ : ∃ eo, H o = some eo := by
      rcases hoLive with rfl | hsc | h
      · exact absurd (Or.inl rfl) hskip
      · exact absurd (Or.inr hsc) hskip
      · exact h
    obtain ⟨addrs, hacc⟩ := hStIn.2.2.2.2.2.2.1
    by_cases hlast : lkRcIsLastRef eo.hdr.rc = true
    · have hdropRc := lkRcAcc_drop_oom_safe hStIn.1 hStIn.2.1 hacc heo hlast
      have hdropS : ∃ steps2, LkWorklistDropOomSafe LkPersistMap.empty (LkDecStep S o H) steps2
          o eo (H.erase o) [] LkHeapMap.empty := by
        rcases hDrop with h0 | hsc | ⟨obj, hobj, hgt⟩ | ⟨eo2, steps2, heo2, _, hw2⟩
        · exact absurd (Or.inl h0) hskip
        · exact absurd (Or.inr hsc) hskip
        · rw [heo] at hobj; cases hobj
          have hnl := UnivTcDefEqDeltaWpRc.lkRcGt_not_lastRef (Nat.le_refl 1) hgt
          rw [hlast] at hnl; cases hnl
        · rw [heo] at heo2; cases heo2; exact ⟨steps2, hw2⟩
      obtain ⟨steps2, hwS⟩ := hdropS
      refine lkTwoZoneExt_dec_free_step hExtFr hmTZ heo hlast
        (lkWorklistDropOomSafe_and_sb _ steps2 hdropRc hwS) fun H' m' ⟨hPost, hStep⟩ hm' => ?_
      have hSt' := lkAlgRcState_of_decDrop_sb hStIn hPost
      obtain ⟨hb', hPres⟩ := sfStrict_repack_leOn_sb hFr hdisj hStIn.2.1 hRtotLive hcs hfl hcompat
        hndV hch hlp hrlp hng hHeadM hPost.2.2.2.2 hSt' (by dsimp only [Frest] at hm'; fperm hm')
      exact hQ (1#32, ()) H' m' hStep ⟨fvSt, R, hb', headPin_preserve_sb hp hPres⟩
    · have hnf : lkRcIsLastRef eo.hdr.rc = false := Bool.eq_false_iff.mpr hlast
      have hle := lkHeapLe_of_decSharedAt H o
      refine lkTwoZoneExt_dec_nonfree_step hExtFr hmTZ (Or.inr (Or.inr ⟨eo, heo, hnf⟩))
        fun m' hm' => ?_
      have hSt' := lkAlgRcState_decShared_sb hStIn heo hnf
      obtain ⟨hb', hPres⟩ := sfStrict_repack_leOn_sb hFr hdisj hStIn.2.1 hRtotLive hcs hfl hcompat
        hndV hch hlp hrlp hng hHeadM hle.to_on hSt' (by dsimp only [Frest] at hm'; fperm hm')
      have hStep : LkDecStep S o H (H.decSharedAt o) := by
        have hEqIns : H.decSharedAt o = H.insert o { eo with hdr := lkDecRc1 eo.hdr } := by
          unfold LkHeapMap.decSharedAt; rw [heo]
        rw [hEqIns]
        have hgt1 : lkRcGt 1 eo.hdr.rc := by
          rcases hacc.2.2 o eo heo with hsk | ⟨_, hpos, hub⟩
          · exact Or.inr hsk
          · have hne1 : eo.hdr.rc ≠ 1#32 := fun h1 => hlast (by simp [lkRcIsLastRef, h1])
            exact Or.inl ⟨by
              have : eo.hdr.rc.toNat ≠ 1 := fun ht => hne1 (BitVec.eq_of_toNat_eq ht); omega, hub⟩
        exact lkDecStep_of_shared heo hgt1
      exact hQ (0#32, ()) (H.decSharedAt o) m' hStep ⟨fvSt, R, hb', headPin_preserve_sb hp hPres⟩

/-- **Boundary 2/16c (`dec_drop_ok`, `LkAllStuck`):** under `LkAllStuck H`, real compiled `lk_dec`
discharges verbatim `SfAssemblyCicRcBoundary.dec_drop_ok` on `SfStrictTcInvH` (`0`
`SfStrictTcOwned`, `0` `Γrem`!). -/
theorem sfStrict_dec_drop_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k o m} {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (_hfp : LiveFootprint H S) (hDrop : LkDecDropSafe H S o)
    (hQ : ∀ r H' m', LkDecStep S o H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' → Q r m') :
    sfFullCompiledTcEnv Ψ "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hDecExt
  exact sfStrict_dec_stuck_spec hat hStuck (lkDecDropSafe_liveObjAt hDrop) fun r m' hat' =>
    hQ r H m' (lkDecStep_of_allStuck_noop hStuck) hat'.to_invH

/-- **Boundary 3/16 (`checkLevel_ok`, 100% VERBATIM!):** real compiled `lk_tc_check_level`
directly on `SfStrictTcInvH` with **0 extra hyps** and **`0` `Γrem`**! -/
theorem sfStrict_checkLevel_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k u uE m} {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (_hfp : LiveFootprint H S) (hu : LiveLevelIn H u uE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_check_level" t2 [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩ := hm
  have hlpNe : dyn.lpP ≠ 0#64 := by
    cases lps with
    | nil => rw [hlp]; decide
    | cons _ _ => rcases hlp with ⟨_, _, hc, _, _⟩; exact hc.1
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hHeadEq : ∀ h, Fr.headPin = some h → h = dyn.head := fun h hh =>
    headCell_eq_dyn_sb hmem (hp h hh)
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hChkLvl
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  rw [ite_eq_right hlpNe]
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, _,
    by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  refine ⟨cfg.base.rtNe, H, uE, lps, allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, hSt.2.2.1.1,
    hSt.2.2.2.2.2.1, hu, hlp, hExtFr, by dsimp only [Frest]; fperm hmem,
    fun undef m1 h0 hne hm1 => ?_⟩
  have hm1At : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m1 :=
    ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp,
      hng, by dsimp only [Frest] at hm1; fperm hm1⟩,
     fun h hh => by
       rw [hHeadEq h hh]; dsimp only [Frest] at hm1; unfold lkTypeCheckerMem lkLocalCtxMem at hm1
       exact ⟨_, by fperm hm1⟩⟩
  dsimp only
  by_cases hu0 : undef = 0#64
  · rw [ite_eq_left hu0]
    exact hQ 1#32 H m1 (borrowStepH_refl S H) hm1At.to_invH fun _ =>
      lkLevelToVLevel_of_paramsIn (h0 hu0)
  · rw [ite_eq_right hu0]
    have hfail : ∀ c e1 e2 nm, LkLiveObjAtH H e1 → LkLiveObjAtH H e2 → LkLiveObjAtH H nm →
        lkCps lkTcSetErrSpec (cfg.base.tc, c, e1, e2, nm, ()) (fun () m2 => Q (0#32, ()) m2) m1 :=
      fun c e1 e2 nm h1 h2 h3 =>
        sfStrict_setErr_ext_spec (c := c) hm1At h1 h2 h3 fun H' m' he' hm' =>
          hQ 0#32 H' m' (borrowStepH_of_heapExt he') hm'.to_invH fun h => absurd rfl h
    rcases hne hu0 with rfl | rfl | rfl | hsc | hlive
    · rw [ite_eq_left rfl]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_left rfl]
      exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
    · have h2 : undef ≠ 2#64 := fun h => by rw [h] at hsc; cases hsc
      have h4 : undef ≠ 4#64 := fun h => by rw [h] at hsc; cases hsc
      have h6 : undef ≠ 6#64 := fun h => by rw [h] at hsc; cases hsc
      rw [ite_eq_right h2, ite_eq_right h4, ite_eq_right h6]
      exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) (Or.inr (Or.inl hsc))
    · by_cases h2 : undef = 2#64
      · rw [ite_eq_left h2]; exact hfail 15#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      · rw [ite_eq_right h2]; by_cases h4 : undef = 4#64
        · rw [ite_eq_left h4]
          exact hfail 4#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
        · rw [ite_eq_right h4]; by_cases h6 : undef = 6#64
          · rw [ite_eq_left h6]
            exact hfail 13#32 0#64 0#64 0#64 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
          · rw [ite_eq_right h6]
            exact hfail 13#32 0#64 0#64 undef (Or.inl rfl) (Or.inl rfl) hlive

/-- **Boundary 4/16a (`levelMkSucc_ok`, exact-RC `SfStrictTcOwned [u]`):** real compiled
`lk_level_mk_succ` directly on `SfStrictTcInvHAt` (`rcAdd1 R u ↦ if r = 0 then R else rcAdd1 R r`,
`0` `LkDecDropSafe`, `0` `Γrem`!). -/
theorem sfStrict_levelMkSucc_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k u uE m} {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R u) Fr Δ lps k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_level_mk_succ" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLAt := lkLiveHeapInv_extract_level_data hm.to_liveHeapInv hu
  have hmOrig := hm
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hEqIn : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R u) p) = rcAdd1 R_tot u := by
    funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, rcAdd1]; omega
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLvlMkSuccExt
  dsimp only [lkLevelMkSuccExtSpec]
  refine ⟨uE.data, hLAt, ?_⟩
  by_cases hovf : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1
  · rw [ite_eq_left hovf]
    exact sfStrict_dec_core_spec hmOrig fun _ H' m' hle hm' =>
      hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hm') fun h => absurd rfl h
  · rw [ite_eq_right hovf]
    have hDlt : uE.structDepth + 1 ≤ lkLevelMaxDepth := by
      have hi := (lkLevel_data_invariant uE hdb).2.2; omega
    obtain ⟨hSuccD, hdbSucc⟩ := lkLevelSuccData_eq_sb hdb hDlt
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1Ext := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
      obtain ⟨hb1, hPres1⟩ := hRepack (rcAdd1 R u) H m1 (LkHeapLeOn.refl _ H) hSt hm1Ext
      exact sfStrict_dec_core_spec ⟨hb1, headPin_preserve_sb hp hPres1⟩ fun _ H' m2 hle hm2 =>
        hQ 0#64 H' m2 hle (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData uE.data)) }
      obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
        ctor1_u64_wf_cs_sb u (lkLevelSuccData uE.data) 1 (by decide) h24 hcapLt
      have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
          lkRtMetaMem cfg.base.rt
            { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [ctor1_u64_pay_atPtr_sb]; fperm hm'
      obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
        hliveNone heoWf rfl hm'Pay
      have hle := lkHeapLe_of_alloc (obj := eo) hfresh
      have hSt' : LkAlgRcState cfg.base.M (H.insert p eo) (rcAdd1 R_tot p) :=
        lkAlgRcState_alloc_steal1_sb (hEqIn ▸ hSt) (liveLevelIn_liveObjAt hu) hp0 hns hfresh rfl rfl
          (fun _ _ _ _ _ hc => by cases hc) heoCs
          (fun _ he => liveExprIn_insert_tag1_or_3_sb (Or.inl heoTag) he)
      have hEqOut : rcAdd1 R_tot p = (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R p) q) :=
        rcAdd1_eq_sb R_loc cfg.R_env R p
      obtain ⟨hb', hPres⟩ :=
        hRepack (rcAdd1 R p) (H.insert p eo) m' hle.to_on (hEqOut ▸ hSt') hm'Ext
      have hReal : LiveLevelIn (H.insert p eo) p (.succ uE) :=
        ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
          by dsimp only [eo]; rw [hSuccD]⟩⟩, liveLevelIn_mono hle hu⟩
      exact hQ p (H.insert p eo) m' hle.to_on
        (by rw [ite_eq_right hp0]; exact ⟨hb', headPin_preserve_sb hp hPres⟩)
        fun _ => ⟨hle, hReal, hdbSucc⟩

/-- **Boundary 4/16b (`levelMkSucc_ok`, `LkAllStuck`):** under `LkAllStuck H` + `uE.DepthBounded`,
real compiled `lk_level_mk_succ` discharges LITERAL `ConsumingStep1H S H H' u r` on
`SfStrictTcInvH` (`0` `Γrem`!)! -/
theorem sfStrict_levelMkSucc_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k u uE m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', ConsumingStep1H S H H' u r → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveLevelIn H' r (.succ uE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_level_mk_succ" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  have hLAt := lkLiveHeapInv_extract_level_data hat.to_liveHeapInv hu
  have hatOrig := hat
  obtain ⟨hb, hp⟩ := hat
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hStAdd : LkAlgRcState cfg.base.M H (rcAdd1 R_tot u) := by
    refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, ?_, ?_⟩
    · obtain ⟨addrs, hndA, hdomA, hacc⟩ := hSt.2.2.2.2.2.2.1
      exact ⟨addrs, hndA, hdomA, fun p o hp0 => Or.inl (hStuck p o trivial hp0)⟩
    · intro p hp0; by_cases hpu : p = u
      · subst hpu; exact liveLevelIn_liveObjAt hu
      · unfold rcSupp rcAdd1 at hp0; rw [ite_eq_right hpu, Nat.add_zero] at hp0
        exact hSt.2.2.2.2.2.2.2 p hp0
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLvlMkSuccExt
  dsimp only [lkLevelMkSuccExtSpec]
  refine ⟨uE.data, hLAt, ?_⟩
  by_cases hovf : lkLevelMaxDepth < lkLvlDataDepth uE.data + 1
  · rw [ite_eq_left hovf]
    exact sfStrict_dec_stuck_spec hatOrig hStuck (liveLevelIn_liveObjAt hu) fun _ m' hat' =>
      hQ 0#64 H m' ((consumingStep_of_allStuck_oom hStuck hfp).1 u) hat'.to_invH
        fun h => absurd rfl h
  · rw [ite_eq_right hovf]
    have hDlt : uE.structDepth + 1 ≤ lkLevelMaxDepth := by
      have hi := (lkLevel_data_invariant uE hdb).2.2; omega
    obtain ⟨hSuccD, _⟩ := lkLevelSuccData_eq_sb hdb hDlt
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · have hm1Ext := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
      obtain ⟨hb1, hPres1⟩ := hRepack R H m1 (LkHeapLeOn.refl _ H) hSt hm1Ext
      exact sfStrict_dec_stuck_spec ⟨hb1, headPin_preserve_sb hp hPres1⟩ hStuck
        (liveLevelIn_liveObjAt hu) fun _ m2 hat2 =>
          hQ 0#64 H m2 ((consumingStep_of_allStuck_oom hStuck hfp).1 u) hat2.to_invH
            fun h => absurd rfl h
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData uE.data)) }
      obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
        ctor1_u64_wf_cs_sb u (lkLevelSuccData uE.data) 1 (by decide) h24 hcapLt
      have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
          lkRtMetaMem cfg.base.rt
            { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
        dsimp only [eo]; rw [ctor1_u64_pay_atPtr_sb]; fperm hm'
      obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
        hliveNone heoWf rfl hm'Pay
      have hle := lkHeapLe_of_alloc (obj := eo) hfresh
      have hSt' : LkAlgRcState cfg.base.M (H.insert p eo) (rcAdd1 R_tot p) :=
        lkAlgRcState_alloc_steal1_sb hStAdd (liveLevelIn_liveObjAt hu) hp0 hns hfresh rfl rfl
          (fun _ _ _ _ _ hc => by cases hc) heoCs
          (fun _ he => liveExprIn_insert_tag1_or_3_sb (Or.inl heoTag) he)
      have hEqOut : rcAdd1 R_tot p = (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R p) q) :=
        rcAdd1_eq_sb R_loc cfg.R_env R p
      obtain ⟨hb', hPres⟩ :=
        hRepack (rcAdd1 R p) (H.insert p eo) m' hle.to_on (hEqOut ▸ hSt') hm'Ext
      have hCons := (consumingStep_of_allStuck_freshCtor (eo := eo) hSt.1 hSt.2.1 hStuck hfp hp0 hns
        hfresh rfl (fun c hc => by
          simp only [eo, LkObjPayload.children, List.mem_singleton] at hc; subst hc
          exact liveLevelIn_liveObjAt hu)).2.2.1 u
      have hReal : LiveLevelIn (H.insert p eo) p (.succ uE) :=
        ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
          by dsimp only [eo]; rw [hSuccD]⟩⟩, liveLevelIn_mono hle hu⟩
      exact hQ p (H.insert p eo) m' hCons ⟨fvSt, rcAdd1 R p, hb', headPin_preserve_sb hp hPres⟩
        fun _ => hReal

/-- **Boundary 5/16a (`exprMkSort_ok`, exact-RC `SfStrictTcOwned [u]`):** real compiled
`lk_expr_mk_sort` directly on `SfStrictTcInvHAt` (`0` `LkDecDropSafe`, `0` `Γrem`!). -/
theorem sfStrict_exprMkSort_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k u uE m} {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R u) Fr Δ lps k m)
    (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  have hLAt := lkLiveHeapInv_extract_level_data hm.to_liveHeapInv hu
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hEqIn : (fun p => R_loc p + rcFull cfg.R_env (rcAdd1 R u) p) = rcAdd1 R_tot u := by
    funext p; dsimp only [R_tot, R_loc]; simp only [rcFull, rcAdd1]; omega
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hMkSortExt
  dsimp only [lkExprMkSortExtSpec]
  refine ⟨uE.data, regs, live, rm, R0, hLAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
    obtain ⟨hb1, hPres1⟩ := hRepack (rcAdd1 R u) H m1 (LkHeapLeOn.refl _ H) hSt hm1Ext
    exact sfStrict_dec_core_spec ⟨hb1, headPin_preserve_sb hp hPres1⟩ fun _ H' m2 hle hm2 =>
      hQ 0#64 H' m2 hle (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (lkExprSortData uE.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor1_u64_wf_cs_sb u (lkExprSortData uE.data) 3 (by decide) h24 hcapLt
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor1_u64_pay_atPtr_sb]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hm'Pay
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hSt' : LkAlgRcState cfg.base.M (H.insert p eo) (rcAdd1 R_tot p) :=
      lkAlgRcState_alloc_steal1_sb (hEqIn ▸ hSt) (liveLevelIn_liveObjAt hu) hp0 hns hfresh rfl rfl
        (fun _ _ _ _ _ hc => by cases hc) heoCs
        (fun _ he => liveExprIn_insert_tag1_or_3_sb (Or.inr heoTag) he)
    have hEqOut : rcAdd1 R_tot p = (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R p) q) :=
      rcAdd1_eq_sb R_loc cfg.R_env R p
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R p) (H.insert p eo) m' hle.to_on (hEqOut ▸ hSt') hm'Ext
    have hReal : LiveExprIn (H.insert p eo) p (.sort uE) :=
      ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
        by dsimp only [eo]; rw [lkExprSortData_eq_sb hdb]⟩⟩, liveLevelIn_mono hle hu, hdb⟩
    exact hQ p (H.insert p eo) m' hle.to_on
      (by rw [ite_eq_right hp0]; exact ⟨hb', headPin_preserve_sb hp hPres⟩) fun _ => ⟨hle, hReal⟩

/-- **Boundary 5/16b (`exprMkSort_ok`, `LkAllStuck`):** under `LkAllStuck H` + `uE.DepthBounded`,
real compiled `lk_expr_mk_sort` discharges LITERAL `ConsumingStep1H S H H' u r` on `SfStrictTcInvH`
(`0` `Γrem`!)! -/
theorem sfStrict_exprMkSort_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k u uE m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hu : LiveLevelIn H u uE) (hdb : uE.DepthBounded)
    (hQ : ∀ r H' m', ConsumingStep1H S H H' u r → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.sort uE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  have hLAt := lkLiveHeapInv_extract_level_data hat.to_liveHeapInv hu
  obtain ⟨hb, hp⟩ := hat
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hStAdd : LkAlgRcState cfg.base.M H (rcAdd1 R_tot u) := by
    refine ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, ?_, ?_⟩
    · obtain ⟨addrs, hndA, hdomA, _⟩ := hSt.2.2.2.2.2.2.1
      exact ⟨addrs, hndA, hdomA, fun p o hp0 => Or.inl (hStuck p o trivial hp0)⟩
    · intro p hp0; by_cases hpu : p = u
      · subst hpu; exact liveLevelIn_liveObjAt hu
      · unfold rcSupp rcAdd1 at hp0; rw [ite_eq_right hpu, Nat.add_zero] at hp0
        exact hSt.2.2.2.2.2.2.2 p hp0
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hMkSortExt
  dsimp only [lkExprMkSortExtSpec]
  refine ⟨uE.data, regs, live, rm, R0, hLAt, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
  · have hm1Ext := hKeep regs m1 (sameRegionsGeom_refl regs) hm1
    obtain ⟨hb1, hPres1⟩ := hRepack R H m1 (LkHeapLeOn.refl _ H) hSt hm1Ext
    exact sfStrict_dec_stuck_spec ⟨hb1, headPin_preserve_sb hp hPres1⟩ hStuck
      (liveLevelIn_liveObjAt hu) fun _ m2 hat2 =>
        hQ 0#64 H m2 ((consumingStep_of_allStuck_oom hStuck hfp).1 u) hat2.to_invH
          fun h => absurd rfl h
  · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 3 1 8, cap := cap,
        pay := .ctor [u] (scalarToBytes i64 (lkExprSortData uE.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor1_u64_wf_cs_sb u (lkExprSortData uE.data) 3 (by decide) h24 hcapLt
    have hm'Pay : (MultiHeapInv cfg.base.rt regs' (live.insert p cap) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m' := by
      dsimp only [eo]; rw [ctor1_u64_pay_atPtr_sb]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hm'Pay
    have hle := lkHeapLe_of_alloc (obj := eo) hfresh
    have hSt' : LkAlgRcState cfg.base.M (H.insert p eo) (rcAdd1 R_tot p) :=
      lkAlgRcState_alloc_steal1_sb hStAdd (liveLevelIn_liveObjAt hu) hp0 hns hfresh rfl rfl
        (fun _ _ _ _ _ hc => by cases hc) heoCs
        (fun _ he => liveExprIn_insert_tag1_or_3_sb (Or.inr heoTag) he)
    have hEqOut : rcAdd1 R_tot p = (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R p) q) :=
      rcAdd1_eq_sb R_loc cfg.R_env R p
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R p) (H.insert p eo) m' hle.to_on (hEqOut ▸ hSt') hm'Ext
    have hCons := (consumingStep_of_allStuck_freshCtor (eo := eo) hSt.1 hSt.2.1 hStuck hfp hp0 hns
      hfresh rfl (fun c hc => by
        simp only [eo, LkObjPayload.children, List.mem_singleton] at hc; subst hc
        exact liveLevelIn_liveObjAt hu)).2.2.1 u
    have hReal : LiveExprIn (H.insert p eo) p (.sort uE) :=
      ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth,
        by dsimp only [eo]; rw [lkExprSortData_eq_sb hdb]⟩⟩, liveLevelIn_mono hle hu, hdb⟩
    exact hQ p (H.insert p eo) m' hCons ⟨fvSt, rcAdd1 R p, hb', headPin_preserve_sb hp hPres⟩
      fun _ => hReal

/-- **Boundary 6/16 & Delta 1/2 (`levelEquiv_ok`, 100% VERBATIM!):** real compiled
`lk_level_is_equivalent` directly on `SfStrictTcInvH` with **0 extra hyps**, **0 `LkBaseWorld`**,
**0 `lkLevelSize < 2^60`**, and **`0` `Γrem`**! -/
theorem sfStrict_levelEquiv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k u1 u2 u1E u2E m} {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (_hfp : LiveFootprint H S) (hu1 : LiveLevelIn H u1 u1E) (hu2 : LiveLevelIn H u2 u2E)
    (hQ : ∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_level_is_equivalent" t4 [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hAlgL : LkAlgLevelHeapInv H R_tot :=
    ⟨hSt.1, hSt.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1,
     hSt.2.2.2.2.2.2.2⟩
  apply (sfFullCompiledTcEnv_algLevel Ψ).1
  refine lkLevelIsEquivalent_twoZone_sound hAlgL hExtFr hu1 hu2 hmTZ
    fun r H' m' hext' hAlg' hs' hm' _ hEqv => ?_
  have hSt' : LkAlgRcState cfg.base.M H' R_tot :=
    ⟨hAlg'.1, hAlg'.2.1, lkTempState_to_heapTcWf hSt.2.2.1 hs', hAlg'.2.2.1, hAlg'.2.2.2.1,
     hAlg'.2.2.2.2.1, hAlg'.2.2.2.2.2.1, hAlg'.2.2.2.2.2.2⟩
  obtain ⟨hb', hPres⟩ := hRepack R H' m' hext'.1.to_on hSt' hm'
  exact hQ r H' m' hext' (borrowStepH_of_heapExt hext')
    ⟨fvSt, R, hb', headPin_preserve_sb hp hPres⟩ (fun h2 h0 => hEqv h2 h0 lps)

/-- **Boundary 7/16 (`mapInsert_ok`, exact-RC):** real compiled `lk_expr_map_insert` on
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `SfMapEvictSafe`!) via `SF-D3`'s
`sfUnifiedTcLowerCicBundle_compiled`! -/
theorem sfStrict_mapInsert_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k} {slot : SfCacheSlot} {kE val m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hent : SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE val)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_map_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, val, ()) m Q
      (fun _ _ _ _ => False) :=
  Or.inl (Or.inl ((sfAssembly_sfUnifiedBundle_compiled (cfg := cfg) (Ψ := Ψ) hMeta).mapInsert_ok
    hm.to_sfUnifiedInvAt hent hQ))

/-- **Boundary 8/16 (`psetInsert_ok`, exact-RC):** real compiled `lk_expr_pset_insert` on
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `hNoSyn`!) via `SF-D3`'s
`sfUnifiedTcLowerCicBundle_compiled`! -/
theorem sfStrict_psetInsert_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k} {slot : SfPsetSlot} {a b m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hent : SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot a b)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_pset_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, a, b, ()) m Q (fun _ _ _ _ => False) :=
  Or.inl (Or.inl ((sfAssembly_sfUnifiedBundle_compiled (cfg := cfg) (Ψ := Ψ) hMeta).psetInsert_ok
    hm.to_sfUnifiedInvAt hent hQ))

/-- **Boundary 9/16 (`mapFind_infer_sound`, direct same-heap on `SfStrictTcInvH`!):**
real compiled `lk_expr_map_find` on `st+40`/`st+64` directly preserving `SfStrictTcInvH` (`H' = H`,
`BorrowStepH` refl, alpha-equiv-invariant 19-rule `SfTcInferPostCastB`, `0` `Γrem`!)! -/
theorem sfStrict_mapFind_infer_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k} {io : Bool} {e eE m} {Q : Post t1}
    (hIb : InBoundWf InBound) (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hfv : LkExprFVarsIn Δ eE) (hlc : UnivTcFullCicBase.lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE)
    (hQ : ∀ hit H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_map_find" t4 t1
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩ := hm
  let slot : SfCacheSlot := if io then .inferOnly else .infer
  have haddr : (if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64) =
      slot.addr cfg.base.st := by cases io <;> rfl
  rw [haddr]
  have hms : (sfGetMap cs slot).Wf ∧ SfMapState01 (sfGetMap cs slot).es ∧
      SfMapSemOk (SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot)
        (sfGetMap cs slot).es := by
    rcases hcs with ⟨w1, z1, s1, w2, z2, s2, w3, z3, s3, w4, z4, s4, w5, z5, s5, _⟩
    cases slot <;> exact ⟨‹_›, ‹_›, ‹_›⟩
  obtain ⟨hmsW, _, hmsS⟩ := hms; let ms := sfGetMap cs slot
  let TcTail : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    sfRestMapMem cs slot cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hmFocus : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m := by
    have h1 := sfTcCaches_map_focus slot (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
    dsimp only [TcTail, ms]; fperm h1
  rcases sep_pure_l.mp hmFocus with ⟨_, hmFocus1⟩
  obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack (by fperm hmFocus1 :
    (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 ⋆
     (LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m)
  let Ftail : Mem 64 → Prop :=
    lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
    LkPersistMem LkPersistMap.empty ⋆ TcTail
  obtain ⟨mMH, mR, hu, hd, hmMH, hmR⟩ := sep_iff.mp (by
    dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfMapState.mem at hmW0; dsimp only [Ftail]
    fperm hmW0 :
    (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
     (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
      lkExprMapHdrMem (slot.addr cfg.base.st) ms.entries ms.cap ms.len ⋆
      lkExprMapBufFoot ms.entries ms.cap ms.es ms.allocCap ⋆ Ftail)) m)
  have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, hu, hd, hmMH, rfl⟩
  have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
    ⟨w0.nd, w0.domH, hSt.2.2.1, fun p o hp0 =>
      let hw := w0.objWf p o (Or.inl hp0)
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1, hSt.2.2.2.2.2.1 p o hp0,
       hw.2.2.2.2.2.2⟩⟩
  let keyOf : BitVec 64 → LkExpr := open Classical in fun p =>
    if h : ∃ ke, LiveExprIn H p ke then Classical.choose h else .bvar 0
  have hKeyEx : ∀ ent ∈ ms.es, ent.state ≠ 0#32 → ∃ ke, LiveExprIn H ent.key ke :=
    fun ent hmE hsE => by
    have hok := hmsS ent hmE hsE
    cases io <;> (rcases hok with ⟨kE, _, hk, _⟩; exact ⟨kE, hk⟩)
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hMapFindRc
  refine ⟨cfg.base.M, H, keyOf, eE, w0.regs, w0.live, w0.rm, w0.addrs, ms.entries, ms.cap, ms.len,
    ms.es, ms.allocCap, Ftail, mR, hwf0, hLift, hmR, he,
    fun _ hne => ⟨(hmsW.2.2.2 hne).1, (hmsW.2.2.2 hne).2.1, fun ent hmE hsE _ => by
      have hex := hKeyEx ent hmE hsE; dsimp only [keyOf]; rw [dite_eq_left hex]
      exact Classical.choose_spec hex⟩,
    fun ret regs' m' _ hm' hret => ?_⟩
  have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
  let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 := { w0 with regs := regs' }
  have hcore' := lkZoneCore_pack w'
    (F := LkPersistMem LkPersistMap.empty ⋆ ms.mem (slot.addr cfg.base.st) ⋆ TcTail)
    (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfMapState.mem; fperm h1)
  have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
      (ms.mem (slot.addr cfg.base.st) ⋆ TcTail)) m' :=
    sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
  have h3 := sfTcCaches_map_unfocus slot (by dsimp only [TcTail] at hmExt'; fperm hmExt')
  have hsetEq : sfSetMap cs slot ms = cs := by dsimp only [ms, slot]; cases io <;> rfl
  rw [hsetEq] at h3
  have hmInv' : SfStrictTcInvH cfg Ψ H Fr Δ lps k m' :=
    ⟨fvSt, R, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
      hch, hlp, hrlp, hng, by fperm h3⟩, fun h hh => by
        rw [headCell_eq_dyn_sb hmem (hp h hh)]
        unfold lkTypeCheckerMem lkLocalCtxMem at h3; exact ⟨_, by fperm h3⟩⟩
  refine hQ ret H m' (borrowStepH_refl S H) hmInv' fun hne2 hne0 => ?_
  rcases hret with rfl | rfl | ⟨ent, hmE, hsE, _, heqv, rfl⟩
  · exact absurd rfl hne0
  · exact absurd rfl hne2
  · have hex := hKeyEx ent hmE hsE
    have hliveK : LiveExprIn H ent.key (keyOf ent.key) := by
      dsimp only [keyOf]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    have hsym := lkExpr_eqv_symm _ _ heqv
    have hok := hmsS ent hmE hsE
    cases io with
    | false =>
      rcases hok with ⟨kE', _, hk', _, hpost⟩
      have hkEq := liveExprIn_func hSt.1 hliveK hk'; subst hkEq
      exact sfTcInferPostCastB_of_eqv heqv
        (hpost Δ hcompat (lkExprFVarsIn_of_eqv hsym hfv) (lkExprLC_of_eqv hsym hlc)
          (tcInferPreCastB_of_eqv hsym hpre))
    | true =>
      rcases hok with ⟨kE', _, hk', _, _, hor⟩
      have hkEq := liveExprIn_func hSt.1 hliveK hk'; subst hkEq
      rcases hor with hpost | ⟨uE, u', hst, huL, hhitS⟩
      · exact sfTcInferPostCastB_of_eqv heqv
          (hpost Δ hcompat (lkExprFVarsIn_of_eqv hsym hfv) (lkExprLC_of_eqv hsym hlc)
            (tcInferPreCastB_of_eqv hsym hpre))
      · have hstE := lkStripMData_sort_of_eqv heqv hst
        have hBd := (hpre.2 rfl).2 uE u' hstE huL
        -- Strip-mdata sort postcondition:
        have hgo : ∀ {a : LkExpr}, lkStripMData a = .sort uE → LkExprEmptyMData a →
            a.eqv a = true ∧ TrExprS env lkenv lps Δ a (.sort u') ∧
            TcCheckRuleCastB InBound bud env oc lkenv lps v Δ a (.sort (.succ uE)) := by
          intro a; induction a with
          | sort u0 =>
            intro h _; injection h with huEq; subst huEq
            exact ⟨by simp [LkExpr.eqv, LkExpr.eqWith], .sort huL,
              .sort huL (hIb.2.2 (Nat.le_succ _) hBd)⟩
          | mdata md ch ih =>
            intro h hmd; rcases hmd with ⟨rfl, hchMd⟩
            obtain ⟨heq, htr, hchk⟩ := ih h hchMd
            exact ⟨by simpa [LkExpr.eqv, LkExpr.eqWith, lkMDataBeq] using heq,
              .mdata htr, .mdata hchk⟩
          | bvar _ | fvar _ | mvar _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | proj _ _ _ => intro h; cases h
        obtain ⟨heqE, htrE, hchkE⟩ := hgo hstE (hSt.2.2.1.2.2 e eE he).2
        have hwfU := lkLevelToVLevel_wf huL
        have hsuccL : lkLevelToVLevel lps (.succ uE) = some (.succ u') := by
          simp [lkLevelToVLevel, huL]
        refine ⟨.sort (.succ uE), .sort u', .sort (.succ u'), .succ (.succ u'), hhitS, rfl,
          trExprCohSub_of_noProj trivial, ⟨eE, heqE, hchkE⟩, htrE, .sort hsuccL,
          IsDefEqCastB.sortDF hwfU hwfU (fun _ => rfl)
            (hIb.2.2 (Nat.le_succ _) hBd), hBd,
          IsDefEqCastB.sortDF hwfU hwfU (fun _ => rfl) hBd⟩

/-- **Boundary 10/16 (`litType_ok`, UNCONDITIONAL `0`-`LkAllStuck` `BorrowStepH` & `FreshOwnedH`):**
real compiled `lk_lit_type` directly on `SfStrictTcInvHAt` + `sfFullCompiledTcEnv Ψ` (`0` `Γrem`,
`0` `LkAllStuck`!), discharging `BorrowStepH S H H'`, `FreshOwnedH H H' S ty`, AND 19-rule
`TcInferPostCastB` under the sharp env-constant presence condition (`env.constants vNameNat/String
≠ none`, see `obstruct_litType_empty_env`)! -/
theorem sfStrict_litType_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R S Fr Δ lps k lit l m} {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hl : LiveLitIn H lit l)
    (hHasNat : (∃ n, l = .natVal n) → env.constants vNameNat ≠ none)
    (hHasStr : (∃ bs, l = .strVal bs) → env.constants vNameString ≠ none)
    (hQ : ∀ ty H' m', BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ty = 0#64 then R else rcAdd1 R ty) Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lit_type" t2 t1 (cfg.base.rt, lit, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  have hcl := hMeta.castMeta.metaCast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    hMeta.castMeta.curIdx_lt
  rcases hm with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hmExt0 : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
      (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆ Frest) m := by dsimp only [Frest]; fperm hmem
  have hFr0 : LkFreshRcOk H H [] := lkFreshRcOk_init hmExt0
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_sb hmem
  have hRepack0 : ∀ {H' : LkHeapMap} {m' : Mem 64}, LkFreshRcOk H H' [] →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
        Frest) m' →
      LkHeapExt H H' ∧ SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' := fun hFr' hm' => by
    obtain ⟨hext, hb', hPres⟩ := sfStrictTcBodyAt_repack_freshRc hFr hdisj hSt hcs hfl hcompat hndV
      hch hlp hrlp hng hHeadM hFr' (by dsimp only [Frest] at hm'; fperm hm')
    rw [show (fun p => R p + List.count p []) = R from by funext p; simp] at hb'
    exact ⟨hext, hb', headPin_preserve_sb hp hPres⟩
  have hRepack1 : ∀ {ty : BitVec 64} {H' : LkHeapMap} {m' : Mem 64}, LkFreshRcOk H H' [ty] →
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
        Frest) m' →
      LkHeapExt H H' ∧ SfStrictTcInvHAt cfg Ψ fvSt H' (rcAdd1 R ty) Fr Δ lps k m' :=
    fun {ty} {H'} {m'} hFr' hm' => by
      obtain ⟨hext, hb', hPres⟩ := sfStrictTcBodyAt_repack_freshRc hFr hdisj hSt hcs hfl hcompat
        hndV hch hlp hrlp hng hHeadM hFr' (by dsimp only [Frest] at hm'; fperm hm')
      have hsing : (fun p => R p + List.count p [ty]) = rcAdd1 R ty := by
        funext p; unfold rcAdd1; by_cases h : p = ty
        · subst h; simp
        · rw [ite_eq_right h, List.count_eq_zero.mpr (by simp [h])]
      rw [hsing] at hb'
      exact ⟨hext, hb', headPin_preserve_sb hp hPres⟩
  have mkPost : ∀ (tag : BitVec 32),
      ((∃ n, l = .natVal n ∧ tag = 0#32) ∨ (∃ sbs, l = .strVal sbs ∧ tag = 1#32)) →
      let bs := lkLitTypeBytes tag; let total := 32 + (bs.length + 1)
      ∃ (regs0 : List RegionEntry) (live0 : AllocMap) (rm0 : LkRtMeta) (R0 : Mem 64 → Prop),
        (MultiHeapInv cfg.base.rt regs0 live0 ⋆ lkRtMetaMem cfg.base.rt rm0 ⋆ R0) m ∧
        (∀ m1, MultiMayOom regs0 total →
          (MultiHeapInv cfg.base.rt regs0 live0 ⋆ lkRtMetaMem cfg.base.rt rm0 ⋆ R0) m1 →
          Q (0#64, ()) m1) ∧
        (∀ s regs1 capS m2, SameRegionsGeom regs0 regs1 → s ≠ 0#64 → s.toNat % 16 = 0 →
          isTaggedScalar s = false → total ≤ capS → capS = allocCap total → 16 ≤ capS →
          capS % 16 = 0 → s.toNat + capS < 2 ^ 64 → live0 s = none →
          (MultiHeapInv cfg.base.rt regs1 (live0.insert s capS) ⋆
           lkRtMetaMem cfg.base.rt
             { rm0 with liveObjs := (BitVec.ofNat 64 rm0.liveObjs + 1#64).toNat } ⋆
           LkHeapObj.atPtr s (lkFreshAsciiStrObj bs capS) ⋆ R0) m2 →
          lkCps lkNameMkStrExtSpec (cfg.base.rt, 1#64, s, ()) (fun (nm, ()) m3 =>
            if nm = 0#64 then Q (0#64, ()) m3
            else lkCps lkExprMkConstExtSpec (cfg.base.rt, nm, 1#64, ()) Q m3) m2) := by
    intro tag hlt; dsimp only
    obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmExt0
    refine ⟨regs, live, rm, R0, hmU, fun m1 _ hm1 => ?_,
      fun s regs1 capS m2 hgeom hsNe hsAl hsNs hleCap _ _ _ hfit hnone hm2 => ?_⟩
    · exact hQ 0#64 H m1 (borrowStepH_refl S H)
        (by rw [ite_eq_left rfl]; exact (hRepack0 hFr0 (hKeep regs m1 (sameRegionsGeom_refl regs)
          hm1)).2) fun h => absurd rfl h
    let bs := lkLitTypeBytes tag
    let strObj := lkFreshAsciiStrObj bs capS
    have hpayWf : strObj.pay.Wf strObj.hdr capS := by
      dsimp only [strObj, lkFreshAsciiStrObj, LkObjPayload.Wf, lkMkStringHdr]
      exact ⟨rfl, Nat.succ_pos _, Nat.le_refl _, by simp, hleCap, by omega⟩
    have hm2' : (MultiHeapInv cfg.base.rt regs1 (live.insert s capS) ⋆
        lkRtMetaMem cfg.base.rt
          { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s strObj.hdr ⋆ strObj.pay.atPtr s capS ⋆ R0) m2 := by
      dsimp only [strObj, LkHeapObj.atPtr] at hm2 ⊢; fperm hm2
    obtain ⟨hHs, hm2Ext⟩ := hIns s capS regs1 m2 strObj.hdr strObj.pay hgeom hsNe hsAl hsNs
      (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide) hnone hpayWf rfl hm2'
    have hFrS : LkFreshRcOk H (H.insert s strObj) [s] :=
      lkFreshRcOk_alloc (eo := strObj)
        (by simpa [strObj, lkFreshAsciiStrObj, LkObjPayload.children] using hFr0)
        hHs hsNe hsNs rfl
        (by dsimp only [strObj, lkFreshAsciiStrObj, lkMkStringHdr]; decide)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)
    have hStrLive : LiveStrIn (H.insert s strObj) s bs :=
      ⟨hsNe, hsNs, by rcases hlt with ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> decide,
        Or.inl ⟨strObj, bs.length + 1, bs.length + 1, bs.length,
          by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
    have hFrS' : LkFreshRcOk H (H.insert s strObj) [1#64, s] :=
      lkFreshRcOk_add_scalar (Or.inr (by decide)) hFrS
    refine lkFresh_nameMkStr_step hExtFr hFrS' (pre := .anonymous) rfl hStrLive hm2Ext
      fun nm H1 m3 hres1 => ?_; dsimp only
    rcases hres1 with ⟨rfl, hFr1, hm3⟩ | ⟨hnm0, _, hFr1, hNm1, hm3⟩
    · rw [ite_eq_left rfl]
      obtain ⟨hext1, hm3Inv⟩ := hRepack0 hFr1 hm3
      exact hQ 0#64 H1 m3 (borrowStepH_of_heapExt hext1) (by rw [ite_eq_left rfl]; exact hm3Inv)
        fun h => absurd rfl h
    · rw [ite_eq_right hnm0]
      have hFr1' : LkFreshRcOk H H1 [nm, 1#64] :=
        lkFreshRcOk_perm (lkFreshRcOk_add_scalar (s := 1#64) (Or.inr (by decide)) hFr1)
          fun q => by simp only [List.count_cons]; omega
      refine lkFresh_exprMkConst_step hExtFr (lkFreshRcOk_to_csSzWf hSt.2.2.2.2.2.1 hFr1') hFr1'
        hNm1 (us := []) rfl (fun _ h => nomatch h) hm3 fun ty H2 m4 hres2 => ?_
      rcases hres2 with ⟨rfl, hFr2, hm4⟩ | ⟨hty0, _, hFr2, hTy2, _, hm4⟩
      · obtain ⟨hext2, hm4Inv⟩ := hRepack0 hFr2 hm4
        exact hQ 0#64 H2 m4 (borrowStepH_of_heapExt hext2) (by rw [ite_eq_left rfl]; exact hm4Inv)
          fun h => absurd rfl h
      · obtain ⟨_, hm4Inv⟩ := hRepack1 hFr2 hm4
        have hPayWf2 := sfStrictTcBodyAt_to_payWf hm4Inv.1
        have hwf2 := hm4Inv.to_invH.to_heapWf
        have hEmd2 : ∀ p e, LiveExprIn H2 p e → LkExprEmptyMData e := fun p e he => by
          rcases hm4Inv.1 with ⟨_, _, _, _, _, _, _, _, hSt2, _⟩
          exact (hSt2.2.2.1.2.2 p e he).2
        have hFreshOwned := freshOwnedH_of_lkFreshRcOk hSt.1 hSt.2.1 hfp hFr2 hPayWf2
          (fun q o _ hq hr c hc => liveExprIn_ctorOnly_reach hwf2 hEmd2 hTy2 q o hq hr c hc)
        refine hQ ty H2 m4 hFreshOwned.1 (by rw [ite_eq_right hty0]; exact hm4Inv) fun _ =>
          ⟨hFreshOwned.2, ?_⟩
        rcases hlt with ⟨n0, hlEq, rfl⟩ | ⟨bs0, hlEq, rfl⟩
        · have hNat := hHasNat ⟨n0, hlEq⟩
          obtain ⟨u, hBu, huT⟩ := hMeta.nat_type hNat v
          have hTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (trNatLit n0) (.const vNameNat []) :=
            hasTypeCastB_lift_closed0 hcl hcur (hMeta.nat_lit_ty hNat n0 v)
              (by simp [VExpr.ClosedN])
          have hSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (.const vNameNat []) (.sort u) :=
            hasTypeCastB_lift_closed0 hcl hcur huT (by simp [VExpr.ClosedN])
          have hBsNat : lkLitTypeBytes 0#32 = "Nat".toUTF8.toList := by
            rw [byteArray_toList_eq_data_toList]; decide
          have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 0#32)) = vNameNat := by
            rw [hBsNat]; rfl
          have hTrC : TrExprS env lkenv lps Δ
              (.const (.str .anonymous (lkLitTypeBytes 0#32)) []) (.const vNameNat []) := by
            rw [← hNmEq]; exact .const rfl
          rw [hlEq]
          exact ⟨.const (.str .anonymous (lkLitTypeBytes 0#32)) [], trNatLit n0, .const vNameNat [],
            u, hTy2, rfl, trExprCohSub_of_noProj trivial, .lit hTrC hTy, .lit, hTrC, hTy, hBu,
            hSort⟩
        · have hStr := hHasStr ⟨bs0, hlEq⟩
          obtain ⟨u, hBu, huT⟩ := hMeta.str_type hStr v
          have hTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (trStrLit bs0) (.const vNameString []) :=
            hasTypeCastB_lift_closed0 hcl hcur (hMeta.str_lit_ty hStr bs0 v)
              (by simp [VExpr.ClosedN])
          have hSort : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
              (.const vNameString []) (.sort u) :=
            hasTypeCastB_lift_closed0 hcl hcur huT (by simp [VExpr.ClosedN])
          have hBsStr : lkLitTypeBytes 1#32 = "String".toUTF8.toList := by
            rw [byteArray_toList_eq_data_toList]; decide
          have hNmEq : lkNameToVName (.str .anonymous (lkLitTypeBytes 1#32)) = vNameString := by
            rw [hBsStr]; rfl
          have hTrC : TrExprS env lkenv lps Δ
              (.const (.str .anonymous (lkLitTypeBytes 1#32)) []) (.const vNameString []) := by
            rw [← hNmEq]; exact .const rfl
          rw [hlEq]
          exact ⟨.const (.str .anonymous (lkLitTypeBytes 1#32)) [], trStrLit bs0,
            .const vNameString [], u, hTy2, rfl, trExprCohSub_of_noProj trivial, .lit hTrC hTy,
            .lit, hTrC, hTy, hBu, hSort⟩
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hLitTy
  dsimp only [lkLitTypeLiveSpec]
  cases l with
  | natVal n =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 0#32 (Or.inl ⟨n, rfl, rfl⟩))
  | strVal bs =>
    rcases hl with ⟨_, hc, _⟩
    exact liveCtor_objTag hinv hc (by decide) (mkPost 1#32 (Or.inr ⟨bs, rfl, rfl⟩))

/-- **Boundary 11/16a (`lctxWhnfFvar_ok`, exact-RC):** real compiled `lk_lctx_whnf_fvar` directly
on `SfStrictTcInvHAt` + `sfFullCompiledTcEnv Ψ` (`BorrowStepH` unconditional, `0` `Γrem`!). -/
theorem sfStrict_lctxWhnfFvar_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R S Fr Δ lps k e e' m} {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (_hfp : LiveFootprint H S)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H' = H.incAtN r 1 ∧ LkLiveObjAtH H r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" t2 t1 (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  have hwfH := hm.to_invH.to_heapWf
  have hmOrig := hm
  obtain ⟨eE, he, _, _, htr⟩ := hd
  rcases hm with ⟨⟨_, dyn, _, _, _, _, _, _, hSt, _, _, _, hndV, hch, _, _, _, hmem⟩, _⟩
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hWhnfFvar
  dsimp only [lkLctxWhnfFvarSpec, lkLctxGetLetValueSpec, lkLctxFindDeclFvarSpec, lkCps]
  have hRet0 : Q (0#64, ()) m :=
    hQ 0#64 H m (LkHeapExt.refl H) (borrowStepH_refl S H) (by rw [ite_eq_left rfl]; exact hmOrig)
      fun h => absurd rfl h
  by_cases hbad : cfg.base.tc + 8#64 = 0#64 ∨ e = 0#64 ∨ isTaggedScalar e = true
  · rw [ite_eq_left hbad]; rw [ite_eq_left rfl]; exact hRet0
  · rw [ite_eq_right hbad]
    have hHdr : ∃ hdr F0, (LeanObjHdr.bytesRep.atPtr e hdr ⋆ F0) m ∧
        (hdr.tag = 1#8 → ∃ id fidp F1, eE = .fvar id ∧ LiveNameIn H fidp id ∧
          (cell64 (e + 8#64) fidp ⋆ F1) m) := by
      cases eE with
      | fvar id =>
        rcases he with ⟨fidp, hc, hfid⟩
        obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
        obtain ⟨F1, hfc⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
        exact ⟨hdr, _, by fperm hmE, fun _ => ⟨id, fidp, F1, rfl, hfid, hfc⟩⟩
      | bvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩; obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE, fun h => by rw [h] at htag; cases htag⟩
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE, fun h => by rw [h] at htag; cases htag⟩
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE, fun h => by rw [h] at htag; cases htag⟩
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩
        obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
        exact ⟨hdr, _, by fperm hmE, fun h => by rw [h] at htag; cases htag⟩
    obtain ⟨hdr, F0, hmHdr, hIsFvar⟩ := hHdr
    refine ⟨hdr, F0, hmHdr, ?_⟩
    by_cases ht1 : hdr.tag ≠ 1#8
    · rw [ite_eq_left ht1]; rw [ite_eq_left rfl]; exact hRet0
    · rw [ite_eq_right ht1]
      obtain ⟨id, fidp, F1, rfl, hfid, hfidCell⟩ := hIsFvar (Decidable.of_not_not ht1)
      refine ⟨fidp, F1, hfidCell, ?_⟩
      have hfidNe : fidp ≠ 0#64 := by
        cases id with
        | anonymous => rw [hfid]; decide
        | str _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
        | num _ _ => rcases hfid with ⟨_, _, hnc, _, _⟩; exact hnc.1
      dsimp only [lkLctxFindDeclSpec]
      rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne hfidNe)]
      obtain ⟨nodes, hchainAt, _, hsem⟩ := liveVLCtxChainWfCastB_to_chainAt hinv
        hMeta.castMeta.metaCast.closed hMeta.castMeta.curIdx_lt hndV hch
      have hlcMem : ∃ Rctx,
          (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rctx, hRctx⟩ := hlcMem
      refine ⟨LiveNatIn H, id, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
        lkNatPairCompat_of_liveHeapInv hinv hSt.2.2.1.1, lkNameMemAt_det_of_wf hwfH,
        liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
      generalize hdEq : lkLctxChainLookup id.hash id nodes = d
      by_cases hd0 : d = 0#64
      · rw [ite_eq_left hd0]; exact hRet0
      · rw [ite_eq_right hd0]
        obtain ⟨hdrD, _, _, _, _, _, hdNs, ⟨Rh, hmH⟩, _, _, _, _, hlu, _, _, _, _, hlet⟩ :=
          hsem id d hdEq hd0
        dsimp only [lkCps, lkObjTagSpec]; rw [ite_eq_right (by rw [hdNs]; decide)]
        refine ⟨hdrD, Rh, hmH, ?_⟩
        by_cases hdt1 : hdrD.tag.setWidth 32 ≠ 1#32
        · rw [ite_eq_left hdt1]; exact hRet0
        · rw [ite_eq_right hdt1]
          have htag1 : hdrD.tag = 1#8 := by
            have h := Decidable.of_not_not hdt1
            have htn := congrArg BitVec.toNat h
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdrD.tag.toNat < 2 ^ 32)] at htn
            exact BitVec.eq_of_toNat_eq htn
          obtain ⟨valp, valE, ⟨Rv, hmV⟩, hvalLive, hvalLC, hvalCoh, hvalTr⟩ := hlet htag1
          have hoff : d + 8#64 + ((4#32 : BitVec 32).setWidth 64 <<< 3) = d + 40#64 := by
            rw [BitVec.add_assoc]; rfl
          refine ⟨valp, Rv, by rw [hoff]; exact hmV, ?_⟩; dsimp only
          by_cases hv0 : valp = 0#64
          · rw [ite_eq_left hv0]; exact hRet0
          · rw [ite_eq_right hv0]
            obtain ⟨hbO, hpO⟩ := hmOrig
            obtain ⟨dynO, csO, R_pinO, ngPfxO, FrestO, _, hStO, hmTZO, hRepackO⟩ :=
              sfStrictBodyAt_unpack hbO
            let R_locO : BitVec 64 → Nat :=
              fun p => rcUnit dynO.head p + sfTcCachesMapRc csO p + R_pinO p + rcUnit ngPfxO p
            refine lkTwoZoneExt_inc_step hmTZO (liveExprIn_liveObjAtH hvalLive) fun m1 hm1 => ?_
            have hext1 := lkHeapExt_of_incAtN H valp
            have hSt1 : LkAlgRcState cfg.base.M (H.incAtN valp 1)
                (fun p => R_locO p + rcFull cfg.R_env (rcAdd1 R valp) p) :=
              rcAdd1_eq_sb R_locO cfg.R_env R valp ▸
                lkAlgRcState_incAtN_sb hStO (liveExprIn_liveObjAtH hvalLive)
            obtain ⟨hb1, hPres1⟩ := hRepackO (rcAdd1 R valp) (H.incAtN valp 1) m1 hext1.1.to_on
              hSt1 hm1
            refine hQ valp (H.incAtN valp 1) m1 hext1 (borrowStepH_of_heapExt hext1)
              (by rw [ite_eq_right hv0]; exact ⟨hb1, headPin_preserve_sb hpO hPres1⟩) fun _ =>
              ⟨rfl, liveExprIn_liveObjAtH hvalLive, ?_⟩
            cases htr with
            | fvar hlu' =>
              dsimp only [VLCtx.lookupFVar] at hlu'; rw [hlu] at hlu'; cases hlu'
              exact ⟨valE, liveExprIn_mono hext1.1 hvalLive, hvalLC, hvalCoh [] hndV, hvalTr⟩

/-- **Boundary 11/16b (`lctxWhnfFvar_ok`, `LkAllStuck`):** under `LkAllStuck H`, real compiled
`lk_lctx_whnf_fvar` discharges verbatim `SfAssemblyCicRcBoundary.lctxWhnfFvar_ok` (`BorrowStepH` +
`FreshOwnedH`) directly on `SfStrictTcInvH` (`0` `Γrem`!)! -/
theorem sfStrict_lctxWhnfFvar_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k e e' m} {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧ denVOfHC InBound bud env oc lkenv lps v H' Δ r e') →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" t2 t1 (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hat⟩ := hm
  have hndH := hat.to_invH.to_noDangling
  refine sfStrict_lctxWhnfFvar_ok hMeta hat hfp hd fun r H' m' _ hbor hat' hres =>
    hQ r H' m' hbor hat'.to_invH fun hr0 => ?_
  obtain ⟨rfl, hrLive, hden'⟩ := hres hr0
  have hStuckSub : StuckSubgraphH H r := fun q hq => by
    have hqLive : LkLiveObjAtH H q := by
      induction hq with
      | root hrt => exact hrt ▸ hrLive
      | step _ he ih =>
        rcases he with ⟨_, objs, _, ⟨hp0, hpns, ⟨o0, ho0, _, _, hpay0⟩ | ⟨_, hp', _⟩⟩, hmem⟩ |
            ⟨elems, ⟨hp0, hpns, ⟨o0, _, ho0, _, hpay0⟩ | ⟨_, _, _, hp', _⟩⟩, hmem⟩
        · exact hndH _ o0 ho0 _ (by rw [hpay0]; exact hmem)
        · cases hp'
        · exact hndH _ o0 ho0 _ (by rw [hpay0]; exact hmem)
        · cases hp'
    rcases hqLive with rfl | hsc | ⟨oq, hoq⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · exact Or.inr (Or.inr ⟨oq, hoq, hStuck q oq trivial hoq⟩)
  exact ⟨freshOwnedH_of_incAtN_stuck hStuckSub, hden'⟩

/-- **Boundary 12/16 (`unfoldDef_sound`, exact-RC):** discharges BOTH `lk_tc_unfold_definition`
AND `lk_sf_tc_unfold_definition` directly in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, monomorphic
`0`-param real C0, polymorphic parameterized ONLY on `SfUnifiedPolyInstBridge`)! -/
theorem sfStrict_unfoldDef_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (heReach : sfRcReach cfg H R e)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hSmall : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64)
    (hSpineSmall : ∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64))
    (hBvr : ∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded)
    (hPoly : SfUnifiedPolyInstBridge cfg Ψ)
    (hQ : ∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if nxt = 0#64 then R else rcAdd1 R nxt, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  let ⟨h1, h2⟩ := (sfAssembly_sfUnifiedBundle_compiled (cfg := cfg) (Ψ := Ψ) hMeta).unfoldDef_sound
    hv hm.to_sfUnifiedInvAt heReach hd heT hSmall hSpineSmall hBvr hPoly hQ
  ⟨Or.inl (Or.inl h1), Or.inl (Or.inl h2)⟩

/-- **Boundary 13/16a (`accel_sound`, Plain `hooks = 0` directly preserving `SfStrictTcInvH`!):**
real compiled `lk_tc_accel_dispatch` when `cfg.base.hooks = 0#64` returns `0#64` on the exact same
heap (`H' = H`, `m' = m`, `0` `Γrem`, `0` extra hyps!). -/
theorem sfStrict_accel_plain_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k e m} {Q : Post t1}
    (hh0 : cfg.base.hooks = 0#64) (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ ar H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      ar = 0#64 → Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hmOrig := hm
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩ := hm
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hAccel
  dsimp only [lkTcAccelDispatchSpec]
  refine ⟨cfg.base.hooks, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  rw [ite_eq_left hh0]; exact hQ 0#64 H m (borrowStepH_refl S H) hmOrig rfl

/-- **Boundary 13/16b (`accel_sound`, full Plain + Live Mode-V `SF-4a`):** real compiled
`lk_tc_accel_dispatch` directly in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!) via `SF-D3`'s
`sfUnifiedTcLowerCicBundle_compiled`! -/
theorem sfStrict_accel_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hv : okV lps) (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if ar = 0#64 then R else rcAdd1 R ar, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  Or.inl (Or.inl ((sfAssembly_sfUnifiedBundle_compiled (cfg := cfg) (Ψ := Ψ) hMeta).accel_sound
    hv hm.to_sfUnifiedInvAt hd heT hQ))

/-- **Boundary 14/16 (`isBoolTrue_sound`, direct same-heap on `SfStrictTcInvH`!):**
real compiled `lk_tc_is_bool_true` directly on `SfStrictTcInvH` (`H' = H`, `m' = m`, `0` `Γrem`!)
with sharp `(∃ A, HasTypeCastB ... e' A)` (see `obstruct_isBoolTrue_nonempty_levels`!)! -/
theorem sfStrict_isBoolTrue_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H Fr Δ lps k e e' m} {Q : Post [i32]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (hQ : ∀ r m', SfStrictTcInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  have hmOrig := hm
  obtain ⟨fvSt, R, hat⟩ := hm
  let Γbool : Env := fun nm as bs xs m0 Q0 _ =>
    if nm = "lk_tc_is_bool_true" then
      ∀ (h1 : as = t1) (h2 : bs = [i32]),
        lkTcIsBoolTrueSpec (h1 ▸ xs) m0 (fun r => Q0 (h2 ▸ r)) (fun _ _ _ _ => False)
    else True
  have hTriv : ∀ {nm as bs} {S0 : Spec as bs}, nm ≠ "lk_tc_is_bool_true" → Γbool.Has nm S0 :=
    fun hne _ _ _ _ _ => by dsimp only [Γbool]; rw [ite_eq_right hne]; trivial
  have hEnvBool : SfLowerCalleeEnv Γbool Ψ :=
    { hSetErr := hTriv (by decide), hSyncEnv := hTriv (by decide), hIsEager := hTriv (by decide),
      hToProj := hTriv (by decide), hChkNat := hTriv (by decide), hChkLvl := hTriv (by decide),
      hBoolT := fun xs m0 Q0 X0 hs => by
        dsimp only [Γbool]; rw [ite_eq_left rfl]; intro h1 h2; exact hs,
      hNatZ := hTriv (by decide), hNatS := hTriv (by decide), hUnfold := hTriv (by decide),
      hSfUnfold := hTriv (by decide), hQuot := hTriv (by decide), hSfQuot := hTriv (by decide),
      hStrOfList := hTriv (by decide), hStrToCtor := hTriv (by decide),
      hLitTy := hTriv (by decide), hMapIns := hTriv (by decide), hMapFind := hTriv (by decide),
      hPsetIns := hTriv (by decide), hPsetCont := hTriv (by decide), hIsLet := hTriv (by decide),
      hFindFvar := hTriv (by decide), hCtorGet := hTriv (by decide),
      hWhnfFvar := hTriv (by decide), hAccel := hTriv (by decide) }
  have hBoolSpec : lkTcIsBoolTrueSpec (e, ()) m (fun (r, ()) _ => Q (r, ()) m)
      (fun _ _ _ _ => False) := by
    have h0 := UnivTcCicUnifiedWpState.sfu_isBoolTrue_sound hMeta hEnvBool hat.to_sfUnifiedInvAt hd
      (Q := fun (r, ()) _ => Q (r, ()) m) (fun r _ _ hres => hQ r m hmOrig hres)
    dsimp only [Γbool] at h0; rw [ite_eq_left rfl] at h0; exact h0 rfl rfl
  -- `lkTcIsBoolTrueSpec` is pure read-only (`m' = m`), so `fun (r, ()) _ => Q (r, ()) m` lifts!
  have hStrLoop : ∀ s len w0 w1 i rem {Q1 Q2 : Post [i32]} {m0 : Mem 64},
      (∀ r, Q1 r m0 → Q2 r m0) → lkStrEqU64LeLoop s len w0 w1 i rem Q1 m0 →
      lkStrEqU64LeLoop s len w0 w1 i rem Q2 m0 := by
    intro s len w0 w1 i rem; induction rem generalizing i with
    | zero => intro _ _ _ himp h; exact himp _ h
    | succ k ih =>
      intro _ _ _ himp ⟨b, Rb, hb, hbr⟩; refine ⟨b, Rb, hb, ?_⟩
      dsimp only at hbr ⊢
      by_cases hne : b.setWidth 32 ≠ lkU64LeWant (BitVec.ofNat 64 i) w0 w1
      · rw [ite_eq_left hne] at hbr ⊢; exact himp _ hbr
      · rw [ite_eq_right hne] at hbr ⊢; exact ih (i + 1) himp hbr
  have hStrEq : ∀ {s len w0 w1 m0} {Q1 Q2 : Post [i32]}, (∀ r, Q1 r m0 → Q2 r m0) →
      lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q1 m0 →
      lkCps lkStrEqU64LeSpec (s, len, w0, w1, ()) Q2 m0 := by
    intro s len w0 w1 m0 Q1 Q2 himp ⟨sz, R0, hsz, hbr⟩; refine ⟨sz, R0, hsz, ?_⟩
    dsimp only at hbr ⊢
    by_cases hne : sz ≠ len + 1#64
    · rw [ite_eq_left hne] at hbr ⊢; exact himp _ hbr
    · rw [ite_eq_right hne] at hbr ⊢; exact hStrLoop s len w0 w1 0 len.toNat himp hbr
  have hObjTag : ∀ {o m0} {Q1 Q2 : Post [i32]}, (∀ r, Q1 r m0 → Q2 r m0) →
      lkCps lkObjTagSpec (o, ()) Q1 m0 → lkCps lkObjTagSpec (o, ()) Q2 m0 := by
    intro o m0 Q1 Q2 himp h; dsimp only [lkCps, lkObjTagSpec] at h ⊢
    by_cases hsc : isTaggedScalar o = true
    · rw [ite_eq_left hsc] at h ⊢; exact himp _ h
    · rw [ite_eq_right hsc] at h ⊢
      rcases h with ⟨hdr, R0, hm0, hq⟩; exact ⟨hdr, R0, hm0, himp _ hq⟩
  have hCtorGet : ∀ {o idx m0} {Q1 Q2 : Post t1}, (∀ r, Q1 r m0 → Q2 r m0) →
      lkCps lkCtorGetSpec (o, idx, ()) Q1 m0 → lkCps lkCtorGetSpec (o, idx, ()) Q2 m0 := by
    intro o idx m0 Q1 Q2 himp ⟨v0, R0, hm0, hq⟩; exact ⟨v0, R0, hm0, himp _ hq⟩
  have hNameStr1 : ∀ {p len w0 m0} {Q1 Q2 : Post [i32]}, (∀ r, Q1 r m0 → Q2 r m0) →
      lkCps lkNameIsStr1Spec (p, len, w0, ()) Q1 m0 →
      lkCps lkNameIsStr1Spec (p, len, w0, ()) Q2 m0 := by
    intro p len w0 m0 Q1 Q2 himp h; dsimp only [lkCps, lkNameIsStr1Spec] at h ⊢
    by_cases hsc : (p &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hsc] at h ⊢; exact himp _ h
    · rw [ite_eq_right hsc] at h ⊢
      refine hObjTag (fun (t, ()) h1 => ?_) h; dsimp only at h1 ⊢
      by_cases ht1 : t ≠ 1#32
      · rw [ite_eq_left ht1] at h1 ⊢; exact himp _ h1
      · rw [ite_eq_right ht1] at h1 ⊢
        refine hCtorGet (fun (pre, ()) h2 => ?_) h1; dsimp only at h2 ⊢
        by_cases hpre : (pre &&& 1#64) = 0#64
        · rw [ite_eq_left hpre] at h2 ⊢; exact himp _ h2
        · rw [ite_eq_right hpre] at h2 ⊢
          exact hCtorGet (fun (s, ()) h3 => hStrEq himp h3) h2
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hBoolT
  dsimp only [lkTcIsBoolTrueSpec] at hBoolSpec ⊢
  refine hObjTag (fun (t, ()) h1 => ?_) hBoolSpec; dsimp only at h1 ⊢
  by_cases ht4 : t ≠ 4#32
  · rw [ite_eq_left ht4] at h1 ⊢; exact h1
  · rw [ite_eq_right ht4] at h1 ⊢
    refine hCtorGet (fun (nm, ()) h2 => ?_) h1; dsimp only at h2 ⊢
    by_cases hnm : (nm &&& 1#64) ≠ 0#64
    · rw [ite_eq_left hnm] at h2 ⊢; exact h2
    · rw [ite_eq_right hnm] at h2 ⊢
      refine hObjTag (fun (tn, ()) h3 => ?_) h2; dsimp only at h3 ⊢
      by_cases htn : tn ≠ 1#32
      · rw [ite_eq_left htn] at h3 ⊢; exact h3
      · rw [ite_eq_right htn] at h3 ⊢
        refine hCtorGet (fun (pre, ()) h4 => ?_) h3
        refine hNameStr1 (fun (isB, ()) h5 => ?_) h4; dsimp only at h5 ⊢
        by_cases hb0 : isB = 0#32
        · rw [ite_eq_left hb0] at h5 ⊢; exact h5
        · rw [ite_eq_right hb0] at h5 ⊢
          exact hCtorGet (fun (s, ()) h6 => hStrEq (fun _ hq => hq) h6) h5

/-- **Boundary 15/16 (`isNatSucc_sound`, exact-RC):** real compiled `lk_tc_is_nat_succ` directly
in `sfFullCompiledTcEnv Ψ` (`0` `LkDecDropSafe`, `0` `Γrem`!) via `SF-D3`'s
`sfUnifiedTcLowerCicBundle_compiled`! -/
theorem sfStrict_isNatSucc_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e eE m} {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if r = 0#64 then R else rcAdd1 R r, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_nat_succ" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) :=
  Or.inl (Or.inl ((sfAssembly_sfUnifiedBundle_compiled (cfg := cfg) (Ψ := Ψ) hMeta).isNatSucc_sound
    hm.to_sfUnifiedInvAt he hQ))

/-- **Boundary 16/16 (`strLitToCtor_sound`, 100% VERBATIM, UNCONDITIONAL `0`-`LkAllStuck`
`BorrowStepH` & `FreshOwnedH`!):** real compiled `lk_str_lit_to_ctor` directly on `SfStrictTcInvH`
+ `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `LkAllStuck`, `0` extra hyps!)! -/
theorem sfStrict_strLitToCtor_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H S Fr Δ lps k e e' Aty m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e')
    (heT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨eE, he, _, _, htr⟩ := hd
  obtain ⟨fvSt, R, ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩ := hm
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ Fr.tcFr.mem
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive Fr.tcFr.allocs) Frest := sfu_extFramed hFr hcs
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h => headCell_eq_dyn_sb hmem
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hStrToCtor
  refine ⟨H, eE, allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, hSt.2.2.1.1, hSt.2.2.2.2.2.1, he,
    hExtFr, by dsimp only [Frest]; fperm hmem, fun r H' m' hFr' hm' hr => ?_⟩
  obtain ⟨hext', hb', hPres⟩ := sfStrictTcBodyAt_repack_freshRc hFr hdisj hSt hcs hfl hcompat hndV
    hch hlp hrlp hng hHeadM hFr' (by dsimp only [Frest] at hm'; fperm hm')
  have hmInv' : SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' :=
    ⟨fvSt, _, hb', headPin_preserve_sb hp hPres⟩
  refine hQ r H' m' (borrowStepH_of_heapExt hext') hmInv' fun hr0 => ?_
  obtain ⟨bs, rfl, hliveR⟩ := hr hr0
  rw [ite_eq_right hr0] at hFr'
  have hPayWf' := sfStrictTcBodyAt_to_payWf hb'
  have hwf' := hmInv'.to_heapWf
  have hEmd' : ∀ p e0, LiveExprIn H' p e0 → LkExprEmptyMData e0 := fun p e0 he0 =>
    (hb'.2.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.choose_spec.2.1.2.2.1.2.2
      p e0 he0).2
  have hFrO := freshOwnedH_of_lkFreshRcOk hSt.1 hSt.2.1 hfp hFr' hPayWf'
    (fun q o _ hq hrc c hc => liveExprIn_ctorOnly_reach hwf' hEmd' hliveR q o hq hrc c hc)
  cases htr
  have hfold : ∀ (cps : List Nat) (acc : LkExpr), lkExprNoProj acc →
      UnivTcFullCicBase.lkExprLC acc →
      let consC := LkExpr.app (.const (lkStrName2 "List" "cons") [.zero])
        (.const (lkStrName1 "Char") [])
      let ofNatC := LkExpr.const (lkStrName2 "Char" "ofNat") []
      let res := cps.foldr
        (fun cp a => .app (.app consC (.app ofNatC (.lit (.natVal cp)))) a) acc
      lkExprNoProj res ∧ UnivTcFullCicBase.lkExprLC res := by
    intro cps acc hnp hlc; induction cps with
    | nil => exact ⟨hnp, hlc⟩
    | cons _ tl ih =>
      exact ⟨⟨⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩, ih.1⟩,
        (lkExprLC_app_iff _ _).mpr
          ⟨(lkExprLC_app_iff _ _).mpr ⟨(lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩,
            (lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩⟩, ih.2⟩⟩
  have hfl := hfold (lkUtf8CodePoints bs)
    (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))
    ⟨trivial, trivial⟩ ((lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩)
  exact ⟨hFrO.2, trStrLit bs,
    ⟨lkStrLitToCtorPure bs, hliveR, (lkExprLC_app_iff _ _).mpr ⟨rfl, hfl.2⟩,
      trExprCohSub_of_noProj ⟨trivial, hfl.1⟩, trExprS_lkStrLitToCtorPure bs⟩, heT⟩

/-! ## 2. Bundled `16/16` `SfStrictCicRcDischarged` Certificate (`0` `Γrem`!) -/

/-- **Complete `16/16` Zero-`Γrem` Discharge of `SfAssemblyCicRcBoundary`** directly on
`SfStrictTcInvH` / `SfStrictTcInvHAt` inside `sfFullCompiledTcEnv Ψ` (`0` mocks, `0` `Env.override`,
`0` `LkHeapLevelSizeWf`, `0` `SfMapEvictSafe`!)! -/
structure SfStrictCicRcDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  inc_ok : ∀ fvSt H R S Fr Δ lps k o m (Q : Post []),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S → LkLiveObjAtH H o →
    (∀ H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (rcAdd1 R o) Fr Δ lps k m' → Q () m') →
    sfFullCompiledTcEnv Ψ "lk_inc" t1 [] (o, ()) m Q (fun _ _ _ _ => False)
  dec_drop_owned_ok : ∀ fvSt H R Fr Δ lps k o m (Q : Post [i32]),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R o) Fr Δ lps k m →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' → Q r m') →
    sfFullCompiledTcEnv Ψ "lk_dec" t2 [i32] (cfg.base.rt, o, ()) m Q (fun _ _ _ _ => False)
  checkLevel_ok : ∀ H S Fr Δ lps k u uE m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveLevelIn H u uE →
    (∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ u', lkLevelToVLevel lps uE = some u') → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_check_level" t2 [i32] (cfg.base.tc, u, ()) m Q
      (fun _ _ _ _ => False)
  levelMkSucc_ok : ∀ fvSt H R Fr Δ lps k u uE m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R u) Fr Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ uE) ∧ (LkLevel.succ uE).DepthBounded) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_level_mk_succ" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False)
  exprMkSort_ok : ∀ fvSt H R Fr Δ lps k u uE m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R u) Fr Δ lps k m →
    LiveLevelIn H u uE → uE.DepthBounded →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.sort uE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_sort" t2 t1 (cfg.base.rt, u, ()) m Q
      (fun _ _ _ _ => False)
  levelEquiv_ok : ∀ H S Fr Δ lps k u1 u2 u1E u2E m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveLevelIn H u1 u1E → LiveLevelIn H u2 u2E →
    (∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_level_is_equivalent" t4 [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  mapInsert_ok : ∀ fvSt H R Fr Δ lps k (slot : SfCacheSlot) kE val m (Q : Post [i32]),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    SfCacheSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot kE val →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_map_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, kE, val, ()) m Q
      (fun _ _ _ _ => False)
  psetInsert_ok : ∀ fvSt H R Fr Δ lps k (slot : SfPsetSlot) a b m (Q : Post [i32]),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    SfPsetSlot.unifiedEntryOk InBound bud env oc lkenv lps v fvSt H slot a b →
    (∀ r H' m', H ⊆_heap H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_pset_insert" t5 [i32]
      (cfg.base.rt, cfg.base.pool, slot.addr cfg.base.st, a, b, ()) m Q
      (fun _ _ _ _ => False)
  mapFind_infer_sound : ∀ H S Fr Δ lps k (io : Bool) e eE m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    LiveExprIn H e eE → LkExprFVarsIn Δ eE → UnivTcFullCicBase.lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ io eE →
    (∀ hit H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (hit ≠ 2#64 → hit ≠ 0#64 → SfTcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE hit) →
      Q (hit, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_map_find" t4 t1
      (cfg.base.rt, cfg.base.pool,
        if io = true then cfg.base.st + 64#64 else cfg.base.st + 40#64, e, ()) m Q
      (fun _ _ _ _ => False)
  litType_ok : ∀ fvSt H R S Fr Δ lps k lit l m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S → LiveLitIn H lit l →
    ((∃ n, l = .natVal n) → env.constants vNameNat ≠ none) →
    ((∃ bs, l = .strVal bs) → env.constants vNameString ≠ none) →
    (∀ ty H' m', BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if ty = 0#64 then R else rcAdd1 R ty) Fr Δ lps k m' →
      (ty ≠ 0#64 → FreshOwnedH H H' S ty ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' Δ (.lit l) ty) →
      Q (ty, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lit_type" t2 t1 (cfg.base.rt, lit, ()) m Q (fun _ _ _ _ => False)
  lctxWhnfFvar_ok : ∀ fvSt H R S Fr Δ lps k e e' m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H' = H.incAtN r 1 ∧ LkLiveObjAtH H r ∧
        denVOfHC InBound bud env oc lkenv lps v H' Δ r e') → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_whnf_fvar" t2 t1 (cfg.base.tc + 8#64, e, ()) m Q
      (fun _ _ _ _ => False)
  unfoldDef_sound : ∀ fvSt H R Fr Δ lps k e e' Aty m (Q : Post t1), okV lps →
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m → sfRcReach cfg H R e →
    (hd : denVOfHC InBound bud env oc lkenv lps v H Δ e e') →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) →
      dv.toConstantVal.levelParams.length < 2 ^ 64) →
    (∀ fn revA, hd.choose = lkMkAppSpine fn revA →
      revA.length < 2 ^ 64 ∧ (∀ nm us, fn = .const nm us → us.length < 2 ^ 64)) →
    (∀ nm dv, lkenv.find? nm = some (.defnInfo dv) → dv.value.BVarRangeBounded) →
    SfUnifiedPolyInstBridge cfg Ψ →
    (∀ nxt H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if nxt = 0#64 then R else rcAdd1 R nxt, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' →
      (nxt ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ nxt r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (nxt, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) ∧
    sfFullCompiledTcEnv Ψ "lk_sf_tc_unfold_definition" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  accel_sound : ∀ fvSt H R Fr Δ lps k e e' Aty m (Q : Post t1), okV lps →
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ ar H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if ar = 0#64 then R else rcAdd1 R ar, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' →
      (ar ≠ 0#64 → ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ ar r' ∧
        IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (ar, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_accel_dispatch" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  isBoolTrue_sound : ∀ H Fr Δ lps k e e' m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    (∀ r m', SfStrictTcInvH cfg Ψ H Fr Δ lps k m' →
      (r ≠ 0#32 → (∃ A, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A) →
        e' = vBoolCtor true) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_is_bool_true" t1 [i32] (e, ()) m Q (fun _ _ _ _ => False)
  isNatSucc_sound : ∀ fvSt H R Fr Δ lps k e eE m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H'
        (if r = 0#64 then R else rcAdd1 R r, Fr.tcFr.allocs, Fr.tcFr.mem) Δ lps k m' →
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
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
    (∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False)

/-- Direct `0`-`Γrem` assembly of ALL `16/16` `SfAssemblyCicRcBoundary` functions on
`sfFullCompiledTcEnv Ψ`! -/
theorem sfStrict_cicRcDischarged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfStrictCicRcDischarged cfg Ψ where
  inc_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_inc_ok
  dec_drop_owned_ok := fun _ _ _ _ _ _ _ _ _ _ => sfStrict_dec_drop_owned_ok
  checkLevel_ok := fun _ _ _ _ _ _ _ _ _ _ => sfStrict_checkLevel_ok
  levelMkSucc_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_levelMkSucc_owned_ok
  exprMkSort_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkSort_owned_ok
  levelEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_levelEquiv_ok
  mapInsert_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_mapInsert_ok hMeta
  psetInsert_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_psetInsert_ok hMeta
  mapFind_infer_sound := fun _ _ _ _ _ _ _ _ _ _ _ =>
    sfStrict_mapFind_infer_sound hMeta.castMeta.inBound_wf
  litType_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_litType_ok hMeta
  lctxWhnfFvar_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_lctxWhnfFvar_ok hMeta
  unfoldDef_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ hv => sfStrict_unfoldDef_sound hv hMeta
  accel_sound := fun _ _ _ _ _ _ _ _ _ _ _ _ hv => sfStrict_accel_sound hv hMeta
  isBoolTrue_sound := fun _ _ _ _ _ _ _ _ _ => sfStrict_isBoolTrue_sound hMeta
  isNatSucc_sound := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_isNatSucc_sound hMeta
  strLitToCtor_sound := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_strLitToCtor_sound

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_inc_ok
#assert_std3 sfStrict_inc_freshOwned_ok
#assert_std3 sfStrict_dec_drop_owned_ok
#assert_std3 sfStrict_dec_drop_owned_step_ok
#assert_std3 sfStrict_dec_drop_stuck_ok
#assert_std3 sfStrict_checkLevel_ok
#assert_std3 sfStrict_levelMkSucc_owned_ok
#assert_std3 sfStrict_levelMkSucc_stuck_ok
#assert_std3 sfStrict_exprMkSort_owned_ok
#assert_std3 sfStrict_exprMkSort_stuck_ok
#assert_std3 sfStrict_levelEquiv_ok
#assert_std3 sfStrict_mapInsert_ok
#assert_std3 sfStrict_psetInsert_ok
#assert_std3 sfStrict_mapFind_infer_sound
#assert_std3 sfStrict_litType_ok
#assert_std3 sfStrict_lctxWhnfFvar_ok
#assert_std3 sfStrict_lctxWhnfFvar_stuck_ok
#assert_std3 sfStrict_unfoldDef_sound
#assert_std3 sfStrict_accel_plain_sound
#assert_std3 sfStrict_accel_sound
#assert_std3 sfStrict_isBoolTrue_sound
#assert_std3 sfStrict_isNatSucc_sound
#assert_std3 sfStrict_strLitToCtor_sound
#assert_std3 SfStrictCicRcDischarged
#assert_std3 sfStrict_cicRcDischarged_of_fullCompiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
