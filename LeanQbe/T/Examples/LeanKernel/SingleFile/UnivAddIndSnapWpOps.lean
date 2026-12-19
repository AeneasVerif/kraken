/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Real Compiled `6/6` `lk_sf_ind_*` Callbacks & `lk_sf_ad_add_inductive` → `LkIndHeapExtFaithful`
(`SingleFile/UnivAddIndSnapWpOps`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) Wave-E5 `hTc-C` Part-2 module proving:

1. **Zero-Shadowing Compiled Inductive Environments (`sfIndCbEnv` & `sfAddIndSnapEnv`):**
   - `sfIndCbEnv ro Ψ Γalg` folds ALL `12` real C0 functions of `lkSfIndHelperSrc_fns ⊆
     lkSfFullMod.fns` (`6` helpers + ALL `6` `LkIndTcOps` callbacks) directly over `sfCbBaseEnv Ψ
     Γalg` (specializing to `SF-E4-TcZeroAlg`'s `sfFullTcEnv Ψ Γrem` with `Γalg := envOr
     (sfAlgAllCompiledEnv Ψ) Γrem`!).
   - `sfAddIndSnapEnv ro Ψ Γalg S_addInd` folds ALL `14` real C0 functions of
     `sfAddIndWrapperFns = lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns` (adding compiled
     `lk_sf_ad_add_inductive_run` + `lk_sf_ad_add_inductive`) over `sfAddIndSnapBaseEnv`
     (`lk_tc_state_init` → `lkTcStateInitExtSpec`, `lk_tc_state_destroy` →
     `sfTcStateDestroyGenSpec`, `lk_env_add_inductive` → `S_addInd`).
   - Proves `SpecMono` for `lk_tc_whnf`, `lk_tc_infer`, `lk_tc_ensure_type` and proves `.Has` for
     ALL `6/6` `lk_sf_ind_*` callbacks, `lk_sf_ad_add_inductive_run`, and `lk_sf_ad_add_inductive`.
2. **Direct Zero-Mock Discharge of `LkIndHeapExtFaithful` (`lkIndHeapExtFaithful_of_compiled`):**
   - Discharges `LkIndHeapExtFaithful` directly from `sfMHeapExtFrameOk_real rt` +
     `sfTcStateExtFrameOk_real rt` + real compiled `lk_sf_ad_add_inductive` WP, AND proves
     `lk_sf_ad_add_inductive_compiled_phase1_ext_wp` directly on `Func.wpRoInd` of literal
     `lk_sf_ad_add_inductive.body`!
3. **`lctx`-Aware Dynamic-`tc` Alloc/Teardown & ALL `6/6` Compiled `lk_sf_ind_*` Soundness:**
   - Proves `sfIndSnap_alloc_tc_lctx_twoZoneExt` (supporting BOTH `lctx = 0#64` AND non-null
     `lctx` with `lkIncSpec_twoZoneExt`!) and `sfIndSnap_teardown_invLp0_ind_u64` (exact `i64`
     sibling of `sfCb_teardown_invLp0_ind_u32`).
   - Proves soundness of ALL `6/6` real compiled `lk_sf_ind_*` callbacks inside `sfIndCbEnv` (and
     lifted to `sfAddIndSnapEnv`): `whnf`, `infer`, `check`, `ensure_sort`, `ensure_type`, and
     `is_def_eq`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers (LkTwoZoneWf lkTwoZoneShareStep)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.Inductive
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Env2
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL1Dec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclOwned
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (LkRcInv rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCore2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpInit
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpDest
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAddIndSnapWpOps leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)

local macro "mlistO" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))

/-! ## 1. Zero-Shadowing Compiled Environments & All `14/14` `.Has` Theorems -/

private theorem lkTcInitSpec_mono_o : SpecMono lkTcInitSpec := by
  rintro ⟨tc, st, saf, mrd, fl, hk, ⟨⟩⟩ m Q1 Q2 _ _ ⟨pool, R, hm, hk1⟩ himp
  exact ⟨pool, R, hm, fun m1 hm1 => himp _ _ (hk1 m1 hm1)⟩

private theorem lkTcClearErrSpec_mono_o : SpecMono lkTcClearErrSpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ ⟨st, rt, err, pad, e1, e2, nm, R, hm, hk⟩ himp
  refine ⟨st, rt, err, pad, e1, e2, nm, R, hm, fun m1 hm1 => ?_⟩
  have h1 := hk m1 hm1
  by_cases he1 : e1 ≠ 0#64
  · rw [ite_eq_left he1] at h1 ⊢
    refine lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => ?_
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h2 ⊢
      refine lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => ?_
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h3 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h3 fun _ m4 h4 => himp _ _ h4
      · rw [ite_eq_right hnm] at h3 ⊢; exact himp _ _ h3
    · rw [ite_eq_right he2] at h2 ⊢
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h2 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right hnm] at h2 ⊢; exact himp _ _ h2
  · rw [ite_eq_right he1] at h1 ⊢
    by_cases he2 : e2 ≠ 0#64
    · rw [ite_eq_left he2] at h1 ⊢
      refine lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => ?_
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h2 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ m3 h3 => himp _ _ h3
      · rw [ite_eq_right hnm] at h2 ⊢; exact himp _ _ h2
    · rw [ite_eq_right he2] at h1 ⊢
      by_cases hnm : nm ≠ 0#64
      · rw [ite_eq_left hnm] at h1 ⊢
        exact lkDecCoreSpec_mono _ _ _ _ _ _ h1 fun _ m2 h2 => himp _ _ h2
      · rw [ite_eq_right hnm] at h1 ⊢; exact himp _ _ h1

private theorem lkTcDestroySpec_mono_o : SpecMono lkTcDestroySpec := by
  rintro ⟨tc, ⟨⟩⟩ m Q1 Q2 _ _ h himp
  dsimp only [lkTcDestroySpec] at h ⊢
  refine lkTcClearErrSpec_mono_o _ _ _ _ _ _ h
    fun () m1 ⟨st, rt, R1, hm1, hd⟩ => ⟨st, rt, R1, hm1, ?_⟩
  rcases hd with ⟨hd0, ni, pool, Rl, hml, hkl⟩
  exact ⟨hd0, ni, pool, Rl, hml, fun m2 hm2 =>
    lkDecCoreSpec_mono _ _ _ _ _ _ (hkl m2 hm2) fun _ m3 ⟨lp, hk, R2, hm3, hk3⟩ =>
      ⟨lp, hk, R2, hm3, fun m4 hm4 => himp _ _ (hk3 m4 hm4)⟩⟩

private theorem lkExprMapClearLoop_mono_o {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprMapSlot} {m : Mem 64},
      lkExprMapClearLoop rt es i ss k1 m → lkExprMapClearLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#32
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprMapClearLoop_mono_o hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprMapClearLoop_mono_o hi hbr

private theorem lkExprMapClearSpec_mono_o : SpecMono lkExprMapClearSpec := by
  rintro ⟨rt, mp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprMapClearLoop_mono_o
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkExprPsetClearLoop_mono_o {rt es : BitVec 64} {k1 k2 : Mem 64 → Prop}
    (hi : ∀ m, k1 m → k2 m) :
    ∀ {i : Nat} {ss : List LkExprPsetSlot} {m : Mem 64},
      lkExprPsetClearLoop rt es i ss k1 m → lkExprPsetClearLoop rt es i ss k2 m
  | _, [], _, h => hi _ h
  | _, s :: _, _, ⟨hR, hbr⟩ => by
    refine ⟨hR, ?_⟩
    by_cases h1 : s.st = 1#64
    · rw [ite_eq_left h1] at hbr ⊢
      exact lkCps_mono lkDecCoreSpec_mono hbr fun _ _ ⟨hR1, hd2⟩ =>
        ⟨hR1, lkCps_mono lkDecCoreSpec_mono hd2 fun _ _ ⟨R2, hm2, hk2⟩ =>
          ⟨R2, hm2, fun m3 hm3 => lkExprPsetClearLoop_mono_o hi (hk2 m3 hm3)⟩⟩
    · rw [ite_eq_right h1] at hbr ⊢; exact lkExprPsetClearLoop_mono_o hi hbr

private theorem lkExprPsetClearSpec_mono_o : SpecMono lkExprPsetClearSpec := by
  rintro ⟨rt, sp, ⟨⟩⟩ m Q1 Q2 _ _ ⟨es, cap, len, R, hm, hbr⟩ himp
  refine ⟨es, cap, len, R, hm, ?_⟩
  by_cases hes : es = 0#64
  · rw [ite_eq_left hes] at hbr ⊢; exact fun m1 hm1 => himp _ _ (hbr m1 hm1)
  · rw [ite_eq_right hes] at hbr ⊢
    rcases hbr with ⟨slots, hsl, hfit, hlp⟩
    exact ⟨slots, hsl, hfit, lkExprPsetClearLoop_mono_o
      (fun m1 ⟨oldL, R1, hm1, hk1⟩ => ⟨oldL, R1, hm1, fun m2 hm2 => himp _ _ (hk1 m2 hm2)⟩) hlp⟩

private theorem lkTcStateClearCachesSpec_mono_o : SpecMono lkTcStateClearCachesSpec := by
  rintro ⟨st, ⟨⟩⟩ m Q1 Q2 _ _ ⟨rt, R, hm, hc⟩ himp
  refine ⟨rt, R, hm, lkCps_mono lkExprMapClearSpec_mono_o hc fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_o h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_o h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_o h fun () _ h =>
    lkCps_mono lkExprMapClearSpec_mono_o h fun () _ h =>
    lkCps_mono lkExprPsetClearSpec_mono_o h fun () _ h =>
    lkCps_mono lkExprPsetClearSpec_mono_o h fun () m' hq => himp () m' hq⟩

private theorem cWrapExpE_mono_o {Γc : Env} {fn : Sym} {as : List Ty} {tc : BitVec 64}
    {mkArgs : BitVec 64 → Tup Val as} {m : Mem 64} {Q1 Q2 : Post t1} {X1 X2 : XPost}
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

private theorem sfAsmCallSpec_coreE_mono (Ψ : CodeSpecEnv) (Γalg : Env) {fn : Fn}
    (hcore : fn ∈ lkTcCoreRecFns)
    (hspec : ∀ Γc xs m Q X,
      lkTcCoreStepEnv Γc fn.name fn.as fn.rs xs m Q X →
      ∀ Q2 X2, (∀ r m', Q r m' → Q2 r m') →
      lkTcCoreStepEnv Γc fn.name fn.as fn.rs xs m Q2 X2) :
    SpecMono (sfAsmCallSpec Ψ Γalg fn.name fn.as fn.rs) := by
  intro xs m Q1 Q2 _ _ h himp
  have hfn : fn ∈ lkTcFullRecMod.fns := lkTcFullRecMod_mem_core hcore
  rcases (Env.override_pos (List.mem_map_of_mem hfn)).mp h with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
  · cases k with
    | zero => exact False.elim hk
    | succ k' =>
      refine sfAssemblyRec_envSub_full Ψ Γalg fn.name fn.as fn.rs xs m Q2 _
        (Or.inl ⟨hsig, k' + 1, ?_⟩)
      exact lkTcFullRecEnv_core_intro hcore
        (hspec _ xs m Q1 _ ((lkTcFullStepEnv_core hcore).mp hk) Q2 _ himp)
  · exfalso
    have hdisj :=
      (List.nodup_append.mp (lkTcFullRecMod_moduleRecOk (sfAssemblyExtEnv Ψ Γalg)).nodup).2.2
    obtain ⟨ex, hex, heq⟩ := List.mem_map.mp hsig
    exact hdisj fn.name (List.mem_map_of_mem hfn) ex.name (List.mem_map_of_mem hex)
      (congrArg Prod.fst heq).symm

private theorem sfIndHelper_fns_eq :
    lkSfIndHelperSrc_fns =
      [ lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err
      , lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc
      , lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check
      , lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq ] := rfl

private theorem sfAddInd_fns_eq :
    lkSfAddIndSrc_fns = [lk_sf_ad_add_inductive_run, lk_sf_ad_add_inductive] := rfl

private theorem sfCbBaseEnv_xFree_o (Ψ : CodeSpecEnv) (Γalg : Env) :
    EnvXFree (sfCbBaseEnv Ψ Γalg) := fun _ _ _ _ _ _ _ _ h => h

private theorem foldFnEnv_lift_prev {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {fns : List Fn} {g : Sym} {as bs : List Ty} {S : Spec as bs}
    (hnot : g ∉ fns.map Fn.name)
    (h : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Γ₀ g as bs xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (foldFnEnv ro Ψ Γ₀ fns).Has g S := fun xs m Q X hs => by
  rw [foldFnEnv_eq_of_not_mem hnot]
  exact h xs m Q (hxf xs m Q X (fun _ _ _ _ => False) hs)

private theorem foldFnEnv_has_split_o {ro : RoState} {Ψ : CodeSpecEnv} {Γ₀ : Env}
    {pre suf : List Fn} {f : Fn} {S : Spec f.as f.rs}
    (hx0 : EnvXFree Γ₀)
    (hnot : f.name ∉ suf.map Fn.name)
    (hwp : ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) →
      Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ pre) Ψ f.body xs m Q (fun _ _ _ _ => False))
    (hxf : S.XFree) :
    (foldFnEnv ro Ψ Γ₀ (pre ++ f :: suf)).Has f.name S :=
  foldFnEnv_has_of_wpRoInd_split hx0 hnot hwp hxf

private theorem foldFnEnv_mono_base {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ (fns : List Fn) {Γ₁ Γ₂ : Env},
      (∀ g as bs xs m P E, Γ₁ g as bs xs m P E → Γ₂ g as bs xs m P E) →
      ∀ g as bs xs m P E, foldFnEnv ro Ψ Γ₁ fns g as bs xs m P E →
        foldFnEnv ro Ψ Γ₂ fns g as bs xs m P E
  | [], _, _, hle, g, as, bs, xs, m, P, E, h => by
    dsimp only [foldFnEnv] at h ⊢; exact hle g as bs xs m P _ h
  | f :: fs, Γ₁, Γ₂, hle, g, as, bs, xs, m, P, E, h => by
    rw [foldFnEnv_cons] at h ⊢
    refine foldFnEnv_mono_base fs (fun g0 as0 bs0 xs0 m0 P0 E0 h0 => ?_) g as bs xs m P E h
    dsimp only [extendFnEnv] at h0 ⊢
    by_cases hg : g0 = f.name
    · rw [ite_eq_left hg] at h0 ⊢
      rcases h0 with ⟨has, hrs, hwp⟩
      exact ⟨has, hrs, wpRoInd_conseq (RoState.CodeExtends.refl ro) hle
        (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m0 hwp⟩
    · rw [ite_eq_right hg] at h0 ⊢; exact hle g0 as0 bs0 xs0 m0 P0 _ h0

private theorem sep_cell64_read_recover_o {A P : Mem 64 → Prop} {a v : BitVec 64} {m : Mem 64}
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

/-- `SpecMono` for compiled `lk_tc_whnf` in `sfAssemblyFullEnv Ψ Γalg`. -/
theorem sfAsmCallSpec_whnf_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_whnf" t2 t1) :=
  sfAsmCallSpec_coreE_mono Ψ Γalg (fn := lk_tc_whnf)
    (by dsimp only [lkTcCoreRecFns]; mlistO)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_o (X1 := X1) (X2 := X2) h hi)

/-- `SpecMono` for compiled `lk_tc_infer` in `sfAssemblyFullEnv Ψ Γalg`. -/
theorem sfAsmCallSpec_infer_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_infer" t2 t1) :=
  sfAsmCallSpec_coreE_mono Ψ Γalg (fn := lk_tc_infer)
    (by dsimp only [lkTcCoreRecFns]; mlistO)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_o (X1 := X1) (X2 := X2) h hi)

/-- `SpecMono` for compiled `lk_tc_ensure_type` in `sfAssemblyFullEnv Ψ Γalg`. -/
theorem sfAsmCallSpec_ensureType_mono (Ψ : CodeSpecEnv) (Γalg : Env) :
    SpecMono (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_type" t2 t1) :=
  sfAsmCallSpec_coreE_mono Ψ Γalg (fn := lk_tc_ensure_type)
    (by dsimp only [lkTcCoreRecFns]; mlistO)
    (fun _ _ _ _ X1 h _ X2 hi => cWrapExpE_mono_o (X1 := X1) (X2 := X2) h hi)

/-- Zero-shadowing inductive callback environment folding ALL `12` real compiled C0 functions of
`lkSfIndHelperSrc_fns ⊆ lkSfFullMod.fns` (`6` helpers + ALL `6` `lk_sf_ind_*` callbacks!) directly
over `sfCbBaseEnv Ψ Γalg` (specializing to `SF-E4-TcZeroAlg`'s `sfFullTcEnv Ψ Γrem` with
`Γalg := envOr (sfAlgAllCompiledEnv Ψ) Γrem`!). -/
@[expose] def sfIndCbEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) : Env :=
  foldFnEnv ro Ψ (sfCbBaseEnv Ψ Γalg) lkSfIndHelperSrc_fns

theorem sfIndCbEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    EnvXFree (sfIndCbEnv ro Ψ Γalg) :=
  foldFnEnv_xFree ro Ψ (sfCbBaseEnv Ψ Γalg) lkSfIndHelperSrc_fns

/-- Zero-shadowing base environment extending `sfCbBaseEnv Ψ Γalg` monotonically (`Or`, zero
shadowing!) with real compiled `lk_tc_state_init` (`lkTcStateInitExtSpec`), real freeing
`lk_tc_state_destroy` (`sfTcStateDestroyGenSpec`), and `lk_env_add_inductive` (`S_addInd`). -/
@[expose] def sfAddIndSnapBaseEnv (Ψ : CodeSpecEnv) (Γalg : Env)
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]) : Env :=
  fun f as bs xs m Q _ =>
    (f = "lk_tc_state_init" ∧
      ∃ (ha : as = [i64, i64, i64, i64]) (hb : bs = [i32]),
        lkTcStateInitExtSpec (ha ▸ xs) m (hb ▸ Q) (fun _ _ _ _ => False)) ∨
    (f = "lk_tc_state_destroy" ∧
      ∃ (ha : as = [i64]) (hb : bs = []),
        sfTcStateDestroyGenSpec (ha ▸ xs) m (hb ▸ Q) (fun _ _ _ _ => False)) ∨
    (f = "lk_env_add_inductive" ∧
      ∃ (ha : as = [i64, i64, i64, i64, i64]) (hb : bs = [i32]),
        S_addInd (ha ▸ xs) m (hb ▸ Q) (fun _ _ _ _ => False)) ∨
    sfCbBaseEnv Ψ Γalg f as bs xs m Q (fun _ _ _ _ => False)

theorem sfAddIndSnapBaseEnv_xFree (Ψ : CodeSpecEnv) (Γalg : Env)
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]) :
    EnvXFree (sfAddIndSnapBaseEnv Ψ Γalg S_addInd) := fun _ _ _ _ _ _ _ _ h => h

/-- Zero-shadowing full `.inductDecl` snap environment folding ALL `14` real compiled C0 functions
of `sfAddIndWrapperFns = lkSfIndHelperSrc_fns ++ lkSfAddIndSrc_fns ⊆ lkSfFullMod.fns` over
`sfAddIndSnapBaseEnv Ψ Γalg S_addInd`! -/
@[expose] def sfAddIndSnapEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]) : Env :=
  foldFnEnv ro Ψ (sfAddIndSnapBaseEnv Ψ Γalg S_addInd) sfAddIndWrapperFns

theorem sfAddIndSnapEnv_xFree (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32]) :
    EnvXFree (sfAddIndSnapEnv ro Ψ Γalg S_addInd) :=
  foldFnEnv_xFree ro Ψ (sfAddIndSnapBaseEnv Ψ Γalg S_addInd) sfAddIndWrapperFns

/-- Every non-entrypoint symbol (`lkSfAddIndSrc_fns`-free) derived in `sfIndCbEnv ro Ψ Γalg` lifts
unconditionally into `sfAddIndSnapEnv ro Ψ Γalg S_addInd`! -/
theorem sfIndCbEnv_le_snapEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    (S_addInd : Spec [i64, i64, i64, i64, i64] [i32])
    {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hnot : f ∉ lkSfAddIndSrc_fns.map Fn.name)
    (h : sfIndCbEnv ro Ψ Γalg f as bs xs m Q X) :
    sfAddIndSnapEnv ro Ψ Γalg S_addInd f as bs xs m Q X := by
  unfold sfAddIndSnapEnv sfAddIndWrapperFns
  rw [foldFnEnv_append ro Ψ (sfAddIndSnapBaseEnv_xFree Ψ Γalg S_addInd),
    foldFnEnv_eq_of_not_mem hnot]
  exact foldFnEnv_mono_base lkSfIndHelperSrc_fns
    (fun _ _ _ _ _ _ _ hx => Or.inr (Or.inr (Or.inr hx))) f as bs xs m Q X h

end

/-- Generic `.Has` bundle for all `12` functions of `lkSfIndHelperSrc_fns` over any `EnvXFree` base
`Γ₀` extending `sfCbBaseEnv Ψ Γalg` (serves BOTH `sfIndCbEnv` and `sfAddIndSnapEnv`!). -/
private theorem fold_indHelper_has_all {ro : RoState} {Ψ : CodeSpecEnv} {Γalg Γ₀ : Env}
    (hx0 : EnvXFree Γ₀)
    (hsub : ∀ g as bs xs m P E, sfCbBaseEnv Ψ Γalg g as bs xs m P E → Γ₀ g as bs xs m P E) :
    let Γ := foldFnEnv ro Ψ Γ₀ lkSfIndHelperSrc_fns
    Γ.Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec ∧
    Γ.Has "lk_sf_ind_whnf"
      (lkSfIndUnarySpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_whnf" t2 t1) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_infer"
      (lkSfIndUnarySpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_infer" t2 t1) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_check"
      (lkSfIndCheckSpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_check" t3 t1) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_ensure_sort"
      (lkSfIndEnsureSortSpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" t3 t1)
        sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_ensure_type"
      (lkSfIndUnarySpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_type" t2 t1)
        sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ind_is_def_eq"
      (lkSfIndIsDefEqSpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" t3 [i32])
        sfCbFreeTcSpec) := by
  intro Γ
  have hΓeq : Γ = foldFnEnv ro Ψ Γ₀
      [ lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err
      , lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc
      , lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check
      , lk_sf_ind_ensure_sort, lk_sf_ind_ensure_type, lk_sf_ind_is_def_eq ] := by
    dsimp only [Γ]; rw [sfIndHelper_fns_eq]
  rw [hΓeq]
  have hC := sfAssemblyFullEnv_has_cb_callees Ψ Γalg
  have hBaseHas : ∀ {g : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAssemblyFullEnv Ψ Γalg).Has g S →
      ∀ xs m Q, S xs m Q (fun _ _ _ _ => False) → Γ₀ g as bs xs m Q (fun _ _ _ _ => False) :=
    fun h xs m Q hs => hsub _ _ _ xs m Q _ (h xs m Q _ hs)
  have hAsmBase : ∀ (nm : Sym) (as bs : List Ty) (xs : Tup Val as) (m : Mem 64) (Q : Post bs),
      sfAsmCallSpec Ψ Γalg nm as bs xs m Q (fun _ _ _ _ => False) →
      Γ₀ nm as bs xs m Q (fun _ _ _ _ => False) :=
    fun _ _ _ xs m Q hs => hsub _ _ _ xs m Q _ hs
  have h0_tcErr : ∀ suf, "lk_sf_tc_err_to_ad_err" ∉ suf.map Fn.name →
      (foldFnEnv ro Ψ Γ₀ ([] ++ lk_sf_tc_err_to_ad_err :: suf)).Has
        "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec := fun suf hni =>
    foldFnEnv_has_split_o hx0 hni
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_tc_err_to_ad_err_wp _ xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h1_indErr : ∀ suf, "lk_sf_ind_err_to_ad_err" ∉ suf.map Fn.name →
      (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err] ++ lk_sf_ind_err_to_ad_err :: suf)).Has
        "lk_sf_ind_err_to_ad_err" lkSfIndErrToAdErrSpec := fun suf hni =>
    foldFnEnv_has_split_o hx0 hni
      (fun xs m Q hs => func_wp_to_wpRoInd (lk_sf_ind_err_to_ad_err_wp _ xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h2_res : ∀ suf, "lk_sf_resolve_ind_err" ∉ suf.map Fn.name →
      (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err] ++
        lk_sf_resolve_ind_err :: suf)).Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec :=
    fun suf hni =>
      foldFnEnv_has_split_o hx0 hni
        (fun xs m Q hs => lk_sf_resolve_ind_err_wp ro _ Ψ (h1_indErr [] (by decide)) xs m Q _ hs)
        (fun _ _ _ _ _ h => h)
  have h3_sync : ∀ suf, "lk_sf_sync_ctx_env" ∉ suf.map Fn.name →
      (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
        lk_sf_resolve_ind_err] ++ lk_sf_sync_ctx_env :: suf)).Has
        "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := fun suf hni =>
    let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err, lk_sf_resolve_ind_err]
    have hClr : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_tc_state_clear_caches" lkTcStateClearCachesSpec :=
      foldFnEnv_lift_prev (by decide) (hBaseHas hC.1) (fun _ _ _ _ _ h => h)
    foldFnEnv_has_split_o hx0 hni
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_sync_ctx_env_wp _ lkTcStateClearCachesSpec_mono_o hClr xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h4_alloc : ∀ suf, "lk_sf_alloc_tc" ∉ suf.map Fn.name →
      (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
        lk_sf_resolve_ind_err, lk_sf_sync_ctx_env] ++ lk_sf_alloc_tc :: suf)).Has
        "lk_sf_alloc_tc" sfCbAllocTcSpec := fun suf hni =>
    let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env]
    have hSync : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_sf_sync_ctx_env"
        (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) := h3_sync [] (by decide)
    have hMal : (foldFnEnv ro Ψ Γ₀ pre).Has "c0_mheap_malloc" c0MheapMallocSpec :=
      foldFnEnv_lift_prev (by decide) (hBaseHas hC.2.1) (fun _ _ _ _ _ h => h)
    have hInit : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_tc_init" lkTcInitSpec :=
      foldFnEnv_lift_prev (by decide) (hBaseHas hC.2.2.2.1) (fun _ _ _ _ _ h => h)
    have hInc : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_inc" lkIncSpec :=
      foldFnEnv_lift_prev (by decide) (hBaseHas hC.2.2.2.2.2) (fun _ _ _ _ _ h => h)
    foldFnEnv_has_split_o hx0 hni
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_alloc_tc_wp _ (lkSfSyncCtxEnvSpec_mono lkTcStateClearCachesSpec_mono_o)
          c0MheapMallocSpec_mono_d2 lkTcInitSpec_mono_o hSync hMal hInit hInc xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  have h5_free : ∀ suf, "lk_sf_free_tc" ∉ suf.map Fn.name →
      (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
        lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc] ++ lk_sf_free_tc :: suf)).Has
        "lk_sf_free_tc" sfCbFreeTcSpec := fun suf hni =>
    let pre := [lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc]
    have hDest : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_tc_destroy" lkTcDestroySpec :=
      foldFnEnv_lift_prev (by decide) (hBaseHas hC.2.2.2.2.1) (fun _ _ _ _ _ h => h)
    have hFree : (foldFnEnv ro Ψ Γ₀ pre).Has "c0_mheap_free" c0MheapFreeSpec :=
      foldFnEnv_lift_prev (by decide) (hBaseHas hC.2.2.1) (fun _ _ _ _ _ h => h)
    foldFnEnv_has_split_o hx0 hni
      (fun xs m Q hs => func_wp_to_wpRoInd
        (lk_sf_free_tc_wp _ lkTcDestroySpec_mono_o c0MheapFreeSpec_mono_d2 hDest hFree xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err] ++
      lk_sf_resolve_ind_err :: _)).Has _ _
    exact h2_res _ (by decide)
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc] ++
      lk_sf_ind_whnf :: _)).Has _ _
    exact foldFnEnv_has_split_o hx0 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
      (lk_sf_ind_whnf_wp _ sfCbAllocTcSpec_mono (sfAsmCallSpec_whnf_mono Ψ Γalg) sfCbFreeTcSpec_mono
        (h4_alloc _ (by decide))
        (foldFnEnv_lift_prev (by decide) (hAsmBase "lk_tc_whnf" t2 t1) (fun _ _ _ _ _ h => h))
        (h0_tcErr _ (by decide)) (h5_free _ (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
      lk_sf_ind_whnf] ++ lk_sf_ind_infer :: _)).Has _ _
    exact foldFnEnv_has_split_o hx0 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
      (lk_sf_ind_infer_wp _ sfCbAllocTcSpec_mono (sfAsmCallSpec_infer_mono Ψ Γalg)
        sfCbFreeTcSpec_mono (h4_alloc _ (by decide))
        (foldFnEnv_lift_prev (by decide) (hAsmBase "lk_tc_infer" t2 t1) (fun _ _ _ _ _ h => h))
        (h0_tcErr _ (by decide)) (h5_free _ (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
      lk_sf_ind_whnf, lk_sf_ind_infer] ++ lk_sf_ind_check :: _)).Has _ _
    exact foldFnEnv_has_split_o hx0 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
      (lk_sf_ind_check_wp _ sfCbAllocTcSpec_mono (sfAsmCallSpec_check_mono Ψ Γalg)
        sfCbFreeTcSpec_mono (h4_alloc _ (by decide))
        (foldFnEnv_lift_prev (by decide) (hAsmBase "lk_tc_check" t3 t1) (fun _ _ _ _ _ h => h))
        (h0_tcErr _ (by decide)) (h5_free _ (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
      lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check] ++ lk_sf_ind_ensure_sort :: _)).Has _ _
    exact foldFnEnv_has_split_o hx0 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
      (lk_sf_ind_ensure_sort_wp _ sfCbAllocTcSpec_mono (sfAsmCallSpec_ensureSort_mono Ψ Γalg)
        sfCbFreeTcSpec_mono (h4_alloc _ (by decide))
        (foldFnEnv_lift_prev (by decide) (hAsmBase "lk_tc_ensure_sort" t3 t1)
          (fun _ _ _ _ _ h => h))
        (h0_tcErr _ (by decide)) (h5_free _ (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
      lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort] ++
      lk_sf_ind_ensure_type :: _)).Has _ _
    exact foldFnEnv_has_split_o hx0 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
      (lk_sf_ind_ensure_type_wp _ sfCbAllocTcSpec_mono (sfAsmCallSpec_ensureType_mono Ψ Γalg)
        sfCbFreeTcSpec_mono (h4_alloc _ (by decide))
        (foldFnEnv_lift_prev (by decide) (hAsmBase "lk_tc_ensure_type" t2 t1)
          (fun _ _ _ _ _ h => h))
        (h0_tcErr _ (by decide)) (h5_free _ (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)
  · change (foldFnEnv ro Ψ Γ₀ ([lk_sf_tc_err_to_ad_err, lk_sf_ind_err_to_ad_err,
      lk_sf_resolve_ind_err, lk_sf_sync_ctx_env, lk_sf_alloc_tc, lk_sf_free_tc,
      lk_sf_ind_whnf, lk_sf_ind_infer, lk_sf_ind_check, lk_sf_ind_ensure_sort,
      lk_sf_ind_ensure_type] ++ lk_sf_ind_is_def_eq :: [])).Has _ _
    exact foldFnEnv_has_split_o hx0 (by decide) (fun xs m Q hs => func_wp_to_wpRoInd
      (lk_sf_ind_is_def_eq_wp _ sfCbAllocTcSpec_mono (sfAsmCallSpec_isDefEq_mono Ψ Γalg)
        sfCbFreeTcSpec_mono (h4_alloc _ (by decide))
        (foldFnEnv_lift_prev (by decide) (hAsmBase "lk_tc_is_def_eq" t3 [i32])
          (fun _ _ _ _ _ h => h))
        (h0_tcErr _ (by decide)) (h5_free _ (by decide)) xs m Q _ hs))
      (fun _ _ _ _ _ h => h)

public section

/-- **All `6/6` Real Compiled `lk_sf_ind_*` Callbacks + `lk_sf_resolve_ind_err` in `sfIndCbEnv`**
(zero mocks, zero shadowing, directly over `sfAssemblyFullEnv Ψ Γalg`!). -/
theorem sfIndCbEnv_has_all_6_ind_callbacks (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env) :
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_resolve_ind_err" lkSfResolveIndErrSpec ∧
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_ind_whnf"
      (lkSfIndUnarySpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_whnf" t2 t1) sfCbFreeTcSpec) ∧
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_ind_infer"
      (lkSfIndUnarySpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_infer" t2 t1) sfCbFreeTcSpec) ∧
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_ind_check"
      (lkSfIndCheckSpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_check" t3 t1) sfCbFreeTcSpec) ∧
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_ind_ensure_sort"
      (lkSfIndEnsureSortSpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" t3 t1)
        sfCbFreeTcSpec) ∧
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_ind_ensure_type"
      (lkSfIndUnarySpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_type" t2 t1)
        sfCbFreeTcSpec) ∧
    (sfIndCbEnv ro Ψ Γalg).Has "lk_sf_ind_is_def_eq"
      (lkSfIndIsDefEqSpec sfCbAllocTcSpec (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" t3 [i32])
        sfCbFreeTcSpec) :=
  fold_indHelper_has_all (sfCbBaseEnv_xFree_o Ψ Γalg) (fun _ _ _ _ _ _ _ h => h)

/-- Real compiled `lk_sf_ad_add_inductive_run` in zero-shadowing `sfAddIndSnapEnv` (with real
freeing `sfTcStateDestroyGenSpec` + `c0MheapFreeSpec` + `S_addInd`). -/
theorem sfAddIndSnapEnv_has_ad_add_inductive_run (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd) :
    (sfAddIndSnapEnv ro Ψ Γalg S_addInd).Has "lk_sf_ad_add_inductive_run"
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd) := by
  have hC := sfAssemblyFullEnv_has_cb_callees Ψ Γalg
  have hPre := fold_indHelper_has_all (ro := ro) (Ψ := Ψ) (Γalg := Γalg)
    (Γ₀ := sfAddIndSnapBaseEnv Ψ Γalg S_addInd) (sfAddIndSnapBaseEnv_xFree Ψ Γalg S_addInd)
    (fun _ _ _ _ _ _ _ h => Or.inr (Or.inr (Or.inr (sfCbBaseEnv_xFree_o Ψ Γalg _ _ _ _ _ _ _ _ h))))
  have hStD : (foldFnEnv ro Ψ (sfAddIndSnapBaseEnv Ψ Γalg S_addInd) lkSfIndHelperSrc_fns).Has
      "lk_tc_state_destroy" sfTcStateDestroyGenSpec := by
    rw [sfIndHelper_fns_eq]
    exact foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩)) (fun _ _ _ _ _ h => h)
  have hFr : (foldFnEnv ro Ψ (sfAddIndSnapBaseEnv Ψ Γalg S_addInd) lkSfIndHelperSrc_fns).Has
      "c0_mheap_free" c0MheapFreeSpec := by
    rw [sfIndHelper_fns_eq]
    exact foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inr (Or.inr (hC.2.2.1 xs m Q _ hs)))) (fun _ _ _ _ _ h => h)
  have hAi : (foldFnEnv ro Ψ (sfAddIndSnapBaseEnv Ψ Γalg S_addInd) lkSfIndHelperSrc_fns).Has
      "lk_env_add_inductive" S_addInd := by
    rw [sfIndHelper_fns_eq]
    exact foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩)))
      (fun xs m Q X1 X2 h => hAiM xs m Q Q X1 X2 h fun _ _ hq => hq)
  unfold sfAddIndSnapEnv sfAddIndWrapperFns; rw [sfAddInd_fns_eq]
  exact foldFnEnv_has_split_o (sfAddIndSnapBaseEnv_xFree Ψ Γalg S_addInd) (by decide)
    (fun xs m Q hs => lk_sf_ad_add_inductive_run_wp ro _ Ψ sfTcStateDestroyGenSpec_mono
      c0MheapFreeSpec_mono_d2 hAiM hStD hFr hAi hPre.1 xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-- **Real Compiled `lk_sf_ad_add_inductive` in Zero-Shadowing `sfAddIndSnapEnv`**:
directly verifies literal `lk_sf_ad_add_inductive ∈ lkSfFullMod.fns` against
`lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
(lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd)` (`0` mocks!). -/
theorem sfAddIndSnapEnv_has_ad_add_inductive (ro : RoState) (Ψ : CodeSpecEnv) (Γalg : Env)
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]} (hAiM : SpecMono S_addInd) :
    (sfAddIndSnapEnv ro Ψ Γalg S_addInd).Has "lk_sf_ad_add_inductive"
      (lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd)) := by
  have hC := sfAssemblyFullEnv_has_cb_callees Ψ Γalg
  let Γ₀ := sfAddIndSnapBaseEnv Ψ Γalg S_addInd
  let pre := lkSfIndHelperSrc_fns ++ [lk_sf_ad_add_inductive_run]
  have hRun : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_sf_ad_add_inductive_run"
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd) := by
    have hPre := fold_indHelper_has_all (ro := ro) (Ψ := Ψ) (Γalg := Γalg) (Γ₀ := Γ₀)
      (sfAddIndSnapBaseEnv_xFree Ψ Γalg S_addInd)
      (fun _ _ _ _ _ _ _ h =>
        Or.inr (Or.inr (Or.inr (sfCbBaseEnv_xFree_o Ψ Γalg _ _ _ _ _ _ _ _ h))))
    have hStD : (foldFnEnv ro Ψ Γ₀ lkSfIndHelperSrc_fns).Has
        "lk_tc_state_destroy" sfTcStateDestroyGenSpec := by
      rw [sfIndHelper_fns_eq]
      exact foldFnEnv_lift_prev (by decide)
        (fun xs m Q hs => Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩)) (fun _ _ _ _ _ h => h)
    have hFr : (foldFnEnv ro Ψ Γ₀ lkSfIndHelperSrc_fns).Has "c0_mheap_free" c0MheapFreeSpec := by
      rw [sfIndHelper_fns_eq]
      exact foldFnEnv_lift_prev (by decide)
        (fun xs m Q hs => Or.inr (Or.inr (Or.inr (hC.2.2.1 xs m Q _ hs)))) (fun _ _ _ _ _ h => h)
    have hAi : (foldFnEnv ro Ψ Γ₀ lkSfIndHelperSrc_fns).Has "lk_env_add_inductive" S_addInd := by
      rw [sfIndHelper_fns_eq]
      exact foldFnEnv_lift_prev (by decide)
        (fun xs m Q hs => Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl, hs⟩)))
        (fun xs m Q X1 X2 h => hAiM xs m Q Q X1 X2 h fun _ _ hq => hq)
    exact foldFnEnv_has_split_o (sfAddIndSnapBaseEnv_xFree Ψ Γalg S_addInd) (by decide)
      (fun xs m Q hs => lk_sf_ad_add_inductive_run_wp ro _ Ψ sfTcStateDestroyGenSpec_mono
        c0MheapFreeSpec_mono_d2 hAiM hStD hFr hAi hPre.1 xs m Q _ hs)
      (fun _ _ _ _ _ h => h)
  have hMal : (foldFnEnv ro Ψ Γ₀ pre).Has "c0_mheap_malloc" c0MheapMallocSpec :=
    foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inr (Or.inr (hC.2.1 xs m Q _ hs)))) (fun _ _ _ _ _ h => h)
  have hFr : (foldFnEnv ro Ψ Γ₀ pre).Has "c0_mheap_free" c0MheapFreeSpec :=
    foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inr (Or.inr (hC.2.2.1 xs m Q _ hs)))) (fun _ _ _ _ _ h => h)
  have hStI : (foldFnEnv ro Ψ Γ₀ pre).Has "lk_tc_state_init" lkTcStateInitExtSpec :=
    foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inl ⟨rfl, rfl, rfl, hs⟩) (fun _ _ _ _ _ h => h)
  have hRunM : SpecMono (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
      S_addInd) := by
    rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _
      ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
       c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
       hW, hI, hC0, hS, hT, hD, hm0, hk1⟩ hi
    refine ⟨rt, pool, env, pH, pM, pF, pW, pI, pC, pS, pT, pD,
      c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
      hW, hI, hC0, hS, hT, hD, hm0,
      fun m1 hm1 => lkCps_mono hAiM (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
        ⟨inE, Ri, hm2, lkCps_mono sfTcStateDestroyGenSpec_mono hd2 fun () _ h3 =>
          lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () _ h4 =>
            lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () _ h5 =>
              lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun () _ h6 => by
                dsimp only [sfWriteOptU32] at h6 ⊢
                by_cases ho : oer = 0#64
                · rw [ite_eq_left ho] at h6 ⊢; exact hi _ _ h6
                · rw [ite_eq_right ho] at h6 ⊢
                  rcases h6 with ⟨old, Rw, hmw, hkw⟩
                  exact ⟨old, Rw, hmw, fun m7 hm7 => hi _ _ (hkw m7 hm7)⟩⟩⟩
  have hEq : sfAddIndWrapperFns = pre ++ [lk_sf_ad_add_inductive] := by
    unfold sfAddIndWrapperFns; rw [sfAddInd_fns_eq]; simp [pre]
  unfold sfAddIndSnapEnv; rw [hEq]
  exact foldFnEnv_has_split_o (sfAddIndSnapBaseEnv_xFree Ψ Γalg S_addInd) (by decide)
    (fun xs m Q hs => lk_sf_ad_add_inductive_wp ro _ Ψ c0MheapMallocSpec_mono_d2
      c0MheapFreeSpec_mono_d2 lkTcStateInitExtSpec_mono hRunM hMal hFr hStI hRun xs m Q _ hs)
    (fun _ _ _ _ _ h => h)

/-- **Direct Zero-Mock Discharge of `LkIndHeapExtFaithful` (`lkIndHeapExtFaithful_of_compiled`)**:
Combines `sfMHeapExtFrameOk_real rt` + freeing `sfTcStateExtFrameOk_real rt` + any `Ψ` whose
`addrs.addIndFn` slot matches `lkSfAdAddInductiveSpec` (proven to conform to `sfAddIndSnapEnv` by
`sfAddIndSnapEnv_has_ad_add_inductive`!). ZERO mocks, ZERO `SfTcStateFrameOk`! -/
theorem lkIndHeapExtFaithful_of_compiled {rt : BitVec 64}
    {Ψ : RoState → CodeSpecEnv} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {pool envPtr declPtr opsPtr : BitVec 64}
    (hAiM : SpecMono S_addInd)
    (hPsiIff : ∀ {m : Mem 64} {Q : Post [i32]},
      Ψ ro addrs.addIndFn [i64, i64, i64, i64, i64, i64] [i32]
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False) ↔
      lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
        (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd)
        (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) m Q (fun _ _ _ _ => False)) :
    LkIndHeapExtFaithful rt Ψ ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_addInd
      sfScratchPad (sfScratchOwn rt) sfTcStateCleanMem (sfTcStatePrivOwn rt)
      pool envPtr declPtr opsPtr where
  mheapExt := sfMHeapExtFrameOk_real rt
  tcStateExt := sfTcStateExtFrameOk_real rt
  addInd_mono := hAiM
  psi_refines_adAddInd := fun hImp hPsi => hPsiIff.mpr (hImp (hPsiIff.mp hPsi))

/-- **Direct Compiled `Func.wpRoInd` Execution of `lk_sf_ad_add_inductive.body`**:
Executes literal `lk_sf_ad_add_inductive.body ∈ lkSfFullMod.fns` inside zero-shadowing
`sfAddIndSnapEnv` using `sfMHeapExtFrameOk_real` + freeing `sfTcStateExtFrameOk_real`, producing
`sfOpsDenEnvFramed (lkConcreteHeapDenExt rt)` + `AddInduct` + `InductWFB (≤ 8)` +
`RespectsStdHooks` on `rc = 0#32`! -/
theorem lk_sf_ad_add_inductive_compiled_phase1_ext_wp {rt : BitVec 64} {bud : VBudget}
    {Ψ : RoState → CodeSpecEnv} {Γalg : Env} {ro : RoState} {addrs : LkTcCallbackAddrs}
    {S_addInd : Spec [i64, i64, i64, i64, i64] [i32]}
    {env : Spec.VEnv} {lkenv : LkEnv} {H0 : LkHeapMap}
    {Roots : BitVec 64 → Prop} {ExtFrame : Mem 64 → Prop}
    {kept : List (BitVec 64 × BitVec 64)}
    {pool envPtr declPtr opsPtr : BitVec 64}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType}
    (hAiM : SpecMono S_addInd)
    (hKeptIn : ∀ bp ∈ kept, bp.2 = opsPtr ∨ ∀ mE, ExtFrame mE → bp.2 ∈ mE)
    (hDecl0 : LiveDeclIn H0 declPtr (.inductDecl lps np tys false))
    (hRootDecl : Roots declPtr)
    (hNonNest : lkInductPhase1NonNested tys = true)
    (hHook : LkInductHookSafe lkenv env lps np tys)
    (hIndF : ∀ (stRaw ctxRaw opsRaw pW pI pC pS pT pD : BitVec 64),
      SfIndOpsRoMatch ro pW pI pC pS pT pD →
      AddIndFaithfulB bud S_addInd
        (sfOpsLkHeapDenFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots
          (SfIndScratchFrame sfTcStateCleanMem sfScratchPad rt pool envPtr stRaw ctxRaw opsRaw
            pW pI pC pS pT pD ⋆ ExtFrame)
          (fun m => sfTcStatePrivOwn rt stRaw m ∧
            SfScratchOwned (sfScratchOwn rt)
              ((56#64, opsRaw) :: (40#64, ctxRaw) :: (216#64, stRaw) :: kept) m)
          env lkenv lps)
        (SfIndDeclAt rt lps np tys)
        env lkenv rt pool envPtr declPtr opsRaw lps np tys)
    {mw : Mem 64} {Q : Post [i32]}
    (hDenW : sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
      (SfScratchOwned (sfScratchOwn rt) kept) mw envPtr lkenv)
    (hSpec : lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
      (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd)
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (sfAddIndSnapEnv ro (Ψ ro) Γalg S_addInd) (Ψ ro)
      lk_sf_ad_add_inductive.body
      (addrs.tcCtx, rt, pool, envPtr, declPtr, opsPtr + 48#64, ()) mw
      (fun (rc, ()) m1 =>
        Q (rc, ()) m1 ∧
        (rc = 0#32 →
          ∃ (lkenv' : LkEnv) (vd : VInductDecl) (okInd : List Nat → Prop),
            sfOpsDenEnvFramed (lkConcreteHeapDenExt rt) addrs opsPtr H0 Roots ExtFrame
              (SfScratchOwned (sfScratchOwn rt) kept) m1 envPtr lkenv' ∧
            AddInduct lkenv env lps np tys false lkenv' (vd.addInduct env) ∧
            AddInductDomainClosed lkenv lkenv' tys ∧
            InductWFB (fun k => k ≤ 8) bud env vd okInd ∧
            RespectsStdHooks (.induct vd)))
      (fun _ _ _ _ => False) := by
  let Ψ0 : RoState → CodeSpecEnv := fun r0 p as bs xs m P X =>
    if p = addrs.addIndFn then
      ∃ (ha : as = [i64, i64, i64, i64, i64, i64]) (hb : bs = [i32]),
        lkSfAdAddInductiveSpec c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec
          (lkSfAdAddInductiveRunSpec r0 sfTcStateDestroyGenSpec c0MheapFreeSpec S_addInd)
          (ha ▸ xs) m (hb ▸ P) X
    else False
  have hHeap : LkIndHeapExtFaithful rt Ψ0 ro addrs
      c0MheapMallocSpec c0MheapFreeSpec lkTcStateInitExtSpec sfTcStateDestroyGenSpec S_addInd
      sfScratchPad (sfScratchOwn rt) sfTcStateCleanMem (sfTcStatePrivOwn rt)
      pool envPtr declPtr opsPtr :=
    lkIndHeapExtFaithful_of_compiled hAiM (fun {m Q} => by
      dsimp only [Ψ0]; rw [ite_eq_left rfl]
      exact ⟨fun ⟨rfl, rfl, h⟩ => h, fun h => ⟨rfl, rfl, h⟩⟩)
  have hOut := lkSfAdAddInductiveSpec_phase1_soundB_ext hKeptIn hDecl0 hRootDecl hNonNest hHook
    hHeap hIndF hDenW hSpec
  have hC := sfAssemblyFullEnv_has_cb_callees (Ψ ro) Γalg
  have hMal : (sfAddIndSnapEnv ro (Ψ ro) Γalg S_addInd).Has "c0_mheap_malloc" c0MheapMallocSpec :=
    foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inr (Or.inr (hC.2.1 xs m Q _ hs)))) (fun _ _ _ _ _ h => h)
  have hFr : (sfAddIndSnapEnv ro (Ψ ro) Γalg S_addInd).Has "c0_mheap_free" c0MheapFreeSpec :=
    foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inr (Or.inr (Or.inr (hC.2.2.1 xs m Q _ hs)))) (fun _ _ _ _ _ h => h)
  have hStI : (sfAddIndSnapEnv ro (Ψ ro) Γalg S_addInd).Has
      "lk_tc_state_init" lkTcStateInitExtSpec :=
    foldFnEnv_lift_prev (by decide)
      (fun xs m Q hs => Or.inl ⟨rfl, rfl, rfl, hs⟩) (fun _ _ _ _ _ h => h)
  have hRun := sfAddIndSnapEnv_has_ad_add_inductive_run ro (Ψ ro) Γalg hAiM
  have hRunM : SpecMono (lkSfAdAddInductiveRunSpec ro sfTcStateDestroyGenSpec c0MheapFreeSpec
      S_addInd) := by
    rintro ⟨par, ist, icx, iop, dcl, oer, ⟨⟩⟩ m Q1 Q2 _ _
      ⟨rt0, pool0, env0, pH, pM, pF, pW, pI, pC, pS, pT, pD,
       c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
       hW, hI, hC0, hS, hT, hD, hm0, hk1⟩ hi
    refine ⟨rt0, pool0, env0, pH, pM, pF, pW, pI, pC, pS, pT, pD,
      c0, c1, c2, c3, c4, c5, o0, o1, o2, o3, o4, o5, o6, Rm,
      hW, hI, hC0, hS, hT, hD, hm0,
      fun m1 hm1 => lkCps_mono hAiM (hk1 m1 hm1) fun ⟨irc, ⟨⟩⟩ m2 ⟨inE, Ri, hm2, hd2⟩ =>
        ⟨inE, Ri, hm2, lkCps_mono sfTcStateDestroyGenSpec_mono hd2 fun () _ h3 =>
          lkCps_mono c0MheapFreeSpec_mono_d2 h3 fun () _ h4 =>
            lkCps_mono c0MheapFreeSpec_mono_d2 h4 fun () _ h5 =>
              lkCps_mono c0MheapFreeSpec_mono_d2 h5 fun () _ h6 => by
                dsimp only [sfWriteOptU32] at h6 ⊢
                by_cases ho : oer = 0#64
                · rw [ite_eq_left ho] at h6 ⊢; exact hi _ _ h6
                · rw [ite_eq_right ho] at h6 ⊢
                  rcases h6 with ⟨old, Rw, hmw, hkw⟩
                  exact ⟨old, Rw, hmw, fun m7 hm7 => hi _ _ (hkw m7 hm7)⟩⟩⟩
  exact lk_sf_ad_add_inductive_wp ro _ (Ψ ro) c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    lkTcStateInitExtSpec_mono hRunM hMal hFr hStI hRun _ mw _ (fun _ _ _ _ => False) hOut

/-! ## 2. `lctx`-Aware Dynamic-`tc` Alloc/Teardown & ALL `6/6` Compiled `lk_sf_ind_*` Soundness -/

/-- `lctx`-aware dynamic `120`-byte `LkTypeChecker` allocation via real compiled `lk_sf_alloc_tc`
directly over `LkTwoZoneExtInv`: supports BOTH `lctx = 0#64` AND non-null `lctx ≠ 0#64` with
`lkLocalCtxMem lctx lh ln lp` (`lkIncSpec_twoZoneExt` handles `lh = 1#64` AND live `lh ∈ H`!). -/
theorem sfIndSnap_alloc_tc_lctx_twoZoneExt {rt pool st envP envVer ctx hooks mrd fuel
    lctx lh ln lp : BitVec 64} {le pad safety : BitVec 32} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64)
    (hlctx : lctx ≠ 0#64) (hlhWf : LkTwoZoneWf LkPersistMap.empty H lh)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      lkLocalCtxMem lctx lh ln lp ⋆
      lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m)
    (hQ : ∀ tc m',
      ((tc = 0#64 ∧
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          lkLocalCtxMem lctx lh ln lp ⋆
          lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m') ∨
       (∃ cap, tc ≠ 0#64 ∧ tc.toNat % 16 = 0 ∧ 120 ≤ cap ∧ cap = allocCap 120 ∧
         16 ≤ cap ∧ cap % 16 = 0 ∧ tc.toNat + cap < 2 ^ 64 ∧ ext tc = none ∧ H tc = none ∧
         (LkTwoZoneExtInv rt (lkTwoZoneShareStep H lh) LkPersistMap.empty (ext.insert tc cap) ⋆
          lkTypeCheckerMem tc st lh ln lp safety 0#32 0#64 0#64
            (if mrd = 0#64 then 4096#64 else mrd)
            (if fuel = 0#64 then 100000000#64 else fuel)
            0#32 0#32 0#64 0#64 0#64 hooks 134217728#64 ⋆
          region (tc + 120#64) (cap - 120) ⋆
          lkLocalCtxMem lctx lh ln lp ⋆
          lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
          cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
          cell64 (envP + 40#64) envVer ⋆
          cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F) m')) →
      Q (tc, ()) m') :
    sfCbAllocTcSpec (ctx, envP, lctx, safety, ()) m Q X := by
  dsimp only [sfCbAllocTcSpec, lkSfAllocTcSpec, lkCps]
  rw [ite_eq_right hctx]
  refine ⟨st, _, by unfold lkSfCtxMem at hm; fperm hm, ?_⟩
  rw [ite_eq_right hst]
  dsimp only [lkSfSyncCtxEnvSpec]
  refine ⟨envP, lkTcEnvVerTag envP envVer, envVer, _, by rw [ite_eq_right henv]; fperm hm, ?_⟩
  have hmix : lkSfMixEnvVer envP envVer = lkTcEnvVerTag envP envVer := rfl
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, hmix]
  refine ⟨rt, _, by fperm hm, ?_⟩
  refine lkTwoZoneExt_malloc_buf (sz := 120#64)
    (F := lkLocalCtxMem lctx lh ln lp ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F)
    (by fperm hm) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, htcAl, h120, hcapEq, h16, hcapAl, hfit, hExtN, hHN, hm1⟩
  · rw [ite_eq_left rfl]; exact hQ 0#64 m1 (Or.inl ⟨rfl, by fperm hm1⟩)
  · rw [ite_eq_right htc0]
    refine ⟨hooks, mrd, fuel, _, by unfold lkSfCtxMem at hm1; fperm hm1, ?_⟩
    dsimp only [lkTcInitSpec]
    have h120n : 120 ≤ cap := by simpa using h120
    have hsum : 120 + (cap - 120) = cap := by omega
    have hle64 : cap ≤ 2 ^ 64 := by rw [hcapEq]; decide
    have hsp := region_split_r hsum hle64 (by fperm hm1 : (region tc cap ⋆ _) m1)
    refine ⟨pool, _, by fperm hsp, fun m2 hm2 => ?_⟩
    rw [ite_eq_right hlctx]
    refine ⟨lh, _, by unfold lkLocalCtxMem at hm2; fperm hm2, ?_⟩
    refine lkIncSpec_twoZoneExt hlhWf (by fperm hm2) fun m3 _ hm3 => ?_
    have e16 : tc + 8#64 + 8#64 = tc + 16#64 := by rw [BitVec.add_assoc]; rfl
    have e24 : tc + 8#64 + 16#64 = tc + 24#64 := by rw [BitVec.add_assoc]; rfl
    let R4 : Mem 64 → Prop :=
      LkTwoZoneExtInv rt (lkTwoZoneShareStep H lh) LkPersistMap.empty (ext.insert tc cap) ⋆
      cell64 tc st ⋆ cell (t := i32) (tc + 32#64) safety ⋆ cell (t := i32) (tc + 36#64) 0#32 ⋆
      cell64 (tc + 40#64) 0#64 ⋆ cell64 (tc + 48#64) 0#64 ⋆
      cell64 (tc + 56#64) (if mrd = 0#64 then 4096#64 else mrd) ⋆
      cell64 (tc + 64#64) (if fuel = 0#64 then 100000000#64 else fuel) ⋆
      lkKernelDiagMem (tc + 72#64) 0#32 0#32 0#64 0#64 0#64 ⋆
      cell64 (tc + 104#64) hooks ⋆ cell64 (tc + 112#64) 134217728#64 ⋆
      region (tc + 120#64) (cap - 120) ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆
      cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ cell64 (st + 16#64) envP ⋆
      cell64 (envP + 40#64) envVer ⋆ cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ F
    refine ⟨lh, ln, lp, 1#64, 0#64, pool, R4, ?_, fun m4 hm4 => ?_⟩
    · unfold lkTypeCheckerMem lkLocalCtxMem at hm3; rw [e16, e24] at hm3
      dsimp only [R4]; fperm hm3
    · refine hQ tc m4 (Or.inr ⟨cap, htc0, htcAl, h120n, hcapEq, h16, hcapAl, hfit, hExtN, hHN, ?_⟩)
      unfold lkTypeCheckerMem lkLocalCtxMem; rw [e16, e24]
      dsimp only [R4] at hm4; fperm hm4

/-- Post-call `SfAssemblyInvLp0Diag` teardown bundle for all `5` `i64`-returning `SF-3b` inductive
callbacks (`lk_sf_ind_{whnf,infer,check,ensure_sort,ensure_type}`): exact `Post [i64]` sibling of
`UnivCbBridgeWpOps.sfCb_teardown_invLp0_ind_u32`! -/
theorem sfIndSnap_teardown_invLp0_ind_u64 {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H H_clean Fr lps k m}
    {tcCap : Nat} {A_base : AllocMap} {F_base : Mem 64 → Prop}
    {ctx mrd fuel r : BitVec 64} {oldLe pad : BitVec 32} {Q : Post [i64]}
    (htc0 : cfg.base.tc ≠ 0#64) (h120 : 120 ≤ tcCap) (hfit : tcCap ≤ 2 ^ 64)
    (hFrA : Fr.tcFr.allocs = A_base.insert cfg.base.tc tcCap)
    (hFrM : Fr.tcFr.mem = (region (cfg.base.tc + 120#64) (tcCap - 120) ⋆
      lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel oldLe pad ⋆ F_base))
    (hAbaseNone : A_base cfg.base.tc = none)
    (hFrBase : LkExtFramed A_base F_base)
    (hm : SfAssemblyInvLp0Diag cfg Ψ H H_clean Fr .empty lps k m)
    (hQ : ∀ (leW : BitVec 32) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
        (ngPfx ngIdx : BitVec 64) (R_ext : BitVec 64 → Nat) (m4 : Mem 64),
      LkHeapWf H → LkHeapNoDanglingH H → (∀ p o, H p = some o → LkObjCsSzWf o) →
      LkRcInv H (fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) +
        rcFull cfg.R_env R_ext p) →
      (LkTwoZoneExtInv cfg.base.rt H_clean LkPersistMap.empty (allocMapUnion cs.bufLive A_base) ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆ cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       lkEnvLiveMemVerCov H_clean cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
       SfUnifiedHooksMem cfg Ψ ⋆
       lkSfCtxMem ctx cfg.base.st cfg.base.hooks mrd fuel leW pad ⋆ F_base) m4 →
      Q (r, ()) m4) :
    lkSfIndPostU64Spec sfCbFreeTcSpec ctx cfg.base.tc r m Q := by
  exact sfCb_teardown_invLp0_ind_u32 (r := 0#32) (Q := fun _ m' => Q (r, ()) m')
    htc0 h120 hfit hFrA hFrM hAbaseNone hFrBase hm hQ

/-- **Minimal `lp = 0` Read-Only Engine Transfer Bundle for All `6/6` `LkIndTcOps` Callbacks**
(`SfIndLp0ReadOnlyTransfer`): extends `UnivCbBridgeWpOps.SfLp0ReadOnlyTransfer` (which already
supplies `ensureSort_lp0`, `isProp_lp0`, `isDefEq_lp0`) with `whnf_lp0`, `infer_lp0`, `check_lp0`,
and `ensureType_lp0` preserving `SfAssemblyInvLp0Diag`! -/
structure SfIndLp0ReadOnlyTransfer {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) (Γalg : Env) :
    Prop where
  base : SfLp0ReadOnlyTransfer cfg Ψ Γalg
  whnf_lp0 : ∀ {H S Fr k Δ lps e e' A m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_whnf" t2 t1 (cfg.base.tc, e, ()) m
      (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H_cl Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X
  infer_lp0 : ∀ {H S Fr k Δ lps e eE m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
    TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_infer" t2 t1 (cfg.base.tc, e, ()) m
      (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H_cl Δ eE r)) X
  check_lp0 : ∀ {H S Fr k Δ lps e lp eE m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
    LkExprLevelsBound InBound bud env lps v eE →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_check" t3 t1 (cfg.base.tc, e, lp, ()) m
      (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
          TcInferPostCastB InBound bud env oc lkenv lps v H_cl Δ eE r)) X
  ensureType_lp0 : ∀ {H S Fr k Δ lps e x' e' w m X}, okV lps →
    SfAssemblyInvLp0Diag cfg Ψ H H Fr Δ lps k m →
    LiveFootprint H S → S e →
    denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
    sfAssemblyFullEnv Ψ Γalg "lk_tc_ensure_type" t2 t1 (cfg.base.tc, e, ()) m
      (fun (r, ()) m' => ∃ H' H_cl, BorrowStepH S H H_cl ∧
        SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr Δ lps k m' ∧
        (r ≠ 0#64 → FreshOwnedH H H_cl S r ∧
          ∃ uE u', u'.WF lps.length ∧ LiveExprIn H_cl r (.sort uE) ∧
            lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X

end

/-- Shared dynamic-`tc` alloc-dispatch-teardown wrapper for all `5` `i64`-returning `lk_sf_ind_*`
callbacks (`whnf`, `infer`, `check`, `ensure_sort`, `ensure_type`). -/
private theorem sfIndSnap_run_u64_cb {InBound bud env oc lkenv v okV Ψ}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop} {lps : List LkName}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64}
    {Ppost : BitVec 64 → LkHeapMap → Prop}
    {S_op : Spec [i64, i64] [i64]} {arg : BitVec 64} {Q : Post [i64]}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base) (hOpM : SpecMono S_op)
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
    (hOp : ∀ (tc : BitVec 64) (cap : Nat) (htc8 : tc + 8#64 ≠ 0#64) (k : Nat) (m1 : Mem 64),
      let cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV :=
        { base := { tc, st, rt, pool, envP, envVer, hooks, defSafety := safety, natMax, M,
                    tc8Ne := htc8, rtNe := hrtNe },
          R_env, envPNe := henv }
      let Fr : SfAssemblyFrame :=
        ⟨⟨A_base.insert tc cap,
          region (tc + 120#64) (cap - 120) ⋆ lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ F_base⟩,
         none⟩
      SfAssemblyInvLp0Diag cfg Ψ H H Fr .empty lps k m1 →
      S_op (tc, arg, ()) m1
        (fun (r, ()) m2 => ∃ H' H_cl, BorrowStepH S H H_cl ∧
          SfAssemblyInvLp0Diag cfg Ψ H' H_cl Fr .empty lps k m2 ∧
          (r ≠ 0#64 → Ppost r H_cl)) (fun _ _ _ _ => False))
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
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (r : BitVec 64) (leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' → (r ≠ 0#64 → Ppost r H') →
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
      Q (r, ()) m4) :
    lkSfIndUnarySpec sfCbAllocTcSpec S_op sfCbFreeTcSpec
      (ctx, envP, 0#64, safety, arg, ()) m Q (fun _ _ _ _ => False) := by
  dsimp only [lkSfIndUnarySpec, lkCps]
  obtain ⟨mRenv, hmVer, hRecEnv⟩ := sep_cell64_read_recover_o (a := envP + 40#64) (v := envVer)
    (by fperm hm : (lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 16#64) envP ⋆ lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ HooksMem ⋆ F_base)) m)
    (fun _ h => h.2.1)
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hmVer) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, htcAl, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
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
    refine hOpM _ _ _ _ _ _ (hOp tc cap htc8 k m1 hLp0Init)
      fun ⟨r, ⟨⟩⟩ m2 ⟨H', H_cl, hbr, hm2Lp0, hres1⟩ => ?_
    refine sfIndSnap_teardown_invLp0_ind_u64 (cfg := cfg) (Fr := Fr) (A_base := A_base)
      (F_base := F_base) (ctx := ctx) (mrd := mrd) (fuel := fuel) (oldLe := le) (pad := pad)
      htc0 h120 hfit rfl rfl hA0 hFrBase hm2Lp0
      fun leW cs _ ngP ngI _ m4 _ _ _ _ hm4 => hQ r leW H_cl cs ngP ngI m4 hbr hres1 ?_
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

public section

/-- **Compiled Callback 1/6 (`lk_sf_ind_whnf`)**: executes literal
`lk_sf_ind_whnf ∈ lkSfFullMod.fns` inside zero-shadowing `sfIndCbEnv ro Ψ Γalg` (`0` mocks!),
producing `IsDefEqCastB` on `r ≠ 0#64`. -/
theorem sfIndSnap_ind_whnf_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop} {lps : List LkName} {e : BitVec 64} {e' A : VExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base) (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e)
    (hde : denVOfHC InBound bud env oc lkenv lps v H .empty e e')
    (hty : HasTypeCastB InBound bud env oc lps.length v [] e' A)
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfIndLp0ReadOnlyTransfer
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
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (r : BitVec 64) (leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H' .empty r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v [] e' r' A) →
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
      Q (r, ()) m4) :
    sfIndCbEnv ro Ψ Γalg "lk_sf_ind_whnf" [i64, i64, i64, i32, i64] [i64]
      (ctx, envP, 0#64, safety, e, ()) m Q X := by
  apply (sfIndCbEnv_has_all_6_ind_callbacks ro Ψ Γalg).2.1
  exact sfIndSnap_run_u64_cb (S := S)
    (Ppost := fun r H' => FreshOwnedH H H' S r ∧
      ∃ r', denVOfHC InBound bud env oc lkenv lps v H' .empty r r' ∧
        IsDefEqCastB InBound bud env oc lps.length v [] e' r' A)
    hctx hst henv hrtNe hFrBase (sfAsmCallSpec_whnf_mono Ψ Γalg)
    hEnter (fun tc _ htc8 _ _ hLp0Init =>
      (hLp0 tc htc8).whnf_lp0 (X := fun _ _ _ _ => False) hv hLp0Init hfp hSe hde hty) hm hOomQ hQ

/-- **Compiled Callback 2/6 (`lk_sf_ind_infer`)**: executes literal
`lk_sf_ind_infer ∈ lkSfFullMod.fns` inside zero-shadowing `sfIndCbEnv ro Ψ Γalg` (`0` mocks!),
producing `TcInferPostCastB` on `r ≠ 0#64`. -/
theorem sfIndSnap_ind_infer_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop} {lps : List LkName} {e : BitVec 64} {eE : LkExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base) (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hlc : UnivTcFullCicBase.lkExprLC eE)
    (hpre : TcInferPreCastB InBound bud env oc lkenv lps v .empty true eE)
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfIndLp0ReadOnlyTransfer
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
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (r : BitVec 64) (leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE r) →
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
      Q (r, ()) m4) :
    sfIndCbEnv ro Ψ Γalg "lk_sf_ind_infer" [i64, i64, i64, i32, i64] [i64]
      (ctx, envP, 0#64, safety, e, ()) m Q X := by
  apply (sfIndCbEnv_has_all_6_ind_callbacks ro Ψ Γalg).2.2.1
  exact sfIndSnap_run_u64_cb (S := S)
    (Ppost := fun r H' => FreshOwnedH H H' S r ∧
      TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE r)
    hctx hst henv hrtNe hFrBase (sfAsmCallSpec_infer_mono Ψ Γalg)
    hEnter (fun tc _ htc8 _ _ hLp0Init =>
      (hLp0 tc htc8).infer_lp0 (X := fun _ _ _ _ => False) hv hLp0Init hfp hSe hd hlc hpre)
    hm hOomQ hQ

/-- **Compiled Callback 3/6 (`lk_sf_ind_check`)**: executes literal
`lk_sf_ind_check ∈ lkSfFullMod.fns` inside zero-shadowing `sfIndCbEnv ro Ψ Γalg` (`0` mocks!),
producing `TcInferPostCastB` on `r ≠ 0#64`. -/
theorem sfIndSnap_ind_check_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop} {lps : List LkName} {e lp : BitVec 64} {eE : LkExpr}
    {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base) (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e eE) (hdlp : LiveLpsIn H lp lps)
    (hLvlB : LkExprLevelsBound InBound bud env lps v eE)
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfIndLp0ReadOnlyTransfer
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
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (r : BitVec 64) (leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE r) →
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
      Q (r, ()) m4) :
    sfIndCbEnv ro Ψ Γalg "lk_sf_ind_check" [i64, i64, i64, i32, i64, i64] [i64]
      (ctx, envP, 0#64, safety, e, lp, ()) m Q X := by
  apply (sfIndCbEnv_has_all_6_ind_callbacks ro Ψ Γalg).2.2.2.1
  let S_chk2 : Spec [i64, i64] [i64] := fun (tc, a, ()) m0 P E =>
    sfAsmCallSpec Ψ Γalg "lk_tc_check" t3 t1 (tc, a, lp, ()) m0 P E
  have hChk2M : SpecMono S_chk2 := fun ⟨tc, a, ⟨⟩⟩ m0 Q1 Q2 X1 X2 h hi =>
    sfAsmCallSpec_check_mono Ψ Γalg (tc, a, lp, ()) m0 Q1 Q2 X1 X2 h hi
  exact sfIndSnap_run_u64_cb (S := S) (S_op := S_chk2)
    (Ppost := fun r H' => FreshOwnedH H H' S r ∧
      TcInferPostCastB InBound bud env oc lkenv lps v H' .empty eE r)
    hctx hst henv hrtNe hFrBase hChk2M
    hEnter (fun tc _ htc8 _ _ hLp0Init =>
      (hLp0 tc htc8).check_lp0 (X := fun _ _ _ _ => False) hv hLp0Init hfp hSe hd hdlp hLvlB)
    hm hOomQ hQ

/-- **Compiled Callback 4/6 (`lk_sf_ind_ensure_sort`)**: executes literal
`lk_sf_ind_ensure_sort ∈ lkSfFullMod.fns` inside zero-shadowing `sfIndCbEnv ro Ψ Γalg` (`0` mocks!),
producing `HasTypeCastB ... x' (.sort u')` on `r ≠ 0#64`. -/
theorem sfIndSnap_ind_ensure_sort_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop} {lps : List LkName} {e : BitVec 64} {x' e' : VExpr}
    {w : VLevel} {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base) (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e)
    (hde : denVOfHC InBound bud env oc lkenv lps v H .empty e e') (hw : InBound (w.eval v))
    (hx : HasTypeCastB InBound bud env oc lps.length v [] x' e')
    (he : HasTypeCastB InBound bud env oc lps.length v [] e' (.sort w))
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfIndLp0ReadOnlyTransfer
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
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (r : BitVec 64) (leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v [] x' (.sort u')) →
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
      Q (r, ()) m4) :
    sfIndCbEnv ro Ψ Γalg "lk_sf_ind_ensure_sort" [i64, i64, i64, i32, i64] [i64]
      (ctx, envP, 0#64, safety, e, ()) m Q X := by
  apply (sfIndCbEnv_has_all_6_ind_callbacks ro Ψ Γalg).2.2.2.2.1
  let S_es2 : Spec [i64, i64] [i64] := fun (tc, a, ()) m0 P E =>
    sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" t3 t1 (tc, a, a, ()) m0 P E
  have hEs2M : SpecMono S_es2 := fun ⟨tc, a, ⟨⟩⟩ m0 Q1 Q2 X1 X2 h hi =>
    sfAsmCallSpec_ensureSort_mono Ψ Γalg (tc, a, a, ()) m0 Q1 Q2 X1 X2 h hi
  exact sfIndSnap_run_u64_cb (S := S) (S_op := S_es2)
    (Ppost := fun r H' => FreshOwnedH H H' S r ∧
      ∃ (uE : LkLevel) (u' : VLevel), u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v [] x' (.sort u'))
    hctx hst henv hrtNe hFrBase hEs2M
    hEnter (fun tc _ htc8 _ _ hLp0Init =>
      (hLp0 tc htc8).base.ensureSort_lp0 (X := fun _ _ _ _ => False)
        hv hLp0Init hfp hSe (Or.inr hSe) hde hw hx he)
    hm hOomQ hQ

/-- **Compiled Callback 5/6 (`lk_sf_ind_ensure_type`)**: executes literal
`lk_sf_ind_ensure_type ∈ lkSfFullMod.fns` inside zero-shadowing `sfIndCbEnv ro Ψ Γalg` (`0` mocks!),
producing `HasTypeCastB ... x' (.sort u')` on `r ≠ 0#64`. -/
theorem sfIndSnap_ind_ensure_type_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γalg}
    {rt pool st envP envVer ctx hooks mrd fuel : BitVec 64} {le pad safety : BitVec 32}
    {natMax : BitVec 64} {M : Nat} {R_env : BitVec 64 → Nat}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {A_base : AllocMap}
    {HooksMem F_base : Mem 64 → Prop} {lps : List LkName} {e : BitVec 64} {x' e' : VExpr}
    {w : VLevel} {cs0 : SfTcCaches} {ngPfx0 ngIdx0 : BitVec 64} {m : Mem 64}
    {Q : Post [i64]} {X : XPost}
    (hctx : ctx ≠ 0#64) (hst : st ≠ 0#64) (henv : envP ≠ 0#64) (hrtNe : rt ≠ 0#64)
    (hFrBase : LkExtFramed A_base F_base) (hv : okV lps) (hfp : LiveFootprint H S) (hSe : S e)
    (hde : denVOfHC InBound bud env oc lkenv lps v H .empty e e') (hw : InBound (w.eval v))
    (hx : HasTypeCastB InBound bud env oc lps.length v [] x' e')
    (he : HasTypeCastB InBound bud env oc lps.length v [] e' (.sort w))
    (hLp0 : ∀ (tc : BitVec 64) (htc8 : tc + 8#64 ≠ 0#64),
      SfIndLp0ReadOnlyTransfer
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
       lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆ HooksMem ⋆ F_base) m2 → Q (0#64, ()) m2)
    (hQ : ∀ (r : BitVec 64) (leW : BitVec 32) (H' : LkHeapMap) (cs : SfTcCaches)
        (ngP ngI : BitVec 64) (m4 : Mem 64),
      BorrowStepH S H H' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
          lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
          HasTypeCastB InBound bud env oc lps.length v [] x' (.sort u')) →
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
      Q (r, ()) m4) :
    sfIndCbEnv ro Ψ Γalg "lk_sf_ind_ensure_type" [i64, i64, i64, i32, i64] [i64]
      (ctx, envP, 0#64, safety, e, ()) m Q X := by
  apply (sfIndCbEnv_has_all_6_ind_callbacks ro Ψ Γalg).2.2.2.2.2.1
  exact sfIndSnap_run_u64_cb (S := S)
    (Ppost := fun r H' => FreshOwnedH H H' S r ∧
      ∃ (uE : LkLevel) (u' : VLevel), u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
        lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
        HasTypeCastB InBound bud env oc lps.length v [] x' (.sort u'))
    hctx hst henv hrtNe hFrBase (sfAsmCallSpec_ensureType_mono Ψ Γalg)
    hEnter (fun tc _ htc8 _ _ hLp0Init =>
      (hLp0 tc htc8).ensureType_lp0 (X := fun _ _ _ _ => False)
        hv hLp0Init hfp hSe hde hw hx he)
    hm hOomQ hQ

/-- **Compiled Callback 6/6 (`lk_sf_ind_is_def_eq`)**: executes literal
`lk_sf_ind_is_def_eq ∈ lkSfFullMod.fns` inside zero-shadowing `sfIndCbEnv ro Ψ Γalg` (`0` mocks!),
producing `IsDefEqCastB` on `res = 1#32`. -/
theorem sfIndSnap_ind_is_def_eq_of_compiled {InBound bud env oc lkenv v okV ro Ψ Γalg}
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
      SfIndLp0ReadOnlyTransfer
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
    sfIndCbEnv ro Ψ Γalg "lk_sf_ind_is_def_eq" [i64, i64, i64, i32, i64, i64] [i32]
      (ctx, envP, 0#64, safety, t, s, ()) m Q X := by
  apply (sfIndCbEnv_has_all_6_ind_callbacks ro Ψ Γalg).2.2.2.2.2.2
  dsimp only [lkSfIndIsDefEqSpec, lkCps]
  obtain ⟨mRenv, hmVer, hRecEnv⟩ := sep_cell64_read_recover_o (a := envP + 40#64) (v := envVer)
    (by fperm hm : (lkEnvLiveMemVerCov H R_env envP envVer lkenv ⋆
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMapUnion cs0.bufLive A_base) ⋆
       lkSfCtxMem ctx st hooks mrd fuel le pad ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆
       cell64 (st + 16#64) envP ⋆ lkNameGenMem (st + 24#64) ngPfx0 ngIdx0 ⋆ cs0.mem st ⋆
       cell64 (st + 208#64) (lkTcEnvVerTag envP envVer) ⋆ HooksMem ⋆ F_base)) m)
    (fun _ h => h.2.1)
  refine sfCb_alloc_tc_twoZoneExt hctx hst henv (by fperm hmVer) fun tc m1 hres => ?_
  rcases hres with ⟨rfl, hm1⟩ | ⟨cap, htc0, htcAl, h120, hcapEq, _, _, _, hExtN, _, hm1⟩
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
    have hDeq := (hLp0 tc htc8).base.isDefEq_lp0 (X := fun _ _ _ _ => False) hv hLp0Init hfp hSt hSs
      hdtE hdsE hlcT hlcS hcohT hcohS htrT htrS hpair
    refine sfAsmCallSpec_isDefEq_mono Ψ Γalg _ _ _ _ (fun _ _ _ _ => False) (fun _ _ _ _ => False)
      hDeq fun ⟨res, ⟨⟩⟩ m2 ⟨H', H_cl, hbr, hm2Lp0, hres1⟩ => ?_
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

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfAsmCallSpec_whnf_mono
#assert_std3 sfAsmCallSpec_infer_mono
#assert_std3 sfAsmCallSpec_ensureType_mono
#assert_std3 sfIndCbEnv
#assert_std3 sfIndCbEnv_xFree
#assert_std3 sfAddIndSnapBaseEnv
#assert_std3 sfAddIndSnapBaseEnv_xFree
#assert_std3 sfAddIndSnapEnv
#assert_std3 sfAddIndSnapEnv_xFree
#assert_std3 sfIndCbEnv_le_snapEnv
#assert_std3 sfIndCbEnv_has_all_6_ind_callbacks
#assert_std3 sfAddIndSnapEnv_has_ad_add_inductive_run
#assert_std3 sfAddIndSnapEnv_has_ad_add_inductive
#assert_std3 lkIndHeapExtFaithful_of_compiled
#assert_std3 lk_sf_ad_add_inductive_compiled_phase1_ext_wp
#assert_std3 sfIndSnap_alloc_tc_lctx_twoZoneExt
#assert_std3 sfIndSnap_teardown_invLp0_ind_u64
#assert_std3 SfIndLp0ReadOnlyTransfer
#assert_std3 sfIndSnap_ind_whnf_of_compiled
#assert_std3 sfIndSnap_ind_infer_of_compiled
#assert_std3 sfIndSnap_ind_check_of_compiled
#assert_std3 sfIndSnap_ind_ensure_sort_of_compiled
#assert_std3 sfIndSnap_ind_ensure_type_of_compiled
#assert_std3 sfIndSnap_ind_is_def_eq_of_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpOps
