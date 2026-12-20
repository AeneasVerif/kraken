/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Core.ProofsData
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Bridge: Direct `0`-`Γrem` Discharge of ALL `18/18` WHNF Externs
(`SingleFile/UnivTcStrictBridgeWhnf`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) direct **`0`-`Γrem`**
discharge of **ALL `18/18` WHNF algebraic externs** on `SfStrictTcInvH` / `SfStrictTcInvHLe` /
`SfStrictTcInvHAt` / `SfStrictTcOwned` inside `sfFullCompiledTcEnv Ψ` (`0` mocks, `0`
`Env.override`):

1. **4/4 Verbatim `AlgNatRec` Read-Only Externs on `SfStrictTcInvH` (`0` extra hyps):**
   `getRecRuleFor_ok`, `isCtorApp_ok`, `isQuotName_ok`, `exprToNatVal_ok`.
2. **14/14 `SfZeroAlgWhnfRemExt` Externs directly on `sfFullCompiledTcEnv Ψ` (`0` `Γrem`):**
   - `nameIsNatOp_ok`: **100% verbatim** on `SfStrictTcInvH` (all `16` `Nat.*` opcodes!).
   - `reduceNatBinop_ok_le` (`SfStrictTcInvHLe`, `0` limb-bound hyps) & `reduceNatBinop_ok`
     (`SfStrictTcInvH`, sharp `lkNatBinOpStrictOk`),
   - `natSucc_ok_le` (`SfStrictTcInvHLe`, `0` limb-bound hyps) & `natSucc_ok` (`SfStrictTcInvH`),
     returning **unconditional `0`-`LkAllStuck` `BorrowStepH` & `FreshOwnedH`**,
   - `litMkNat_owned_ok` + `litMkNat_stuck_ok` (literal `ConsumingStep1H`),
   - `exprMkLit_owned_ok` + `exprMkLit_stuck_ok` (BOTH `.natVal` AND `.strVal`, literal
     `ConsumingStep1H`),
   - `natLitToCtor_ok` (19-rule `IsDefEqCastB`),
   - `exprMkConst_owned_ok` + `exprMkConst_stuck_ok` (literal `Consuming2To1H`),
   - `exprMkApp_owned_ok` + `exprMkApp_stuck_ok` (literal `Consuming2To1H` & `ConsumingStepListH`),
   - `exprMkProj_owned_ok` (small scalar AND big MPZ `idx`),
   - `tcMkAppSlice_owned_ok`,
   - `applyRevArgs_owned_ok` (full loop induction with OOM-safe `lk_dec`),
   - `exprInstantiate_ok` (sharp Audit Fact 3 `maxSubMDataDepth ≤ M`),
   - `exprInstLparams_fast_ok` (`0`-param real C0 fast path) & `exprInstLparams_ok` (polymorphic
     branch parameterized ONLY on `SfStrictPolyInstBridge`),
   - `strLitToCtor_whnf_ok` (**unconditional `0`-`LkAllStuck` `BorrowStepH` & `FreshOwnedH`**!).
3. **Bonus `exprCheapBetaReduce_ok` + Candid `0`-Hypothesis (`isForall = false`) Sharpness
   Obstruction `obstruct_inst1_mdata_depth_ceiling`**.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Std.Alloc.Spec.Slab (allocCap)
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData (instantiateLParamsPure_shortCircuit)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers (lkExprCheapBetaReduce)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprInstantiateLParamsSpec lkExprLevelsReduced lkExprLevelsDepthLt)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (lkTcEnvVerTag)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
  (lkNameIsNatOpSpec lkNatOpTable lkStrMatchChain lkU64LeWant)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkLiveObjAt_ne_of_fresh lkHeapTcWf_of_fresh_insert LkDecNonFreeAt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_inc_step lkTwoZoneExt_dec_nonfree_step lkTwoZoneExt_unpack_mh
   lkTwoZoneExt_to_liveHeapInv lkDecExtCoreSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkConstExtSpec lkExprMkAppExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
  (lkApplyRevArgsLiveSpec lkApplyRevArgsLiveLoop)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
  (lkExprInstantiateLParamsExtSpec lkExprInstantiateLParamsFastExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkTwoZoneExt_liveLit_to_hashAt lkTwoZoneExt_liveName_to_hashAt
   lkTwoZoneExt_liveLevelList_to_memAt lkExprLitData_eq_data lkExprConstData_eq_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (isTaggedScalar_false_and1 liveCtor_objTag liveCtor_ctorGet liveExpr_ptr_props)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (sfLowerExtraSpecs)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore (sfu_extFramed)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rcSupp_sub_add1 heapReach_mono_root lkNatBinOpEval lkNatPredEval)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkEnvLiveMemCov_to_liveMem)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase (Consuming2To1H)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (ConsumingStepListH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
  (LkAlgHeapInv LkAlgHeapInvLe lkAlg_litMkNat_step_le lkAlg_exprMkApp_step
   lkAlg_liveName_isStr1 lkAlg_liveStr_eqU64Le lkAlg_dec_step lkAlg_dec_step_le
   lkAlgHeapInvLe_of_freshMpzStep lkAlgHeapInv_of_freshMpzStep)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd (lkAlg_natSucc_twoZoneExt)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat (lkNatBinOpStrictOk)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
  (lkAlg_getRecRuleFor_live lkAlg_isCtorApp_live lkAlg_isQuotName_live)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (lkExprMaxSubMDataDepth lkListMaxMDataDepth LkExprListLiveBvr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore (lkBox_isTaggedScalar_f)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope (LkAllStuck)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeWhnf leaked arch imports: {arch.toList}"

local macro "mem_spec_w" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]; repeat first | exact List.mem_cons_self | apply
    List.mem_cons_of_mem))

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem sfLowerExtraSpecs_nodup_w (Ψ : CodeSpecEnv) :
    ((sfLowerExtraSpecs Ψ).map SpecEntry.name).Nodup := by
  have hEq : (sfLowerExtraSpecs Ψ).map SpecEntry.name =
      [ "lk_drop_children", "lk_dec"
      , "lk_lit_mk_nat", "lk_expr_mk_lit", "lk_name_mk_str", "lk_expr_mk_const", "lk_expr_mk_app"
      , "lk_list_cons", "lk_mk_const_str1", "lk_mk_const_str2", "lk_level_mk_succ"
      , "lk_expr_mk_sort", "lk_nat_sub", "lk_expr_instantiate_lparams", "lk_expr_eq_core"
      , "lk_expr_eqv", "lk_hmap_insert", "lk_level_check_with_vis", "lk_level_check_structural"
      , "lk_str_lit_to_ctor", "lk_expr_map_find", "lk_expr_map_insert"
      , "lk_expr_pset_contains_ordered", "lk_expr_pset_contains", "lk_expr_pset_insert"
      , "lk_lit_type", "lk_is_str_oflist_app"
      , "lk_lctx_find_decl", "lk_lctx_find_decl_fvar"
      , "lk_lctx_is_let_fvar", "lk_lctx_get_let_value", "lk_lctx_whnf_fvar"
      , "lk_sf_env_is_quot_init", "lk_sf_env_find_local", "lk_env_find_rt"
      , "lk_tc_check_level", "lk_tc_is_nat_succ", "lk_tc_is_delta", "lk_apply_rev_args"
      , "lk_tc_unfold_definition_core", "lk_tc_unfold_definition"
      , "lk_sf_tc_unfold_app_spine"
      , "lk_cpp0_try_reduce_accel", "lk_cpp0_try_reduce_accel_gated", "lk_tc_accel_dispatch"
      , "lk_sf_tc_unfold_definition" ] := rfl
  rw [hEq]; decide

private theorem sfLowerExtra_lift_full {Ψ : CodeSpecEnv} {nm : Sym} {as bs : List Ty}
    {S : Spec as bs} (hmem : ⟨nm, as, bs, S, false⟩ ∈ sfLowerExtraSpecs Ψ) :
    (sfFullCompiledTcEnv Ψ).Has nm S := by
  have hSat : (Env.ofTable (sfLowerExtraSpecs Ψ)).Sat (sfLowerExtraSpecs Ψ) :=
    Env.Sat.ofTable_self (sfLowerExtraSpecs_nodup_w Ψ)
  have hHas : (Env.ofTable (sfLowerExtraSpecs Ψ)).Has nm S :=
    fun xs m Q X hs => (hSat ⟨nm, as, bs, S, false⟩ hmem) xs m Q X hs
  exact sfAssemblyCore_lift_full fun xs m Q X hs => Or.inl (Or.inl (Or.inr (hHas xs m Q X hs)))

private theorem allocCap_le_2p64_w {n : Nat} (hn : n ≤ 41) : allocCap n ≤ 2 ^ 64 := by
  have hall : ∀ k : Fin 42, allocCap k.1 ≤ 2 ^ 64 := by decide
  exact hall ⟨n, by omega⟩

private theorem ctor1_0_atPtr_w (p a : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] []) =
      (cell64 (p + 8#64) a ⋆ region (p + 16#64) (cap - 16)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, bytes_nil, sep_emp, sep_emp]; rfl

private theorem ctor1_8_atPtr_w (p a d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a] (scalarToBytes i64 d)) =
      (cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil, sep_emp]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]; rfl

private theorem ctor2_8_atPtr_w (p a b d : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 d)) =
      ((cell64 (p + 8#64) a ⋆ cell64 (p + 16#64) b) ⋆
        cell64 (p + 24#64) d ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil, sep_emp, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8 = 16#64 by decide]
  simp only [List.length_cons, List.length_nil, scalarToBytes_length]; rfl

private theorem lkObjCsSzWf_ctor_cap_w {tag nObjs scSz cap : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (ho : objs.length = nObjs) (hs : sc.length = scSz)
    (hlt : lkCtorAlignedSize nObjs scSz < 65536) (hcap : lkCtorAlignedSize nObjs scSz ≤ cap) :
    LkObjCsSzWf { hdr := lkMkCtorHdr tag nObjs scSz, cap := cap, pay := .ctor objs sc } := by
  have h := lkObjCsSzWf_mkCtor (tag := tag) (objs := objs) (sc := sc) (cap := cap)
    (by rw [ho, hs]; exact hlt) (by rw [ho, hs]; exact hcap)
  rw [ho, hs] at h; exact h

private theorem lkAlg_steal1_insert_w {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {u p : BitVec 64} {eo : LkHeapObj}
    (hSt : LkAlgRcState M H (rcAdd1 R u))
    (hfresh : H p = none) (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false)
    (hrc1 : eo.hdr.rc = 1#32) (hch : eo.pay.children = [u])
    (hnonMpz : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (htag : eo.hdr.tag.toNat = 0 ∨ eo.hdr.tag.toNat = 9) (heoCs : LkObjCsSzWf eo) :
    H ⊆_heap (H.insert p eo) ∧ LkAlgRcState M (H.insert p eo) (rcAdd1 R p) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have huLive : LkLiveObjAtH H u := hSt.2.2.2.2.2.2.2 u (by unfold rcSupp rcAdd1; simp)
  have huNe : u ≠ p := lkLiveObjAt_ne_of_fresh hfresh hp0 hpns huLive
  have hRlive : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (rcSupp_sub_add1 R u q hq)
  have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
    by_cases hqp : q = p
    · subst hqp; exact ⟨hp0, hpns⟩
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
  have hchL : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc => by
    rw [hch] at hc; simp only [List.mem_singleton] at hc; subst hc; exact huLive
  have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
    by_cases hqp : q = p
    · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
      exact lkLiveObjAtH_mono_on hle trivial (hchL c hc)
    · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
      exact lkLiveObjAtH_mono_on hle trivial (hSt.2.1 q o hq c hc)
  have hExprP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e :=
    fun e he => by
      have hBad : ∀ {t : Nat} {os sc},
          LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc → t ≠ 0 → t ≠ 9 → False :=
        fun hc h0 h9 => by
          rcases hc with ⟨_, _, ⟨o', ho', ht', _, _⟩ | ⟨_, hp', _⟩⟩
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
            rcases htag with h | h <;> omega
          · cases hp'
      cases e with
      | bvar _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
      | fvar _ | mvar _ | sort _ =>
        rcases he with ⟨_, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
      | const _ _ | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBad hc (by decide) (by decide))
  have htc' : LkHeapTcWf M (H.insert p eo) :=
    lkHeapTcWf_of_fresh_insert hSt.2.2.1 hfresh hp0 hpns hnonMpz hchL hExprP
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
      exact lkLiveObjAtH_mono_on hle trivial (hRlive q hq)
  exact ⟨hle, hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩

private theorem lkDecExt_allStuck_noop_w {rt o : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hwf : LkHeapWf H) (hStuck : LkAllStuck H) (ho : LkLiveObjAtH H o)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' → Q (0#32, ()) m') :
    lkDecExtCoreSpec (rt, o, ()) m Q X := by
  have hnf : LkDecNonFreeAt H o := by
    rcases ho with rfl | hsc | ⟨obj, hobj⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · have hsk := hStuck o obj trivial hobj
      exact Or.inr (Or.inr ⟨obj, hobj, by simp [lkRcIsLastRef, hsk, lkRcStuckSt, lkRcLastMt]⟩)
  have hEqH : H.decSharedAt o = H := by
    rcases ho with rfl | hsc | ⟨obj, hobj⟩
    · have hnone : H 0#64 = none := by
        cases h : H 0#64 with | none => rfl | some e => exact False.elim ((hwf 0#64 e h).1 rfl)
      unfold LkHeapMap.decSharedAt; rw [hnone]
    · have hnone : H o = none := by
        cases h : H o with | none => rfl | some e => rw [(hwf o e h).2] at hsc; cases hsc
      unfold LkHeapMap.decSharedAt; rw [hnone]
    · funext q; unfold LkHeapMap.decSharedAt; rw [hobj]
      have hdec : lkDecRc1 obj.hdr = obj.hdr := by
        unfold lkDecRc1; simp [hStuck o obj trivial hobj, lkRcStuckSt, lkRcStickyDrop]
      by_cases hqo : q = o
      · subst hqo; simp [LkHeapMap.insert, hdec, hobj]
      · simp [LkHeapMap.insert, hqo]
  refine lkTwoZoneExt_dec_nonfree_step hExtFr hm hnf fun m' hm' => ?_
  rw [hEqH] at hm'; exact hQ m' hm'

private theorem lkAlgRcState_addRoot_stuck_w {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {o : BitVec 64} (hSt : LkAlgRcState M H R) (hStuck : LkAllStuck H) (ho : LkLiveObjAtH H o) :
    LkAlgRcState M H (rcAdd1 R o) := by
  obtain ⟨addrs, hndA, hdomA, _⟩ := hSt.2.2.2.2.2.2.1
  have hrc' : LkRcInv H (rcAdd1 R o) := by
    refine ⟨addrs, hndA, hdomA, fun p obj hp => ?_⟩
    exact Or.inl (hStuck p obj trivial hp)
  have hRlive' : ∀ q, rcSupp (rcAdd1 R o) q → LkLiveObjAtH H q := fun q hq => by
    by_cases hqo : q = o
    · subst hqo; exact ho
    · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqo, Nat.add_zero] at hq
      exact hSt.2.2.2.2.2.2.2 q hq
  exact ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, hrc', hRlive'⟩

private theorem lkAlgRcState_incAtN_w {M : Nat} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {o : BitVec 64} (hSt : LkAlgRcState M H R) (ho : LkLiveObjAtH H o) :
    LkAlgRcState M (H.incAtN o 1) (rcAdd1 R o) := by
  have hle := lkHeapLe_of_incAtN H o 1
  have hwf' : LkHeapWf (H.incAtN o 1) := fun q obj hq => by
    unfold LkHeapMap.incAtN at hq; cases hv : H o with
    | none => rw [hv] at hq; exact hSt.1 q obj hq
    | some ov =>
      rw [hv] at hq; by_cases hqo : q = o
      · subst hqo; exact hSt.1 q ov hv
      · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hSt.1 q obj hq
  have hnd' : LkHeapNoDanglingH (H.incAtN o 1) := fun q obj hq c hc => by
    have hup : ∀ x, LkLiveObjAtH H x → LkLiveObjAtH (H.incAtN o 1) x := fun x hx =>
      lkLiveObjAtH_mono_on hle trivial hx
    unfold LkHeapMap.incAtN at hq; cases hv : H o with
    | none => rw [hv] at hq; exact hup c (hSt.2.1 q obj hq c hc)
    | some ov =>
      rw [hv] at hq; by_cases hqo : q = o
      · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact hup c (hSt.2.1 q ov hv c hc)
      · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq; exact hup c (hSt.2.1 q obj hq c hc)
  have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.incAtN o 1) := fun q obj a s d ls c hq hp => by
    unfold LkHeapMap.incAtN at hq; cases hv : H o with
    | none => rw [hv] at hq; exact hSt.2.2.2.1 q obj a s d ls c hq hp
    | some ov =>
      rw [hv] at hq; by_cases hqo : q = o
      · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact hSt.2.2.2.1 q ov a s d ls c hv hp
      · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq
        exact hSt.2.2.2.1 q obj a s d ls c hq hp
  have hmpzB' : LkHeapMpzBoundWf (H.incAtN o 1) := fun q obj a s d ls c hq hp => by
    unfold LkHeapMap.incAtN at hq; cases hv : H o with
    | none => rw [hv] at hq; exact hSt.2.2.2.2.1 q obj a s d ls c hq hp
    | some ov =>
      rw [hv] at hq; by_cases hqo : q = o
      · subst hqo; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact hSt.2.2.2.2.1 q ov a s d ls c hv hp
      · simp only [LkHeapMap.insert, hqo, ↓reduceIte] at hq
        exact hSt.2.2.2.2.1 q obj a s d ls c hq hp
  have hRlive' : ∀ q, rcSupp (rcAdd1 R o) q → LkLiveObjAtH (H.incAtN o 1) q := fun q hq => by
    by_cases hqo : q = o
    · subst hqo; exact lkLiveObjAtH_mono_on hle trivial ho
    · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqo, Nat.add_zero] at hq
      exact lkLiveObjAtH_mono_on hle trivial (hSt.2.2.2.2.2.2.2 q hq)
  exact ⟨hwf', hnd', UnivTcCicRuntimeWpCore.lkHeapTcWf_incAtN hSt.2.2.1 o 1, hmpz', hmpzB',
    UnivTcCicRuntimeWpCore.lkObjCsSzWf_incAtN hSt.2.2.2.2.2.1 o 1,
    UnivTcWhnfDeepWpInstBase.lkRcInv_inc hSt.2.2.2.2.2.2.1 o, hRlive'⟩

private theorem sfStrictBodyAt_unpack_base_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R_in R_base A F Δ lps k m}
    (hm : SfStrictTcBodyAt cfg Ψ fvSt H R_in A F Δ lps k m)
    (hSub : ∀ p, R_base p ≤ R_in p) :
    ∃ (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat)
      (ngPfx : BitVec 64) (Frest : Mem 64 → Prop),
      let R_loc : BitVec 64 → Nat :=
        fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      LkExtFramed (allocMapUnion cs.bufLive A) Frest ∧
      LkAlgRcState cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R_in p) ∧
      (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest) m ∧
      (∀ (R' : BitVec 64 → Nat) (H' : LkHeapMap) (m' : Mem 64),
        LkHeapLeOn (HeapReach H (rcSupp (fun p => R_loc p + rcFull cfg.R_env R_base p))) H H' →
        LkAlgRcState cfg.base.M H' (fun p => R_loc p + rcFull cfg.R_env R' p) →
        (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆ Frest)
          m' →
        SfStrictTcBodyAt cfg Ψ fvSt H' R' A F Δ lps k m' ∧
        (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
          ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m')) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_totB : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R_base p
  let Frest : Mem 64 → Prop :=
    (lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
     cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
     cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
     lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
     cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
     lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
     SfUnifiedHooksMem cfg Ψ) ⋆ cs.mem cfg.base.st ⋆ F
  have hRliveB : ∀ q, rcSupp R_totB q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by
      have := hSub q; unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢
      unfold rcFull at hq ⊢; omega)
  have hHeadM : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) → h = dyn.head :=
    fun h ⟨R0, hR0⟩ => by
      have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
        unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨R1, hR1⟩ := h1
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
  refine ⟨dyn, cs, R_pin, ngPfx, Frest, sfu_extFramed hFr hcs, hSt,
    by dsimp only [Frest]; fperm hmem, fun R' H' m' hleB hSt' hm' => ?_⟩
  have hleLoc : LkHeapLeOn (HeapReach H (rcSupp R_loc)) H H' :=
    hleB.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; omega)
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hleB.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; unfold rcFull; omega)
  have hleHead : LkHeapLeOn (HeapReach H (fun q => q = dyn.head)) H H' :=
    hleLoc.anti (heapReach_mono_root fun q hq => by
      subst hq; unfold rcSupp; dsimp only [R_loc, rcUnit]; simp only [↓reduceIte]; omega)
  have hlePinEnv : LkHeapLeOn (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) H H' :=
    hleB.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; unfold rcFull; omega)
  have hleNg : LkHeapLeOn (HeapReach H (fun q => q = ngPfx)) H H' :=
    hleLoc.anti (heapReach_mono_root fun q hq => by
      subst hq; unfold rcSupp; dsimp only [R_loc, rcUnit]; simp only [↓reduceIte]; omega)
  have hfpPin : LiveFootprint H (HeapReach H (rcSupp (fun q => R_pin q + cfg.R_env q))) :=
    liveFootprint_reach hSt.2.1 fun q hq =>
      hRliveB q (by unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; unfold rcFull; omega)
  have hcs' := sfUnifiedCachesWf_mono_on hSt.2.1
    (fun q hq => hRliveB q (by
      unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; unfold rcFull; omega))
    (hleB.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; unfold rcFull; omega)) hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hleHead (heapClosed_reach H _)
    (TwoZoneReach.root rfl) hch
  have hlp' : LiveLpsIn H' dyn.lpP lps := by
    rcases hrlp with h1 | hr
    · rw [h1] at hlp ⊢
      cases lps with
      | nil => exact hlp
      | cons _ _ => rcases hlp with ⟨_, _, ⟨_, hns, _⟩, _, _⟩; cases hns
    · exact liveLpsIn_mono_on hlePinEnv (heapClosed_reach H _) hr hlp
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpPin.2, hfpPin.1⟩ hlePinEnv
        (fun _ h => TwoZoneReach.root h) dyn.lpP hr
  have hng' := liveNameIn_mono_on hleNg (heapClosed_reach H _) (TwoZoneReach.root rfl) hng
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
    sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hSt.2.1
      (fun q hq => hRliveB q (by
        unfold rcSupp at hq ⊢; dsimp only [R_totB, R_loc] at hq ⊢; unfold rcFull; omega))
      hleEnv hx) (by dsimp only [Frest] at hm'; fperm hm')
  refine ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt', hcs', hfl, hcompat, hndV, hch',
      hlp', hrlp', hng', by fperm hmEnv⟩,
    fun h hh => by rw [hHeadM h hh]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv
                   exact ⟨_, by fperm hmEnv⟩⟩

private theorem headPin_pres_w {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hPres : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' :=
  fun h hh => hPres h (hp h hh)

private theorem rcAdd1_eq_w (R_loc R_env R : BitVec 64 → Nat) (p : BitVec 64) :
    rcAdd1 (fun q => R_loc q + rcFull R_env R q) p =
    (fun q => R_loc q + rcFull R_env (rcAdd1 R p) q) := by
  funext q; simp only [rcFull, rcAdd1]; omega

private theorem rcAdd1_ite_eq_w (R_loc R_env R : BitVec 64 → Nat) (r : BitVec 64) :
    (if r = 0#64 then (fun q => R_loc q + rcFull R_env R q)
     else rcAdd1 (fun q => R_loc q + rcFull R_env R q) r) =
    (fun q => R_loc q + rcFull R_env (if r = 0#64 then R else rcAdd1 R r) q) := by
  by_cases hr : r = 0#64
  · rw [ite_eq_left hr, ite_eq_left hr]
  · rw [ite_eq_right hr, ite_eq_right hr]; exact rcAdd1_eq_w R_loc R_env R r

private theorem lkBytesMatchU64Le_eq_of_check {bs target : List UInt8} {len : Nat}
    {w0 w1 : BitVec 64} (h : lkBytesMatchU64Le bs len w0 w1)
    (hLen : target.length = len)
    (hChk : (List.range len).all (fun i =>
      (target.getD i 0).toBitVec.setWidth 32 == lkU64LeWant (BitVec.ofNat 64 i) w0 w1) = true) :
    bs = target := by
  apply List.ext_getElem (by rw [h.1, hLen])
  intro i hi1 hi2
  have h1 := h.2 i (h.1 ▸ hi1)
  have h2 : (target[i]'hi2).toBitVec.setWidth 32 = lkU64LeWant (BitVec.ofNat 64 i) w0 w1 := by
    have hall := List.all_eq_true.mp hChk i (List.mem_range.mpr (h.1 ▸ hi1))
    rw [beq_iff_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi2] at hall; exact hall
  have heq := h1.trans h2.symm
  have htn := congrArg BitVec.toNat heq
  rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (by omega : (bs[i]'hi1).toBitVec.toNat < 2 ^ 32),
    Nat.mod_eq_of_lt (by omega : (target[i]'hi2).toBitVec.toNat < 2 ^ 32)] at htn
  exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq htn)

private theorem lkBytesMatch_str_w {bs : List UInt8} {len : Nat} {w0 w1 : BitVec 64} {s : String}
    (h : lkBytesMatchU64Le bs len w0 w1)
    (hLen : s.toUTF8.toList.length = len)
    (hChk : (List.range len).all (fun i =>
      (s.toUTF8.toList.getD i 0).toBitVec.setWidth 32 ==
        lkU64LeWant (BitVec.ofNat 64 i) w0 w1) = true) :
    bs = s.toUTF8.toList :=
  lkBytesMatchU64Le_eq_of_check h hLen hChk

private theorem lkAlg_exprMkLit_all_step_w {M : Nat} {rt lit : BitVec 64} {l : LkLiteral}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post t1} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInv M H (rcAdd1 R lit))
    (hl : LiveLitIn H lit l) (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ e H' m',
      ((e = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧ LkAlgHeapInv M H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (e ≠ 0#64 ∧ H ⊆_heap H' ∧ H e = none ∧ LkAlgHeapInv M H' (rcAdd1 R e) ∧
        LiveExprIn H' e (.lit l) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (e, ()) m') :
    lkExprMkLitExtSpec (rt, lit, ()) m Q X := by
  have hLAt := lkTwoZoneExt_liveLit_to_hashAt hm hinv.2.2.1.1 hl
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨l.hash, regs, live, rm, Rm, hLAt, hmU,
    fun m1 _ hm1 => lkAlg_dec_step hExtFr hinv (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H' m' hle hSt' hm' => hQ 0#64 H' m' (Or.inl ⟨rfl, hle, hSt', hm'⟩),
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h24le, hcapAc, hnone, hm1⟩ => ?_⟩
  let eo : LkHeapObj :=
    { hdr := lkMkCtorHdr 9 1 8, cap := cap1
      pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
  have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_w (by decide)
  have hwfP : eo.pay.Wf eo.hdr cap1 := by
    dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
    exact ⟨by decide, by simp, by simp,
      by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
  have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
    dsimp only [eo]; rw [ctor1_8_atPtr_w, ← lkExprLitData_eq_data l]; fperm hm1
  obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
    (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
  have heoCs : LkObjCsSzWf eo :=
    lkObjCsSzWf_ctor_cap_w rfl (by rw [scalarToBytes_length]; rfl) (by decide) h24le
  obtain ⟨hle, hSt'⟩ := lkAlg_steal1_insert_w hinv hHnone hp0 hpNs
    rfl rfl (fun _ _ _ _ _ h => by cases h)
    (Or.inr (by dsimp only [eo, lkMkCtorHdr]; decide)) heoCs
  have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 9 [lit]
      (scalarToBytes i64 (LkExpr.lit l).data) :=
    ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
      by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
  exact hQ p (H.insert p eo) m1
    (Or.inr ⟨hp0, hle, hHnone, hSt', ⟨lit, hCtor, liveLitIn_mono hle hl⟩, hmIns⟩)

private theorem lkAlg_exprMkConst_step_w {M : Nat} {rt nmP usP : BitVec 64} {nm : LkName}
    {us : List LkLevel} {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post t1} {X : XPost}
    (hExtFr : LkExtFramed ext F) (hinv : LkAlgHeapInv M H (rcAdd1 (rcAdd1 R usP) nmP))
    (hNm : LiveNameIn H nmP nm) (hUs : LiveLevelsIn H usP us) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ e H' m',
      ((e = 0#64 ∧ LkHeapLeOn (HeapReach H (rcSupp R)) H H' ∧ LkAlgHeapInv M H' R ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m') ∨
       (e ≠ 0#64 ∧ H ⊆_heap H' ∧ H e = none ∧ LkAlgHeapInv M H' (rcAdd1 R e) ∧
        LiveExprIn H' e (.const nm us) ∧
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m')) → Q (e, ()) m') :
    lkExprMkConstExtSpec (rt, nmP, usP, ()) m Q X := by
  obtain ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hRlive2⟩ := hinv
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hm hNm
  have hUAt := lkTwoZoneExt_liveLevelList_to_memAt hm hcs hUs
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨nm.hash, us.map LkLevel.data, regs, live, rm, Rm, hNAt, hUAt, hmU,
    fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · have hinv0 : LkAlgHeapInv M H (rcAdd1 (rcAdd1 R usP) nmP) :=
      ⟨hwf, hnd, htc, hmpz, hmpzB, hcs, ⟨addrs, hacc⟩, hRlive2⟩
    refine lkAlg_dec_step hExtFr hinv0 (hKeep regs m1 (sameRegionsGeom_refl regs) hm1)
      fun _ H1 m2 hle1 hinv1 hm2 => ?_
    refine lkAlg_dec_step hExtFr hinv1 hm2 fun _ H2 m3 hle2 hinv2 hm3 => ?_
    have hfpR : LiveFootprint H (HeapReach H (rcSupp R)) :=
      liveFootprint_reach hnd fun p hp =>
        hRlive2 p (rcSupp_sub_add1 _ nmP p (rcSupp_sub_add1 R usP p hp))
    have hle1R : LkHeapLeOn (HeapReach H (rcSupp R)) H H1 :=
      hle1.anti (heapReach_mono_root (rcSupp_sub_add1 R usP))
    have hreach1 : ∀ p, HeapReach H (rcSupp R) p → HeapReach H1 (rcSupp R) p := fun p hp =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpR.2, hfpR.1⟩ hle1R
        (fun _ h => TwoZoneReach.root h) p hp
    exact hQ 0#64 H2 m3 (Or.inl ⟨rfl, hle1R.trans (hle2.anti hreach1), hinv2, hm3⟩)
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap1
        pay := .ctor [nmP, usP] (scalarToBytes i64 (LkExpr.const nm us).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_w (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
      dsimp only [eo]; rw [ctor2_8_atPtr_w, ← lkExprConstData_eq_data nm us]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have heoCs : LkObjCsSzWf eo :=
      lkObjCsSzWf_ctor_cap_w rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le
    have hRlive : ∀ q, rcSupp R q → LkLiveObjAtH H q := fun q hq =>
      hRlive2 q (rcSupp_sub_add1 _ nmP q (rcSupp_sub_add1 R usP q hq))
    have hNmL : LkLiveObjAtH H nmP := hRlive2 nmP (by unfold rcSupp rcAdd1; simp)
    have hUsL : LkLiveObjAtH H usP :=
      hRlive2 usP (rcSupp_sub_add1 _ nmP usP (by unfold rcSupp rcAdd1; simp))
    have hNmNe : nmP ≠ p := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hNmL
    have hUsNe : usP ≠ p := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hUsL
    have hswap : rcAdd1 (rcAdd1 R usP) nmP = rcAdd1 (rcAdd1 R nmP) usP := by
      funext q; unfold rcAdd1; omega
    have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq
    have hchL : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc => by
      simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact lkLiveObjAtH_mono_on hle trivial (hchL c hc)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hnd q o hq c hc)
    have hExprP : ∀ e, LiveExprIn (H.insert p eo) p e → lkMDataDepth e ≤ M ∧ LkExprEmptyMData e :=
      fun e he => by
        have hBad : ∀ {t : Nat} {os sc},
            LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc → t ≠ 4 → False :=
          fun hc ht4 => by
            rcases hc with ⟨_, _, ⟨o', ho', ht', _, _⟩ | ⟨_, hp', _⟩⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
              exact ht4 (by dsimp only [eo, lkMkCtorHdr] at ht'; exact ht'.symm)
            · cases hp'
        cases e with
        | const _ _ => exact ⟨Nat.zero_le _, trivial⟩
        | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
          rcases he with ⟨_, hc, _⟩; exact False.elim (hBad hc (by decide))
        | app _ _ | mdata _ _ =>
          rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBad hc (by decide))
        | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
          rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBad hc (by decide))
        | letE _ _ _ _ _ =>
          rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBad hc (by decide))
    have htc' : LkHeapTcWf M (H.insert p eo) :=
      lkHeapTcWf_of_fresh_insert htc hHnone hp0 hpNs (fun _ _ _ _ _ h => by cases h) hchL hExprP
    have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hp => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        cases hp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hp
    have hmpzB' : LkHeapMpzBoundWf (H.insert p eo) := fun q o a s d ls c hq hp => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        cases hp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzB q o a s d ls c hq hp
    have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact heoCs
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq
    have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal2 (hswap ▸ hacc) hnd hRlive hp0 hpNs hHnone
        rfl rfl hNmNe hUsNe⟩
    have hRlive' : ∀ q, rcSupp (rcAdd1 R p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hRlive q hq)
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 4 [nmP, usP]
        (scalarToBytes i64 (LkExpr.const nm us).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
        by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    exact hQ p (H.insert p eo) m1
      (Or.inr ⟨hp0, hle, hHnone, ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩,
        ⟨nmP, usP, hCtor, liveNameIn_mono hle hNm, liveLevelsIn_mono hle hUs, hdb⟩, hmIns⟩)

public section

/-! ## 1. `4/4` Verbatim `AlgNatRec` Read-Only Externs on `SfStrictTcInvH` (`0` `Γrem`) -/

/-- **WHNF 1/18 (`lk_tc_get_rec_rule_for`, 100% verbatim on `SfStrictTcInvH`):** `0` `Γrem`! -/
theorem sfStrict_getRecRuleFor_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k rvP rv maj majE m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (_hfp : LiveFootprint H S)
    (hrv : UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv) (hmaj : LiveExprIn H maj majE)
    (hQ : ∀ rP H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (rP ≠ 0#64 → ∃ rV us args, UnivTcWhnfDeepWpBase.LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧ majE = lkMkAppSpine (.const rV.ctor us) args) →
      Q (rP, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_get_rec_rule_for" t3 t1 (cfg.base.tc, rvP, maj, ()) m Q
      (fun _ _ _ _ => False) := by
  have hmOrig := hm
  have hinv := hm.to_liveHeapInv
  have hmpzB := hm.to_mpzBound
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩ := hm
  have hTcPool : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  exact (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.1 _ _ _ _
    (lkAlg_getRecRuleFor_live hinv hmpzB hTcPool hrv hmaj fun rP hres _ =>
      hQ rP H m (borrowStepH_refl S H) hmOrig hres)

/-- **WHNF 2/18 (`lk_tc_is_constructor_app`, 100% verbatim on `SfStrictTcInvH`):** `0` `Γrem`! -/
theorem sfStrict_isCtorApp_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k e eE m}
    {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (_hfp : LiveFootprint H S)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_constructor_app" t2 [i32] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hmOrig := hm
  have hinv := hm.to_liveHeapInv
  have hmpzB := hm.to_mpzBound
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩ := hm
  have hTcSt : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ R0) m := by
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨Fe, hCovM⟩ : ∃ Fe,
      (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ Fe) m :=
    ⟨_, by fperm hmem⟩
  have hEnv : ∃ Fe', (lkEnvLiveMem H cfg.base.envP lkenv ⋆ Fe') m :=
    ⟨Fe, sep_mono (fun _ h => lkEnvLiveMemCov_to_liveMem h.1) hCovM⟩
  have hPow : ∀ (cap : BitVec 64) (Rc : Mem 64 → Prop),
      (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m → cap ≠ 0#64 →
      (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
    intro cap Rc hcap hc0
    obtain ⟨mE, mF, rfl, hd, hCov, _⟩ := sep_iff.mp hCovM
    have hcapE : ∃ Re, (cell64 (cfg.base.envP + 8#64) cap ⋆ Re) mE := by
      rcases lkEnvLiveMemCov_to_liveMem hCov.1 with ⟨_, es, cap0, len, tomb, ver, up, qi, tl, sl,
        _, _, _, _, _, _, hmE⟩
      unfold lkEnvStructMem at hmE
      have hmE0 : (cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) mE := by fperm hmE
      have hcap0 : ((cell64 (cfg.base.envP + 8#64) cap0 ⋆
          (cell64 cfg.base.envP es ⋆ cell64 (cfg.base.envP + 16#64) len ⋆
           cell64 (cfg.base.envP + 24#64) tomb ⋆ cell (t := i32) (cfg.base.envP + 32#64) qi ⋆
           cell (t := i32) (cfg.base.envP + 36#64) tl ⋆ cell64 (cfg.base.envP + 40#64) ver ⋆
           cell64 (cfg.base.envP + 48#64) 0#64 ⋆ cell64 (cfg.base.envP + 56#64) up ⋆
           (if cap0 = 0#64 then emp else lkEnvEntriesMem es sl))) ⋆ Eq mF) (mE ∪ mF) :=
        sep_iff.mpr ⟨mE, mF, rfl, hd, hmE0, rfl⟩
      have heq : cap = cap0 := Option.some.inj ((loadVal_cell64 hcap).symm.trans
        (loadVal_cell64 (by fperm hcap0)))
      subst heq; exact ⟨_, hmE0⟩
    obtain ⟨Re, hRe⟩ := hcapE
    exact hCov.2.2 cap Re hRe hc0
  exact (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.1 _ _ _ _
    (lkAlg_isCtorApp_live hinv hmpzB hTcSt hEnv hPow he fun r hr _ =>
      hQ r H m (borrowStepH_refl S H) hmOrig hr)

/-- **WHNF 3/18 (`lk_tc_is_quot_name`, 100% verbatim on `SfStrictTcInvH`):** `0` `Γrem`! -/
theorem sfStrict_isQuotName_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k nm nmN m}
    {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hnm : LiveNameIn H nm nmN)
    (hQ : ∀ r, (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False) :=
  (sfFullCompiledTcEnv_algNatRec Ψ).2.2.2.2.2.2 _ _ _ _
    (lkAlg_isQuotName_live hm.to_liveHeapInv hnm fun r h1 h2 h3 => hQ r h1.mp h2.mp h3.mp)

/-- **WHNF 4/18 (`lk_expr_to_nat_val`, 100% verbatim on `SfStrictTcInvH`):** `0` `Γrem`! -/
theorem sfStrict_exprToNatVal_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k e eE m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ val, (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
      (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
      ∀ e', TrExprS env lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False) := by
  apply (sfFullCompiledTcEnv_algNatRec Ψ).2.1
  refine ⟨cfg.base.rt, H, eE, hm.to_liveHeapInv, he, fun val hval => hQ val fun hne => ?_⟩
  obtain ⟨n, hnat, hreach, hcase⟩ := hval hne
  refine ⟨n, hnat, hreach, fun e' htr => ?_⟩
  rcases hcase with rfl | ⟨rfl, rfl⟩
  · cases htr; rfl
  · cases htr with
    | const hl => simp [lkLevelsToVLevels] at hl; subst hl; rfl

/-! ## 2. `14/14` `SfZeroAlgWhnfRemExt` Discharges on `SfStrictTcInvH` (`0` `Γrem`!) -/

/-- **WHNF 5/18 (`lk_name_is_nat_op`, 100% verbatim on `SfStrictTcInvH`):** all `16` `Nat.*`
opcodes discharged directly in `sfFullCompiledTcEnv Ψ` (`0` extra hyps, `0` `Γrem`!)! -/
theorem sfStrict_nameIsNatOp_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k fnm nm m}
    {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hnm : LiveNameIn H fnm nm)
    (hQ : ∀ op, (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch op nm) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch op nm) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) :
    sfFullCompiledTcEnv Ψ "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv
  have hQ0 : Q (0#32, ()) m :=
    hQ 0#32 (fun h => by cases h)
      (fun h => by rcases h with h | h | h | h | h | h | h | h | h | h <;> cases h)
      (fun h => by cases h) (fun h => by rcases h with h | h <;> cases h) (fun h => by cases h)
  apply sfAssemblyCore_lift_full (sfAssemblyCore_extraCompiledSpecs Ψ).has_nameIsNatOp
  dsimp only [lkNameIsNatOpSpec]
  cases nm with
  | anonymous => rw [hnm, ite_eq_left (by decide)]; exact hQ0
  | num _ _ =>
    rcases hnm with ⟨_, _, hc, _, _⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    exact liveCtor_objTag hinv hc (by decide)
      (by dsimp only; rw [ite_eq_left (by decide)]; exact hQ0)
  | str pre bs =>
    rcases hnm with ⟨pp, sp, hc, hpre, hs⟩
    rw [ite_eq_right (by rw [isTaggedScalar_false_and1 hc.2.1]; decide)]
    refine liveCtor_objTag hinv hc (by decide) (by
      dsimp only; rw [ite_eq_right (by decide)]
      refine liveCtor_ctorGet hinv hc (i := 0) (v := pp) (by simp) (by decide) rfl ?_
      refine lkAlg_liveName_isStr1 hinv hpre (by decide) fun isN hN => ?_; dsimp only
      by_cases h0 : isN = 0#32
      · rw [ite_eq_left h0]; exact hQ0
      · rw [ite_eq_right h0]
        obtain ⟨pbs, rfl, hpm⟩ := hN h0
        have hpNat : pbs = "Nat".toUTF8.toList := lkBytesMatchU64Le_nat hpm
        refine liveCtor_ctorGet hinv hc (i := 1) (v := sp) (by simp) (by decide) rfl ?_; dsimp only
        have hPost : ∀ l w0 w1 c, (l, w0, w1, c) ∈ lkNatOpTable →
            l.toNat + 1 < 2 ^ 64 ∧
            (lkBytesMatchU64Le bs l.toNat w0 w1 →
              (c = 1#32 → LkName.str (.str .anonymous pbs) bs = lkStrName2 "Nat" "succ") ∧
              (c = 2#32 ∨ c = 3#32 ∨ c = 4#32 ∨ c = 5#32 ∨ c = 6#32 ∨ c = 7#32 ∨
               c = 11#32 ∨ c = 12#32 ∨ c = 13#32 ∨ c = 15#32 →
                LkNatBinOpMatch c (LkName.str (.str .anonymous pbs) bs)) ∧
              (c = 8#32 → LkName.str (.str .anonymous pbs) bs = lkStrName2 "Nat" "pow") ∧
              (c = 9#32 ∨ c = 10#32 →
                LkNatPredMatch c (LkName.str (.str .anonymous pbs) bs)) ∧
              (c = 14#32 →
                LkName.str (.str .anonymous pbs) bs = lkStrName2 "Nat" "shiftLeft")) := by
          intro l w0 w1 c hmE
          have mk : ∀ (s : String), s.toUTF8.toList.length = l.toNat →
              ((List.range l.toNat).all fun i =>
                (s.toUTF8.toList.getD i 0).toBitVec.setWidth 32 ==
                  lkU64LeWant (BitVec.ofNat 64 i) w0 w1) = true →
              lkBytesMatchU64Le bs l.toNat w0 w1 →
              LkName.str (.str .anonymous pbs) bs = lkStrName2 "Nat" s := fun s hL hC hM => by
            rw [hpNat, lkBytesMatch_str_w hM hL hC]; rfl
          have hne : ∀ {A p : Prop}, ¬ A → A → p := fun hF h => (hF h).elim
          simp [lkNatOpTable] at hmE
          rcases hmE with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
            ⟨rfl, rfl, rfl, rfl⟩
          · refine ⟨by decide, fun hM => ⟨fun _ => mk "succ"
              (by rw [byteArray_toList_eq_data_toList]; decide)
              (by rw [byteArray_toList_eq_data_toList]; decide) hM,
              hne (by decide), hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ => Or.inl ⟨rfl, mk "add"
              (by rw [byteArray_toList_eq_data_toList]; decide)
              (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩,
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ => Or.inr (Or.inl ⟨rfl, mk "sub"
              (by rw [byteArray_toList_eq_data_toList]; decide)
              (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inl ⟨rfl, mk "mul"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩)),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mk "div"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mk "mod"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩)))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mk "gcd"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩))))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), hne (by decide), fun _ => mk "pow"
              (by rw [byteArray_toList_eq_data_toList]; decide)
              (by rw [byteArray_toList_eq_data_toList]; decide) hM,
              hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), hne (by decide), hne (by decide),
              fun _ => Or.inl ⟨rfl, mk "beq"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩, hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), hne (by decide), hne (by decide),
              fun _ => Or.inr ⟨rfl, mk "ble"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩, hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mk "land"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩)))))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mk "lor"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩))))))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, mk "xor"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩)))))))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), hne (by decide), hne (by decide),
              hne (by decide), fun _ => mk "shiftLeft"
                (by rw [byteArray_toList_eq_data_toList]; decide)
                (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩⟩
          · refine ⟨by decide, fun hM => ⟨hne (by decide), fun _ =>
              Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,
                mk "shiftRight"
                  (by rw [byteArray_toList_eq_data_toList]; decide)
                  (by rw [byteArray_toList_eq_data_toList]; decide) hM⟩)))))))),
              hne (by decide), hne (by decide), hne (by decide)⟩⟩
          · refine ⟨by decide, fun _ =>
              ⟨hne (by decide), hne (by decide), hne (by decide), hne (by decide),
               hne (by decide)⟩⟩
        suffices ∀ tbl : List (BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32),
            (∀ x ∈ tbl, x ∈ lkNatOpTable) → lkStrMatchChain sp tbl Q m from
          this lkNatOpTable (fun _ h => h)
        intro tbl; induction tbl with
        | nil => intro _; exact hQ0
        | cons hd tl ih =>
          rcases hd with ⟨l, w0, w1, c⟩; intro hsub
          have hhd := hPost l w0 w1 c (hsub _ (List.mem_cons_self ..))
          dsimp only [lkStrMatchChain]
          refine lkAlg_liveStr_eqU64Le hinv hs hhd.1 fun r hr => ?_; dsimp only
          by_cases hr0 : r ≠ 0#32
          · rw [ite_eq_left hr0]
            obtain ⟨h1, h2, h3, h4, h5⟩ := hhd.2 (hr hr0)
            exact hQ c h1 h2 h3 h4 h5
          · rw [ite_eq_right hr0]
            exact ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))

/-- **WHNF 6/18a (`lk_reduce_nat_binop`, Inclusive `SfStrictTcInvHLe`, `0` limb-bound hyps!):**
all `14` binary `Nat.*` ops directly in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_reduceNatBinop_ok_le {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k op v1 v2 n1 n2 m}
    {Q : Post t1}
    (hm : SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hQ : ∀ res H' m', SfStrictTcInvHLe cfg Ψ H' Fr Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (res, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  have hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem := let ⟨_, _, ⟨hFr, _⟩, _⟩ := hm; hFr
  exact sfZeroAlg_reduceNatBinop_ok_le hFr hm.to_assemblyCoreLe hv1 hv2
    fun res H' m' hm' hOv hres =>
      hQ res H' m' (SfStrictTcInvHLe.of_assemblyCoreLe hFr hm') hOv hres

/-- **WHNF 6/18b (`lk_reduce_nat_binop`, Strict `SfStrictTcInvH`, sharp `lkNatBinOpStrictOk`):**
all `14` binary `Nat.*` ops directly in `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_reduceNatBinop_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k op v1 v2 n1 n2 m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hv1 : LiveNatIn H v1 n1) (hv2 : LiveNatIn H v2 n2)
    (hStrict : lkNatBinOpStrictOk op n1 n2)
    (hQ : ∀ res H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (res, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_reduceNatBinop_ok hFr hm.to_assemblyCore hv1 hv2 hStrict
    fun res H' m' hm' hOv hres =>
      hQ res H' m' (SfStrictTcInvH.of_assemblyCore hFr hm') hOv hres

/-- **WHNF 7/18a (`lk_nat_succ`, Inclusive `SfStrictTcInvHLe`, `0` limb-bound hyps, UNCONDITIONAL
`0`-`LkAllStuck` `BorrowStepH` & `FreshOwnedH`!):** real compiled `lk_nat_succ` in
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_natSucc_ok_le {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k v0 n m}
    {Q : Post t1}
    (hm : SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hv0 : LiveNatIn H v0 n)
    (hQ : ∀ v1 H' m', BorrowStepH S H H' → SfStrictTcInvHLe cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_nat_succ" t3 t1 (cfg.base.rt, cfg.base.pool, v0, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hLe, hmTZ, hRepack⟩ := sfStrictBodyAtLe_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply (sfFullCompiledTcEnv_algNatRec Ψ).1
  refine lkAlg_natSucc_twoZoneExt hLe.2.2.2.2.1 hv0 hmTZ fun v1 H' m' hStep _ hm' => ?_
  obtain ⟨hle, hLe', _⟩ := lkAlgHeapInvLe_of_freshMpzStep hLe hStep
  obtain ⟨hb', hPres⟩ := hRepack (if v1 = 0#64 then R else rcAdd1 R v1) H' m' hle.to_on
    (rcAdd1_ite_eq_w R_loc cfg.R_env R v1 ▸ hLe') hm'
  have hmInv' : SfStrictTcInvHLe cfg Ψ H' Fr Δ lps k m' :=
    ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
  rcases hStep.1 with hHeq | ⟨hp0, hpNs, eo, hfresh, hHeq, hhdr, hchNil, _, _⟩
  · subst H'
    refine hQ v1 H m' (borrowStepH_refl S H) hmInv' fun hv1 => ?_
    obtain ⟨hNat1, hNoneOrSc⟩ := hStep.2 hv1
    have hsc : isTaggedScalar v1 = true := by
      rcases hNoneOrSc with hnone | hsc
      · rcases hNat1 with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
        · exact lkBox_isTaggedScalar_f _
        · rw [hnone] at ho; cases ho
        · cases hp'
      · exact hsc
    exact ⟨freshOwnedH_of_scalar (Or.inr hsc), hNat1⟩
  · subst hHeq
    obtain ⟨hBor, hFr⟩ := freshOwnedH_of_leaf_alloc (S := S) hLe.1 hLe.2.1 hfp hp0 hpNs hfresh
      (by rw [hhdr]; rfl) (fun c hc => by rw [hchNil] at hc; cases hc)
    exact hQ v1 (H.insert v1 eo) m' hBor hmInv' fun hv1 => ⟨hFr, (hStep.2 hv1).1⟩

/-- **WHNF 7/18b (`lk_nat_succ`, Strict `SfStrictTcInvH`, UNCONDITIONAL `0`-`LkAllStuck`
`BorrowStepH` & `FreshOwnedH`!):** sharp `limbLenNat (n + 1) ≠ lkMaxMpzLimbs`, `0` `Γrem`! -/
theorem sfStrict_natSucc_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k v0 n m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (hv0 : LiveNatIn H v0 n) (hLim : limbLenNat (n + 1) ≠ lkMaxMpzLimbs)
    (hQ : ∀ v1 H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_nat_succ" t3 t1 (cfg.base.rt, cfg.base.pool, v0, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  have hAlg0 : LkAlgHeapInv cfg.base.M H (fun p => R_loc p + rcFull cfg.R_env R p) := hSt
  apply (sfFullCompiledTcEnv_algNatRec Ψ).1
  refine lkAlg_natSucc_twoZoneExt hAlg0.to_le.2.2.2.2.1 hv0 hmTZ fun v1 H' m' hStep _ hm' => ?_
  obtain ⟨hle, _, hStFn⟩ := lkAlgHeapInv_of_freshMpzStep hAlg0 hStep
  have hSt' := hStFn hLim
  obtain ⟨hb', hPres⟩ := hRepack (if v1 = 0#64 then R else rcAdd1 R v1) H' m' hle.to_on
    (rcAdd1_ite_eq_w R_loc cfg.R_env R v1 ▸ hSt') hm'
  have hmInv' : SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' :=
    ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
  rcases hStep.1 with hHeq | ⟨hp0, hpNs, eo, hfresh, hHeq, hhdr, hchNil, _, _⟩
  · subst H'
    refine hQ v1 H m' (borrowStepH_refl S H) hmInv' fun hv1 => ?_
    obtain ⟨hNat1, hNoneOrSc⟩ := hStep.2 hv1
    have hsc : isTaggedScalar v1 = true := by
      rcases hNoneOrSc with hnone | hsc
      · rcases hNat1 with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
        · exact lkBox_isTaggedScalar_f _
        · rw [hnone] at ho; cases ho
        · cases hp'
      · exact hsc
    exact ⟨freshOwnedH_of_scalar (Or.inr hsc), hNat1⟩
  · subst hHeq
    obtain ⟨hBor, hFr⟩ := freshOwnedH_of_leaf_alloc (S := S) hSt.1 hSt.2.1 hfp hp0 hpNs hfresh
      (by rw [hhdr]; rfl) (fun c hc => by rw [hchNil] at hc; cases hc)
    exact hQ v1 (H.insert v1 eo) m' hBor hmInv' fun hv1 => ⟨hFr, (hStep.2 hv1).1⟩

/-- **WHNF 8/18a (`lk_lit_mk_nat`, exact-RC owned):** directly on `SfStrictTcInvHAt (rcAdd1 R val)`
inside `sfFullCompiledTcEnv Ψ` (`0` `LkAllStuck`, `0` `Γrem`!)! -/
theorem sfStrict_litMkNat_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k val n m}
    {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R val) Fr Δ lps k m) (hv : LiveNatIn H val n)
    (hQ : ∀ lit H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if lit = 0#64 then R else rcAdd1 R lit) Fr Δ lps k m' →
      (lit ≠ 0#64 → H ⊆_heap H' ∧ H lit = none ∧ LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lit_mk_nat" t2 t1 (cfg.base.rt, val, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfStrictBodyAt_unpack_base_w (R_base := R) hb (fun p => by unfold rcAdd1; omega)
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hAlg0 : LkAlgHeapInv cfg.base.M H (rcAdd1 R_tot val) :=
    rcAdd1_eq_w R_loc cfg.R_env R val ▸ hSt
  have hsubR : ∀ p, sfRcReach cfg H R p → HeapReach H (rcSupp R_tot) p :=
    heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine lkAlg_litMkNat_step_le hExtFr hAlg0.to_le hv hmTZ fun lit H' m' hres => ?_
  rcases hres with ⟨rfl, hleTot, _, hSt', hm'⟩ | ⟨hl0, hle, hnone, _, hSt', hLit', hm'⟩
  · have hSt1 := hSt' hAlg0.2.2.2.2.1
    obtain ⟨hb', hPres⟩ := hRepack R H' m' hleTot hSt1 hm'
    exact hQ 0#64 H' m' (hleTot.anti hsubR)
      (by rw [ite_eq_left rfl]; exact ⟨hb', headPin_pres_w hp hPres⟩) fun h => absurd rfl h
  · have hSt1 := hSt' hAlg0.2.2.2.2.1
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R lit) H' m' hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R lit ▸ hSt1) hm'
    exact hQ lit H' m' hle.to_on (by rw [ite_eq_right hl0]; exact ⟨hb', headPin_pres_w hp hPres⟩)
      fun _ => ⟨hle, hnone, hLit'⟩

/-- **WHNF 8/18b (`lk_lit_mk_nat`, `LkAllStuck`):** literal `ConsumingStep1H` on `SfStrictTcInvH`
(`0` `Γrem`!)! -/
theorem sfStrict_litMkNat_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k val n m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hv : LiveNatIn H val n)
    (hQ : ∀ lit H' m', ConsumingStep1H S H H' val lit → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (lit ≠ 0#64 → LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lit_mk_nat" t2 t1 (cfg.base.rt, val, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hValLive : LkLiveObjAtH H val := by
    rcases hv with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
    · exact Or.inr (Or.inl (lkBox_isTaggedScalar_f _))
    · exact Or.inr (Or.inr ⟨o, ho⟩)
    · cases hp'
  have hSt1 : LkAlgRcState cfg.base.M H (rcAdd1 R_tot val) :=
    lkAlgRcState_addRoot_stuck_w hSt hStuck hValLive
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine ⟨regs, live, rm, Rm, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h16le, hcapAc, hnone, hm1⟩ => ?_⟩
  · refine lkDecExt_allStuck_noop_w hExtFr hSt.1 hStuck hValLive
      (hKeep regs m1 (sameRegionsGeom_refl regs) hm1) fun m2 hm2 => ?_
    obtain ⟨hb', hPres⟩ := hRepack R H m2 (LkHeapLeOn.refl _ H) hSt hm2
    exact hQ 0#64 H m2 ((consumingStep_of_allStuck_oom hStuck hfp).1 val)
      ⟨fvSt, R, hb', headPin_pres_w hp hPres⟩ fun h => absurd rfl h
  · let eo : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap1, pay := .ctor [val] [] }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_w (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp, by simp; omega, hcapLe⟩
    have hm1' : (MultiHeapInv cfg.base.rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
      dsimp only [eo]; rw [ctor1_0_atPtr_w]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have heoCs : LkObjCsSzWf eo := lkObjCsSzWf_ctor_cap_w rfl rfl (by decide) h16le
    obtain ⟨hle, hSt'⟩ := lkAlg_steal1_insert_w hSt1 hHnone hp0 hpNs
      rfl rfl (fun _ _ _ _ _ h => by cases h)
      (Or.inl (by dsimp only [eo, lkMkCtorHdr]; decide)) heoCs
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R p) (H.insert p eo) m1 hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R p ▸ hSt') hmIns
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 0 [val] [] :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
        by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hStep := consumingStep_of_allStuck_freshCtor (S := S) (r := p) (eo := eo)
      hSt.1 hSt.2.1 hStuck hfp hp0 hpNs hHnone rfl
      (fun _ hc => by simp [eo, LkObjPayload.children] at hc; subst hc; exact hValLive)
    exact hQ p (H.insert p eo) m1 (hStep.2.2.1 val) ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
      fun _ => ⟨val, hCtor, liveNatIn_mono hle hv⟩

/-- **WHNF 9/18a (`lk_expr_mk_lit`, exact-RC owned, BOTH `.natVal` & `.strVal`!):** directly on
`SfStrictTcInvHAt (rcAdd1 R lit)` inside `sfFullCompiledTcEnv Ψ` (`0` `LkAllStuck`, `0` `Γrem`!)! -/
theorem sfStrict_exprMkLit_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k lit l m}
    {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R lit) Fr Δ lps k m) (hl : LiveLitIn H lit l)
    (hQ : ∀ e H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if e = 0#64 then R else rcAdd1 R e) Fr Δ lps k m' →
      (e ≠ 0#64 → H ⊆_heap H' ∧ H e = none ∧ LiveExprIn H' e (.lit l)) → Q (e, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_lit" t2 t1 (cfg.base.rt, lit, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfStrictBodyAt_unpack_base_w (R_base := R) hb (fun p => by unfold rcAdd1; omega)
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hAlg0 : LkAlgHeapInv cfg.base.M H (rcAdd1 R_tot lit) :=
    rcAdd1_eq_w R_loc cfg.R_env R lit ▸ hSt
  have hsubR : ∀ p, sfRcReach cfg H R p → HeapReach H (rcSupp R_tot) p :=
    heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine lkAlg_exprMkLit_all_step_w hExtFr hAlg0 hl hmTZ fun e H' m' hres => ?_
  rcases hres with ⟨rfl, hleTot, hSt', hm'⟩ | ⟨he0, hle, hnone, hSt', hE', hm'⟩
  · obtain ⟨hb', hPres⟩ := hRepack R H' m' hleTot hSt' hm'
    exact hQ 0#64 H' m' (hleTot.anti hsubR)
      (by rw [ite_eq_left rfl]; exact ⟨hb', headPin_pres_w hp hPres⟩) fun h => absurd rfl h
  · obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R e) H' m' hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R e ▸ hSt') hm'
    exact hQ e H' m' hle.to_on (by rw [ite_eq_right he0]; exact ⟨hb', headPin_pres_w hp hPres⟩)
      fun _ => ⟨hle, hnone, hE'⟩

/-- **WHNF 9/18b (`lk_expr_mk_lit`, `LkAllStuck`, BOTH `.natVal` & `.strVal`!):** literal
`ConsumingStep1H` directly on `SfStrictTcInvH` (`0` `Γrem`!)! -/
theorem sfStrict_exprMkLit_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k lit l m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hl : LiveLitIn H lit l)
    (hQ : ∀ e H' m', ConsumingStep1H S H H' lit e → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (e ≠ 0#64 → LiveExprIn H' e (.lit l)) → Q (e, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_lit" t2 t1 (cfg.base.rt, lit, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hLitLive : LkLiveObjAtH H lit := by
    cases l with
    | natVal _ | strVal _ =>
      rcases hl with ⟨_, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp', _⟩⟩, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp'
  have hSt1 : LkAlgRcState cfg.base.M H (rcAdd1 R_tot lit) :=
    lkAlgRcState_addRoot_stuck_w hSt hStuck hLitLive
  have hLAt := lkTwoZoneExt_liveLit_to_hashAt hmTZ hSt.2.2.1.1 hl
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine ⟨l.hash, regs, live, rm, Rm, hLAt, hmU, fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h24le, hcapAc, hnone, hm1⟩ => ?_⟩
  · refine lkDecExt_allStuck_noop_w hExtFr hSt.1 hStuck hLitLive
      (hKeep regs m1 (sameRegionsGeom_refl regs) hm1) fun m2 hm2 => ?_
    obtain ⟨hb', hPres⟩ := hRepack R H m2 (LkHeapLeOn.refl _ H) hSt hm2
    exact hQ 0#64 H m2 ((consumingStep_of_allStuck_oom hStuck hfp).1 lit)
      ⟨fvSt, R, hb', headPin_pres_w hp hPres⟩ fun h => absurd rfl h
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 9 1 8, cap := cap1
        pay := .ctor [lit] (scalarToBytes i64 (LkExpr.lit l).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_w (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv cfg.base.rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
      dsimp only [eo]; rw [ctor1_8_atPtr_w, ← lkExprLitData_eq_data l]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have heoCs : LkObjCsSzWf eo :=
      lkObjCsSzWf_ctor_cap_w rfl (by rw [scalarToBytes_length]; rfl) (by decide) h24le
    obtain ⟨hle, hSt'⟩ := lkAlg_steal1_insert_w hSt1 hHnone hp0 hpNs
      rfl rfl (fun _ _ _ _ _ h => by cases h)
      (Or.inr (by dsimp only [eo, lkMkCtorHdr]; decide)) heoCs
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R p) (H.insert p eo) m1 hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R p ▸ hSt') hmIns
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 9 [lit]
        (scalarToBytes i64 (LkExpr.lit l).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
        by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hStep := consumingStep_of_allStuck_freshCtor (S := S) (r := p) (eo := eo)
      hSt.1 hSt.2.1 hStuck hfp hp0 hpNs hHnone rfl
      (fun _ hc => by simp [eo, LkObjPayload.children] at hc; subst hc; exact hLitLive)
    exact hQ p (H.insert p eo) m1 (hStep.2.2.1 lit) ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
      fun _ => ⟨lit, hCtor, liveLitIn_mono hle hl⟩

/-- **WHNF 10/18 (`lk_nat_lit_to_ctor`):** real compiled `lk_nat_lit_to_ctor` directly on
`SfStrictTcInvH` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with 19-rule `IsDefEqCastB`! -/
theorem sfStrict_natLitToCtor_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k e eE m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_nat_lit_to_ctor" t3 t1 (cfg.base.rt, cfg.base.pool, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_natLitToCtor_ok hFr hm.to_assemblyCore he fun r H' m' hm' hr =>
    hQ r H' m' (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **WHNF 11/18a (`lk_expr_mk_const`, exact-RC owned):** directly on
`SfStrictTcInvHAt (rcAdd1 (rcAdd1 R lvls) nm)` inside `sfFullCompiledTcEnv Ψ` (`0` `LkAllStuck`,
`0` `Γrem`!)! -/
theorem sfStrict_exprMkConst_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k nm nmN lvls us m}
    {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 (rcAdd1 R lvls) nm) Fr Δ lps k m)
    (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H lvls us) (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_const" t3 t1 (cfg.base.rt, nm, lvls, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfStrictBodyAt_unpack_base_w (R_base := R) hb (fun p => by unfold rcAdd1; omega)
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hIn : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 (rcAdd1 R lvls) nm) q) =
      rcAdd1 (rcAdd1 R_tot lvls) nm := by
    funext q; simp only [R_tot, rcFull, rcAdd1]; omega
  have hsubR : ∀ p, sfRcReach cfg H R p → HeapReach H (rcSupp R_tot) p :=
    heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine lkAlg_exprMkConst_step_w hExtFr (hIn ▸ hSt) hnm hus hdb hmTZ fun r H' m' hres => ?_
  rcases hres with ⟨rfl, hleTot, hSt', hm'⟩ | ⟨hr0, hle, hnone, hSt', hE', hm'⟩
  · obtain ⟨hb', hPres⟩ := hRepack R H' m' hleTot hSt' hm'
    exact hQ 0#64 H' m' (hleTot.anti hsubR)
      (by rw [ite_eq_left rfl]; exact ⟨hb', headPin_pres_w hp hPres⟩) fun h => absurd rfl h
  · obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R r) H' m' hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R r ▸ hSt') hm'
    exact hQ r H' m' hle.to_on (by rw [ite_eq_right hr0]; exact ⟨hb', headPin_pres_w hp hPres⟩)
      fun _ => ⟨hle, hnone, hE'⟩

/-- **WHNF 11/18b (`lk_expr_mk_const`, `LkAllStuck`):** literal `Consuming2To1H` directly on
`SfStrictTcInvH` (`0` `Γrem`!)! -/
theorem sfStrict_exprMkConst_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k nm nmN lvls us m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hnm : LiveNameIn H nm nmN) (hus : LiveLevelsIn H lvls us)
    (hdb : ∀ u ∈ us, u.DepthBounded)
    (hQ : ∀ r H' m', Consuming2To1H S H H' nm lvls r → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_const" t3 t1 (cfg.base.rt, nm, lvls, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hNmLive : LkLiveObjAtH H nm := by
    cases nmN with
    | anonymous => rw [hnm]; exact Or.inr (Or.inl (by decide))
    | str _ _ | num _ _ =>
      rcases hnm with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp', _⟩⟩, _, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp'
  have hUsLive : LkLiveObjAtH H lvls := by
    cases us with
    | nil => rw [hus]; exact Or.inr (Or.inl (by decide))
    | cons _ _ =>
      rcases hus with ⟨_, _, ⟨_, _, ⟨o, ho, _⟩ | ⟨_, hp', _⟩⟩, _, _⟩
      · exact Or.inr (Or.inr ⟨o, ho⟩)
      · cases hp'
  have hSt2 : LkAlgRcState cfg.base.M H (rcAdd1 (rcAdd1 R_tot lvls) nm) :=
    lkAlgRcState_addRoot_stuck_w (lkAlgRcState_addRoot_stuck_w hSt hStuck hUsLive)
      hStuck hNmLive
  have hNAt := lkTwoZoneExt_liveName_to_hashAt hmTZ hnm
  have hUAt := lkTwoZoneExt_liveLevelList_to_memAt hmTZ hSt.2.2.2.2.2.1 hus
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine ⟨nmN.hash, us.map LkLevel.data, regs, live, rm, Rm, hNAt, hUAt, hmU,
    fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · refine lkDecExt_allStuck_noop_w hExtFr hSt.1 hStuck hNmLive
      (hKeep regs m1 (sameRegionsGeom_refl regs) hm1) fun m2 hm2 => ?_
    refine lkDecExt_allStuck_noop_w hExtFr hSt.1 hStuck hUsLive hm2 fun m3 hm3 => ?_
    obtain ⟨hb', hPres⟩ := hRepack R H m3 (LkHeapLeOn.refl _ H) hSt hm3
    exact hQ 0#64 H m3 ((consumingStep_of_allStuck_oom hStuck hfp).2.1 nm lvls)
      ⟨fvSt, R, hb', headPin_pres_w hp hPres⟩ fun h => absurd rfl h
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 4 2 8, cap := cap1
        pay := .ctor [nm, lvls] (scalarToBytes i64 (LkExpr.const nmN us).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_w (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv cfg.base.rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
      dsimp only [eo]; rw [ctor2_8_atPtr_w, ← lkExprConstData_eq_data nmN us]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have heoCs : LkObjCsSzWf eo :=
      lkObjCsSzWf_ctor_cap_w rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le
    have hchL : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc => by
      simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
    have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact lkLiveObjAtH_mono_on hle trivial (hchL c hc)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hSt.2.1 q o hq c hc)
    have hExprP : ∀ e, LiveExprIn (H.insert p eo) p e →
        lkMDataDepth e ≤ cfg.base.M ∧ LkExprEmptyMData e := fun e he => by
      have hBad : ∀ {t : Nat} {os sc},
          LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc → t ≠ 4 → False :=
        fun hc ht4 => by
          rcases hc with ⟨_, _, ⟨o', ho', ht', _, _⟩ | ⟨_, hp', _⟩⟩
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
            exact ht4 (by dsimp only [eo, lkMkCtorHdr] at ht'; exact ht'.symm)
          · cases hp'
      cases e with
      | const _ _ => exact ⟨Nat.zero_le _, trivial⟩
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩; exact False.elim (hBad hc (by decide))
      | app _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBad hc (by decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBad hc (by decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBad hc (by decide))
    have htc' : LkHeapTcWf cfg.base.M (H.insert p eo) :=
      lkHeapTcWf_of_fresh_insert hSt.2.2.1 hHnone hp0 hpNs (fun _ _ _ _ _ h => by cases h) hchL
        hExprP
    have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.insert p eo) := fun q o a s d ls c hq hp => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        cases hp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.1 q o a s d ls c hq hp
    have hmpzB' : LkHeapMpzBoundWf (H.insert p eo) := fun q o a s d ls c hq hp => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        cases hp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact hSt.2.2.2.2.1 q o a s d ls c hq hp
    have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact heoCs
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.2.2.1 q o hq
    obtain ⟨addrs, hacc⟩ := hSt2.2.2.2.2.2.2.1
    have hswap : rcAdd1 (rcAdd1 R_tot lvls) nm = rcAdd1 (rcAdd1 R_tot nm) lvls := by
      funext q; unfold rcAdd1; omega
    have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal2 (hswap ▸ hacc) hSt.2.1 hSt.2.2.2.2.2.2.2 hp0 hpNs hHnone
        rfl rfl
        (lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hNmLive)
        (lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hUsLive)⟩
    have hRlive' : ∀ q, rcSupp (rcAdd1 R_tot p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hSt.2.2.2.2.2.2.2 q hq)
    have hSt' : LkAlgRcState cfg.base.M (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R p) (H.insert p eo) m1 hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R p ▸ hSt') hmIns
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 4 [nm, lvls]
        (scalarToBytes i64 (LkExpr.const nmN us).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
        by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hStep := consumingStep_of_allStuck_freshCtor (S := S) (r := p) (eo := eo)
      hSt.1 hSt.2.1 hStuck hfp hp0 hpNs hHnone rfl hchL
    exact hQ p (H.insert p eo) m1 (hStep.2.2.2.1 nm lvls) ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
      fun _ => ⟨nm, lvls, hCtor, liveNameIn_mono hle hnm, liveLevelsIn_mono hle hus, hdb⟩

/-- **WHNF 12/18a (`lk_expr_mk_app`, exact-RC owned):** directly on
`SfStrictTcInvHAt (rcAdd1 (rcAdd1 R a) f)` inside `sfFullCompiledTcEnv Ψ` (`0` `LkAllStuck`,
`0` `Γrem`!)! -/
theorem sfStrict_exprMkApp_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k f a fE aE m}
    {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 (rcAdd1 R a) f) Fr Δ lps k m)
    (hf : LiveExprIn H f fE) (ha : LiveExprIn H a aE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_app" t3 t1 (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
    sfStrictBodyAt_unpack_base_w (R_base := R) hb (fun p => by unfold rcAdd1; omega)
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hIn : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 (rcAdd1 R a) f) q) =
      rcAdd1 (rcAdd1 R_tot a) f := by
    funext q; simp only [R_tot, rcFull, rcAdd1]; omega
  have hsubR : ∀ p, sfRcReach cfg H R p → HeapReach H (rcSupp R_tot) p :=
    heapReach_mono_root fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot]; omega
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine lkAlg_exprMkApp_step hExtFr (hIn ▸ hSt) hf ha hmTZ fun r H' m' hres => ?_
  rcases hres with ⟨rfl, hleTot, hSt', hm'⟩ | ⟨hr0, hle, hnone, hSt', hE', hm'⟩
  · obtain ⟨hb', hPres⟩ := hRepack R H' m' hleTot hSt' hm'
    exact hQ 0#64 H' m' (hleTot.anti hsubR)
      (by rw [ite_eq_left rfl]; exact ⟨hb', headPin_pres_w hp hPres⟩) fun h => absurd rfl h
  · obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R r) H' m' hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R r ▸ hSt') hm'
    exact hQ r H' m' hle.to_on (by rw [ite_eq_right hr0]; exact ⟨hb', headPin_pres_w hp hPres⟩)
      fun _ => ⟨hle, hnone, hE'⟩

/-- **WHNF 12/18b (`lk_expr_mk_app`, `LkAllStuck`):** BOTH `Consuming2To1H` AND `ConsumingStepListH`
directly on `SfStrictTcInvH` (`0` `Γrem`!)! -/
theorem sfStrict_exprMkApp_stuck_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k f a fE aE m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hStuck : LkAllStuck H)
    (hfp : LiveFootprint H S) (hf : LiveExprIn H f fE) (ha : LiveExprIn H a aE)
    (hQ : ∀ r H' m', Consuming2To1H S H H' f a r → ConsumingStepListH S H H' [f, a] r →
      SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_app" t3 t1 (cfg.base.rt, f, a, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨fvSt, R, hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
  have hfLive := liveExprIn_liveObjAtH hf
  have haLive := liveExprIn_liveObjAtH ha
  have hSt2 : LkAlgRcState cfg.base.M H (rcAdd1 (rcAdd1 R_tot a) f) :=
    lkAlgRcState_addRoot_stuck_w (lkAlgRcState_addRoot_stuck_w hSt hStuck haLive)
      hStuck hfLive
  have hinvL := lkTwoZoneExt_to_liveHeapInv hmTZ hSt.2.2.2.2.2.1
  obtain ⟨fHdr, Rf, hmF⟩ := lkLiveHeapInv_extract_expr_data hinvL hf
  obtain ⟨aHdr, Ra, hmA⟩ := lkLiveHeapInv_extract_expr_data hinvL ha
  obtain ⟨regs, live, rm, Rm, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmTZ
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine ⟨fHdr, aHdr, fE.data, aE.data, regs, live, rm, Rm, ⟨Rf, hmF⟩, ⟨Ra, hmA⟩, hmU,
    fun m1 _ hm1 => ?_,
    fun p m1 ⟨regs1, cap1, hgeom, hp0, hpAl, hpNs, h32le, hcapAc, hnone, hm1⟩ => ?_⟩
  · refine lkDecExt_allStuck_noop_w hExtFr hSt.1 hStuck hfLive
      (hKeep regs m1 (sameRegionsGeom_refl regs) hm1) fun m2 hm2 => ?_
    refine lkDecExt_allStuck_noop_w hExtFr hSt.1 hStuck haLive hm2 fun m3 hm3 => ?_
    obtain ⟨hb', hPres⟩ := hRepack R H m3 (LkHeapLeOn.refl _ H) hSt hm3
    have hO := consumingStep_of_allStuck_oom hStuck hfp
    exact hQ 0#64 H m3 (hO.2.1 f a) (hO.2.2 [f, a]) ⟨fvSt, R, hb', headPin_pres_w hp hPres⟩
      fun h => absurd rfl h
  · let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr 5 2 8, cap := cap1
        pay := .ctor [f, a] (scalarToBytes i64 (LkExpr.app fE aE).data) }
    have hcapLe : cap1 ≤ 2 ^ 64 := by rw [hcapAc]; exact allocCap_le_2p64_w (by decide)
    have hwfP : eo.pay.Wf eo.hdr cap1 := by
      dsimp only [eo, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
      exact ⟨by decide, by simp, by simp,
        by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe⟩
    have hm1' : (MultiHeapInv cfg.base.rt regs1 (live.insert p cap1) ⋆
        lkRtMetaMem cfg.base.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap1 ⋆ Rm) m1 := by
      dsimp only [eo]
      rw [ctor2_8_atPtr_w, ← UnivTcCicEnvWpFreshRc.lkExprMkAppData_eq_app_data fE aE]; fperm hm1
    obtain ⟨hHnone, hmIns⟩ := hIns p cap1 regs1 m1 eo.hdr eo.pay hgeom hp0 hpAl hpNs
      (by dsimp only [eo, lkMkCtorHdr]; decide) hnone hwfP rfl hm1'
    have hle := lkHeapLe_of_alloc (obj := eo) hHnone
    have heoCs : LkObjCsSzWf eo :=
      lkObjCsSzWf_ctor_cap_w rfl (by rw [scalarToBytes_length]; rfl) (by decide) h32le
    have hchL : ∀ c ∈ eo.pay.children, LkLiveObjAtH H c := fun c hc => by
      simp only [eo, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl <;> assumption
    have hwf' : LkHeapWf (H.insert p eo) := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
    have hnd' : LkHeapNoDanglingH (H.insert p eo) := fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact lkLiveObjAtH_mono_on hle trivial (hchL c hc)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hSt.2.1 q o hq c hc)
    have hExprP : ∀ e, LiveExprIn (H.insert p eo) p e →
        lkMDataDepth e ≤ cfg.base.M ∧ LkExprEmptyMData e := fun e he => by
      have hBad : ∀ {t : Nat} {os sc},
          LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t os sc → t ≠ 5 → False :=
        fun hc ht5 => by
          rcases hc with ⟨_, _, ⟨o', ho', ht', _, _⟩ | ⟨_, hp', _⟩⟩
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
            exact ht5 (by dsimp only [eo, lkMkCtorHdr] at ht'; exact ht'.symm)
          · cases hp'
      cases e with
      | app f' a' =>
        rcases he with ⟨fp, ap, hc, hf', ha'⟩
        rcases hc with ⟨_, _, ⟨o', ho', _, _, hpay⟩ | ⟨_, hp', _⟩⟩
        · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
          injection hpay with hchEq _
          injection hchEq with hfp htl; injection htl with hap _; subst hfp; subst hap
          have hfEq := liveExprIn_func hwf' hf' (liveExprIn_mono hle hf); subst hfEq
          have haEq := liveExprIn_func hwf' ha' (liveExprIn_mono hle ha); subst haEq
          exact ⟨Nat.zero_le _, ⟨(hSt.2.2.1.2.2 f f' hf).2, (hSt.2.2.1.2.2 a a' ha).2⟩⟩
        · cases hp'
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
        rcases he with ⟨_, hc, _⟩; exact False.elim (hBad hc (by decide))
      | const _ _ | mdata _ _ =>
        rcases he with ⟨_, _, hc, _⟩; exact False.elim (hBad hc (by decide))
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases he with ⟨_, _, _, hc, _⟩; exact False.elim (hBad hc (by decide))
      | letE _ _ _ _ _ =>
        rcases he with ⟨_, _, _, _, hc, _⟩; exact False.elim (hBad hc (by decide))
    have htc' : LkHeapTcWf cfg.base.M (H.insert p eo) :=
      lkHeapTcWf_of_fresh_insert hSt.2.2.1 hHnone hp0 hpNs (fun _ _ _ _ _ h => by cases h) hchL
        hExprP
    have hmpz' : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.insert p eo) := fun q o a0 s d ls c hq hp => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        cases hp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.1 q o a0 s d ls c hq hp
    have hmpzB' : LkHeapMpzBoundWf (H.insert p eo) := fun q o a0 s d ls c hq hp => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        cases hp
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact hSt.2.2.2.2.1 q o a0 s d ls c hq hp
    have hcs' : ∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        exact heoCs
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.2.2.1 q o hq
    obtain ⟨addrs, hacc⟩ := hSt2.2.2.2.2.2.2.1
    have hswap : rcAdd1 (rcAdd1 R_tot a) f = rcAdd1 (rcAdd1 R_tot f) a := by
      funext q; unfold rcAdd1; omega
    have hrc' : LkRcInv (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨p :: addrs, lkRcAcc_alloc_steal2 (hswap ▸ hacc) hSt.2.1 hSt.2.2.2.2.2.2.2 hp0 hpNs hHnone
        rfl rfl
        (lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hfLive)
        (lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs haLive)⟩
    have hRlive' : ∀ q, rcSupp (rcAdd1 R_tot p) q → LkLiveObjAtH (H.insert p eo) q := fun q hq => by
      by_cases hqp : q = p
      · subst hqp; exact Or.inr (Or.inr ⟨eo, by simp [LkHeapMap.insert]⟩)
      · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hSt.2.2.2.2.2.2.2 q hq)
    have hSt' : LkAlgRcState cfg.base.M (H.insert p eo) (rcAdd1 R_tot p) :=
      ⟨hwf', hnd', htc', hmpz', hmpzB', hcs', hrc', hRlive'⟩
    obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R p) (H.insert p eo) m1 hle.to_on
      (rcAdd1_eq_w R_loc cfg.R_env R p ▸ hSt') hmIns
    have hCtor : LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p 5 [f, a]
        (scalarToBytes i64 (LkExpr.app fE aE).data) :=
      ⟨hp0, hpNs, Or.inl ⟨eo, by simp [LkHeapMap.insert],
        by dsimp only [eo, lkMkCtorHdr]; decide, by dsimp only [eo, lkMkCtorHdr]; simp, rfl⟩⟩
    have hStep := consumingStep_of_allStuck_freshCtor (S := S) (r := p) (eo := eo)
      hSt.1 hSt.2.1 hStuck hfp hp0 hpNs hHnone rfl hchL
    exact hQ p (H.insert p eo) m1 (hStep.2.2.2.1 f a) (hStep.2.2.2.2 [f, a])
      ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
      fun _ => ⟨f, a, hCtor, liveExprIn_mono hle hf, liveExprIn_mono hle ha⟩

/-- **WHNF 13/18 (`lk_expr_mk_proj`):** directly on `SfStrictTcOwned [sn, idx, e]` (handles BOTH
small scalar AND big MPZ `idx`!) inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_exprMkProj_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k sn idx e snN idxN eE m}
    {Q : Post t1}
    (hm : SfStrictTcOwned cfg Ψ H Fr Δ lps k [sn, idx, e] m)
    (hsn : LiveNameIn H sn snN) (hidx : LiveNatIn H idx idxN) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_proj" t4 t1 (cfg.base.rt, sn, idx, e, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨hFr, hmC⟩ := hm.to_assemblyCoreOwned
  exact sfZeroAlg_exprMkProj_ok hFr hmC hsn hidx he fun r H' m' hm' hr =>
    hQ r H' m' (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **WHNF 14/18 (`lk_tc_mk_app_slice`):** directly on `SfStrictTcOwned [fnOwned]` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_tcMkAppSlice_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {FrBase : SfAssemblyFrame}
    {Δ lps k fnOwned args start count fnE ptrs m} {argEs : List LkExpr} {Q : Post t1}
    (hm : SfStrictTcOwned cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 args ptrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩
      Δ lps k [fnOwned] m)
    (hfn : LiveExprIn H fnOwned fnE) (hlen : ptrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi)))
    (hbound : start.toNat + count.toNat ≤ ptrs.length) (hfit : 8 * ptrs.length < 2 ^ 64)
    (hQ : ∀ r H' m',
      SfStrictTcInvH cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 args ptrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take count.toNat))) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_mk_app_slice" t5 t1 (cfg.base.rt, fnOwned, args, start, count, ())
      m Q (fun _ _ _ _ => False) := by
  obtain ⟨hFr, hmC⟩ := hm.to_assemblyCoreOwned
  exact sfZeroAlg_tcMkAppSlice_ok hFr hmC hfn hlen hargs hbound hfit fun r H' m' hm' hr =>
    hQ r H' m' (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **WHNF 15/18 (`lk_apply_rev_args`, exact-RC owned):** full loop induction directly on
`SfStrictTcInvHAt (rcAdd1 R fn)` + `array64 data revPtrs ⋆ FrBase.tcFr.mem` inside
`sfFullCompiledTcEnv Ψ` (`0` `LkAllStuck`, `0` `Γrem`, exact OOM-safe `lk_dec`!)! -/
theorem sfStrict_applyRevArgs_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R} {FrBase : SfAssemblyFrame}
    {Δ lps k fn fnE data revPtrs cnt m} {argEs : List LkExpr} {Q : Post t1}
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R fn)
      ⟨⟨FrBase.tcFr.allocs, array64 data revPtrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m)
    (hfn : LiveExprIn H fn fnE) (hrlen : revPtrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i])
    (hcnt : cnt.toNat ≤ argEs.length) (hcntLt : cnt.toNat < 2 ^ 61)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r)
        ⟨⟨FrBase.tcFr.allocs, array64 data revPtrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_apply_rev_args" t4 t1 (cfg.base.rt, fn, data, cnt, ()) m Q
      (fun _ _ _ _ => False) := by
  let Fr1 : SfAssemblyFrame :=
    ⟨⟨FrBase.tcFr.allocs, array64 data revPtrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine ⟨hcntLt, ?_⟩
  suffices ∀ (rem : Nat) (H0 : LkHeapMap) (cur : BitVec 64) (curE : LkExpr) (m0 : Mem 64),
      rem ≤ argEs.length →
      SfStrictTcInvHAt cfg Ψ fvSt H0 (rcAdd1 R cur) Fr1 Δ lps k m0 →
      LiveExprIn H0 cur curE →
      (∀ (i : Nat) (hi : i < argEs.length),
        LiveExprIn H0 (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
      (∀ r H' m', LkHeapLeOn (sfRcReach cfg H0 R) H0 H' →
        SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr1 Δ lps k m' →
        (r ≠ 0#64 → H0 ⊆_heap H' ∧
          LiveExprIn H' r (lkMkAppSpine curE (argEs.drop (argEs.length - rem)))) →
        Q (r, ()) m') →
      lkApplyRevArgsLiveLoop lkExprMkAppExtSpec cfg.base.rt data rem cur Q m0 by
    exact this cnt.toNat H fn fnE m hcnt hm hfn hargs hQ
  intro rem; induction rem with
  | zero =>
    intro H0 cur curE m0 _ hm0 hcur _ hQ0
    have hcur0 : cur ≠ 0#64 := (liveExpr_ptr_props hcur).1
    have hdrop : argEs.drop (argEs.length - 0) = [] := by simp
    rw [hdrop] at hQ0
    exact hQ0 cur H0 m0 (LkHeapLeOn.refl _ H0) (by rw [ite_eq_right hcur0]; exact hm0)
      fun _ => ⟨LkHeapLe.refl H0, hcur⟩
  | succ r ih =>
    intro H0 cur curE m0 hrle hm0 hcur hargs0 hQ0
    have hrLt : r < revPtrs.length := by omega
    have hiLt : argEs.length - (r + 1) < argEs.length := by omega
    let arg := revPtrs[r]'hrLt
    let argE := argEs[argEs.length - (r + 1)]'hiLt
    have hargLive : LiveExprIn H0 arg argE := by
      have h := hargs0 (argEs.length - (r + 1)) hiLt
      have hidx : argEs.length - 1 - (argEs.length - (r + 1)) = r := by omega
      simpa [arg, argE, hidx] using h
    have hcell : ∃ Rc, (cell64 (data + BitVec.ofNat 64 (r * 8)) arg ⋆ Rc) m0 := by
      rcases hm0 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩, _⟩
      have hsp : ∃ Fsp, (array64 data revPtrs ⋆ Fsp) m0 :=
        ⟨_, by dsimp only [Fr1] at hmem0; fperm hmem0⟩
      obtain ⟨Fsp, hFsp⟩ := hsp
      rw [array64_focus data revPtrs hrLt, Nat.mul_comm 8 r] at hFsp
      exact ⟨_, by fperm hFsp⟩
    obtain ⟨Rc, hRc⟩ := hcell
    refine ⟨arg, Rc, hRc, ?_⟩
    obtain ⟨hb0, hp0⟩ := hm0
    obtain ⟨dyn0, cs0, R_pin0, ngPfx0, Frest0, hExtFr0, hSt0, hmTZ0, hRepack0⟩ :=
      sfStrictBodyAt_unpack_base_w (R_base := R) hb0 (fun p => by unfold rcAdd1; omega)
    let R_loc0 : BitVec 64 → Nat :=
      fun p => rcUnit dyn0.head p + sfTcCachesMapRc cs0 p + R_pin0 p + rcUnit ngPfx0 p
    let R_tot0 : BitVec 64 → Nat := fun p => R_loc0 p + rcFull cfg.R_env R p
    have hfpR0 : LiveFootprint H0 (sfRcReach cfg H0 R) :=
      liveFootprint_reach hSt0.2.1 fun q hq =>
        hSt0.2.2.2.2.2.2.2 q (by
          unfold rcSupp rcFull at hq ⊢; dsimp only [R_loc0] at hq ⊢; unfold rcAdd1; omega)
    refine lkTwoZoneExt_inc_step hmTZ0 (liveExprIn_liveObjAtH hargLive) fun m1 hm1 => ?_
    let H1 := H0.incAtN arg 1
    have hle1 : H0 ⊆_heap H1 := lkHeapLe_of_incAtN H0 arg 1
    have hSt1 : LkAlgRcState cfg.base.M H1 (rcAdd1 (rcAdd1 R_tot0 arg) cur) := by
      have h1 := lkAlgRcState_incAtN_w hSt0 (liveExprIn_liveObjAtH hargLive)
      have heq : rcAdd1 (fun p => R_loc0 p + rcFull cfg.R_env (rcAdd1 R cur) p) arg =
          rcAdd1 (rcAdd1 R_tot0 arg) cur := by
        funext p; simp only [R_tot0, rcFull, rcAdd1]; omega
      exact heq ▸ h1
    have hsubR1 : ∀ p, sfRcReach cfg H0 R p → HeapReach H1 (rcSupp R_tot0) p := fun p hp =>
      heapReach_mono_root (fun q hq => by unfold rcSupp at hq ⊢; dsimp only [R_tot0]; omega) p
        (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpR0.2, hfpR0.1⟩ hle1.to_on
          (fun _ h => TwoZoneReach.root h) p hp)
    refine lkAlg_exprMkApp_step hExtFr0 hSt1 (liveExprIn_mono hle1 hcur)
      (liveExprIn_mono hle1 hargLive) hm1 fun nxt H2 m2 hres => ?_
    dsimp only
    rcases hres with ⟨rfl, hle12, hSt2, hm2⟩ | ⟨hnx0, hle12, _, hSt2, hApp2, hm2⟩
    · rw [ite_eq_left rfl]
      have hle02Tot : LkHeapLeOn (HeapReach H0 (rcSupp R_tot0)) H0 H2 := by
        have hfpTot : LiveFootprint H0 (HeapReach H0 (rcSupp R_tot0)) :=
          liveFootprint_reach hSt0.2.1 fun q hq =>
            hSt0.2.2.2.2.2.2.2 q (by
              unfold rcSupp at hq ⊢; dsimp only [R_tot0, R_loc0] at hq ⊢
              unfold rcFull at hq ⊢; unfold rcAdd1; omega)
        exact hle1.to_on.trans (hle12.anti fun p hp =>
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpTot.2, hfpTot.1⟩ hle1.to_on
            (fun _ h => TwoZoneReach.root h) p hp)
      obtain ⟨hb2, hPres2⟩ := hRepack0 R H2 m2 hle02Tot hSt2 hm2
      exact hQ0 0#64 H2 m2 (hle1.to_on.trans (hle12.anti hsubR1))
        (by rw [ite_eq_left rfl]; exact ⟨hb2, headPin_pres_w hp0 hPres2⟩) fun h => absurd rfl h
    · rw [ite_eq_right hnx0]
      have hle02 : H0 ⊆_heap H2 := hle1.trans hle12
      obtain ⟨hb2, hPres2⟩ := hRepack0 (rcAdd1 R nxt) H2 m2 hle02.to_on
        (rcAdd1_eq_w R_loc0 cfg.R_env R nxt ▸ hSt2) hm2
      have hm2At : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R nxt) Fr1 Δ lps k m2 :=
        ⟨hb2, headPin_pres_w hp0 hPres2⟩
      refine ih H2 nxt (.app curE argE) m2 (by omega) hm2At hApp2
        (fun i hi => liveExprIn_mono hle02 (hargs0 i hi))
        fun res H3 m3 hle23 hm3 hres3 => ?_
      have hle03 : LkHeapLeOn (sfRcReach cfg H0 R) H0 H3 :=
        hle02.to_on.trans (hle23.anti fun p hp =>
          UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn ⟨hfpR0.2, hfpR0.1⟩ hle02.to_on
            (fun _ h => TwoZoneReach.root h) p hp)
      refine hQ0 res H3 m3 hle03 hm3 fun hr0 => ?_
      obtain ⟨hle23', hLive3⟩ := hres3 hr0
      have hdropStep : argEs.drop (argEs.length - (r + 1)) =
          argE :: argEs.drop (argEs.length - r) := by
        have h1 : argEs.length - (r + 1) + 1 = argEs.length - r := by omega
        rw [List.drop_eq_getElem_cons hiLt, h1]
      rw [hdropStep]
      exact ⟨hle02.trans hle23', hLive3⟩

/-- **WHNF 16/18 (`lk_expr_instantiate`):** directly on `SfStrictTcInvH` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound
`lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M`! -/
theorem sfStrict_exprInstantiate_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H} {FrBase : SfAssemblyFrame}
    {Δ lps k ep n subst eE m} {ss : List LkExpr} {ps : List (BitVec 64)} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m)
    (he : LiveExprIn H ep eE) (hsub : LkExprListLiveBvr H ss ps)
    (hnLen : ss.length = n.toNat) (hfit8 : 8 * ps.length < 2 ^ 64)
    (hMd : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvH cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 ss false)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate" t4 t1 (cfg.base.rt, ep, n, subst, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_exprInstantiate_ok hFr hm.to_assemblyCore he hsub hnLen hfit8 hMd
    fun r H' m' hle hm' hr => hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- Polymorphic instantiation bridge on `SfStrictTcInvHAt` invoked ONLY when
`eE.structHasLevelParam = true ∧ lps0 ≠ [] ∧ us ≠ []` (for ALL monomorphic / param-free calls,
`sfStrict_exprInstLparams_fast_ok` runs `0`-param real C0 `lkExprInstantiateLParamsFastExtSpec`
directly and this bridge is NEVER called!). -/
@[expose] def SfStrictPolyInstBridge {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop :=
  ∀ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    eE.structHasLevelParam = true → lps0 ≠ [] → us ≠ [] →
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    (∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    lkExprInstantiateLParamsSpec (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q
      (fun _ _ _ _ => False)

/-- **WHNF 17/18a (`lk_expr_instantiate_lparams`, `0`-param fast path):** whenever
`eE.structHasLevelParam = false ∨ lps0 = [] ∨ us = []`, real compiled
`lk_expr_instantiate_lparams` runs directly on `SfStrictTcInvHAt` in `sfFullCompiledTcEnv Ψ`
with **ZERO bridges, ZERO `LkBaseWorld`, ZERO `Γrem`**! -/
theorem sfStrict_exprInstLparams_fast_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R S Fr Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hFast : eE.structHasLevelParam = false ∨ lps0 = [] ∨ us = [])
    (hBvr : eE.BVarRangeBounded)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (_hfp : LiveFootprint H S)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hQ : ∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hb, hp⟩ := hm
  obtain ⟨dyn, cs, R_pin, ngPfx, Frest, _, hSt, hmTZ, hRepack⟩ := sfStrictBodyAt_unpack hb
  let R_loc : BitVec 64 → Nat :=
    fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
  apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
  refine Or.inr ⟨H, allocMapUnion cs.bufLive Fr.tcFr.allocs, eE, lps0, us, Frest, hFast, hBvr,
    hSt.2.2.2.2.2.1, he, hlps, hus, hmTZ, fun m' hm' => ?_⟩
  have hext := lkHeapExt_of_incAtN H e
  have heNe : e ≠ 0#64 := (liveExpr_ptr_props he).1
  have hSt' := lkAlgRcState_incAtN_w hSt (liveExprIn_liveObjAtH he)
  obtain ⟨hb', hPres⟩ := hRepack (rcAdd1 R e) (H.incAtN e 1) m' hext.1.to_on
    (rcAdd1_eq_w R_loc cfg.R_env R e ▸ hSt') hm'
  refine hQ e (H.incAtN e 1) m' hext (borrowStepH_of_heapExt hext)
    (by rw [ite_eq_right heNe]; exact ⟨hb', headPin_pres_w hp hPres⟩) fun _ => ?_
  rw [instantiateLParamsPure_shortCircuit eE lps0 us hFast]
  exact liveExprIn_mono hext.1 he

/-- **WHNF 17/18b (`lk_expr_instantiate_lparams`, full):** discharges ALL cases in
`sfFullCompiledTcEnv Ψ` (`0`-param fast path + polymorphic branch parameterized ONLY on
`SfStrictPolyInstBridge cfg Ψ`)! -/
theorem sfStrict_exprInstLparams_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m} {Q : Post t1}
    (hBvr : eE.BVarRangeBounded) (hPoly : SfStrictPolyInstBridge cfg Ψ)
    (hm : SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hlps : LiveLpsIn H lpsP lps0) (hus : LiveLevelsIn H usP us)
    (hQ : ∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False) := by
  by_cases hFast : eE.structHasLevelParam = false ∨ lps0 = [] ∨ us = []
  · exact sfStrict_exprInstLparams_fast_ok (S := fun _ => False) hFast hBvr hm
      ⟨fun _ _ h => False.elim h, fun _ h => False.elim h⟩ he hlps hus
      fun r H' m' hext _ hm' hr => hQ r H' m' hext.1 hm' hr
  · have hP : eE.structHasLevelParam = true := by
      cases h : eE.structHasLevelParam
      · exact False.elim (hFast (Or.inl h))
      · rfl
    have hL : lps0 ≠ [] := fun h => hFast (Or.inr (Or.inl h))
    have hU : us ≠ [] := fun h => hFast (Or.inr (Or.inr h))
    apply sfLowerExtra_lift_full (by mem_spec_w sfLowerExtraSpecs)
    exact Or.inl (hPoly fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m Q hP hL hU hm he hlps hus hQ)

/-- **WHNF 18/18 (`lk_str_lit_to_ctor`, 100% VERBATIM, UNCONDITIONAL `0`-`LkAllStuck` `BorrowStepH`
& `FreshOwnedH`!):** directly on `SfStrictTcInvH` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_strLitToCtor_whnf_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k e eE m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (hfp : LiveFootprint H S)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False) := by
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
    fun h ⟨R0, hR0⟩ => by
      have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
        unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨R1, hR1⟩ := h1
      exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hLower.hStrToCtor
  refine ⟨H, eE, allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, hSt.2.2.1.1, hSt.2.2.2.2.2.1, he,
    hExtFr, by dsimp only [Frest]; fperm hmem, fun r H' m' hFr' hm' hr => ?_⟩
  obtain ⟨hext', hb', hPres⟩ := sfStrictTcBodyAt_repack_freshRc hFr hdisj hSt hcs hfl hcompat hndV
    hch hlp hrlp hng hHeadM hFr' (by dsimp only [Frest] at hm'; fperm hm')
  have hmInv' : SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' :=
    ⟨fvSt, _, hb', headPin_pres_w hp hPres⟩
  refine hQ r H' m' (borrowStepH_of_heapExt hext') hmInv' fun hr0 => ?_
  obtain ⟨bs, rfl, hliveR⟩ := hr hr0
  rw [ite_eq_right hr0] at hFr'
  have hPayWf' := sfStrictTcBodyAt_to_payWf hb'
  have hwf' := hmInv'.to_heapWf
  have hEmd' : ∀ p e0, LiveExprIn H' p e0 → LkExprEmptyMData e0 := fun p e0 he0 => by
    rcases hb' with ⟨_, _, _, _, _, _, _, _, hSt', _⟩; exact (hSt'.2.2.1.2.2 p e0 he0).2
  have hFrO := freshOwnedH_of_lkFreshRcOk hSt.1 hSt.2.1 hfp hFr' hPayWf'
    (fun q o _ hq hrc c hc => liveExprIn_ctorOnly_reach hwf' hEmd' hliveR q o hq hrc c hc)
  refine ⟨hFrO.2, fun e' Aty htr heT => ?_⟩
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
  have hfl0 := hfold (lkUtf8CodePoints bs)
    (.app (.const (lkStrName2 "List" "nil") [.zero]) (.const (lkStrName1 "Char") []))
    ⟨trivial, trivial⟩ ((lkExprLC_app_iff _ _).mpr ⟨rfl, rfl⟩)
  exact ⟨trStrLit bs, ⟨lkStrLitToCtorPure bs, hliveR, (lkExprLC_app_iff _ _).mpr ⟨rfl, hfl0.2⟩,
    trExprCohSub_of_noProj ⟨trivial, hfl0.1⟩, trExprS_lkStrLitToCtorPure bs⟩, heT⟩

/-- Bonus WHNF helper (`lk_expr_cheap_beta_reduce`): directly on `SfStrictTcInvH` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!) with sharp `lkExprAppNumArgs eE < 2 ^ 61`! -/
theorem sfStrict_exprCheapBetaReduce_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k ep eE m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) (he : LiveExprIn H ep eE)
    (hnargs : lkExprAppNumArgs eE < 2 ^ 61)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (lkExprCheapBetaReduce eE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_cheap_beta_reduce" t2 t1 (cfg.base.rt, ep, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_exprCheapBetaReduce_ok hFr hm.to_assemblyCore he hnargs fun r H' m' hle hm' hr =>
    hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-! ## 3. Bundled `18/18` `SfStrictWhnfAlgDischarged` + Sharpness Obstruction -/

/-- **Complete `18/18` Zero-`Γrem` WHNF Extern Discharge (`4/4` `AlgNatRec` + `14/14`
`SfZeroAlgWhnfRemExt`)** directly on `SfStrictTcInvH` / `SfStrictTcInvHLe` / `SfStrictTcInvHAt` /
`SfStrictTcOwned` inside `sfFullCompiledTcEnv Ψ` (`0` mocks, `0` `Env.override`, `0` `Γrem`!)! -/
structure SfStrictWhnfAlgDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  getRecRuleFor_ok : ∀ H S Fr Δ lps k rvP rv maj majE m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    UnivTcWhnfDeepWpBase.LiveRecValIn H rvP rv → LiveExprIn H maj majE →
    (∀ rP H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (rP ≠ 0#64 → ∃ rV us args, UnivTcWhnfDeepWpBase.LiveRecRuleIn H' rP rV ∧ rV ∈ rv.rules ∧
        HeapReach H' (fun p => p = rvP) rP ∧ majE = lkMkAppSpine (.const rV.ctor us) args) →
      Q (rP, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_get_rec_rule_for" t3 t1 (cfg.base.tc, rvP, maj, ()) m Q
      (fun _ _ _ _ => False)
  isCtorApp_ok : ∀ H S Fr Δ lps k e eE m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#32 → ∃ nm us args cv,
        eE = lkMkAppSpine (.const nm us) args ∧ lkenv.find? nm = some (.ctorInfo cv)) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_is_constructor_app" t2 [i32] (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False)
  isQuotName_ok : ∀ H Fr Δ lps k nm nmN m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveNameIn H nm nmN →
    (∀ r, (r = 1#32 → nmN = lkStrName2 "Quot" "mk") →
      (r = 2#32 → nmN = lkStrName2 "Quot" "lift") →
      (r = 3#32 → nmN = lkStrName2 "Quot" "ind") → Q (r, ()) m) →
    sfFullCompiledTcEnv Ψ "lk_tc_is_quot_name" t1 [i32] (nm, ()) m Q (fun _ _ _ _ => False)
  exprToNatVal_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ val, (val ≠ 0#64 → ∃ n : Nat, LiveNatIn H val n ∧
      (isTaggedScalar val = true ∨ HeapReach H (fun p => p = e) val) ∧
      ∀ e', TrExprS env lkenv lps Δ eE e' → e' = trNatLit n) → Q (val, ()) m) →
    sfFullCompiledTcEnv Ψ "lk_expr_to_nat_val" t1 t1 (e, ()) m Q (fun _ _ _ _ => False)
  nameIsNatOp_ok : ∀ H Fr Δ lps k fnm nm m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveNameIn H fnm nm →
    (∀ op, (op = 1#32 → nm = lkStrName2 "Nat" "succ") →
      (op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
       op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 15#32 → LkNatBinOpMatch op nm) →
      (op = 8#32 → nm = lkStrName2 "Nat" "pow") →
      (op = 9#32 ∨ op = 10#32 → LkNatPredMatch op nm) →
      (op = 14#32 → nm = lkStrName2 "Nat" "shiftLeft") → Q (op, ()) m) →
    sfFullCompiledTcEnv Ψ "lk_name_is_nat_op" t1 [i32] (fnm, ()) m Q (fun _ _ _ _ => False)
  reduceNatBinop_le_ok : ∀ H Fr Δ lps k op v1 v2 n1 n2 m (Q : Post t1),
    SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m →
    LiveNatIn H v1 n1 → LiveNatIn H v2 n2 →
    (∀ res H' m', SfStrictTcInvHLe cfg Ψ H' Fr Δ lps k m' →
      ((op = 2#32 ∨ op = 4#32 ∨ op = 8#32 ∨ op = 14#32) →
        lkMaxMpzLimbs < limbLenNat (lkNatBinOpEval op n1 n2) → res = 0#64 ∧ H' = H) →
      (res ≠ 0#64 → H ⊆_heap H' ∧ H res = none ∧
        ((op = 2#32 ∨ op = 3#32 ∨ op = 4#32 ∨ op = 5#32 ∨ op = 6#32 ∨ op = 7#32 ∨
          op = 8#32 ∨ op = 11#32 ∨ op = 12#32 ∨ op = 13#32 ∨ op = 14#32 ∨ op = 15#32) →
          LiveExprIn H' res (.lit (.natVal (lkNatBinOpEval op n1 n2)))) ∧
        ((op = 9#32 ∨ op = 10#32) →
          LiveExprIn H' res (.const
            (if lkNatPredEval op n1 n2 then lkStrName2 "Bool" "true"
             else lkStrName2 "Bool" "false") []))) → Q (res, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] t1
      (cfg.base.rt, cfg.base.pool, op, v1, v2, ()) m Q (fun _ _ _ _ => False)
  natSucc_le_ok : ∀ H S Fr Δ lps k v0 n m (Q : Post t1),
    SfStrictTcInvHLe cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveNatIn H v0 n →
    (∀ v1 H' m', BorrowStepH S H H' → SfStrictTcInvHLe cfg Ψ H' Fr Δ lps k m' →
      (v1 ≠ 0#64 → FreshOwnedH H H' S v1 ∧ LiveNatIn H' v1 (n + 1)) → Q (v1, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_nat_succ" t3 t1 (cfg.base.rt, cfg.base.pool, v0, ()) m Q
      (fun _ _ _ _ => False)
  litMkNat_ok : ∀ fvSt H R Fr Δ lps k val n m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R val) Fr Δ lps k m → LiveNatIn H val n →
    (∀ lit H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if lit = 0#64 then R else rcAdd1 R lit) Fr Δ lps k m' →
      (lit ≠ 0#64 → H ⊆_heap H' ∧ H lit = none ∧ LiveLitIn H' lit (.natVal n)) → Q (lit, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lit_mk_nat" t2 t1 (cfg.base.rt, val, ()) m Q (fun _ _ _ _ => False)
  exprMkLit_ok : ∀ fvSt H R Fr Δ lps k lit l m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R lit) Fr Δ lps k m → LiveLitIn H lit l →
    (∀ e H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if e = 0#64 then R else rcAdd1 R e) Fr Δ lps k m' →
      (e ≠ 0#64 → H ⊆_heap H' ∧ H e = none ∧ LiveExprIn H' e (.lit l)) → Q (e, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_lit" t2 t1 (cfg.base.rt, lit, ()) m Q (fun _ _ _ _ => False)
  natLitToCtor_ok : ∀ H Fr Δ lps k e eE m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveExprIn H e eE →
    (∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_nat_lit_to_ctor" t3 t1 (cfg.base.rt, cfg.base.pool, e, ()) m Q
      (fun _ _ _ _ => False)
  exprMkConst_ok : ∀ fvSt H R Fr Δ lps k nm nmN lvls us m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 (rcAdd1 R lvls) nm) Fr Δ lps k m →
    LiveNameIn H nm nmN → LiveLevelsIn H lvls us → (∀ u ∈ us, u.DepthBounded) →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ LiveExprIn H' r (.const nmN us)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_const" t3 t1 (cfg.base.rt, nm, lvls, ()) m Q
      (fun _ _ _ _ => False)
  exprMkApp_ok : ∀ fvSt H R Fr Δ lps k f a fE aE m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 (rcAdd1 R a) f) Fr Δ lps k m →
    LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_app" t3 t1 (cfg.base.rt, f, a, ()) m Q (fun _ _ _ _ => False)
  exprMkProj_ok : ∀ H Fr Δ lps k sn idx e snN idxN eE m (Q : Post t1),
    SfStrictTcOwned cfg Ψ H Fr Δ lps k [sn, idx, e] m →
    LiveNameIn H sn snN → LiveNatIn H idx idxN → LiveExprIn H e eE →
    (∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_proj" t4 t1 (cfg.base.rt, sn, idx, e, ()) m Q
      (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H (FrBase : SfAssemblyFrame) Δ lps k fnOwned args start count fnE ptrs
      (argEs : List LkExpr) m (Q : Post t1),
    SfStrictTcOwned cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 args ptrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩
      Δ lps k [fnOwned] m →
    LiveExprIn H fnOwned fnE → (hlen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi))) →
    start.toNat + count.toNat ≤ ptrs.length → 8 * ptrs.length < 2 ^ 64 →
    (∀ r H' m',
      SfStrictTcInvH cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 args ptrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE ((argEs.drop start.toNat).take count.toNat))) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_mk_app_slice" t5 t1 (cfg.base.rt, fnOwned, args, start, count, ())
      m Q (fun _ _ _ _ => False)
  applyRevArgs_ok : ∀ fvSt H R (FrBase : SfAssemblyFrame) Δ lps k fn fnE data revPtrs
      (argEs : List LkExpr) cnt m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 R fn)
      ⟨⟨FrBase.tcFr.allocs, array64 data revPtrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m →
    LiveExprIn H fn fnE → (hrlen : revPtrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < argEs.length),
      LiveExprIn H (revPtrs[argEs.length - 1 - i]'(by omega)) argEs[i]) →
    cnt.toNat ≤ argEs.length → cnt.toNat < 2 ^ 61 →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r)
        ⟨⟨FrBase.tcFr.allocs, array64 data revPtrs ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LiveExprIn H' r (lkMkAppSpine fnE (argEs.drop (argEs.length - cnt.toNat)))) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_apply_rev_args" t4 t1 (cfg.base.rt, fn, data, cnt, ()) m Q
      (fun _ _ _ _ => False)
  exprInstantiate_ok : ∀ H (FrBase : SfAssemblyFrame) Δ lps k ep n subst eE
      (ss : List LkExpr) (ps : List (BitVec 64)) m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H
      ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m →
    LiveExprIn H ep eE → LkExprListLiveBvr H ss ps → ss.length = n.toNat → 8 * ps.length < 2 ^ 64 →
    lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth ss ≤ cfg.base.M →
    (∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvH cfg Ψ H'
        ⟨⟨FrBase.tcFr.allocs, array64 subst ps ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 ss false)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate" t4 t1 (cfg.base.rt, ep, n, subst, ()) m Q
      (fun _ _ _ _ => False)
  exprInstLparams_ok : ∀ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    eE.BVarRangeBounded → SfStrictPolyInstBridge cfg Ψ →
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    (∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False)
  strLitToCtor_whnf_ok : ∀ H S Fr Δ lps k e eE m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S → LiveExprIn H e eE →
    (∀ r H' m', BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → FreshOwnedH H H' S r ∧
        ∀ e' Aty, TrExprS env lkenv lps Δ eE e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' Aty) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_str_lit_to_ctor" t2 t1 (cfg.base.rt, e, ()) m Q
      (fun _ _ _ _ => False)

/-- Direct `0`-`Γrem` assembly of ALL `18/18` WHNF externs on `sfFullCompiledTcEnv Ψ`! -/
theorem sfStrict_whnfAlgDischarged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictWhnfAlgDischarged cfg Ψ where
  getRecRuleFor_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_getRecRuleFor_ok
  isCtorApp_ok := fun _ _ _ _ _ _ _ _ _ _ => sfStrict_isCtorApp_ok
  isQuotName_ok := fun _ _ _ _ _ _ _ _ _ => sfStrict_isQuotName_ok
  exprToNatVal_ok := fun _ _ _ _ _ _ _ _ _ => sfStrict_exprToNatVal_ok
  nameIsNatOp_ok := fun _ _ _ _ _ _ _ _ _ => sfStrict_nameIsNatOp_ok
  reduceNatBinop_le_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_reduceNatBinop_ok_le
  natSucc_le_ok := fun _ _ _ _ _ _ _ _ _ _ => sfStrict_natSucc_ok_le
  litMkNat_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_litMkNat_owned_ok
  exprMkLit_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkLit_owned_ok
  natLitToCtor_ok := fun _ _ _ _ _ _ _ _ _ => sfStrict_natLitToCtor_ok
  exprMkConst_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkConst_owned_ok
  exprMkApp_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkApp_owned_ok
  exprMkProj_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkProj_owned_ok
  mkAppSlice_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_tcMkAppSlice_owned_ok
  applyRevArgs_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_applyRevArgs_owned_ok
  exprInstantiate_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprInstantiate_ok
  exprInstLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprInstLparams_ok
  strLitToCtor_whnf_ok := fun _ _ _ _ _ _ _ _ _ _ => sfStrict_strLitToCtor_whnf_ok

/-- **Candid `0`-Hypothesis (`isForall = false`) Sharpness Obstruction
(`obstruct_inst1_mdata_depth_ceiling`):**
For any fixed `M := 2`, `e := .mdata [] (.mdata [] (.bvar 0))` and `v := .mdata [] (.sort .zero)`
BOTH satisfy `lkMDataDepth ≤ 2`, yet `e.instantiatePure 0 [v] false = .mdata [] (.mdata []
(.mdata [] (.sort .zero)))` has `lkMDataDepth = 3 > 2` — proving the Audit Fact 3 precondition
`lkExprMaxSubMDataDepth e + lkMDataDepth v ≤ M` is mathematically sharp! -/
theorem obstruct_inst1_mdata_depth_ceiling :
    ∃ (e v : LkExpr),
      lkMDataDepth e ≤ 2 ∧ lkMDataDepth v ≤ 2 ∧
      ¬ (lkMDataDepth (e.instantiatePure 0 [v] false) ≤ 2) := by
  refine ⟨.mdata [] (.mdata [] (.bvar 0)), .mdata [] (.sort .zero), by decide, by decide, ?_⟩
  simp [LkExpr.instantiatePure, lkMDataDepth]

end

-- Compile-time `isForall = false` check on `obstruct_inst1_mdata_depth_ceiling`!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  let some info := env.find? ``obstruct_inst1_mdata_depth_ceiling
    | throwError "missing obstruct_inst1_mdata_depth_ceiling"
  if info.type.isForall then
    throwError "obstruct_inst1_mdata_depth_ceiling must be 0-hypothesis (`isForall = false`)"

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_getRecRuleFor_ok
#assert_std3 sfStrict_isCtorApp_ok
#assert_std3 sfStrict_isQuotName_ok
#assert_std3 sfStrict_exprToNatVal_ok
#assert_std3 sfStrict_nameIsNatOp_ok
#assert_std3 sfStrict_reduceNatBinop_ok_le
#assert_std3 sfStrict_reduceNatBinop_ok
#assert_std3 sfStrict_natSucc_ok_le
#assert_std3 sfStrict_natSucc_ok
#assert_std3 sfStrict_litMkNat_owned_ok
#assert_std3 sfStrict_litMkNat_stuck_ok
#assert_std3 sfStrict_exprMkLit_owned_ok
#assert_std3 sfStrict_exprMkLit_stuck_ok
#assert_std3 sfStrict_natLitToCtor_ok
#assert_std3 sfStrict_exprMkConst_owned_ok
#assert_std3 sfStrict_exprMkConst_stuck_ok
#assert_std3 sfStrict_exprMkApp_owned_ok
#assert_std3 sfStrict_exprMkApp_stuck_ok
#assert_std3 sfStrict_exprMkProj_owned_ok
#assert_std3 sfStrict_tcMkAppSlice_owned_ok
#assert_std3 sfStrict_applyRevArgs_owned_ok
#assert_std3 sfStrict_exprInstantiate_ok
#assert_std3 SfStrictPolyInstBridge
#assert_std3 sfStrict_exprInstLparams_fast_ok
#assert_std3 sfStrict_exprInstLparams_ok
#assert_std3 sfStrict_strLitToCtor_whnf_ok
#assert_std3 sfStrict_exprCheapBetaReduce_ok
#assert_std3 SfStrictWhnfAlgDischarged
#assert_std3 sfStrict_whnfAlgDischarged_of_fullCompiled
#assert_std3 obstruct_inst1_mdata_depth_ceiling

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
