/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Bridge: `15/15` `StructAlgExt` + `47/47` (`51/51`) Zero-`Γrem` Lift
(`SingleFile/UnivTcStrictBridgeStruct`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) direct **`0`-`Γrem`**
discharge of **ALL `15/15` `SfAssemblyStructAlgExt` functions** directly on `SfStrictTcInvH` /
`SfStrictTcOwned` / `SfStrictTcLctxInvH` inside `sfFullCompiledTcEnv Ψ` (`0` mocks, `0`
`Env.override`!), plus the master **`47/47` (`51/51` incl. `4` verbatim `AlgNatRec`)** zero-`Γrem`
discharge lifted unshadowed into **`725`-fn `sfMasterTcCbClosedEnv ro Ψ`**:

1. **ALL `15/15` `SfAssemblyStructAlgExt` Discharges (`0` `Γrem`!):**
   - `1. mkBvar_ok` (`sfStrict_exprMkBVar_ok`),
   - `2. mkApp_ok` (`sfStrict_exprMkApp_owned_ok` & `sfStrict_exprMkApp_stuck_ok`, literal
     `ConsumingStepListH [f, a]`),
   - `3. mkLam_ok` (`sfStrict_exprMkLam_owned_ok`),
   - `4. mkProj_ok` (`sfStrict_exprMkProj_owned_ok`),
   - `5. mkDontCare_ok` (`sfStrict_tcMkDontCare_ok`),
   - `6. u64VecAlloc_grow_ok` (`sfStrict_u64VecAlloc_grow_ok`: **100% VERBATIM** real compiled
     `lk_tc_u64_vec_alloc` handling BOTH fresh `malloc` (`data = 0#64`) AND byte-preserving
     `realloc` (`data ≠ 0#64`) via `lkTwoZoneExt_malloc_buf` + `lkTwoZoneExt_realloc_buf`!),
   - `7. objVecFree_ok` (`sfStrict_tcObjVecFree_ok`),
   - `8. mkCdeclFresh_ok` (`sfStrict_mkCdeclFresh_ok`: **100% real-C0** on `SfStrictTcLctxInvH`
     with **`LkLctxPushBagSafeH H' S cur cur' fv`**, `BorrowStepH`, `FreshOwnedH`, `HeapReach`,
     `¬ HeapReach`!),
   - `9. inst1_ok` (`sfStrict_exprInstantiate1_ok`, sharp Audit Fact 3 bound),
   - `10. instRev_objVec_ok` (`sfStrict_instRev_objVec_ok`, sharp Audit Fact 3 bound),
   - `11. instRev_u64Vec_ok` (`sfStrict_instRev_u64Vec_ok`, sharp Audit Fact 3 bound),
   - `12. mkAppSlice_ok` (`sfStrict_structMkAppSlice_ok`, `objVecFrameF` form),
   - `13. lctxMkLambda_ok` (`sfStrict_lctxMkLambda_fast_ok`, `0`-param real C0 on
     `LkExprBindFastOk`, AND `sfStrict_lctxMkLambda_gen_wp`, parameterized ONLY on general
     `LkAlgExprBindCallees`, which parallel `SF-E5-RemExtKill` discharges on `main`),
   - `14. lctxValidateFvars_ok` (`sfStrict_lctxValidateFvars_ok`: **100% VERBATIM** real compiled
     `lk_lctx_validate_fvars` on bare `SfStrictTcInvH` + `objVecFrameF`, `0` `LkNameGenModel`!),
   - `15. instLparams_ok` (`sfStrict_exprInstLparams_fast_ok` + `sfStrict_exprInstLparams_ok`).
2. **Master `47/47` (`51/51`) Zero-`Γrem` Certificate (`SfStrictAll47Discharged`) + Unshadowed
   Lift into `725`-Fn `sfMasterTcCbClosedEnv ro Ψ` (`Γrem := sfMasterBotRemEnv`, `0` mocks,
   `0` `Γtop`!)**.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.FC.RegionBytes (array64_eq_bytes)
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
  (lkLocalCtxMem lkNameGenMem lkLctxValidateFvarsSpec lkLctxValidateFvarsList
   lkLctxFindDeclFvarSpec lkLctxFindDeclSpec lkLctxChainLookup)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
  (lkTcU64VecAllocSpec lkTcEnvVerTag lkCps)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2 (lkTcStateClosedSpecs)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx (lkTwoZoneExt_malloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk (lkTwoZoneExt_realloc_buf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState (liveExpr_ptr_props)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcAdd1 rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase (TcDeltaLowerOpsCastH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructWpBase
  (TcFrame u64VecMem u64VecFrame objVecFrame vLCtxFreshFVar VLCtxPushFVars)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase
  (u64VecFrameF objVecFrameF ConsumingStepListH LkLctxPushBagSafeH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState rcAddList)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpCtors (lkDontCareExpr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpInstCore
  (lkExprMaxSubMDataDepth lkListMaxMDataDepth LkExprListLiveBvr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore (liveNameIn_ne_zero_f)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
  (LkAllStuck liveVLCtxChainWfCastB_to_chainAt_full)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore (lkLctxMkBindingExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBind
  (LkExprBindFastOk LkAlgExprBindCallees)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3
  (SfStrictCicRcDischarged sfStrict_cicRcDischarged_of_fullCompiled)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeWhnf
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeStruct leaked arch imports: {arch.toList}"

local macro "mem_spec_s" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]; repeat first | exact List.mem_cons_self | apply
    List.mem_cons_of_mem))

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)
local notation "t3" => ([i64, i64, i64] : List Ty)
local notation "t4" => ([i64, i64, i64, i64] : List Ty)
local notation "t5" => ([i64, i64, i64, i64, i64] : List Ty)

private theorem sfFullCompiledTcEnv_has_u64VecAlloc (Ψ : CodeSpecEnv) :
    (sfFullCompiledTcEnv Ψ).Has "lk_tc_u64_vec_alloc" lkTcU64VecAllocSpec :=
  sfAlgLevel_lift_full (lkTcStateFullCert_lift_ext
    (List.mem_append_right _ (by mem_spec_s lkTcStateClosedSpecs)))

private theorem bv64_shl3_toNat_s {n : BitVec 64} (hle : n.toNat ≤ 0x01000000) :
    (n <<< (3 : Nat)).toNat = 8 * n.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show (2 : Nat) ^ 3 = 8 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mul_comm]

private theorem u64VecMem_pos_mem_s {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {m : Mem 64} (hpos : 0 < capB) (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : u64VecMem p capB xs m) : p ∈ m := by
  unfold u64VecMem at hm
  rw [array64_eq_bytes p xs (by omega)] at hm
  obtain ⟨m1, m2, hu, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨tail, htl, hm2Eq⟩ := hm2
  have hlenB : (bytesOf (t := i64) xs).length = 8 * xs.length := by
    rw [bytesOf_length]; rfl
  have hbytes : bytes p (bytesOf (t := i64) xs ++ tail) m :=
    bytes_append_imp_len p (bytesOf (t := i64) xs) tail (8 * xs.length) hlenB (by omega) m
      (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2Eq.symm⟩)
  have hreg : region p capB m := by
    have h0 := bytes_to_region hbytes
    rw [List.length_append, hlenB, htl, Nat.add_sub_cancel' hle] at h0; exact h0
  exact mem_dom_of_region_pos hpos hreg

private theorem u64VecMem_to_bytes_s {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hm : u64VecMem p capB xs m) :
    ∃ bs : List UInt8, bs.length = capB ∧
      bs.take (8 * xs.length) = bytesOf (t := i64) xs ∧ bytes p bs m := by
  unfold u64VecMem at hm
  rw [array64_eq_bytes p xs (by omega)] at hm
  obtain ⟨m1, m2, hu, hd, hm1, tail, htl, hm2Eq⟩ := sep_iff.mp hm
  have hlenB : (bytesOf (t := i64) xs).length = 8 * xs.length := by
    rw [bytesOf_length]; rfl
  refine ⟨bytesOf (t := i64) xs ++ tail, by rw [List.length_append, hlenB, htl]; omega, ?_,
    bytes_append_imp_len p _ tail (8 * xs.length) hlenB (by omega) m
      (sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2Eq.symm⟩)⟩
  rw [List.take_append_of_le_length (by omega), ← hlenB, List.take_length]

private theorem bytes_to_u64VecMem_s {p : BitVec 64} {capB : Nat} {xs : List (BitVec 64)}
    {bs : List UInt8} {m : Mem 64} (hle : 8 * xs.length ≤ capB) (hcap : capB < 2 ^ 64)
    (hlen : bs.length = capB) (htake : bs.take (8 * xs.length) = bytesOf (t := i64) xs)
    (hm : bytes p bs m) : u64VecMem p capB xs m := by
  have hsplit : bs = bs.take (8 * xs.length) ++ bs.drop (8 * xs.length) :=
    (List.take_append_drop _ _).symm
  rw [htake] at hsplit
  have hlenB : (bytesOf (t := i64) xs).length = 8 * xs.length := by
    rw [bytesOf_length]; rfl
  rw [hsplit, bytes_append_split p (bytesOf (t := i64) xs) (bs.drop (8 * xs.length))
    (8 * xs.length) hlenB (by rw [← hsplit, hlen]; omega)] at hm
  unfold u64VecMem; rw [array64_eq_bytes p xs (by omega)]
  exact sep_mono_r (fun _ hdrop => by
    have h0 := bytes_to_region hdrop
    rw [List.length_drop, hlen] at h0; exact h0) hm

private theorem lkExprListLiveBvr_length_s :
    ∀ {H : LkHeapMap} {es : List LkExpr} {ps : List (BitVec 64)},
      LkExprListLiveBvr H es ps → es.length = ps.length
  | _, [], [], _ => rfl
  | _, _ :: _, _ :: _, ⟨_, h⟩ => congrArg Nat.succ (lkExprListLiveBvr_length_s h)

public section

/-! ## 1. ALL `15/15` `SfAssemblyStructAlgExt` Discharges on `SfStrictTcInvH` (`0` `Γrem`!) -/

/-- **Struct 1/15 (`lk_expr_mk_bvar`):** directly on `SfStrictTcInvH` inside `sfFullCompiledTcEnv Ψ`
(`0` `Γrem`!)! -/
theorem sfStrict_exprMkBVar_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k bx n m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hn : LiveNatIn H bx n) (hsc : isTaggedScalar bx = true)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_bvar" t2 t1 (cfg.base.rt, bx, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_exprMkBVar_ok hFr hm.to_assemblyCore hn hsc fun r H' m' hle hm' hr =>
    hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **Struct 3/15 (`lk_expr_mk_lam`):** directly on `SfStrictTcOwned [bn, bd, body]` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_exprMkLam_owned_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H Fr Δ lps k bn bd body bi nm dE bE biE m} {Q : Post t1}
    (hm : SfStrictTcOwned cfg Ψ H Fr Δ lps k [bn, bd, body] m)
    (hbn : LiveNameIn H bn nm) (hbd : LiveExprIn H bd dE) (hbod : LiveExprIn H body bE)
    (hbi : bi = biE.toU8.setWidth 32)
    (hQ : ∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1
      (cfg.base.rt, bn, bd, body, bi, ()) m Q (fun _ _ _ _ => False) := by
  subst hbi
  obtain ⟨hFr, hmC⟩ := hm.to_assemblyCoreOwned
  exact sfZeroAlg_exprMkLam_ok hFr hmC hbn hbd hbod fun r H' m' hm' hr =>
    hQ r H' m' (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **Struct 5/15 (`lk_tc_mk_dont_care`):** directly on `SfStrictTcInvH` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_tcMkDontCare_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m} {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr ∧ UnivTcFullCicBase.lkExprLC lkDontCareExpr) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_mk_dont_care" t1 t1 (cfg.base.rt, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_tcMkDontCare_ok hFr hm.to_assemblyCore fun r H' m' hle hm' hr =>
    hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **Struct 6/15 (`lk_tc_u64_vec_alloc`, 100% VERBATIM fresh `malloc` AND byte-preserving
`realloc`!):** real compiled `lk_tc_u64_vec_alloc` directly on `SfStrictTcInvH` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `LkAllStuck`, `0` mocks!)! -/
theorem sfStrict_u64VecAlloc_grow_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k data cap ncap xs m} {Q : Post t1}
    (hFrBase : LkExtFramed FrBase.tcFr.allocs FrBase.tcFr.mem)
    (hvec : objVecFrameF sfAssemblyFrameOps FrBase data cap xs Fr)
    (hcapNe : data ≠ 0#64 → cap ≠ 0#64)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hncap : ncap ≠ 0#64) (hleXs : xs.length ≤ ncap.toNat) (hfit8 : 8 * ncap.toNat < 2 ^ 64)
    (hQ : ∀ raw m',
      ((raw = 0#64 ∧ SfStrictTcInvH cfg Ψ H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ Fr', objVecFrameF sfAssemblyFrameOps FrBase raw ncap xs Fr' ∧
         SfStrictTcInvH cfg Ψ H Fr' Δ lps k m')) → Q (raw, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_u64_vec_alloc" t3 t1 (cfg.base.rt, data, ncap, ()) m Q
      (fun _ _ _ _ => False) := by
  apply sfFullCompiledTcEnv_has_u64VecAlloc Ψ
  dsimp only [lkTcU64VecAllocSpec, lkCps]
  by_cases hovf : (0x01000000#64 : BitVec 64).ult ncap = true
  · rw [ite_eq_left hovf]; exact hQ 0#64 m (Or.inl ⟨rfl, hm⟩)
  · rw [ite_eq_right hovf]
    have hncMax : ncap.toNat ≤ 0x01000000 := by
      have h := mt BitVec.ult_iff_toNat_lt.mpr (Bool.eq_false_iff.mp (Bool.eq_false_iff.mpr hovf))
      change ¬ ((0x01000000#64 : BitVec 64).toNat < ncap.toNat) at h
      have h1 : (0x01000000#64 : BitVec 64).toNat = 0x01000000 := by decide
      omega
    have hshl : (ncap <<< (3 : Nat)).toNat = 8 * ncap.toNat := bv64_shl3_toNat_s hncMax
    have hnszNe : (ncap <<< (3 : Nat)) ≠ 0#64 := fun h => by
      have h0 := congrArg BitVec.toNat h
      rw [hshl] at h0; change 8 * ncap.toNat = 0 at h0
      exact hncap (BitVec.eq_of_toNat_eq (by change ncap.toNat = 0; omega))
    rcases hvec with ⟨hvf, hFrEq⟩
    dsimp only [sfAssemblyFrameOps] at hvf hFrEq
    by_cases hd0 : data = 0#64
    · rw [ite_eq_left hd0]
      simp only [objVecFrame, hd0, ↓reduceIte] at hvf
      obtain ⟨rfl, rfl, hTcEq⟩ := hvf
      have hFrEqB : Fr = FrBase := by
        cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
        injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
      rw [hFrEqB] at hm hQ
      obtain ⟨fvSt, R, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
        hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩ := hm
      let Frest : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
          dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ FrBase.tcFr.mem
      have hHeadEq : ∀ h, FrBase.headPin = some h → h = dyn.head := fun h hh => by
        obtain ⟨R0, hR0⟩ := hp h hh
        have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
          unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
        obtain ⟨R1, hR1⟩ := h1
        exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
      refine lkTwoZoneExt_malloc_buf (F := Frest) (by dsimp only [Frest]; fperm hmem)
        fun p m' hres => ?_
      rcases hres with ⟨rfl, hm'⟩ |
          ⟨newCap, hp0, _, hszLe, _, h16, _, hfitC, hExtNone, _, hm'⟩
      · refine hQ 0#64 m' (Or.inl ⟨rfl, ⟨fvSt, R, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
          hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng,
          by dsimp only [Frest] at hm'; fperm hm'⟩, fun h hh => ?_⟩⟩)
        rw [hHeadEq h hh]; dsimp only [Frest] at hm'; unfold lkTypeCheckerMem lkLocalCtxMem at hm'
        exact ⟨_, by fperm hm'⟩
      · have hCsNone : cs.bufLive p = none := by
          cases h : cs.bufLive p with
          | none => rfl
          | some c => unfold allocMapUnion at hExtNone; rw [h] at hExtNone; cases hExtNone
        have hBaseNone : FrBase.tcFr.allocs p = none := by
          unfold allocMapUnion at hExtNone; rw [hCsNone] at hExtNone; exact hExtNone
        have hDisj' : ∀ q, cs.bufLive q = none ∨ (FrBase.tcFr.allocs.insert p newCap) q = none :=
          fun q => by
            by_cases hqp : q = p
            · subst hqp; exact Or.inl hCsNone
            · rw [AllocMap.insert_ne _ hqp]; exact hdisj q
        have hUnionEq : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert p newCap) =
            (allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert p newCap := by
          funext q; unfold allocMapUnion; by_cases hqp : q = p
          · subst hqp; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
        have hVecEq : u64VecMem p newCap [] = region p newCap := by
          funext m0; unfold u64VecMem; simp [array64, emp_sep]
        let Fr' : SfAssemblyFrame :=
          ⟨FrBase.tcFr.pushAlloc p newCap (u64VecMem p newCap []), FrBase.headPin⟩
        have hFr' : LkExtFramed Fr'.tcFr.allocs Fr'.tcFr.mem :=
          lkExtFramed_insert (fun mP hmP => by
            rw [hVecEq] at hmP; exact mem_dom_of_region_pos (by omega) hmP) hFrBase
        have hvf' : objVecFrameF sfAssemblyFrameOps FrBase p ncap [] Fr' := by
          refine ⟨?_, rfl⟩
          dsimp only [sfAssemblyFrameOps, objVecFrame, Fr']
          rw [ite_eq_right hp0]
          exact ⟨hBaseNone, newCap, by omega, by omega, Nat.zero_le _, rfl⟩
        refine hQ p m' (Or.inr ⟨hp0, Fr', hvf', ⟨fvSt, R, ⟨hFr', dyn, cs, R_pin, ngPfx, ngIdx,
          pfxNm, hDisj', hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng, ?_⟩, fun h hh => ?_⟩⟩)
        · dsimp only [Fr', TcFrame.pushAlloc, Frest] at hm' ⊢
          rw [hUnionEq, hVecEq]; fperm hm'
        · rw [hHeadEq h hh]; dsimp only [Frest] at hm'
          unfold lkTypeCheckerMem lkLocalCtxMem at hm'; exact ⟨_, by fperm hm'⟩
    · rw [ite_eq_right hd0]
      simp only [objVecFrame, hd0, ↓reduceIte] at hvf
      obtain ⟨hBaseNone, capB, hcapGe, hcapLt, hxsCap, hTcEq⟩ := hvf
      have hcapPos : 0 < capB := by
        have hc0 := hcapNe hd0
        cases h : cap.toNat with
        | zero => exact absurd (BitVec.eq_of_toNat_eq h) hc0
        | succ _ => omega
      have hFrEq' : Fr = ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB xs),
          FrBase.headPin⟩ := by
        cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
        injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
      rw [hFrEq'] at hm hQ
      obtain ⟨fvSt, R, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
        hndV, hch, hlp, hrlp, hng, hmem⟩, hp⟩ := hm
      have hCsNone : cs.bufLive data = none := by
        rcases hdisj data with h1 | h2
        · exact h1
        · dsimp only [TcFrame.pushAlloc] at h2; rw [AllocMap.insert_self] at h2; cases h2
      have hDisjBase : ∀ q, cs.bufLive q = none ∨ FrBase.tcFr.allocs q = none := fun q => by
        by_cases hqd : q = data
        · subst hqd; exact Or.inl hCsNone
        · rcases hdisj q with h1 | h2
          · exact Or.inl h1
          · dsimp only [TcFrame.pushAlloc] at h2
            rw [AllocMap.insert_ne _ hqd] at h2; exact Or.inr h2
      have hUnionEq : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB) =
          (allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert data capB := by
        funext q; unfold allocMapUnion; by_cases hqd : q = data
        · subst hqd; rw [hCsNone, AllocMap.insert_self, AllocMap.insert_self]
        · rw [AllocMap.insert_ne _ hqd, AllocMap.insert_ne _ hqd]
      have hExtNone : allocMapUnion cs.bufLive FrBase.tcFr.allocs data = none := by
        unfold allocMapUnion; rw [hCsNone, hBaseNone]
      let Frest : Mem 64 → Prop :=
        lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
          cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
          dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
        cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
        cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
        lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
        cs.mem cfg.base.st ⋆
        cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
        lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
        SfUnifiedHooksMem cfg Ψ ⋆ FrBase.tcFr.mem
      have hHeadEq : ∀ h, FrBase.headPin = some h → h = dyn.head := fun h hh => by
        obtain ⟨R0, hR0⟩ := hp h hh
        have h1 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
          unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
        obtain ⟨R1, hR1⟩ := h1
        exact Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
      have hmVec : (u64VecMem data capB xs ⋆
          (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            ((allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert data capB) ⋆ Frest)) m := by
        dsimp only [TcFrame.pushAlloc, Frest] at hmem ⊢; rw [← hUnionEq]; fperm hmem
      obtain ⟨mV, mRest, huV, hdV, hmV, hmRest⟩ := sep_iff.mp hmVec
      obtain ⟨bs, hbsLen, hbsTake, hmBs⟩ := u64VecMem_to_bytes_s (by omega) hcapLt hmV
      have hmRe : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
          ((allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert data capB) ⋆
          bytes data bs ⋆ Frest) m := by
        have h0 := sep_iff.mpr ⟨mV, mRest, huV, hdV, hmBs, hmRest⟩; fperm h0
      refine lkTwoZoneExt_realloc_buf hd0 hnszNe hcapPos hbsLen hExtNone hmRe fun np m' hres => ?_
      rcases hres with ⟨rfl, hm'⟩ |
          ⟨newCap, bs', hnp0, hszLe, h16, _, hfitC, hExtNone', hbs'Len, hbs'Eq, hm'⟩
      · have hm'Vec : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert data capB)) ⋆
            u64VecMem data capB xs ⋆ Frest) m' := by
          rw [hUnionEq]
          have hconv : ∀ m0, bytes data bs m0 → u64VecMem data capB xs m0 := fun _ hb =>
            bytes_to_u64VecMem_s (by omega) hcapLt hbsLen hbsTake hb
          have h1 := sep_mono hconv (by fperm hm' : (bytes data bs ⋆ _) m'); fperm h1
        refine hQ 0#64 m' (Or.inl ⟨rfl, ⟨fvSt, R, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
          hdisj, hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng,
          by dsimp only [TcFrame.pushAlloc, Frest] at hm'Vec ⊢; fperm hm'Vec⟩, fun h hh => ?_⟩⟩)
        rw [hHeadEq h hh]; dsimp only [Frest] at hm'Vec
        unfold lkTypeCheckerMem lkLocalCtxMem at hm'Vec; exact ⟨_, by fperm hm'Vec⟩
      · have hCsNone' : cs.bufLive np = none := by
          cases h : cs.bufLive np with
          | none => rfl
          | some c => unfold allocMapUnion at hExtNone'; rw [h] at hExtNone'; cases hExtNone'
        have hBaseNone' : FrBase.tcFr.allocs np = none := by
          unfold allocMapUnion at hExtNone'; rw [hCsNone'] at hExtNone'; exact hExtNone'
        have hDisj' : ∀ q, cs.bufLive q = none ∨ (FrBase.tcFr.allocs.insert np newCap) q = none :=
          fun q => by
            by_cases hqp : q = np
            · subst hqp; exact Or.inl hCsNone'
            · rw [AllocMap.insert_ne _ hqp]; exact hDisjBase q
        have hUnionEq' : allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert np newCap) =
            (allocMapUnion cs.bufLive FrBase.tcFr.allocs).insert np newCap := by
          funext q; unfold allocMapUnion; by_cases hqp : q = np
          · subst hqp; rw [hCsNone', AllocMap.insert_self, AllocMap.insert_self]
          · rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hqp]
        have hleMin : 8 * xs.length ≤ min capB (ncap <<< (3 : Nat)).toNat := by
          rw [hshl]; omega
        have hbs'Take : bs'.take (8 * xs.length) = bytesOf (t := i64) xs := by
          have h1 := congrArg (List.take (8 * xs.length)) hbs'Eq
          rw [List.take_take, List.take_take, Nat.min_eq_left hleMin] at h1
          exact h1.trans hbsTake
        have hm'Vec : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive (FrBase.tcFr.allocs.insert np newCap)) ⋆
            u64VecMem np newCap xs ⋆ Frest) m' := by
          rw [hUnionEq']
          have hconv : ∀ m0, bytes np bs' m0 → u64VecMem np newCap xs m0 := fun _ hb =>
            bytes_to_u64VecMem_s (by omega) (by omega) hbs'Len hbs'Take hb
          have h1 := sep_mono hconv (by fperm hm' : (bytes np bs' ⋆ _) m'); fperm h1
        let Fr' : SfAssemblyFrame :=
          ⟨FrBase.tcFr.pushAlloc np newCap (u64VecMem np newCap xs), FrBase.headPin⟩
        have hFr' : LkExtFramed Fr'.tcFr.allocs Fr'.tcFr.mem :=
          lkExtFramed_insert (fun mP hmP =>
            u64VecMem_pos_mem_s (by omega) (by omega) (by omega) hmP) hFrBase
        have hvf' : objVecFrameF sfAssemblyFrameOps FrBase np ncap xs Fr' := by
          refine ⟨?_, rfl⟩
          dsimp only [sfAssemblyFrameOps, objVecFrame, Fr']
          rw [ite_eq_right hnp0]
          exact ⟨hBaseNone', newCap, by omega, by omega, hleXs, rfl⟩
        refine hQ np m' (Or.inr ⟨hnp0, Fr', hvf', ⟨fvSt, R, ⟨hFr', dyn, cs, R_pin, ngPfx, ngIdx,
          pfxNm, hDisj', hSt, hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng,
          by dsimp only [Fr', TcFrame.pushAlloc, Frest] at hm'Vec ⊢; fperm hm'Vec⟩,
          fun h hh => ?_⟩⟩)
        rw [hHeadEq h hh]; dsimp only [Frest] at hm'Vec
        unfold lkTypeCheckerMem lkLocalCtxMem at hm'Vec; exact ⟨_, by fperm hm'Vec⟩

/-- **Struct 7/15 (`lk_tc_obj_vec_free`):** directly on `SfStrictTcInvH` / `SfStrictTcOwned` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_tcObjVecFree_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Δ lps k data size capB xs m} {Q : Post []}
    (hFrBase : LkExtFramed FrBase.tcFr.allocs FrBase.tcFr.mem)
    (hsz : size.toNat = xs.length)
    (hcase :
      (data = 0#64 ∧ xs = [] ∧ SfStrictTcInvH cfg Ψ H FrBase Δ lps k m) ∨
      (data ≠ 0#64 ∧ FrBase.tcFr.allocs data = none ∧ 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧
        0 < capB ∧
        SfStrictTcOwned cfg Ψ H
          ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB xs), FrBase.headPin⟩
          Δ lps k xs m))
    (hQ : ∀ H' m', SfStrictTcInvH cfg Ψ H' FrBase Δ lps k m' → Q () m') :
    sfFullCompiledTcEnv Ψ "lk_tc_obj_vec_free" t3 [] (cfg.base.rt, data, size, ()) m Q
      (fun _ _ _ _ => False) := by
  refine sfZeroAlg_tcObjVecFree_ok (H := H) (capB := capB) hsz ?_ fun H' m' hm' =>
    hQ H' m' (SfStrictTcInvH.of_assemblyCore hFrBase hm')
  rcases hcase with ⟨rfl, rfl, hm⟩ | ⟨hd0, hAnone, hcapGe, hcapLt, hcapPos, hm⟩
  · exact Or.inl ⟨rfl, rfl, hm.to_assemblyCore⟩
  · exact Or.inr ⟨hd0, hAnone, hcapGe, hcapLt, hcapPos, hFrBase, hm.to_assemblyCoreOwned.2⟩

/-- **Struct 8/15 (`lk_lctx_mk_cdecl_fresh`, with `LkLctxPushBagSafeH`!):** directly on
`SfStrictTcLctxInvH` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_mkCdeclFresh_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R Fr S Δ lps k cur bn nmN bd bi dE d' u m} {biE : LkBinderInfo} {Q : Post t1}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) (hst24 : cfg.base.st + 24#64 ≠ 0#64)
    (hm : SfStrictTcLctxInvH cfg Ψ fvSt ng H R Fr Δ lps k m)
    (hcur : ∃ Rcur, (cell64 (cfg.base.tc + 8#64) cur ⋆ Rcur) m)
    (hStuck : LkAllStuck H) (hfpS : LiveFootprint H S) (hScur : S cur)
    (hbn : LiveNameIn H bn nmN) (hd : LiveExprIn H bd dE) (hbi : bi = biE.toU8.setWidth 32)
    (hlc : UnivTcFullCicBase.lkExprLC dE)
    (hcoh : ∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE)
    (htr : TrExprS env lkenv lps Δ dE d') (hBu : InBound (u.eval v))
    (hAT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u))
    (hQ : ∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
          SfStrictTcLctxInvH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (cfg.base.tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxPushBagSafeH H' S cur cur' fv ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           SfStrictTcLctxInvH cfg Ψ
             (fun id => if id = fid then some (.cdecl dE) else fvSt id)
             (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
             ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False) :=
  sfZeroAlg_mkCdeclFresh_discharges_structAlgExt_post hMeta hst24 hm hcur hStuck hfpS hScur hbn hd
    hbi hlc hcoh htr hBu hAT hQ

/-- **Struct 9/15 (`lk_expr_instantiate1`):** directly on `SfStrictTcInvH` inside
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound! -/
theorem sfStrict_exprInstantiate1_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k ep vp eE vE m}
    {Q : Post t1}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H ep eE) (hv : LiveExprIn H vp vE)
    (hMd : lkExprMaxSubMDataDepth eE + lkMDataDepth vE ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [vE] false)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate1" t3 t1 (cfg.base.rt, ep, vp, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  exact sfZeroAlg_exprInstantiate1_ok hFr hm.to_assemblyCore he hv hMd fun r H' m' hle hm' hr =>
    hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr hm') hr

/-- **Struct 10/15 (`lk_expr_instantiate_rev`, `objVecFrameF` form):** directly on `SfStrictTcInvH`
inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound! -/
theorem sfStrict_instRev_objVec_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k e eE sz data cap ptrs substEs m} {Q : Post t1}
    (hvec : objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hsub : LkExprListLiveBvr H substEs ptrs)
    (hsz : sz.toNat = ptrs.length) (hfit8 : 8 * ptrs.length < 2 ^ 64)
    (hMd : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth substEs ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_rev" t4 t1 (cfg.base.rt, e, sz, data, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  have hLenS : substEs.length = sz.toNat := by
    rw [hsz]; exact lkExprListLiveBvr_length_s hsub
  rcases hvec with ⟨hvf, hFrEq⟩
  dsimp only [sfAssemblyFrameOps] at hvf hFrEq
  by_cases hd0 : data = 0#64
  · simp only [objVecFrame, hd0, ↓reduceIte] at hvf
    obtain ⟨rfl, rfl, hTcEq⟩ := hvf
    have hFrEqB : Fr = FrBase := by
      cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
      injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
    rw [hFrEqB] at hm hFr hQ
    have hMemEq : FrBase.tcFr.mem = (array64 data [] ⋆ FrBase.tcFr.mem) := by
      funext m0; simp [array64, emp_sep]
    have hFrameEq : (⟨⟨FrBase.tcFr.allocs, array64 data [] ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ :
        SfAssemblyFrame) = FrBase := by
      cases FrBase with | mk tc hp => cases tc; dsimp only at hMemEq ⊢; rw [← hMemEq]
    have hm1 : SfAssemblyInvHCore cfg Ψ H
        ⟨⟨FrBase.tcFr.allocs, array64 data [] ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m := by
      rw [hFrameEq]; exact hm.to_assemblyCore
    exact sfZeroAlg_exprInstantiateRev_ok (by rw [← hMemEq]; exact hFr) hm1 he hsub hLenS hfit8 hMd
      fun r H' m' hle hm' hr =>
        hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr (by rw [hFrameEq] at hm'; exact hm')) hr
  · simp only [objVecFrame, hd0, ↓reduceIte] at hvf
    obtain ⟨_, capB, _, _, _, hTcEq⟩ := hvf
    have hFrEq' : Fr = ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs),
        FrBase.headPin⟩ := by
      cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
      injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
    rw [hFrEq'] at hm hFr hQ
    let FrRest : SfAssemblyFrame :=
      ⟨⟨FrBase.tcFr.allocs.insert data capB,
        region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆
          FrBase.tcFr.mem⟩, FrBase.headPin⟩
    have hMemEq : (FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs)).mem =
        (array64 data ptrs ⋆ FrRest.tcFr.mem) := by
      funext m0; dsimp only [TcFrame.pushAlloc, u64VecMem, FrRest]; rw [sep_assoc]
    have hFrameEq : (⟨⟨FrRest.tcFr.allocs, array64 data ptrs ⋆ FrRest.tcFr.mem⟩, FrRest.headPin⟩ :
        SfAssemblyFrame) =
        ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs), FrBase.headPin⟩ := by
      dsimp only [FrRest] at hMemEq ⊢; rw [← hMemEq]; rfl
    have hm1 : SfAssemblyInvHCore cfg Ψ H
        ⟨⟨FrRest.tcFr.allocs, array64 data ptrs ⋆ FrRest.tcFr.mem⟩, FrRest.headPin⟩ Δ lps k m := by
      rw [hFrameEq]; exact hm.to_assemblyCore
    exact sfZeroAlg_exprInstantiateRev_ok (by dsimp only [FrRest]; rw [← hMemEq]; exact hFr)
      hm1 he hsub hLenS hfit8 hMd fun r H' m' hle hm' hr =>
        hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr (by rw [hFrameEq] at hm'; exact hm')) hr

/-- **Struct 11/15 (`lk_expr_instantiate_rev`, `u64VecFrameF` form):** directly on `SfStrictTcInvH`
inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!), with sharp Audit Fact 3 bound! -/
theorem sfStrict_instRev_u64Vec_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k e eE sz data ptrs substEs m} {Q : Post t1}
    (hvec : u64VecFrameF sfAssemblyFrameOps FrBase data ptrs Fr)
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (he : LiveExprIn H e eE) (hsub : LkExprListLiveBvr H substEs ptrs)
    (hsz : sz.toNat = ptrs.length) (hfit8 : 8 * ptrs.length < 2 ^ 64)
    (hMd : lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth substEs ≤ cfg.base.M)
    (hQ : ∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_rev" t4 t1 (cfg.base.rt, e, sz, data, ()) m Q
      (fun _ _ _ _ => False) := by
  have hFr := hm.to_extFramed
  have hLenS : substEs.length = sz.toNat := by
    rw [hsz]; exact lkExprListLiveBvr_length_s hsub
  rcases hvec with ⟨hvf, hFrEq⟩
  dsimp only [sfAssemblyFrameOps] at hvf hFrEq
  by_cases hd0 : data = 0#64
  · simp only [u64VecFrame, hd0, ↓reduceIte] at hvf
    obtain ⟨rfl, hTcEq⟩ := hvf
    have hFrEqB : Fr = FrBase := by
      cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
      injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
    rw [hFrEqB] at hm hFr hQ
    have hMemEq : FrBase.tcFr.mem = (array64 data [] ⋆ FrBase.tcFr.mem) := by
      funext m0; simp [array64, emp_sep]
    have hFrameEq : (⟨⟨FrBase.tcFr.allocs, array64 data [] ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ :
        SfAssemblyFrame) = FrBase := by
      cases FrBase with | mk tc hp => cases tc; dsimp only at hMemEq ⊢; rw [← hMemEq]
    have hm1 : SfAssemblyInvHCore cfg Ψ H
        ⟨⟨FrBase.tcFr.allocs, array64 data [] ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ Δ lps k m := by
      rw [hFrameEq]; exact hm.to_assemblyCore
    exact sfZeroAlg_exprInstantiateRev_ok (by rw [← hMemEq]; exact hFr) hm1 he hsub hLenS hfit8 hMd
      fun r H' m' hle hm' hr =>
        hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr (by rw [hFrameEq] at hm'; exact hm')) hr
  · simp only [u64VecFrame, hd0, ↓reduceIte] at hvf
    obtain ⟨_, capB, _, _, hTcEq⟩ := hvf
    have hFrEq' : Fr = ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs),
        FrBase.headPin⟩ := by
      cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
      injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
    rw [hFrEq'] at hm hFr hQ
    let FrRest : SfAssemblyFrame :=
      ⟨⟨FrBase.tcFr.allocs.insert data capB,
        region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆
          FrBase.tcFr.mem⟩, FrBase.headPin⟩
    have hMemEq : (FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs)).mem =
        (array64 data ptrs ⋆ FrRest.tcFr.mem) := by
      funext m0; dsimp only [TcFrame.pushAlloc, u64VecMem, FrRest]; rw [sep_assoc]
    have hFrameEq : (⟨⟨FrRest.tcFr.allocs, array64 data ptrs ⋆ FrRest.tcFr.mem⟩, FrRest.headPin⟩ :
        SfAssemblyFrame) =
        ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs), FrBase.headPin⟩ := by
      dsimp only [FrRest] at hMemEq ⊢; rw [← hMemEq]; rfl
    have hm1 : SfAssemblyInvHCore cfg Ψ H
        ⟨⟨FrRest.tcFr.allocs, array64 data ptrs ⋆ FrRest.tcFr.mem⟩, FrRest.headPin⟩ Δ lps k m := by
      rw [hFrameEq]; exact hm.to_assemblyCore
    exact sfZeroAlg_exprInstantiateRev_ok (by dsimp only [FrRest]; rw [← hMemEq]; exact hFr)
      hm1 he hsub hLenS hfit8 hMd fun r H' m' hle hm' hr =>
        hQ r H' m' hle (SfStrictTcInvH.of_assemblyCore hFr (by rw [hFrameEq] at hm'; exact hm')) hr

/-- **Struct 12/15 (`lk_tc_mk_app_slice`, `objVecFrameF` form):** directly on
`SfStrictTcOwned [fn]` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_structMkAppSlice_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k fn fnE data cap sz ptrs m} {argEs : List LkExpr} {Q : Post t1}
    (hvec : objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr)
    (hm : SfStrictTcOwned cfg Ψ H Fr Δ lps k [fn] m)
    (hfn : LiveExprIn H fn fnE) (hsz : sz.toNat = ptrs.length)
    (hlen : ptrs.length = argEs.length)
    (hargs : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi)))
    (hfit8 : 8 * ptrs.length < 2 ^ 64)
    (hQ : ∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (argEs.foldl .app fnE)) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_mk_app_slice" t5 t1 (cfg.base.rt, fn, data, 0#64, sz, ()) m Q
      (fun _ _ _ _ => False) := by
  have hSpineEq : lkMkAppSpine fnE ((argEs.drop (0#64 : BitVec 64).toNat).take sz.toNat) =
      argEs.foldl .app fnE := by
    rw [show (0#64 : BitVec 64).toNat = 0 from rfl, List.drop_zero,
      List.take_of_length_le (by omega)]; rfl
  obtain ⟨hFr, hmC⟩ := hm.to_assemblyCoreOwned
  rcases hvec with ⟨hvf, hFrEq⟩
  dsimp only [sfAssemblyFrameOps] at hvf hFrEq
  by_cases hd0 : data = 0#64
  · simp only [objVecFrame, hd0, ↓reduceIte] at hvf
    obtain ⟨rfl, rfl, hTcEq⟩ := hvf
    have hFrEqB : Fr = FrBase := by
      cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
      injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
    rw [hFrEqB] at hmC hFr hQ
    have hMemEq : FrBase.tcFr.mem = (array64 data [] ⋆ FrBase.tcFr.mem) := by
      funext m0; simp [array64, emp_sep]
    have hFrameEq : (⟨⟨FrBase.tcFr.allocs, array64 data [] ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩ :
        SfAssemblyFrame) = FrBase := by
      cases FrBase with | mk tc hp => cases tc; dsimp only at hMemEq ⊢; rw [← hMemEq]
    have hm1 : SfAssemblyCoreOwned cfg Ψ H
        ⟨⟨FrBase.tcFr.allocs, array64 data [] ⋆ FrBase.tcFr.mem⟩, FrBase.headPin⟩
        Δ lps k [fn] m := by rw [hFrameEq]; exact hmC
    exact sfZeroAlg_tcMkAppSlice_ok (by rw [← hMemEq]; exact hFr) hm1 hfn hlen hargs
      (by simp [hsz]) hfit8 fun r H' m' hm' hr =>
        hQ r H' m' (SfStrictTcInvH.of_assemblyCore hFr (by rw [hFrameEq] at hm'; exact hm'))
          (fun hr0 => let ⟨hle, hL⟩ := hr hr0; ⟨hle, hSpineEq ▸ hL⟩)
  · simp only [objVecFrame, hd0, ↓reduceIte] at hvf
    obtain ⟨_, capB, _, _, _, hTcEq⟩ := hvf
    have hFrEq' : Fr = ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs),
        FrBase.headPin⟩ := by
      cases Fr; cases FrBase; dsimp only at hTcEq hFrEq
      injection hFrEq with _ hhp; subst hTcEq; subst hhp; rfl
    rw [hFrEq'] at hmC hFr hQ
    let FrRest : SfAssemblyFrame :=
      ⟨⟨FrBase.tcFr.allocs.insert data capB,
        region (data + BitVec.ofNat 64 (8 * ptrs.length)) (capB - 8 * ptrs.length) ⋆
          FrBase.tcFr.mem⟩, FrBase.headPin⟩
    have hMemEq : (FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs)).mem =
        (array64 data ptrs ⋆ FrRest.tcFr.mem) := by
      funext m0; dsimp only [TcFrame.pushAlloc, u64VecMem, FrRest]; rw [sep_assoc]
    have hFrameEq : (⟨⟨FrRest.tcFr.allocs, array64 data ptrs ⋆ FrRest.tcFr.mem⟩, FrRest.headPin⟩ :
        SfAssemblyFrame) =
        ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB ptrs), FrBase.headPin⟩ := by
      dsimp only [FrRest] at hMemEq ⊢; rw [← hMemEq]; rfl
    have hm1 : SfAssemblyCoreOwned cfg Ψ H
        ⟨⟨FrRest.tcFr.allocs, array64 data ptrs ⋆ FrRest.tcFr.mem⟩, FrRest.headPin⟩
        Δ lps k [fn] m := by rw [hFrameEq]; exact hmC
    exact sfZeroAlg_tcMkAppSlice_ok (by dsimp only [FrRest]; rw [← hMemEq]; exact hFr)
      hm1 hfn hlen hargs (by simp [hsz]) hfit8 fun r H' m' hm' hr =>
        hQ r H' m' (SfStrictTcInvH.of_assemblyCore hFr (by rw [hFrameEq] at hm'; exact hm'))
          (fun hr0 => let ⟨hle, hL⟩ := hr hr0; ⟨hle, hSpineEq ▸ hL⟩)

/-- **Struct 13/15a (`lk_lctx_mk_lambda`, fast `LkExprBindFastOk` path, `0` callee hyps!):**
directly on `SfStrictTcLctxInvH` inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`!)! -/
theorem sfStrict_lctxMkLambda_fast_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt ng H R Fr Δ Δn lps k num fvars r ptrs rE r' m}
    {fids : List LkName} {doms : List VExpr} {Q : Post t1}
    (hm : SfStrictTcLctxInvH cfg Ψ fvSt ng H R Fr Δn lps k m)
    (harr : ∀ m', Fr.tcFr.mem m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64) (hnum : num.toNat = ptrs.length)
    (hfit : ptrs.length * 8 < 2 ^ 64) (hlen : ptrs.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega))))
    (hfvReach : ∀ p ∈ ptrs, sfRcReach cfg H R p) (hpush : VLCtxPushFVars Δ fids doms Δn)
    (hr : LiveExprIn H r rE) (hlc : UnivTcFullCicBase.lkExprLC rE) (hdomR : LkExprBindFastOk rE)
    (hdomAll : ∀ p e, LiveExprIn H p e →
      (∃ dp idxp fidp unp bi fid, fid ∈ fids ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp fid) → LkExprBindFastOk e)
    (htr : TrExprS env lkenv lps Δn rE r')
    (hQ : ∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcLctxInvH cfg Ψ fvSt ng H' (if lam = 0#64 then R else rcAdd1 R lam)
        ⟨Fr.tcFr, none⟩ Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ UnivTcFullCicBase.lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  sfZeroAlg_lctxMkLambda_fast_ok hm harr hnum0 hnum hfit hlen hrel hfvReach hpush hr hlc hdomR
    hdomAll htr hQ

/-- **Struct 13/15b (`lk_lctx_mk_lambda`, general `LkAlgExprBindCallees`):** parameterized ONLY on
`LkAlgExprBindCallees` (discharged on `main` by `SF-E5-RemExtKill`)! -/
theorem sfStrict_lctxMkLambda_gen_wp (Γ : Env) {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv}
    {Dom : LkExpr → Prop}
    {absSpec : Spec [i64, i64, i64, i64, i64] [i64]}
    {hasBVarSpec : Spec [i64, i64, i64] [i32]}
    {lowSpec : Spec [i64, i64, i64, i64] [i64]}
    (hc : LkAlgExprBindCallees cfg Ψ Dom absSpec hasBVarSpec lowSpec)
    (hBind : Γ.Has "lk_lctx_mk_binding" (lkLctxMkBindingExtSpec absSpec hasBVarSpec lowSpec))
    {fvSt ng H R Fr Δ Δn lps k num fvars r ptrs rE r' m}
    {fids : List LkName} {doms : List VExpr} {Q : Post t1}
    (hm : SfStrictTcLctxInvH cfg Ψ fvSt ng H R Fr Δn lps k m)
    (harr : ∀ m', Fr.tcFr.mem m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m')
    (hnum0 : num ≠ 0#64 → fvars ≠ 0#64) (hnum : num.toNat = ptrs.length)
    (hfit : ptrs.length * 8 < 2 ^ 64) (hlen : ptrs.length = fids.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega))))
    (hfvReach : ∀ p ∈ ptrs, sfRcReach cfg H R p) (hpush : VLCtxPushFVars Δ fids doms Δn)
    (hr : LiveExprIn H r rE) (hlc : UnivTcFullCicBase.lkExprLC rE) (hdomR : Dom rE)
    (hdomAll : ∀ p e, LiveExprIn H p e →
      (∃ dp idxp fidp unp bi fid, fid ∈ fids ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp fid) → Dom e)
    (htr : TrExprS env lkenv lps Δn rE r')
    (hQ : ∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcLctxInvH cfg Ψ fvSt ng H' (if lam = 0#64 then R else rcAdd1 R lam)
        ⟨Fr.tcFr, none⟩ Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ UnivTcFullCicBase.lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') :
    Func.wp Γ lk_lctx_mk_lambda.body
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False) :=
  sfZeroAlg_lctxMkLambda_gen_wp Γ hc hBind hm harr hnum0 hnum hfit hlen hrel hfvReach hpush hr hlc
    hdomR hdomAll htr hQ

/-- **Struct 14/15 (`lk_lctx_validate_fvars`, 100% VERBATIM on bare `SfStrictTcInvH` +
`objVecFrameF`!):** real compiled `lk_lctx_validate_fvars` directly in `sfFullCompiledTcEnv Ψ`
with **ZERO `LkNameGenModel`, ZERO `Γrem`, ZERO extra hyps**! -/
theorem sfStrict_lctxValidateFvars_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ H FrBase Fr Δ lps k num fvars cap ptrs m} {Q : Post [i32]}
    (hvec : objVecFrameF sfAssemblyFrameOps FrBase fvars cap ptrs Fr)
    (hnum : num.toNat = ptrs.length)
    (hrel : ∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H ptrs[i] (.fvar fid))
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (hQ : ∀ ok m', SfStrictTcInvH cfg Ψ H Fr Δ lps k m' → Q (ok, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" t3 [i32]
      (cfg.base.tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False) := by
  have hmOrig := hm
  have hinv := hm.to_liveHeapInv
  have hwfH := hm.to_heapWf
  obtain ⟨_, _, ⟨_, dyn, _, _, _, _, _, _, hSt, _, _, _, hndV, hch, _, _, _, hmem⟩, _⟩ := hm
  apply (sfFullCompiledTcEnv_algLctx Ψ).2.2.1
  dsimp only [lkLctxValidateFvarsSpec]
  rw [ite_eq_right cfg.base.tc8Ne]
  by_cases hnum0 : num = 0#64
  · rw [ite_eq_left hnum0]; exact hQ 1#32 m hmOrig
  · rw [ite_eq_right hnum0]
    by_cases hfv0 : fvars = 0#64
    · rw [ite_eq_left hfv0]; exact hQ 0#32 m hmOrig
    · rw [ite_eq_right hfv0]
      rcases hvec with ⟨hvf, hFrEq⟩
      dsimp only [sfAssemblyFrameOps] at hvf hFrEq
      simp only [objVecFrame, hfv0, ↓reduceIte] at hvf
      obtain ⟨_, capB, hcapGe, hcapLt, hlenCap, hTcEq⟩ := hvf
      have hfit : ptrs.length * 8 < 2 ^ 64 := by omega
      have harr : ∃ Rf, (array64 fvars ptrs ⋆ Rf) m := by
        rw [hTcEq] at hmem; dsimp only [TcFrame.pushAlloc, u64VecMem] at hmem
        exact ⟨_, by fperm hmem⟩
      obtain ⟨Rf, hRf⟩ := harr
      refine ⟨ptrs, Rf, hnum.symm, hfit, hRf, ?_⟩
      obtain ⟨nodes, hchainAt, _⟩ := liveVLCtxChainWfCastB_to_chainAt_full hinv hndV hch
      have hlcMem : ∃ Rctx,
          (lkLocalCtxMem (cfg.base.tc + 8#64) dyn.head dyn.numIdx cfg.base.pool ⋆ Rctx) m := by
        unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
      obtain ⟨Rctx, hRctx⟩ := hlcMem
      have hnatCompat := lkNatPairCompat_of_liveHeapInv hinv hSt.2.2.1.1
      have hnmDet := lkNameMemAt_det_of_wf (m := m) hwfH
      suffices ∀ (ps : List (BitVec 64)),
          (∀ p ∈ ps, ∃ fid, LiveExprIn H p (.fvar fid)) →
          lkLctxValidateFvarsList (cfg.base.tc + 8#64) ps m Q by
        exact this ptrs fun p hp => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hp; exact hrel i hi
      intro ps; induction ps with
      | nil => intro _; exact hQ 1#32 m hmOrig
      | cons p rest ih =>
        intro hall
        obtain ⟨fid, hp⟩ := hall p List.mem_cons_self
        dsimp only [lkLctxValidateFvarsList, lkLctxFindDeclFvarSpec]
        have hpP := liveExpr_ptr_props hp
        have hnotBad : ¬ (cfg.base.tc + 8#64 = 0#64 ∨ p = 0#64 ∨ isTaggedScalar p = true) := by
          intro h; rcases h with h0 | h1 | h2
          · exact cfg.base.tc8Ne h0
          · exact hpP.1 h1
          · rw [hpP.2.1] at h2; cases h2
        rw [ite_eq_right hnotBad]
        rcases hp with ⟨fidp, hc, hfid⟩
        obtain ⟨hdr, F0, htag, _, _, hmE⟩ := liveCtor_sep hinv hc
        have htag1 : hdr.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htag)
        refine ⟨hdr, _, by fperm hmE, ?_⟩
        rw [ite_eq_right (by rw [htag1]; decide)]
        obtain ⟨F1, hfidCell⟩ := liveCtor_field_cell64 hinv hc (i := 0) (by simp)
        refine ⟨fidp, F1, hfidCell, ?_⟩
        dsimp only [lkLctxFindDeclSpec]
        rw [ite_eq_right (fun h => h.elim cfg.base.tc8Ne (liveNameIn_ne_zero_f hfid))]
        refine ⟨LiveNatIn H, fid, dyn.head, dyn.numIdx, cfg.base.pool, nodes, Rctx,
          hnatCompat, hnmDet, liveNameIn_to_lkNameMemAt hinv hfid, hRctx, hchainAt, ?_⟩
        by_cases hd0 : lkLctxChainLookup fid.hash fid nodes = 0#64
        · rw [ite_eq_left hd0]; exact hQ 0#32 m hmOrig
        · rw [ite_eq_right hd0]
          exact ih fun q hq => hall q (List.mem_cons_of_mem _ hq)

/-! ## 2. Bundled `15/15` `SfStrictStructAlgDischarged` + Master `47/47` (`51/51`) Zero-`Γrem`
Certificate & Lift into `725`-Fn `sfMasterTcCbClosedEnv` -/

/-- **Complete `15/15` Zero-`Γrem` Discharge of `SfAssemblyStructAlgExt`** directly on
`SfStrictTcInvH` / `SfStrictTcOwned` / `SfStrictTcLctxInvH` inside `sfFullCompiledTcEnv Ψ` (`0`
mocks, `0` `Env.override`, `0` `Γrem`!)! -/
structure SfStrictStructAlgDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  mkBvar_ok : ∀ H Fr Δ lps k bx n m (Q : Post t1), SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    LiveNatIn H bx n → isTaggedScalar bx = true →
    (∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (.bvar n)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_bvar" t2 t1 (cfg.base.rt, bx, ()) m Q (fun _ _ _ _ => False)
  mkApp_ok : ∀ fvSt H R Fr Δ lps k f a fE aE m (Q : Post t1),
    SfStrictTcInvHAt cfg Ψ fvSt H (rcAdd1 (rcAdd1 R a) f) Fr Δ lps k m →
    LiveExprIn H f fE → LiveExprIn H a aE →
    (∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ H r = none ∧ LiveExprIn H' r (.app fE aE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_app" t3 t1 (cfg.base.rt, f, a, ()) m Q (fun _ _ _ _ => False)
  mkLam_ok : ∀ H Fr Δ lps k bn bd body bi nm dE bE biE m (Q : Post t1),
    SfStrictTcOwned cfg Ψ H Fr Δ lps k [bn, bd, body] m →
    LiveNameIn H bn nm → LiveExprIn H bd dE → LiveExprIn H body bE → bi = biE.toU8.setWidth 32 →
    (∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.lam nm dE bE biE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_lam" [i64, i64, i64, i64, i32] t1
      (cfg.base.rt, bn, bd, body, bi, ()) m Q (fun _ _ _ _ => False)
  mkProj_ok : ∀ H Fr Δ lps k sn idx e snN idxN eE m (Q : Post t1),
    SfStrictTcOwned cfg Ψ H Fr Δ lps k [sn, idx, e] m →
    LiveNameIn H sn snN → LiveNatIn H idx idxN → LiveExprIn H e eE →
    (∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (.proj snN idxN eE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_mk_proj" t4 t1 (cfg.base.rt, sn, idx, e, ()) m Q
      (fun _ _ _ _ => False)
  mkDontCare_ok : ∀ H Fr Δ lps k m (Q : Post t1), SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    (∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r lkDontCareExpr ∧ UnivTcFullCicBase.lkExprLC lkDontCareExpr) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_mk_dont_care" t1 t1 (cfg.base.rt, ()) m Q (fun _ _ _ _ => False)
  u64VecAlloc_grow_ok : ∀ H FrBase Fr Δ lps k data cap ncap xs m (Q : Post t1),
    LkExtFramed FrBase.tcFr.allocs FrBase.tcFr.mem →
    objVecFrameF sfAssemblyFrameOps FrBase data cap xs Fr → (data ≠ 0#64 → cap ≠ 0#64) →
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → ncap ≠ 0#64 → xs.length ≤ ncap.toNat →
    8 * ncap.toNat < 2 ^ 64 →
    (∀ raw m',
      ((raw = 0#64 ∧ SfStrictTcInvH cfg Ψ H Fr Δ lps k m') ∨
       (raw ≠ 0#64 ∧ ∃ Fr', objVecFrameF sfAssemblyFrameOps FrBase raw ncap xs Fr' ∧
         SfStrictTcInvH cfg Ψ H Fr' Δ lps k m')) → Q (raw, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_u64_vec_alloc" t3 t1 (cfg.base.rt, data, ncap, ()) m Q
      (fun _ _ _ _ => False)
  objVecFree_ok : ∀ H FrBase Δ lps k data size capB xs m (Q : Post []),
    LkExtFramed FrBase.tcFr.allocs FrBase.tcFr.mem → size.toNat = xs.length →
    ((data = 0#64 ∧ xs = [] ∧ SfStrictTcInvH cfg Ψ H FrBase Δ lps k m) ∨
     (data ≠ 0#64 ∧ FrBase.tcFr.allocs data = none ∧ 8 * xs.length ≤ capB ∧ capB < 2 ^ 64 ∧
       0 < capB ∧
       SfStrictTcOwned cfg Ψ H
         ⟨FrBase.tcFr.pushAlloc data capB (u64VecMem data capB xs), FrBase.headPin⟩
         Δ lps k xs m)) →
    (∀ H' m', SfStrictTcInvH cfg Ψ H' FrBase Δ lps k m' → Q () m') →
    sfFullCompiledTcEnv Ψ "lk_tc_obj_vec_free" t3 [] (cfg.base.rt, data, size, ()) m Q
      (fun _ _ _ _ => False)
  mkCdeclFresh_ok : ∀ fvSt ng H R Fr S Δ lps k cur bn nmN bd bi dE d' u m (biE : LkBinderInfo)
      (Q : Post t1),
    SfUnifiedCicMeta InBound bud env oc lkenv → cfg.base.st + 24#64 ≠ 0#64 →
    SfStrictTcLctxInvH cfg Ψ fvSt ng H R Fr Δ lps k m →
    (∃ Rcur, (cell64 (cfg.base.tc + 8#64) cur ⋆ Rcur) m) →
    LkAllStuck H → LiveFootprint H S → S cur → LiveNameIn H bn nmN →
    LiveExprIn H bd dE → bi = biE.toU8.setWidth 32 → UnivTcFullCicBase.lkExprLC dE →
    (∀ pref, VLCtx.FVarsNodup (pref ++ Δ.entries) →
      TrExprCohSub InBound bud env oc lkenv lps v ⟨pref ++ Δ.entries⟩ dE) →
    TrExprS env lkenv lps Δ dE d' → InBound (u.eval v) →
    HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx d' (.sort u) →
    (∀ fv H' m', BorrowStepH S H H' →
      ((fv = 0#64 ∧ ∃ ng', (ng' = ng ∨ ng' = (lkNgenNextPure ng).2) ∧
          SfStrictTcLctxInvH cfg Ψ fvSt ng' H' R ⟨Fr.tcFr, none⟩ Δ lps k m') ∨
       (fv ≠ 0#64 ∧ FreshOwnedH H H' S fv ∧
         ∃ cur' R' fid, (cell64 (cfg.base.tc + 8#64) cur' ⋆ R') m' ∧ LkLiveObjAtH H' cur' ∧
           HeapReach H' (fun p => p = cur') cur ∧
           (cur' = cur ∨ ¬ HeapReach H' (fun p => S p ∨ p = fv) cur') ∧
           LkLctxPushBagSafeH H' S cur cur' fv ∧
           vLCtxFreshFVar Δ fid ∧ LiveExprIn H' fv (.fvar fid) ∧
           SfStrictTcLctxInvH cfg Ψ
             (fun id => if id = fid then some (.cdecl dE) else fvSt id)
             (lkNgenNextPure ng).2 H' (rcAdd1 R fv)
             ⟨Fr.tcFr, none⟩ (Δ.pushLam (some fid) d') lps k m')) → Q (fv, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, cfg.base.st + 24#64, bn, bd, bi, ()) m Q
      (fun _ _ _ _ => False)
  inst1_ok : ∀ H Fr Δ lps k ep vp eE vE m (Q : Post t1),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveExprIn H ep eE → LiveExprIn H vp vE →
    lkExprMaxSubMDataDepth eE + lkMDataDepth vE ≤ cfg.base.M →
    (∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 [vE] false)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate1" t3 t1 (cfg.base.rt, ep, vp, ()) m Q
      (fun _ _ _ _ => False)
  instRev_objVec_ok : ∀ H FrBase Fr Δ lps k e eE sz data cap ptrs substEs m (Q : Post t1),
    objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr →
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveExprIn H e eE → LkExprListLiveBvr H substEs ptrs →
    sz.toNat = ptrs.length → 8 * ptrs.length < 2 ^ 64 →
    lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth substEs ≤ cfg.base.M →
    (∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_rev" t4 t1 (cfg.base.rt, e, sz, data, ()) m Q
      (fun _ _ _ _ => False)
  instRev_u64Vec_ok : ∀ H FrBase Fr Δ lps k e eE sz data ptrs substEs m (Q : Post t1),
    u64VecFrameF sfAssemblyFrameOps FrBase data ptrs Fr →
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveExprIn H e eE → LkExprListLiveBvr H substEs ptrs →
    sz.toNat = ptrs.length → 8 * ptrs.length < 2 ^ 64 →
    lkExprMaxSubMDataDepth eE + lkListMaxMDataDepth substEs ≤ cfg.base.M →
    (∀ r H' m', H ⊆_heap H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiatePure 0 substEs true)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_rev" t4 t1 (cfg.base.rt, e, sz, data, ()) m Q
      (fun _ _ _ _ => False)
  mkAppSlice_ok : ∀ H FrBase Fr Δ lps k fn fnE data cap sz ptrs (argEs : List LkExpr) m
      (Q : Post t1),
    objVecFrameF sfAssemblyFrameOps FrBase data cap ptrs Fr →
    SfStrictTcOwned cfg Ψ H Fr Δ lps k [fn] m → LiveExprIn H fn fnE → sz.toNat = ptrs.length →
    (hlen : ptrs.length = argEs.length) →
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (argEs[i]'(hlen ▸ hi))) →
    8 * ptrs.length < 2 ^ 64 →
    (∀ r H' m', SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveExprIn H' r (argEs.foldl .app fnE)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_mk_app_slice" t5 t1 (cfg.base.rt, fn, data, 0#64, sz, ()) m Q
      (fun _ _ _ _ => False)
  lctxMkLambda_fast_ok : ∀ fvSt ng H R Fr Δ Δn lps k num fvars r ptrs fids doms rE r' m
      (Q : Post t1),
    SfStrictTcLctxInvH cfg Ψ fvSt ng H R Fr Δn lps k m →
    (∀ m', Fr.tcFr.mem m' → ∃ Rf, (array64 fvars ptrs ⋆ Rf) m') →
    (num ≠ 0#64 → fvars ≠ 0#64) → num.toNat = ptrs.length → ptrs.length * 8 < 2 ^ 64 →
    (hlen : ptrs.length = fids.length) →
    (∀ (i : Nat) (hi : i < ptrs.length), LiveExprIn H ptrs[i] (.fvar (fids[i]'(by omega)))) →
    (∀ p ∈ ptrs, sfRcReach cfg H R p) → VLCtxPushFVars Δ fids doms Δn →
    LiveExprIn H r rE → UnivTcFullCicBase.lkExprLC rE → LkExprBindFastOk rE →
    (∀ p e, LiveExprIn H p e →
      (∃ dp idxp fidp unp bi fid, fid ∈ fids ∧
        LkTwoZoneCtor H LkPersistMap.empty dp 0 [idxp, fidp, unp, p] [bi] ∧
        LiveNameIn H fidp fid) → LkExprBindFastOk e) →
    TrExprS env lkenv lps Δn rE r' →
    (∀ lam H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictTcLctxInvH cfg Ψ fvSt ng H' (if lam = 0#64 then R else rcAdd1 R lam)
        ⟨Fr.tcFr, none⟩ Δn lps k m' →
      (lam ≠ 0#64 → ∃ lamE, LiveExprIn H' lam lamE ∧ UnivTcFullCicBase.lkExprLC lamE ∧
        TrExprS env lkenv lps Δ lamE (VExpr.lams doms r') ∧
        ((∀ p e, LiveExprIn H p e → lkExprNoProj e) →
          denVOfHC InBound bud env oc lkenv lps v H' Δ lam (VExpr.lams doms r'))) →
      Q (lam, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_mk_lambda" [i64, i64, i64, i64, i64, i32] t1
      (cfg.base.rt, cfg.base.tc + 8#64, num, fvars, r, 0#32, ()) m Q (fun _ _ _ _ => False)
  lctxValidateFvars_ok : ∀ H FrBase Fr Δ lps k num fvars cap ptrs m (Q : Post [i32]),
    objVecFrameF sfAssemblyFrameOps FrBase fvars cap ptrs Fr → num.toNat = ptrs.length →
    (∀ (i : Nat) (hi : i < ptrs.length), ∃ fid, LiveExprIn H ptrs[i] (.fvar fid)) →
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    (∀ ok m', SfStrictTcInvH cfg Ψ H Fr Δ lps k m' → Q (ok, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_lctx_validate_fvars" t3 [i32]
      (cfg.base.tc + 8#64, num, fvars, ()) m Q (fun _ _ _ _ => False)
  instLparams_ok : ∀ fvSt H R Fr Δ lps k e eE lpsP lps0 usP us m (Q : Post t1),
    eE.BVarRangeBounded → SfStrictPolyInstBridge cfg Ψ →
    SfStrictTcInvHAt cfg Ψ fvSt H R Fr Δ lps k m →
    LiveExprIn H e eE → LiveLpsIn H lpsP lps0 → LiveLevelsIn H usP us →
    (∀ r H' m', H ⊆_heap H' →
      SfStrictTcInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → LiveExprIn H' r (eE.instantiateLParamsPure lps0 us)) → Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_expr_instantiate_lparams" t5 t1
      (cfg.base.rt, cfg.base.pool, e, lpsP, usP, ()) m Q (fun _ _ _ _ => False)

/-- Direct `0`-`Γrem` assembly of ALL `15/15` `SfAssemblyStructAlgExt` functions on
`sfFullCompiledTcEnv Ψ`! -/
theorem sfStrict_structAlgDischarged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictStructAlgDischarged cfg Ψ where
  mkBvar_ok := fun _ _ _ _ _ _ _ _ _ => sfStrict_exprMkBVar_ok
  mkApp_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkApp_owned_ok
  mkLam_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkLam_owned_ok
  mkProj_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprMkProj_owned_ok
  mkDontCare_ok := fun _ _ _ _ _ _ _ => sfStrict_tcMkDontCare_ok
  u64VecAlloc_grow_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_u64VecAlloc_grow_ok
  objVecFree_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_tcObjVecFree_ok
  mkCdeclFresh_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ biE _ =>
    sfStrict_mkCdeclFresh_ok (biE := biE)
  inst1_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprInstantiate1_ok
  instRev_objVec_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_instRev_objVec_ok
  instRev_u64Vec_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_instRev_u64Vec_ok
  mkAppSlice_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_structMkAppSlice_ok
  lctxMkLambda_fast_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_lctxMkLambda_fast_ok
  lctxValidateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_lctxValidateFvars_ok
  instLparams_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_exprInstLparams_ok

/-- **Master `47/47` (`51/51`) Zero-`Γrem` Strict Bridge Certificate (`SfStrictAll47Discharged`):**
bundles ALL four discharged extern boundaries simultaneously on `SfStrictTcInvH` +
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` mocks, `0` `Env.override`):
- `16/16` `SfStrictCicRcDischarged` (`SfAssemblyCicRcBoundary`),
- `2/2` `SfStrictDeltaAlgDischarged` (`SfAssemblyDeltaAlgExt`) + `15/15` `TcDeltaLowerOpsCastH`,
- `18/18` `SfStrictWhnfAlgDischarged` (`14/14` `SfZeroAlgWhnfRemExt` + `4/4` verbatim `AlgNatRec`),
- `15/15` `SfStrictStructAlgDischarged` (`SfAssemblyStructAlgExt`)! -/
structure SfStrictAll47Discharged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  cic : SfStrictCicRcDischarged cfg Ψ
  delta : SfStrictDeltaAlgDischarged cfg Ψ
  deltaOps : TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
    (SfStrictTcInvH cfg Ψ) (sfFullCompiledTcEnv Ψ)
  whnf : SfStrictWhnfAlgDischarged cfg Ψ
  struct : SfStrictStructAlgDischarged cfg Ψ

/-- **Master `47/47` (`51/51`) Zero-`Γrem` Assembly** directly on `sfFullCompiledTcEnv Ψ`! -/
theorem sfStrict_all47_discharged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfStrictAll47Discharged cfg Ψ where
  cic := sfStrict_cicRcDischarged_of_fullCompiled cfg Ψ hMeta
  delta := sfStrict_deltaAlgDischarged_of_fullCompiled cfg Ψ
  deltaOps := sfStrict_tcDeltaLowerOpsCastH_of_compiled cfg Ψ
  whnf := sfStrict_whnfAlgDischarged_of_fullCompiled cfg Ψ
  struct := sfStrict_structAlgDischarged_of_fullCompiled cfg Ψ

/-- **Zero-Shadowing Unconditional Lift into `725`-Fn `sfMasterTcCbClosedEnv ro Ψ`:**
EVERY call discharged in `sfFullCompiledTcEnv Ψ` (ALL `47/47` (`51/51`) entries of
`SfStrictAll47Discharged`!) embeds unshadowed into the closed `725`-fn real compiled C0 environment
`sfMasterTcCbClosedEnv ro Ψ` (`Γrem := sfMasterBotRemEnv`, `0` mocks, `0` `Env.override`,
`0` `Γtop`!)! -/
theorem sfStrict_lift_masterCbClosed (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ) :=
  sfFullCompiledTcEnv_sub_master ro Ψ hΨM sfMasterBotRemEnv

/-- **Master `47/47` (`51/51`) Zero-Mock `725`-Fn Soundness Certificate:**
combines `SfStrictAll47Discharged cfg Ψ`, the unshadowed `EnvSub` embedding into
`sfMasterTcCbClosedEnv ro Ψ`, AND closed `725`-fn `Func.wpRoInd` soundness
(`sfMasterTcCbEnv_sound`) in ONE top-level theorem (`0` `Γrem`, `0` mocks, `0` `Γtop`)! -/
theorem sfStrict_all47_masterCbClosed_certified {InBound bud env oc lkenv v okV}
    (ro : RoState) (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs))
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv) :
    SfStrictAll47Discharged cfg Ψ ∧
    EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbClosedEnv ro Ψ) ∧
    (∀ nm as bs xs m Q X,
      sfMasterTcCbClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X) :=
  ⟨sfStrict_all47_discharged_of_fullCompiled cfg Ψ hMeta,
   sfStrict_lift_masterCbClosed ro Ψ hΨM,
   sfMasterTcCbEnv_sound ro Ψ hΨM⟩

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_exprMkBVar_ok
#assert_std3 sfStrict_exprMkLam_owned_ok
#assert_std3 sfStrict_tcMkDontCare_ok
#assert_std3 sfStrict_u64VecAlloc_grow_ok
#assert_std3 sfStrict_tcObjVecFree_ok
#assert_std3 sfStrict_mkCdeclFresh_ok
#assert_std3 sfStrict_exprInstantiate1_ok
#assert_std3 sfStrict_instRev_objVec_ok
#assert_std3 sfStrict_instRev_u64Vec_ok
#assert_std3 sfStrict_structMkAppSlice_ok
#assert_std3 sfStrict_lctxMkLambda_fast_ok
#assert_std3 sfStrict_lctxMkLambda_gen_wp
#assert_std3 sfStrict_lctxValidateFvars_ok
#assert_std3 SfStrictStructAlgDischarged
#assert_std3 sfStrict_structAlgDischarged_of_fullCompiled
#assert_std3 SfStrictAll47Discharged
#assert_std3 sfStrict_all47_discharged_of_fullCompiled
#assert_std3 sfStrict_lift_masterCbClosed
#assert_std3 sfStrict_all47_masterCbClosed_certified

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeStruct
