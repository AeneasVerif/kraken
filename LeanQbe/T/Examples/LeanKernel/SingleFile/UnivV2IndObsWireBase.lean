/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeC1
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsFieldBridgeClean
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Std3GateWpTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage4
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs End-to-End Wire — Strengthened State Invariants, Non-Vacuity & Memory Transfers
  (`SingleFile/UnivV2IndObsWireBase`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Pure-Data Invariant Bridges & Initial-State Non-Vacuity:**
   - `v2ObsWire_envSlotsMatch_of_reflects`: derives `v2ObsEnvSlotsMatch H ed lkenv` directly from
     `LkEnvDataReflectsLkEnv H ed lkenv` + `sfSafeEnvInv` + `LkHeapWf` (ZERO extra entry hyp!).
   - `v2ObsWire_envVer_add_ne`: proves XOR-bijection `lkTcEnvVerTag envRaw (v0 + k) ≠
     lkTcEnvVerTag envRaw v0` for every `envRaw ≠ 0#64` and `0 < k < 2^64`.
   - `v2ObsWire_tcCachesReadyAt_of_verNe`: stale `td.envVer ≠ lkTcEnvVerTag envRaw ed.ver`
     immediately yields `v2ObsTcCachesReadyAt`.
   - `v2ObsWire_init_state_ok`: proves the real initial state of `lk_sf_v2_ad_add_inductive`
     satisfies ALL 4 pure-data invariants (`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`,
     `v2ObsTcCachesReadyAt`, `v2ObsCtorFieldsClean`) simultaneously from any clean `lkenv` +
     `LkEnvDataReflectsLkEnv` + cleared/stale `td` + empty `lctx`!
2. **Same-Memory Determinism & Transfer Lemmas (for `v2ObsEnvConj` Composition):**
   - `v2ObsWire_liveHeapInv_name_det`, `v2ObsWire_liveHeapInv_cinfo_det`,
     `v2ObsWire_mem_envData_eq`, `v2ObsWire_mem_envSlotsMatch_transfer`,
     `v2ObsWire_mem_lctxAllCdecl_transfer`, `v2ObsWire_mem_tdEnvVer_eq`,
     `v2ObsWire_mem_tcCachesReadyAt_transfer`.
3. **Strengthened, Genuinely Maintained Pipeline State Invariants:**
   - `V2IndObsWireEntryInv`, `V2IndObsWireSt0`, `V2IndObsWireSt1`, `V2IndObsWireSt2`,
     `V2IndObsWireSt3`, `V2IndObsWireSt4` (pure `Prop`, directly including `v2ObsEnvSlotsMatch`,
     `v2ObsLctxAllCdecl`, `v2ObsTcCachesReadyAt`, `v2ObsCtorFieldsClean`, and `ed.ver` tracking).
-/

set_option autoImplicit false
set_option framecalc.check true

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsWireBase leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open Runtime.Spec Runtime.LeanObj Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Spec Env.Decl Env.ProofsEnv Env.InductiveCicBridge
open TypeChecker.LocalCtxProofs TypeChecker.EngineWpState
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivTcCicEnvWpBase (VLCtx.FVarsNodup trExprS_weaken_lam)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcFullCicBase (LkExprLevelsBound)
open UnivMpzBoundLeBase (lkHeapReachPart)
open UnivV2SimpleIndSafeL1 (lkLctxGetTypeSpec)
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeDec UnivDeclStepTotalSafeEnvBase
open UnivTcTotalTermBase (LiveLctxChainMemSafe liveLctxChainMemSafe_mono_on)
open UnivTcDefEqDeltaWpBase (LiveLevelsIn)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv)
open UnivV2SoundStepLeafCloseDet (LkCoreObjsRo lkLiveHeapInvCore_iff_at
  lkLiveHeapInvCoreAt_split_mObj sameMem_ctor_eq sameMem_nat_det sameMem_name_det
  sameMem_list_det sameMem_expr_det sameMem_cval_det core_isScalar_of_liveCtor)
open UnivV2SimpleIndSoundBase
open FullWpL1Env2 (sfLocalCtxMem)
open UnivV2SimpleIndSafeBase UnivV2SimpleIndSafeState UnivV2SimpleIndSafeTcAdapters
open UnivV2SimpleIndSafeChecksBase UnivV2SimpleIndSafePos UnivV2SimpleIndSafeChecks1
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage3Walk UnivV2IndObsStage4
open UnivV2IndObsDischargeL1
open UnivV2IndObsFinalCloseTcBridge (v2Obs_liveHeapInv_expr_det)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore
open UnivV2IndObsFieldBridgeC1 UnivV2IndObsFieldBridgeClean
open scoped LeanQbe.T.FC

/-! ## 1. Pure-Data Invariant Bridges & Initial-State Non-Vacuity -/

public section

/-- `LkEnvDataReflectsLkEnv` + `sfSafeEnvInv` + `LkHeapWf` directly imply `v2ObsEnvSlotsMatch`
(ZERO extra entry hypothesis on aligned two-zone state!). -/
theorem v2ObsWire_envSlotsMatch_of_reflects {H : LkHeapMap} {ext : AllocMap}
    {envRaw : BitVec 64} {ed : LkDecodeEnvData} {lkenv : LkEnv}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf : LkHeapWf H)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv) :
    v2ObsEnvSlotsMatch H ed lkenv := by
  intro s hs hu nm ci hnm hci
  by_cases hes : ed.es = 0#64
  · rw [(hEnv.2.1 hes).2.2.2.1] at hs; cases hs
  · obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0⟩ :=
      (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hs hu
    have hEqN := liveNameIn_func hWf hnm0 hnm
    have hEqC := liveCInfoIn_func hWf hci0 hci
    subst hEqN; subst hEqC
    exact hRef nm0 ci0 ⟨s, hs, hu, hnm0, hci0, hcn0⟩

/-- `lkTcEnvVerTag envRaw` is injective on `ver` for any `envRaw ≠ 0#64`: incrementing `ver` by
any `0 < k < 2^64` strictly changes `lkTcEnvVerTag envRaw`! -/
theorem v2ObsWire_envVer_add_ne {envRaw v0 : BitVec 64} {k : Nat}
    (hEnvNe : envRaw ≠ 0#64) (hkPos : 0 < k) (hkLt : k < 2 ^ 64) :
    lkTcEnvVerTag envRaw (v0 + BitVec.ofNat 64 k) ≠ lkTcEnvVerTag envRaw v0 := by
  intro hEq
  unfold lkTcEnvVerTag at hEq
  rw [ite_eq_right hEnvNe, ite_eq_right hEnvNe] at hEq
  have hXor : (v0 + BitVec.ofNat 64 k) ^^^ (envRaw * 0x9E3779B97F4A7C15#64) ^^^
      (envRaw * 0x9E3779B97F4A7C15#64) =
      v0 ^^^ (envRaw * 0x9E3779B97F4A7C15#64) ^^^ (envRaw * 0x9E3779B97F4A7C15#64) :=
    congrArg (· ^^^ (envRaw * 0x9E3779B97F4A7C15#64)) hEq
  have hV : v0 + BitVec.ofNat 64 k = v0 := by
    simpa [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] using hXor
  have hSub : BitVec.ofNat 64 k = 0#64 := by
    have h1 := congrArg (· - v0) hV
    rw [BitVec.sub_self, BitVec.add_comm, BitVec.add_sub_cancel] at h1
    exact h1
  have hNat := congrArg BitVec.toNat hSub
  simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hkLt] at hNat
  omega

/-- Any stale `td.envVer ≠ lkTcEnvVerTag envRaw ed.ver` immediately satisfies
`v2ObsTcCachesReadyAt` (by `Or.inl`, unconditionally!). -/
theorem v2ObsWire_tcCachesReadyAt_of_verNe {pfxNm : LkName} {ng envRaw : BitVec 64}
    {H : LkHeapMap} {ed : LkDecodeEnvData} {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (hNe : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver) :
    v2ObsTcCachesReadyAt pfxNm ng H envRaw ed lctxN td :=
  Or.inl hNe

/-- Any stale `td.envVer ≠ lkTcEnvVerTag envRaw ed.ver` immediately satisfies
`v2ObsTcWhnfReady` (by `Or.inl`, unconditionally!). -/
theorem v2ObsWire_tcWhnfReady_of_verNe {envRaw : BitVec 64} {H : LkHeapMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    (hNe : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver) :
    v2ObsTcWhnfReady H envRaw ed td :=
  Or.inl hNe

/-- Any stale `td.envVer ≠ lkTcEnvVerTag envRaw ed.ver` immediately satisfies
`v2ObsTcWhnfNoLetReady` (by `Or.inl`, unconditionally!). -/
theorem v2ObsWire_tcWhnfNoLetReady_of_verNe {envRaw : BitVec 64} {H : LkHeapMap}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    (hNe : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver) :
    v2ObsTcWhnfNoLetReady H envRaw ed td :=
  Or.inl hNe

/-- `v2ObsExprClean e = true` implies `v2ObsExprNoLet e = true`. -/
theorem v2ObsWire_exprClean_to_noLet :
    ∀ {e : LkExpr}, v2ObsExprClean e = true → v2ObsExprNoLet e = true
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app _ _, h => by
    simp only [v2ObsExprClean, Bool.and_eq_true] at h
    simp only [v2ObsExprNoLet, Bool.and_eq_true]
    exact ⟨v2ObsWire_exprClean_to_noLet h.1, v2ObsWire_exprClean_to_noLet h.2⟩
  | .lam _ _ _ _, h | .forallE _ _ _ _, h => by
    simp only [v2ObsExprClean, Bool.and_eq_true] at h
    simp only [v2ObsExprNoLet, Bool.and_eq_true]
    exact ⟨v2ObsWire_exprClean_to_noLet h.1, v2ObsWire_exprClean_to_noLet h.2⟩
  | .letE _ _ _ _ _, h | .mdata _ _, h | .proj _ _ _, h => by cases h

/-- Decidable check that `e` contains NO `.lit` literal subexpression anywhere (needed for
Stage-3 `lk_v2_ind_tc_check`/`lk_v2_ind_tc_infer` because compiled `lk_lit_type` returns
`Nat`/`String` without checking whether `Nat.zero`/`String.ofList` exist in `env`). -/
@[expose] def v2ObsExprNoLit : LkExpr → Bool
  | .lit _ => false
  | .bvar _ | .fvar _ | .mvar _ | .sort _ | .const _ _ => true
  | .app f a => v2ObsExprNoLit f && v2ObsExprNoLit a
  | .lam _ d b _ | .forallE _ d b _ => v2ObsExprNoLit d && v2ObsExprNoLit b
  | .letE _ t v b _ => v2ObsExprNoLit t && v2ObsExprNoLit v && v2ObsExprNoLit b
  | .mdata _ e | .proj _ _ e => v2ObsExprNoLit e

/-- `v2ObsExprNoLit` is preserved when instantiating any loose bvar with `.fvar fid`. -/
theorem v2ObsWire_exprNoLit_instFvar {fid : LkName} :
    ∀ (e : LkExpr) (k : Nat),
      v2ObsExprNoLit e = true →
      v2ObsExprNoLit (e.instantiatePure k [.fvar fid] false) = true
  | .bvar j, k, _ => by
    unfold LkExpr.instantiatePure
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_singleton]
    split
    · rfl
    · split
      · rename_i hlt; have hz : j - k = 0 := by omega
        rw [hz]; split <;> simp [LkExpr.liftLooseBVarsPure, v2ObsExprNoLit]
      · rfl
  | .fvar _, _, _ | .mvar _, _, _ | .sort _, _, _ | .const _ _, _, _ => rfl
  | .lit _, _, h => by cases h
  | .app f a, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLit, Bool.and_eq_true] at h ⊢
    exact ⟨v2ObsWire_exprNoLit_instFvar f k h.1, v2ObsWire_exprNoLit_instFvar a k h.2⟩
  | .lam _ d b _, k, h | .forallE _ d b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLit, Bool.and_eq_true] at h ⊢
    exact ⟨v2ObsWire_exprNoLit_instFvar d k h.1, v2ObsWire_exprNoLit_instFvar b (k + 1) h.2⟩
  | .letE _ t v b _, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLit, Bool.and_eq_true] at h ⊢
    exact ⟨⟨v2ObsWire_exprNoLit_instFvar t k h.1.1, v2ObsWire_exprNoLit_instFvar v k h.1.2⟩,
      v2ObsWire_exprNoLit_instFvar b (k + 1) h.2⟩
  | .mdata _ x, k, h | .proj _ _ x, k, h => by
    simp only [LkExpr.instantiatePure, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
      v2ObsExprNoLit] at h ⊢
    exact v2ObsWire_exprNoLit_instFvar x k h

/-- `e` is a syntactic `.forallE`-domain of `t` after instantiating `fids` (`0` or more fvars)
from left to right down the `∀`-telescope of `t`. -/
@[expose] def v2ObsIsForallDomAt : List LkName → LkExpr → LkExpr → Prop
  | [], .forallE _ d _ _, e => e = d
  | fid :: fids, .forallE _ _ b _, e =>
      v2ObsIsForallDomAt fids (b.instantiatePure 0 [.fvar fid] false) e
  | _, _, _ => False

/-- Every node in `lctxN` is a `cdecl` whose live type is a syntactic `.forallE`-domain of `t`
after opening `0` or more binders with fvars. -/
@[expose] def v2ObsLctxAllForallDom (t : LkExpr) (H : LkHeapMap)
    (lctxN : List (BitVec 64)) : Prop :=
  ∀ p ∈ lctxN, ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
    ∃ ip fp up tp scD tyE, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
      LiveExprIn H tp tyE ∧ ∃ fids, v2ObsIsForallDomAt fids t tyE

theorem v2Obs_lctxAllForallDom_push {t : LkExpr} {H : LkHeapMap} {p : BitVec 64}
    {lctxN : List (BitVec 64)}
    (hp : ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
      ∃ ip fp up tp scD tyE, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
        LiveExprIn H tp tyE ∧ ∃ fids, v2ObsIsForallDomAt fids t tyE)
    (htl : v2ObsLctxAllForallDom t H lctxN) : v2ObsLctxAllForallDom t H (p :: lctxN) :=
  fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hp) (htl q)

theorem v2Obs_lctxAllForallDom_mono {t : LkExpr} {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H S) H H') :
    ∀ {lctxN : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H lctxN lh → (lh ≠ 1#64 → HeapReach H S lh) →
      v2ObsLctxAllForallDom t H lctxN → v2ObsLctxAllForallDom t H' lctxN
  | [], _, _, _, _ => fun _ h => nomatch h
  | p :: ps, _, hLc, hR, hFd => by
    cases hLc with
    | @cons _ dp0 np0 _ _ _ hc _ htl =>
      have hRp : HeapReach H S p := hR (by intro h1; rw [h1] at hc; exact absurd hc.2.1 (by decide))
      obtain ⟨dp, np, sc, hcP, ip, fp, up, tp, scD, tyE, hcD, hTy, hDom⟩ :=
        hFd p List.mem_cons_self
      have hEqP : dp = dp0 ∧ np = np0 := by
        rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hcP.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; exact ⟨rfl, rfl⟩
          · cases h
        · cases h
      have hEdgeD := (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 0) (by simp) (by simp)).1
      have hEdgeN := (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 1) (by simp) (by simp)).1
      have hEdgeT := (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 3) (by simp) (by simp)).1
      refine v2Obs_lctxAllForallDom_push
        ⟨dp, np, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRp hcP,
         ip, fp, up, tp, scD, tyE,
         lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn (TwoZoneReach.step hRp hEdgeD) hcD,
         liveExprIn_mono_on hle (heapClosed_reach H _)
           (TwoZoneReach.step (TwoZoneReach.step hRp hEdgeD) hEdgeT) hTy, hDom⟩
        (v2Obs_lctxAllForallDom_mono hle htl (fun _ => hEqP.2 ▸ TwoZoneReach.step hRp hEdgeN)
          fun q hq => hFd q (List.mem_cons_of_mem _ hq))

/-- Decidable check that every expression inside `ci` (`type`, `value`, recursor `rule.rhs`)
is `.letE`-free. -/
@[expose] def v2ObsConstInfoNoLet : LkConstInfo → Bool
  | .axInfo av => v2ObsExprNoLet av.toConstantVal.type
  | .defnInfo dv => v2ObsExprNoLet dv.toConstantVal.type && v2ObsExprNoLet dv.value
  | .thmInfo tv => v2ObsExprNoLet tv.toConstantVal.type && v2ObsExprNoLet tv.value
  | .opaqueInfo ov => v2ObsExprNoLet ov.toConstantVal.type && v2ObsExprNoLet ov.value
  | .quotInfo qv => v2ObsExprNoLet qv.toConstantVal.type
  | .inductInfo iv => v2ObsExprNoLet iv.toConstantVal.type
  | .ctorInfo cv => v2ObsExprNoLet cv.toConstantVal.type
  | .recInfo rv =>
    v2ObsExprNoLet rv.toConstantVal.type && rv.rules.all fun r => v2ObsExprNoLet r.rhs

/-- Every constant in `lkenv` is `.letE`-free (`v2ObsConstInfoNoLet`). -/
@[expose] def v2ObsEnvNoLet (lkenv : LkEnv) : Prop :=
  ∀ nm ci, lkenv.find? nm = some ci → v2ObsConstInfoNoLet ci = true

/-- `LkExprLevelsBound` is preserved down `v2ObsIsForallDomAt`. -/
theorem v2ObsWire_lkExprLevelsBound_of_forallDomAt {InBound bud env lps v} :
    ∀ {fids t e}, v2ObsIsForallDomAt fids t e →
      LkExprLevelsBound InBound bud env lps v t →
      LkExprLevelsBound InBound bud env lps v e
  | [], .forallE _ _ _ _, _, rfl, h => h.1
  | _ :: fids, .forallE _ _ b _, _, h, hB =>
    v2ObsWire_lkExprLevelsBound_of_forallDomAt (fids := fids)
      (t := b.instantiatePure 0 [.fvar _] false) h (v2Obs_lkExprLevelsBound_instFvar b 0 hB.2)

/-- Lift `LkExprLevelsBound` from `(budSub, env)` to `(addIndTypesBudget budSub vd0 okInd,
vd0.addIndTypes env)` for any `.letE`-free expression `e` translating in `env` to a term using
only constants already declared in `env` (so `indNm` never occurs in `e`). -/
theorem v2ObsWire_lkExprLevelsBound_addIndTypes {InBound budSub env lkenv lps v okInd}
    {indNm : LkName} {params indices : List VExpr} {resLvl : VLevel} {hasLEB isKB : Bool}
    (hUses : EnvUsesOnlyDeclared env)
    (hFresh : env.constants (lkNameToVName indNm) = none) :
    let vIt0 : VInductType := ⟨lkNameToVName indNm, indices, []⟩
    let vd0 : VInductDecl :=
      { uvars := lps.length, params := params, types := [vIt0], level := resLvl
      , largeElim := hasLEB, isK := isKB }
    ∀ {Δ e e'},
      (∀ T ∈ Δ.toVCtx, T.hasConst (fun n => (env.constants n).isNone) = false) →
      v2ObsExprNoLet e = true →
      TrExprS env lkenv lps Δ e e' →
      e'.hasConst (fun n => (env.constants n).isNone) = false →
      LkExprLevelsBound InBound budSub env lps v e →
      LkExprLevelsBound InBound (addIndTypesBudget budSub vd0 okInd) (vd0.addIndTypes env)
        lps v e := by
  intro vIt0 vd0 Δ e e' hΓ hNl hTr hDecl hB
  induction hTr with
  | bvar _ | fvar _ | sort _ | lit => exact hB
  | @const _ nm us us' hu =>
    intro us1 hu1 hne
    have hEqU : us1 = us' := Option.some.inj (hu1.symm.trans hu)
    subst hEqU
    have hNotNone : (env.constants (lkNameToVName nm)).isNone = false := by
      simpa [VExpr.hasConst] using hDecl
    have hEnvNe : env.constants (lkNameToVName nm) ≠ none := by
      intro h0; simp [h0] at hNotNone
    have hNeInd : lkNameToVName nm ≠ lkNameToVName indNm := fun h => hEnvNe (h ▸ hFresh)
    have hNotIn : vd0.indNames.contains (lkNameToVName nm) = false := by
      simp [vd0, vIt0, VInductDecl.indNames, hNeInd]
    simp only [addIndTypesBudget, hNotIn, Bool.false_eq_true, ↓reduceIte]
    exact hB us1 hu1 hEnvNe
  | app _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hDecl
    exact ⟨ih1 hΓ hNl.1 hDecl.1 hB.1, ih2 hΓ hNl.2 hDecl.2 hB.2⟩
  | lam _ _ ih1 ih2 | forallE _ _ ih1 ih2 =>
    simp only [v2ObsExprNoLet, Bool.and_eq_true] at hNl
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at hDecl
    exact ⟨ih1 hΓ hNl.1 hDecl.1 hB.1, ih2 (fun T hT => by
      rcases List.mem_cons.mp hT with rfl | hT'
      · exact hDecl.1
      · exact hΓ T hT') hNl.2 hDecl.2 hB.2⟩
  | letE _ _ _ _ _ _ => cases hNl
  | mdata _ ih => exact ih hΓ hNl hDecl hB
  | proj _ hHeT _ ih =>
    exact ih hΓ hNl (isDefEq_usesOnlyDeclared hUses hΓ hHeT).1 hB

/-- Multi-step `TrExprS` weakening across a `.vlam`-only `FVarsNodup` prefix `extL`. -/
theorem v2ObsWire_trExprS_weaken_ext {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    (hcl : env.Closed) :
    ∀ {extL : List (Option LkName × VLocalDecl)} {Δsub : VLCtx} {e : LkExpr} {eV : VExpr},
      VLCtx.FVarsNodup (extL ++ Δsub.entries) →
      (∀ entry ∈ extL, ∃ f A, entry = (some f, .vlam A)) →
      e.structLooseBVarRange = 0 →
      TrExprS env lkenv lps Δsub e eV →
      TrExprS env lkenv lps ⟨extL ++ Δsub.entries⟩ e (eV.liftN extL.length 0)
  | [], Δsub, e, eV, _, _, _, hTr => by
    have hΔ : ({ entries := Δsub.entries } : VLCtx) = Δsub := by cases Δsub; rfl
    simpa [VExpr.liftN_zero, hΔ] using hTr
  | hd :: tl, Δsub, e, eV, hNd, hAll, hLc, hTr => by
    obtain ⟨f, A, rfl⟩ := hAll hd List.mem_cons_self
    have h1 := v2ObsWire_trExprS_weaken_ext hcl (extL := tl) (Δsub := Δsub) hNd.2
      (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) hLc hTr
    have h2 := trExprS_weaken_lam (fv := f) (B := A) hcl hNd.1 hLc h1
    simpa [VExpr.liftN_liftN_same, Nat.add_comm] using h2

/-- Multi-step `HasTypeCastB` weakening across a `.vlam`-only prefix `extL` for sort types. -/
theorem v2ObsWire_hasTypeCastB_weaken_ext {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {U : Nat} {v : Nat → Nat}
    (hcl : env.Closed)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    ∀ {extL : List (Option LkName × VLocalDecl)} {Δsub : VLCtx} {eV : VExpr} {u : VLevel},
      (∀ entry ∈ extL, ∃ f A, entry = (some f, .vlam A)) →
      HasTypeCastB InBound bud env oc U v Δsub.toVCtx eV (.sort u) →
      HasTypeCastB InBound bud env oc U v (VLCtx.toVCtx ⟨extL ++ Δsub.entries⟩)
        (eV.liftN extL.length 0) (.sort u)
  | [], Δsub, eV, u, _, hTy => by simpa [VExpr.liftN_zero] using hTy
  | hd :: tl, Δsub, eV, u, hAll, hTy => by
    obtain ⟨f, A, rfl⟩ := hAll hd List.mem_cons_self
    have h1 := v2ObsWire_hasTypeCastB_weaken_ext hcl hcur (extL := tl) (Δsub := Δsub)
      (fun x hx => hAll x (List.mem_cons_of_mem _ hx)) hTy
    have hL : CtxLift 0 1 (VLCtx.toVCtx ⟨tl ++ Δsub.entries⟩)
        ([A] ++ VLCtx.toVCtx ⟨tl ++ Δsub.entries⟩) := .zero rfl
    simpa [HasTypeCastB, VLCtx.toVCtx, vLCtxToVCtx, VExpr.liftN, VExpr.liftN_liftN_same,
      Nat.add_comm] using IsDefEqCastB.liftN hcl hcur hL h1

/-- Adding the temporary Stage-3 `axInfo` entry preserves `v2ObsCtorFieldsClean`. -/
theorem v2ObsWire_ctorFieldsClean_setConst_ax {lkenv : LkEnv} {lkIt : LkInductiveType}
    {av : LkAxiomVal} (hClean : v2ObsCtorFieldsClean lkenv lkIt = true) :
    v2ObsCtorFieldsClean (lkenv.setConst (.axInfo av)) lkIt = true := by
  let lkenv' := lkenv.setConst (.axInfo av)
  have hDefM : ∀ nm,
      (match lkenv.find? nm with | some (.defnInfo _) => false | _ => true) = true →
      (match lkenv'.find? nm with | some (.defnInfo _) => false | _ => true) = true := by
    intro nm hm
    by_cases hEq : nm = (LkConstInfo.axInfo av).name
    · rw [hEq, v2Obs_lkenv_setConst_self_s4]
    · rw [v2Obs_lkenv_setConst_ne_s4 hEq]; exact hm
  have hDefRecM : ∀ nm,
      (match lkenv.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true →
      (match lkenv'.find? nm with
        | some (.defnInfo _) | some (.recInfo _) => false | _ => true) = true := by
    intro nm hm
    by_cases hEq : nm = (LkConstInfo.axInfo av).name
    · rw [hEq, v2Obs_lkenv_setConst_self_s4]
    · rw [v2Obs_lkenv_setConst_ne_s4 hEq]; exact hm
  have hWhnf : ∀ e, v2ObsWhnfInertOpenOn lkenv e = true → v2ObsWhnfInertOpenOn lkenv' e = true := by
    intro e; cases e with
    | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => exact id
    | const nm _ => exact hDefM nm
    | app f a =>
      intro h; dsimp only [v2ObsWhnfInertOpenOn] at h ⊢
      cases hhd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 with
      | const nm _ =>
        rw [hhd] at h; simp only [Bool.and_eq_true] at h ⊢
        exact ⟨h.1, hDefRecM nm h.2⟩
      | bvar _ | fvar _ => rfl
      | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
        | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
        rw [hhd] at h; cases h
    | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => intro h; cases h
  have hPi : ∀ e, v2ObsPiSpineInert lkenv e = true → v2ObsPiSpineInert lkenv' e = true := by
    intro e; induction e with
    | forallE _ _ bd _ _ ihb => exact ihb
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ => exact hWhnf _
  have hCt : ∀ e, v2ObsCtorTypeClean lkenv e = true → v2ObsCtorTypeClean lkenv' e = true := by
    intro e; induction e with
    | forallE _ dom bd _ _ ihb =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨⟨⟨hPi dom hc.1.1.1, hc.1.1.2⟩, hc.1.2⟩, ihb hc.2⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
      | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      intro hc; simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at hc ⊢
      exact ⟨hWhnf _ hc.1, hc.2⟩
  exact List.all_eq_true.mpr fun c hc => hCt c.type (List.all_eq_true.mp hClean c hc)

/-- Lifting `v2ObsEnvNoLet` across the temporary Stage-3 `axInfo` entry. -/
theorem v2ObsWire_envNoLet_setConst_ax {lkenv : LkEnv} {av : LkAxiomVal}
    (hEnvNl : v2ObsEnvNoLet lkenv) (hTyNl : v2ObsExprNoLet av.toConstantVal.type = true) :
    v2ObsEnvNoLet (lkenv.setConst (.axInfo av)) := by
  intro nm ci hfind
  by_cases hEq : nm = (LkConstInfo.axInfo av).name
  · rw [hEq, v2Obs_lkenv_setConst_self_s4] at hfind; cases hfind; exact hTyNl
  · rw [v2Obs_lkenv_setConst_ne_s4 hEq] at hfind; exact hEnvNl nm ci hfind

/-- Specializes `v2Rd64` using an exact `cell64` witness. -/
theorem ws3_rd64_eq {a v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {k1 k2 : BitVec 64 → Mem 64 → Prop}
    (hm : (cell64 a v ⋆ F) m) (h1 : v2Rd64 a k1 m) (hK : k1 v m → k2 v m) :
    v2Rd64 a k2 m := by
  obtain ⟨v1, F1, hm1, hk1⟩ := h1
  have hEq : v1 = v := Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm))
  subst v1; exact ⟨v, F, hm, hK hk1⟩

/-- Specializes `v2Rd32` using an exact `cell (t := i32)` witness. -/
theorem ws3_rd32_eq {a : BitVec 64} {v : BitVec 32} {F : Mem 64 → Prop} {m : Mem 64}
    {k1 k2 : BitVec 32 → Mem 64 → Prop}
    (hm : (cell (t := i32) a v ⋆ F) m) (h1 : v2Rd32 a k1 m) (hK : k1 v m → k2 v m) :
    v2Rd32 a k2 m := by
  obtain ⟨v1, F1, hm1, hk1⟩ := h1
  have hEq : v1 = v :=
    v2Obs_cell_eq_of_sep (t := i32) hm1 hm (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  subst v1; exact ⟨v, F, hm, hK hk1⟩

/-- Updates a `v2Wr64` cell while preserving the exact spatial frame. -/
theorem ws3_wr64_exact {a old v : BitVec 64} {F : Mem 64 → Prop} {m : Mem 64}
    {k1 k2 : Mem 64 → Prop}
    (hm : (cell64 a old ⋆ F) m) (h1 : v2Wr64 a v k1 m)
    (hK : ∀ m', (cell64 a v ⋆ F) m' → k1 m' → k2 m') : v2Wr64 a v k2 m := by
  obtain ⟨old1, F1, hm1, hk1⟩ := h1
  obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  obtain ⟨mA1, mF1, hu1, hd1, hmA1, hmF1⟩ := sep_iff.mp hm1
  have hEqOld : old1 = old := Option.some.inj ((loadVal_cell64 hm1).symm.trans (loadVal_cell64 hm))
  subst old1
  have hEqA : mA1 = mA := hmA1.symm.trans hmA
  subst hEqA
  have hEqF : mF1 = mF := by
    apply ExtHashMap.ext_getElem?; intro p
    by_cases hpa : p ∈ mA1
    · have h1' : p ∉ mF1 := fun hf => by
        have hi : p ∈ mA1.inter mF1 := ExtHashMap.mem_inter_iff.mpr ⟨hpa, hf⟩
        rw [hd1] at hi; exact absurd hi (by simp)
      have h2' : p ∉ mF := fun hf => by
        have hi : p ∈ mA1.inter mF := ExtHashMap.mem_inter_iff.mpr ⟨hpa, hf⟩
        rw [hd] at hi; exact absurd hi (by simp)
      rw [ExtHashMap.getElem?_eq_none h1', ExtHashMap.getElem?_eq_none h2']
    · have haNone : mA1[p]? = none := ExtHashMap.getElem?_eq_none hpa
      have huEq := congrArg (fun mp => mp[p]?) (hu1.trans hu.symm)
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, haNone, Option.or_none,
        ExtHashMap.union_eq, ExtHashMap.getElem?_union, haNone, Option.or_none] at huEq
      exact huEq
  subst hEqF
  refine ⟨old, Eq mF1, sep_iff.mpr ⟨mA1, mF1, hu, hd, hmA, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mA', mF', hu', hd', hmA', rfl⟩ := sep_iff.mp hm'
  exact hK m' (sep_iff.mpr ⟨mA', mF1, hu', hd', hmA', hmF⟩)
    (hk1 m' (sep_iff.mpr ⟨mA', mF1, hu', hd', hmA', hmF1⟩))

/-- Reachability of a non-nil `lctx` head pointer in its own bag. -/
theorem ws3_lctx_lh_reach {H : LkHeapMap} {lh : BitVec 64} {lctxN : List (BitVec 64)}
    (hLctx : LiveLctxChainMemSafe H lctxN lh) (hne : lh ≠ 1#64) :
    HeapReach H (rcSupp (v2BagOfOptPtr lh)) lh := by
  cases hLctx with
  | nil => exact absurd rfl hne
  | cons _ hc _ _ =>
    exact TwoZoneReach.root (by
      simp only [rcSupp, v2BagOfOptPtr]; rw [ite_eq_right hc.1]
      simp only [bagSingle, ↓reduceIte]; omega)

/-- Every node in `lctxN` is a `cdecl` (tag `0`) whose live type expression is `.letE`-free,
locally closed (`structLooseBVarRange = 0`), and `.lit`-free (`v2ObsExprNoLit`). -/
@[expose] def v2ObsLctxAllCdeclNoLet (H : LkHeapMap) (lctxN : List (BitVec 64)) : Prop :=
  ∀ p ∈ lctxN, ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
    ∃ ip fp up tp scD tyE, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
      LiveExprIn H tp tyE ∧ v2ObsExprNoLet tyE = true ∧
      tyE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit tyE = true

theorem v2Obs_lctxAllCdeclNoLet_to_allCdecl {H : LkHeapMap} {lctxN : List (BitVec 64)}
    (h : v2ObsLctxAllCdeclNoLet H lctxN) : v2ObsLctxAllCdecl H lctxN := fun p hp =>
  let ⟨dp, np, sc, hcP, ip, fp, up, tp, scD, _, hcD, _, _, _, _⟩ := h p hp
  ⟨dp, np, sc, hcP, ip, fp, up, tp, scD, hcD⟩

theorem v2Obs_lctxAllCdeclNoLet_push {H : LkHeapMap} {p : BitVec 64} {lctxN : List (BitVec 64)}
    (hp : ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
      ∃ ip fp up tp scD tyE, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
        LiveExprIn H tp tyE ∧ v2ObsExprNoLet tyE = true ∧
        tyE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit tyE = true)
    (htl : v2ObsLctxAllCdeclNoLet H lctxN) : v2ObsLctxAllCdeclNoLet H (p :: lctxN) :=
  fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hp) (htl q)

theorem v2Obs_lctxAllCdeclNoLet_mono {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H S) H H') :
    ∀ {lctxN : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H lctxN lh → (lh ≠ 1#64 → HeapReach H S lh) →
      v2ObsLctxAllCdeclNoLet H lctxN → v2ObsLctxAllCdeclNoLet H' lctxN
  | [], _, _, _, _ => fun _ h => nomatch h
  | p :: ps, lh, hLc, hR, hCd => by
    cases hLc with
    | @cons _ dp0 np0 _ _ _ hc _ htl =>
      have hRp : HeapReach H S p := hR (by intro h1; rw [h1] at hc; exact absurd hc.2.1 (by decide))
      obtain ⟨dp, np, sc, hcP, ip, fp, up, tp, scD, tyE, hcD, hTy, hNoLet, hLcE, hNoLit⟩ :=
        hCd p List.mem_cons_self
      have hEqP : dp = dp0 ∧ np = np0 := by
        rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hcP.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; exact ⟨rfl, rfl⟩
          · cases h
        · cases h
      have hEdgeD : TwoZoneEdge H LkPersistMap.empty p dp :=
        (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 0) (by simp) (by simp)).1
      have hEdgeN : TwoZoneEdge H LkPersistMap.empty p np :=
        (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 1) (by simp) (by simp)).1
      have hEdgeT : TwoZoneEdge H LkPersistMap.empty dp tp :=
        (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 3) (by simp) (by simp)).1
      have hRdp : HeapReach H S dp := TwoZoneReach.step hRp hEdgeD
      have hRtp : HeapReach H S tp := TwoZoneReach.step hRdp hEdgeT
      refine v2Obs_lctxAllCdeclNoLet_push
        ⟨dp, np, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRp hcP,
         ip, fp, up, tp, scD, tyE, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRdp hcD,
         liveExprIn_mono_on hle (heapClosed_reach H _) hRtp hTy, hNoLet, hLcE, hNoLit⟩
        (v2Obs_lctxAllCdeclNoLet_mono hle htl (fun _ => hEqP.2 ▸ TwoZoneReach.step hRp hEdgeN)
          fun q hq => hCd q (List.mem_cons_of_mem _ hq))

/-- Exact `lk_lctx_get_type` stepper on a `v2ObsLctxAllCdeclNoLet` + `v2ObsLctxAllForallDom` +
`v2ObsLctxNoDup` local context: returns `v2ObsExprNoLet`, `structLooseBVarRange = 0`,
`v2ObsExprNoLit`, and `v2ObsIsForallDomAt` for the live type of any `cdecl` fvar in `lctxN`! -/
theorem ws3a_lctx_get_type_noLet_step {Γ : Env} {itTy : LkExpr}
    {st rt pool envRaw stRaw lh ln fvP pnmP : BitVec 64} {te : BitVec 32} {fid : LkName}
    {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {td : LkDecodeTcStateData}
    {lctxN : List (BitVec 64)} {rest : Bag} {F : Mem 64 → Prop} {m : Mem 64}
    (hGetTy : Γ.Has "lk_lctx_get_type" lkLctxGetTypeSpec)
    (hPre : v2IndTcPre st rt pool envRaw stRaw lh ln te H ext ed td lctxN rest F m)
    (hCd : v2ObsLctxAllCdeclNoLet H lctxN) (hFd : v2ObsLctxAllForallDom itTy H lctxN)
    (hNd : v2ObsLctxNoDup H lctxN)
    (hcFv : LkTwoZoneCtor H LkPersistMap.empty fvP 1 [pnmP]
      (scalarToBytes i64 (LkExpr.fvar fid).data))
    (hFid : LiveNameIn H pnmP fid)
    (hFvR : HeapReach H (rcSupp (bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))))
      fvP)
    (hMem : v2FvarInLctx H lctxN fid) :
    v2Call1 Γ "lk_lctx_get_type" [i64, i64] i64 (st + 168#64, pnmP, ())
      (fun pty m' => m' = m ∧ ∃ ptyE, LiveExprIn H pty ptyE ∧ v2ObsExprNoLet ptyE = true ∧
        ptyE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit ptyE = true ∧
        ∃ fids, v2ObsIsForallDomAt fids itTy ptyE) m := by
  obtain ⟨ptyE0, hFvarTy, hNl0, hLc0, hNlit0, hFd0⟩ : ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE ∧
      v2ObsExprNoLet tyE = true ∧ tyE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit tyE = true ∧
      ∃ fids, v2ObsIsForallDomAt fids itTy tyE := by
    obtain ⟨p, dp, np, hp, hcP, hEnt⟩ := hMem
    obtain ⟨dp0, np0, _, hcP0, ip0, fp0, up0, tp0, _, ty0, hcD0, hTy0, hNl0, hLc0, hNlit0⟩ :=
      hCd p hp
    obtain ⟨dp1, np1, _, hcP1, ip1, fp1, up1, tp1, _, ty1, hcD1, hTy1, hDom1⟩ := hFd p hp
    have hEqP : dp0 = dp ∧ dp1 = dp := by
      rcases hcP.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
      · rcases hcP0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
        · rcases hcP1.2.2 with ⟨o3, ho3, _, _, hp3⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2 ho3; cases ho2; cases ho3; rw [hp1] at hp2 hp3
            cases hp2; cases hp3; exact ⟨rfl, rfl⟩
          · cases h
        · cases h
      · cases h
    rcases hEqP with ⟨rfl, rfl⟩
    rcases hEnt with ⟨ip, fp, up, tp, idx, un, tyE, bi, hcD, hIdx, hFp, hUp, hTy⟩ |
      ⟨_, _, _, _, _, _, _, _, _, hcD, _, _, _, _, _⟩
    · have hEqT : tp = tp0 ∧ tp = tp1 := by
        rcases hcD.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hcD0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rcases hcD1.2.2 with ⟨o3, ho3, _, _, hp3⟩ | ⟨_, h, _⟩
            · rw [ho1] at ho2 ho3; cases ho2; cases ho3; rw [hp1] at hp2 hp3
              cases hp2; cases hp3; exact ⟨rfl, rfl⟩
            · cases h
          · cases h
        · cases h
      have hTyEq0 := liveExprIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 hTy (hEqT.1 ▸ hTy0)
      have hTyEq1 := liveExprIn_func hPre.2.2.2.2.2.2.2.2.1.1.1 hTy (hEqT.2 ▸ hTy1)
      exact ⟨tyE, ⟨p, _, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTy⟩,
        hTyEq0 ▸ hNl0, hTyEq0 ▸ hLc0, hTyEq0 ▸ hNlit0, hTyEq1 ▸ hDom1⟩
    · exfalso; rcases hcD0.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, h, _⟩
      · rcases hcD.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, h, _⟩
        · rw [ho1] at ho2; cases ho2; exact absurd (ht1.symm.trans ht2) (by decide)
        · cases h
      · cases h
  let Rfull := bagAdd td.bag (bagAdd ed.bag (bagAdd (v2BagOfOptPtr lh) rest))
  have hm := hPre.2.2.2.2.2.2.2.2.2.2.2
  have hLh : LkLiveHeapInv rt H m :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm) hPre.2.2.2.2.2.2.2.2.1.1.2.2.2.2.2.1
  have hSub := v2HeapInv_strictSub hPre.2.2.2.2.2.2.2.2.1
  let Hsub := lkHeapReachPart H (rcSupp Rfull)
  have hLeP : LkHeapLeOn (HeapReach H (rcSupp Rfull)) H Hsub := fun p o hp hH =>
    ⟨o, by unfold Hsub lkHeapReachPart; rw [ite_eq_left hp]; exact hH, rfl, rfl, rfl, rfl⟩
  have hLeBack : LkHeapLeOn (fun _ => True) Hsub H := fun p o _ hS =>
    ⟨o, hSub.1 p o hS, rfl, rfl, rfl, rfl⟩
  have hWfSub : LkHeapWf Hsub := fun p o ho => by
    unfold Hsub lkHeapReachPart at ho; split at ho
    · exact hPre.2.2.2.2.2.2.2.2.1.1.1 p o ho
    · cases ho
  have hLhSub := UnivMpzBoundLeCache.lkLiveHeapInv_of_sub hLh hSub.1
  have hLhR : lh ≠ 1#64 → HeapReach H (rcSupp Rfull) lh := fun hne => by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [Rfull, rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]
        omega)
  have hLctxSub : LiveLctxChainMemSafe Hsub lctxN lh := by
    cases hPre.2.2.2.2.2.2.2.1 with
    | nil => exact .nil
    | cons h1 hc he' hr' =>
      exact liveLctxChainMemSafe_mono_on hLeP (heapClosed_reach H _)
        (hLhR (fun hEq => by subst hEq; exact absurd hc.2.1 (by decide))) (.cons h1 hc he' hr')
  have hFdFvar := v2Obs_lctxFindDeclFvar_ty (rt := rt) (lctx := st + 168#64) (lh := lh) (ln := ln)
    (lp := pool) (e := fvP) (X := fun _ _ _ _ => False) hPre.2.2.1 hLhSub hWfSub hSub.2.1
    hLctxSub (v2ObsLctxNoDup_mono hLeP hWfSub hPre.2.2.2.2.2.2.2.1 hLhR hNd)
    (v2ObsLctxFvarTy_mono hLeP hPre.2.2.2.2.2.2.2.1 hLhR hFvarTy)
    ⟨_, by unfold v2IndTcSliceMem v2IndTcOuterMem sfLocalCtxMem at hm; unfold lkLocalCtxMem
           fperm hm⟩
    (liveExprIn_mono_on hLeP (heapClosed_reach H _) hFvR ⟨pnmP, hcFv, hFid⟩)
    (Q := fun (d, _) m1 => if d = 0#64 then False
      else lkCtorGetSpec (d, 3#32, ()) m1 (fun r m' => m' = m ∧ ∃ ptyE, LiveExprIn H r.1 ptyE ∧
        v2ObsExprNoLet ptyE = true ∧ ptyE.structLooseBVarRange = 0 ∧
        v2ObsExprNoLit ptyE = true ∧ ∃ fids, v2ObsIsForallDomAt fids itTy ptyE)
        (fun _ _ _ _ => False))
    fun dp ip fp up tp scD hdpNe hcD hTy => by
      dsimp only; rw [ite_eq_right hdpNe]
      have ⟨_, _, _, hGet⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 3) (by simp) (by simp)
      exact hGet (by decide) m hLhSub _ _
        ⟨rfl, ptyE0, liveExprIn_mono_on hLeBack (fun _ _ _ _ => trivial) trivial hTy, hNl0, hLc0,
         hNlit0, hFd0⟩
  dsimp only [lkLctxFindDeclFvarSpec] at hFdFvar
  have hGuardNe : ¬ (st + 168#64 = 0#64 ∨ fvP = 0#64 ∨ isTaggedScalar fvP = true) := by
    intro h; rcases h with h | h | h
    · exact hPre.2.2.1 h
    · exact hcFv.1 h
    · rw [hcFv.2.1] at h; cases h
  rw [ite_eq_right hGuardNe] at hFdFvar
  rcases hFdFvar with ⟨hdr, _, hmH, hbr⟩
  obtain ⟨hdr0, _, htg0, _, _, hmH0⟩ := UnivTcCicEnvWpBase.liveCtor_sep hLh hcFv
  have hhdrEq : hdr = hdr0 := by
    have h1 := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 fvP hdr ▸ h) hmH
    have h2 := sep_mono (fun _ h => LeanObjHdr.bytesRep_atPtr_eq_cell64 fvP hdr0 ▸ h)
      (by fperm hmH0 : (LeanObjHdr.bytesRep.atPtr fvP hdr0 ⋆ _) m)
    have hw := Option.some.inj ((loadVal_cell64 (by fperm h1)).symm.trans
      (loadVal_cell64 (by fperm h2)))
    rw [← LeanObjHdr.fromWord_toWord hdr, hw, LeanObjHdr.fromWord_toWord hdr0]
  rw [hhdrEq, ite_eq_right (by have : hdr0.tag = 1#8 := BitVec.eq_of_toNat_eq (by simpa using htg0)
                               rw [this]; decide)] at hbr
  rcases hbr with ⟨pnm', _, hmPnm', hFind⟩
  have ⟨_, _, _, hGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcFv (k := 0) (by simp) (by simp)
  have hPnm0 := hGet0 (by decide) m hLh (fun r _ => r = (pnmP, ())) (fun _ _ _ _ => False) rfl
  rcases hPnm0 with ⟨v0, _, hm0, hEq0⟩
  have hv0 : v0 = pnmP := (Prod.mk.inj hEq0).1; rw [hv0] at hm0
  have hpnmEq : pnm' = pnmP :=
    Option.some.inj ((loadVal_cell64 (by simpa using hmPnm')).symm.trans
      (loadVal_cell64 (by simpa using hm0)))
  rw [hpnmEq] at hFind
  refine ⟨_, hGetTy (st + 168#64, pnmP, ()) m _ _ ?_, fun _ _ h => h⟩
  have hMono : ∀ {P1 P2 : Post [i64]},
      lkLctxFindDeclSpec (st + 168#64, pnmP, ()) m P1 (fun _ _ _ _ => False) →
      (∀ r m1, P1 r m1 → P2 r m1) →
      lkLctxFindDeclSpec (st + 168#64, pnmP, ()) m P2 (fun _ _ _ _ => False) := by
    intro P1 P2 h1 imp; dsimp only [lkLctxFindDeclSpec] at h1 ⊢
    by_cases h0 : st + 168#64 = 0#64 ∨ pnmP = 0#64
    · rw [ite_eq_left h0] at h1 ⊢; exact imp _ _ h1
    · rw [ite_eq_right h0] at h1 ⊢
      rcases h1 with ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, h6⟩
      exact ⟨NA, tg, hd, ni, pl, ns, Rctx, h1, h2, h3, h4, h5, imp _ _ h6⟩
  dsimp only [lkLctxGetTypeSpec]
  exact hMono hFind fun ⟨d, ⟨⟩⟩ m1 h1 => by
    by_cases hd0 : d = 0#64
    · rw [ite_eq_left hd0] at h1; exact False.elim h1
    · rw [ite_eq_right hd0] at h1 ⊢; exact h1

/-- Every node in `lctxN` is a `cdecl` whose live fvar name has the form `.num pfxNm k`. -/
@[expose] def v2ObsLctxAllFvarPfx (pfxNm : LkName) (H : LkHeapMap)
    (lctxN : List (BitVec 64)) : Prop :=
  ∀ p ∈ lctxN, ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
    ∃ ip fp up tp scD k, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
      LiveNameIn H fp (.num pfxNm k)

/-- `LkTcState.ngen` prefix disjointness from `lctxN`: `pfxNm` is non-numeric (e.g.
`lkKernelFreshName = .str .anonymous "_kernel_fresh"`), every fvar in `lctxN` has the form
`.num pfxNm k`, and `td.ngPfx` realizes a name `tdPfxNm ≠ pfxNm` (automatically guaranteeing
`v2ObsLctxFreshAt tdPfxNm anyIdx H lctxN` AND invariance under all `lk_ngen_next` overflow
rotations `tdPfxNm ↦ .num tdPfxNm 0`!). -/
@[expose] def v2ObsTdNgenFresh (pfxNm : LkName) (H : LkHeapMap)
    (lctxN : List (BitVec 64)) (td : LkDecodeTcStateData) : Prop :=
  (∀ p' k, pfxNm ≠ .num p' k) ∧
  v2ObsLctxAllFvarPfx pfxNm H lctxN ∧
  ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ tdPfxNm ≠ pfxNm

theorem v2ObsWire_lkKernelFreshName_ne_num : ∀ p' k, lkKernelFreshName ≠ .num p' k := by
  intro _ _ h; cases h

theorem v2ObsWire_lctxAllFvarPfx_nil {pfxNm : LkName} {H : LkHeapMap} :
    v2ObsLctxAllFvarPfx pfxNm H [] := fun _ h => nomatch h

theorem v2ObsWire_lctxAllFvarPfx_push {pfxNm : LkName} {H : LkHeapMap} {p : BitVec 64}
    {lctxN : List (BitVec 64)}
    (hp : ∃ dp np sc, LkTwoZoneCtor H LkPersistMap.empty p 0 [dp, np] sc ∧
      ∃ ip fp up tp scD k, LkTwoZoneCtor H LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
        LiveNameIn H fp (.num pfxNm k))
    (htl : v2ObsLctxAllFvarPfx pfxNm H lctxN) : v2ObsLctxAllFvarPfx pfxNm H (p :: lctxN) :=
  fun q hq => (List.mem_cons.mp hq).elim (fun h => h ▸ hp) (htl q)

theorem v2ObsWire_lctxAllFvarPfx_mono {pfxNm : LkName} {H H' : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H S) H H') :
    ∀ {lctxN : List (BitVec 64)} {lh : BitVec 64},
      LiveLctxChainMemSafe H lctxN lh → (lh ≠ 1#64 → HeapReach H S lh) →
      v2ObsLctxAllFvarPfx pfxNm H lctxN → v2ObsLctxAllFvarPfx pfxNm H' lctxN
  | [], _, _, _, _ => fun _ h => nomatch h
  | p :: ps, _, hLc, hR, hPfx => by
    cases hLc with
    | @cons _ dp0 np0 _ _ _ hc _ htl =>
      have hRp : HeapReach H S p := hR (by intro h1; rw [h1] at hc; exact absurd hc.2.1 (by decide))
      obtain ⟨dp, np, sc, hcP, ip, fp, up, tp, scD, k, hcD, hFp⟩ := hPfx p List.mem_cons_self
      have hEqP : dp = dp0 ∧ np = np0 := by
        rcases hc.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
        · rcases hcP.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; exact ⟨rfl, rfl⟩
          · cases h
        · cases h
      have hEdgeD : TwoZoneEdge H LkPersistMap.empty p dp :=
        (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 0) (by simp) (by simp)).1
      have hEdgeN : TwoZoneEdge H LkPersistMap.empty p np :=
        (v2_ctor_obj_cell64 (rt := 0#64) hcP (k := 1) (by simp) (by simp)).1
      have hEdgeF : TwoZoneEdge H LkPersistMap.empty dp fp :=
        (v2_ctor_obj_cell64 (rt := 0#64) hcD (k := 1) (by simp) (by simp)).1
      have hRdp : HeapReach H S dp := TwoZoneReach.step hRp hEdgeD
      have hRfp : HeapReach H S fp := TwoZoneReach.step hRdp hEdgeF
      refine v2ObsWire_lctxAllFvarPfx_push
        ⟨dp, np, sc, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRp hcP,
         ip, fp, up, tp, scD, k, lkTwoZoneCtor_monoOn hle.to_lkHeapMonoOn hRdp hcD,
         liveNameIn_mono_on hle (heapClosed_reach H _) hRfp hFp⟩
        (v2ObsWire_lctxAllFvarPfx_mono hle htl (fun _ => hEqP.2 ▸ TwoZoneReach.step hRp hEdgeN)
          fun q hq => hPfx q (List.mem_cons_of_mem _ hq))

theorem v2ObsWire_lctxAllFvarPfx_suffix {pfxNm : LkName} {H : LkHeapMap}
    {extL lctxSav : List (BitVec 64)}
    (h : v2ObsLctxAllFvarPfx pfxNm H (extL ++ lctxSav)) :
    v2ObsLctxAllFvarPfx pfxNm H lctxSav :=
  fun p hp => h p (List.mem_append_right _ hp)

theorem v2ObsWire_lctxFreshAt_of_tdNgenFresh {pfxNm : LkName} {anyIdx : BitVec 64}
    {H : LkHeapMap} {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData}
    (hWf : LkHeapWf H) (hNg : v2ObsTdNgenFresh pfxNm H lctxN td) :
    ∃ tdPfxNm, LiveNameIn H td.ngPfx tdPfxNm ∧ v2ObsLctxFreshAt tdPfxNm anyIdx H lctxN := by
  obtain ⟨_, hAllPfx, tdPfxNm, hTdPfx, hNe⟩ := hNg
  refine ⟨tdPfxNm, hTdPfx, fun p hp dp np sc fid hcP hEnt k hEq => ?_⟩
  obtain ⟨dp1, _, _, hcP1, _, fp1, _, _, _, k1, hcD1, hFp1⟩ := hAllPfx p hp
  have hDetC : ∀ {q : BitVec 64} {t1 t2 : Nat} {os1 os2 : List (BitVec 64)} {s1 s2 : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty q t1 os1 s1 →
      LkTwoZoneCtor H LkPersistMap.empty q t2 os2 s2 → t1 = t2 ∧ os1 = os2 := fun ha hb => by
    rcases ha.2.2 with ⟨o1, ho1, ht1, _, hp1⟩ | ⟨_, h, _⟩
    · rcases hb.2.2 with ⟨o2, ho2, ht2, _, hp2⟩ | ⟨_, h, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; exact ⟨ht1.symm.trans ht2, rfl⟩
      · cases h
    · cases h
  have hOsP := (hDetC hcP hcP1).2; injection hOsP with hdpEq _; subst hdpEq
  rcases hEnt with ⟨_, fp, _, _, _, _, _, _, hcD, _, hFp, _, _⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hcD, _, _, _, _, _⟩
  · have hOsD := (hDetC hcD hcD1).2
    injection hOsD with _ h1; injection h1 with hfpEq _; subst hfpEq
    have hNmEq := liveNameIn_func hWf hFp hFp1
    rw [hEq] at hNmEq; injection hNmEq with hPfxEq _; exact absurd hPfxEq hNe
  · exact absurd (hDetC hcD hcD1).1 (by decide)

theorem v2ObsWire_tdNgenFresh_mono {pfxNm : LkName} {H1 H2 : LkHeapMap} {lh : BitVec 64}
    {lctxN : List (BitVec 64)} {td : LkDecodeTcStateData} {R : Bag}
    (hLc : LiveLctxChainMemSafe H1 lctxN lh)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R)))) H1 H2)
    (hNg : v2ObsTdNgenFresh pfxNm H1 lctxN td) :
    v2ObsTdNgenFresh pfxNm H2 lctxN td := by
  obtain ⟨hNotNum, hAllPfx, tdPfxNm, hTdPfx, hNe⟩ := hNg
  have hLhR : lh ≠ 1#64 →
      HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R))) lh := fun hne => by
    cases hLc with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]; omega)
  have hNgR : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R))) td.ngPfx :=
    TwoZoneReach.root (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)
  exact ⟨hNotNum, v2ObsWire_lctxAllFvarPfx_mono hle hLc hLhR hAllPfx,
    tdPfxNm, liveNameIn_mono_on hle (heapClosed_reach H1 _) hNgR hTdPfx, hNe⟩

theorem v2ObsWire_tdNgenFresh_suffix {pfxNm : LkName} {H : LkHeapMap}
    {extL lctxSav : List (BitVec 64)} {td : LkDecodeTcStateData}
    (hNg : v2ObsTdNgenFresh pfxNm H (extL ++ lctxSav) td) :
    v2ObsTdNgenFresh pfxNm H lctxSav td :=
  ⟨hNg.1, v2ObsWire_lctxAllFvarPfx_suffix hNg.2.1, hNg.2.2⟩

theorem v2ObsWire_lctxAllFvarPfx_of_fvarTy {H H1 : LkHeapMap}
    {pfxNm : LkName} {ngIdx lh lh1 : BitVec 64} {lctxN lctxN1 : List (BitVec 64)}
    {domE : LkExpr} {S : BitVec 64 → Prop}
    (hLe : LkHeapLeOn (HeapReach H S) H H1) (hWf1 : LkHeapWf H1)
    (hLctx0 : LiveLctxChainMemSafe H lctxN lh)
    (hLhR0 : lh ≠ 1#64 → HeapReach H S lh)
    (hFrL : v2ObsLctxFreshAt pfxNm ngIdx H lctxN)
    (hPfx : v2ObsLctxAllFvarPfx pfxNm H lctxN)
    (hPush : lctxN1 = lh1 :: lctxN)
    (hTy : v2ObsLctxFvarTy H1 lctxN1 (.num pfxNm ngIdx.toNat) domE) :
    v2ObsLctxAllFvarPfx pfxNm H1 lctxN1 := by
  subst hPush
  have hTail := v2ObsWire_lctxAllFvarPfx_mono hLe hLctx0 hLhR0 hPfx
  have hFrTail := v2ObsLctxFreshAt_mono hLe hWf1 hLctx0 hLhR0 (Nat.le_refl _) hFrL
  obtain ⟨q, dp, np, ip, fp, up, tp, idx, un, bi, hq, hc, hcD, hi, hf, hu, ht⟩ := hTy
  rcases List.mem_cons.mp hq with rfl | htl
  · exact v2ObsWire_lctxAllFvarPfx_push ⟨dp, np, _, hc, ip, fp, up, tp, _, ngIdx.toNat, hcD, hf⟩
      hTail
  · have hlt := hFrTail q htl dp np _ (.num pfxNm ngIdx.toNat) hc
      (Or.inl ⟨ip, fp, up, tp, idx, un, domE, bi, hcD, hi, hf, hu, ht⟩) ngIdx.toNat rfl
    omega

theorem v2ObsWire_tdNgenFresh_push {pfxNm : LkName} {ngIdx : BitVec 64} {H1 H2 : LkHeapMap}
    {lh lh2 : BitVec 64} {lctxN lctxN2 : List (BitVec 64)} {td : LkDecodeTcStateData}
    {domE : LkExpr} {R : Bag}
    (hLc : LiveLctxChainMemSafe H1 lctxN lh) (hWf2 : LkHeapWf H2)
    (hFr1 : v2ObsLctxFreshAt pfxNm ngIdx H1 lctxN) (hPush : lctxN2 = lh2 :: lctxN)
    (hFv : v2ObsLctxFvarTy H2 lctxN2 (.num pfxNm ngIdx.toNat) domE)
    (hle : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R)))) H1 H2)
    (hNg : v2ObsTdNgenFresh pfxNm H1 lctxN td) :
    v2ObsTdNgenFresh pfxNm H2 lctxN2 td := by
  have hLhR : lh ≠ 1#64 →
      HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R))) lh := fun hne => by
    cases hLc with
    | nil => exact absurd rfl hne
    | cons _ hc _ _ =>
      exact TwoZoneReach.root (by
        simp only [rcSupp, bagAdd, v2BagOfOptPtr, ite_eq_right hc.1, bagSingle, ↓reduceIte]; omega)
  have hNgR : HeapReach H1 (rcSupp (bagAdd td.bag (bagAdd (v2BagOfOptPtr lh) R))) td.ngPfx :=
    TwoZoneReach.root (by
      simp only [LkDecodeTcStateData.bag, rcSupp, bagAdd, bagSingle, ↓reduceIte]; omega)
  obtain ⟨hNotNum, hAllPfx, tdPfxNm, hTdPfx, hNe⟩ := hNg
  exact ⟨hNotNum, v2ObsWire_lctxAllFvarPfx_of_fvarTy hle hWf2 hLc hLhR hFr1 hAllPfx hPush hFv,
    tdPfxNm, liveNameIn_mono_on hle (heapClosed_reach H1 _) hNgR hTdPfx, hNe⟩

/-- `v2ObsCtorTypeClean lkenv e = true` implies `v2ObsExprClean e = true`. -/
theorem v2ObsWire_ctorTypeClean_to_exprClean {lkenv : LkEnv} :
    ∀ {e : LkExpr}, v2ObsCtorTypeClean lkenv e = true → v2ObsExprClean e = true
  | .forallE _ dom bd _, h => by
    simp only [v2ObsCtorTypeClean, Bool.and_eq_true] at h
    simp only [v2ObsExprClean, Bool.and_eq_true]
    exact ⟨h.1.1.2, v2ObsWire_ctorTypeClean_to_exprClean h.2⟩
  | .bvar _, _ | .fvar _, _ | .mvar _, _ | .sort _, _ | .const _ _, _ | .lit _, _ => rfl
  | .app _ _, h | .lam _ _ _ _, h | .letE _ _ _ _ _, h | .mdata _ _, h | .proj _ _ _, h =>
    (Bool.and_eq_true _ _ ▸ h).2

/-- On an all-`cdecl` live local context (`v2ObsLctxAllCdecl`), `v2FvarInLctx` directly yields
`∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE`. -/
theorem v2ObsWire_fvarInLctx_to_fvarTy {H : LkHeapMap} {lctxN : List (BitVec 64)}
    {fid : LkName} (hCd : v2ObsLctxAllCdecl H lctxN) (hIn : v2FvarInLctx H lctxN fid) :
    ∃ tyE, v2ObsLctxFvarTy H lctxN fid tyE := by
  obtain ⟨p, dp, np, hp, hcP, hEnt⟩ := hIn
  obtain ⟨dp0, np0, sc0, hcP0, ip0, fp0, up0, tp0, scD0, hcD0⟩ := hCd p hp
  have hEqP : dp0 = dp := by
    rcases hcP.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, h, _⟩
    · rcases hcP0.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, h, _⟩
      · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2; rfl
      · cases h
    · cases h
  subst hEqP
  have hDetTag : ∀ {q : BitVec 64} {t1 t2 : Nat} {os1 os2 : List (BitVec 64)}
      {sc1 sc2 : List UInt8},
      LkTwoZoneCtor H LkPersistMap.empty q t1 os1 sc1 →
      LkTwoZoneCtor H LkPersistMap.empty q t2 os2 sc2 → t1 = t2 := fun ha hb => by
    rcases ha.2.2 with ⟨o1, ho1, ht1, _, _⟩ | ⟨_, h, _⟩
    · rcases hb.2.2 with ⟨o2, ho2, ht2, _, _⟩ | ⟨_, h, _⟩
      · rw [ho1] at ho2; cases ho2; exact ht1.symm.trans ht2
      · cases h
    · cases h
  rcases hEnt with ⟨ip, fp, up, tp, idx, un, tyE, bi, hcD, hIdx, hFp, hUp, hTy⟩ |
    ⟨_, _, _, _, _, _, _, _, _, hcD, _, _, _, _, _⟩
  · exact ⟨tyE, p, dp0, np, ip, fp, up, tp, idx, un, bi, hp, hcP, hcD, hIdx, hFp, hUp, hTy⟩
  · exact absurd (hDetTag hcD0 hcD) (by decide)

/-- **Initial-State Non-Vacuity (`v2ObsWire_init_state_ok`):**
shows that the real initial state of `lk_sf_v2_ad_add_inductive` (any clean `lkenv` +
`LkEnvDataReflectsLkEnv` + fresh/cleared OR version-stale `td` + empty `lctxN = []` +
`v2ObsCtorFieldsClean lkenv lkIt = true`) simultaneously satisfies ALL 4 pure-data invariants! -/
theorem v2ObsWire_init_state_ok {H : LkHeapMap} {ext : AllocMap} {envRaw ng : BitVec 64}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {lkenv : LkEnv}
    {lkIt : LkInductiveType} {pfxNm : LkName}
    (hEnv : sfSafeEnvInv (H, ext) envRaw ed) (hWf : LkHeapWf H)
    (hRef : LkEnvDataReflectsLkEnv H ed lkenv)
    (hTdFresh : td.envVer ≠ lkTcEnvVerTag envRaw ed.ver ∨
      ((∀ s ∈ td.c1.slots, s.st = 0#32) ∧ (∀ s ∈ td.c2.slots, s.st = 0#32) ∧
       (∀ s ∈ td.c3.slots, s.st = 0#32)))
    (hClean : v2ObsCtorFieldsClean lkenv lkIt = true) :
    v2ObsEnvSlotsMatch H ed lkenv ∧
    v2ObsLctxAllCdecl H [] ∧
    v2ObsTcCachesReadyAt pfxNm ng H envRaw ed [] td ∧
    v2ObsCtorFieldsClean lkenv lkIt = true := by
  refine ⟨v2ObsWire_envSlotsMatch_of_reflects hEnv hWf hRef, (fun _ h => nomatch h), ?_, hClean⟩
  rcases hTdFresh with hNe | ⟨hc1, hc2, hc3⟩
  · exact Or.inl hNe
  · exact Or.inr ⟨v2Obs_tcCachesOk_of_cleared hc1 hc2 hc3, v2Obs_c1FreshAt_of_cleared hc1⟩

end

/-! ## 2. Same-Memory Determinism & Transfer Lemmas (for `v2ObsEnvConj`) -/

private theorem wb_cell64_eq {a v1 v2 : BitVec 64} {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (cell64 a v1 ⋆ F1) m) (h2 : (cell64 a v2 ⋆ F2) m) : v1 = v2 :=
  Option.some.inj ((loadVal_cell64 h1).symm.trans (loadVal_cell64 h2))

private theorem wb_cell32_eq {a : BitVec 64} {v1 v2 : BitVec 32} {F1 F2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i32) a v1 ⋆ F1) m) (h2 : (cell (t := i32) a v2 ⋆ F2) m) :
    v1 = v2 :=
  v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
    have h := congrArg (scalarFromBytes i32) hxy
    rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h

private theorem wb_liveHeapInv_split_ro {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64}
    (h : LkLiveHeapInv rt H m) :
    ∃ mObj R, LkCoreObjsRo H mObj ∧ (Eq mObj ⋆ R) m := by
  obtain ⟨F, hm⟩ := h
  obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨lv, hA'⟩ := lkLiveHeapInvCore_iff_at.mp hA
  obtain ⟨_, _, mObj, hRo, hmSp, _⟩ := lkLiveHeapInvCoreAt_split_mObj
    (sep_iff.mpr ⟨mA, mB, hu, hd, hA', hB⟩)
  exact ⟨mObj, _, hRo, by fperm hmSp⟩

private theorem wb_bool_of_u8 {a b : Bool}
    (h : [if a then (1 : UInt8) else 0] = [if b then (1 : UInt8) else 0]) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem wb_u8_to_bool {a b : Bool}
    (h : (if a then (1 : UInt8) else 0) = (if b then (1 : UInt8) else 0)) : a = b := by
  cases a <;> cases b <;> simp at h ⊢

private theorem wb_ofInt_toBytes_4 (a : BitVec 32) :
    BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 a.toInt)) = a :=
  scalarFromBytes_toBytes i32 rfl a

private theorem wb_hints_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    {p : BitVec 64} {h1 h2 : LkReducibilityHints}
    (r1 : h1.Realizes H1 LkPersistMap.empty p) (r2 : h2.Realizes H2 LkPersistMap.empty p) :
    h1 = h2 := by
  cases h1 <;> cases h2 <;> simp only [LkReducibilityHints.Realizes] at r1 r2
  · rfl
  · rw [r1] at r2; exact absurd r2 (by decide)
  · subst r1; exact absurd (core_isScalar_of_liveCtor r2).2 (by decide)
  · rw [r1] at r2; exact absurd r2 (by decide)
  · rfl
  · subst r1; exact absurd (core_isScalar_of_liveCtor r2).2 (by decide)
  · subst r2; exact absurd (core_isScalar_of_liveCtor r1).2 (by decide)
  · subst r2; exact absurd (core_isScalar_of_liveCtor r1).2 (by decide)
  · rename_i a b
    obtain ⟨_, _, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 r1 r2
    have hSc' := hSc (by simp [scalarToBytes, Ty.bytes, Int.toBytes_length])
    have hB := congrArg (fun bs => BitVec.ofInt 32 (Int.ofBytes bs)) hSc'
    change BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 a.toInt)) =
      BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 b.toInt)) at hB
    rw [wb_ofInt_toBytes_4, wb_ofInt_toBytes_4] at hB
    exact congrArg LkReducibilityHints.regularHint hB

private theorem wb_safety_det {a b : LkDefSafety} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> simp [LkDefSafety.toU8] at h ⊢

private theorem wb_quotKind_det {a b : LkQuotKind} (h : a.toU8 = b.toU8) : a = b := by
  cases a <;> cases b <;> simp [LkQuotKind.toU8] at h ⊢

private theorem wb_sameMem_cinfo_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {c1 c2 : LkConstInfo}
    (h1 : LiveCInfoIn H1 p c1) (h2 : LiveCInfoIn H2 p c2) : c1 = c2 := by
  have hNmList : ∀ {q : BitVec 64} {l1 l2 : List LkName},
      LkListRealizes H1 LkPersistMap.empty (LkName.Realizes H1 LkPersistMap.empty) l1 q →
      LkListRealizes H2 LkPersistMap.empty (LkName.Realizes H2 LkPersistMap.empty) l2 q →
      l1 = l2 := fun x y =>
    sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
      (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
      (fun _ _ _ a b => sameMem_name_det hRo1 hRo2 hm1 hm2 a b) x y
  cases c1 with
  | axInfo a1 =>
    cases c2 with
    | axInfo a2 =>
      rcases a1 with ⟨_, _⟩; rcases a2 with ⟨_, _⟩
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, wb_bool_of_u8 (hScV rfl)]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | defnInfo d1 =>
    cases c2 with
    | defnInfo d2 =>
      rcases d1 with ⟨_, _, _, s1, _⟩; rcases d2 with ⟨_, _, _, s2, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, hp1, ap1, hcv1, hr1, hv1, hh1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, hp2, ap2, hcv2, hr2, hv2, hh2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2
      injection htl2 with h3' htl3; injection htl3 with h4' _
      subst h1' h2' h3' h4'
      have hSc' := hScV rfl
      have hsEq : s1 = s2 := by cases s1 <;> cases s2 <;> simp [LkDefSafety.toU8] at hSc' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        wb_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq, hNmList ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | thmInfo t1 =>
    cases c2 with
    | thmInfo t2 =>
      rcases t1 with ⟨_, _, _⟩; rcases t2 with ⟨_, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' _
      subst h1' h2' h3'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        hNmList ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | opaqueInfo o1 =>
    cases c2 with
    | opaqueInfo o2 =>
      rcases o1 with ⟨_, _, _, _⟩; rcases o2 with ⟨_, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' _
      subst h1' h2' h3'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        wb_bool_of_u8 (hScV rfl), hNmList ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | quotInfo q1 =>
    cases c2 with
    | quotInfo q2 =>
      rcases q1 with ⟨_, k1⟩; rcases q2 with ⟨_, k2⟩
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      have hSc' := hScV rfl
      have hkEq : k1 = k2 := by cases k1 <;> cases k2 <;> simp [LkQuotKind.toU8] at hSc' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, hkEq]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | inductInfo i1 =>
    cases c2 with
    | inductInfo i2 =>
      rcases i1 with ⟨_, _, _, _, _, _, r1, u1, n1, p1, k1, e1, l1, rf1⟩
      rcases i2 with ⟨_, _, _, _, _, _, r2, u2, n2, p2, k2, e2, l2, rf2⟩
      rcases h1 with ⟨v1, hc1, hrf1, cv1, np1, ni1, al1, ct1, nn1, hcv1, hr1, hnp1, hni1,
        hal1, hct1, hnn1⟩
      rcases h2 with ⟨v2, hc2, hrf2, cv2, np2, ni2, al2, ct2, nn2, hcv2, hr2, hnp2, hni2,
        hal2, hct2, hnn2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with e1' t1; injection t1 with e2' t2; injection t2 with e3' t3
      injection t3 with e4' t4; injection t4 with e5' t5; injection t5 with e6' _
      subst e1' e2' e3' e4' e5' e6' hrf1 hrf2
      have hSc' := hScV rfl
      simp only [List.cons.injEq] at hSc'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hni1 hni2, hNmList hal1 hal2, hNmList hct1 hct2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnn1 hnn2, wb_u8_to_bool hSc'.1,
        wb_u8_to_bool hSc'.2.1, wb_u8_to_bool hSc'.2.2.1, wb_u8_to_bool hSc'.2.2.2.1,
        wb_u8_to_bool hSc'.2.2.2.2.1, wb_u8_to_bool hSc'.2.2.2.2.2.1,
        wb_u8_to_bool hSc'.2.2.2.2.2.2.1]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | ctorInfo k1 =>
    cases c2 with
    | ctorInfo k2 =>
      rcases k1 with ⟨_, _, _, _, _, _⟩; rcases k2 with ⟨_, _, _, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, in1, ci1, np1, nf1, hcv1, hr1, hin1, hci1, hnp1, hnf1⟩
      rcases h2 with ⟨v2, hc2, cv2, in2, ci2, np2, nf2, hcv2, hr2, hin2, hci2, hnp2, hnf2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with e1 t1; injection t1 with e2 t2; injection t2 with e3 t3
      injection t3 with e4 t4; injection t4 with e5 _
      subst e1 e2 e3 e4 e5
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_name_det hRo1 hRo2 hm1 hm2 hin1 hin2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hci1 hci2, sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnf1 hnf2, wb_bool_of_u8 (hScV rfl)]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | recInfo r1 =>
    cases c2 with
    | recInfo r2 =>
      rcases r1 with ⟨_, _, _, _, _, _, _, _, _⟩; rcases r2 with ⟨_, _, _, _, _, _, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, a1, np1, ni1, nm1, nmin1, ru1, hcv1, hr1, ha1, hnp1, hni1,
        hnm1, hnmin1, hru1⟩
      rcases h2 with ⟨v2, hc2, cv2, a2, np2, ni2, nm2, nmin2, ru2, hcv2, hr2, ha2, hnp2, hni2,
        hnm2, hnmin2, hru2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with e1 t1; injection t1 with e2 t2; injection t2 with e3 t3
      injection t3 with e4 t4; injection t4 with e5 t5; injection t5 with e6 t6
      injection t6 with e7 _
      subst e1 e2 e3 e4 e5 e6 e7
      have hSc' := hScV rfl; injection hSc' with b1 bt1; injection bt1 with b2 _
      have hRules : ∀ {q : BitVec 64} {l1 l2 : List LkRecursorRule},
          LkListRealizes H1 LkPersistMap.empty (LkRecursorRule.Realizes H1 LkPersistMap.empty)
            l1 q →
          LkListRealizes H2 LkPersistMap.empty (LkRecursorRule.Realizes H2 LkPersistMap.empty)
            l2 q → l1 = l2 := fun x y =>
        sameMem_list_det hRo1 hRo2 hm1 hm2 (fun _ a b ha hb => by
          rcases a with ⟨_, _, _⟩; rcases b with ⟨_, _, _⟩
          rcases ha with ⟨p1, p2, p3, hca, h1a, h2a, h3a⟩
          rcases hb with ⟨q1, q2, q3, hcb, h1b, h2b, h3b⟩
          obtain ⟨_, hOr, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb
          injection hOr with s1 st1; injection st1 with s2 st2; injection st2 with s3 _
          subst s1 s2 s3
          rw [sameMem_name_det hRo1 hRo2 hm1 hm2 h1a h1b, sameMem_nat_det hRo1 hRo2 hm1 hm2 h2a h2b,
            sameMem_expr_det hRo1 hRo2 hm1 hm2 h3a h3b]) x y
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, hNmList ha1 ha2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2, sameMem_nat_det hRo1 hRo2 hm1 hm2 hni1 hni2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnm1 hnm2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnmin1 hnmin2,
        hRules hru1 hru2, wb_u8_to_bool b1, wb_u8_to_bool b2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)

public section

/-- Same-memory `LiveNameIn` determinism on any two `LkLiveHeapInv` realizations of `m`. -/
theorem v2ObsWire_liveHeapInv_name_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {n1 n2 : LkName}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hn1 : LiveNameIn H1 p n1) (hn2 : LiveNameIn H2 p n2) : n1 = n2 := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wb_liveHeapInv_split_ro h1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wb_liveHeapInv_split_ro h2
  exact sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2

/-- Same-memory `LiveCInfoIn` determinism on any two `LkLiveHeapInv` realizations of `m`. -/
theorem v2ObsWire_liveHeapInv_cinfo_det {rt : BitVec 64} {H1 H2 : LkHeapMap} {m : Mem 64}
    {p : BitVec 64} {c1 c2 : LkConstInfo}
    (h1 : LkLiveHeapInv rt H1 m) (h2 : LkLiveHeapInv rt H2 m)
    (hc1 : LiveCInfoIn H1 p c1) (hc2 : LiveCInfoIn H2 p c2) : c1 = c2 := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wb_liveHeapInv_split_ro h1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wb_liveHeapInv_split_ro h2
  exact wb_sameMem_cinfo_det hRo1 hRo2 hm1 hm2 hc1 hc2

/-- Environment metadata alignment (`quotInit` flag bit-0 and `trustLevel`) between
`LkDecodeEnvData` and logical `LkEnv`. -/
@[expose] def v2ObsEnvMetaMatch (ed : LkDecodeEnvData) (lkenv : LkEnv) : Prop :=
  ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit ∧ ed.tl.toNat = lkenv.trustLevel

/-- Equality of `qi` and `tl` across ANY two `LkDecodeEnvData.mem` realizations of `envRaw` in the
same memory `m`. -/
theorem v2ObsWire_mem_envMeta_eq {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {envRaw : BitVec 64} {ed1 ed2 : LkDecodeEnvData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hm1 : (ed1.mem (H1, ext1) envRaw ⋆ R1) m) (hm2 : (ed2.mem (H2, ext2) envRaw ⋆ R2) m) :
    ed1.qi = ed2.qi ∧ ed1.tl = ed2.tl := by
  have unpack : ∀ {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R : Mem 64 → Prop},
      sfSafeEnvInv (H, ext) envRaw ed → (ed.mem (H, ext) envRaw ⋆ R) m →
      ∃ RF, (cell (t := i32) (envRaw + 32#64) ed.qi ⋆
        cell (t := i32) (envRaw + 36#64) ed.tl ⋆ RF) m := by
    intro H ext ed R hE hm
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hE.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF1, hM1⟩ := unpack hEnv1 hm1; obtain ⟨RF2, hM2⟩ := unpack hEnv2 hm2
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m → (cell (t := i32) a v2 ⋆ G2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  exact ⟨hEq32 (by fperm hM1) (by fperm hM2), hEq32 (by fperm hM1) (by fperm hM2)⟩

/-- Any two `LkDecodeEnvData` realizations of the same `envRaw` in the same memory `m` have
identical `es`, `cap`, `ver`, and `slots`! -/
theorem v2ObsWire_mem_envData_eq {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {envRaw : BitVec 64} {ed1 ed2 : LkDecodeEnvData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hm1 : (ed1.mem (H1, ext1) envRaw ⋆ R1) m) (hm2 : (ed2.mem (H2, ext2) envRaw ⋆ R2) m) :
    ed1.es = ed2.es ∧ ed1.cap = ed2.cap ∧ ed1.ver = ed2.ver ∧ ed1.slots = ed2.slots := by
  have unpack : ∀ {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData} {R : Mem 64 → Prop},
      sfSafeEnvInv (H, ext) envRaw ed → (ed.mem (H, ext) envRaw ⋆ R) m →
      ed.slots.length = ed.cap.toNat ∧
      ∃ RF, (lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen ⋆
        (if ed.es = 0#64 then emp else lkEnvSlots ed.es ed.slots) ⋆ RF) m := by
    intro H ext ed R hE hm
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hm
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have h0 := hE.2.1 hes
      refine ⟨by rw [h0.1, h0.2.2.2.1]; rfl, R, ?_⟩
      rw [ite_eq_left hes, sep_emp, hes]
      exact sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
    · rw [ite_eq_right hes, (hE.2.2 hes).2.2.2.2.2.1] at hEm
      refine ⟨(hE.2.2 hes).2.2.2.2.2.2.1,
        UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32)
          (Slab.allocCap (ed.cap.toNat * 32)) ⋆ R, ?_⟩
      rw [ite_eq_right hes]
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩; fperm t
  obtain ⟨hL1, RF1, hM1⟩ := unpack hEnv1 hm1
  obtain ⟨hL2, RF2, hM2⟩ := unpack hEnv2 hm2
  have hesEq : ed1.es = ed2.es := by
    unfold lkEnvFullMem lkEnvStructMem at hM1 hM2
    exact wb_cell64_eq (by fperm hM1) (by fperm hM2)
  have hcapEq : ed1.cap = ed2.cap := by
    unfold lkEnvFullMem lkEnvStructMem at hM1 hM2
    exact wb_cell64_eq (by fperm hM1) (by fperm hM2)
  have hverEq : ed1.ver = ed2.ver := by
    unfold lkEnvFullMem lkEnvStructMem at hM1 hM2
    exact wb_cell64_eq (by fperm hM1) (by fperm hM2)
  refine ⟨hesEq, hcapEq, hverEq, ?_⟩
  by_cases hes : ed1.es = 0#64
  · rw [(hEnv1.2.1 hes).2.2.2.1, (hEnv2.2.1 (hesEq.symm.trans hes)).2.2.2.1]
  · rw [ite_eq_right hes] at hM1
    rw [ite_eq_right (hesEq ▸ hes), ← hesEq] at hM2
    have go : ∀ {base : BitVec 64} {s1 s2 : List LkEnvSlot} {Q1 Q2 : Mem 64 → Prop},
        s1.length = s2.length → (lkEnvSlots base s1 ⋆ Q1) m → (lkEnvSlots base s2 ⋆ Q2) m →
        s1 = s2 := by
      intro base s1; induction s1 generalizing base with
      | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
      | cons a as ih =>
        intro s2 Q1 Q2 hl ha hb; cases s2 with
        | nil => simp at hl
        | cons b bs =>
          simp only [lkEnvSlots] at ha hb
          rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
          dsimp only [LkEnvSlot.atPtr] at ha hb
          have e0 : a0 = b0 := wb_cell64_eq (by fperm ha) (by fperm hb)
          have e1 : a1 = b1 := wb_cell64_eq (by fperm ha) (by fperm hb)
          have e2 : a2 = b2 := wb_cell64_eq (by fperm ha) (by fperm hb)
          have e3 : a3 = b3 := wb_cell64_eq (by fperm ha) (by fperm hb)
          subst e0 e1 e2 e3
          exact congrArg _ (ih (Nat.succ.inj hl) (by fperm ha) (by fperm hb))
    exact go (by rw [hL1, hL2, hcapEq]) (by fperm hM1) (by fperm hM2)

/-- Transfer `v2ObsEnvSlotsMatch` across ANY two realizations of the same `envRaw` in the same
memory `m` (enabling zero-duplication `v2ObsEnvConj` composition!). -/
theorem v2ObsWire_mem_envSlotsMatch_transfer {rt envRaw : BitVec 64} {H1 H2 : LkHeapMap}
    {ext1 ext2 : AllocMap} {ed1 ed2 : LkDecodeEnvData} {R1 R2 : Mem 64 → Prop} {lkenv : LkEnv}
    {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hm1 : (ed1.mem (H1, ext1) envRaw ⋆ R1) m) (hm2 : (ed2.mem (H2, ext2) envRaw ⋆ R2) m)
    (hMatch1 : v2ObsEnvSlotsMatch H1 ed1 lkenv) :
    v2ObsEnvSlotsMatch H2 ed2 lkenv := by
  obtain ⟨_, _, _, hslEq⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hm1 hm2
  intro s hs hu nm2 ci2 hnm2 hci2
  have hs1 : s ∈ ed1.slots := hslEq ▸ hs
  by_cases hes1 : ed1.es = 0#64
  · rw [(hEnv1.2.1 hes1).2.2.2.1] at hs1; cases hs1
  · obtain ⟨nm1, ci1, hnm1, _, hci1, _⟩ :=
      (hEnv1.2.2 hes1).2.2.2.2.2.2.2.2.2.2.1 s hs1 hu
    have hEqN := v2ObsWire_liveHeapInv_name_det hLh1 hLh2 hnm1 hnm2
    have hEqC := v2ObsWire_liveHeapInv_cinfo_det hLh1 hLh2 hci1 hci2
    subst hEqN; subst hEqC
    exact hMatch1 s hs1 hu nm1 ci1 hnm1 hci1

/-- Transfer `v2ObsLctxAllCdecl` (and prove `lctxN1 = lctxN2`) across ANY two `LkLiveHeapInv`
realizations of the same `lh` in the same memory `m`! -/
theorem v2ObsWire_mem_lctxAllCdecl_transfer {rt lh : BitVec 64} {H1 H2 : LkHeapMap}
    {lctxN1 lctxN2 : List (BitVec 64)} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hAll1 : v2ObsLctxAllCdecl H1 lctxN1) :
    lctxN1 = lctxN2 ∧ v2ObsLctxAllCdecl H2 lctxN2 := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wb_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wb_liveHeapInv_split_ro hLh2
  have go : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H1 ns1 p → LiveLctxChainMemSafe H2 ns2 p →
      v2ObsLctxAllCdecl H1 ns1 → ns1 = ns2 ∧ v2ObsLctxAllCdecl H2 ns2 := by
    intro p ns1 ns2 h1
    induction h1 generalizing ns2 with
    | nil =>
      intro h2 _
      cases h2 with
      | nil => exact ⟨rfl, fun _ h => nomatch h⟩
      | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
    | @cons p dp1 np1 rest1 fid1 _ hc1 _ hrest1 ih =>
      intro h2 hAll
      cases h2 with
      | nil => exact absurd hc1.2.1 (by decide)
      | @cons _ dp2 np2 rest2 fid2 _ hc2 hent2 hrest2 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
        injection hOs with hdp htl; injection htl with hnp _
        cases hdp; cases hnp
        obtain ⟨hTailEq, hTailCd⟩ := ih hrest2 (fun x hx => hAll x (List.mem_cons_of_mem p hx))
        obtain ⟨dpA, npA, scA, hcA, ipA, fpA, upA, tpA, scDA, hcDA⟩ := hAll p List.mem_cons_self
        obtain ⟨_, hOsA, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcA hc2
        injection hOsA with hdpA _; subst hdpA
        have hHead2 : ∃ dp np sc, LkTwoZoneCtor H2 LkPersistMap.empty p 0 [dp, np] sc ∧
            ∃ ip fp up tp scD, LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] scD := by
          rcases hent2 with ⟨ip2, fp2, up2, tp2, _, _, _, _, hcD2, _, _, _, _⟩ |
            ⟨ip2, fp2, up2, tp2, vp2, _, _, _, _, hcD2, _, _, _, _, _⟩
          · exact ⟨dpA, np1, _, hc2, ip2, fp2, up2, tp2, _, hcD2⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2).1 (by decide)
        exact ⟨congrArg (p :: ·) hTailEq, v2Obs_lctxAllCdecl_push hHead2 hTailCd⟩
  exact go hLc1 hLc2 hAll1

/-- Transfer `v2ObsLctxAllCdeclNoLet` across ANY two live-heap realizations of `lh` in the same
memory `m`! -/
theorem v2ObsWire_mem_lctxAllCdeclNoLet_transfer {rt lh : BitVec 64} {H1 H2 : LkHeapMap}
    {lctxN1 lctxN2 : List (BitVec 64)} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hAll1 : v2ObsLctxAllCdeclNoLet H1 lctxN1) :
    lctxN1 = lctxN2 ∧ v2ObsLctxAllCdeclNoLet H2 lctxN2 := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wb_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wb_liveHeapInv_split_ro hLh2
  have go : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H1 ns1 p → LiveLctxChainMemSafe H2 ns2 p →
      v2ObsLctxAllCdeclNoLet H1 ns1 → ns1 = ns2 ∧ v2ObsLctxAllCdeclNoLet H2 ns2 := by
    intro p ns1 ns2 h1
    induction h1 generalizing ns2 with
    | nil =>
      intro h2 _
      cases h2 with
      | nil => exact ⟨rfl, fun _ h => nomatch h⟩
      | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
    | @cons p dp1 np1 rest1 fid1 _ hc1 _ hrest1 ih =>
      intro h2 hAll
      cases h2 with
      | nil => exact absurd hc1.2.1 (by decide)
      | @cons _ dp2 np2 rest2 fid2 _ hc2 hent2 hrest2 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
        injection hOs with hdp htl; injection htl with hnp _
        cases hdp; cases hnp
        obtain ⟨hTailEq, hTailCd⟩ := ih hrest2 (fun x hx => hAll x (List.mem_cons_of_mem p hx))
        obtain ⟨dpA, npA, scA, hcA, ipA, fpA, upA, tpA, scDA, tyA, hcDA, hTyA, hNlA, hLcA,
            hNlitA⟩ :=
          hAll p List.mem_cons_self
        obtain ⟨_, hOsA, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcA hc2
        injection hOsA with hdpA _; subst hdpA
        have hHead2 : ∃ dp np sc, LkTwoZoneCtor H2 LkPersistMap.empty p 0 [dp, np] sc ∧
            ∃ ip fp up tp scD tyE, LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
              LiveExprIn H2 tp tyE ∧ v2ObsExprNoLet tyE = true ∧
              tyE.structLooseBVarRange = 0 ∧ v2ObsExprNoLit tyE = true := by
          rcases hent2 with ⟨ip2, fp2, up2, tp2, _, _, ty2, _, hcD2, _, _, _, hTy2⟩ |
            ⟨ip2, fp2, up2, tp2, vp2, _, _, _, _, hcD2, _, _, _, _, _⟩
          · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2
            injection hOsD with _ d1; injection d1 with _ d2; injection d2 with _ d3
            injection d3 with htpEq _; subst htpEq
            have hTyEq := sameMem_expr_det hRo1 hRo2 hm1 hm2 hTyA hTy2
            exact ⟨dpA, np1, _, hc2, ip2, fp2, up2, tpA, _, ty2, hcD2, hTy2,
              hTyEq ▸ hNlA, hTyEq ▸ hLcA, hTyEq ▸ hNlitA⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2).1 (by decide)
        exact ⟨congrArg (p :: ·) hTailEq, v2Obs_lctxAllCdeclNoLet_push hHead2 hTailCd⟩
  exact go hLc1 hLc2 hAll1

/-- Transfer `v2ObsLctxAllForallDom` across ANY two live-heap realizations of `lh` in the same
memory `m`! -/
theorem v2ObsWire_mem_lctxAllForallDom_transfer {rt lh : BitVec 64} {t : LkExpr}
    {H1 H2 : LkHeapMap} {lctxN1 lctxN2 : List (BitVec 64)} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hAll1 : v2ObsLctxAllForallDom t H1 lctxN1) :
    lctxN1 = lctxN2 ∧ v2ObsLctxAllForallDom t H2 lctxN2 := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wb_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wb_liveHeapInv_split_ro hLh2
  have go : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H1 ns1 p → LiveLctxChainMemSafe H2 ns2 p →
      v2ObsLctxAllForallDom t H1 ns1 → ns1 = ns2 ∧ v2ObsLctxAllForallDom t H2 ns2 := by
    intro p ns1 ns2 h1
    induction h1 generalizing ns2 with
    | nil =>
      intro h2 _; cases h2 with
      | nil => exact ⟨rfl, fun _ h => nomatch h⟩
      | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
    | @cons p dp1 np1 rest1 fid1 _ hc1 _ hrest1 ih =>
      intro h2 hAll; cases h2 with
      | nil => exact absurd hc1.2.1 (by decide)
      | @cons _ dp2 np2 rest2 fid2 _ hc2 hent2 hrest2 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
        injection hOs with hdp htl; injection htl with hnp _; cases hdp; cases hnp
        obtain ⟨hTailEq, hTailFd⟩ := ih hrest2 (fun x hx => hAll x (List.mem_cons_of_mem p hx))
        obtain ⟨dpA, npA, scA, hcA, ipA, fpA, upA, tpA, scDA, tyA, hcDA, hTyA, hDomA⟩ :=
          hAll p List.mem_cons_self
        obtain ⟨_, hOsA, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcA hc2
        injection hOsA with hdpA _; subst hdpA
        have hHead2 : ∃ dp np sc, LkTwoZoneCtor H2 LkPersistMap.empty p 0 [dp, np] sc ∧
            ∃ ip fp up tp scD tyE, LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
              LiveExprIn H2 tp tyE ∧ ∃ fids, v2ObsIsForallDomAt fids t tyE := by
          rcases hent2 with ⟨ip2, fp2, up2, tp2, _, _, ty2, _, hcD2, _, _, _, hTy2⟩ |
            ⟨ip2, fp2, up2, tp2, vp2, _, _, _, _, hcD2, _, _, _, _, _⟩
          · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2
            injection hOsD with _ d1; injection d1 with _ d2; injection d2 with _ d3
            injection d3 with htpEq _; subst htpEq
            have hTyEq := sameMem_expr_det hRo1 hRo2 hm1 hm2 hTyA hTy2
            exact ⟨dpA, np1, _, hc2, ip2, fp2, up2, tpA, _, ty2, hcD2, hTy2, hTyEq ▸ hDomA⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2).1 (by decide)
        exact ⟨congrArg (p :: ·) hTailEq, v2Obs_lctxAllForallDom_push hHead2 hTailFd⟩
  exact go hLc1 hLc2 hAll1

/-- Transfer `v2ObsLctxAllFvarPfx` across ANY two live-heap realizations of `lh` in the same
memory `m`! -/
theorem v2ObsWire_mem_lctxAllFvarPfx_transfer {rt lh : BitVec 64} {pfxNm : LkName}
    {H1 H2 : LkHeapMap} {lctxN1 lctxN2 : List (BitVec 64)} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hAll1 : v2ObsLctxAllFvarPfx pfxNm H1 lctxN1) :
    lctxN1 = lctxN2 ∧ v2ObsLctxAllFvarPfx pfxNm H2 lctxN2 := by
  obtain ⟨mObj1, _, hRo1, hm1⟩ := wb_liveHeapInv_split_ro hLh1
  obtain ⟨mObj2, _, hRo2, hm2⟩ := wb_liveHeapInv_split_ro hLh2
  have go : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)},
      LiveLctxChainMemSafe H1 ns1 p → LiveLctxChainMemSafe H2 ns2 p →
      v2ObsLctxAllFvarPfx pfxNm H1 ns1 → ns1 = ns2 ∧ v2ObsLctxAllFvarPfx pfxNm H2 ns2 := by
    intro p ns1 ns2 h1
    induction h1 generalizing ns2 with
    | nil =>
      intro h2 _
      cases h2 with
      | nil => exact ⟨rfl, fun _ h => nomatch h⟩
      | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
    | @cons p dp1 np1 rest1 fid1 _ hc1 _ hrest1 ih =>
      intro h2 hAll
      cases h2 with
      | nil => exact absurd hc1.2.1 (by decide)
      | @cons _ dp2 np2 rest2 fid2 _ hc2 hent2 hrest2 =>
        obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
        injection hOs with hdp htl; injection htl with hnp _
        cases hdp; cases hnp
        obtain ⟨hTailEq, hTailPfx⟩ := ih hrest2 (fun x hx => hAll x (List.mem_cons_of_mem p hx))
        obtain ⟨dpA, npA, scA, hcA, ipA, fpA, upA, tpA, scDA, kA, hcDA, hFpA⟩ :=
          hAll p List.mem_cons_self
        obtain ⟨_, hOsA, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcA hc2
        injection hOsA with hdpA _; subst hdpA
        have hHead2 : ∃ dp np sc, LkTwoZoneCtor H2 LkPersistMap.empty p 0 [dp, np] sc ∧
            ∃ ip fp up tp scD k, LkTwoZoneCtor H2 LkPersistMap.empty dp 0 [ip, fp, up, tp] scD ∧
              LiveNameIn H2 fp (.num pfxNm k) := by
          rcases hent2 with ⟨ip2, fp2, up2, tp2, _, _, _, _, hcD2, _, hFp2, _, _⟩ |
            ⟨ip2, fp2, up2, tp2, vp2, _, _, _, _, hcD2, _, _, _, _, _⟩
          · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2
            injection hOsD with _ d1; injection d1 with hfpEq _; subst hfpEq
            have hNmEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hFpA hFp2
            exact ⟨dpA, np1, _, hc2, ip2, fpA, up2, tp2, _, kA, hcD2, hNmEq ▸ hFp2⟩
          · exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcDA hcD2).1 (by decide)
        exact ⟨congrArg (p :: ·) hTailEq, v2ObsWire_lctxAllFvarPfx_push hHead2 hTailPfx⟩
  exact go hLc1 hLc2 hAll1

/-- Any two `LkDecodeTcStateData` realizations of the same `stRaw` in the same memory `m` have
equal `td1.ngPfx = td2.ngPfx`! -/
theorem v2ObsWire_mem_tdNgPfx_eq {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {td1 td2 : LkDecodeTcStateData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (h1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R1) m)
    (h2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R2) m) :
    td1.ngPfx = td2.ngPfx := by
  have ⟨_, c1⟩ : ∃ R, (cell64 (stRaw + 24#64) td1.ngPfx ⋆ R) m :=
    ⟨_, by unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at h1; fperm h1⟩
  have ⟨_, c2⟩ : ∃ R, (cell64 (stRaw + 24#64) td2.ngPfx ⋆ R) m :=
    ⟨_, by unfold LkDecodeTcStateData.mem TypeChecker.LocalCtxProofs.lkNameGenMem at h2; fperm h2⟩
  exact wb_cell64_eq c1 c2

/-- Transfer `v2ObsTdNgenFresh` across ANY two realizations of `(lh, stRaw)` in the same memory
`m`! -/
theorem v2ObsWire_mem_tdNgenFresh_transfer {rt pool envRaw stRaw lh : BitVec 64} {pfxNm : LkName}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {td1 td2 : LkDecodeTcStateData} {lctxN1 lctxN2 : List (BitVec 64)}
    {Rt1 Rt2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rt2) m)
    (hNg1 : v2ObsTdNgenFresh pfxNm H1 lctxN1 td1) :
    v2ObsTdNgenFresh pfxNm H2 lctxN2 td2 := by
  obtain ⟨hNotNum, hAll1, tdPfxNm, hTdPfx1, hNe⟩ := hNg1
  have hNgEq := v2ObsWire_mem_tdNgPfx_eq hTd1 hTd2
  obtain ⟨nm2, _, hTdPfx2⟩ := hTc2.2.2.1
  have hNmEq := v2ObsWire_liveHeapInv_name_det hLh1 hLh2 hTdPfx1 (hNgEq ▸ hTdPfx2)
  exact ⟨hNotNum, (v2ObsWire_mem_lctxAllFvarPfx_transfer hLh1 hLh2 hLc1 hLc2 hAll1).2,
    nm2, hTdPfx2, hNmEq ▸ hNe⟩

/-- Any two `LkDecodeTcStateData` realizations of the same `stRaw` in the same memory `m` have
equal `td1.envVer = td2.envVer`! -/
theorem v2ObsWire_mem_tdEnvVer_eq {rt pool envRaw stRaw : BitVec 64} {H1 H2 : LkHeapMap}
    {ext1 ext2 : AllocMap} {td1 td2 : LkDecodeTcStateData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hm1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R1) m)
    (hm2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R2) m) :
    td1.envVer = td2.envVer := by
  unfold LkDecodeTcStateData.mem at hm1 hm2
  exact wb_cell64_eq (by fperm hm1) (by fperm hm2)

private theorem wb_exprMap_slots_eq {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {mp : BitVec 64}
    {d1 d2 : LkDecodeExprMapData} {R1 R2 : Mem 64 → Prop} {m : Mem 64}
    (hM1 : sfSafeExprMapInv (H1, ext1) d1) (hM2 : sfSafeExprMapInv (H2, ext2) d2)
    (hm1 : (d1.mem (H1, ext1) mp ⋆ R1) m) (hm2 : (d2.mem (H2, ext2) mp ⋆ R2) m) :
    d1.es = d2.es ∧ d1.cap = d2.cap ∧ d1.slots = d2.slots := by
  have unpack : ∀ {H : LkHeapMap} {ext : AllocMap} {d : LkDecodeExprMapData} {R : Mem 64 → Prop},
      sfSafeExprMapInv (H, ext) d → (d.mem (H, ext) mp ⋆ R) m →
      d.slots.length = d.cap.toNat ∧
      ∃ RF, (cell64 mp d.es ⋆ cell64 (mp + 8#64) d.cap ⋆
        (if d.es = 0#64 then emp else lkExprMapSlotsMem d.es d.slots) ⋆ RF) m := by
    intro H ext d R hM hm
    obtain ⟨mD, mR, hu, hd, hDm, hRm⟩ := sep_iff.mp hm
    unfold LkDecodeExprMapData.mem at hDm
    by_cases hes : d.es = 0#64
    · rw [ite_eq_left hes] at hDm
      have h0 := hM.1 hes
      refine ⟨by rw [h0.1, h0.2.2.1]; rfl, cell64 (mp + 16#64) d.len ⋆ R, ?_⟩
      rw [ite_eq_left hes, sep_emp, hes]
      have t := sep_iff.mpr ⟨mD, mR, hu, hd, hDm.2.2, hRm⟩
      unfold lkExprMapMem at t; fperm t
    · rw [ite_eq_right hes, (hM.2 hes).2.2.2.2.2.1] at hDm
      refine ⟨(hM.2 hes).2.2.2.2.2.2.1,
        cell64 (mp + 16#64) d.len ⋆
        UnivDecodeBridgeWpBase.lkDecodeModel.rawSlack d.es (d.cap.toNat * 24)
          (Slab.allocCap (d.cap.toNat * 24)) ⋆ R, ?_⟩
      rw [ite_eq_right hes]
      have t := sep_iff.mpr ⟨mD, mR, hu, hd, hDm.2.2.2, hRm⟩
      unfold lkExprMapMem at t; fperm t
  obtain ⟨hL1, RF1, hA1⟩ := unpack hM1 hm1
  obtain ⟨hL2, RF2, hA2⟩ := unpack hM2 hm2
  have hesEq : d1.es = d2.es := wb_cell64_eq (by fperm hA1) (by fperm hA2)
  have hcapEq : d1.cap = d2.cap := wb_cell64_eq (by fperm hA1) (by fperm hA2)
  refine ⟨hesEq, hcapEq, ?_⟩
  by_cases hes : d1.es = 0#64
  · rw [(hM1.1 hes).2.2.1, (hM2.1 (hesEq.symm.trans hes)).2.2.1]
  · rw [ite_eq_right hes] at hA1
    rw [ite_eq_right (hesEq ▸ hes), ← hesEq] at hA2
    have go : ∀ {base : BitVec 64} {s1 s2 : List LkExprMapSlot} {Q1 Q2 : Mem 64 → Prop},
        s1.length = s2.length → (lkExprMapSlotsMem base s1 ⋆ Q1) m →
        (lkExprMapSlotsMem base s2 ⋆ Q2) m → s1 = s2 := by
      intro base s1; induction s1 generalizing base with
      | nil => intro s2 _ _ hl _ _; cases s2 <;> simp at hl ⊢
      | cons a as ih =>
        intro s2 Q1 Q2 hl ha hb; cases s2 with
        | nil => simp at hl
        | cons b bs =>
          simp only [lkExprMapSlotsMem] at ha hb
          rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
          dsimp only [LkExprMapSlot.atPtr] at ha hb
          have e0 : a0 = b0 := wb_cell64_eq (by fperm ha) (by fperm hb)
          have e1 : a1 = b1 := wb_cell64_eq (by fperm ha) (by fperm hb)
          have e2 : a2 = b2 := wb_cell32_eq (by fperm ha) (by fperm hb)
          have e3 : a3 = b3 := wb_cell32_eq (by fperm ha) (by fperm hb)
          subst e0 e1 e2 e3
          exact congrArg _ (ih (Nat.succ.inj hl) (by fperm ha) (by fperm hb))
    exact go (by rw [hL1, hL2, hcapEq]) (by fperm hA1) (by fperm hA2)

/-- Transfer `v2ObsTcCachesReadyAt` across ANY two realizations of `(envRaw, stRaw, lh)` in the
same memory `m`! -/
theorem v2ObsWire_mem_tcCachesReadyAt_transfer {pfxNm : LkName} {ng rt pool envRaw stRaw lh :
    BitVec 64} {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap}
    {ed1 ed2 : LkDecodeEnvData} {td1 td2 : LkDecodeTcStateData}
    {lctxN1 lctxN2 : List (BitVec 64)} {Re1 Re2 Rt1 Rt2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hLc1 : LiveLctxChainMemSafe H1 lctxN1 lh) (hLc2 : LiveLctxChainMemSafe H2 lctxN2 lh)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ Re1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ Re2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rt2) m)
    (hRdy1 : v2ObsTcCachesReadyAt pfxNm ng H1 envRaw ed1 lctxN1 td1) :
    v2ObsTcCachesReadyAt pfxNm ng H2 envRaw ed2 lctxN2 td2 := by
  obtain ⟨_, _, hverE, hslE⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hVerT := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  rcases hRdy1 with hStale | ⟨hOk1, hFr1⟩
  · exact Or.inl (by rw [← hVerT, ← hverE]; exact hStale)
  · right
    have hC1Eq := wb_exprMap_slots_eq hTc1.2.2.2.2.1 hTc2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
      (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2)
    have hC2Eq := wb_exprMap_slots_eq hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
      (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2)
    have hC3Eq := wb_exprMap_slots_eq hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
      (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2)
    have hBackInert : ∀ {e : LkExpr}, v2ObsWhnfInert H2 ed2 e → v2ObsWhnfInert H1 ed1 e := by
      have hSlot2 : ∀ s ∈ ed1.slots, (s.state &&& 3#64) = 1#64 →
          ∀ nm ci, LiveNameIn H1 s.name nm → LiveCInfoIn H1 s.cinfo ci →
          LiveNameIn H2 s.name nm ∧ LiveCInfoIn H2 s.cinfo ci := by
        intro s hs1 hu nm ci hnm1 hci1
        have hs2 : s ∈ ed2.slots := hslE ▸ hs1
        by_cases hes2 : ed2.es = 0#64
        · rw [(hEnv2.2.1 hes2).2.2.2.1] at hs2; cases hs2
        · obtain ⟨nm2, ci2, hnm2, _, hci2, _⟩ :=
            (hEnv2.2.2 hes2).2.2.2.2.2.2.2.2.2.2.1 s hs2 hu
          rw [v2ObsWire_liveHeapInv_name_det hLh1 hLh2 hnm1 hnm2,
            v2ObsWire_liveHeapInv_cinfo_det hLh1 hLh2 hci1 hci2]
          exact ⟨hnm2, hci2⟩
      intro e hIn; cases e with
      | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _ => trivial
      | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn
      | const nm _ =>
        intro s hs1 hu hnm1 ci hci1 dv heq
        obtain ⟨hnm2, hci2⟩ := hSlot2 s hs1 hu nm ci hnm1 hci1
        exact hIn s (hslE ▸ hs1) hu hnm2 ci hci2 dv heq
      | app f a =>
        dsimp only [v2ObsWhnfInert] at hIn ⊢
        cases hhd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 with
        | const nm _ =>
          rw [hhd] at hIn
          exact ⟨hIn.1, hIn.2.1, fun s hs1 hu hnm1 ci hci1 =>
            let ⟨hnm2, hci2⟩ := hSlot2 s hs1 hu nm ci hnm1 hci1
            hIn.2.2 s (hslE ▸ hs1) hu hnm2 ci hci2⟩
        | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          rw [hhd] at hIn; exact hIn
    have hMapSlot : ∀ {d1 d2 : LkDecodeExprMapData},
        sfSafeExprMapInv (H1, ext1) d1 → sfSafeExprMapInv (H2, ext2) d2 →
        d1.slots = d2.slots →
        ∀ s ∈ d2.slots, s.st = 1#32 → ∀ kE, LiveExprIn H2 s.key kE →
          s ∈ d1.slots ∧ LiveExprIn H1 s.key kE ∧
          ∀ vE, LiveExprIn H1 s.val vE → LiveExprIn H2 s.val vE := by
      intro d1 d2 hM1 hM2 hEqS s hs2 hst kE hk2
      have hs1 : s ∈ d1.slots := hEqS ▸ hs2
      by_cases hes1 : d1.es = 0#64
      · rw [(hM1.1 hes1).2.2.1] at hs1; cases hs1
      · by_cases hes2 : d2.es = 0#64
        · rw [(hM2.1 hes2).2.2.1] at hs2; cases hs2
        · obtain ⟨⟨k1, hk1⟩, ⟨v1, hv1⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1 hst
          obtain ⟨_, ⟨v2, hv2⟩⟩ := (hM2.2 hes2).2.2.2.2.2.2.2.2.2.2 s hs2 hst
          have hEqK := v2Obs_liveHeapInv_expr_det hLh1 hLh2 hk1 hk2
          subst hEqK
          refine ⟨hs1, hk1, fun vE hv1' => ?_⟩
          have hEqV1 := v2Obs_liveHeapInv_expr_det hLh1 hLh1 hv1 hv1'
          have hEqV2 := v2Obs_liveHeapInv_expr_det hLh1 hLh2 hv1 hv2
          rwa [← hEqV1, hEqV2]
    obtain ⟨mObj1, _, hRo1, hmO1⟩ := wb_liveHeapInv_split_ro hLh1
    obtain ⟨mObj2, _, hRo2, hmO2⟩ := wb_liveHeapInv_split_ro hLh2
    have hBackFvarTy : ∀ {fid tyE}, v2ObsLctxFvarTy H2 lctxN2 fid tyE →
        v2ObsLctxFvarTy H1 lctxN1 fid tyE := by
      have go : ∀ {p : BitVec 64} {ns1 ns2 : List (BitVec 64)} {fid tyE},
          LiveLctxChainMemSafe H1 ns1 p → LiveLctxChainMemSafe H2 ns2 p →
          v2ObsLctxFvarTy H2 ns2 fid tyE → v2ObsLctxFvarTy H1 ns1 fid tyE := by
        intro p ns1 ns2 fid tyE h1
        induction h1 generalizing ns2 with
        | nil =>
          intro h2 hT
          cases h2 with
          | nil => obtain ⟨_, _, _, _, _, _, _, _, _, _, hp, _⟩ := hT; cases hp
          | cons _ hc2 _ _ => exact absurd hc2.2.1 (by decide)
        | @cons p dp1 np1 rest1 fid1 _ hc1 hent1 hrest1 ih =>
          intro h2 hT
          cases h2 with
          | nil => exact absurd hc1.2.1 (by decide)
          | @cons _ dp2 np2 rest2 fid2 _ hc2 _ hrest2 =>
            obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hmO1 hmO2 hc1 hc2
            injection hOs with hdp htl; injection htl with hnp _
            subst hdp; subst hnp
            obtain ⟨q, dp', np', ip', fp', up', tp', idx', un', bi', hq, hc', hcD', hi', hf',
              hu', ht'⟩ := hT
            rcases List.mem_cons.mp hq with rfl | htl2
            · obtain ⟨_, hOs', _⟩ := sameMem_ctor_eq hRo1 hRo2 hmO1 hmO2 hc1 hc'
              injection hOs' with hdp' _; subst hdp'
              rcases hent1 with ⟨ip1, fp1, up1, tp1, idx1, un1, ty1, bi1, hcD1, hi1, hf1, hu1,
                ht1⟩ | ⟨ip1, fp1, up1, tp1, vp1, _, _, _, _, hcD1, _, _, _, _, _⟩
              · obtain ⟨_, hOsD, _⟩ := sameMem_ctor_eq hRo1 hRo2 hmO1 hmO2 hcD1 hcD'
                injection hOsD with e0 d1; injection d1 with e1 d2; injection d2 with e2 d3
                injection d3 with e3 _
                subst e0 e1 e2 e3
                have hFidEq := sameMem_name_det hRo1 hRo2 hmO1 hmO2 hf1 hf'
                have hTyEq := sameMem_expr_det hRo1 hRo2 hmO1 hmO2 ht1 ht'
                subst hFidEq; subst hTyEq
                exact ⟨q, dp1, np1, ip1, fp1, up1, tp1, idx1, un1, bi1, List.mem_cons_self,
                  hc1, hcD1, hi1, hf1, hu1, ht1⟩
              · exact absurd (sameMem_ctor_eq hRo1 hRo2 hmO1 hmO2 hcD1 hcD').1 (by decide)
            · obtain ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, hq0, r⟩ :=
                ih hrest2 ⟨q, dp', np', ip', fp', up', tp', idx', un', bi', htl2, hc', hcD',
                  hi', hf', hu', ht'⟩
              exact ⟨q0, dp0, np0, ip0, fp0, up0, tp0, idx0, un0, bi0, List.mem_cons_of_mem p hq0,
                r⟩
      exact fun {_ _} => go hLc1 hLc2
    refine ⟨⟨fun s hs hst kE hk2 hIn2 => ?_, fun s hs hst kE hk2 hIn2 => ?_,
        fun s hs hst fid tyE hk2 hTy2 => ?_⟩, fun s hs hst k hk2 => ?_⟩
    · obtain ⟨hs1, hk1, hVal⟩ := hMapSlot hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 hC2Eq.2.2 s hs hst kE
        hk2
      obtain ⟨vE, hv1, heqv⟩ := hOk1.1 s hs1 hst kE hk1 (hBackInert hIn2)
      exact ⟨vE, hVal vE hv1, heqv⟩
    · obtain ⟨hs1, hk1, hVal⟩ := hMapSlot hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 hC3Eq.2.2 s hs hst
        kE hk2
      obtain ⟨vE, hv1, heqv⟩ := hOk1.2.1 s hs1 hst kE hk1 (hBackInert hIn2)
      exact ⟨vE, hVal vE hv1, heqv⟩
    · obtain ⟨hs1, hk1, hVal⟩ := hMapSlot hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 hC1Eq.2.2 s hs hst
        (.fvar fid) hk2
      obtain ⟨vE, hv1, heqv⟩ := hOk1.2.2 s hs1 hst fid tyE hk1 (hBackFvarTy hTy2)
      exact ⟨vE, hVal vE hv1, heqv⟩
    · obtain ⟨hs1, hk1, _⟩ := hMapSlot hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 hC1Eq.2.2 s hs hst
        (.fvar (.num pfxNm k)) hk2
      exact hFr1 s hs1 hst k hk1

/-- Transfer `v2ObsTcWhnfReady` (`c2`/`c3`-only) across ANY two realizations of `(envRaw, stRaw)`
in the same memory `m`! -/
theorem v2ObsWire_mem_tcWhnfReady_transfer {rt pool envRaw stRaw : BitVec 64} {H1 H2 : LkHeapMap}
    {ext1 ext2 : AllocMap} {ed1 ed2 : LkDecodeEnvData} {td1 td2 : LkDecodeTcStateData}
    {Re1 Re2 Rt1 Rt2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ Re1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ Re2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rt2) m)
    (hRdy1 : v2ObsTcWhnfReady H1 envRaw ed1 td1) :
    v2ObsTcWhnfReady H2 envRaw ed2 td2 := by
  obtain ⟨_, _, hverE, hslE⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hVerT := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  rcases hRdy1 with hStale | hOk1
  · exact Or.inl (by rw [← hVerT, ← hverE]; exact hStale)
  · right
    have hC2Eq := wb_exprMap_slots_eq hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
      (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2)
    have hC3Eq := wb_exprMap_slots_eq hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1
      (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
      (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2)
    have hBackInert : ∀ {e : LkExpr},
        v2ObsWhnfCacheInert H2 ed2 e → v2ObsWhnfCacheInert H1 ed1 e := by
      have hSlot2 : ∀ s ∈ ed1.slots, (s.state &&& 3#64) = 1#64 →
          ∀ nm ci, LiveNameIn H1 s.name nm → LiveCInfoIn H1 s.cinfo ci →
          LiveNameIn H2 s.name nm ∧ LiveCInfoIn H2 s.cinfo ci := by
        intro s hs1 hu nm ci hnm1 hci1
        have hs2 : s ∈ ed2.slots := hslE ▸ hs1
        by_cases hes2 : ed2.es = 0#64
        · rw [(hEnv2.2.1 hes2).2.2.2.1] at hs2; cases hs2
        · obtain ⟨nm2, ci2, hnm2, _, hci2, _⟩ :=
            (hEnv2.2.2 hes2).2.2.2.2.2.2.2.2.2.2.1 s hs2 hu
          rw [v2ObsWire_liveHeapInv_name_det hLh1 hLh2 hnm1 hnm2,
            v2ObsWire_liveHeapInv_cinfo_det hLh1 hLh2 hci1 hci2]
          exact ⟨hnm2, hci2⟩
      intro e hIn; cases e with
      | bvar _ | mvar _ | sort _ | forallE _ _ _ _ | lit _ | fvar _ | lam _ _ _ _
        | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ => exact hIn
      | const nm _ =>
        intro s hs1 hu hnm1 ci hci1 dv heq
        obtain ⟨hnm2, hci2⟩ := hSlot2 s hs1 hu nm ci hnm1 hci1
        exact hIn s (hslE ▸ hs1) hu hnm2 ci hci2 dv heq
      | app f a =>
        dsimp only [v2ObsWhnfCacheInert] at hIn ⊢
        cases hhd : (UnivTcDefEqDeltaWpBase.lkExprAppDecomp (.app f a)).1 with
        | const nm _ =>
          rw [hhd] at hIn
          exact ⟨hIn.1, hIn.2.1, fun s hs1 hu hnm1 ci hci1 =>
            let ⟨hnm2, hci2⟩ := hSlot2 s hs1 hu nm ci hnm1 hci1
            hIn.2.2 s (hslE ▸ hs1) hu hnm2 ci hci2⟩
        | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
          | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          rw [hhd] at hIn; exact hIn
    have hMapSlot : ∀ {d1 d2 : LkDecodeExprMapData},
        sfSafeExprMapInv (H1, ext1) d1 → sfSafeExprMapInv (H2, ext2) d2 →
        d1.slots = d2.slots →
        ∀ s ∈ d2.slots, s.st = 1#32 → ∀ kE, LiveExprIn H2 s.key kE →
          s ∈ d1.slots ∧ LiveExprIn H1 s.key kE ∧
          ∀ vE, LiveExprIn H1 s.val vE → LiveExprIn H2 s.val vE := by
      intro d1 d2 hM1 hM2 hEqS s hs2 hst kE hk2
      have hs1 : s ∈ d1.slots := hEqS ▸ hs2
      by_cases hes1 : d1.es = 0#64
      · rw [(hM1.1 hes1).2.2.1] at hs1; cases hs1
      · by_cases hes2 : d2.es = 0#64
        · rw [(hM2.1 hes2).2.2.1] at hs2; cases hs2
        · obtain ⟨⟨k1, hk1⟩, ⟨v1, hv1⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1 hst
          obtain ⟨_, ⟨v2, hv2⟩⟩ := (hM2.2 hes2).2.2.2.2.2.2.2.2.2.2 s hs2 hst
          have hEqK := v2Obs_liveHeapInv_expr_det hLh1 hLh2 hk1 hk2
          subst hEqK
          refine ⟨hs1, hk1, fun vE hv1' => ?_⟩
          have hEqV1 := v2Obs_liveHeapInv_expr_det hLh1 hLh1 hv1 hv1'
          have hEqV2 := v2Obs_liveHeapInv_expr_det hLh1 hLh2 hv1 hv2
          rwa [← hEqV1, hEqV2]
    refine ⟨fun s hs hst kE hk2 hIn2 => ?_, fun s hs hst kE hk2 hIn2 => ?_⟩
    · obtain ⟨hs1, hk1, hVal⟩ := hMapSlot hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1 hC2Eq.2.2 s hs hst kE
        hk2
      obtain ⟨vE, hv1, heqv⟩ := hOk1.1 s hs1 hst kE hk1 (hBackInert hIn2)
      exact ⟨vE, hVal vE hv1, heqv⟩
    · obtain ⟨hs1, hk1, hVal⟩ := hMapSlot hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1 hC3Eq.2.2 s hs hst
        kE hk2
      obtain ⟨vE, hv1, heqv⟩ := hOk1.2 s hs1 hst kE hk1 (hBackInert hIn2)
      exact ⟨vE, hVal vE hv1, heqv⟩

/-- Transfer `v2ObsTcWhnfNoLetReady` across ANY two realizations of `(envRaw, stRaw)` in the same
memory `m`! -/
theorem v2ObsWire_mem_tcWhnfNoLetReady_transfer {rt pool envRaw stRaw : BitVec 64}
    {H1 H2 : LkHeapMap} {ext1 ext2 : AllocMap} {ed1 ed2 : LkDecodeEnvData}
    {td1 td2 : LkDecodeTcStateData} {Re1 Re2 Rt1 Rt2 : Mem 64 → Prop} {m : Mem 64}
    (hLh1 : LkLiveHeapInv rt H1 m) (hLh2 : LkLiveHeapInv rt H2 m)
    (hEnv1 : sfSafeEnvInv (H1, ext1) envRaw ed1) (hEnv2 : sfSafeEnvInv (H2, ext2) envRaw ed2)
    (hTc1 : sfSafeTcInv (H1, ext1) stRaw envRaw td1)
    (hTc2 : sfSafeTcInv (H2, ext2) stRaw envRaw td2)
    (hEd1 : (ed1.mem (H1, ext1) envRaw ⋆ Re1) m) (hEd2 : (ed2.mem (H2, ext2) envRaw ⋆ Re2) m)
    (hTd1 : (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ Rt1) m)
    (hTd2 : (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ Rt2) m)
    (hRdy1 : v2ObsTcWhnfNoLetReady H1 envRaw ed1 td1) :
    v2ObsTcWhnfNoLetReady H2 envRaw ed2 td2 := by
  obtain ⟨_, _, hverE, _⟩ := v2ObsWire_mem_envData_eq hEnv1 hEnv2 hEd1 hEd2
  have hVerT := v2ObsWire_mem_tdEnvVer_eq hTd1 hTd2
  rcases hRdy1 with hStale | ⟨hW1, hNl1⟩
  · exact Or.inl (by rw [← hVerT, ← hverE]; exact hStale)
  · rcases v2ObsWire_mem_tcWhnfReady_transfer hLh1 hLh2 hEnv1 hEnv2 hTc1 hTc2 hEd1 hEd2
        hTd1 hTd2 (Or.inr hW1) with hStale2 | hW2
    · exact Or.inl hStale2
    · right
      have hOne : ∀ {mp : BitVec 64} {d1 d2 : LkDecodeExprMapData} {G1 G2 : Mem 64 → Prop},
          sfSafeExprMapInv (H1, ext1) d1 → sfSafeExprMapInv (H2, ext2) d2 →
          (d1.mem (H1, ext1) mp ⋆ G1) m → (d2.mem (H2, ext2) mp ⋆ G2) m →
          (∀ s ∈ d1.slots, s.st = 1#32 → ∀ vE, LiveExprIn H1 s.val vE →
            v2ObsExprNoLet vE = true) →
          ∀ s ∈ d2.slots, s.st = 1#32 → ∀ vE, LiveExprIn H2 s.val vE →
            v2ObsExprNoLet vE = true := by
        intro mp d1 d2 G1 G2 hM1 hM2 hm1 hm2 hnl s hs2 hst vE hv2
        have hEqS := (wb_exprMap_slots_eq hM1 hM2 hm1 hm2).2.2
        have hs1 : s ∈ d1.slots := hEqS ▸ hs2
        by_cases hes1 : d1.es = 0#64
        · rw [(hM1.1 hes1).2.2.1] at hs1; cases hs1
        · obtain ⟨_, ⟨v1, hv1⟩⟩ := (hM1.2 hes1).2.2.2.2.2.2.2.2.2.2 s hs1 hst
          have hEqV := v2Obs_liveHeapInv_expr_det hLh1 hLh2 hv1 hv2
          exact hEqV ▸ hnl s hs1 hst v1 hv1
      exact ⟨hW2,
        hOne hTc1.2.2.2.1 hTc2.2.2.2.1 (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
          (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2) hNl1.1,
        hOne hTc1.2.2.2.2.1 hTc2.2.2.2.2.1 (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
          (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2) hNl1.2.1,
        hOne hTc1.2.2.2.2.2.1 hTc2.2.2.2.2.2.1
          (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
          (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2) hNl1.2.2.1,
        hOne hTc1.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.1
          (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
          (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2) hNl1.2.2.2.1,
        hOne hTc1.2.2.2.2.2.2.2.1 hTc2.2.2.2.2.2.2.2.1
          (by unfold LkDecodeTcStateData.mem at hTd1; fperm hTd1)
          (by unfold LkDecodeTcStateData.mem at hTd2; fperm hTd2) hNl1.2.2.2.2⟩

/-! ## 3. Strengthened, Genuinely Maintained Pipeline State Invariants -/

/-- Strengthened entry invariant extending `V2IndObsEntryInv` with `v2ObsEnvSlotsMatch` (automatic
from `LkEnvDataReflectsLkEnv`!), `v2ObsEnvNoLet lkenv`, and `v2ObsCtorFieldsClean lkenv lkIt = true`
+ `v2ObsExprNoLet lkIt.type = true` on valid single-type inductives. -/
@[expose] def V2IndObsWireEntryInv (env : Spec.VEnv) (lkenv : LkEnv)
    (tcCtx rt pool envRaw decl outErr : BitVec 64)
    (declV : LkDecl) (m : Mem 64) : Prop :=
  V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m ∧
  (∀ lps np lkIt, declV = .inductDecl lps np [lkIt] false →
    v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
    v2ObsExprNoLet lkIt.type = true ∧
    (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true)) ∧
  (∀ H0 ext0 ed0 R_ed,
    LkLiveHeapInv rt H0 m → sfSafeEnvInv (H0, ext0) envRaw ed0 →
    (ed0.mem (H0, ext0) envRaw ⋆ R_ed) m →
    v2ObsEnvSlotsMatch H0 ed0 lkenv ∧ v2ObsEnvMetaMatch ed0 lkenv) ∧
  (∀ stRaw H0 ext0 td0 R_td R_c,
    (cell64 tcCtx stRaw ⋆ R_c) m →
    LkLiveHeapInv rt H0 m → sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
    (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ R_td) m →
    ∀ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)

/-- Strengthened Stage-0 state invariant extending `V2IndObsSt0` with `v2ObsCtorFieldsClean`,
`v2ObsEnvNoLet`, `v2ObsExprNoLet lkIt.type = true`, `v2ObsEnvSlotsMatch`/`v2ObsEnvMetaMatch`,
and `lkKernelFreshName` prefix disjointness from `td0.ngPfx`. -/
@[expose] def V2IndObsWireSt0 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m0 : Mem 64) : Prop :=
  V2IndObsSt0 env lkenv rt pool st lps lkIt m0 ∧
  (v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
   v2ObsExprNoLet lkIt.type = true ∧
   (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true)) ∧
  (∀ envRaw H0 ext0 ed0 R_ed R_e,
    (cell64 (st + 16#64) envRaw ⋆ R_e) m0 →
    LkLiveHeapInv rt H0 m0 → sfSafeEnvInv (H0, ext0) envRaw ed0 →
    (ed0.mem (H0, ext0) envRaw ⋆ R_ed) m0 →
    v2ObsEnvSlotsMatch H0 ed0 lkenv ∧ v2ObsEnvMetaMatch ed0 lkenv) ∧
  (∀ envRaw stRaw ngPfx H0 ext0 td0 R_td R_c,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 192#64) ngPfx ⋆
     cell64 (st + 4912#64) stRaw ⋆ R_c) m0 →
    LkLiveHeapInv rt H0 m0 → sfSafeTcInv (H0, ext0) stRaw envRaw td0 →
    (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ R_td) m0 →
    (∀ pfxNm, LiveNameIn H0 ngPfx pfxNm → pfxNm = lkKernelFreshName) ∧
    ∀ tdPfxNm, LiveNameIn H0 td0.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)

/-- Strengthened Stage-1 state invariant extending `V2IndObsSt1` with `v2ObsCtorFieldsClean`,
`v2ObsEnvNoLet`, `v2ObsExprNoLet lkIt.type = true`, `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`,
`v2ObsLctxAllCdeclNoLet`, `td1.envVer = lkTcEnvVerTag envRaw envData.ver`, and
`v2ObsTdNgenFresh lkKernelFreshName`. -/
@[expose] def V2IndObsWireSt1 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop)
    (m1 : Mem 64) : Prop :=
  V2IndObsSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1 ∧
  (v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
   v2ObsExprNoLet lkIt.type = true ∧
   (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true)) ∧
  (∀ envRaw stRaw lh H1 ext1 ed1 (td1 : LkDecodeTcStateData) lctxN1 R_c R_e R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 4912#64) stRaw ⋆ R_c) m1 →
    LkLiveHeapInv rt H1 m1 → sfSafeEnvInv (H1, ext1) envRaw ed1 →
    LiveLctxChainMemSafe H1 lctxN1 lh →
    (ed1.mem (H1, ext1) envRaw ⋆ R_e) m1 →
    (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R_t) m1 →
    v2ObsEnvSlotsMatch H1 ed1 lkenv ∧ v2ObsLctxAllCdeclNoLet H1 lctxN1 ∧
    td1.envVer = lkTcEnvVerTag envRaw ed1.ver ∧ v2ObsEnvMetaMatch ed1 lkenv ∧
    v2ObsLctxAllForallDom lkIt.type H1 lctxN1) ∧
  (∀ envRaw stRaw lh ngPfx H1 ext1 td1 lctxN1 R_c R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 4912#64) stRaw ⋆ R_c) m1 →
    LkLiveHeapInv rt H1 m1 → sfSafeTcInv (H1, ext1) stRaw envRaw td1 →
    LiveLctxChainMemSafe H1 lctxN1 lh →
    (td1.mem (H1, ext1) stRaw rt pool envRaw ⋆ R_t) m1 →
    (∀ pfxNm, LiveNameIn H1 ngPfx pfxNm → pfxNm = lkKernelFreshName) ∧
    v2ObsTdNgenFresh lkKernelFreshName H1 lctxN1 td1)

/-- Strengthened Stage-2 state invariant extending `V2IndObsFullSt2` with `v2ObsCtorFieldsClean`,
`v2ObsEnvNoLet`, `v2ObsExprNoLet lkIt.type = true`, `v2ObsEnvSlotsMatch`, `v2ObsEnvMetaMatch`,
`v2ObsLctxAllCdeclNoLet`, `td1.envVer = lkTcEnvVerTag envRaw envData.ver`, and
`v2ObsTdNgenFresh lkKernelFreshName`. -/
@[expose] def V2IndObsWireSt2 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m2 : Mem 64) : Prop :=
  V2IndObsFullSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd
    isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m2 ∧
  (v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
   v2ObsExprNoLet lkIt.type = true ∧
   (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true)) ∧
  (∀ envRaw stRaw lh H2 ext2 ed2 (td2 : LkDecodeTcStateData) lctxN2 R_c R_e R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 4912#64) stRaw ⋆ R_c) m2 →
    LkLiveHeapInv rt H2 m2 → sfSafeEnvInv (H2, ext2) envRaw ed2 →
    LiveLctxChainMemSafe H2 lctxN2 lh →
    (ed2.mem (H2, ext2) envRaw ⋆ R_e) m2 →
    (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R_t) m2 →
    v2ObsEnvSlotsMatch H2 ed2 lkenv ∧ v2ObsLctxAllCdeclNoLet H2 lctxN2 ∧
    td2.envVer = lkTcEnvVerTag envRaw ed2.ver ∧ v2ObsEnvMetaMatch ed2 lkenv ∧
    v2ObsLctxAllForallDom lkIt.type H2 lctxN2) ∧
  (∀ envRaw stRaw lh ngPfx H2 ext2 td2 lctxN2 R_c R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆
     cell64 (st + 192#64) ngPfx ⋆ cell64 (st + 4912#64) stRaw ⋆ R_c) m2 →
    LkLiveHeapInv rt H2 m2 → sfSafeTcInv (H2, ext2) stRaw envRaw td2 →
    LiveLctxChainMemSafe H2 lctxN2 lh →
    (td2.mem (H2, ext2) stRaw rt pool envRaw ⋆ R_t) m2 →
    (∀ pfxNm, LiveNameIn H2 ngPfx pfxNm → pfxNm = lkKernelFreshName) ∧
    v2ObsTdNgenFresh lkKernelFreshName H2 lctxN2 td2)

/-- Strengthened Stage-3 state invariant extending `V2IndObsSt3` with `v2ObsCtorFieldsClean`,
non-literal inductive name, `IsPosField` on every field of every `vC ∈ vCtors`,
`v2ObsEnvSlotsMatch`, `v2ObsLctxAllCdecl`, and exact version tracking (`1 ≤ d ≤ 3`,
`ed3.ver = v_td + BitVec.ofNat 64 d`, `td3.envVer = lkTcEnvVerTag envRaw v_td`)! -/
@[expose] def V2IndObsWireSt3 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m3 : Mem 64) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  V2IndObsSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd
    isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3 ∧
  v2ObsCtorFieldsClean lkenv lkIt = true ∧
  lkNameToVName lkIt.name ≠ vNameNatZero ∧
  lkNameToVName lkIt.name ≠ vNameNatSucc ∧
  lkNameToVName lkIt.name ≠ vNameStringOfList ∧
  (∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk)) ∧
  (∀ envRaw stRaw lh H3 ext3 ed3 (td3 : LkDecodeTcStateData) lctxN3 R_c R_e R_t,
    (cell64 (st + 16#64) envRaw ⋆ cell64 (st + 168#64) lh ⋆ cell64 (st + 4912#64) stRaw ⋆ R_c) m3 →
    LkLiveHeapInv rt H3 m3 → sfSafeEnvInv (H3, ext3) envRaw ed3 →
    LiveLctxChainMemSafe H3 lctxN3 lh →
    (ed3.mem (H3, ext3) envRaw ⋆ R_e) m3 →
    (td3.mem (H3, ext3) stRaw rt pool envRaw ⋆ R_t) m3 →
    v2ObsEnvSlotsMatch H3 ed3 lkenv ∧ v2ObsLctxAllCdecl H3 lctxN3 ∧
    ∃ (v_td : BitVec 64) (d : Nat), 1 ≤ d ∧ d ≤ 3 ∧
      ed3.ver = v_td + BitVec.ofNat 64 d ∧ td3.envVer = lkTcEnvVerTag envRaw v_td)

/-- Strengthened Stage-4 state invariant extending `V2IndObsSt4` with ALL Stage-5 pure-data
invariants (`v2ObsCtorFieldsClean lkenv4 lkIt = true`, non-literal inductive name, `IsPosField`,
`v2ObsEnvSlotsMatch H4 ed4 lkenv4`, `v2ObsLctxAllCdecl H4 lctxN'`, AND `v2ObsTcCachesReadyAt`
automatically discharged by `td4.envVer ≠ lkTcEnvVerTag envRaw ed4.ver`)! -/
@[expose] def V2IndObsWireSt4 (env : Spec.VEnv) (lkenv : LkEnv) (rt pool : BitVec 64)
    (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType)
    (params indices : List VExpr) (resLvl : VLevel) (vCtors : List VInductCtor)
    (_okInd : List Nat → Prop)
    (isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB : Bool)
    (m4 : Mem 64) : Prop :=
  let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
  let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
  ∃ lkenv4 : LkEnv,
    V2IndObsSt4Sem env lkenv lkenv4 lps lkIt params indices resLvl vCtors isKB hasLEB ∧
    v2ObsCtorFieldsClean lkenv4 lkIt = true ∧
    lkNameToVName lkIt.name ≠ vNameNatZero ∧
    lkNameToVName lkIt.name ≠ vNameNatSucc ∧
    lkNameToVName lkIt.name ≠ vNameStringOfList ∧
    (∀ vC ∈ vCtors, ∀ k (hk : k < vC.fields.length), vd.IsPosField k (vC.fields[k]'hk)) ∧
    ∃ (envRaw stRaw lparams nparams indType indName origTy ctors nctors ngPfx ngIdx' : BitVec 64)
      (lh' ln' ic' nindices lv' rl' rn' elimLvl' nAdd4 : BitVec 64)
      (isNz isImp' isK' hasPrj' hasEta' hasLE' isRec' tmpErr' : BitVec 32)
      (par' ta' seen' added4 idx0 min0 : List (BitVec 64))
      (H4 : LkHeapMap) (ext4 : AllocMap) (envData4 : LkDecodeEnvData) (td4 : LkDecodeTcStateData)
      (lctxN' : List (BitVec 64)) (pfxNm : LkName) (uRes : LkLevel) (rest : Bag)
      (F : Mem 64 → Prop),
      let Rown := bagAdd (v2BagOfOptPtr elimLvl')
        (bagAdd (v2CtOwnedBag par' nparams rn' rl' ic' lv' ngPfx) rest)
      let Rkeep := bagAdd (v2BagOfOptPtr lh') Rown
      let F36 := v2ObsStage36TailMem st 0#64 0#64 0#64 0#64 nAdd4 0#64 idx0 min0 added4 seen' F
      st + 192#64 ≠ 0#64 ∧ st + 2352#64 ≠ 0#64 ∧ st + 2480#64 ≠ 0#64 ∧
      nparams.toNat ≤ 16 ∧ nparams.toNat = params.length ∧
      nctors.toNat = lkIt.ctors.length ∧ lkIt.ctors.length ≤ 64 ∧
      nindices.toNat = indices.length ∧ nindices.toNat ≤ 16 ∧
      nAdd4.toNat ≤ 1 + lkIt.ctors.length ∧
      par'.length = 16 ∧ ta'.length = 32 ∧ seen'.length = 64 ∧ added4.length = 68 ∧
      idx0.length = 16 ∧ min0.length = 64 ∧
      ngIdx'.toNat + 2700000 ≤ 0xFFFFFFFF ∧
      (∀ c ∈ lkIt.ctors, nparams.toNat ≤ v2ForallArity c.type ∧
        v2ForallArity c.type ≤ nparams.toNat + 64) ∧
      LiveLpsIn H4 lparams lps ∧ HeapReach H4 (rcSupp Rkeep) lparams ∧
      LiveNameIn H4 indName lkIt.name ∧ HeapReach H4 (rcSupp Rkeep) indName ∧
      LiveExprIn H4 origTy lkIt.type ∧ HeapReach H4 (rcSupp Rkeep) origTy ∧
      LkListRealizes H4 LkPersistMap.empty (LkConstructor.Realizes H4 LkPersistMap.empty)
        lkIt.ctors ctors ∧ HeapReach H4 (rcSupp Rkeep) ctors ∧
      LiveNameIn H4 ngPfx pfxNm ∧
      rn' ≠ 0#64 ∧ LiveNameIn H4 rn' (LkName.str lkIt.name "rec".toUTF8.toList) ∧
      lv' ≠ 0#64 ∧ LiveLevelsIn H4 lv' (lps.map LkLevel.param) ∧
      rl' ≠ 0#64 ∧ LiveLevelIn H4 rl' uRes ∧ HeapReach H4 (rcSupp Rkeep) rl' ∧
      ic' ≠ 0#64 ∧ LiveExprIn H4 ic' (.const lkIt.name (lps.map LkLevel.param)) ∧
      (∀ k (_hk : k < nparams.toNat) (hkl : k < par'.length),
        ∃ fid, LiveExprIn H4 (par'[k]'hkl) (.fvar fid) ∧ v2FvarInLctx H4 lctxN' fid) ∧
      V2IndObsParLctxOk env lkenv lps params H4 lctxN' par' ∧
      v2ObsEnvSlotsMatch H4 envData4 lkenv4 ∧ v2ObsLctxAllCdecl H4 lctxN' ∧
      v2ObsLctxFreshAt pfxNm ngIdx' H4 lctxN' ∧ v2ObsLctxNoDup H4 lctxN' ∧
      v2ObsTcCachesReadyAt pfxNm ngIdx' H4 envRaw envData4 lctxN' td4 ∧
      v2ObsIsPiSort lkIt.type = true ∧
      elimLvl' ≠ 0#64 ∧
      ((hasLEB = false ∧ elimLvl' = 1#64 ∧ LiveLevelIn H4 elimLvl' .zero) ∨
        (hasLEB = true ∧ ∃ uNm, uNm ∉ lps ∧ LiveLevelIn H4 elimLvl' (.param uNm))) ∧
      ((isRec' ≠ 0#32) ↔ isRecB = true) ∧
      ((isImp' ≠ 0#32) ↔ isImpredB = true) ∧
      ((isK' ≠ 0#32) ↔ isKB = true) ∧
      ((hasPrj' ≠ 0#32) ↔ hasProjsB = true) ∧
      ((hasEta' ≠ 0#32) ↔ hasEtaB = true) ∧
      ((hasLE' ≠ 0#32) ↔ hasLEB = true) ∧
      ((isNz ≠ 0#32) ↔ isNotZeroB = true) ∧
      isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
      v2IndTcPre st rt pool envRaw stRaw lh' ln' tmpErr' H4 ext4 envData4 td4 lctxN' Rown
        (v2IndPosExtraMem st pool nparams indName ic' ngPfx ngIdx' nindices par' ta'
          (v2CtExtraMem st lparams origTy lv' rl' rn' isNz nparams
            (cell64 (st + 56#64) indType ⋆ cell64 (st + 80#64) ctors ⋆ cell64 (st + 88#64) nctors ⋆
             cell64 (st + 120#64) elimLvl' ⋆ cell (t := i32) (st + 140#64) isImp' ⋆
             cell (t := i32) (st + 144#64) isK' ⋆ cell (t := i32) (st + 148#64) hasPrj' ⋆
             cell (t := i32) (st + 152#64) hasEta' ⋆ cell (t := i32) (st + 156#64) hasLE' ⋆
             cell (t := i32) (st + 160#64) isRec' ⋆ F36))) m4 ∧
      V2IndObsEnvTableAligned m4 envData4 lkenv4 ∧
      V2IndObsHookGuard env lkenv lps nparams.toNat lkIt

end

#assert_std3 v2ObsWire_envSlotsMatch_of_reflects
#assert_std3 v2ObsWire_envVer_add_ne
#assert_std3 v2ObsWire_tcCachesReadyAt_of_verNe
#assert_std3 v2ObsWire_tcWhnfReady_of_verNe
#assert_std3 v2ObsWire_tcWhnfNoLetReady_of_verNe
#assert_std3 v2ObsWire_exprClean_to_noLet
#assert_std3 v2ObsExprNoLit
#assert_std3 v2ObsWire_exprNoLit_instFvar
#assert_std3 v2ObsIsForallDomAt
#assert_std3 v2ObsLctxAllForallDom
#assert_std3 v2Obs_lctxAllForallDom_push
#assert_std3 v2Obs_lctxAllForallDom_mono
#assert_std3 v2ObsWire_lkExprLevelsBound_of_forallDomAt
#assert_std3 v2ObsWire_lkExprLevelsBound_addIndTypes
#assert_std3 v2ObsWire_trExprS_weaken_ext
#assert_std3 v2ObsWire_hasTypeCastB_weaken_ext
#assert_std3 v2ObsWire_ctorFieldsClean_setConst_ax
#assert_std3 v2ObsWire_envNoLet_setConst_ax
#assert_std3 ws3a_lctx_get_type_noLet_step
#assert_std3 ws3_rd64_eq
#assert_std3 ws3_rd32_eq
#assert_std3 ws3_wr64_exact
#assert_std3 ws3_lctx_lh_reach
#assert_std3 v2ObsConstInfoNoLet
#assert_std3 v2ObsEnvNoLet
#assert_std3 v2ObsLctxAllCdeclNoLet
#assert_std3 v2Obs_lctxAllCdeclNoLet_to_allCdecl
#assert_std3 v2Obs_lctxAllCdeclNoLet_push
#assert_std3 v2Obs_lctxAllCdeclNoLet_mono
#assert_std3 v2ObsWire_ctorTypeClean_to_exprClean
#assert_std3 v2ObsWire_fvarInLctx_to_fvarTy
#assert_std3 v2ObsWire_init_state_ok
#assert_std3 v2ObsWire_liveHeapInv_name_det
#assert_std3 v2ObsWire_liveHeapInv_cinfo_det
#assert_std3 v2ObsEnvMetaMatch
#assert_std3 v2ObsWire_mem_envMeta_eq
#assert_std3 v2ObsWire_mem_envData_eq
#assert_std3 v2ObsWire_mem_envSlotsMatch_transfer
#assert_std3 v2ObsWire_mem_lctxAllCdecl_transfer
#assert_std3 v2ObsWire_mem_lctxAllCdeclNoLet_transfer
#assert_std3 v2ObsWire_mem_lctxAllForallDom_transfer
#assert_std3 v2ObsWire_mem_tdEnvVer_eq
#assert_std3 v2ObsWire_mem_tcCachesReadyAt_transfer
#assert_std3 v2ObsWire_mem_tcWhnfReady_transfer
#assert_std3 v2ObsWire_mem_tcWhnfNoLetReady_transfer
#assert_std3 v2ObsLctxAllFvarPfx
#assert_std3 v2ObsTdNgenFresh
#assert_std3 v2ObsWire_lkKernelFreshName_ne_num
#assert_std3 v2ObsWire_lctxAllFvarPfx_nil
#assert_std3 v2ObsWire_lctxAllFvarPfx_push
#assert_std3 v2ObsWire_lctxAllFvarPfx_mono
#assert_std3 v2ObsWire_lctxAllFvarPfx_suffix
#assert_std3 v2ObsWire_lctxAllFvarPfx_of_fvarTy
#assert_std3 v2ObsWire_lctxFreshAt_of_tdNgenFresh
#assert_std3 v2ObsWire_tdNgenFresh_mono
#assert_std3 v2ObsWire_tdNgenFresh_suffix
#assert_std3 v2ObsWire_tdNgenFresh_push
#assert_std3 v2ObsWire_mem_lctxAllFvarPfx_transfer
#assert_std3 v2ObsWire_mem_tdNgPfx_eq
#assert_std3 v2ObsWire_mem_tdNgenFresh_transfer
#assert_std3 V2IndObsWireEntryInv
#assert_std3 V2IndObsWireSt0
#assert_std3 V2IndObsWireSt1
#assert_std3 V2IndObsWireSt2
#assert_std3 V2IndObsWireSt3
#assert_std3 V2IndObsWireSt4

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
