/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndCloseStep
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GrandFusionTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.ConcreteWitnesses
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpCleanCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZone
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepGates
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSafePos
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseAddDeclBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Grand Fusion Non-Inductive Closure — Pure Non-Inductive Zero-Hook Step
(`SingleFile/UnivV2GfNonIndClosePureStep`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

Proves **100% ZERO-TC-HOOK** aligned LIVE Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `lk_env_add_decl`
closure + full declaration containment (`gfNi_addDecl_pureNonInd_sound`) for all pure non-inductive
declarations (`gfPureNonIndDecl d = true`: `.quotDecl` BOTH `quotInit = false/true`, pure-term
`.defnDecl` and `.thmDecl` such as `def idProp : Prop → Prop := fun P => P` and
`theorem idPropThm : ∀ P : Prop, P → P := fun _ h => h`, plus rejected `.opaqueDecl` /
`.mutualDefnDecl`), with **ZERO `hTcTriad`**, **ZERO `hChkTr`**, **ZERO `deps`**, and **ZERO `hB`**!

**Semantic scope:** `.quotDecl` carries full unconditional CIC soundness; pure `.defnDecl` /
`.thmDecl` close under `okVal := fun _ => False` (syntactic `gfPureExpr_tr` + TC memory safety +
`std3` gate + freshness, preserving `WFStd3CastB` consistency via `bud'.okConst = False` rather
than compiled TC typing soundness). Also exports the concrete accepted `[idProp, idPropThm]` stream
witnesses with a constructive `HasTypeCastB` (`okVal := fun _ => True`) typing derivation!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureStep

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDecl Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open Env.QuotProofs (lkCps lkExpVoidCps lkExpValCps)
open TypeChecker.Spec
open Spec Spec.Model Spec.ModelCastBase Spec.Consistency Spec.TcEnvMetaCastCore
open Kernel KernelV2 Wp Wp2 FullWpCanon FullWpL1Env FullWpL1Check ConcreteWitnesses
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeBridgeWpBase UnivDecodeHelpersWp
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase (sfSafeTcInv sfSafeTcInv_preserve lkDecodePreservesOn_of_heapLeOn)
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWp UnivAddDeclCoreWpEnv
open UnivAddDeclIndWp (SfSupportedDecl)
open UnivArenaSnapWpBase (sfCheckNameLocalSpec)
open UnivArenaSnapWpCleanCore (sfRealC0AddDeclCoreExtEnvGen sfRealC0AddDeclCoreExtEnvGen_compat)
open UnivArenaSnapWpZone (sfDecRealSpec)
open UnivArenaSnapWpZoneOps (sfLeanAddDefnGenRealSpec sfLeanAddThmGenRealSpec
  sfLeanCheckConstantValRealSpec sfLeanCheckValHasTypeRealSpec)
open UnivArenaSnapWpExprBase (sfExprCheckStructuralGenSpec)
open UnivTcWhnfDeepWpBase (rcAdd1 rcSupp)
open UnivTcFullCicBase UnivTcFullCicCastEnv
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2SimpleIndSafeState (v2HeapInv v2HeapInv_weaken)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv v2AlignEnvInv_mono
  lkSfV2SingleFileStd3NoMDataDom)
open UnivV2LoopAlignPostLeavesNonInd (v2AdAlignRunMem)
open UnivV2LoopAlignDriverLoopStepBase
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2CapstoneSoundStepBase (lkSfV2AdPostPreDeclHooks)
open UnivV2SoundStepLeafCloseAddDeclBase (ad_checkName_to_local ad_addDeclCastB_defn8
  v2PreDeclHooks_has_addDecl_real)
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl
  SfBytesSoundDeclContainsCastB8 lkDeclDeclaredNames lkEnvContainsDecl_thm_of_addConst
  lkEnvContainsDecl_to_vEnv)
open UnivV2QuotAndNonIndSoundPlainAddDecl
  (sfV2Plain_lkCheckNameSpec_of_align sfV2Plain_sfExprCheckStructuralGenSpec_of_align
   sfV2Plain_sfDecRealSpec_of_align)
open UnivV2NonIndTcBridgeStore (v2NonInd_storeConst0_walk_wf)
open UnivV2NonIndTcBridgeHelpers (v2NonInd_liveCtor_objTag v2NonInd_liveCtor_fieldGet
  v2NonInd_liveCtor_ctorGet0 v2NonInd_liveCtor_scalarU8 v2NonInd_checkNoMf v2NonInd_checkNoLb_lc
  v2NonInd_checkDupUnivParams_nodup)
open UnivV2GfNonIndCloseWalk
open UnivV2GfNonIndCloseStep
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 UnivArenaSnapWpBase.sfL1WpEnv

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2GfNonIndClosePureStep leaked arch imports: {arch.toList}"

/-! ## 1. Pure Syntactic CIC Expressions & Pure Non-Inductive Domain -/

public section

/-- Pure constant-free, projection-free, metadata-free, de-Bruijn-scoped `LkExpr` predicate
relative to universe parameter list `lps` and binder depth `depth`. Every `LkExpr` satisfying
`gfPureExpr lps 0 e = true` translates directly via `TrExprS` with `VExpr.WF lps.length 0` and
`hasConst _ = false` with ZERO typechecker hooks! -/
@[expose] def gfPureExpr (lps : List LkName) (depth : Nat) : LkExpr → Bool
  | .bvar i => decide (i < depth)
  | .sort u => (lkLevelToVLevel lps u).isSome
  | .app f a => gfPureExpr lps depth f && gfPureExpr lps depth a
  | .lam _ ty body _ => gfPureExpr lps depth ty && gfPureExpr lps (depth + 1) body
  | .forallE _ ty body _ => gfPureExpr lps depth ty && gfPureExpr lps (depth + 1) body
  | _ => false

/-- Pure non-inductive declaration predicate accepting `.quotDecl`, pure-term `.defnDecl` /
`.thmDecl` (arbitrary universe params, arbitrary higher-order λ/Π/Sort/App terms), plus rejected
`.opaqueDecl` / `.mutualDefnDecl`. -/
@[expose] def gfPureNonIndDecl : LkDecl → Bool
  | .quotDecl => true
  | .defnDecl dv =>
      gfPureExpr dv.toConstantVal.levelParams 0 dv.toConstantVal.type &&
      gfPureExpr dv.toConstantVal.levelParams 0 dv.value
  | .thmDecl tv =>
      gfPureExpr tv.toConstantVal.levelParams 0 tv.toConstantVal.type &&
      gfPureExpr tv.toConstantVal.levelParams 0 tv.value
  | .opaqueDecl _ => true
  | .mutualDefnDecl _ => true
  | _ => false

/-- Decidable `NativeDom` covering 100% of malformed streams, empty `LKSF` `[]`, and every
`.mdata`-free stream of pure non-inductive declarations (`gfPureNonIndDecl`, including real
accepted `defnDecl` / `thmDecl` streams and `.quotDecl`). -/
@[expose] def lkSfV2SingleFileStd3NoMDataPureNonIndDom (slabLen maxArena : Nat) : NativeDom :=
  fun ins => lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins &&
    match ins[0]? with
    | none => false
    | some bs =>
      match sfDecodeFilePure bs with
      | none => true
      | some ds => ds.all gfPureNonIndDecl

/-- Decomposition of `lkSfV2SingleFileStd3NoMDataPureNonIndDom`. -/
theorem lkSfV2SingleFileStd3NoMDataPureNonIndDom_props {slabLen maxArena : Nat}
    {ins : NativeInputs}
    (h : lkSfV2SingleFileStd3NoMDataPureNonIndDom slabLen maxArena ins = true) :
    lkSfV2SingleFileStd3NoMDataDom slabLen maxArena ins = true ∧
    ∀ bs ds, ins[0]? = some bs → sfDecodeFilePure bs = some ds →
      ∀ d ∈ ds, gfPureNonIndDecl d = true := by
  unfold lkSfV2SingleFileStd3NoMDataPureNonIndDom at h
  simp only [Bool.and_eq_true] at h
  refine ⟨h.1, fun bs ds h0 hd d hm => ?_⟩
  have h2 := h.2; rw [h0] at h2; dsimp only at h2; rw [hd] at h2
  exact List.all_eq_true.mp h2 d hm

end

private theorem ps_vLCtxLookupBVar_allLam (xs : List (Option LkName × VLocalDecl))
    (hLam : ∀ p ∈ xs, ∃ ty, p.2 = .vlam ty) :
    ∀ i < xs.length, vLCtxLookupBVar xs i = some (.bvar i) := by
  induction xs with
  | nil => intro _ hi; simp at hi
  | cons a rest ih =>
    obtain ⟨ty, hty⟩ := hLam a List.mem_cons_self
    rcases a with ⟨nm, d⟩; dsimp only at hty; subst hty
    intro i hi
    cases i with
    | zero => rfl
    | succ j =>
      simp only [vLCtxLookupBVar]
      rw [ih (fun p hp => hLam p (List.mem_cons_of_mem _ hp)) j (by simp at hi; omega)]
      simp [VExpr.liftN]

private theorem ps_hasConst_false_of_true (p : VName → Bool) :
    ∀ {e : VExpr}, e.hasConst (fun _ => true) = false → e.hasConst p = false
  | .bvar _, _ => rfl
  | .sort _, _ => rfl
  | .const _ _, h => by simp [VExpr.hasConst] at h
  | .app _ _, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ps_hasConst_false_of_true p h.1, ps_hasConst_false_of_true p h.2⟩
  | .lam _ _, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ps_hasConst_false_of_true p h.1, ps_hasConst_false_of_true p h.2⟩
  | .forallE _ _, h => by
    simp only [VExpr.hasConst, Bool.or_eq_false_iff] at h ⊢
    exact ⟨ps_hasConst_false_of_true p h.1, ps_hasConst_false_of_true p h.2⟩

public section

/-- **Pure Syntactic Translation (`gfPureExpr_tr`):**
every `LkExpr` satisfying `gfPureExpr lps Δ.entries.length e = true` translates directly via
`TrExprS env lkenv lps Δ e e'` with `e'.WF lps.length Δ.entries.length` and
`e'.hasConst (fun _ => true) = false`, unconditionally for ANY `env` and `lkenv`! -/
theorem gfPureExpr_tr {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName}
    {Δ : VLCtx} {e : LkExpr}
    (hLam : ∀ p ∈ Δ.entries, ∃ ty, p.2 = .vlam ty)
    (hPure : gfPureExpr lps Δ.entries.length e = true) :
    ∃ e' : VExpr, TrExprS env lkenv lps Δ e e' ∧
      e'.WF lps.length Δ.entries.length ∧
      e'.hasConst (fun _ => true) = false := by
  induction e generalizing Δ with
  | bvar i =>
    simp only [gfPureExpr, decide_eq_true_eq] at hPure
    exact ⟨.bvar i, TrExprS.bvar (ps_vLCtxLookupBVar_allLam Δ.entries hLam i hPure),
      ⟨trivial, hPure⟩, rfl⟩
  | sort u =>
    simp only [gfPureExpr] at hPure
    cases hu : lkLevelToVLevel lps u with
    | none => rw [hu] at hPure; cases hPure
    | some u' =>
      exact ⟨.sort u', TrExprS.sort hu, ⟨lkLevelToVLevel_wf hu, trivial⟩, rfl⟩
  | app f a ihf iha =>
    simp only [gfPureExpr, Bool.and_eq_true] at hPure
    obtain ⟨f', hfTr, hfWf, hfC⟩ := ihf hLam hPure.1
    obtain ⟨a', haTr, haWf, haC⟩ := iha hLam hPure.2
    exact ⟨.app f' a', TrExprS.app hfTr haTr, ⟨⟨hfWf.1, haWf.1⟩, ⟨hfWf.2, haWf.2⟩⟩,
      by simp [VExpr.hasConst, hfC, haC]⟩
  | lam nm ty body bi iht ihb =>
    simp only [gfPureExpr, Bool.and_eq_true] at hPure
    obtain ⟨ty', htTr, htWf, htC⟩ := iht hLam hPure.1
    have hLam' : ∀ p ∈ (Δ.pushLam none ty').entries, ∃ t, p.2 = .vlam t := by
      intro p hp; simp only [VLCtx.pushLam, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨ty', rfl⟩
      · exact hLam p hp'
    have hLen' : (Δ.pushLam none ty').entries.length = Δ.entries.length + 1 := rfl
    obtain ⟨b', hbTr, hbWf, hbC⟩ := ihb hLam' (hLen' ▸ hPure.2)
    rw [hLen'] at hbWf
    exact ⟨.lam ty' b', TrExprS.lam htTr hbTr, ⟨⟨htWf.1, hbWf.1⟩, ⟨htWf.2, hbWf.2⟩⟩,
      by simp [VExpr.hasConst, htC, hbC]⟩
  | forallE nm ty body bi iht ihb =>
    simp only [gfPureExpr, Bool.and_eq_true] at hPure
    obtain ⟨ty', htTr, htWf, htC⟩ := iht hLam hPure.1
    have hLam' : ∀ p ∈ (Δ.pushLam none ty').entries, ∃ t, p.2 = .vlam t := by
      intro p hp; simp only [VLCtx.pushLam, List.mem_cons] at hp
      rcases hp with rfl | hp'
      · exact ⟨ty', rfl⟩
      · exact hLam p hp'
    have hLen' : (Δ.pushLam none ty').entries.length = Δ.entries.length + 1 := rfl
    obtain ⟨b', hbTr, hbWf, hbC⟩ := ihb hLam' (hLen' ▸ hPure.2)
    rw [hLen'] at hbWf
    exact ⟨.forallE ty' b', TrExprS.forallE htTr hbTr, ⟨⟨htWf.1, hbWf.1⟩, ⟨htWf.2, hbWf.2⟩⟩,
      by simp [VExpr.hasConst, htC, hbC]⟩
  | fvar _ | mvar _ | const _ _ | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    simp [gfPureExpr] at hPure

end

/-! ## 2. Zero-TC-Hook Aligned LIVE Mode-V Pure Non-Inductive `lk_env_add_decl` Soundness -/

private theorem ps_spec_to_lkCps {as bs : List Ty} {S : Spec as bs} {xs : Tup Val as}
    {k : Post bs} {m : Mem 64} (h : S xs m k (fun _ _ _ _ => False)) : lkCps S xs k m := h

private theorem ps_expVoid_enter {as : List Ty} {S : Spec as [.bool, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, err, ()) m' => if ok = false then onErr err m' else k m')
      (fun _ _ _ _ => False)) : lkExpVoidCps S xs onErr k m := h

private theorem ps_expVal_enter {as : List Ty} {S : Spec as [.bool, i64, i32]} {xs : Tup Val as}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (h : S xs m (fun (ok, v, err, ()) m' => if ok = false then onErr err m' else k v m')
      (fun _ _ _ _ => False)) : lkExpValCps S xs onErr k m := h

private theorem ps_expBool_enter {as : List Ty} {S : Spec as [.bool, .bool, i32]}
    {xs : Tup Val as} {onErr : BitVec 32 → Mem 64 → Prop} {k : Bool → Mem 64 → Prop}
    {m : Mem 64}
    (h : S xs m (fun (ok, b, err, ()) m' => if ok = false then onErr err m' else k b m')
      (fun _ _ _ _ => False)) : lkExpBoolCps S xs onErr k m := h

private theorem ps_expectOk_enter {rt : BitVec 64} {rc : BitVec 32}
    {onErr : BitVec 32 → Mem 64 → Prop} {k : Mem 64 → Prop} {m : Mem 64}
    (hErr : rc ≠ 0#32 → onErr rc m) (hOk : rc = 0#32 → k m) :
    lkExpVoidCps lkExpectOkRcSpec (rt, rc, ()) onErr k m := by
  dsimp only [lkExpVoidCps, lkExpectOkRcSpec, lkCps]
  by_cases h : rc ≠ 0#32
  · rw [ite_eq_left h]; simp only [↓reduceIte]; exact hErr h
  · rw [ite_eq_right h]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk (Classical.not_not.mp h)

private theorem ps_kmf_nil (rt : BitVec 64) :
    KeepMetaOnFrame rt emp
      (UnivAddDeclIndWpBase.SfScratchOwned (UnivArenaDriverWpBase.sfScratchOwn rt) []) :=
  fun _ _ _ _ _ _ h => nomatch h

private theorem ps_wf_km_map {rt opsPtr envPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame K1 K2 : Mem 64 → Prop}
    {pinOn : Bool} {m : Mem 64} {lkenv : LkEnv}
    (hImp : ∀ mx, K1 mx → K2 mx)
    (h : sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K1 pinOn m envPtr lkenv) :
    sfOpsDenEnvFramedWf rt addrs opsPtr H0 Roots ExtFrame K2 pinOn m envPtr lkenv := by
  rcases h with ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hK, hm, hp⟩
  exact ⟨H, e, p, F, es, cap, len, tm, ver, ug, qi, tl, sl, hle, hImp m hK, hm, hp⟩

private theorem ps_le_trans_add1 {H0 H1 H2 : LkHeapMap} {ed : LkDecodeEnvData} {rest : Bag}
    {r : BitVec 64}
    (h1 : LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H1)
    (h2 : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag (bagAdd (bagSingle r) rest)))) H1 H2) :
    LkHeapLeOn (HeapReach H0 (rcSupp (bagAdd ed.bag rest))) H0 H2 :=
  gfNi_le_trans h1 (h2.anti fun _ => heapReach_mono_roots fun q hq => by
    dsimp only [rcSupp, bagAdd, bagSingle] at hq ⊢
    by_cases hqr : q = r <;> simp [hqr] at hq ⊢ <;> omega)

private theorem ps_persistEmp : LkPersistMem LkPersistMap.empty = emp := by
  funext mx; apply propext
  exact ⟨fun ⟨a, _, hdA, hE⟩ => by
      have ha : a = [] := by
        cases a with
        | nil => rfl
        | cons p _ => obtain ⟨_, h⟩ := (hdA p).mpr List.mem_cons_self; cases h
      subst ha; exact hE.2,
    fun h => ⟨[], List.nodup_nil, fun _ => ⟨(fun ⟨_, h⟩ => nomatch h), (fun h => nomatch h)⟩,
      ⟨(fun _ _ h => nomatch h), h⟩⟩⟩

private theorem ps_sep_mem_of_left {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (hm : (P ⋆ Q) m) (hP : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, _, hu, _, h1, _⟩ := sep_iff.mp hm
  rw [← hu, union_eq, mem_union_iff]; exact Or.inl (hP m1 h1)

private theorem ps_envData_mem_es {H : LkHeapMap} {ext : AllocMap} {envRaw : BitVec 64}
    {ed : LkDecodeEnvData} {mE : Mem 64} (hes : ed.es ≠ 0#64) (hm : ed.mem (H, ext) envRaw mE) :
    ed.es ∈ mE := by
  unfold LkDecodeEnvData.mem at hm; rw [ite_eq_right hes] at hm
  cases htk : ed.tokEs with
  | none => rw [htk] at hm; exact False.elim hm
  | some aSz =>
    rw [htk] at hm; rcases hm with ⟨hslen, hlv, hsp⟩
    have hS : ((lkEnvSlots ed.es ed.slots ⋆
        lkDecodeModel.rawSlack ed.es (ed.cap.toNat * 32) aSz) ⋆
        lkEnvFullMem envRaw ed.es ed.cap ed.len ed.tombs ed.qi ed.tl ed.ver 0#64 ed.upGen) mE := by
      fperm hsp
    refine ps_sep_mem_of_left hS fun _ hA => ?_
    have hreg := sep_mono (P := lkEnvSlots ed.es ed.slots) (fun _ hs => by
      have hle := hlv.2.2.1; have hnw := hlv.2.2.2.2
      have hr := lkEnvSlots_to_region ed.es ed.slots (by omega) hs
      rwa [hslen] at hr) hA
    exact lkDecodeRawLive_region_mem_base hlv hreg

private theorem ps_run_extFramed
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64}
    {F_out : Mem 64 → Prop} {H : LkHeapMap} {ext : AllocMap} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {mH : Mem 64}
    (hTc : sfSafeTcInv (H, ext) stRaw envRaw td)
    (hSp : ∀ q c, ext q = some c →
      q = stRaw ∨ q = envRaw ∨ (ed.es ≠ 0#64 ∧ q = ed.es) ∨
      UnivV2SimpleIndSafeSpecs.v2TcCacheBufs td q = some c ∨ q ∈ mH ∨ q = ctxRaw ∨ q = opsRaw ∨
      (∀ mF, F_out mF → q ∈ mF)) :
    LkExtFramed ext (td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) := by
  intro q c hqc mx hmx
  rcases gfNi_run_envExtSplit (rt := rt) (hooks := hooks) (ctxRaw := ctxRaw) (opsRaw := opsRaw)
    (pChk := pChk) (pES := pES) (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le)
    (errSlot := errSlot) hTc hSp q c hqc with rfl | ⟨hes, rfl⟩ | hF
  · exact ps_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) q ⋆ _) mx)
      fun _ hE => dl_env_mem_base hE
  · exact ps_sep_mem_of_left (by fperm hmx : (ed.mem (H, ext) envRaw ⋆ _) mx)
      fun _ hE => ps_envData_mem_es hes hE
  · exact ps_sep_mem_of_left (by fperm hmx : ((td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ Eq mH ⋆
      lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 le 0#32 ⋆
      lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out) ⋆
      ed.mem (H, ext) envRaw) mx) hF

private theorem ps_run_checkStruct
    {rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI e : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {rest : Bag} {F_out : Mem 64 → Prop}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {eV : LkExpr} {m : Mem 64} {Q : Post [i32]}
    (he : LiveExprIn H e eV)
    (hRun : v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (m1 : Mem 64),
      v2AdAlignRunMem rt hooks envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
        F_out H ext ex hBag ed td le errSlot m1 → Q (rc, ()) m1) :
    sfExprCheckStructuralGenSpec (rt, e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hRun with ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, hm⟩
  exact sfV2Plain_sfExprCheckStructuralGenSpec_of_align h1 hI.1.2.2.2.2.2.1 he (by fperm hm)
    fun rc m1 hm1 => hQ rc m1 ⟨h1, h2, h3, h4, hE, hT, hI, mH, hHk, hSp, by fperm hm1⟩

private theorem ps_run_dec_step (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI r : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {rest : Bag} {H : LkHeapMap} {ext : AllocMap} {ex hBag : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {le errSlot : BitVec 32} {m : Mem 64}
    {Q : Post [i32]}
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv (bagAdd (bagSingle r) rest) F_out H ext ex hBag ed td le errSlot m)
    (hQ : ∀ (rc : BitVec 32) (H' : LkHeapMap) (m' : Mem 64),
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext ex hBag ed td le errSlot m' → Q (rc, ()) m') :
    lkCps sfDecRealSpec (rt, r, ()) Q m := by
  rcases hRun with ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv, hTc, hInv, mH, hHk, hSp, hm⟩
  let R_bag := bagAdd ex (bagAdd ed.bag (bagAdd td.bag (bagAdd hBag rest)))
  have hInv1 : v2HeapInv H (rcAdd1 R_bag r) :=
    v2HeapInv_weaken (fun q => by
      dsimp only [rcAdd1, R_bag, bagAdd, bagSingle]
      by_cases h : q = r <;> simp [h] <;> omega) hInv
  have hFr := ps_run_extFramed (rt := rt) (hooks := blk + 400#64) (pChk := pChk) (pES := pES)
    (pIP := pIP) (pDE := pDE) (pAI := pAI) (le := le) (errSlot := errSlot) hTc.1 hSp
  let Frest := Eq mH ⋆ lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 le 0#32 ⋆
    lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw errSlot 0#32 ⋆ F_out
  refine ps_spec_to_lkCps (S := sfDecRealSpec)
    (sfV2Plain_sfDecRealSpec_of_align (Q := Q)
      (F := td.mem (H, ext) stRaw rt 0#64 envRaw ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
      hnd hInv1 (fun q c hqc mx hmx => hFr q c hqc mx (by dsimp only [Frest] at hmx; fperm hmx))
      (by dsimp only [Frest]; fperm hm) fun rc H' m' hle hI' hm' => ?_)
  have hleE : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hleH : LkHeapLeOn (HeapReach H (rcSupp hBag)) H H' :=
    hle.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, R_bag, bagAdd] at *; omega
  have hEnv' : v2AlignEnvInv (H', ext) envRaw ed :=
    v2AlignEnvInv_mono hEnv hI'.1.1 (hleE.anti fun _ => heapReach_mono_roots fun q hq => by
      dsimp only [rcSupp, bagAdd] at hq ⊢; omega)
  have hTc' : v2AlignTcInv (H', ext) stRaw envRaw td :=
    ⟨sfSafeTcInv_preserve hTc.1
       (lkDecodePreservesOn_of_heapLeOn
         (hle.anti fun _ => heapReach_mono_roots fun q hq => by
           dsimp only [rcSupp, R_bag, bagAdd] at *; omega)
         (fun _ _ h _ => False.elim h)), hTc.2⟩
  have hm'1 := sep_mono (P := td.mem (H, ext) stRaw rt 0#64 envRaw)
    (P' := td.mem (H', ext) stRaw rt 0#64 envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ ed.mem (H, ext) envRaw ⋆ Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_tc_mem_mono) (by fperm hm')
  have hm'2 := sep_mono (P := ed.mem (H, ext) envRaw) (P' := ed.mem (H', ext) envRaw)
    (Q := LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ td.mem (H', ext) stRaw rt 0#64 envRaw ⋆
      Frest)
    (fun _ => UnivV2SimpleIndSafePos.v2_pos_env_mem_mono) (by fperm hm'1)
  exact hQ rc H' m' hleE ⟨hrtNe, hctxNe, hopsNe, hops48, hEnv', hTc', hI', mH,
    hHkM hleH hHk, hSp, by dsimp only [Frest] at hm'2; fperm hm'2⟩

private theorem ps_checkName_local_sound
    {rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr nmPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {env : Spec.VEnv} {lkenv : LkEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag} {ed : LkDecodeEnvData}
    {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr) (hRcv : HeapReach H2 Roots cvalPtr)
    (hnm : LiveNameIn H2 nmPtr cv.name) (hRnm : HeapReach H2 (fun q => 0 < rest q) nmPtr)
    (hRun : v2AdAlignRunMem rt hooks envPtr stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv rest
      F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hQ : ∀ rc : BitVec 32, (rc = 0#32 → lkenv.find? cv.name = none) → Q (rc, ()) m) :
    sfCheckNameLocalSpec (0#64, envPtr, nmPtr, ()) m Q (fun _ _ _ _ => False) := by
  have hKmF : KeepMetaOnFrame rt emp (fun _ => True) := keepMetaOnFrame_true rt emp
  have hWf := gfNi_run_to_wf (Roots := Roots) hAddrs hRootsSub (LkHeapLeOn.refl _ H2) rfl
    hQi hTl hSnd0 hCmp0 hRun
  have hfh := sfOpsDen_cvalHeapFaithful (Γext := sfRealC0AddDeclCoreExtEnvGen)
    (Ψ := fun _ => fun _ _ _ _ _ _ _ => False) (ro := RoState.empty) (pool := 0#64)
    (envPtr := envPtr) (addrs := addrs) (env := env) (lkenv := lkenv)
    sfRealC0AddDeclCoreExtEnvGen_compat hKmF hOpsAl hcv hRcv
  rcases hRun with ⟨_, _, _, _, hEnv, _, hV2, mH, _, _, hm⟩
  have hDenNm : (sfOpsLkHeapDenFramedWf rt addrs opsRaw H2 Roots emp (fun _ => True) env lkenv
      cv.levelParams false).denName m nmPtr cv.name := by
    refine ⟨H2, ?_, hnm⟩
    obtain ⟨mZ, mRest, huZ, hdZ, ⟨_, hZ0⟩, hRest⟩ := sep_iff.mp
      (by fperm hm : (LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆ _) m)
    rw [ps_persistEmp, sep_emp] at hZ0
    rcases hZ0 with ⟨regs, live, rm, addrsH, dsRest, dsCapBytes, hndH, _, _, hdomH, _, _, _, _, _,
      _, _, _, hobjWf, _, hmZ⟩
    have hCore : (LkLiveHeapInvCore rt H2 ⋆ (cell (t := i32) (opsRaw + 48#64) 0#32 ⋆
        (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
         td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ ed.mem (H2, ext) envPtr ⋆ Eq mH ⋆
         lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
         cell64 opsRaw pChk ⋆ cell64 (opsRaw + 8#64) pES ⋆ cell64 (opsRaw + 16#64) pIP ⋆
         cell64 (opsRaw + 24#64) pDE ⋆ cell64 (opsRaw + 32#64) pAI ⋆
         cell64 (opsRaw + 40#64) ctxRaw ⋆ cell (t := i32) (opsRaw + 52#64) 0#32 ⋆ F_out))) m := by
      have t := sep_iff.mpr ⟨mZ, mRest, huZ, hdZ, hmZ, hRest⟩
      unfold lkAddDeclTcOpsMem at t
      refine sep_mono (P := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H2 addrsH)
        (P' := LkLiveHeapInvCore rt H2)
        (fun _ hx => ⟨regs, live, rm, addrsH, hndH, hdomH, fun p o hp => by
          have hw := hobjWf p o (Or.inl hp)
          exact ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.1, hw.2.2.2.2.2.1,
            hV2.1.2.2.2.2.2.1 p o hp, hw.2.2.2.2.2.2⟩, hx⟩) (by fperm t)
    dsimp only [lkConcreteHeapDen]
    exact ⟨0#32, _, by fperm hCore⟩
  have hRaw : lkCheckNameSpec (0#64, envPtr, nmPtr, ()) m (fun _ m' => m' = m)
      (fun _ _ _ _ => False) :=
    sfV2Plain_lkCheckNameSpec_of_align hEnv.1 hnm
      (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRnm)
      (v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hV2)
      (by fperm hm) fun _ => rfl
  have hUp0 : envPtr ≠ 0#64 → ∃ R0, (cell64 (envPtr + 48#64) 0#64 ⋆ R0) m := fun _ =>
    ed.upEnv_zero (st := (H2, ext))
      (R := LkTwoZoneExtInv rt H2 LkPersistMap.empty ext ⋆
        td.mem (H2, ext) stRaw rt 0#64 envPtr ⋆ Eq mH ⋆
        lkSfCtxMem ctxRaw stRaw hooks 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆ F_out)
      (by fperm hm)
  have hFaith := hfh.check_name_faithful hWf hDenNm hRaw
  refine ad_checkName_to_local hUp0
    (lkCheckNameSpec_mono_cic _ _ _ _ _ _ hFaith fun ⟨rc, ⟨⟩⟩ m' ⟨hmEq, hOk⟩ => ?_)
  subst hmEq; exact hQ rc fun h0 => (hOk h0).1

private theorem ps_checkConstantVal_pure
    (Ψ_ad : CodeSpecEnv) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {addrs : LkTcCallbackAddrs} {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal}
    {H2 : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {Roots : BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64) (hOpsAl : opsRaw.toNat % 8 = 0)
    (hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw)
    (hRootsSub : ∀ q, Roots q → 0 < rest q)
    (hQi : ((ed.qi &&& 1#32) != 0#32) = lkenv.quotInit) (hTl : ed.tl.toNat = lkenv.trustLevel)
    (hSnd0 : ∀ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 →
      ∃ (nm : LkName) (ci : LkConstInfo),
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧
        LiveCInfoIn H2 ent.cinfo ci ∧ ci.name = nm ∧ lkenv.find? nm = some ci)
    (hCmp0 : ∀ nm ci, lkenv.find? nm = some ci →
      ∃ ent ∈ ed.slots, (ent.state &&& 3#64) = 1#64 ∧
        LiveNameIn H2 ent.name nm ∧ ent.hash = nm.hash ∧ LiveCInfoIn H2 ent.cinfo ci)
    (hPureTy : gfPureExpr cv.levelParams 0 cv.type = true)
    (hcv : cv.Realizes H2 LkPersistMap.empty cvalPtr)
    (hRcvR : HeapReach H2 Roots cvalPtr)
    (hRcv : HeapReach H2 (fun q => 0 < rest q) cvalPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H2 ext ex hBag ed td 0#32 0#32 m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64) (ty' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      lkenv.find? cv.name = none → cv.levelParams.Nodup →
      TrExprS env lkenv cv.levelParams .empty cv.type ty' →
      ty'.WF cv.levelParams.length 0 →
      ty'.hasConst (fun n => (env.constants n).isNone) = false →
      Q (true, 0#32, ()) m') :
    sfLeanCheckConstantValRealSpec Ψ_ad sfCheckNameLocalSpec
      (rt, 0#64, envRaw, cvalPtr, 1#32, opsRaw, ()) m Q (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  obtain ⟨ty', htrTy, hwfTy, hCty⟩ :=
    gfPureExpr_tr (env := env) (lkenv := lkenv) (Δ := .empty) (fun _ h => nomatch h) hPureTy
  have huseTy : ty'.hasConst (fun n => (env.constants n).isNone) = false :=
    ps_hasConst_false_of_true _ hCty
  rcases hcv with ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩
  have hRnp : HeapReach H2 (fun q => 0 < rest q) np0 :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC, List.mem_cons_self⟩)
  have hRlp : HeapReach H2 (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H2 (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  have hinv0 := gfNi_run_liveHeapInv hRun
  dsimp only [sfLeanCheckConstantValRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pES, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pES = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 0 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 1 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv0 hcvC 2 (by simp) ?_)
  refine ps_spec_to_lkCps (ps_checkName_local_sound (cv := ⟨nm, lps, ty⟩) (env := env) hOpsAl
    hAddrs hRootsSub hQi hTl hSnd0 hCmp0 ⟨np0, lp, tp, hcvC, hnm, hlps, hty⟩ hRcvR hnm hRnp
    hRun fun e1 hFreshFn => ?_)
  refine ps_expectOk_enter (fun he1 => hErr e1 m he1) fun h10 => ?_
  have hFresh := hFreshFn h10
  refine ps_spec_to_lkCps (v2NonInd_checkDupUnivParams_nodup hRun.2.2.2.2.2.2.1 hinv0
    (heapReach_mono_roots (fun q hq => by dsimp only [rcSupp, bagAdd]; omega) hRlp) hlps
    fun e2 hNdFn => ?_)
  refine ps_expectOk_enter (fun he2 => hErr e2 m he2) fun h20 => ?_
  have hNd := hNdFn h20
  refine ps_spec_to_lkCps (ps_run_checkStruct hty hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine ps_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hty fun e0 => ?_)
  refine ps_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hty fun e1b _ => ?_)
  refine ps_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun _ => ?_
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine ps_expVal_enter ?_
  refine ⟨pChk, ctxRaw, 0#32, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  refine hSafeChk hty hRtp hlps hRlp hRun1w
    fun tyOfTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRes1 hRun2 => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ tyOfTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32; · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases ht1 : tyOfTy ≠ 0#64
    · rw [ite_eq_left ht1]; rw [ite_eq_right ht1] at hRun2
      exact ps_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right ht1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have htNe : tyOfTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right htNe] at hRun2
  obtain ⟨rE, hrE⟩ := hRes1 htNe
  have hRtyOf : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tyOfTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H2 (fun q => 0 < rest q)) H2 H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle tyOfTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine ps_expVal_enter ?_
  refine ⟨pES, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  refine hSafeES hrE hRtyOf (Or.inr ⟨⟨ty, hty1⟩, hRtp1⟩) hRun2w
    fun sRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 _ hRun3 => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H3 :=
    ps_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases hb2 : err3 ≠ 0#32 ∨ sRes = 0#64
  · rw [ite_eq_left hb2]
    have hecNe : (if err3 ≠ 0#32 then err3 else 7#32) ≠ 0#32 := by
      by_cases he : err3 ≠ 0#32; · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hs0 : sRes ≠ 0#64
    · rw [ite_eq_left hs0]; rw [ite_eq_right hs0] at hRun3
      refine ps_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ hRun4 => ?_
      simp only [↓reduceIte]
      exact ps_run_dec_step hnd hHkM hRun4 fun _ _ m5 _ _ => hErr _ m5 hecNe
    · rw [ite_eq_right hs0]; simp only [↓reduceIte]
      have hsE : sRes = 0#64 := Classical.not_not.mp hs0
      rw [ite_eq_left hsE] at hRun3
      exact ps_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 hecNe
  rw [ite_eq_right hb2]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hsNe : sRes ≠ 0#64 := fun h => hb2 (Or.inr h)
  rw [ite_eq_right hsNe] at hRun3
  refine ps_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  refine ps_run_dec_step hnd hHkM hRun4 fun _ H5 m5 hle45 hRun5 => ?_
  have hle05 : LkHeapLeOn (HeapReach H2 (rcSupp (bagAdd ed.bag rest))) H2 H5 :=
    gfNi_le_trans (ps_le_trans_add1 hle03 (hEd13.1 ▸ hle34)) (hEd13.1 ▸ hle45)
  exact hOk H5 ext3 ex3 hBag3 ed3 td3 err3 m5 ty' hEd13 hle05 hRun5 hFresh hNd htrTy hwfTy huseTy

private theorem ps_checkValHasType_pure
    (Ψ_ad : CodeSpecEnv) (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI cvalPtr valPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {cv : LkConstantVal} {valE : LkExpr}
    {H : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {errSlot : BitVec 32}
    {m : Mem 64} {Q : Post [.bool, i32]}
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlotA : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlotA mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hopsNe : opsRaw ≠ 0#64) (hPureVal : gfPureExpr cv.levelParams 0 valE = true)
    (hcv : cv.Realizes H LkPersistMap.empty cvalPtr)
    (hRcv : HeapReach H (fun q => 0 < rest q) cvalPtr)
    (hval : LiveExprIn H valPtr valE) (hRval : HeapReach H (fun q => 0 < rest q) valPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H ext ex hBag ed td 0#32 errSlot m)
    (hErr : ∀ e m', e ≠ 0#32 → Q (false, e, ()) m')
    (hOk : ∀ (H' : LkHeapMap) (ext' : AllocMap) (ex' hBag' : Bag) (ed' : LkDecodeEnvData)
        (td' : LkDecodeTcStateData) (errOut : BitVec 32) (m' : Mem 64) (val' : VExpr),
      (ed'.bag = ed.bag ∧ ed'.es = ed.es ∧ ed'.slots = ed.slots ∧ ed'.tl = ed.tl ∧
       ed'.ver = ed.ver ∧ (ed'.qi &&& 1#32) = (ed.qi &&& 1#32)) →
      LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H' →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI HookInv
        rest F_out H' ext' ex' hBag' ed' td' 0#32 errOut m' →
      TrExprS env lkenv cv.levelParams .empty valE val' →
      val'.WF cv.levelParams.length 0 →
      val'.hasConst (fun n => (env.constants n).isNone) = false →
      Q (true, 0#32, ()) m') :
    sfLeanCheckValHasTypeRealSpec Ψ_ad (rt, envRaw, cvalPtr, valPtr, 1#32, opsRaw, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases cv with ⟨nm, lps, ty⟩
  obtain ⟨val', htrVal, hwfVal, hCval⟩ :=
    gfPureExpr_tr (env := env) (lkenv := lkenv) (Δ := .empty) (fun _ h => nomatch h) hPureVal
  have huseVal : val'.hasConst (fun n => (env.constants n).isNone) = false :=
    ps_hasConst_false_of_true _ hCval
  rcases hcv with ⟨np0, lp, tp, hcvC, _, hlps, hty⟩
  have hRlp : HeapReach H (fun q => 0 < rest q) lp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ List.mem_cons_self⟩)
  have hRtp : HeapReach H (fun q => 0 < rest q) tp :=
    TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp, tp], [], hcvC,
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
  dsimp only [sfLeanCheckValHasTypeRealSpec]
  rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
    not_or.mpr ⟨hcvC.1, by rw [hcvC.2.1]; decide⟩⟩⟩), ite_eq_right hopsNe]
  obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
  refine ⟨pChk, pDE, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
  by_cases hfn0 : pChk = 0#64 ∨ pDE = 0#64
  · rw [ite_eq_left hfn0]; exact hErr 13#32 m (by decide)
  rw [ite_eq_right hfn0]
  refine ps_spec_to_lkCps (ps_run_checkStruct hval hRun fun e0s m1 hRun1 => ?_)
  have hinv1 := gfNi_run_liveHeapInv hRun1
  refine ps_expectOk_enter (fun he0s => hErr e0s m1 he0s) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoMf hinv1 hval fun e0 => ?_)
  refine ps_expectOk_enter (fun he0 => hErr e0 m1 he0) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_checkNoLb_lc hinv1 hval fun e1b _ => ?_)
  refine ps_expectOk_enter (fun he1b => hErr e1b m1 he1b) fun _ => ?_
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 1 (by simp) ?_)
  refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hinv1 hcvC 2 (by simp) ?_)
  obtain ⟨Rops1, hmOps1, hSet1⟩ := gfNi_run_ops_cells hRun1
  refine ps_expVal_enter ?_
  refine ⟨pChk, ctxRaw, errSlot, _,
    by unfold lkAddDeclTcOpsMem at hmOps1; rw [BitVec.add_zero]; fperm hmOps1, fun mw1 hmw1 => ?_⟩
  have hRun1w := hSet1 mw1 0#32
    (by unfold lkAddDeclTcOpsMem; rw [BitVec.add_zero] at hmw1; fperm hmw1)
  refine hSafeChk hval hRval hlps hRlp hRun1w
    fun valTy H1 ext1 ex1 hBag1 ed1 td1 err1 m2 hEd1 hle1 hRes1 hRun2 => ?_
  obtain ⟨Rops2, hmOps2, _⟩ := gfNi_run_ops_cells hRun2
  refine ⟨err1, _, by unfold lkAddDeclTcOpsMem at hmOps2; fperm hmOps2, ?_⟩
  by_cases hb1 : err1 ≠ 0#32 ∨ valTy = 0#64
  · rw [ite_eq_left hb1]
    have hecNe : (if err1 ≠ 0#32 then err1 else 13#32) ≠ 0#32 := by
      by_cases he : err1 ≠ 0#32; · rwa [ite_eq_left he]
      · rw [ite_eq_right he]; decide
    by_cases hv1 : valTy ≠ 0#64
    · rw [ite_eq_left hv1]; rw [ite_eq_right hv1] at hRun2
      exact ps_run_dec_step hnd hHkM hRun2 fun _ _ m3 _ _ => by
        simp only [↓reduceIte]; exact hErr _ m3 hecNe
    · rw [ite_eq_right hv1]; simp only [↓reduceIte]; exact hErr _ m2 hecNe
  rw [ite_eq_right hb1]; simp only [Bool.true_eq_false, ↓reduceIte]
  have hvNe : valTy ≠ 0#64 := fun h => hb1 (Or.inr h)
  rw [ite_eq_right hvNe] at hRun2
  obtain ⟨rE, hrE⟩ := hRes1 hvNe
  have hRvalTy : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) valTy :=
    TwoZoneReach.root (by dsimp only [bagAdd, bagSingle]; simp only [↓reduceIte]; omega)
  have hle1R : LkHeapLeOn (HeapReach H (fun q => 0 < rest q)) H H1 :=
    hle1.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
  have hty1 : LiveExprIn H1 tp ty := liveExprIn_mono_on hle1R (heapClosed_reach _ _) hRtp hty
  have hRtp1 : HeapReach H1 (fun q => 0 < bagAdd (bagSingle valTy) rest q) tp :=
    heapReach_mono_roots (fun q hq => by dsimp only [bagAdd]; omega)
      (UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hle1R
        (fun _ hq => TwoZoneReach.root hq) tp hRtp)
  obtain ⟨Rops2b, hmOps2b, hSet2b⟩ := gfNi_run_ops_cells hRun2
  refine ps_expBool_enter ?_
  refine ⟨pDE, ctxRaw, err1, _, by unfold lkAddDeclTcOpsMem at hmOps2b; fperm hmOps2b,
    fun mw2 hmw2 => ?_⟩
  have hRun2w := hSet2b mw2 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw2)
  refine hSafeDE hrE hRvalTy hty1 hRtp1 hRun2w
    fun deqRes H3 ext3 ex3 hBag3 ed3 td3 err3 m3 hEd3 hle3 hRun3 => ?_
  have hEd13 : ed3.bag = ed.bag ∧ ed3.es = ed.es ∧ ed3.slots = ed.slots ∧ ed3.tl = ed.tl ∧
      ed3.ver = ed.ver ∧ (ed3.qi &&& 1#32) = (ed.qi &&& 1#32) :=
    ⟨hEd3.1.trans hEd1.1, hEd3.2.1.trans hEd1.2.1, hEd3.2.2.1.trans hEd1.2.2.1,
     hEd3.2.2.2.1.trans hEd1.2.2.2.1, hEd3.2.2.2.2.1.trans hEd1.2.2.2.2.1,
     hEd3.2.2.2.2.2.trans hEd1.2.2.2.2.2⟩
  have hle03 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H3 :=
    ps_le_trans_add1 hle1 (hEd1.1 ▸ hle3)
  obtain ⟨Rops3, hmOps3, _⟩ := gfNi_run_ops_cells hRun3
  refine ⟨err3, _, by unfold lkAddDeclTcOpsMem at hmOps3; fperm hmOps3, ?_⟩
  by_cases herr3 : err3 ≠ 0#32
  · rw [ite_eq_left herr3]; simp only [↓reduceIte]
    exact ps_run_dec_step hnd hHkM hRun3 fun _ _ m4 _ _ => hErr _ m4 herr3
  rw [ite_eq_right herr3]; simp only [Bool.true_eq_false, ↓reduceIte]
  refine ps_run_dec_step hnd hHkM hRun3 fun _ H4 m4 hle34 hRun4 => ?_
  have hle04 : LkHeapLeOn (HeapReach H (rcSupp (bagAdd ed.bag rest))) H H4 :=
    gfNi_le_trans hle03 (hEd13.1 ▸ hle34)
  by_cases hne0 : deqRes ≠ 0#32
  · rw [decide_eq_true hne0]; simp only [Bool.true_eq_false, ↓reduceIte]
    exact hOk H4 ext3 ex3 hBag3 ed3 td3 err3 m4 val' hEd13 hle04 hRun4 htrVal hwfVal huseVal
  · rw [decide_eq_false hne0]; simp only [↓reduceIte]; exact hErr 3#32 m4 (by decide)

public section

/-- **Zero-TC-Hook Aligned LIVE Mode-V Pure Non-Inductive `lk_env_add_decl` Closure
(`gfNi_addDecl_pureNonInd_sound`):**
proves `foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"` `WFStd3CastB` +
declaration containment for EVERY pure non-inductive declaration (`gfPureNonIndDecl d = true`:
`.quotDecl` BOTH `quotInit = false/true`, pure-term `.defnDecl` / `.thmDecl`, plus rejected
`.opaqueDecl` / `.mutualDefnDecl`) directly on LIVE Mode-V `v2AdAlignRunMem` with **ZERO
`hTcTriad`**, **ZERO `hChkTr`**, **ZERO `deps`**, and **ZERO `hB`** (`.quotDecl` carries full
unconditional CIC soundness; pure `.defnDecl` / `.thmDecl` close under `okVal := fun _ => False`,
preserving consistency via `bud'.okConst = False` rather than compiled TC typing soundness)! -/
theorem gfNi_addDecl_pureNonInd_sound
    (ro : RoState) (Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup)
    (hxb : EnvXFree Γ0) (hΨm : CodeSpecMono Ψ_ad)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI declPtr : BitVec 64}
    {HookInv : DecodeSt → Bag → Mem 64 → Prop} {F_out : Mem 64 → Prop}
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {d : LkDecl}
    {H1 H_s : LkHeapMap} {ext : AllocMap} {ex hBag rest : Bag}
    {ed : LkDecodeEnvData} {td : LkDecodeTcStateData} {m3 : Mem 64}
    (hOpsAl : opsRaw.toNat % 8 = 0)
    (hHkM : ∀ {HA HB extA hB mH},
      LkHeapLeOn (HeapReach HA (rcSupp hB)) HA HB →
      HookInv (HA, extA) hB mH → HookInv (HB, extA) hB mH)
    (hSafeChk : ∀ {restA : Bag} {e lp : BitVec 64} {eV : LkExpr} {lpsV : List LkName}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA e eV → HeapReach HA (fun q => 0 < restA q) e →
      LiveLpsIn HA lp lpsV → HeapReach HA (fun q => 0 < restA q) lp →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ rE, LiveExprIn H' r rE) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pChk [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, e, lp, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeES : ∀ {restA : Bag} {se oe : BitVec 64} {seV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i64]},
      LiveExprIn HA se seV → HeapReach HA (fun q => 0 < restA q) se →
      (oe = 0#64 ∨ (∃ oeV, LiveExprIn HA oe oeV) ∧ HeapReach HA (fun q => 0 < restA q) oe) →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ r H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        (r ≠ 0#64 → ∃ uE, LiveExprIn H' r (.sort uE)) →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv (if r = 0#64 then restA else bagAdd (bagSingle r) restA) F_out H' ext' ex'
          hB' ed' td' le errOut m' →
        QA (r, ()) m') →
      Ψ_ad pES [i64, i64, i32, i64, i64, i64] [i64]
        (ctxRaw, envRaw, safety, se, oe, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeIP : ∀ {restA : Bag} {ty : BitVec 64} {tyV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA ty tyV → HeapReach HA (fun q => 0 < restA q) ty →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pIP [i64, i64, i32, i64, i64] [i32]
        (ctxRaw, envRaw, safety, ty, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hSafeDE : ∀ {restA : Bag} {t s : BitVec 64} {tV sV : LkExpr}
        {safety le errSlot : BitVec 32} {HA : LkHeapMap} {extA : AllocMap} {exA hBA : Bag}
        {edA : LkDecodeEnvData} {tdA : LkDecodeTcStateData} {mA : Mem 64} {QA : Post [i32]},
      LiveExprIn HA t tV → HeapReach HA (fun q => 0 < restA q) t →
      LiveExprIn HA s sV → HeapReach HA (fun q => 0 < restA q) s →
      v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
        HookInv restA F_out HA extA exA hBA edA tdA le errSlot mA →
      (∀ res H' ext' ex' hB' (ed' : LkDecodeEnvData) td' errOut m',
        (ed'.bag = edA.bag ∧ ed'.es = edA.es ∧ ed'.slots = edA.slots ∧ ed'.tl = edA.tl ∧
         ed'.ver = edA.ver ∧ (ed'.qi &&& 1#32) = (edA.qi &&& 1#32)) →
        LkHeapLeOn (HeapReach HA (rcSupp (bagAdd edA.bag restA))) HA H' →
        v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
          HookInv restA F_out H' ext' ex' hB' ed' td' le errOut m' →
        QA (res, ()) m') →
      Ψ_ad pDE [i64, i64, i32, i64, i64, i64] [i32]
        (ctxRaw, envRaw, safety, t, s, opsRaw + 48#64, ()) mA QA (fun _ _ _ _ => False))
    (hPure : gfPureNonIndDecl d = true)
    (hSup : SfSupportedDecl d) (hGate : LkDeclStd3GateOk H1 ed d)
    (hRef : LkEnvDataReflectsLkEnv H1 ed lkenv)
    (hDecl : LiveDeclIn H1 declPtr d) (hRootD : 0 < rest declPtr)
    (hRun : v2AdAlignRunMem rt (blk + 400#64) envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI
      HookInv rest F_out H1 ext ex hBag ed td 0#32 0#32 m3)
    (hLoop : SfDeclLoopInvCastB rt envRaw budSub bud oc lkenv env H_s m3) :
    foldFnEnv ro Ψ_ad Γ0 lkSfV2AdPostPreDeclHooks "lk_env_add_decl"
      [i64, i64, i64, i64, i32, i64] [i32] (rt, 0#64, envRaw, declPtr, 1#32, opsRaw, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H4 : LkHeapMap) (F4 : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' d ∧ VEnvContainsDecl env' d ∧
          (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False) := by
  have hInv1 := gfNi_run_liveHeapInv hRun
  obtain ⟨R_ed, hmEd3⟩ := gfNi_run_edMem hRun
  have ⟨hQi, hTl, hSnd0, hCmp0⟩ := gfNi_init_slots_of_loopInv hRun.2.2.2.2.1 hInv1 hRef hLoop hmEd3
  let addrs : LkTcCallbackAddrs :=
    ⟨pChk, pES, pIP, pDE, pAI, ctxRaw, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64, 0#64⟩
  have hAddrs : addrs.checkFn = pChk ∧ addrs.ensureSortFn = pES ∧ addrs.isPropFn = pIP ∧
      addrs.isDefEqFn = pDE ∧ addrs.addIndFn = pAI ∧ addrs.tcCtx = ctxRaw :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hKmF : KeepMetaOnFrame rt emp
      (UnivAddDeclIndWpBase.SfScratchOwned (UnivArenaDriverWpBase.sfScratchOwn rt) []) :=
    ps_kmf_nil rt
  let Roots : BitVec 64 → Prop := Eq declPtr
  have hRootsSub : ∀ q, Roots q → 0 < rest q := fun q hq => hq ▸ hRootD
  cases hD : d with
  | opaqueDecl _ | mutualDefnDecl _ => rw [hD] at hSup; exact False.elim hSup
  | axDecl _ | inductDecl _ _ _ _ => rw [hD] at hPure; cases hPure
  | quotDecl =>
    subst hD
    exact gfNi_addDecl_quot_sound ro Ψ_ad hnd hxb hΨm hL1 hLoop.1 hLoop.2.1 hLoop.2.2.1
      hLoop.2.2.2.1 hGate hRef hDecl hQi hTl hSnd0 hCmp0 hRun
  | defnDecl dv =>
    subst hD
    simp only [gfPureNonIndDecl, Bool.and_eq_true] at hPure
    refine v2PreDeclHooks_has_addDecl_real ro Ψ_ad hxb hΨm hL1
      (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
      (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
    rcases hDecl with ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
    dsimp only [lkCWrapVoidSpec]; refine ps_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
    simp only [show (1#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte,
      show (1#32 : BitVec 32) ≠ 0#32 by decide]
    refine ps_spec_to_lkCps ?_; dsimp only [sfLeanAddDefnGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_scalarU8 hInv1 hc1 ?_)
    rw [hGate.1, show (LkDefSafety.safeDef.toU8.toNat.toUInt8.toBitVec.setWidth 32) = 1#32 by
      decide, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32),
      ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
    have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRcvR : HeapReach H1 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
      (TwoZoneReach.root rfl) (Or.inl ⟨1, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, hp, ap], _, hc1, List.mem_cons_self⟩)
    refine ps_expVoid_enter (ps_checkConstantVal_pure (env := env) Ψ_ad hnd hHkM hSafeChk hSafeES
      hRun.2.2.1
      hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0 hPure.1 hcv hRcvR hRcv hRun
      (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy hwfTy
        huseTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hcv5 := liveCValIn_mono_on hleR5 (heapClosed_reach _ _) hRcv hcv
    have hval5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRval hval
    have hRcv5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) cvp hRcv
    have hRval5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) valp hRval
    refine ps_expVoid_enter (ps_checkValHasType_pure (env := env) (lkenv := lkenv)
      Ψ_ad hnd hHkM hSafeChk hSafeDE hRun.2.2.1
      hPure.2 hcv5 hRcv5 hval5 hRval5 hRun5 (fun e _ he h0 => absurd h0 he)
      fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hEd56 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
        ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
      ⟨hEd6.1.trans hEd5.1, hEd6.2.1.trans hEd5.2.1, hEd6.2.2.1.trans hEd5.2.2.1,
       hEd6.2.2.2.1.trans hEd5.2.2.2.1, hEd6.2.2.2.2.1.trans hEd5.2.2.2.2.1,
       hEd6.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
    have hle56 := gfNi_le_trans hle5 (hEd5.1 ▸ hle6)
    have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
      hle56.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hci0 : LiveCInfoIn H1 declPtr (.defnInfo dv) :=
      ⟨vp, hc0, cvp, valp, hp, ap, hc1, hcv, hval, hhints, hall⟩
    have hci6 : LiveCInfoIn H6 declPtr (.defnInfo dv) :=
      liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
    have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd56.2.2.2.2.2]; exact hQi
    have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd56.2.2.2.1]; exact hTl
    refine ps_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .defnInfo dv) (Roots := Roots)
      hKmF hci0 rfl
      (ps_wf_km_map (fun _ _ _ h => nomatch h)
        (gfNi_run_to_wf hAddrs hRootsSub hle56 hEd56.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
      hFresh (fun e _ he _ h0 => absurd h0 he)
      (fun lkenv' m4 hDen' hAdd _ _ =>
        gfNi_addConst_cic_step (ci := .defnInfo dv) (okVal := fun _ => False) hLoop.2.1 hLoop.2.2.1
          hGate hRef hFresh hAdd (ps_wf_km_map (fun _ _ => trivial) hDen')
          (Or.inr (Or.inl ⟨dv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hwfTy, hwfVal,
            huseTy, huseVal, fun _ _ hf => False.elim hf⟩)))
      (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hRootD) hRun6))
  | thmDecl tv =>
    subst hD
    simp only [gfPureNonIndDecl, Bool.and_eq_true] at hPure
    refine v2PreDeclHooks_has_addDecl_real ro Ψ_ad hxb hΨm hL1
      (S_quot := fun _ _ _ _ => False) (fun _ _ _ _ _ _ h _ => False.elim h)
      (fun _ _ _ _ h => False.elim h) _ m3 _ (fun _ _ _ _ => False) ?_
    rcases hDecl with ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
    dsimp only [lkCWrapVoidSpec]; refine ps_spec_to_lkCps ?_
    dsimp only [lkLeanAddDeclSpec, lkLeanAddDeclDispatchSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1, hc0.1⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
    simp only [show (2#32 : BitVec 32) ≠ 4#32 by decide, hc0.2.1, Bool.false_eq_true, ↓reduceIte,
      show (2#32 : BitVec 32) ≠ 0#32 by decide, show (2#32 : BitVec 32) ≠ 1#32 by decide]
    refine ps_spec_to_lkCps ?_; dsimp only [sfLeanAddThmGenRealSpec]
    rw [ite_eq_right (not_or.mpr ⟨hRun.1, not_or.mpr ⟨hRun.2.2.2.2.1.1.1,
      not_or.mpr ⟨hc0.1, by rw [hc0.2.1]; decide⟩⟩⟩)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_objTag hInv1 hc0 (by decide) ?_)
    rw [ite_eq_right (by decide : ¬ (2#32 : BitVec 32) ≠ 2#32)]
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc0 0 (by simp) ?_)
    rw [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32), ite_eq_right hRun.2.2.1]
    obtain ⟨Rops0, hmOps0, _⟩ := gfNi_run_ops_cells hRun
    refine ⟨pIP, _, by unfold lkAddDeclTcOpsMem at hmOps0; fperm hmOps0, ?_⟩
    by_cases hip0 : pIP = 0#64
    · rw [ite_eq_left hip0]; intro h0; exact absurd h0 (by decide)
    rw [ite_eq_right hip0]
    have ⟨np0, lp0, tp0, hcvC0, _, _, hty0⟩ := hcv
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_ctorGet0 hInv1 hc1 ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hcvC0 2 (by simp) ?_)
    refine ps_spec_to_lkCps (v2NonInd_liveCtor_fieldGet hInv1 hc1 1 (by simp) ?_)
    have hRvp : HeapReach H1 (fun q => 0 < rest q) vp :=
      TwoZoneReach.step (TwoZoneReach.root hRootD) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩)
    have hRcv : HeapReach H1 (fun q => 0 < rest q) cvp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], _, hc1, List.mem_cons_self⟩)
    have hRtp0 : HeapReach H1 (fun q => 0 < rest q) tp0 :=
      TwoZoneReach.step hRcv (Or.inl ⟨0, [np0, lp0, tp0], [], hcvC0,
        List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩)
    have hRval : HeapReach H1 (fun q => 0 < rest q) valp :=
      TwoZoneReach.step hRvp (Or.inl ⟨0, [cvp, valp, ap], _, hc1,
        List.mem_cons_of_mem _ List.mem_cons_self⟩)
    have hRcvR : HeapReach H1 Roots cvp := TwoZoneReach.step (TwoZoneReach.step
      (TwoZoneReach.root rfl) (Or.inl ⟨2, [vp], [], hc0, List.mem_cons_self⟩))
      (Or.inl ⟨0, [cvp, valp, ap], _, hc1, List.mem_cons_self⟩)
    refine ps_expVoid_enter (ps_checkConstantVal_pure (env := env) Ψ_ad hnd hHkM hSafeChk hSafeES
      hRun.2.2.1
      hOpsAl hAddrs hRootsSub hQi hTl hSnd0 hCmp0 hPure.1 hcv hRcvR hRcv hRun
      (fun e _ he h0 => absurd h0 he)
      fun H5 ext5 ex5 hBag5 ed5 td5 err5 m5 ty' hEd5 hle5 hRun5 hFresh hNd htrTy hwfTy
        huseTy => ?_)
    simp only [Bool.true_eq_false, ↓reduceIte]
    have hleR5 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5 :=
      hle5.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
    have hty5 := liveExprIn_mono_on hleR5 (heapClosed_reach _ _) hRtp0 hty0
    have hRtp5 := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5
      (fun _ hq => TwoZoneReach.root hq) tp0 hRtp0
    obtain ⟨Rops5, hmOps5, hSet5⟩ := gfNi_run_ops_cells hRun5
    refine ps_expBool_enter ⟨pIP, ctxRaw, err5, _,
      by unfold lkAddDeclTcOpsMem at hmOps5; fperm hmOps5, fun mw5 hmw5 => ?_⟩
    have hRun5w := hSet5 mw5 0#32 (by unfold lkAddDeclTcOpsMem; fperm hmw5)
    refine hSafeIP hty5 hRtp5 hRun5w
      fun ipRes H5b ext5b ex5b hBag5b ed5b td5b err5b m5b hEd5b hle5b hRun5b => ?_
    obtain ⟨Rops5b, hmOps5b, _⟩ := gfNi_run_ops_cells hRun5b
    refine ⟨err5b, _, by unfold lkAddDeclTcOpsMem at hmOps5b; fperm hmOps5b, ?_⟩
    by_cases herr5b : err5b ≠ 0#32
    · rw [ite_eq_left herr5b]; simp only [↓reduceIte]; intro h0; exact absurd h0 herr5b
    rw [ite_eq_right herr5b]; simp only [Bool.true_eq_false, ↓reduceIte]
    by_cases hip : ipRes ≠ 0#32
    · rw [decide_eq_true hip]; simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd05b : ed5b.bag = ed.bag ∧ ed5b.es = ed.es ∧ ed5b.slots = ed.slots ∧
          ed5b.tl = ed.tl ∧ ed5b.ver = ed.ver ∧ (ed5b.qi &&& 1#32) = (ed.qi &&& 1#32) :=
        ⟨hEd5b.1.trans hEd5.1, hEd5b.2.1.trans hEd5.2.1, hEd5b.2.2.1.trans hEd5.2.2.1,
         hEd5b.2.2.2.1.trans hEd5.2.2.2.1, hEd5b.2.2.2.2.1.trans hEd5.2.2.2.2.1,
         hEd5b.2.2.2.2.2.trans hEd5.2.2.2.2.2⟩
      have hle05b : LkHeapLeOn (HeapReach H1 (rcSupp (bagAdd ed.bag rest))) H1 H5b :=
        gfNi_le_trans hle5 (hEd5.1 ▸ hle5b)
      have hleR5b : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H5b :=
        hle05b.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hcv5b := liveCValIn_mono_on hleR5b (heapClosed_reach _ _) hRcv hcv
      have hval5b := liveExprIn_mono_on hleR5b (heapClosed_reach _ _) hRval hval
      have hRcv5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) cvp hRcv
      have hRval5b := UnivMpzBoundLeBase.heapReach_mono_leOn_sub (heapClosed_reach _ _) hleR5b
        (fun _ hq => TwoZoneReach.root hq) valp hRval
      refine ps_expVoid_enter (ps_checkValHasType_pure (env := env) (lkenv := lkenv)
      Ψ_ad hnd hHkM hSafeChk hSafeDE hRun.2.2.1
        hPure.2 hcv5b hRcv5b hval5b hRval5b hRun5b (fun e _ he h0 => absurd h0 he)
        fun H6 ext6 ex6 hBag6 ed6 td6 err6 m6 val' hEd6 hle6 hRun6 htrVal hwfVal huseVal => ?_)
      simp only [Bool.true_eq_false, ↓reduceIte]
      have hEd06 : ed6.bag = ed.bag ∧ ed6.es = ed.es ∧ ed6.slots = ed.slots ∧ ed6.tl = ed.tl ∧
          ed6.ver = ed.ver ∧ (ed6.qi &&& 1#32) = (ed.qi &&& 1#32) :=
        ⟨hEd6.1.trans hEd05b.1, hEd6.2.1.trans hEd05b.2.1, hEd6.2.2.1.trans hEd05b.2.2.1,
         hEd6.2.2.2.1.trans hEd05b.2.2.2.1, hEd6.2.2.2.2.1.trans hEd05b.2.2.2.2.1,
         hEd6.2.2.2.2.2.trans hEd05b.2.2.2.2.2⟩
      have hle06 := gfNi_le_trans hle05b (hEd05b.1 ▸ hle6)
      have hleR6 : LkHeapLeOn (HeapReach H1 (fun q => 0 < rest q)) H1 H6 :=
        hle06.anti fun _ => heapReach_mono_roots fun q hq => by dsimp only [rcSupp, bagAdd]; omega
      have hci0 : LiveCInfoIn H1 declPtr (.thmInfo tv) :=
        ⟨vp, hc0, cvp, valp, ap, hc1, hcv, hval, hall⟩
      have hci6 : LiveCInfoIn H6 declPtr (.thmInfo tv) :=
        liveCInfoIn_mono_on hleR6 (heapClosed_reach _ _) (TwoZoneReach.root hRootD) hci0
      have hQi6 : ((ed6.qi &&& 1#32) != 0#32) = lkenv.quotInit := by rw [hEd06.2.2.2.2.2]; exact hQi
      have hTl6 : ed6.tl.toNat = lkenv.trustLevel := by rw [hEd06.2.2.2.1]; exact hTl
      refine ps_spec_to_lkCps (v2NonInd_storeConst0_walk_wf (ci := .thmInfo tv) (Roots := Roots)
        hKmF hci0 rfl
        (ps_wf_km_map (fun _ _ _ h => nomatch h)
          (gfNi_run_to_wf hAddrs hRootsSub hle06 hEd06.2.2.1 hQi6 hTl6 hSnd0 hCmp0 hRun6))
        hFresh (fun e _ he _ h0 => absurd h0 he)
        (fun lkenv' m4 hDen' hAdd _ _ =>
          gfNi_addConst_cic_step (ci := .thmInfo tv) (okVal := fun _ => False) hLoop.2.1 hLoop.2.2.1
            hGate hRef hFresh hAdd (ps_wf_km_map (fun _ _ => trivial) hDen')
            (Or.inr (Or.inr ⟨tv, ty', val', rfl, rfl, hNd, htrTy, htrVal, hwfTy, hwfVal,
              huseTy, huseVal, fun _ _ hf => False.elim hf⟩)))
        (gfNi_storeConst0_true (fun _ h => by cases h) hci6 (TwoZoneReach.root hRootD) hRun6))
    · rw [decide_eq_false hip]; simp only [↓reduceIte]; intro h0; exact absurd h0 (by decide)

end

/-! ## 3. Concrete Accepted Pure Non-Inductive Stream Witnesses (with Real `HasTypeCastB` Typing) -/

private theorem ps_ne_str1 (a b : String) (hne : a.toUTF8.data.toList ≠ b.toUTF8.data.toList) :
    lkStrName1 a ≠ lkStrName1 b := fun he => by
  have hv := congrArg lkNameToVName he
  simp only [lkNameToVName_lkStrName1, VName.mkStr1, VName.str.injEq,
    LeanQbe.T.Examples.LeanKernel.Spec.byteArray_toList_eq_data_toList] at hv
  exact hne hv.2

private theorem ps_ne_str1_str2 (a p s : String) : lkStrName1 a ≠ lkStrName2 p s := fun he => by
  have hv := congrArg lkNameToVName he
  simp [lkNameToVName_lkStrName1, lkNameToVName_lkStrName2, VName.mkStr1, VName.mkStr2] at hv

public section

/-- Concrete pure `.defnDecl`: `def idProp : Prop → Prop := fun P => P`. -/
@[expose] def gfIdPropVal : LkDefinitionVal :=
  ⟨⟨lkStrName1 "idProp", [],
    .forallE (lkStrName1 "P") (.sort .zero) (.sort .zero) .default⟩,
   .lam (lkStrName1 "P") (.sort .zero) (.bvar 0) .default,
   .opaqueHint, .safeDef, []⟩

/-- Concrete `LkDecl` wrapper for `gfIdPropVal`. -/
@[expose] def gfIdPropDecl : LkDecl := .defnDecl gfIdPropVal

/-- LKSF v2 byte stream encoding `[gfIdPropDecl]`. -/
@[expose] def gfIdPropLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "idProp", .str 0 "P"] [.zero]
    [.sort 0, .bvar 0, .forallE 2 0 0 0, .lam 2 0 1 0]
    [.defnDecl 1 [] 2 3 0 0 1]

/-- Concrete pure `.thmDecl`: `theorem idPropThm : ∀ P : Prop, P → P := fun _ h => h`. -/
@[expose] def gfIdPropThmVal : LkTheoremVal :=
  ⟨⟨lkStrName1 "idPropThm", [],
    .forallE (lkStrName1 "P") (.sort .zero)
      (.forallE (lkStrName1 "h") (.bvar 0) (.bvar 1) .default) .default⟩,
   .lam (lkStrName1 "P") (.sort .zero)
     (.lam (lkStrName1 "h") (.bvar 0) (.bvar 0) .default) .default,
   []⟩

/-- Concrete `LkDecl` wrapper for `gfIdPropThmVal`. -/
@[expose] def gfIdPropThmDecl : LkDecl := .thmDecl gfIdPropThmVal

/-- LKSF v2 byte stream encoding `[gfIdPropThmDecl]`. -/
@[expose] def gfIdPropThmLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "idPropThm", .str 0 "P", .str 0 "h"] [.zero]
    [.sort 0, .bvar 0, .bvar 1, .forallE 3 1 2 0, .forallE 2 0 3 0,
     .lam 3 1 1 0, .lam 2 0 5 0]
    [.thmDecl 1 [] 4 6]

/-- Multi-decl LKSF v2 byte stream encoding `[gfIdPropDecl, gfIdPropThmDecl]`. -/
@[expose] def gfBothLksfBytes : List UInt8 :=
  encLksfStream [.anon, .str 0 "idProp", .str 0 "idPropThm", .str 0 "P", .str 0 "h"] [.zero]
    [.sort 0, .bvar 0, .bvar 1, .forallE 3 0 0 0, .lam 3 0 1 0,
     .forallE 4 1 2 0, .forallE 3 0 5 0, .lam 4 1 1 0, .lam 3 0 7 0]
    [.defnDecl 1 [] 3 4 0 0 1, .thmDecl 2 [] 6 8]

/-- `LkDeclStd3GateOk` acceptance proof for `gfIdPropDecl` from the empty env. -/
theorem gf_idProp_gate_ok :
    LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty gfIdPropDecl :=
  ⟨rfl,
   ⟨ps_ne_str1 "idProp" "Quot" (by decide), ps_ne_str1_str2 "idProp" "Quot" "mk",
    ps_ne_str1_str2 "idProp" "Quot" "lift", ps_ne_str1_str2 "idProp" "Quot" "ind"⟩,
   ⟨ps_ne_str1 "idProp" "Eq" (by decide), ps_ne_str1 "idProp" "Iff" (by decide),
    ps_ne_str1 "idProp" "Nonempty" (by decide), ps_ne_str1 "idProp" "False" (by decide)⟩⟩

/-- `LkDeclStd3GateOk` acceptance proof for `gfIdPropThmDecl` from the empty env. -/
theorem gf_idPropThm_gate_ok :
    LkDeclStd3GateOk LkHeapMap.empty LkDecodeEnvData.empty gfIdPropThmDecl :=
  ⟨⟨ps_ne_str1 "idPropThm" "Quot" (by decide), ps_ne_str1_str2 "idPropThm" "Quot" "mk",
    ps_ne_str1_str2 "idPropThm" "Quot" "lift", ps_ne_str1_str2 "idPropThm" "Quot" "ind"⟩,
   ⟨ps_ne_str1 "idPropThm" "Eq" (by decide), ps_ne_str1 "idPropThm" "Iff" (by decide),
    ps_ne_str1 "idPropThm" "Nonempty" (by decide), ps_ne_str1 "idPropThm" "False" (by decide)⟩⟩

/-- Constructive `SfBytesSoundDeclContainsCastB8 gfBothLksfBytes` witness proving REAL
`HasTypeCastB` CIC typing derivations with `okVal := fun _ => True` for BOTH `idProp` and
`idPropThm` (full `bud'.okConst = True` typing soundness, logical consistency, and containment)! -/
theorem gf_both_sound_constructive :
    SfBytesSoundDeclContainsCastB8 gfBothLksfBytes := by
  have hDec : sfDecodeFilePure gfBothLksfBytes = some [gfIdPropDecl, gfIdPropThmDecl] := by
    t_kernel_rfl
  refine ⟨[gfIdPropDecl, gfIdPropThmDecl], hDec, ?_⟩
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} := trEnvCastB_empty rfl (fun _ _ h => h)
  have hAl0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := envFreshAligned_empty
  have hRef0 : LkEnvDataReflectsLkEnv LkHeapMap.empty LkDecodeEnvData.empty {} :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hPol1 : Std3DeclPolicy Spec.VEnv.empty {} gfIdPropDecl :=
    UnivV2CapstoneSoundStepGates.lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook
      gf_idProp_gate_ok hRef0 (fun _ _ h => by cases h)
  let ty1' : VExpr := .forallE (.sort .zero) (.sort .zero)
  let val1' : VExpr := .lam (.sort .zero) (.bvar 0)
  have htrTy1 : TrExprS Spec.VEnv.empty {} [] .empty gfIdPropVal.toConstantVal.type ty1' :=
    .forallE (.sort rfl) (.sort rfl)
  have htrVal1 : TrExprS Spec.VEnv.empty {} [] .empty gfIdPropVal.value val1' :=
    .lam (.sort rfl) (.bvar rfl)
  let nm1 := lkNameToVName gfIdPropVal.toConstantVal.name
  let env1 := (Spec.VEnv.empty.addConstRaw nm1 ⟨0, ty1'⟩).addDefEq
    ⟨0, .const nm1 (VLevel.params 0), val1', ty1'⟩
  have hVal1Ty : ∀ (us : List Nat), us.length = 0 → True →
      HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun i => us.getD i 0) [] val1' ty1' := fun _ _ _ =>
    .lamDF (u := .succ .zero) (by simp [VLevel.eval])
      (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval])) (.bvar .zero)
  have hStep1 := ad_addDeclCastB_defn8 (budSub := VBudget.empty) (bud := VBudget.empty)
    (env := Spec.VEnv.empty) (oc := fun _ _ _ _ _ _ => False) (nm := nm1) (uv := 0)
    (ty' := ty1') (val' := val1') (okVal := fun _ => True) hTr0.wf_cast.sub_le rfl
    (hPol1.2 ty1' val1') ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩
    ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩ rfl rfl hVal1Ty
  have hwf1 := WFStd3CastB.decl hTr0.wf_cast hStep1; have hle1 := hStep1.le
  let lke1 : LkEnv :=
    { ({} : LkEnv) with constants := [(gfIdPropVal.toConstantVal.name, .defnInfo gfIdPropVal)] }
  have hAdd1 : ({} : LkEnv).addConst (.defnInfo gfIdPropVal) = some lke1 := rfl
  have hTr1 := trEnvCastB_addConst_cic hTr0 hwf1 hle1 hAdd1 List.nodup_nil htrTy1
    (by simp [Spec.VEnv.addDefEq, Spec.VEnv.addConstRaw, LkConstInfo.name,
      LkConstInfo.toConstantVal, gfIdPropVal, nm1])
    (fun dv0 hci _ => by injection hci with hEq; subst hEq; exact ⟨val1', htrVal1, Or.inr rfl⟩)
  have hAl1 : EnvFreshAligned lke1 env1 := envFreshAligned_addDefn hAl0 hAdd1
  have hNe12 : gfIdPropVal.toConstantVal.name ≠ gfIdPropThmVal.toConstantVal.name :=
    ps_ne_str1 "idProp" "idPropThm" (by decide)
  have hFresh2Lk : lke1.find? gfIdPropThmVal.toConstantVal.name = none := by
    simp [lke1, LkEnv.find?, beq_iff_eq, hNe12]
  have hFresh2V := hAl1 _ hFresh2Lk
  have hRef1 : LkEnvDataReflectsLkEnv LkHeapMap.empty LkDecodeEnvData.empty lke1 :=
    fun _ _ ⟨_, hs, _⟩ => nomatch hs
  have hPol2 : Std3DeclPolicy env1 lke1 gfIdPropThmDecl :=
    UnivV2CapstoneSoundStepGates.lkDeclStd3GateOk_to_std3DeclPolicy_noNonHook
      gf_idPropThm_gate_ok hRef1 (fun _ _ h => by cases h)
  let ty2' : VExpr := .forallE (.sort .zero) (.forallE (.bvar 0) (.bvar 1))
  let val2' : VExpr := .lam (.sort .zero) (.lam (.bvar 0) (.bvar 0))
  have htrTy2 : TrExprS env1 lke1 [] .empty gfIdPropThmVal.toConstantVal.type ty2' :=
    .forallE (.sort rfl) (.forallE (.bvar rfl) (.bvar rfl))
  have htrVal2 : TrExprS env1 lke1 [] .empty gfIdPropThmVal.value val2' :=
    .lam (.sort rfl) (.lam (.bvar rfl) (.bvar rfl))
  let nm2 := lkNameToVName gfIdPropThmVal.toConstantVal.name
  let bS1 := budDefn8Sub VBudget.empty nm1 0 ty1' val1' (fun _ => True)
  let b1 := budDefn8 VBudget.empty nm1 0 ty1' val1' (fun _ => True)
  let oc1 := fun I np ni nf nrecs curIdx =>
    False ∨ DeclOneCtorField (.defn nm1 0 ty1' val1') I np ni nf nrecs curIdx
  have hSubLE1 := hwf1.sub_le
  have hStep2 : AddDeclCastB (fun k => k ≤ 8) bS1 b1 env1 oc1 (.thm nm2 0 ty2' val2')
      (budThm8 bS1 nm2 (fun _ => True)) (budThm8 b1 nm2 (fun _ => True))
      (env1.addConstRaw nm2 ⟨0, ty2'⟩) :=
    .thm hFresh2V (hPol2 ty2' val2')
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.one_lt_two⟩⟩⟩
      ⟨⟨trivial, ⟨trivial, trivial⟩⟩, ⟨trivial, ⟨Nat.zero_lt_one, Nat.zero_lt_two⟩⟩⟩ rfl rfl
      (by funext c us; dsimp only [budThm8, bS1, b1]; rw [hSubLE1.1]) hSubLE1.2
      (fun c us hne hok => by dsimp only [budThm8] at hok; rwa [ite_eq_right hne] at hok)
      (fun _ _ h => h) (fun _ _ h => h)
      (fun _ _ _ =>
        .lamDF (u := .succ .zero) (by simp [VLevel.eval])
          (.sortDF trivial trivial (fun _ => rfl) (by simp [VLevel.eval]))
          (.lamDF (u := .zero) (by simp [VLevel.eval]) (.bvar .zero) (.bvar .zero)))
  have hwf2 := WFStd3CastB.decl hwf1 hStep2; have hle2 := hStep2.le
  let lke2 : LkEnv :=
    { lke1 with constants := (gfIdPropThmVal.toConstantVal.name, .thmInfo gfIdPropThmVal) ::
        lke1.constants }
  have hAdd2 : lke1.addConst (.thmInfo gfIdPropThmVal) = some lke2 := by
    simp [LkEnv.addConst, LkEnv.contains, LkConstInfo.name, LkConstInfo.toConstantVal, hFresh2Lk,
      lke2]
  have hTr2 := trEnvCastB_addConst_cic hTr1 hwf2 hle2 hAdd2 List.nodup_nil htrTy2
    (by simp [nm2, Spec.VEnv.addConstRaw, LkConstInfo.name, LkConstInfo.toConstantVal,
      gfIdPropThmVal]) (fun _ hc => by cases hc)
  have hAl2 : EnvFreshAligned lke2 (env1.addConstRaw nm2 ⟨0, ty2'⟩) :=
    envFreshAligned_addConstRaw hAl1 hAdd2
  have hCont1Lk : LkEnvContainsDecl lke2 gfIdPropDecl := by
    intro nm hnm; simp only [gfIdPropDecl, lkDeclDeclaredNames, List.mem_singleton] at hnm
    subst hnm; exact ⟨.defnInfo gfIdPropVal, by simp [lke2, lke1, LkEnv.find?, beq_iff_eq,
      hNe12.symm]⟩
  have hCont2Lk := lkEnvContainsDecl_thm_of_addConst hAdd2
  refine ⟨_, _, _, lke2, _, hwf2, hTr2, hAl2, Spec.VEnv.le_trans hle1 hle2,
    fun hF => wfStd3CastB_consistent_bounded hwf2 hF, fun d hd => ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl
  · exact ⟨hCont1Lk, lkEnvContainsDecl_to_vEnv hTr2 hCont1Lk⟩
  · exact ⟨hCont2Lk, lkEnvContainsDecl_to_vEnv hTr2 hCont2Lk⟩

end

#assert_std3 gfPureExpr
#assert_std3 gfPureNonIndDecl
#assert_std3 lkSfV2SingleFileStd3NoMDataPureNonIndDom
#assert_std3 lkSfV2SingleFileStd3NoMDataPureNonIndDom_props
#assert_std3 gfPureExpr_tr
#assert_std3 gfNi_addDecl_pureNonInd_sound
#assert_std3 gfIdPropVal
#assert_std3 gfIdPropDecl
#assert_std3 gfIdPropLksfBytes
#assert_std3 gfIdPropThmVal
#assert_std3 gfIdPropThmDecl
#assert_std3 gfIdPropThmLksfBytes
#assert_std3 gfBothLksfBytes
#assert_std3 gf_idProp_gate_ok
#assert_std3 gf_idPropThm_gate_ok
#assert_std3 gf_both_sound_constructive

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2GfNonIndClosePureStep
