/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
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
# Universal Arbitrary-File Headroom-7 `CastB7` Step-Soundness Base
(`SingleFile/UnivTc7StepLeafBase`)

Architecture-free (`0` ISA imports `#eval` guard, `framecalc.check true`, `autoImplicit false`,
`0` `maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`) core foundations for
universal arbitrary-file (`∀ bs`) `SfLoopStepSoundCastB7Step` (`MR 94` `LkSfTc7StepLeaf`):

1. **Universal `ExtraInv` & Empty Base Case:**
   - `sfUnivGEnvIndInv`, `sfUnivGEnvIndInv7`, `sfUnivTc7ExtraInv` (`SfMetaInd7GEnvExtraInv` with
     `GEnvIndState boundedHierarchy8`), and unconditional `0`-hyp `sfUnivTc7ExtraInv_empty`,
   - Direct `MR 79 + MR 81 + MR 82 + MR 89 + MR 96` projections
     `sfUnivTc7ExtraInv_to_crMetaBaseWfB` and `sfUnivTc7ExtraInv_to_tcCtxWfMetaB_and_finalMetaPack`.
2. **Universal Standard-Core `SfLoopStepSoundCastB7Step` Primitives:**
   - `sfLoopStepSoundCastB7Step_weaken`, `SfAddDeclStepProviderUnivStd`,
     `SfAddDeclStepProviderUnivExt`, `sfAddDeclStepProviderUnivStd_of_ext`,
     `sfAddDeclStepProviderUniv_dispatch`, and `sfLoopStepSoundCastB7Step_of_univProviders_std`.
3. **Budget, Prelude, & Unconditional `0`-Extra-Hyp `.quotDecl` Preservation:**
   - `budAx7`, `respectsStdHooks_ne_quot`, `std3Ax_ne_quot_and_notIndTy`,
     `natOpsEnvSoundCastB_mono_fresh`, `stdLitPreludeOk_mono_fresh`, and **`sfUnivTc7_step_quot`**
     (`0` extra hypotheses, preserving `AddDeclCastB7.quot`, `SfMetaIndState7`, and `GEnvIndState`).
-/

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase

set_option autoImplicit false
set_option framecalc.check true

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap (c0MheapMallocSpec c0MheapFreeSpec)
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec (LkHeapMap)
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Env.InductiveCicBridge (LkTcCallbackAddrs)
open LeanQbe.T.Examples.LeanKernel.Env.QuotProofs
  (lkQuotVal lkQuotMkVal lkQuotLiftVal lkQuotIndVal)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency (boundedHierarchy8)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCast
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState (SpecMono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
  (lkSfCheckDeclHooksSpec lkSfCheckDeclHooksSpec_mono)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileTopWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen hiding LkHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpExt
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclIndWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVAccelStrictUnfold
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivSingleFileDeclLoop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicBase (NoMultiFieldStruct)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaHStr2Bounds
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStepCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaIndPreserveStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfMetaBBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLoopCastB7Base hiding SfDeclLoopInvCastB7
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcSnapKissatFinalTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivKissat10HookStepModeV
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

/-! ## 0. Compile-Time Zero-ISA-Import Hygiene Guard -/

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
    s.startsWith "Kraken.AArch64" || s.startsWith "Kraken.Arm64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError s!"UnivTc7StepLeafBase must be arch-free, found ISA imports: {arch}"

private theorem sep_mem_of_left_u {P Q : Mem 64 → Prop} {m : Mem 64} {q : BitVec 64}
    (h : (P ⋆ Q) m) (hq : ∀ m1, P m1 → q ∈ m1) : q ∈ m := by
  obtain ⟨m1, m2, rfl, _, h1, _⟩ := sep_iff.mp h
  exact Std.ExtHashMap.mem_union_iff.mpr (Or.inl (hq m1 h1))

private theorem foralls_eq_imp_body_eq :
    ∀ (xs : List VExpr) (body : VExpr),
      (∀ A B, body ≠ .forallE A B) →
      ∀ (ys : List VExpr) (l : VLevel),
        VExpr.foralls xs body = VExpr.foralls ys (.sort l) →
        ∃ (zs : List VExpr), body = VExpr.foralls zs (.sort l) := by
  intro xs body hnb
  induction xs with
  | nil => intro ys l h; exact ⟨ys, h⟩
  | cons x xs ih =>
    intro ys l h
    cases ys with
    | nil => cases h
    | cons y ys =>
      simp only [VExpr.foralls] at h
      injection h with _ htl
      exact ih ys l htl

private theorem foralls_ne_sort_of_ne_forallE_sort (body : VExpr)
    (hns : ∀ l, body ≠ .sort l) (hnf : ∀ A B, body ≠ .forallE A B)
    (zs : List VExpr) (l : VLevel) : body ≠ VExpr.foralls zs (.sort l) := by
  cases zs with
  | nil => exact hns l
  | cons z zs => exact hnf z (VExpr.foralls zs (.sort l))

private theorem foralls_body_ne_indTypeExpr (xs : List VExpr) (body : VExpr)
    (hns : ∀ l, body ≠ .sort l) (hnf : ∀ A B, body ≠ .forallE A B)
    (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length) :
    VExpr.foralls xs body ≠ decl.indTypeExpr (decl.types[d]'hd) := by
  intro heq
  unfold VInductDecl.indTypeExpr at heq
  obtain ⟨zs, hbz⟩ := foralls_eq_imp_body_eq xs body hnf _ _ heq
  exact foralls_ne_sort_of_ne_forallE_sort body hns hnf zs _ hbz

private theorem lkNatName_fst_eq_nat {fnm : LkName}
    (h : (∃ op, LkNatBinOpMatch op fnm) ∨ fnm = lkStrName2 "Nat" "pow" ∨
      fnm = lkStrName2 "Nat" "shiftLeft" ∨ ∃ op, LkNatPredMatch op fnm) :
    ∃ s : String, lkNameToVName fnm = VName.mkStr2 "Nat" s := by
  rcases h with ⟨op, hm⟩ | rfl | rfl | ⟨op, hm⟩
  · unfold LkNatBinOpMatch at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨_, lkNameToVName_lkStrName2 _ _⟩
  · exact ⟨"pow", lkNameToVName_lkStrName2 "Nat" "pow"⟩
  · exact ⟨"shiftLeft", lkNameToVName_lkStrName2 "Nat" "shiftLeft"⟩
  · unfold LkNatPredMatch at hm
    rcases hm with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact ⟨_, lkNameToVName_lkStrName2 _ _⟩

public section

/-! ## 1. Universal `ExtraInv := SfMetaInd7GEnvExtraInv sfUnivGEnvIndInv` & Empty Base Case -/

/-- Universal Wave-E6 `GEnvIndState`-backed `GEnvInv` predicate (`MR 79 + MR 81 + MR 96`):
packages `GEnvIndState boundedHierarchy8 bud env` in `UnivLoopCastB7Base`'s argument order. -/
@[expose] def sfUnivGEnvIndInv
    (_budSub bud : VBudget) (_oc : VName → Nat → Nat → Nat → Nat → Nat → Prop)
    (_lkenv : LkEnv) (env : Spec.VEnv) : Prop :=
  GEnvIndState boundedHierarchy8 bud env

/-- Swapped-argument sibling of `sfUnivGEnvIndInv` matching `UnivAddIndLoop7Base` / `Top`'s
`GEnvInv budSub bud env oc lkenv` argument order (definitionally equal to `sfUnivGEnvIndInv`). -/
@[expose] def sfUnivGEnvIndInv7
    (_budSub bud : VBudget) (env : Spec.VEnv)
    (_oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (_lkenv : LkEnv) : Prop :=
  GEnvIndState boundedHierarchy8 bud env

/-- Combined universal Wave-E6 `ExtraInv := SfMetaInd7GEnvExtraInv sfUnivGEnvIndInv`:
threads BOTH `∃ Msem, SfMetaIndState7 budSub bud env oc lkenv Msem` AND
`GEnvIndState boundedHierarchy8 bud env` across every checked declaration step. -/
abbrev sfUnivTc7ExtraInv :
    VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
    LkEnv → Spec.VEnv → Prop :=
  SfMetaInd7GEnvExtraInv sfUnivGEnvIndInv

/-- Unconditional `0`-hypothesis empty-environment base case for `sfUnivTc7ExtraInv`
(directly discharges `LkSfTc7StepLeaf.hExtra0`!). -/
theorem sfUnivTc7ExtraInv_empty :
    sfUnivTc7ExtraInv VBudget.empty VBudget.empty (fun _ _ _ _ _ _ => False) {} Spec.VEnv.empty :=
  sfMetaInd7GEnvExtraInv_empty (gEnvIndState_empty boundedHierarchy8 VBudget.empty)

/-- Unconditional `MR 79 + MR 69 + MR 96` projection: any `sfUnivTc7ExtraInv` state yields
`CrMetaBaseWfB InBound8 bud env v` for every positive level valuation `v`. -/
theorem sfUnivTc7ExtraInv_to_crMetaBaseWfB
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv}
    (hEx : sfUnivTc7ExtraInv budSub bud oc lkenv env)
    {v : Nat → Nat} (hvPos : ∀ i, 1 ≤ v i) :
    CrMetaBaseWfB InBound8 bud env v :=
  gEnvIndState_to_crMetaBaseWfB hEx.2 hvPos

/-- Unconditional `MR 79 + MR 81 + MR 82 + MR 89 + MR 96` projection from `sfUnivTc7ExtraInv`
into `CrMetaBaseWfB`, `SfCtxWfTcMetaBundleB`, and `SfTcFinalMetaPack`. -/
theorem sfUnivTc7ExtraInv_to_tcCtxWfMetaB_and_finalMetaPack
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {v : Nat → Nat} {okV : List LkName → Prop} {okVal : List Nat → Prop}
    {ro : RoState} {Ψ : CodeSpecEnv} {Γcb : Env}
    {rt pool st envPtr opsPtr : BitVec 64} {addrs : LkTcCallbackAddrs}
    {H0 : LkHeapMap} {Roots : BitVec 64 → Prop} {ExtFrame KeepMeta : Mem 64 → Prop}
    {lpsDecl : List LkName} {pinOn : Bool}
    {cfg : SfUnifiedTcCfg InBound8 bud env (fun _ _ _ _ _ _ => False) lkenv v okV}
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs))
    (hEx : sfUnivTc7ExtraInv budSub bud (fun _ _ _ _ _ _ => False) lkenv env)
    (hvPos : ∀ i, 1 ≤ v i)
    (hnm : NoMultiFieldStruct lkenv) (hNZI : NoZeroIndexOneCtor lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hModeV : SfStrictModeVAllClosedBundle ro cfg Ψ)
    (hCb : SfCtxWfCbBridgeH InBound8 bud env (fun _ _ _ _ _ _ => False) okVal ro Ψ Γcb rt pool st
      envPtr opsPtr addrs H0 Roots ExtFrame KeepMeta lkenv lpsDecl pinOn) :
    CrMetaBaseWfB InBound8 bud env v ∧
    SfCtxWfTcMetaBundleB InBound8 bud env lkenv v ∧
    SfTcFinalMetaPack (okVal := okVal) (ro := ro) (Ψ := Ψ) (rt := rt) (envPtr := envPtr)
      (opsPtr := opsPtr) (addrs := addrs) (H0 := H0) (Roots := Roots) (ExtFrame := ExtFrame)
      (KeepMeta := KeepMeta) (lpsDecl := lpsDecl) (pinOn := pinOn) cfg := by
  obtain ⟨⟨Msem, hS7⟩, hG⟩ := hEx
  exact gEnvIndState_to_tcCtxWfMetaB_and_finalMetaPack hΨM hG hS7 hvPos hnm hNZI hnoEta hModeV hCb

/-- Projects `SfDeclLoopInvExt sfUnivTc7ExtraInv` into `UnivAddIndLoop7Base.SfDeclLoopInvCastB7
sfUnivGEnvIndInv7`. -/
theorem sfDeclLoopInvExt_univ_to_castB7
    {rt envPtr : BitVec 64} {budSub bud : VBudget}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv : LkEnv} {env : Spec.VEnv} {H : LkHeapMap} {m : Mem 64}
    (h : SfDeclLoopInvExt sfUnivTc7ExtraInv rt envPtr budSub bud oc lkenv env H m) :
    UnivAddIndLoop7Base.SfDeclLoopInvCastB7 sfUnivGEnvIndInv7 rt envPtr budSub bud oc lkenv env H
      m :=
  ⟨h.1, ⟨h.2.1.wf7, h.2.1.consts_tr, h.2.1.quot_tr, h.2.1.defns_tr⟩,
   h.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩

/-! ## 2. Universal Standard-Core `SfLoopStepSoundCastB7Step` Primitives -/

/-- Spec-implication weakening for `UnivLoopCastB7Base.SfLoopStepSoundCastB7Step`
(contravariant in `S_declIn`, covariant in `S_declOut`). -/
theorem sfLoopStepSoundCastB7Step_weaken
    {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {KeepFrame KeepMeta : Mem 64 → Prop}
    {S_declIn S_declOut S_declIn' S_declOut' : Spec [i64, i64, i64, i64, i32, i64] [i32]}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hIn : ∀ xs m Q, S_declIn' xs m Q (fun _ _ _ _ => False) →
      S_declIn xs m Q (fun _ _ _ _ => False))
    (hOut : ∀ xs m Q, S_declOut xs m Q (fun _ _ _ _ => False) →
      S_declOut' xs m Q (fun _ _ _ _ => False))
    (hStep : UnivLoopCastB7Base.SfLoopStepSoundCastB7Step CanonAxOk ExtraInv StInitMem KeepFrame
      KeepMeta S_declIn S_declOut rt pool st envPtr declsPtr hooks) :
    UnivLoopCastB7Base.SfLoopStepSoundCastB7Step CanonAxOk ExtraInv StInitMem KeepFrame KeepMeta
      S_declIn' S_declOut' rt pool st envPtr declsPtr hooks :=
  fun idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPol hLive hKm hm hPre =>
    hOut _ _ _ (hStep idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPol hLive hKm
      hm (hIn _ _ _ hPre))

/-- Index-free universal standard-core (`lkConcreteHeapDen rt`) headroom-7 step provider. -/
abbrev SfAddDeclStepProviderUnivStd
    (ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) (decl : LkDecl) : Prop :=
  SfAddDeclStepProviderPrefixStd (fun _ => ExtraInv) Γext Ψ ro rt pool envPtr StInitMem
    ScratchPad ScratchOwn 0 decl

/-- Index-free universal freeing-safe (`lkConcreteHeapDenExt rt`) headroom-7 step provider. -/
abbrev SfAddDeclStepProviderUnivExt
    (ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop)
    (Γext : Env) (Ψ : RoState → CodeSpecEnv) (ro : RoState) (rt pool envPtr : BitVec 64)
    (StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop)
    (ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop) (decl : LkDecl) : Prop :=
  SfAddDeclStepProviderPrefixExt (fun _ => ExtraInv) Γext Ψ ro rt pool envPtr StInitMem
    ScratchPad ScratchOwn 0 decl

/-- Lifts any freeing-safe `SfAddDeclStepProviderUnivExt` into standard-core
`SfAddDeclStepProviderUnivStd` given separated `del_stack` ownership `hDelSep`. -/
theorem sfAddDeclStepProviderUnivStd_of_ext
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop} {decl : LkDecl}
    (hExt : SfAddDeclStepProviderUnivExt ExtraInv Γext Ψ ro rt pool envPtr StInitMem ScratchPad
      ScratchOwn decl)
    (hDelSep : ∀ (H0 : LkHeapMap) (P : Mem 64 → Prop) (m3 : Mem 64),
      (LkLiveHeapInvCore rt H0 ⋆ P) m3 → ∃ F0', (LkLiveHeapExtCore rt H0 ⋆ P ⋆ F0') m3) :
    SfAddDeclStepProviderUnivStd ExtraInv Γext Ψ ro rt pool envPtr StInitMem ScratchPad
      ScratchOwn decl :=
  sfAddDeclStepProviderPrefixStd_of_ext hExt hDelSep

/-- Universal `.inductDecl` vs non-inductive (`axiom`/`defn`/`thm`/`opaque`/`quot`) dispatcher
for any `SfSupportedDecl d`. -/
theorem sfAddDeclStepProviderUniv_dispatch
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState} {rt pool envPtr : BitVec 64}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {ScratchPad ScratchOwn : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hInd : ∀ lpsI np tys isU,
      SfAddDeclStepProviderUnivStd ExtraInv Γext Ψ ro rt pool envPtr StInitMem ScratchPad
        ScratchOwn (.inductDecl lpsI np tys isU))
    (hNonInd : ∀ d, SfSupportedDecl d → (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) →
      SfAddDeclStepProviderUnivStd ExtraInv Γext Ψ ro rt pool envPtr StInitMem ScratchPad
        ScratchOwn d)
    {d : LkDecl} (hSup : SfSupportedDecl d) :
    SfAddDeclStepProviderUnivStd ExtraInv Γext Ψ ro rt pool envPtr StInitMem ScratchPad
      ScratchOwn d := by
  cases d with
  | inductDecl lpsI np tys isU => exact hInd lpsI np tys isU
  | axDecl _ => exact hNonInd _ hSup (fun _ _ _ _ h => by cases h)
  | defnDecl _ => exact hNonInd _ hSup (fun _ _ _ _ h => by cases h)
  | thmDecl _ => exact hNonInd _ hSup (fun _ _ _ _ h => by cases h)
  | opaqueDecl _ => exact hNonInd _ hSup (fun _ _ _ _ h => by cases h)
  | quotDecl => exact hNonInd _ hSup (fun _ _ _ _ h => by cases h)
  | mutualDefnDecl _ => exact False.elim hSup

/-- **Universal Standard-Core Hook-Step Transformer
(`sfLoopStepSoundCastB7Step_of_univProviders_std`):**
lifts any universal `(.inductDecl / non-inductive)` `SfAddDeclStepProviderUnivStd` pair directly
into `UnivLoopCastB7Base.SfLoopStepSoundCastB7Step` (matching `MR 94` `LkSfTc7StepLeaf.hStep`!). -/
theorem sfLoopStepSoundCastB7Step_of_univProviders_std
    {CanonAxOk : LkAxiomVal → Prop}
    {ExtraInv : VBudget → VBudget → (VName → Nat → Nat → Nat → Nat → Nat → Prop) →
      LkEnv → Spec.VEnv → Prop}
    {Γext : Env} {Ψ : RoState → CodeSpecEnv} {ro : RoState}
    {StInitMem : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop}
    (hStHdr : ∀ {stRaw rt pool envPtr : BitVec 64} {m : Mem 64},
      StInitMem stRaw rt pool envPtr m →
      ∃ R, (cell64 stRaw rt ⋆ cell64 (stRaw + 8#64) pool ⋆ cell64 (stRaw + 16#64) envPtr ⋆ R) m)
    {KeepFrame : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)}
    {rt pool st envPtr declsPtr hooks : BitVec 64}
    (hKeptSt : ∀ bp ∈ kept, bp.2 = st ∨ ∀ mK, KeepFrame mK → bp.2 ∈ mK)
    (hInd : ∀ lpsI np tys isU,
      SfAddDeclStepProviderUnivStd ExtraInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
        (sfScratchOwn rt) (.inductDecl lpsI np tys isU))
    (hNonInd : ∀ d, SfSupportedDecl d → (∀ lps np tys isU, d ≠ .inductDecl lps np tys isU) →
      SfAddDeclStepProviderUnivStd ExtraInv Γext Ψ ro rt pool envPtr StInitMem sfScratchPad
        (sfScratchOwn rt) d) :
    UnivLoopCastB7Base.SfLoopStepSoundCastB7Step CanonAxOk ExtraInv StInitMem KeepFrame
      (SfScratchOwned (sfScratchOwn rt) kept)
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullEntrySpec Γext Ψ ro))
      (lkSfCheckDeclHooksSpec ro c0MheapMallocSpec c0MheapFreeSpec
        (lkAddDeclFullBodySpec Γext Ψ ro))
      rt pool st envPtr declsPtr hooks := by
  intro idx p ps d ds budSub bud oc lkenv env H F_used m Q hInv hSup hPol hLive hOwn hMem hPre
  have hStep := lkSfCheckDeclHooksSpec_prefixGuided_sound_std (PrefixInv := fun _ => ExtraInv)
    (idx := 0) hStHdr
    (RoFrame := SfDeclsArrayMem declsPtr idx (p :: ps) ⋆ KeepFrame) (F0 := F_used)
    (Roots := fun q => q ∈ p :: ps)
    (fun bp hbp => by
      rcases hKeptSt bp hbp with hSt | hK
      · exact Or.inl hSt
      · exact Or.inr fun mR hR => sep_mem_of_left_u (by fperm hR :
          (KeepFrame ⋆ SfDeclsArrayMem declsPtr idx (p :: ps)) mR) hK)
    hInv hSup (sfDeclPolicyOn_to_phase1 hPol) (sfDeclsLiveIn_head hLive) List.mem_cons_self
    hOwn (by fperm hMem) (sfAddDeclStepProviderUniv_dispatch hInd hNonInd hSup) hPre
  refine lkSfCheckDeclHooksSpec_mono c0MheapMallocSpec_mono_d2 c0MheapFreeSpec_mono_d2
    (lkAddDeclFullBodySpec_mono Γext Ψ ro) _ _ _ _ _ _ hStep
    fun ⟨rc, ⟨⟩⟩ m' ⟨hq, hok⟩ => ⟨hq, fun hrc => ?_⟩
  obtain ⟨budSub', bud', oc', lkenv', env', H', F', hInv', hMem', hOwn', hLe, hEnvLe, hOut⟩ :=
    hok hrc
  have hArr : (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
      StInitMem st rt pool envPtr ⋆ SfDeclsArrayMem declsPtr (idx + 1) ps ⋆ KeepFrame ⋆
      (cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F')) m' := by
    have t1 : (SfDeclsArrayMem declsPtr idx (p :: ps) ⋆
        (SfLiveEnvCore (lkConcreteHeapDen rt) H' envPtr lkenv' ⋆
          StInitMem st rt pool envPtr ⋆ KeepFrame ⋆ F')) m' := by fperm hMem'
    have t2 := sep_mono
      (P' := cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆
        SfDeclsArrayMem declsPtr (idx + 1) ps)
      (fun _ hA => sfDeclsArrayMem_cons_split hA) t1
    fperm t2
  exact ⟨budSub', bud', oc', lkenv', env', H',
    cell64 (declsPtr + BitVec.ofNat 64 (idx * 8)) p ⋆ F',
    hInv', hOwn', hEnvLe, hOut.1, sfDeclsLiveIn_tail_mono_on hLive hLe, hArr⟩

/-! ## 3. Budget, Prelude, & Unconditional `0`-Extra-Hyp `.quotDecl` Preservation -/

/-- Headroom-7 budget extension for a canonical `std3` axiom (`propext`, `Quot.sound`, or
`Classical.choice`), admitting all level tuples whose coordinates satisfy `InBound7`. -/
@[expose] def budAx7 (bud : VBudget) (nm : VName) : VBudget :=
  budAddConst bud nm (fun us => ∀ u ∈ us, InBound7 u)

/-- Unconditional `nm ≠ vNameQuot` proof for any `defn`, `thm`, or `opaque` respecting
`RespectsStdHooks`. -/
theorem respectsStdHooks_ne_quot {d : VDecl} {nm : VName}
    (hHooks : RespectsStdHooks d) (hMem : nm ∈ declDeclaredNames d) (hNe : d ≠ .quot) :
    nm ≠ vNameQuot := by
  intro heq; subst heq; exact hNe (hHooks.2.2.2.1 hMem)

/-- Unconditional `ty ≠ decl.indTypeExpr ...` and `nm ≠ vNameQuot` proof for all 3 canonical
`std3` axioms (`propext`, `Quot.sound`, `Classical.choice`). -/
theorem std3Ax_ne_quot_and_notIndTy {nm : VName} {uv : Nat} {ty : VExpr}
    (hSafe : VDecl.IsStd3Safe (.ax nm uv ty)) :
    nm ≠ vNameQuot ∧
    (∀ (decl : VInductDecl) (d : Nat) (hd : d < decl.types.length),
      (decl.types[d]'hd).name = nm → ty ≠ decl.indTypeExpr (decl.types[d]'hd)) := by
  simp only [VDecl.IsStd3Safe] at hSafe
  rcases hSafe with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩
  · refine ⟨VName.mkStr1_ne_of_ne (by decide), fun decl d hd _ => ?_⟩
    have hEq : vPropextType =
        VExpr.foralls [.sort .zero, .sort .zero,
          VExpr.apps (.const vNameIff []) [.bvar 1, .bvar 0]]
          (VExpr.apps (.const vNameEq [.succ .zero]) [.sort .zero, .bvar 2, .bvar 1]) := rfl
    rw [hEq]
    exact foralls_body_ne_indTypeExpr _ _
      (fun _ h => by cases h) (fun _ _ h => by cases h) decl d hd
  · refine ⟨VName.mkStr2_ne_mkStr1 "Quot" "sound" "Quot", fun decl d hd _ => ?_⟩
    have hEq : vQuotSoundType =
        VExpr.foralls [.sort (.param 0), vQuotRelTy, .bvar 1, .bvar 2,
          VExpr.apps (.bvar 2) [.bvar 1, .bvar 0]]
          (VExpr.apps (.const vNameEq [.max (.succ .zero) (.param 0)])
            [VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3],
             VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 2],
             VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 1]]) := rfl
    rw [hEq]
    exact foralls_body_ne_indTypeExpr _ _
      (fun _ h => by cases h) (fun _ _ h => by cases h) decl d hd
  · refine ⟨VName.mkStr2_ne_mkStr1 "Classical" "choice" "Quot", fun decl d hd _ => ?_⟩
    have hEq : vClassicalChoiceType =
        VExpr.foralls [.sort (.param 0), .app (.const vNameNonempty [.param 0]) (.bvar 0)]
          (.bvar 1) := rfl
    rw [hEq]
    exact foralls_body_ne_indTypeExpr _ _
      (fun _ h => by cases h) (fun _ _ h => by cases h) decl d hd

/-- Disjointness helper: any `VName` distinct from every `Nat.<op>` name is distinct from every
recognized `Nat` binary-op and predicate kernel hook name. -/
theorem vName_ne_natStr2_of_ne (c : VName)
    (h : ∀ s : String, c ≠ VName.mkStr2 "Nat" s)
    {fnm : LkName}
    (hNat : (∃ op, LkNatBinOpMatch op fnm) ∨ fnm = lkStrName2 "Nat" "pow" ∨
      fnm = lkStrName2 "Nat" "shiftLeft" ∨ ∃ op, LkNatPredMatch op fnm) :
    lkNameToVName fnm ≠ c := by
  obtain ⟨s, hs⟩ := lkNatName_fst_eq_nat hNat
  rw [hs]; exact Ne.symm (h s)

/-- Monotonicity of `NatOpsEnvSoundCastB` across any environment/budget extension that adds no new
`Nat.*` constant name and preserves existing `okConst`/`okDefEq`. -/
theorem natOpsEnvSoundCastB_mono_fresh
    {InBound : Nat → Prop} {bud bud' : VBudget} {env env' : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hNat : NatOpsEnvSoundCastB InBound bud env oc)
    (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us)
    (hNoNewNat : ∀ fnm : LkName,
      ((∃ op, LkNatBinOpMatch op fnm) ∨ fnm = lkStrName2 "Nat" "pow" ∨
       fnm = lkStrName2 "Nat" "shiftLeft" ∨ ∃ op, LkNatPredMatch op fnm) →
      env'.constants (lkNameToVName fnm) ≠ none →
      env.constants (lkNameToVName fnm) ≠ none ∧
      (bud'.okConst (lkNameToVName fnm) [] → bud.okConst (lkNameToVName fnm) [])) :
    NatOpsEnvSoundCastB InBound bud' env' oc where
  nat_binop_closed0 := fun {op fnm} a b hMatch hne' hok' => by
    have hSpec : (∃ op, LkNatBinOpMatch op fnm) ∨ fnm = lkStrName2 "Nat" "pow" ∨
        fnm = lkStrName2 "Nat" "shiftLeft" ∨ ∃ op, LkNatPredMatch op fnm := by
      rcases hMatch with h1 | ⟨_, h2⟩ | ⟨_, h3⟩
      · exact Or.inl ⟨op, h1⟩
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (Or.inl h3))
    obtain ⟨hne, hokB⟩ := hNoNewNat fnm hSpec hne'
    exact isDefEqCastB_mono_env hle hOldC hOldD (fun h => h)
      (hNat.nat_binop_closed0 a b hMatch hne (hokB hok'))
  nat_pred_closed0 := fun {op fnm} a b hMatch hne' hok' => by
    obtain ⟨hne, hokB⟩ := hNoNewNat fnm (Or.inr (Or.inr (Or.inr ⟨op, hMatch⟩))) hne'
    exact isDefEqCastB_mono_env hle hOldC hOldD (fun h => h)
      (hNat.nat_pred_closed0 a b hMatch hne (hokB hok'))

/-- Monotonicity of `StdLitPreludeOk` across any environment/budget extension whose new constants
are disjoint from the standard literal prelude names (`Nat`, `Nat.zero`, `Nat.succ`, `String`,
`Bool.true`). -/
theorem stdLitPreludeOk_mono_fresh
    {bud bud' : VBudget} {env env' : Spec.VEnv}
    (hLit : StdLitPreludeOk bud env) (hle : env.LE env')
    (hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us)
    (hSamePre : ∀ c ∈ [vNameNat, vNameNatZero, vNameNatSucc, vNameString, vNameBoolTrue],
      env'.constants c = env.constants c) :
    StdLitPreludeOk bud' env' := by
  have hNat : StdNatPreludeOk bud' env' := by
    intro hne'
    have hne : env.constants vNameNat ≠ none ∨ env.constants vNameNatZero ≠ none ∨
        env.constants vNameNatSucc ≠ none := by
      rw [hSamePre vNameNat (by simp), hSamePre vNameNatZero (by simp),
        hSamePre vNameNatSucc (by simp)] at hne'
      exact hne'
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hLit.1 hne
    exact ⟨hle.1 _ _ h1, hOldC _ _ (by simp [h1]) h2,
           hle.1 _ _ h3, hOldC _ _ (by simp [h3]) h4,
           hle.1 _ _ h5, hOldC _ _ (by simp [h5]) h6⟩
  have hStr : StdStringPreludeOk bud' env' := by
    intro hne'
    have hne : env.constants vNameString ≠ none := by
      rwa [hSamePre vNameString (by simp)] at hne'
    obtain ⟨_, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩ := hLit.2.1 hne
    have h2' : env'.constants vNameNat ≠ none := by
      cases hc : env.constants vNameNat with
      | none => exact absurd hc h2
      | some ci => rw [hle.1 _ _ hc]; simp
    exact ⟨hNat, h2', hle.1 _ _ h3, hOldC _ _ (by simp [h3]) h4,
           hle.1 _ _ h5, hOldC _ _ (by simp [h5]) h6,
           hle.1 _ _ h7, hOldC _ _ (by simp [h7]) h8,
           hle.1 _ _ h9, hOldC _ _ (by simp [h9]) h10,
           hle.1 _ _ h11, hOldC _ _ (by simp [h11]) h12,
           hle.1 _ _ h13, hOldC _ _ (by simp [h13]) h14,
           hle.1 _ _ h15, hOldC _ _ (by simp [h15]) h16⟩
  have hBool : ∀ ci, env'.constants vNameBoolTrue = some ci → ci.uvars = 0 := by
    intro ci hci; rw [hSamePre vNameBoolTrue (by simp)] at hci; exact hLit.2.2 ci hci
  exact ⟨hNat, hStr, hBool⟩

/-- **Unconditional `0`-Extra-Hyp `.quotDecl` Preservation (`sfUnivTc7_step_quot`):**
advances BOTH `SfMetaIndState7` AND `GEnvIndState boundedHierarchy8` AND
`UnivLoopCastB7Base.DeclAddOutcomeCastB7` for ANY environment on `.quotDecl` (`quotInit = false`)
at headroom-7 `budQuotBound (fun u => InBound7 u ∧ bud.okConst vNameEq [u])`! -/
theorem sfUnivTc7_step_quot
    {budSub bud : VBudget} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    {lkenv lkenv' : LkEnv} {env : Spec.VEnv}
    {Msem : VName → List Nat → boundedHierarchy8.Val}
    (hS7 : SfMetaIndState7 budSub bud env oc lkenv Msem)
    (hG : GEnvIndState boundedHierarchy8 bud env)
    (hal : EnvFreshAligned lkenv env)
    (hp : QuotPrecond env) (hqi : lkenv.quotInit = false)
    (hLkEq : lkenv' = LkEnv.mk
      ((lkStrName2 "Quot" "ind", .quotInfo lkQuotIndVal) ::
       (lkStrName2 "Quot" "lift", .quotInfo lkQuotLiftVal) ::
       (lkStrName2 "Quot" "mk", .quotInfo lkQuotMkVal) ::
       (lkStrName1 "Quot", .quotInfo lkQuotVal) :: lkenv.constants)
      true lkenv.trustLevel)
    (hLkFresh : lkenv.find? (lkStrName1 "Quot") = none ∧
      lkenv.find? (lkStrName2 "Quot" "mk") = none ∧
      lkenv.find? (lkStrName2 "Quot" "lift") = none ∧
      lkenv.find? (lkStrName2 "Quot" "ind") = none)
    (hAddQ : AddQuot lkenv env lkenv' env.addQuot) :
    let P : Nat → Prop := fun u => InBound7 u ∧ bud.okConst vNameEq [u]
    let budSub' := budQuotBound P budSub
    let bud' := budQuotBound P bud
    UnivLoopCastB7Base.DeclAddOutcomeCastB7 budSub bud lkenv env oc .quotDecl
      budSub' bud' lkenv' env.addQuot oc ∧
    sfUnivTc7ExtraInv budSub' bud' oc lkenv' env.addQuot := by
  intro P budSub' bud'
  have hle : env.LE env.addQuot := Spec.VEnv.le_addQuot hp
  have hOldC : ∀ c us, env.constants c ≠ none → bud.okConst c us → bud'.okConst c us := by
    intro c us hne hok
    have h1 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
      rcases hx with rfl | rfl | rfl
      · exact hne hp.2.2.1
      · exact hne hp.2.2.2.1
      · exact hne hp.2.2.2.2.2
    have h2 : c ≠ vNameQuotLift := fun hx => hne (hx ▸ hp.2.2.2.2.1)
    dsimp only [bud', budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  have hNoDfL : ¬ env.defeqs vQuotLiftDefEq := fun hd => by
    have hu := (hG.uses_only.2 _ hd).1
    simp [vQuotLiftDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst,
      hp.2.2.2.1, hp.2.2.2.2.1] at hu
  have hNoDfI : ¬ env.defeqs vQuotIndDefEq := fun hd => by
    have hu := (hG.uses_only.2 _ hd).1
    simp [vQuotIndDefEq, VExpr.lams, VExpr.apps, VExpr.hasConst,
      hp.2.2.2.1, hp.2.2.2.2.2] at hu
  have hOldD : ∀ df us, env.defeqs df → bud.okDefEq df us → bud'.okDefEq df us := by
    intro df us hd hok
    have h1 : df ≠ vQuotIndDefEq := fun hx => hNoDfI (hx ▸ hd)
    have h2 : df ≠ vQuotLiftDefEq := fun hx => hNoDfL (hx ▸ hd)
    dsimp only [bud', budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]; exact hok
  have hNatOps' : NatOpsEnvSoundCastB InBound8 bud' env.addQuot oc := by
    refine natOpsEnvSoundCastB_mono_fresh hS7.hNatOps hle hOldC hOldD fun fnm hMatch hne' => ?_
    have hneQ := vName_ne_natStr2_of_ne vNameQuot (fun s => VName.mkStr1_ne_mkStr2 "Quot" "Nat" s)
      hMatch
    have hneMk := vName_ne_natStr2_of_ne vNameQuotMk
      (fun _ => VName.mkStr2_ne_of_fst_ne (by decide)) hMatch
    have hneL := vName_ne_natStr2_of_ne vNameQuotLift
      (fun _ => VName.mkStr2_ne_of_fst_ne (by decide)) hMatch
    have hneI := vName_ne_natStr2_of_ne vNameQuotInd
      (fun _ => VName.mkStr2_ne_of_fst_ne (by decide)) hMatch
    have hEqC : env.addQuot.constants (lkNameToVName fnm) = env.constants (lkNameToVName fnm) := by
      simp [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
        hneQ, hneMk, hneL, hneI]
    refine ⟨hEqC ▸ hne', fun hok' => ?_⟩
    dsimp only [bud', budQuotBound] at hok'
    have h1 : ¬ (lkNameToVName fnm = vNameQuot ∨ lkNameToVName fnm = vNameQuotMk ∨
        lkNameToVName fnm = vNameQuotInd) := fun hx => by
      rcases hx with hx | hx | hx; exact hneQ hx; exact hneMk hx; exact hneI hx
    rw [ite_eq_right h1, ite_eq_right hneL] at hok'; exact hok'
  have hLit' : StdLitPreludeOk bud' env.addQuot := by
    refine stdLitPreludeOk_mono_fresh hS7.hLit hle hOldC fun c hc => ?_
    have hNe4 : c ≠ vNameQuot ∧ c ≠ vNameQuotMk ∧ c ≠ vNameQuotLift ∧ c ≠ vNameQuotInd := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      rcases hc with rfl | rfl | rfl | rfl | rfl
      · exact ⟨VName.mkStr1_ne_of_ne (by decide), VName.mkStr1_ne_mkStr2 _ _ _,
          VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _⟩
      · exact ⟨VName.mkStr2_ne_mkStr1 _ _ _, VName.mkStr2_ne_of_fst_ne (by decide),
          VName.mkStr2_ne_of_fst_ne (by decide), VName.mkStr2_ne_of_fst_ne (by decide)⟩
      · exact ⟨VName.mkStr2_ne_mkStr1 _ _ _, VName.mkStr2_ne_of_fst_ne (by decide),
          VName.mkStr2_ne_of_fst_ne (by decide), VName.mkStr2_ne_of_fst_ne (by decide)⟩
      · exact ⟨VName.mkStr1_ne_of_ne (by decide), VName.mkStr1_ne_mkStr2 _ _ _,
          VName.mkStr1_ne_mkStr2 _ _ _, VName.mkStr1_ne_mkStr2 _ _ _⟩
      · exact ⟨VName.mkStr2_ne_mkStr1 _ _ _, VName.mkStr2_ne_of_fst_ne (by decide),
          VName.mkStr2_ne_of_fst_ne (by decide), VName.mkStr2_ne_of_fst_ne (by decide)⟩
    have ⟨h1, h2, h3, h4⟩ := hNe4
    simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList,
      Spec.VEnv.addConstRaw, h1, h2, h3, h4, ↓reduceIte]
  obtain ⟨Msem', hS7'⟩ := sfMetaIndState7_step_quot hS7 hp hqi hLkEq hLkFresh (fun _ h => h)
    hNatOps' hLit'
  have hEqNeQ : vNameEq ≠ vNameQuot := VName.mkStr1_ne_of_ne (by decide)
  have hEqNeMk : vNameEq ≠ vNameQuotMk := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "mk"
  have hEqNeL : vNameEq ≠ vNameQuotLift := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "lift"
  have hEqNeI : vNameEq ≠ vNameQuotInd := VName.mkStr1_ne_mkStr2 "Eq" "Quot" "ind"
  obtain ⟨_, hneQL, _, hneML, _, hneLI⟩ := quotNames_ne
  have hNotL : ¬ (vNameQuotLift = vNameQuot ∨ vNameQuotLift = vNameQuotMk ∨
      vNameQuotLift = vNameQuotInd) := fun hx => by
    rcases hx with hx | hx | hx; exact hneQL hx.symm; exact hneML hx.symm; exact hneLI hx
  have hNotEq : ¬ (vNameEq = vNameQuot ∨ vNameEq = vNameQuotMk ∨ vNameEq = vNameQuotInd) :=
    fun hx => by rcases hx with hx | hx | hx; exact hEqNeQ hx; exact hEqNeMk hx; exact hEqNeI hx
  have hneDf : vQuotLiftDefEq ≠ vQuotIndDefEq := fun hx => by injection hx with hu; cases hu
  have hExtract1 : ∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
      bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] → P u := by
    intro u hor; dsimp only [bud', budQuotBound] at hor
    rcases hor with h | h | h | h
    · simp only [true_or, ↓reduceIte] at h
      obtain ⟨u', heq, hp'⟩ := h; injection heq with heq; subst heq; exact hp'
    · simp only [true_or, or_true, ↓reduceIte] at h
      obtain ⟨u', heq, hp'⟩ := h; injection heq with heq; subst heq; exact hp'
    · simp only [or_true, ↓reduceIte] at h
      obtain ⟨u', heq, hp'⟩ := h; injection heq with heq; subst heq; exact hp'
    · simp only [↓reduceIte] at h
      obtain ⟨u', heq, hp'⟩ := h; injection heq with heq; subst heq; exact hp'
  have hExtract2 : ∀ u w, bud'.okConst vNameQuotLift [u, w] ∨
      bud'.okDefEq vQuotLiftDefEq [u, w] → P u ∧ P w := by
    intro u w hor; dsimp only [bud', budQuotBound] at hor
    rcases hor with h | h
    · rw [ite_eq_right hNotL, ite_eq_left rfl] at h
      obtain ⟨u', w', heq, hpu, hpw⟩ := h
      injection heq with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact ⟨hpu, hpw⟩
    · rw [ite_eq_right hneDf, ite_eq_left rfl] at h
      obtain ⟨u', w', heq, hpu, hpw⟩ := h
      injection heq with h1 h2; injection h2 with h2 _; subst h1; subst h2; exact ⟨hpu, hpw⟩
  have hQuotBud : QuotBudOk InBound8 bud bud' env := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c ci us hc
      have h1 : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
        rcases hx with rfl | rfl | rfl <;> simp [hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2.2] at hc
      have h2 : c ≠ vNameQuotLift := fun hx => by subst hx; simp [hp.2.2.2.2.1] at hc
      dsimp only [bud', budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]
    · intro df us hd
      have h1 : df ≠ vQuotIndDefEq := fun hx => hNoDfI (hx ▸ hd)
      have h2 : df ≠ vQuotLiftDefEq := fun hx => hNoDfL (hx ▸ hd)
      dsimp only [bud', budQuotBound]; rw [ite_eq_right h1, ite_eq_right h2]
    · intro u hor; have h7 : u ≤ 7 := (hExtract1 u hor).1; change max 1 u + 1 ≤ 8; omega
    · intro u w hor; obtain ⟨⟨hu7, _⟩, ⟨hw7, _⟩⟩ := hExtract2 u w hor
      have hu7' : u ≤ 7 := hu7; have hw7' : w ≤ 7 := hw7
      exact ⟨by change max 1 u + 1 ≤ 8; omega, by change w + 1 ≤ 8; omega⟩
    · intro u; simp [bud', budQuotBound]
    · intro u w hor; obtain ⟨hpu, hpw⟩ := hExtract2 u w hor
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_right hNotEq, ite_eq_right hEqNeL]; exact hpw.2
      · dsimp only [bud', budQuotBound]; rw [ite_eq_left (Or.inl rfl)]; exact ⟨u, rfl, hpu⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_left (Or.inr (Or.inl rfl))]; exact ⟨u, rfl, hpu⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_right hNotL, ite_eq_left rfl]
        exact ⟨u, w, rfl, hpu, hpw⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_right hneDf, ite_eq_left rfl]
        exact ⟨u, w, rfl, hpu, hpw⟩
    · intro u hor
      have hPu := hExtract1 u (Or.inr (Or.inr hor))
      refine ⟨?_, ?_, ?_, ?_⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_left (Or.inl rfl)]; exact ⟨u, rfl, hPu⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_left (Or.inr (Or.inl rfl))]; exact ⟨u, rfl, hPu⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_left (Or.inr (Or.inr rfl))]; exact ⟨u, rfl, hPu⟩
      · dsimp only [bud', budQuotBound]; rw [ite_eq_left rfl]; exact ⟨u, rfl, hPu⟩
  have hG' : GEnvIndState boundedHierarchy8 bud' env.addQuot :=
    gEnvIndState_addQuot hG hp hQuotBud
  have hStep7 : AddDeclCastB7 budSub bud env oc .quot budSub' bud' env.addQuot := by
    have hSubC' : budSub'.okConst = bud'.okConst := by
      funext c us; simp only [budSub', bud', budQuotBound, hS7.hSubC]
    have hSubD' : ∀ df us, budSub'.okDefEq df us → bud'.okDefEq df us := fun df us h => by
      dsimp only [budSub', bud', budQuotBound] at h ⊢
      by_cases h1 : df = vQuotIndDefEq
      · simpa [h1] using h
      · by_cases h2 : df = vQuotLiftDefEq
        · simpa [h1, h2] using h
        · rw [ite_eq_right h1, ite_eq_right h2] at h ⊢; exact hS7.hSubD df us h
    refine .quot hp hSubC' hSubD' ?_ ?_ ?_ (fun u hor => (hExtract1 u hor).1)
      (fun u w hor => let ⟨h1, h2⟩ := hExtract2 u w hor; ⟨h1.1, h2.1⟩)
      (fun u w h => let hs := hQuotBud.lift_sync u w (Or.inr h); ⟨hs.1, hs.2.2.1, hs.2.2.2.1⟩)
      (fun u h => let hs := hQuotBud.ind_sync u (Or.inr h); ⟨hs.1, hs.2.1, hs.2.2.1⟩)
    · intro c us h1 h2 h3 h4 hok
      dsimp only [bud', budQuotBound] at hok
      have hn : ¬ (c = vNameQuot ∨ c = vNameQuotMk ∨ c = vNameQuotInd) := fun hx => by
        rcases hx with hx | hx | hx; exact h1 hx; exact h2 hx; exact h4 hx
      rw [ite_eq_right hn, ite_eq_right h3] at hok; exact hok
    · intro df us h1 h2 hok
      dsimp only [bud', budQuotBound] at hok; rw [ite_eq_right h2, ite_eq_right h1] at hok
      exact hok
    · intro df us h1 h2 hok
      dsimp only [budSub', budQuotBound] at hok; rw [ite_eq_right h2, ite_eq_right h1] at hok
      exact hok
  exact ⟨⟨hS7'.wf7, sfMetaIndState7_to_trEnvCastB7 hS7', envFreshAligned_addQuot hal hAddQ, hle,
      Or.inr ⟨hqi, rfl, hAddQ, hStep7⟩⟩,
    ⟨⟨Msem', hS7'⟩, hG'⟩⟩

end

/-! ## 4. Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 sfUnivGEnvIndInv
#assert_std3 sfUnivGEnvIndInv7
#assert_std3 sfUnivTc7ExtraInv
#assert_std3 sfUnivTc7ExtraInv_empty
#assert_std3 sfUnivTc7ExtraInv_to_crMetaBaseWfB
#assert_std3 sfUnivTc7ExtraInv_to_tcCtxWfMetaB_and_finalMetaPack
#assert_std3 sfDeclLoopInvExt_univ_to_castB7
#assert_std3 sfLoopStepSoundCastB7Step_weaken
#assert_std3 SfAddDeclStepProviderUnivStd
#assert_std3 SfAddDeclStepProviderUnivExt
#assert_std3 sfAddDeclStepProviderUnivStd_of_ext
#assert_std3 sfAddDeclStepProviderUniv_dispatch
#assert_std3 sfLoopStepSoundCastB7Step_of_univProviders_std
#assert_std3 budAx7
#assert_std3 respectsStdHooks_ne_quot
#assert_std3 std3Ax_ne_quot_and_notIndTy
#assert_std3 vName_ne_natStr2_of_ne
#assert_std3 natOpsEnvSoundCastB_mono_fresh
#assert_std3 stdLitPreludeOk_mono_fresh
#assert_std3 sfUnivTc7_step_quot

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTc7StepLeafBase
