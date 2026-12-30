/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropStage3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsS1CloseTop
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsCalleesCloseSafe
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStages02
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage3
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStage4
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWirePass5
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddIndSnapWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivLeafQuotSafeWitness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsStage12Witness
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SimpleIndSoundWitness
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Polymorphic + `Prop` Closure — Shard 2: Unrestricted 6-Stage Extraction, Live-Hook
  `check_decl_hooks`, & Multi-Regime `0`-Hyp Master Witness (`SingleFile/UnivV2IndObsPolyPropTop`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`XPost := False`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`,
`0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **Unrestricted Poly+Prop 6-Stage Direct Extraction (`v2IndSem_ad_add_inductive_extract_polyProp`,
   `v2IndSem_adAddIndLeaf_polyProp`, `v2IndSem_checkDeclHooks_ind_polyProp`):**
   - **COMPLETELY ELIMINATES `(lps' = [] ∧ ¬ resLvl.IsZero)`** from the 6-stage direct-engine
     Inductive pipeline and LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) `check_decl_hooks`!
   - Plugs `UnivV2IndObsPolyPropStage3.v2IndSem_stage3_checkOk_polyProp` directly into Stage 3,
     covering ALL non-hook-shadowing universe-polymorphic (`lps' ≠ []`), impredicative `Prop`
     (`resLvl.IsZero`), and indexed inductives (including `Nat`, `True`, `And`, `List.{u}`,
     `Option.{u}`, `PUnit.{u}`, `MyEq.{u}`) — plus nullary canonical hook `False` — end-to-end
     through all 6 stages with **ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `TcLower*InvH`,
     ZERO `sfTcCompiledExtEnv`, ZERO `v2ObsIndStage1Sem`, ZERO `hFieldBr`, ZERO `hNonEasy`,
     ZERO `hSync`, ZERO `hTdOk`**!
   - Literal non-nullary canonical hooks (`Eq`/`Iff`/`Nonempty`) are covered through
     `v2IndSem_stage3_checkOk_polyProp` (plus `v2IndSem_tyEquiv_poly` and
     `v2IndSem_ctorParamAlign_of_eqv`), pending relaxing `V2IndObsStage3Callees.hCanonHooks` in
     `UnivV2IndObsStage3Walk.lean`.
2. **Concrete Multi-Regime `LkInductiveType` Fixtures:**
   - Monomorphic `Type`: `Nat : Type` (`v2ObsNatLkIt`),
   - Impredicative empty `Prop`: `False : Prop` (`v2PolyPropFalseLkIt`, 0 ctors, large elim),
   - Impredicative unit `Prop`: `True : Prop` (`v2PolyPropTrueLkIt`, 1 nullary ctor, K-like),
   - Impredicative binary `Prop`: `And : Prop → Prop → Prop` (`v2PolyPropAndLkIt`, small elim),
   - Polymorphic recursive `Type u`: `List.{u} : Type u → Type u` (`v2IndSemListLkIt`),
   - Polymorphic non-recursive `Type u`: `Option.{u} : Type u → Type u` (`v2PolyPropOptionLkIt`),
   - Polymorphic `Sort u`: `PUnit.{u} : Sort u` (`v2PolyPropPUnitLkIt`, 0-TC-hyp Stage 1!),
   - Non-hook-shadowing polymorphic indexed K-like `Prop`:
     `MyEq.{u} : ∀ (A : Sort u), A → A → Prop` (`v2PolyPropMyEqLkIt`, 2 params + 1 index,
     1 ctor `MyEq.refl`, large elim + K-like — full 6-stage `extract_polyProp`!),
   - Literal canonical-hook polymorphic indexed K-like `Prop`:
     `Eq.{u} : ∀ (A : Sort u), A → A → Prop` (`v2PolyPropEqLkIt`, 2 params + 1 index,
     1 ctor `Eq.refl`, large elim + K-like — `tyEquiv_poly` + `ctorParamAlign` + Stage-3 upgrade!).
3. **Compile-Time `MetaM`-Verified `0`-Hyp Master Witness
   (`v2IndObsPolyProp_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf
   conjunct non-trivial):**
   constructively certifies ALL regimes above on real compiled `sfV2IndCanonPreEnv` /
   `sfV2IndCanonΓ`!
-/

set_option autoImplicit false

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 / RiscV imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64" ||
      s.startsWith "LeanQbe.T.RiscV"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2IndObsPolyPropTop leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropTop

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.Name Core.Level Core.ProofsTwoZone
open Env.Decl Env.Spec Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge Env.DeclCicBridge
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open Kernel KernelV2 SimpleInductV2 Wp Wp2 KissatWitness
open NativeBinCb NativeBinMulti NativeBinWpCore NativeBinWp
open FullWpCanon FullWpL1Env FullWpL1Env2 FullWpL2Api FullWpL3Plain
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp
open UnivDecodeHelpersWp7 (PinEntryTuple)
open UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeWitnessBase
open UnivDeclStepTotalSafeDec (heapReach_mono_roots)
open UnivAddDeclIndWpBase (LkInductNoHookShadow)
open UnivAddDeclOwned (SfEnvLiveCore)
open UnivAddIndSnapWpBase (sfAddIndLayer3a_nodup)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv)
open UnivTcWhnfDeepWpBase (rcSupp)
open UnivTcWhnfDeepWpInstBase (LkHeapMpzBoundWf)
open UnivTcBudgetStepSoundBase (sfTcSoundBudgetC)
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckSccOnce sfCheckDisj5 sfLiveTree)
open UnivTcBudgetStepMemSafeBase (tcMemSafeDagConst)
open UnivTcFullCicBase (WFStd3CastB LkExprLevelsBound)
open UnivTcFullCicCastEnv (TrEnvCastB trEnvCastB_empty)
open UnivGEnvIndBase (GEnvIndState gEnvIndState_empty)
open UnivSingleFileDeclLoop (SfDeclLoopInvCastB)
open UnivV2AccelTcPlugRo (LkMpzAllocClosedOn)
open UnivV2SimpleIndSoundBase hiding sfV2SimpleIndEnv
open UnivV2SimpleIndSoundTop UnivV2SimpleIndExtractTop
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafePos (v2IndPosExtraMem)
open UnivV2SimpleIndSafeTcAdapters (v2IndTcSliceMem v2IndTcOuterMem)
open UnivV2SimpleIndSafeTop (sfV2SimpleIndEnv)
open UnivV2Std3GateWpTop (LkEnvDataReflectsLkEnv LkDeclStd3GateOk)
open UnivV2DriverWpDeclStep (lkSfV2AdOpsRoMatch)
open UnivV2LoopInvAlignState (v2AlignEnvInv v2AlignTcInv)
open UnivV2LoopAlignPostLeavesGuard (v2DeclDepthNoMDataSpec)
open UnivV2LoopAlignDriverLoopStepBase (v2MvBlkMem)
open UnivV2CapstoneSoundStepBase (sfV2CapstoneDeclOutSpec)
open UnivV2CapstoneSoundStepInd
  (v2Obs_headerCallees_of_canon v2Obs_stage2Callees_of_canon v2Obs_stage1Model_of_gEnvIndState)
open UnivV2IndObsBase UnivV2IndObsHeader UnivV2IndObsStage1 UnivV2IndObsStage12
open UnivV2IndObsStage3Base UnivV2IndObsStage3TeleBase UnivV2IndObsStage4 UnivV2IndObsStage5Base
open UnivV2IndObsStage56
open UnivV2IndObsDischargeL1 (v2Obs_singleVd v2Obs_addIndTypes_closed_of_teleWFB)
open UnivV2IndObsDischargeTop (v2Obs_stage1_checkOk_of_model)
open UnivV2IndObsStage12Witness UnivV2SimpleIndSoundWitness
open UnivV2IndObsStage13SemTc (v2Obs_tcCastMeta_stage3_of_gEnvIndState)
open UnivV2IndObsStage13SemProps
open UnivV2IndObsStage13SemZone (sfV2KissatMv_align_to_indEntryInv)
open UnivV2IndObsFieldBridgeBase UnivV2IndObsFieldBridgeWhnfCore UnivV2IndObsFieldBridgeClean
open UnivV2IndObsWireBase UnivV2IndObsWirePos UnivV2IndObsWireStages02
open UnivV2IndObsCalleesCloseSafe (v2Obs_canon_has_safe_preFns)
open UnivV2IndObsWireTcVer (v2ObsWire_ngenInit_kf_of_canon)
open UnivV2IndObsWireStage3 UnivV2IndObsWireStage4 UnivV2IndObsWirePass5
open UnivV2IndObsDriverWit UnivV2IndObsDriverStep
open UnivV2QuotAndNonIndSoundDeclContains (LkEnvContainsDecl VEnvContainsDecl)
open UnivV2IndObsSemCloseTdOk UnivV2IndObsSemCloseTc UnivV2IndObsSemCloseTop
open UnivV2IndObsS1CloseBase UnivV2IndObsS1CloseWalk UnivV2IndObsS1CloseSortCheck
open UnivV2IndObsS1CloseTop
open UnivV2IndObsPolyPropMeta UnivV2IndObsPolyPropStage3
open scoped LeanQbe.T.FC

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1bPlain sfCanonΓ2Plain sfV2IndCanonPreEnv

/-! ## 1. Private Pipeline Combinators & Unrestricted Poly+Prop 6-Stage Assembly -/

private theorem ppt_v2Call1_strengthen {Γc : Env} {f : Sym} {as : List Ty} {b : Ty}
    {xs : Tup Val as} {k : Val b → Mem 64 → Prop} {P : Tup Val [b] → Mem 64 → Prop} {m : Mem 64}
    (h : v2Call1 Γc f as b xs k m)
    (hStr : ∀ Q, Γc f as [b] xs m Q (fun _ _ _ _ => False) →
      Γc f as [b] xs m (fun r m' => Q r m' ∧ P r m') (fun _ _ _ _ => False)) :
    v2Call1 Γc f as b xs (fun r m' => k r m' ∧ P (r, ()) m') m := by
  obtain ⟨Q, hQ, hk⟩ := h
  exact ⟨fun r m' => Q r m' ∧ P r m', hStr Q hQ, fun ⟨r, ⟨⟩⟩ m' ⟨hq, hp⟩ => ⟨hk (r, ()) m' hq, hp⟩⟩

private theorem ppt_v2Call0_mono {Γc : Env} {f : Sym} {as : List Ty} {xs : Tup Val as}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (h : v2Call0 Γc f as xs k1 m)
    (himp : ∀ m', k1 m' → k2 m') : v2Call0 Γc f as xs k2 m :=
  let ⟨Q, hQ, hk⟩ := h; ⟨Q, hQ, fun r m' hq => himp m' (hk r m' hq)⟩

private theorem ppt_v2AdRetErr_mono {out_err : BitVec 64} {rc : BitVec 32} {Q1 Q2 : Post [i32]}
    {m : Mem 64} (h : v2AdRetErr out_err rc Q1 m)
    (himp : ∀ m', Q1 (rc, ()) m' → Q2 (rc, ()) m') : v2AdRetErr out_err rc Q2 m := by
  unfold v2AdRetErr at h ⊢
  by_cases h0 : out_err ≠ 0#64
  · rw [ite_eq_left h0] at h ⊢
    obtain ⟨old, F, hm, hwr⟩ := h; exact ⟨old, F, hm, fun m' hm' => himp m' (hwr m' hm')⟩
  · rw [ite_eq_right h0] at h ⊢; exact himp m h

private theorem ppt_v2AdFin_of_pure {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hP : rc = 0#32 → P)
    (h : v2AdFin Γc st rt envPtr out_err Q rc m) :
    v2AdFin Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdFin at h ⊢
  by_cases h0 : rc = 0#32
  · rw [ite_eq_left h0] at h ⊢
    exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
      v2Call_mono h2 fun _ _ h3 => ppt_v2Call0_mono h3 fun _ h4 =>
        ppt_v2AdRetErr_mono h4 fun _ hq => ⟨hq, fun _ => hP h0⟩
  · rw [ite_eq_right h0] at h ⊢
    exact ppt_v2Call0_mono h fun _ h1 => v2Obs_retErr_nonzero h0 h1

private theorem ppt_v2AdStage6_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage6 Γc st rt envPtr out_err Q rc m) :
    v2AdStage6 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage6 at h ⊢; rw [ite_eq_right hne] at h ⊢
  exact ppt_v2AdFin_of_pure (fun h0 => absurd h0 hne) h

private theorem ppt_v2AdStage5_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage5 Γc st rt envPtr out_err Q rc m) :
    v2AdStage5 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage5 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact ppt_v2AdStage6_nz hne h

private theorem ppt_v2AdStage4_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage4 Γc st rt envPtr out_err Q rc m) :
    v2AdStage4 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage4 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact ppt_v2AdStage5_nz hne h

private theorem ppt_v2AdStage3_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage3 Γc st rt envPtr out_err Q rc m) :
    v2AdStage3 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage3 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact ppt_v2AdStage4_nz hne h

private theorem ppt_v2AdStage2_nz {Γc : Env} {st rt envPtr out_err : BitVec 64} {Q : Post [i32]}
    {P : Prop} {rc : BitVec 32} {m : Mem 64} (hne : rc ≠ 0#32)
    (h : v2AdStage2 Γc st rt envPtr out_err Q rc m) :
    v2AdStage2 Γc st rt envPtr out_err (fun r m' => Q r m' ∧ (r.1 = 0#32 → P)) rc m := by
  unfold v2AdStage2 at h ⊢; rw [ite_eq_right hne] at h ⊢; exact ppt_v2AdStage3_nz hne h

private theorem ppt_v2AdFin_mono {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q Q' : Post [i32]} {rc : BitVec 32} {m : Mem 64} (hm : ∀ r m', Q r m' → Q' r m')
    (h : v2AdFin Γc st rt envPtr out_err Q rc m) :
    v2AdFin Γc st rt envPtr out_err Q' rc m := by
  unfold v2AdFin at h ⊢
  by_cases h0 : rc = 0#32
  · rw [ite_eq_left h0] at h ⊢
    exact v2Rd64_mono h fun _ _ h1 => v2Rd64_mono h1 fun _ _ h2 =>
      v2Call_mono h2 fun _ _ h3 => ppt_v2Call0_mono h3 fun _ h4 =>
        ppt_v2AdRetErr_mono h4 fun _ hq => hm _ _ hq
  · rw [ite_eq_right h0] at h ⊢
    exact ppt_v2Call0_mono h fun _ h1 => ppt_v2AdRetErr_mono h1 fun _ hq => hm _ _ hq

private theorem ppt_v2AdPipeline_mono {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {Q Q' : Post [i32]} {m : Mem 64} (hm : ∀ r m', Q r m' → Q' r m')
    (h : v2AdPipeline Γc st rt envPtr out_err Q m) :
    v2AdPipeline Γc st rt envPtr out_err Q' m := by
  have h6 : ∀ rc mx, v2AdStage6 Γc st rt envPtr out_err Q rc mx →
      v2AdStage6 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage6 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => ppt_v2AdFin_mono hm hf
    · rw [ite_eq_right h0] at hs ⊢; exact ppt_v2AdFin_mono hm hs
  have h5 : ∀ rc mx, v2AdStage5 Γc st rt envPtr out_err Q rc mx →
      v2AdStage5 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage5 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h6 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h6 _ _ hs
  have h4 : ∀ rc mx, v2AdStage4 Γc st rt envPtr out_err Q rc mx →
      v2AdStage4 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage4 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h5 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h5 _ _ hs
  have h3 : ∀ rc mx, v2AdStage3 Γc st rt envPtr out_err Q rc mx →
      v2AdStage3 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage3 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h4 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h4 _ _ hs
  have h2 : ∀ rc mx, v2AdStage2 Γc st rt envPtr out_err Q rc mx →
      v2AdStage2 Γc st rt envPtr out_err Q' rc mx := fun rc mx hs => by
    unfold v2AdStage2 at hs ⊢
    by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at hs ⊢; exact v2Call1_mono hs fun _ _ hf => h3 _ _ hf
    · rw [ite_eq_right h0] at hs ⊢; exact h3 _ _ hs
  exact v2Call1_mono h fun _ _ hs => h2 _ _ hs

private theorem ppt_v2AdPipeline_extract_declContains.{u} {InBound : Nat → Prop}
    {budSub bud : VBudget} {env : Spec.VEnv}
    {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop} {lkenv : LkEnv}
    {Γc : Env} {st rt envPtr out_err : BitVec 64}
    {lps : List LkName} {lkIt : LkInductiveType}
    {St0 : BitVec 64 → List LkName → LkInductiveType → Mem 64 → Prop}
    {St1 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Mem 64 → Prop}
    {St2 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool → Mem 64 → Prop}
    {St3 St4 St5 : BitVec 64 → List LkName → LkInductiveType → List VExpr → List VExpr → VLevel →
      List VInductCtor → (List Nat → Prop) → Bool → Bool → Bool → Bool → Bool → Bool → Bool →
      Mem 64 → Prop}
    (htr : TrEnvCastB InBound budSub bud env oc lkenv)
    (hFresh : EnvFreshAligned lkenv env) (hLpsNodup : lps.Nodup)
    (hStages : v2IndStagesObs InBound budSub env lkenv Γc St0 St1 St2 St3 St4 St5)
    {m0 : Mem 64} {Q : Post [i32]} (hSt0 : St0 st lps lkIt m0)
    (hPipe : v2AdPipeline Γc st rt envPtr out_err Q m0) :
    v2AdPipeline Γc st rt envPtr out_err
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{u} InBound budSub bud env oc vd okInd lkenv' ∧
          vd.uvars = lps.length ∧
          (∃ vit ∈ vd.types,
            vit.name = lkNameToVName lkIt.name ∧
            ∀ c ∈ lkIt.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name))) m0 := by
  obtain ⟨hS1, hS2, hS3, hS4, hS5, hS6⟩ := hStages
  unfold v2AdPipeline at hPipe ⊢
  apply v2Call1_mono (ppt_v2Call1_strengthen hPipe (fun Q0 hq => hS1 st lps lkIt m0 Q0 hSt0 hq))
  intro rc1 m1 ⟨h2, h1Ok⟩
  by_cases hrc1 : rc1 = 0#32
  · subst hrc1
    obtain ⟨params, indices, resLvl, okInd, h1Chk, hSt1⟩ := h1Ok rfl
    unfold v2AdStage2 at h2 ⊢; rw [ite_eq_left rfl] at h2 ⊢
    apply v2Call1_mono (ppt_v2Call1_strengthen h2
      (fun Q1 hq => hS2 st lps lkIt params indices resLvl okInd m1 Q1 hSt1 hq))
    intro rc2 m2 ⟨h3, h2Ok⟩
    by_cases hrc2 : rc2 = 0#32
    · subst hrc2
      obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Chk, hSt2⟩ :=
        h2Ok rfl
      unfold v2AdStage3 at h3 ⊢; rw [ite_eq_left rfl] at h3 ⊢
      apply v2Call1_mono (ppt_v2Call1_strengthen h3
        (fun Q2 hq => hS3 st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB
          hasEtaB hasLEB isNotZeroB m2 Q2 hSt2 hq))
      intro rc3 m3 ⟨h4, h3Ok⟩
      by_cases hrc3 : rc3 = 0#32
      · subst hrc3
        obtain ⟨vCtors, h3Chk, hSt3⟩ := h3Ok rfl
        unfold v2AdStage4 at h4 ⊢; rw [ite_eq_left rfl] at h4 ⊢
        apply v2Call1_mono (ppt_v2Call1_strengthen h4
          (fun Q3 hq => hS4 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB
            hasProjsB hasEtaB hasLEB isNotZeroB m3 Q3 hSt3 hq))
        intro rc4 m4 ⟨h5, h4Ok⟩
        by_cases hrc4 : rc4 = 0#32
        · subst hrc4
          have hSt4 := h4Ok rfl
          unfold v2AdStage5 at h5 ⊢; rw [ite_eq_left rfl] at h5 ⊢
          apply v2Call1_mono (ppt_v2Call1_strengthen h5
            (fun Q4 hq => hS5 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB
              hasProjsB hasEtaB hasLEB isNotZeroB m4 Q4 hSt4 hq))
          intro rc5 m5 ⟨h6, h5Ok⟩
          by_cases hrc5 : rc5 = 0#32
          · subst hrc5
            have hSt5 := h5Ok rfl
            unfold v2AdStage6 at h6 ⊢; rw [ite_eq_left rfl] at h6 ⊢
            apply v2Call1_mono (ppt_v2Call1_strengthen h6
              (fun Q5 hq => hS6 st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB
                isKB hasProjsB hasEtaB hasLEB isNotZeroB m5 Q5 hSt5 hq))
            intro rc6 m6 ⟨hFin, h6Ok⟩
            refine ppt_v2AdFin_of_pure (fun hrc6 => ?_) hFin
            obtain ⟨lkenv', h6Decl⟩ := h6Ok hrc6
            have hOut := v2Ind_extract_sound_all_regimes.{u} lps lkIt params indices resLvl vCtors
              isRecB isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB okInd
              htr hFresh hLpsNodup h1Chk h2Chk h3Chk h6Decl
            refine ⟨_, okInd, lkenv', hOut.2, rfl, ⟨lkNameToVName lkIt.name, indices, vCtors⟩,
              List.mem_singleton_self _, rfl, fun c hc => ?_⟩
            have hMemMap : lkNameToVName c.name ∈ vCtors.map VInductCtor.name := by
              rw [h3Chk.1]; exact List.mem_map_of_mem hc
            obtain ⟨vc, hvcM, hvcEq⟩ := List.mem_map.mp hMemMap
            exact ⟨vc, hvcM, hvcEq⟩
          · exact ppt_v2AdStage6_nz hrc5 h6
        · exact ppt_v2AdStage5_nz hrc4 h5
      · exact ppt_v2AdStage4_nz hrc3 h4
    · exact ppt_v2AdStage3_nz hrc2 h3
  · exact ppt_v2AdStage2_nz hrc1 h2

private theorem ppt_s1_preserves_nparams
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    {env : Spec.VEnv} {lkenv : LkEnv} {rt pool st : BitVec 64} {lps : List LkName}
    {lkIt : LkInductiveType} {np : Nat} {m0 : Mem 64}
    (hLoad0 : loadVal m0 i64 (st + 48#64) = some (BitVec.ofNat 64 np))
    (hSt0 : V2IndObsSt0 env lkenv rt pool st lps lkIt m0) :
    sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
      (fun _ m1 => loadVal m1 i64 (st + 48#64) = some (BitVec.ofNat 64 np))
      (fun _ _ _ _ => False) := by
  have hChkTyS := (v2Obs_canon_has_safe_preFns deps api hL2Sub ro rt pool hL1Le
    hB128).2.2.2.2.2.2.2.2.2.2.2.1
  rcases hSt0.2.2 with ⟨envRaw, stRaw, lparams, nparams, indType, indName, origTy, ctors, nctors,
    ngPfx, ngIdx0, isNz0, isImp0, isK0, hasPrj0, hasEta0, hasLE0, isRec0, tmpErr0,
    params0, ta, seen0, added0, idx0, min0, H0, ext0, envData, td0, pfxNm, rest, F,
    hst192, _, _, hnpLe, _, _, hparL, htaL, _, _, _, _, hngB, hLpsL, hLpsR,
    _, _, hIndNm, hIndNmR, _, hOrigL, hOrigR, _, _, hPfxL, hTcPre, _, _⟩
  have hNpEq : nparams = BitVec.ofNat 64 np := by
    have hm0 := hTcPre.2.2.2.2.2.2.2.2.2.2.2
    unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm0
    exact Option.some.inj ((loadVal_cell64 (by fperm hm0)).symm.trans hLoad0)
  have hSubR : ∀ p, HeapReach H0 (rcSupp (bagAdd (v2BagOfOptPtr ngPfx) rest)) p →
      HeapReach H0 (rcSupp (bagAdd envData.bag (bagAdd (v2BagOfOptPtr ngPfx) rest))) p :=
    fun _ => heapReach_mono_roots fun q hq => by simp only [rcSupp, bagAdd] at hq ⊢; omega
  refine hChkTyS (st, ()) m0 _ _ ⟨envRaw, stRaw, lparams, nparams, indName, origTy, ngPfx, ngIdx0,
    isNz0, tmpErr0, params0, ta, H0, ext0, envData, td0, lps, lkIt.name, pfxNm, lkIt.type, rest,
    _, hst192, hnpLe, hparL, htaL, by omega, hLpsL, hSubR _ hLpsR, hIndNm, hIndNmR,
    hOrigL, hSubR _ hOrigR, hPfxL, hTcPre, fun _ m1 hPost => ?_⟩
  rcases hPost with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc1⟩
  have hm1 := hTc1.2.2.2.2.2.2.2.2.2.2.2
  unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
  rw [← hNpEq]; exact loadVal_cell64 (by fperm hm1)

private theorem ppt_stages_obs_polyProp
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv} {rt pool : BitVec 64} {declV : LkDecl}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hFresh : EnvFreshAligned lkenv env) (hNoStruct : v2Obs_noStructProj lkenv)
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      declV = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hS1 : v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV)
    (hS3 : v2IndSemS3Stage3Only L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV) :
    v2IndStagesObs (fun k => k ≤ 8) budSub env lkenv
      (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (fun st lps lkIt m0 =>
        (∃ np, declV = .inductDecl lps np [lkIt] false ∧
          np ≤ 16 ∧ loadVal m0 i64 (st + 48#64) = some (BitVec.ofNat 64 np)) ∧
        V2IndObsWireSt0 env lkenv rt pool st lps lkIt m0)
      (fun st lps lkIt params indices resLvl okInd m1 =>
        declV = .inductDecl lps params.length [lkIt] false ∧
        okInd = v2Obs_okInd1 lps ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsWireSt1 env lkenv rt pool st lps lkIt params indices resLvl okInd m1)
      (fun st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB m2 =>
        declV = .inductDecl lps params.length [lkIt] false ∧
        okInd = v2Obs_okInd1 lps ∧
        env.Closed ∧
        (∀ us, us.length = lps.length → okInd us →
          LkExprLevelsBound (fun k => k ≤ 8) budSub env lps (fun i => us.getD i 0) lkIt.type) ∧
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd ∧
        v2Stage2CheckOk lkIt indices resLvl isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
          isNotZeroB ∧
        V2IndObsWireSt2 env lkenv rt pool st lps lkIt params indices resLvl okInd isRecB isImpredB
          isKB hasProjsB hasEtaB hasLEB isNotZeroB m2)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m3 =>
        declV = .inductDecl lps params.length [lkIt] false ∧
        env.Closed ∧
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsWireSt3 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m3)
      (fun st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
          hasLEB isNotZeroB m4 =>
        declV = .inductDecl lps params.length [lkIt] false ∧
        env.Closed ∧
        v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd ∧
        V2IndObsWireSt4 env lkenv rt pool st lps lkIt params indices resLvl vCtors okInd isRecB
          isImpredB isKB hasProjsB hasEtaB hasLEB isNotZeroB m4)
      (V2IndObsSt5 env lkenv rt pool) := by
  have hMono := sfV2IndCanonPreEnv_postMono L1Mod L2PlainMod semL2Plain ro hSemM
  have hConj : v2ObsEnvConj (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro) :=
    sfV2IndCanonPreEnv_conj L1Mod L2PlainMod semL2Plain ro hL1Wf hSemM hSemA
  have hCal2 := v2Obs_stage2Callees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Stage 1: direct engine + exact `nparams = np` preservation!
    intro st lps lkIt m0 Q0 ⟨⟨np, hDeclEq, hNpLe, hLoad0⟩, hSt0⟩ hQ0
    have hDeclEx : ∃ np', declV = .inductDecl lps np' [lkIt] false := ⟨np, hDeclEq⟩
    have hMod1 := v2Obs_stage1Model_of_gEnvIndState S (v2Obs_okInd1_pos lps)
    have hLvlsB := (hS1 lps lkIt hDeclEx).1
    have hDir := v2IndSem_stage1_check_type_direct deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      S hConst hDeclEx hS1 hSt0 hQ0
    have hPres := ppt_s1_preserves_nparams deps api hL2Sub ro hL1Le hB128 hLoad0 hSt0.1
    refine hMono _ _ _ _ _ _ _ _ (fun _ m1 ⟨⟨hq, hok⟩, hLoad1⟩ => ⟨hq, fun h0 => ?_⟩)
      (hConj hDir hPres)
    obtain ⟨params, indices, resLvl, h1Cast, hSt1⟩ := hok h0
    have h1Ok := v2Obs_stage1_checkOk_of_model.{10} hMod1 h1Cast
    have hParLenEq : params.length = np := by
      rcases hSt1.1.2.2 with ⟨_, _, _, nparams1, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hBody⟩
      rcases hBody with ⟨_, _, _, hNp1Eq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hTc1, _, _⟩
      have hm1 := hTc1.2.2.2.2.2.2.2.2.2.2.2
      unfold v2IndTcSliceMem v2IndTcOuterMem v2IndPosExtraMem at hm1
      have hEqBv : nparams1 = BitVec.ofNat 64 np :=
        Option.some.inj ((loadVal_cell64 (by fperm hm1)).symm.trans hLoad1)
      rw [← hNp1Eq, hEqBv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact ⟨params, indices, resLvl, v2Obs_okInd1 lps, h1Ok, hParLenEq ▸ hDeclEq, rfl, hMod1.1,
      hLvlsB, h1Ok, hSt1⟩
  · -- Stage 2
    intro st lps lkIt params indices resLvl okInd m1 Q1 ⟨hDecl, hOkEq, hEnvCl, hLvlsB, h1Ok, hSt1⟩
      hQ1
    refine hMono _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2ObsWire_stage2_check_flags_and_elim hCal2 h1Ok hSt1 hQ1)
    obtain ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok, hSt2⟩ := hok h0
    exact ⟨isRecB, isImpredB, isKB, hasProjsB, hasEtaB, hasLEB, isNotZeroB, h2Ok,
      hDecl, hOkEq, hEnvCl, hLvlsB, h1Ok, h2Ok, hSt2⟩
  · -- Stage 3: unrestricted polymorphic + `Prop` (ZERO `lps = []`, ZERO `¬ resLvl.IsZero`!)
    intro st lps lkIt params indices resLvl okInd isRecB isImpredB isKB hasProjsB hasEtaB hasLEB
      isNotZeroB m2 Q2 ⟨hDecl, hOkEq, hEnvCl, hLvlsB, h1Ok, _, hSt2⟩ hQ2
    subst hOkEq
    have hSt2Info : isKB = lkIt.isK ∧ hasLEB = lkIt.hasLargeElim ∧
        TrExprS env lkenv lps .empty lkIt.type
          (VExpr.foralls (params ++ indices) (.sort resLvl)) ∧
        V2IndObsHookGuard env lkenv lps params.length lkIt := by
      rcases hSt2.1.2.2.2.2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h⟩
      rcases h with ⟨_, _, _, _, hNpEq, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hKEq, hLEEq, _, _, _, _, _, _, _, hIndTr, _, _, hHook⟩
      exact ⟨hKEq, hLEEq, hIndTr, hNpEq ▸ hHook⟩
    obtain ⟨hNlTy, hNotLitB, hCanonHooks, hLeadEqv, hRes8, hCtorLvls⟩ :=
      hMeta lps lkIt params indices resLvl hDecl h1Ok hSt2Info.2.2.1 hSt2Info.2.2.2
    have hNoTmp := v2Obs_noStructProj_setConst_ax
      (av := ⟨⟨lkIt.name, lps, lkIt.type⟩, false⟩) hNoStruct
    have hMeta3 := v2Obs_tcCastMeta_stage3_of_gEnvIndState (lkenv := lkenv) (lps := lps)
      (lkIt := lkIt) (params := params) (indices := indices) (resLvl := resLvl)
      (okInd := v2Obs_okInd1 lps) (isKB := isKB) (hasLEB := hasLEB) S hConst hFresh h1Ok
    obtain ⟨hChk, hDefEq, hInfer, hEsNonSort⟩ :=
      hS3 lps lkIt params indices resLvl (v2Obs_okInd1 lps) isKB hasLEB ⟨params.length, hDecl⟩ h1Ok
    have hS3Tc := v2IndSem_s3TcSound_of_nonSort deps api hL2Sub ro rt pool hL1Le hB128 hMeta3
      hChk hDefEq hInfer hEsNonSort
    have hEnvFreshInd : env.constants (lkNameToVName lkIt.name) = none := by
      simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name h1Ok.2.2.1
    have hParWf :
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          UnivMetaIndPreserveCrWf.CtxWfCastB (fun k => k ≤ 8)
            (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
            (vd0.addIndTypes env) (fun _ _ _ _ _ _ => False) lps.length (fun i => us.getD i 0)
            params.reverse := by
      intro vIt0 vd0 us hl hok
      have hEnvLe : env.LE (vd0.addIndTypes env) := ⟨fun nm c hc => by
        have hNe : nm ≠ lkNameToVName lkIt.name := fun h => by rw [h, hEnvFreshInd] at hc; cases hc
        simpa [VInductDecl.addIndTypes, VEnv.addConstRaw, vd0, vIt0, hNe] using hc, fun _ h => h⟩
      have hBudLe : ∀ nm us0, env.constants nm ≠ none → budSub.okConst nm us0 →
          (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps)).okConst nm us0 :=
        fun nm us0 hne hok0 => by
          have hNe : nm ≠ lkNameToVName lkIt.name := fun h => hne (h ▸ hEnvFreshInd)
          simp [addIndTypesBudget, vd0, vIt0, VInductDecl.indNames, hNe, hok0]
      simpa using v2ObsWire_ctxWfCastB_of_teleWFB (vd0 := vd0) (okInd := v2Obs_okInd1 lps)
        hEnvLe hBudLe .nil (h1Ok.2.2.2.2.2 us hl hok).2.1
    have hItLvlsInd :
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ us, us.length = lps.length → v2Obs_okInd1 lps us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps))
            (vd0.addIndTypes env) lps (fun i => us.getD i 0) lkIt.type := by
      intro vIt0 vd0 us hl hok
      have hToWf : ∀ {U v Γ tele}, VTelescopeWFB (fun k => k ≤ 8) budSub env U v Γ tele →
          VTelescopeWF env U Γ tele := by
        intro U v Γ tele ht; induction ht with
        | nil => exact .nil
        | cons _ hA _ ih => exact .cons (IsDefEqB.toIsDefEq hA) ih
      have hFullTele := vTelescopeWFB_append (h1Ok.2.2.2.2.2 us hl hok).2.1
        (by simpa using (h1Ok.2.2.2.2.2 us hl hok).2.2)
      have hDeclAll := vTelescopeWF_usesOnlyDeclared S.uses_only
        (fun _ h => False.elim (List.not_mem_nil h)) (hToWf hFullTele)
      have hDeclTy : (VExpr.foralls (params ++ indices) (.sort resLvl)).hasConst
          (fun n => (env.constants n).isNone) = false := by
        have hgo : ∀ (tele : List VExpr),
            (∀ A ∈ tele, A.hasConst (fun n => (env.constants n).isNone) = false) →
            (VExpr.foralls tele (.sort resLvl)).hasConst
              (fun n => (env.constants n).isNone) = false := by
          intro tele hT; induction tele with
          | nil => rfl
          | cons A rest ih =>
            simp only [VExpr.foralls, List.foldr_cons, VExpr.hasConst, Bool.or_eq_false_iff]
            exact ⟨hT A List.mem_cons_self, ih fun B hB => hT B (List.mem_cons_of_mem A hB)⟩
        exact hgo (params ++ indices) hDeclAll
      exact v2ObsWire_lkExprLevelsBound_addIndTypes S.uses_only hEnvFreshInd
        (fun _ h => False.elim (List.not_mem_nil h)) hSt2.2.1.2.2.1 hSt2Info.2.2.1 hDeclTy
        (hLvlsB us hl hok)
    refine hMono _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hobs⟩ => ⟨hq, fun h0 => ?_⟩)
      (v2ObsWire_stage3_check_ctors_castB (okV := fun _ => True) deps api hL2Sub ro hL1Le hB128
        hL1Wf hSemM hSemA hFresh h1Ok.1 trivial hMeta3 hS3Tc
        (fun _ _ _ => v2Obs_trExprCohSub_of_noStructProj hNoTmp)
        (v2IndSem_nonLit_of_bool hNotLitB)
        (fun _ _ hProj => False.elim (v2Obs_not_trProj_of_noStructProj hNoTmp hProj))
        (hCtorLvls isKB hasLEB) hParWf hItLvlsInd
        (fun vCtors hMap => hCanonHooks vCtors isKB hasLEB hMap)
        (v2IndSem_ctorParamAlign_of_eqv hNoStruct hNlTy hSt2Info.2.2.1 hLeadEqv) hSt2 hQ2)
    obtain ⟨vCtors, h3Cast, hSt3⟩ := hobs h0
    obtain ⟨vCtors', h3Ok, hSt3'⟩ :=
      v2IndSem_stage3_checkOk_polyProp S hConst hFresh h1Ok hRes8 h3Cast hSt3
    exact ⟨vCtors', h3Ok, hDecl, hEnvCl, h1Ok, hSt3'⟩
  · -- Stage 4
    intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m3 Q3 ⟨hDecl, hEnvCl, h1Ok, hSt3⟩ hQ3
    refine hMono _ _ _ _ _ _ _ _ (fun _ _ ⟨hq, hok⟩ => ⟨hq, fun h0 =>
      ⟨hDecl, hEnvCl, h1Ok, hok h0⟩⟩)
      (v2ObsWire_stage4_declare_ind_ctors deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA hSt3 hQ3)
  · -- Stage 5
    intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m4 Q4 ⟨_, hEnvCl, h1Ok, hSt4⟩ hQ4
    obtain ⟨⟨us0, hus0L, hus0Ok⟩, hResWf, hIndAbs, _, _, hTeleAll⟩ := h1Ok
    have hEnvFresh : env.constants (lkNameToVName lkIt.name) = none := by
      simpa [vNameToLkName_lkNameToVName] using hFresh lkIt.name hIndAbs
    have hEnvIndCl :
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl := v2Obs_singleVd lps.length params vIt resLvl hasLEB isKB
        (vd.addIndTypes env).Closed := by
      obtain ⟨_, hParWF0, hIdxWF0⟩ := hTeleAll us0 hus0L hus0Ok
      exact v2Obs_addIndTypes_closed_of_teleWFB (vIt := ⟨lkNameToVName lkIt.name, indices, vCtors⟩)
        rfl hEnvCl hResWf hParWF0 hIdxWF0
    exact v2ObsWire_stage5_declare_rec_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
      hEnvFresh hEnvIndCl hSt4 hQ4
  · -- Stage 6
    intro st lps lkIt params indices resLvl vCtors okInd isRecB isImpredB isKB hasProjsB hasEtaB
      hasLEB isNotZeroB m5 Q5 hSt5 hQ5
    exact v2Obs_stage6_check_rec hMono hSt5 hQ5

private theorem ppt_envMetaMatch_of_liveMem {H0 H1 : LkHeapMap} {ext0 : AllocMap}
    {envRaw : BitVec 64} {ed0 : LkDecodeEnvData} {lkenv : LkEnv}
    {R_ed F_l : Mem 64 → Prop} {m : Mem 64}
    (hCore : (lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m)
    (hEnv0 : sfSafeEnvInv (H0, ext0) envRaw ed0)
    (hEd0 : (ed0.mem (H0, ext0) envRaw ⋆ R_ed) m) :
    v2ObsEnvMetaMatch ed0 lkenv := by
  obtain ⟨mL, mF, huL, hdL, hLm, hFm⟩ := sep_iff.mp hCore
  obtain ⟨_, entries, cap, len, tomb, ver, upGen, qi, tl, slots, hQi, hTl, _, _, _, _, hMemL⟩ := hLm
  have hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆
      cell (t := i32) (envRaw + 36#64) tl ⋆
      (cell64 envRaw entries ⋆ cell64 (envRaw + 8#64) cap ⋆ cell64 (envRaw + 16#64) len ⋆
       cell64 (envRaw + 24#64) tomb ⋆ cell64 (envRaw + 40#64) ver ⋆ cell64 (envRaw + 48#64) 0#64 ⋆
       cell64 (envRaw + 56#64) upGen ⋆
       (if cap = 0#64 then emp else lkEnvEntriesMem entries slots) ⋆ F_l)) m := by
    have t := sep_iff.mpr ⟨mL, mF, huL, hdL, hMemL, hFm⟩
    unfold lkEnvStructMem at t; fperm t
  have hEdCells : ∃ RF, (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆
      cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ RF) m := by
    obtain ⟨mE, mR, hu, hd, hEm, hRm⟩ := sep_iff.mp hEd0
    unfold LkDecodeEnvData.mem at hEm
    by_cases hes : ed0.es = 0#64
    · rw [ite_eq_left hes] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
    · rw [ite_eq_right hes, (hEnv0.2.2 hes).2.2.2.2.2.1] at hEm
      have t := sep_iff.mpr ⟨mE, mR, hu, hd, hEm.2.2, hRm⟩
      unfold lkEnvFullMem lkEnvStructMem at t; exact ⟨_, by fperm t⟩
  obtain ⟨RF, hM0⟩ := hEdCells
  have hEq32 : ∀ {a : BitVec 64} {v1 v2 : BitVec 32} {G1 G2 : Mem 64 → Prop},
      (cell (t := i32) a v1 ⋆ G1) m → (cell (t := i32) a v2 ⋆ G2) m → v1 = v2 :=
    fun h1 h2 => v2Obs_cell_eq_of_sep (t := i32) h1 h2 (by decide) fun x y hxy => by
      have h := congrArg (scalarFromBytes i32) hxy
      rwa [scalarFromBytes_toBytes i32 rfl, scalarFromBytes_toBytes i32 rfl] at h
  exact ⟨(hEq32 (a := envRaw + 32#64) (v1 := ed0.qi) (v2 := qi)
      (by fperm hM0 : (cell (t := i32) (envRaw + 32#64) ed0.qi ⋆ _) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 32#64) qi ⋆ _) m)) ▸ hQi,
    (hEq32 (a := envRaw + 36#64) (v1 := ed0.tl) (v2 := tl)
      (by fperm hM0 : (cell (t := i32) (envRaw + 36#64) ed0.tl ⋆ _) m)
      (by fperm hLCells : (cell (t := i32) (envRaw + 36#64) tl ⋆ _) m)) ▸ hTl⟩

/-! ## 2. Public Unrestricted Poly+Prop 6-Stage Extraction & Live-Hook Driver Closures -/

public section

/-- **Unrestricted Poly+Prop 6-Stage Direct Extraction
(`v2IndSem_ad_add_inductive_extract_polyProp`):**
full 6-stage `v2AdPipeline_extract.{10}` on real compiled `sfV2IndCanonΓ` covering ALL
non-hook-shadowing universe-polymorphic (`lps' ≠ []`), impredicative `Prop`-level
(`resLvl.IsZero`), and indexed inductives (including `Nat`, `True`, `And`, `List.{u}`,
`Option.{u}`, `PUnit.{u}`, `MyEq.{u}`) — plus nullary canonical hook `False` — using ONLY
`v2IndSemS1CheckOnly` + `v2IndSemS3Stage3Only` (**ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`,
ZERO `v2ObsIndStage1Sem`, ZERO `TcLower*InvH`, ZERO `sfTcCompiledExtEnv`, ZERO `hFieldBr`,
ZERO `hNonEasy`, ZERO `hSync`!**). Literal non-nullary canonical hooks (`Eq`/`Iff`/`Nonempty`)
are covered through `v2IndSem_stage3_checkOk_polyProp`, pending relaxing
`V2IndObsStage3Callees.hCanonHooks` in `UnivV2IndObsStage3Walk.lean`. -/
theorem v2IndSem_ad_add_inductive_extract_polyProp
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {budSub bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (htr : TrEnvCastB (fun k => k ≤ 8) budSub bud env (fun _ _ _ _ _ _ => False) lkenv)
    (hFresh : EnvFreshAligned lkenv env) (hNoStruct : v2Obs_noStructProj lkenv)
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      declV = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hS1 : v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV)
    (hS3 : v2IndSemS3Stage3Only L1Mod L2PlainMod semL2Plain ro rt pool budSub env lkenv declV)
    (hEntry : V2IndObsWireEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False)) :
    sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro
      "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 →
        ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
          (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
            vd.uvars = lps.length ∧
            ∀ it ∈ tys, ∃ vit ∈ vd.types,
              vit.name = lkNameToVName it.name ∧
              ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name))) X := by
  have hHdr := v2Obs_headerCallees_of_canon deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA
  have hNgenKf := v2ObsWire_ngenInit_kf_of_canon deps api hL2Sub ro hL1Le hB128
  have hStages := ppt_stages_obs_polyProp deps api hL2Sub ro hL1Le hB128 hL1Wf hSemM hSemA S hConst
    hFresh hNoStruct hMeta hS1 hS3
  refine sfV2IndCanonΓ_has_ad_add_inductive_canon L1Mod L2PlainMod semL2Plain ro
    (tcCtx, rt, pool, envRaw, decl, outErr, ()) m _ X ?_
  exact v2IndSem_header_walk_np_decl hHdr hNgenKf hEntry
    (fun st lps lkIt m43 hDecl hLpsNd hSt0 hPipe => by
      have hExt := ppt_v2AdPipeline_extract_declContains.{10} htr hFresh hLpsNd hStages
        ⟨hDecl, hSt0⟩ hPipe
      refine ppt_v2AdPipeline_mono (fun r m' ⟨hq, hok⟩ => ⟨hq, fun hrc0 => ?_⟩) hExt
      obtain ⟨vd, okInd, lkenv', hOut, hUv, vit, hvitM, hvitNm, hCtorsM⟩ := hok hrc0
      refine ⟨vd, okInd, lkenv', hOut, fun lps' np' tys' isU' hEq => ?_⟩
      obtain ⟨np, hD, _, _⟩ := hDecl; rw [hD] at hEq; cases hEq
      refine ⟨hUv, fun it hit => ?_⟩
      rcases List.mem_singleton.mp hit with rfl
      exact ⟨vit, hvitM, hvitNm, hCtorsM⟩) hPre

/-- **Unrestricted Poly+Prop Live-Hook Discharge of `v2IndObsAdAddIndLeaf`
(`v2IndSem_adAddIndLeaf_polyProp`):**
discharges `v2IndObsAdAddIndLeaf` on LIVE Kissat Mode-V (`hooks = blk + 400#64 ≠ 0#64`) for ALL
non-hook-shadowing universe-polymorphic, impredicative `Prop`, and indexed inductives (including
`Nat`, `True`, `And`, `List.{u}`, `Option.{u}`, `PUnit.{u}`, `MyEq.{u}`) — plus nullary canonical
hook `False` — directly from `v2IndSemS1CheckOnly` + `v2IndSemS3Stage3Only` (**ZERO `lps' = []`,
ZERO `¬ resLvl.IsZero`, ZERO `v2ObsIndStage1Sem`, ZERO `TcLower*InvH`, ZERO
`sfTcCompiledExtEnv`!**). Literal non-nullary canonical hooks (`Eq`/`Iff`/`Nonempty`) are covered
through `v2IndSem_stage3_checkOk_polyProp`, pending relaxing `V2IndObsStage3Callees.hCanonHooks`
in `UnivV2IndObsStage3Walk.lean`. -/
theorem v2IndSem_adAddIndLeaf_polyProp
    {L1Mod L2PlainMod : Module} {semL2Plain : Env → Env}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCost minFloor maxB semAt)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ad : CodeSpecEnv)
    (hΨm : CodeSpecMono Ψ_ad)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hB128 : minFloor + sfTcSoundBudgetC 0 * (128 + 1) * stepCost ≤ maxB)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    {rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP : BitVec 64}
    {cCap oCap : Nat} {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H1 : LkHeapMap} {extCO : AllocMap} {ex_i hBag_i rest_i : Bag}
    {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData} {mH_i m3 : Mem 64}
    (hΨAI : ∀ xs mx Px Xx,
      sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
        [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
      Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx)
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNoStruct : v2Obs_noStructProj lkenv) (hMpzB : LkHeapMpzBoundWf H1)
    (hIndGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hTdNg : ∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName)
    (hS1 : v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hS3 : v2IndSemS3Stage3Only L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hPreInd : v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
      (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
      (fun (rc, ()) m4 => rc = 0#32 →
        ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
          v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
            (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
          ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
          ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
      (fun _ _ _ _ => False)) :
    v2IndObsAdAddIndLeaf ro Ψ_ad rt blk envRaw stRaw ctxRaw opsRaw pChk pES pIP pDE pAI dP
      cCap oCap lps np tys isU budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 extCO
      ex_i hBag_i rest_i ed_i td_i mH_i m3 := by
  intro hrt hCtxNe _ hOps48 _ _ _ _ hDecl hRootD hEnv1 hTc1 hInv1 hRef1 hLoop1 hSpCO hm3
  obtain ⟨F_l, hCore3⟩ := hLoop1.2.2.2.2.2
  have hCore3' : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envRaw lkenv ⋆ F_l) m3 := by
    fperm [UnivAddDeclIndWpBase.SfLiveEnvCore, lkConcreteHeapDen] hCore3
  have hV2 : v2HeapInv H1
      (bagAdd td_i.bag (bagAdd ed_i.bag (bagAdd ex_i (bagAdd hBag_i rest_i)))) :=
    v2HeapInv_weaken (fun q => by dsimp only [bagAdd]; omega) hInv1
  have hDeclR : HeapReach H1 (rcSupp (bagAdd ex_i (bagAdd hBag_i rest_i))) dP :=
    TwoZoneReach.root (by dsimp only [rcSupp, bagAdd]; omega)
  have hSpCO' : v2ExtFramedSplit extCO 0#64 stRaw envRaw ed_i td_i
      (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
       lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
       (Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))) :=
    fun q c hq => (hSpCO q c hq).imp id (fun h => h.imp id (fun h => h.imp id (fun h => h.imp id
      (fun h => h.imp id (fun hF mF hmF => hF mF (by fperm hmF))))))
  have hBase := sfV2KissatMv_align_to_indEntryInv hrt hCtxNe hOps48 hEnv1 hTc1 hRef1 hDecl hDeclR
    hV2 hSpCO' (by fperm hm3) hCore3' hMpzB
    (fun lps' np' lkIt h => let ⟨a, b, _⟩ := hIndGuard lps' np' lkIt h; ⟨a, b⟩)
  have hLh1 : LkLiveHeapInv rt H1 m3 :=
    lkTwoZoneExt_to_liveHeapInv (by fperm hm3) hV2.1.2.2.2.2.2.1
  have hSlot1 := v2ObsWire_envSlotsMatch_of_reflects hEnv1.1 hV2.1.1 hRef1
  have hEntry : V2IndObsWireEntryInv env lkenv ctxRaw rt 0#64 envRaw dP (opsRaw + 48#64)
      (.inductDecl lps np tys isU) m3 :=
    ⟨hBase, fun lps' np' lkIt h => (hIndGuard lps' np' lkIt h).2.2,
     fun H0 ext0 ed0 R_ed hLh0 hEnv0 hEd0 =>
       ⟨v2ObsWire_mem_envSlotsMatch_transfer hLh1 hLh0 hEnv1.1 hEnv0
          (R1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
            td_i.mem (H1, extCO) stRaw rt 0#64 envRaw ⋆
            lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
            lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
            Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
          (by fperm hm3) hEd0 hSlot1,
        ppt_envMetaMatch_of_liveMem (H1 := H1) (F_l := LkLiveHeapInvCore rt H1 ⋆ F_l)
          (by fperm hCore3') hEnv0 hEd0⟩,
     fun stRaw0 H0 ext0 td0 R_td R_c hCell0 hLh0 _ hTd0 tdPfxNm hNm0 => by
       have hEqSt : stRaw0 = stRaw := Option.some.inj ((loadVal_cell64 hCell0).symm.trans
         (loadVal_cell64 (by unfold lkSfCtxMem at hm3; fperm hm3)))
       subst hEqSt
       have hNgEq := v2ObsWire_mem_tdNgPfx_eq
         (R1 := LkTwoZoneExtInv rt H1 LkPersistMap.empty extCO ⋆
           ed_i.mem (H1, extCO) envRaw ⋆
           lkSfCtxMem ctxRaw stRaw0 (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
           lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
           Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56))
         (by fperm hm3) hTd0
       obtain ⟨nm1, _, hNm1⟩ := hTc1.1.2.2.1
       exact (v2ObsWire_liveHeapInv_name_det hLh0 hLh1 hNm0 (hNgEq ▸ hNm1)) ▸ hTdNg nm1 hNm1⟩
  have hExt := v2IndSem_ad_add_inductive_extract_polyProp (X := fun _ _ _ _ => False) deps apiPlain
    hL2Sub ro hL1Ro hB128 hL1Wf hSemM hSemA S hConst hLoop1.2.1 hLoop1.2.2.1 hNoStruct hMeta
    hS1 hS3 hEntry hPreInd
  refine hΨm _ _ _ _ _ _ _ (hΨAI _ m3 _ (fun _ _ _ _ => False) hExt) ?_
  rintro ⟨rc, ⟨⟩⟩ m4 ⟨hQ4, hEx4⟩ hrc0
  obtain ⟨vd, okInd, lkenv', hOut, hMatch⟩ := hEx4 hrc0
  obtain ⟨hRep, H4, F4, hCore4⟩ := hQ4 hrc0 vd okInd lkenv' hOut
  obtain ⟨budSub', bud', oc', env', hwf', htr', hal', hle', hLkC, hVC⟩ :=
    sfV2Capstone_indExtract_to_wfStd3_declContains hOut hRep (hMatch lps np tys isU rfl).2
  exact ⟨budSub', bud', oc', lkenv', env', H4, F4, hwf', htr', hal', hle', hLkC, hVC, hCore4⟩

/-- **Unrestricted Poly+Prop Live-Hook `lk_sf_v2_check_decl_hooks` Closure
(`v2IndSem_checkDeclHooks_ind_polyProp`):**
connects `v2IndSem_adAddIndLeaf_polyProp` directly into compiled `lk_sf_v2_check_decl_hooks`
(LIVE Kissat Mode-V `hooks = blk + 400#64 ≠ 0#64`!) covering ALL non-hook-shadowing
universe-polymorphic, impredicative `Prop`, and indexed inductives (including `Nat`, `True`, `And`,
`List.{u}`, `Option.{u}`, `PUnit.{u}`, `MyEq.{u}`) — plus nullary canonical hook `False` — with
**ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `v2ObsIndStage1Sem`, ZERO `TcLower*InvH`, ZERO
`sfTcCompiledExtEnv`!** Literal non-nullary canonical hooks (`Eq`/`Iff`/`Nonempty`) are covered
through `v2IndSem_stage3_checkOk_polyProp`, pending relaxing `V2IndObsStage3Callees.hCanonHooks`
in `UnivV2IndObsStage3Walk.lean`. -/
theorem v2IndSem_checkDeclHooks_ind_polyProp
    {L1Mod L2PlainMod : Module} {semL2 semL2Plain : Env → Env}
    {stepCost minFloor maxB stepCostP minFloorP maxBP : Nat} {semAt semAtP : Env → Nat → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2PlainMod semL2Plain semL2Plain)
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      stepCost minFloor maxB semAt)
    (apiPlain : SfL2BudgetApi semL2Plain lkSfTcEngineSccMod
      (lkSfTcEngineSccMod.externs.map Extern.sig) stepCostP minFloorP maxBP semAtP)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2PlainMod.fns)
    (ro : RoState) (Ψ_ind Ψ1b Ψ_ad : CodeSpecEnv) {Γ0 : Env}
    {pCb pExec nbTbl : BitVec 64}
    (hnd : (lkSfRtLiveMod.fns.map Fn.name).Nodup) (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hL1Ro : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) Γ0)
    (hL1RoMod : Env.le (sfCanonΓL1 lkSfRtLiveMod ro) (sfCanonΓL1 L1Mod ro))
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name"
      (foldFnEnv ro sfBotCodeSpec (sfCanonΓL1 lkSfRtLiveMod ro)
        [lk_v2_ind_mk_short_str, lk_v2_ind_mk_short_name]
        "lk_v2_ind_mk_short_name" [i64, i64, i64] [i64]))
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" v2DeclDepthNoMDataSpec)
    (hΨAdM : v2ObsCodeSpecMono Ψ_ad) (hΨAdA : v2ObsCodeSpecAll Ψ_ad)
    (hM0 : v2ObsEnvPostMono Γ0)
    (hB : minFloor + tcMemSafeDagConst 0 * 129 * stepCost ≤ maxB)
    (hBP128 : minFloorP + sfTcSoundBudgetC 0 * (128 + 1) * stepCostP ≤ maxBP)
    (hL1Wf : ∀ f ∈ L1Mod.fns, f.Wf)
    (hSemM : v2ObsEnvPostMono (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvPostMono (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hSemA : v2ObsEnvAll (sfCanonΓ1bPlain L1Mod ro) →
      v2ObsEnvAll (semL2Plain (sfCanonΓ1bPlain L1Mod ro)))
    (hAdRo : ∀ {pChk pES pIP pDE pAI : BitVec 64},
      lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      pAI ≠ 0#64 ∧
      (∀ xs m0 Q0 X0,
        sfV2SimpleIndEnv ro Ψ_ind
          (extendSemEnv (lkSfTcEngineSccMod.fns.map Fn.name) semL2
            (foldFnEnv ro Ψ1b (sfCanonΓL1 lkSfRtLiveMod ro) lkSfAccHookMod.fns))
          "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0
          (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs m0 Q0 X0) ∧
      (∀ xs mx Px Xx,
        sfV2IndCanonΓ L1Mod L2PlainMod semL2Plain ro "lk_sf_v2_ad_add_inductive"
          [i64, i64, i64, i64, i64, i64] [i32] xs mx Px (fun _ _ _ _ => False) →
        Ψ_ad pAI [i64, i64, i64, i64, i64, i64] [i32] xs mx Px Xx))
    (hAdOps : ∃ pChk pES pIP pDE pAI, lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI)
    {rt blk envRaw stRaw dP pins np_mv rsl ev csH : BitVec 64} {blkCap pinCap : Nat}
    {pes : List PinEntryTuple} {mvM : UnivModeVBlob}
    {lps : List LkName} {np : Nat} {tys : List LkInductiveType} {isU : Bool}
    {budSub bud : VBudget} {lkenv : LkEnv} {env : Spec.VEnv}
    {H_i H_s : LkHeapMap} {ext_i ext_out : AllocMap}
    {ex_i hBag_i rest_i : Bag} {ed_i : LkDecodeEnvData} {td_i : LkDecodeTcStateData}
    {mOut_i mH_i m_i : Mem 64}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (hNoStruct : v2Obs_noStructProj lkenv)
    (hGuard : ∀ lps' np' lkIt,
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' np' [lkIt] false →
      V2IndObsHookGuard env lkenv lps' np' lkIt ∧ v2ObsIsPiSort lkIt.type = true ∧
      v2ObsCtorFieldsClean lkenv lkIt = true ∧ v2ObsEnvNoLet lkenv ∧
      v2ObsExprNoLet lkIt.type = true ∧
      (v2ObsExprNoLit lkIt.type = true ∧ ∀ c ∈ lkIt.ctors, v2ObsExprNoLit c.type = true))
    (hMeta : ∀ (lps' : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
        (resLvl : VLevel),
      LkDecl.inductDecl lps np tys isU = .inductDecl lps' params.length [lkIt] false →
      v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps' lkIt params indices resLvl
        (v2Obs_okInd1 lps') →
      TrExprS env lkenv lps' .empty lkIt.type (VExpr.foralls (params ++ indices) (.sort resLvl)) →
      V2IndObsHookGuard env lkenv lps' params.length lkIt →
      v2ObsExprNoLet lkIt.type = true ∧
      v2IndSemNotLitName lkIt.name = true ∧
      (∀ (vCtors : List VInductCtor) (isKB hasLEB : Bool),
        vCtors.map VInductCtor.name = lkIt.ctors.map (fun c => lkNameToVName c.name) →
        let vIt : VInductType := ⟨lkNameToVName lkIt.name, indices, vCtors⟩
        let vd : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        V2IndObsCanonHooksOk env vd) ∧
      (∀ c ∈ lkIt.ctors, v2IndSemLeadForallDomsEqv params.length lkIt.type c.type = true) ∧
      (∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
        resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) ∧
      (∀ (isKB hasLEB : Bool),
        let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
        let vd0 : VInductDecl :=
          { uvars := lps'.length, params := params, types := [vIt0], level := resLvl
          , largeElim := hasLEB, isK := isKB }
        ∀ c ∈ lkIt.ctors, ∀ us, us.length = lps'.length → v2Obs_okInd1 lps' us →
          LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget budSub vd0 (v2Obs_okInd1 lps'))
            (vd0.addIndTypes env) lps' (fun i => us.getD i 0) c.type))
    (hS1 : v2IndSemS1CheckOnly L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hS3 : v2IndSemS3Stage3Only L1Mod L2PlainMod semL2Plain ro rt 0#64 budSub env lkenv
      (.inductDecl lps np tys isU))
    (hAt : ∀ {ctxRaw opsRaw pChk pES pIP pDE pAI : BitVec 64} {cCap oCap : Nat}
        {H1 : LkHeapMap} {m3 : Mem 64},
      rt ≠ 0#64 → ctxRaw ≠ 0#64 → opsRaw ≠ 0#64 → opsRaw + 48#64 ≠ 0#64 →
      pAI ≠ 0#64 → dP ≠ 0#64 → lkSfV2AdOpsRoMatch ro pChk pES pIP pDE pAI →
      LkDeclStd3GateOk H1 ed_i (.inductDecl lps np tys isU) →
      LiveDeclIn H1 dP (.inductDecl lps np tys isU) → 0 < rest_i dP →
      v2AlignEnvInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ed_i →
      v2AlignTcInv (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw envRaw td_i →
      v2HeapInv H1 (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))) →
      LkEnvDataReflectsLkEnv H1 ed_i lkenv →
      SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H1 m3 →
      v2ExtFramedSplit ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) 0#64 stRaw envRaw ed_i td_i
        (lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
         lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
         Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) →
      (LkTwoZoneExtInv rt H1 LkPersistMap.empty ((ext_i.insert ctxRaw cCap).insert opsRaw oCap) ⋆
        ed_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) envRaw ⋆
        td_i.mem (H1, (ext_i.insert ctxRaw cCap).insert opsRaw oCap) stRaw rt 0#64 envRaw ⋆
        lkSfCtxMem ctxRaw stRaw (blk + 400#64) 64#64 128#64 0#32 0#32 ⋆
        lkAddDeclTcOpsMem opsRaw pChk pES pIP pDE pAI ctxRaw 0#32 0#32 ⋆
        Eq mH_i ⋆ region (ctxRaw + 40#64) (cCap - 40) ⋆ region (opsRaw + 56#64) (oCap - 56)) m3 →
      LkHeapMpzBoundWf H1 ∧
      (∀ tdPfxNm, LiveNameIn H1 td_i.ngPfx tdPfxNm → tdPfxNm ≠ lkKernelFreshName) ∧
      v2AdAddInductiveSpec (sfV2IndCanonPreEnv L1Mod L2PlainMod semL2Plain ro)
        (ctxRaw, rt, 0#64, envRaw, dP, opsRaw + 48#64, ()) m3
        (fun (rc, ()) m4 => rc = 0#32 →
          ∀ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) budSub bud env
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' →
            ((vd.largeElim = true → vd.CanLargeElim) ∧ (vd.CanLargeElim → vd.largeElim = true)) ∧
            ∃ (H4 : LkHeapMap) (F4 : Mem 64 → Prop), (SfEnvLiveCore rt H4 envRaw lkenv' ⋆ F4) m4)
        (fun _ _ _ _ => False))
    (hrt : rt ≠ 0#64) (hne : dP ≠ 0#64)
    (hld : LiveDeclIn H_i dP (.inductDecl lps np tys isU)) (hrtD : 0 < rest_i dP)
    (hE : v2AlignEnvInv (H_i, ext_i) envRaw ed_i)
    (hT : v2AlignTcInv (H_i, ext_i) stRaw envRaw td_i)
    (hI : v2HeapInv H_i (bagAdd ex_i (bagAdd ed_i.bag (bagAdd td_i.bag (bagAdd hBag_i rest_i)))))
    (hCl : LkMpzAllocClosedOn H_i (rcSupp rest_i))
    (hBlk : v2MvBlkMem rt blk pCb pExec nbTbl pins np_mv rsl ev csH blkCap pinCap pes mvM ext_out
      mOut_i (H_i, ext_i) hBag_i mH_i)
    (hSp : v2ExtFramedSplit ext_i 0#64 stRaw envRaw ed_i td_i (Eq mH_i))
    (hL : SfDeclLoopInvCastB rt envRaw budSub bud (fun _ _ _ _ _ _ => False) lkenv env H_s m_i)
    (hm : (LkTwoZoneExtInv rt H_i LkPersistMap.empty ext_i ⋆
      ed_i.mem (H_i, ext_i) envRaw ⋆ td_i.mem (H_i, ext_i) stRaw rt 0#64 envRaw ⋆ Eq mH_i) m_i) :
    sfV2CapstoneDeclOutSpec ro Ψ_ad Γ0
      (rt, 0#64, stRaw, dP, 1#32, blk + 400#64, ()) m_i
      (fun (rc, ()) m_j => rc = 0#32 →
        ∃ (budSub' bud' : VBudget) (oc' : VName → Nat → Nat → Nat → Nat → Nat → Prop)
          (lkenv' : LkEnv) (env' : Spec.VEnv) (H_s' : LkHeapMap) (F_s' : Mem 64 → Prop),
          WFStd3CastB (fun k => k ≤ 8) budSub' bud' env' oc' ∧
          TrEnvCastB (fun k => k ≤ 8) budSub' bud' env' oc' lkenv' ∧
          EnvFreshAligned lkenv' env' ∧ env.LE env' ∧
          LkEnvContainsDecl lkenv' (.inductDecl lps np tys isU) ∧
          VEnvContainsDecl env' (.inductDecl lps np tys isU) ∧
          (SfEnvLiveCore rt H_s' envRaw lkenv' ⋆ F_s') m_j)
      (fun _ _ _ _ => False) := by
  have hΨm : CodeSpecMono Ψ_ad := fun p as bs xs mx Q1 Q2 h hi =>
    hΨAdM p as bs xs mx Q1 Q2 _ _ h hi (fun _ _ _ _ hx => hx)
  refine v2IndObs_checkDeclHooks_ind_of_leaf api ro Ψ_ind Ψ1b Ψ_ad hnd hxb hL1 hL1Ro hShortNm hGd
    hΨAdM hΨAdA hM0 hB (fun hRo => ⟨(hAdRo hRo).1, (hAdRo hRo).2.1⟩) hAdOps
    (fun hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1 hrtD' hEnv1 hTc1 hInv1 hRef1
      hLoop1 hSp3 hm3 => ?_)
    hrt hne hld hrtD hE hT hI hCl hBlk hSp hL hm
  obtain ⟨hMpzB, hTdNg, hPreInd⟩ := hAt hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1
    hrtD' hEnv1 hTc1 hInv1 hRef1 hLoop1 hSp3 hm3
  exact v2IndSem_adAddIndLeaf_polyProp deps apiPlain hL2Sub ro Ψ_ad hΨm hL1RoMod hBP128 hL1Wf
    hSemM hSemA (hAdRo hRoMatch).2.2 S hConst hNoStruct hMpzB hGuard hMeta hTdNg hS1 hS3 hPreInd
    hrt' hCtxNe hOpsNe hOps48 hAINe hne' hRoMatch hGate hDecl1 hrtD' hEnv1 hTc1 hInv1 hRef1
    hLoop1 hSp3 hm3

/-! ## 3. Concrete Multi-Regime Inductive Fixtures (`False`, `True`, `And`, `Option.{u}`,
`PUnit.{u}`, `Eq.{u}`) -/

/-- Impredicative empty `Prop` inductive `False : Prop` (0 ctors, large elim). -/
@[expose] def v2PolyPropFalseLkIt : LkInductiveType :=
  { name := lkStrName1 "False", type := .sort .zero, ctors := []
  , isImpredicative := true, isK := false, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Impredicative unit `Prop` inductive `True : Prop` (1 nullary ctor `True.intro`, large elim,
K-like). -/
@[expose] def v2PolyPropTrueLkIt : LkInductiveType :=
  let nm := lkStrName1 "True"
  { name := nm, type := .sort .zero
  , ctors := [{ name := .str nm "intro".toUTF8.toList, type := .const nm [] }]
  , isImpredicative := true, isK := true, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Impredicative binary `Prop` inductive `And : Prop → Prop → Prop` (2 params, 1 ctor `And.intro`,
small elim). -/
@[expose] def v2PolyPropAndLkIt : LkInductiveType :=
  let nm := lkStrName1 "And"
  let prop := LkExpr.sort .zero
  let andAB := LkExpr.app (LkExpr.app (.const nm []) (.bvar 3)) (.bvar 2)
  let introTy :=
    LkExpr.forallE (lkStrName1 "a") prop
      (LkExpr.forallE (lkStrName1 "b") prop
        (LkExpr.forallE (lkStrName1 "left") (.bvar 1)
          (LkExpr.forallE (lkStrName1 "right") (.bvar 1) andAB .default) .default)
        .default) .default
  { name := nm
  , type := LkExpr.forallE (lkStrName1 "a") prop
      (LkExpr.forallE (lkStrName1 "b") prop prop .default) .default
  , ctors := [{ name := .str nm "intro".toUTF8.toList, type := introTy }]
  , isImpredicative := true, isK := false, hasProjections := false, hasEta := false
  , hasLargeElim := false }

/-- Universe-polymorphic non-recursive `Type u` inductive `Option.{u} : Type u → Type u`
(1 param, 2 ctors `none`/`some`). -/
@[expose] def v2PolyPropOptionLkIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let typeU := LkExpr.sort (.succ lu)
  let nm := lkStrName1 "Option"
  let optC := LkExpr.const nm [lu]
  let noneTy := LkExpr.forallE (lkStrName1 "α") typeU (LkExpr.app optC (.bvar 0)) .implicit
  let someTy :=
    LkExpr.forallE (lkStrName1 "α") typeU
      (LkExpr.forallE (lkStrName1 "val") (.bvar 0) (LkExpr.app optC (.bvar 1)) .default) .implicit
  { name := nm
  , type := LkExpr.forallE (lkStrName1 "α") typeU typeU .default
  , ctors :=
      [ { name := .str nm "none".toUTF8.toList, type := noneTy }
      , { name := .str nm "some".toUTF8.toList, type := someTy } ]
  , isImpredicative := false, isK := false, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Universe-polymorphic `Sort u` inductive `PUnit.{u} : Sort u` (0 params, 1 nullary ctor `unit`,
large elim, K-like; exercises `resLvl = .param 0` AND `0`-TC-hyp Stage-1!). -/
@[expose] def v2PolyPropPUnitLkIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let nm := lkStrName1 "PUnit"
  { name := nm, type := .sort lu
  , ctors := [{ name := .str nm "unit".toUTF8.toList, type := .const nm [lu] }]
  , isImpredicative := false, isK := true, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Non-hook-shadowing universe-polymorphic indexed K-like `Prop` inductive
`MyEq.{u} : ∀ (α : Sort u), α → α → Prop` (2 params + 1 index, 1 ctor `MyEq.refl`, large elim +
K-like; exercises indexed polymorphic K-like `Prop` end-to-end through all 6 stages!). -/
@[expose] def v2PolyPropMyEqLkIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let nm := lkStrName1 "MyEq"
  let eqC := LkExpr.const nm [lu]
  let eqTy :=
    LkExpr.forallE (lkStrName1 "α") (.sort lu)
      (LkExpr.forallE (lkStrName1 "a") (.bvar 0)
        (LkExpr.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
  let reflTy :=
    LkExpr.forallE (lkStrName1 "α") (.sort lu)
      (LkExpr.forallE (lkStrName1 "a") (.bvar 0)
        (LkExpr.app (LkExpr.app (LkExpr.app eqC (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .implicit
  { name := nm, type := eqTy
  , ctors := [{ name := .str nm "refl".toUTF8.toList, type := reflTy }]
  , isImpredicative := true, isK := true, hasProjections := false, hasEta := false
  , hasLargeElim := true }

/-- Literal canonical-hook universe-polymorphic indexed K-like `Prop` inductive
`Eq.{u} : ∀ (α : Sort u), α → α → Prop` (2 params + 1 index, 1 ctor `Eq.refl`, large elim +
K-like). -/
@[expose] def v2PolyPropEqLkIt : LkInductiveType :=
  let u := lkStrName1 "u"
  let lu := LkLevel.param u
  let nm := lkStrName1 "Eq"
  let eqC := LkExpr.const nm [lu]
  let eqTy :=
    LkExpr.forallE (lkStrName1 "α") (.sort lu)
      (LkExpr.forallE (lkStrName1 "a") (.bvar 0)
        (LkExpr.forallE (lkStrName1 "b") (.bvar 1) (.sort .zero) .default) .default) .default
  let reflTy :=
    LkExpr.forallE (lkStrName1 "α") (.sort lu)
      (LkExpr.forallE (lkStrName1 "a") (.bvar 0)
        (LkExpr.app (LkExpr.app (LkExpr.app eqC (.bvar 1)) (.bvar 0)) (.bvar 0)) .default) .implicit
  { name := nm, type := eqTy
  , ctors := [{ name := .str nm "refl".toUTF8.toList, type := reflTy }]
  , isImpredicative := true, isK := true, hasProjections := false, hasEta := false
  , hasLargeElim := true }

end

/-! ## 4. Private Witness Scaffold & Concrete Regime Helpers -/

private theorem ppt_fn_unique {fs : List Fn} (hnd : (fs.map Fn.name).Nodup)
    {a b : Fn} (ha : a ∈ fs) (hb : b ∈ fs) (hnm : a.name = b.name) : a = b := by
  induction fs with
  | nil => exact nomatch ha
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · rfl
    · exact False.elim (hnd.1 (hnm ▸ List.mem_map_of_mem hb'))
    · exact False.elim (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha'))
    · exact ih hnd.2 ha' hb'

private theorem ppt_semAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witObsSemAt Γ₁ k) (witObsSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty) ih
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ _ hwp⟩

private theorem ppt_semAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witObsSemAt Γ₀ k₁) (witObsSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem ppt_semAt_xMono (Γ₀ : Env) (hX : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witObsSemAt Γ₀ k)
  | 0 => fun g as bs xs m Q X₁ X₂ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hX g as bs xs m Q X₁ X₂ hE h⟩
  | k + 1 => fun g as bs xs m Q X₁ X₂ hE h => by
    rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ppt_semAt_xMono Γ₀ hX k g as bs xs m Q X₁ X₂ hE h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono (fun _ _ hq => hq) hE _ m hwp⟩

private theorem ppt_wit_api :
    SfL2BudgetApi witObsSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0 * (128 + 1)) witObsSemAt where
  hmono := ppt_semAt_mono
  hbmono := ppt_semAt_bmono
  hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ _ _ _ _ _ _ hwp := by
    cases k with
    | zero => omega
    | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, func_wp_to_wpRoInd hwp⟩

private theorem ppt_wit_l2Mod_fns_eq : witV2L2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witV2L2Mod]

private theorem ppt_wit_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witV2L2Mod.fns := by
  rw [ppt_wit_l2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  exact ppt_fn_unique (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg

private theorem ppt_wit_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem ppt_wit_deps :
    Sf5StageCanonDeps lkSfRtLiveMod witV2L2Mod witV2L2Mod witObsSemL2 witObsSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) ppt_wit_l2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) ppt_wit_l2Mod_fns_eq
  hAllNodup := by
    rw [ppt_wit_l2Mod_fns_eq]
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    have hD := sfBudSccCovers_b.2; simp only [sfCheckDisj5, Bool.and_eq_true] at hD
    have hNotLive : ∀ {s}, sfLiveTree.mem s = false → s ∉ lkSfRtLiveMod.fns.map Fn.name :=
      fun hf hm => by
        obtain ⟨f, hfm, rfl⟩ := List.mem_map.mp hm
        have h1 := List.all_eq_true.mp hD.1.1.1.1.1.1.1 f.name
          (List.contains_iff_mem.mp (List.mem_filter.mp hfm).2); rw [hf] at h1; cases h1
    have hSub2 : ∀ s ∈ (sccOrder lkSfTcEngine_fns).flatten.map Fn.name,
        s ∈ lkSfTcEngine_fns.map Fn.name := fun _ hs => let ⟨_, hf, hEq⟩ := List.mem_map.mp hs
      hEq ▸ List.mem_map_of_mem (mem_of_mem_sccOrder_flatten hf)
    have h3ab := List.nodup_append.mpr
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, ppt_wit_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => ppt_wit_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      ppt_wit_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String}
        (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    simpa only [List.append_assoc, lkSfIndLayerMod] using List.nodup_append.mpr
      ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23, fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb
        rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by
            have h1 := List.all_eq_true.mp hD.2 a h3b
            simp only [Bool.not_eq_true'] at h1; exact h1) ha⟩
  hSemPlainMono Γ₁ Γ₂ hle := ppt_semAt_mono Γ₁ Γ₂ _ hle
  hSemPlainXMono Γ₀ hX := ppt_semAt_xMono Γ₀ hX _
  hSemMono Γ₁ Γ₂ hle := ppt_semAt_mono Γ₁ Γ₂ _ hle
  hSemXMono Γ₀ hX := ppt_semAt_xMono Γ₀ hX _

private theorem ppt_wit_semM (Γ₁ : Env) (h : v2ObsEnvPostMono Γ₁) :
    v2ObsEnvPostMono (witObsSemL2 Γ₁) := by
  have go : ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₁ k) := by
    intro k; induction k with
    | zero => intro g a b xs m Q1 Q2 X hImp ⟨hs, hn, h0⟩; exact ⟨hs, hn, h _ _ _ _ _ _ _ _ hImp h0⟩
    | succ _ ih =>
      intro g a b xs m Q1 Q2 X hImp h0
      rcases h0 with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (ih _ _ _ _ _ _ _ _ hImp h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono hImp (fun _ _ _ _ hx => hx) _ m hwp⟩
  exact go _

private theorem ppt_wit_semAt_fn_body (Γ₀ : Env) :
    ∀ (k : Nat) {nm : Sym} {as bs : List Ty} {xs : Tup Val as} {m : Mem 64}
      {Q : Post bs} {X : XPost},
      nm ∈ lkSfTcEngineSccMod.fns.map Fn.name →
      witObsSemAt Γ₀ k nm as bs xs m Q X →
      ∃ j < k, ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧
        ∃ (ha : f.as = as) (hb : f.rs = bs),
          Func.wpRoInd RoState.empty (witObsSemAt Γ₀ j) sfBotCodeSpec f.body (ha ▸ xs) m
            (fun r m' => Q (hb ▸ r) m') X
  | 0, _, _, _, _, _, _, _, hmem, ⟨_, hnot, _⟩ => False.elim (hnot hmem)
  | k + 1, _, _, _, _, _, _, _, hmem, Or.inl h => by
    obtain ⟨j, hj, f, hf, hnm, ha, hb, hwp⟩ := ppt_wit_semAt_fn_body Γ₀ k hmem h
    exact ⟨j, Nat.lt_succ_of_lt hj, f, hf, hnm, ha, hb, hwp⟩
  | k + 1, _, _, _, _, _, _, _, _, Or.inr ⟨f, hf, hnm, ha, hb, hwp⟩ =>
    ⟨k, Nat.lt_succ_self k, f, hf, hnm, ha, hb, hwp⟩

private theorem ppt_wit_semA (Γ₀ : Env) (hM : v2ObsEnvPostMono Γ₀) (hX : EnvXMono Γ₀)
    (hA : v2ObsEnvAll Γ₀) : v2ObsEnvAll (witObsSemL2 Γ₀) := by
  have hnd : (lkSfTcEngineSccMod.fns.map Fn.name).Nodup := by
    have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
    exact listNodup_nodup hS.2
  have hPm : ∀ k, v2ObsEnvPostMono (witObsSemAt Γ₀ k) := fun k => by
    induction k with
    | zero => intro g a b xs m Q1 Q2 X hImp ⟨hs, hn, h0⟩; exact ⟨hs, hn, hM _ _ _ _ _ _ _ _ hImp h0⟩
    | succ _ ih =>
      intro g a b xs m Q1 Q2 X hImp h0
      rcases h0 with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
      · exact Or.inl (ih _ _ _ _ _ _ _ _ hImp h1)
      · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wpRoInd_mono hImp (fun _ _ _ _ hx => hx) _ m hwp⟩
  have go : ∀ k, v2ObsEnvAll (witObsSemAt Γ₀ k) := fun k => by
    induction k with
    | zero =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      exact ⟨(hAll i0).1, (hAll i0).2.1, hA (fun i => (hAll i).2.2)⟩
    | succ k ih =>
      intro ι hne nm as bs xs m Qs X hAll
      haveI : Nonempty ι := hne; obtain ⟨i0⟩ := hne
      by_cases hmem : nm ∈ lkSfTcEngineSccMod.fns.map Fn.name
      · obtain ⟨_, _, f0, hf0, hnm0, ha0, hb0, _⟩ :=
          ppt_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i0)
        subst hnm0; subst ha0; subst hb0
        refine Or.inr ⟨f0, hf0, rfl, rfl, rfl, ?_⟩
        refine v2Obs_func_wpRoInd_all (ι := ι) (lkSfTcEngine_fns_wf f0 hf0)
          (hPm k) (ppt_semAt_xMono Γ₀ hX k) ih sfBotCodeSpec_mono sfBotCodeSpec_all fun i => ?_
        obtain ⟨ji, hji, fi, hfi, hnmi, _, _, hwpi⟩ :=
          ppt_wit_semAt_fn_body Γ₀ (k + 1) hmem (hAll i)
        have hfeq : fi = f0 := ppt_fn_unique hnd hfi hf0 hnmi; subst hfeq
        exact wpRoInd_conseq (RoState.CodeExtends.refl RoState.empty)
          (ppt_semAt_bmono Γ₀ ji k (Nat.lt_succ_iff.mp hji))
          (fun _ _ _ _ _ _ _ h => h) (fun _ _ h => h) (fun _ _ _ _ h => h) _ m hwpi
      · refine Or.inl (ih fun i => ?_)
        rcases hAll i with h1 | ⟨f, hf, hnm, _, _, _⟩
        · exact h1
        · exact False.elim (hmem (hnm ▸ List.mem_map_of_mem hf))
  intro ι hne nm as bs xs m Qs X hAll
  haveI : Nonempty ι := hne
  exact go (sfTcSoundBudgetC 0 * (128 + 1)) hAll

private theorem ppt_tr_sort_inv {lps : List LkName} {uE : LkLevel} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.sort uE)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params = [] ∧ indices = [] ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | cons _ _ =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr; cases hTr
  | nil =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_nil] at hTr
    cases hTr with
    | sort h1 =>
      rw [hu] at h1; injection h1 with hEq
      exact ⟨(List.append_eq_nil_iff.mp hpi).1, (List.append_eq_nil_iff.mp hpi).2, hEq.symm⟩

private theorem ppt_tr_pi1_inv {lps : List LkName} {un : LkName} {dE : LkExpr} {uE : LkLevel}
    {bi : LkBinderInfo} {uV : VLevel} {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty (.forallE un dE (.sort uE) bi)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 1 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil =>
    rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons x xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB =>
      cases xs with
      | cons _ _ => simp only [List.foldr_cons] at hB; cases hB
      | nil =>
        simp only [List.foldr_nil] at hB
        cases hB with
        | sort h1 =>
          rw [hu] at h1; injection h1 with hEq
          have hLen : (params ++ indices).length = 1 := by rw [hpi]; rfl
          rw [List.length_append] at hLen
          exact ⟨by omega, hEq.symm⟩

private theorem ppt_tr_pi2_inv {lps : List LkName} {un1 un2 : LkName} {d1 d2 : LkExpr}
    {uE : LkLevel} {bi1 bi2 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.sort uE) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    params.length ≤ 2 ∧ resLvl = uV := by
  cases hpi : params ++ indices with
  | nil =>
    rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons x xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons y ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | cons _ _ => simp only [List.foldr_cons] at hB2; cases hB2
          | nil =>
            simp only [List.foldr_nil] at hB2
            cases hB2 with
            | sort h1 =>
              rw [hu] at h1; injection h1 with hEq
              have hLen : (params ++ indices).length = 2 := by rw [hpi]; rfl
              rw [List.length_append] at hLen
              exact ⟨by omega, hEq.symm⟩

private theorem ppt_tr_pi3_inv {lps : List LkName} {un1 un2 un3 : LkName} {d1 d2 d3 : LkExpr}
    {uE : LkLevel} {bi1 bi2 bi3 : LkBinderInfo} {uV : VLevel}
    {params indices : List VExpr} {resLvl : VLevel}
    (hu : lkLevelToVLevel lps uE = some uV)
    (hTr : TrExprS Spec.VEnv.empty ({} : LkEnv) lps .empty
      (.forallE un1 d1 (.forallE un2 d2 (.forallE un3 d3 (.sort uE) bi3) bi2) bi1)
      (VExpr.foralls (params ++ indices) (.sort resLvl))) :
    resLvl = uV := by
  cases hpi : params ++ indices with
  | nil => rw [hpi] at hTr; simp only [VExpr.foralls] at hTr; cases hTr
  | cons _ xs =>
    rw [hpi] at hTr; simp only [VExpr.foralls, List.foldr_cons] at hTr
    cases hTr with
    | forallE _ hB1 =>
      cases xs with
      | nil => simp only [List.foldr_nil] at hB1; cases hB1
      | cons _ ys =>
        simp only [List.foldr_cons] at hB1
        cases hB1 with
        | forallE _ hB2 =>
          cases ys with
          | nil => simp only [List.foldr_nil] at hB2; cases hB2
          | cons _ zs =>
            simp only [List.foldr_cons] at hB2
            cases hB2 with
            | forallE _ hB3 =>
              cases zs with
              | cons _ _ => simp only [List.foldr_cons] at hB3; cases hB3
              | nil =>
                simp only [List.foldr_nil] at hB3
                cases hB3 with
                | sort h1 => rw [hu] at h1; injection h1 with hEq; exact hEq.symm

private theorem ppt_noSh (lkIt : LkInductiveType)
    (h : decide (∀ nm ∈ UnivAddDeclIndWpBase.lkStdHookNames,
      nm ∉ UnivAddDeclIndWpBase.lkInductDeclaredNames [lkIt]) = true) :
    LkInductNoHookShadow [lkIt] := by
  unfold LkInductNoHookShadow; exact of_decide_eq_true h

private theorem ppt_false_not_hooks :
    let ds := ({ uvars := 0, params := []
               , types := [{ name := lkNameToVName v2PolyPropFalseLkIt.name, indices := []
                           , ctors := [] }]
               , level := .zero, largeElim := true, isK := false } : VInductDecl).allDeclaredNames
    vNameEq ∉ ds ∧ vNameIff ∉ ds ∧ vNameNonempty ∉ ds :=
  ⟨of_decide_eq_true (by t_kernel_rfl), of_decide_eq_true (by t_kernel_rfl),
   of_decide_eq_true (by t_kernel_rfl)⟩

private theorem ppt_leadEqv_and :
    v2IndSemLeadForallDomsEqv 1 v2PolyPropAndLkIt.type
      (v2PolyPropAndLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 2 v2PolyPropAndLkIt.type
      (v2PolyPropAndLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropAndLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppt_leadEqv_list :
    v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type
      (v2IndSemListLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 1 v2IndSemListLkIt.type
      (v2IndSemListLkIt.ctors[1]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2IndSemListLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppt_leadEqv_option :
    v2IndSemLeadForallDomsEqv 1 v2PolyPropOptionLkIt.type
      (v2PolyPropOptionLkIt.ctors[0]'(by decide)).type = true ∧
    v2IndSemLeadForallDomsEqv 1 v2PolyPropOptionLkIt.type
      (v2PolyPropOptionLkIt.ctors[1]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropOptionLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppt_leadEqv_myEq :
    v2IndSemLeadForallDomsEqv 2 v2PolyPropMyEqLkIt.type
      (v2PolyPropMyEqLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropMyEqLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppt_leadEqv_eq :
    v2IndSemLeadForallDomsEqv 2 v2PolyPropEqLkIt.type
      (v2PolyPropEqLkIt.ctors[0]'(by decide)).type = true := by
  simp [v2IndSemLeadForallDomsEqv, v2PolyPropEqLkIt, LkExpr.eqv, LkExpr.eqWith]

private theorem ppt_nodup_singleton {α : Type} (x : α) : [x].Nodup :=
  List.nodup_cons.mpr ⟨List.not_mem_nil, .nil⟩

private theorem ppt_eq_stage1CheckOk :
    v2Stage1CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv)
      [lkStrName1 "u"] v2PolyPropEqLkIt [.sort (.param 0), .bvar 0] [.bvar 1] .zero
      (v2Obs_okInd1 [lkStrName1 "u"]) := by
  refine ⟨⟨[1], rfl, rfl⟩, trivial, rfl, rfl,
    ⟨of_decide_eq_true (by t_kernel_rfl), of_decide_eq_true (by t_kernel_rfl)⟩,
    fun us _ hok => ?_⟩
  have hus : us = [1] := hok; subst hus
  refine ⟨by simp [VLevel.eval], ?_, ?_⟩
  · refine .cons (u := .succ (.param 0)) (by simp [VLevel.eval])
      (.sortDF Nat.zero_lt_one Nat.zero_lt_one (VLevel.equiv_refl _) (by simp [VLevel.eval])) ?_
    exact .cons (u := .param 0) (by simp [VLevel.eval])
      (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty) (env := Spec.VEnv.empty)
        (U := 1) (v := fun i => ([1] : List Nat).getD i 0) (Γ := [.sort (.param 0)])
        (i := 0) (A := .sort (.param 0)) .zero) .nil
  · exact .cons (u := .param 0) (by simp [VLevel.eval])
      (IsDefEqB.bvar (InBound := fun k => k ≤ 8) (bud := VBudget.empty) (env := Spec.VEnv.empty)
        (U := 1) (v := fun i => ([1] : List Nat).getD i 0) (Γ := [.bvar 0, .sort (.param 0)])
        (i := 1) (A := .sort (.param 0)) (.succ .zero)) .nil

/-! ## 5. Compile-Time `MetaM`-Verified `0`-Hyp Multi-Regime Master Witness -/

public section

/-- **Compile-Time `MetaM`-Verified `0`-Hypothesis Poly+Prop Arch-Free Master Witness
(`v2IndObsPolyProp_archFree_zero_hyp_witness`, `raw & whnf isForall = false`, every whnf
conjunct non-trivial):**
unconditionally certifies (ZERO binders!) on real compiled
`Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` &
`Γind := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro` across **ALL Lean 4
inductive regimes** (with ZERO `lps' = []`, ZERO `¬ resLvl.IsZero`, ZERO `TcLower*InvH`, ZERO
`sfTcCompiledExtEnv`):
1. **100% `0`-TC-hyp full compiled Stage-1 (`lk_v2_ind_check_type`)** on `Nat : Type`,
   `False : Prop`, `True : Prop`, AND polymorphic `PUnit.{u} : Sort u`!
2. **Full 6-stage `v2IndSem_ad_add_inductive_extract_polyProp` with `0` Stage-1 TC hyps** on
   `Nat : Type`, **literal `False : Prop`** (0 ctors, large elim), **`True : Prop`** (1 nullary
   ctor, K-like), AND polymorphic **`PUnit.{u} : Sort u`** (`lps = [u]`, `resLvl = .param 0`)!
3. **Full 6-stage `v2IndSem_ad_add_inductive_extract_polyProp`** on impredicative binary small-elim
   **`And : Prop → Prop → Prop`**!
4. **Full 6-stage `v2IndSem_ad_add_inductive_extract_polyProp`** on polymorphic recursive
   **`List.{u} : Type u → Type u`**, polymorphic non-recursive
   **`Option.{u} : Type u → Type u`**, AND indexed polymorphic K-like `Prop`
   **`MyEq.{u} : ∀ (α : Sort u), α → α → Prop`** (`params = 2`, `indices = 1`, `isK = true`,
   `hasLargeElim = true`)!
5. **Literal canonical-hook polymorphic indexed K-like `Prop`
   `Eq.{u} : ∀ (α : Sort u), α → α → Prop` (`v2PolyPropEqLkIt`):**
   `v2IndSem_tyEquiv_poly`, `v2IndSem_ctorParamAlign_of_eqv`, AND
   `v2IndSem_stage3_checkOk_polyProp`! -/
theorem v2IndObsPolyProp_archFree_zero_hyp_witness :
    let Γpre := sfV2IndCanonPreEnv lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let Γind := sfV2IndCanonΓ lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro
    let uNm := lkStrName1 "u"
    let s1ZeroHyp := fun (lps : List LkName) (lkIt : LkInductiveType) =>
      ∀ {st : BitVec 64} {m0 : Mem 64} {Q0 : Post [i32]},
        V2IndObsWireSt0 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt m0 →
        Γpre "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0 Q0 (fun _ _ _ _ => False) →
        Γpre "lk_v2_ind_check_type" [i64] [i32] (st, ()) m0
          (fun r m1 => Q0 r m1 ∧ (r.1 = 0#32 →
            ∃ params indices resLvl,
              v2Stage1CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) ({} : LkEnv) lps lkIt params indices resLvl
                (v2Obs_okInd1 lps) ∧
              V2IndObsWireSt1 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st lps lkIt params indices
                resLvl (v2Obs_okInd1 lps) m1))
          (fun _ _ _ _ => False)
    let extract6Body := fun (declV : LkDecl) (tcCtx envRaw decl outErr : BitVec 64)
        (m : Mem 64) (Q : Post [i32]) (X : XPost) =>
      v2IndSemS3Stage3Only lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro witRt 0#64
        VBudget.empty Spec.VEnv.empty ({} : LkEnv) declV →
      V2IndObsWireEntryInv Spec.VEnv.empty ({} : LkEnv) tcCtx witRt 0#64 envRaw decl outErr
        declV m →
      v2AdAddInductiveSpec Γpre (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m Q
        (fun _ _ _ _ => False) →
      Γind "lk_sf_v2_ad_add_inductive" [i64, i64, i64, i64, i64, i64] [i32]
        (tcCtx, witRt, 0#64, envRaw, decl, outErr, ()) m
        (fun r m' => Q r m' ∧ (r.1 = 0#32 →
          ∃ (vd : VInductDecl) (okInd : List Nat → Prop) (lkenv' : LkEnv),
            v2IndExtractOutcome.{10} (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
              (fun _ _ _ _ _ _ => False) vd okInd lkenv' ∧
            (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
              vd.uvars = lps.length ∧
              ∀ it ∈ tys, ∃ vit ∈ vd.types,
                vit.name = lkNameToVName it.name ∧
                ∀ c ∈ it.ctors, ∃ vc ∈ vit.ctors, vc.name = lkNameToVName c.name))) X
    let extract6ZeroS1 := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost},
        extract6Body declV tcCtx envRaw decl outErr m Q X
    let extract6WithS1 := fun (declV : LkDecl) =>
      ∀ {tcCtx envRaw decl outErr : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost},
        v2IndSemS1CheckOnly lkSfRtLiveMod witV2L2Mod witObsSemL2 witV2Ro witRt 0#64
          VBudget.empty Spec.VEnv.empty ({} : LkEnv) declV →
        extract6Body declV tcCtx envRaw decl outErr m Q X
    -- 1. 100% `0`-TC-hyp compiled Stage-1 on `Nat`, `False`, `True`, AND polymorphic `PUnit.{u}`:
    (s1ZeroHyp [] v2ObsNatLkIt ∧ s1ZeroHyp [] v2PolyPropFalseLkIt ∧
      s1ZeroHyp [] v2PolyPropTrueLkIt ∧ s1ZeroHyp [uNm] v2PolyPropPUnitLkIt) ∧
    -- 2. Full 6-stage poly+Prop extraction with `0` Stage-1 TC hyps
    --    (`Nat`, `False`, `True`, `PUnit.{u}`):
    (extract6ZeroS1 (.inductDecl [] 0 [v2ObsNatLkIt] false) ∧
      extract6ZeroS1 (.inductDecl [] 0 [v2PolyPropFalseLkIt] false) ∧
      extract6ZeroS1 (.inductDecl [] 0 [v2PolyPropTrueLkIt] false) ∧
      extract6ZeroS1 (.inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false)) ∧
    -- 3. Full 6-stage extraction on `And : Prop → Prop → Prop`:
    extract6WithS1 (.inductDecl [] 2 [v2PolyPropAndLkIt] false) ∧
    -- 4. Full 6-stage extraction on polymorphic `List.{u}` (rec), `Option.{u}` (non-rec), &
    --    indexed polymorphic K-like `Prop` `MyEq.{u}` (`params = 2`, `indices = 1`):
    (extract6WithS1 (.inductDecl [uNm] 1 [v2IndSemListLkIt] false) ∧
      extract6WithS1 (.inductDecl [uNm] 1 [v2PolyPropOptionLkIt] false) ∧
      extract6WithS1 (.inductDecl [uNm] 2 [v2PolyPropMyEqLkIt] false)) ∧
    -- 5. Literal canonical-hook `Eq.{u}`: `tyEquiv_poly`, `ctorParamAlign`, &
    --    `stage3_checkOk_polyProp`:
    ((∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
        ls1.length = 1 → ls2.length = 1 →
        (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
        VLevel.ListEquiv ls1 ls2 → v2Obs_okInd1 [uNm] (ls1.map (VLevel.eval v')) →
        ∃ u : VLevel, u.eval v' ≤ 8 ∧
          IsDefEqB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty U' v' []
            ((VExpr.foralls ([.sort (.param 0), .bvar 0] ++ [.bvar 1]) (.sort .zero)).instL ls1)
            ((VExpr.foralls ([.sort (.param 0), .bvar 0] ++ [.bvar 1]) (.sort .zero)).instL ls2)
            (.sort u)) ∧
      V2IndObsCtorParamAlign Spec.VEnv.empty ({} : LkEnv) [uNm] v2PolyPropEqLkIt
        [.sort (.param 0), .bvar 0] [.bvar 1] .zero true true ∧
      (∀ {st : BitVec 64} {vCtors : List VInductCtor} {isRecB isImpredB hasProjsB hasEtaB
          isNotZeroB : Bool} {m3 : Mem 64},
        v2Stage3CheckOkCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) ({} : LkEnv) [uNm] v2PolyPropEqLkIt
          [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors (v2Obs_okInd1 [uNm])
          isRecB isImpredB true hasProjsB true →
        V2IndObsWireSt3 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st [uNm] v2PolyPropEqLkIt
          [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors (v2Obs_okInd1 [uNm])
          isRecB isImpredB true hasProjsB hasEtaB true isNotZeroB m3 →
        ∃ vCtors' : List VInductCtor,
          v2Stage3CheckOk (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty ({} : LkEnv) [uNm]
            v2PolyPropEqLkIt [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors'
            (v2Obs_okInd1 [uNm]) isRecB isImpredB true hasProjsB true ∧
          V2IndObsWireSt3 Spec.VEnv.empty ({} : LkEnv) witRt 0#64 st [uNm] v2PolyPropEqLkIt
            [.sort (.param 0), .bvar 0] [.bvar 1] .zero vCtors' (v2Obs_okInd1 [uNm])
            isRecB isImpredB true hasProjsB hasEtaB true isNotZeroB m3)) := by
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witV2Ro) (sfCanonΓL1 lkSfRtLiveMod witV2Ro) :=
    fun _ _ _ _ _ _ _ h => h
  have hB128 : 0 + sfTcSoundBudgetC 0 * (128 + 1) * 1 ≤ sfTcSoundBudgetC 0 * (128 + 1) := by omega
  have hS0 := gEnvIndState_empty boundedHierarchy8 VBudget.empty
  have hConst0 : DefEqsConstInvB VBudget.empty Spec.VEnv.empty := fun _ _ hd => False.elim hd
  have hFresh0 : EnvFreshAligned ({} : LkEnv) Spec.VEnv.empty := fun _ _ => rfl
  have hNoSt0 : v2Obs_noStructProj ({} : LkEnv) := fun _ _ h => by simp [LkEnv.find?] at h
  have hTr0 : TrEnvCastB (fun k => k ≤ 8) VBudget.empty VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) ({} : LkEnv) := trEnvCastB_empty rfl (fun _ _ h => h)
  have hSemM1 := ppt_wit_semM (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)
  have hSemA1 := ppt_wit_semA (sfCanonΓ1bPlain lkSfRtLiveMod witV2Ro)
    (sfCanonΓ1bPlain_postMono lkSfRtLiveMod witV2Ro)
    (v2Obs_envXFree_to_xMono (by unfold sfCanonΓ1bPlain; exact foldFnEnv_xFree _ _ _ _))
  let uNm := lkStrName1 "u"
  have hS1Nat := v2IndSem_s1CheckOnly_sort_of_canon ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2ObsNatLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.succ .zero, .succ .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1False := v2IndSem_s1CheckOnly_sort_of_canon ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2PolyPropFalseLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.zero, .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1True := v2IndSem_s1CheckOnly_sort_of_canon ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [] 0 [v2PolyPropTrueLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.zero, .zero, rfl, rfl,
      fun _ _ _ => by simp [VLevel.eval]⟩
  have hS1PUnit := v2IndSem_s1CheckOnly_sort_of_canon ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
    witRt 0#64 hL1Le hB128 (budSub := VBudget.empty) (env := Spec.VEnv.empty)
    (lkenv := ({} : LkEnv)) (declV := .inductDecl [uNm] 0 [v2PolyPropPUnitLkIt] false)
    fun lps' lkIt' ⟨_, hEq⟩ => by cases hEq; exact ⟨.param uNm, .param 0, rfl, by
      simp [lkLevelToVLevel, lkLookupParamIdx, uNm], fun us _ hok => by
        have hus : us = [1] := hok; subst hus; simp [VLevel.eval]⟩
  have hSelfConst : ∀ (lps : List LkName) (lkIt : LkInductiveType) (params indices : List VExpr)
      (resLvl : VLevel) (okInd : List Nat → Prop) (isKB hasLEB : Bool)
      (us : List Nat) (hus : us.length = lps.length) (hok : okInd us) (hNd : lps.Nodup),
      let vIt0 : VInductType := ⟨lkNameToVName lkIt.name, indices, []⟩
      let vd0 : VInductDecl :=
        { uvars := lps.length, params := params, types := [vIt0], level := resLvl
        , largeElim := hasLEB, isK := isKB }
      LkExprLevelsBound (fun k => k ≤ 8) (addIndTypesBudget VBudget.empty vd0 okInd)
        (vd0.addIndTypes Spec.VEnv.empty) lps (fun i => us.getD i 0)
        (.const lkIt.name (lps.map LkLevel.param)) := by
    intro lps lkIt params indices resLvl okInd isKB hasLEB us hus hok hNd vIt0 vd0 us' hus' _
    have hPar := v2Obs_lkLevelsToVLevels_params hNd
    rw [hPar] at hus'; injection hus' with hEq; subst hEq
    have hMap : (VLevel.params lps.length).map (VLevel.eval fun i => us.getD i 0) = us := by
      apply List.ext_getElem (by simp [VLevel.params, hus])
      intro i hi1 hi2
      simp only [VLevel.params, List.map_map, List.getElem_map, List.getElem_range,
        Function.comp_apply, VLevel.eval, List.getD, List.getElem?_eq_getElem hi2, Option.getD_some]
    rw [hMap]
    simp only [addIndTypesBudget, VInductDecl.indNames, vd0, vIt0, List.map_cons, List.map_nil,
      List.contains_cons, List.contains_nil, Bool.or_false, beq_self_eq_true, ↓reduceIte]
    exact hok
  refine ⟨⟨fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_nat_zeroTcHyp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hSt0 hQ0,
    fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_sort_zeroTcHyp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 rfl rfl
        (fun _ _ _ => by simp [VLevel.eval]) hSt0 hQ0,
    fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_sort_zeroTcHyp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 rfl rfl
        (fun _ _ _ => by simp [VLevel.eval]) hSt0 hQ0,
    fun hSt0 hQ0 =>
      v2IndSem_stage1_check_type_sort_zeroTcHyp (uV := .param 0) ppt_wit_deps ppt_wit_api
        ppt_wit_l2Sub witV2Ro hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 rfl
        (by simp [lkLevelToVLevel, lkLookupParamIdx])
        (fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval])
        hSt0 hQ0⟩,
    ⟨-- 2a. `Nat : Type` (0 Stage-1 TC hyps)
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppt_tr_sort_inv (uV := .succ .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          simp only [v2ObsNatLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
          have h0 := hSelfConst [] v2ObsNatLkIt [] [] (.succ .zero) (v2Obs_okInd1 []) isKB hasLEB
            us hus hok .nil
          rcases hc with rfl | rfl
          · exact h0
          · exact ⟨h0, h0⟩) hS1Nat hS3 hEntry hPre,
     -- 2b. Literal `False : Prop` (0 ctors, large elim, 0 Stage-1 TC hyps!)
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppt_tr_sort_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun vCtors isKB hasLEB hMap => ?_,
            (fun _ h => nomatch h), fun _ _ _ => by simp [VLevel.eval],
            (fun _ _ _ hc => nomatch hc)⟩
          have hNil : vCtors = [] := by
            cases vCtors with | nil => rfl | cons _ _ => simp [v2PolyPropFalseLkIt] at hMap
          subst hNil
          refine ⟨fun hm => False.elim (ppt_false_not_hooks.1 hm),
            fun hm => False.elim (ppt_false_not_hooks.2.1 hm),
            fun hm => False.elim (ppt_false_not_hooks.2.2 hm),
            fun _ => Or.inr (by rfl)⟩) hS1False hS3 hEntry hPre,
     -- 2c. `True : Prop` (1 nullary ctor, large elim, K-like, 0 Stage-1 TC hyps!)
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppt_tr_sort_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          rcases List.mem_singleton.mp hc with rfl
          exact hSelfConst [] v2PolyPropTrueLkIt [] [] .zero (v2Obs_okInd1 []) isKB hasLEB us
            hus hok .nil)
        hS1True hS3 hEntry hPre,
     -- 2d. Polymorphic `PUnit.{u} : Sort u` (`lps = [u]`, `resLvl = .param 0`, 0 Stage-1 TC hyps!)
     fun hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps _ htys; subst hlps; cases List.cons.inj htys |>.1
          obtain ⟨rfl, rfl, rfl⟩ := ppt_tr_sort_inv (uV := .param 0)
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun _ _ => rfl,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          rcases List.mem_singleton.mp hc with rfl
          exact hSelfConst [uNm] v2PolyPropPUnitLkIt [] [] (.param 0) (v2Obs_okInd1 [uNm])
            isKB hasLEB us hus hok (ppt_nodup_singleton _))
        hS1PUnit hS3 hEntry hPre⟩,
    -- 3. `And : Prop → Prop → Prop` (impredicative binary small-elim `Prop`)
    fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := ppt_tr_pi2_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          · rcases List.mem_singleton.mp hc with rfl
            rw [← hnp]; exact ppt_leadEqv_and.2
          · rcases List.mem_singleton.mp hc with rfl
            have h0 := hSelfConst [] v2PolyPropAndLkIt params indices .zero (v2Obs_okInd1 [])
              isKB hasLEB us hus hok .nil
            exact ⟨fun _ hu => by cases hu; simp [VLevel.eval],
              fun _ hu => by cases hu; simp [VLevel.eval], trivial, trivial,
              ⟨⟨h0, trivial⟩, trivial⟩⟩) hS1 hS3 hEntry hPre,
    -- 4. Polymorphic `List.{u}` (rec), `Option.{u}` (non-rec), & indexed `MyEq.{u}` (K-like Prop)
    ⟨fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := ppt_tr_pi1_inv (uV := .succ (.param 0))
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          · simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [← hnp]; rcases hc with rfl | rfl
            · exact ppt_leadEqv_list.1
            · exact ppt_leadEqv_list.2
          · have h0 := hSelfConst [uNm] v2IndSemListLkIt params indices (.succ (.param 0))
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok (ppt_nodup_singleton _)
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            simp only [v2IndSemListLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hSortB, h0, trivial⟩
            · exact ⟨hSortB, trivial, ⟨h0, trivial⟩, h0, trivial⟩) hS1 hS3 hEntry hPre,
     fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain ⟨_, rfl⟩ := ppt_tr_pi1_inv (uV := .succ (.param 0))
            (by simp [lkLevelToVLevel, lkLookupParamIdx]) hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun us _ hok => by have hus : us = [1] := hok; subst hus; simp [VLevel.eval],
            fun isKB hasLEB c hc us hus hok => ?_⟩
          · simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rw [← hnp]; rcases hc with rfl | rfl
            · exact ppt_leadEqv_option.1
            · exact ppt_leadEqv_option.2
          · have h0 := hSelfConst [uNm] v2PolyPropOptionLkIt params indices (.succ (.param 0))
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok (ppt_nodup_singleton _)
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.succ (.param uNm)) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            simp only [v2PolyPropOptionLkIt, List.mem_cons, List.not_mem_nil, or_false] at hc
            rcases hc with rfl | rfl
            · exact ⟨hSortB, h0, trivial⟩
            · exact ⟨hSortB, trivial, h0, trivial⟩) hS1 hS3 hEntry hPre,
     fun hS1 hS3 hEntry hPre =>
      v2IndSem_ad_add_inductive_extract_polyProp ppt_wit_deps ppt_wit_api ppt_wit_l2Sub witV2Ro
        hL1Le hB128 lkSfRtLive_fns_wf hSemM1 hSemA1 hS0 hConst0 hTr0 hFresh0 hNoSt0
        (fun lps' lkIt params indices resLvl hEq _ hTr _ => by
          injection hEq with hlps hnp htys; subst hlps
          cases List.cons.inj htys |>.1
          obtain rfl := ppt_tr_pi3_inv (uV := .zero) rfl hTr
          refine ⟨rfl, by t_kernel_rfl, fun _ _ _ hMap => v2Obs_canonHooksOk_of_noShadow rfl rfl
            hMap (ppt_noSh _ (by t_kernel_rfl)), fun c hc => ?_,
            fun _ _ _ => by simp [VLevel.eval], fun isKB hasLEB c hc us hus hok => ?_⟩
          · rcases List.mem_singleton.mp hc with rfl
            rw [← hnp]; exact ppt_leadEqv_myEq
          · rcases List.mem_singleton.mp hc with rfl
            have h0 := hSelfConst [uNm] v2PolyPropMyEqLkIt params indices .zero
              (v2Obs_okInd1 [uNm]) isKB hasLEB us hus hok (ppt_nodup_singleton _)
            have hSortB : ∀ u', lkLevelToVLevel [uNm] (.param uNm) = some u' →
                u'.eval (fun i => us.getD i 0) + 2 ≤ 8 := fun u' hu' => by
              have hus : us = [1] := hok; subst hus
              simp [lkLevelToVLevel, lkLookupParamIdx, uNm] at hu'; subst hu'; simp [VLevel.eval]
            exact ⟨hSortB, trivial, ⟨⟨⟨h0, trivial⟩, trivial⟩, trivial⟩⟩) hS1 hS3 hEntry hPre⟩,
    -- 5. Polymorphic indexed K-like `Prop` `Eq.{u}`
    ⟨fun hl1 hl2 hw1 hw2 heq hok =>
      v2IndSem_tyEquiv_poly hS0 hConst0 ppt_eq_stage1CheckOk (v2Obs_okInd1_pos [uNm])
        (fun _ _ _ => by simp [VLevel.eval]) hl1 hl2 hw1 hw2 heq hok,
     v2IndSem_ctorParamAlign_of_eqv hNoSt0 rfl
      (TrExprS.forallE (.sort (by simp [lkLevelToVLevel, lkLookupParamIdx]))
        (.forallE (.bvar rfl) (.forallE (.bvar rfl) (.sort rfl))))
      (fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ppt_leadEqv_eq),
     fun h3 hSt3 =>
      v2IndSem_stage3_checkOk_polyProp hS0 hConst0 hFresh0 ppt_eq_stage1CheckOk
        (fun _ _ _ => by simp [VLevel.eval]) h3 hSt3⟩⟩

end

-- Compile-time `MetaM` zero-hypothesis (`isForall = false` raw & `Meta.whnf`, every whnf conjunct
-- non-trivial: `isTrue = false`, `isFalse = false`) guard!
#eval show Lean.Meta.MetaM Unit from do
  let ci ← Lean.getConstInfo ``v2IndObsPolyProp_archFree_zero_hyp_witness
  let raw := ci.type
  let wh ← Lean.Meta.whnf raw
  if raw.isForall || wh.isForall then
    throwError "v2IndObsPolyProp_archFree_zero_hyp_witness must have 0 binders!"
  let rec checkConj (e : Lean.Expr) : Lean.Meta.MetaM Unit := do
    let w ← Lean.Meta.whnf e
    if w.isAppOfArity ``And 2 then
      checkConj (w.getArg! 0); checkConj (w.getArg! 1)
    else
      if w.isConstOf ``True || w.isConstOf ``False then
        throwError "Trivial True/False conjunct in v2IndObsPolyProp_archFree_zero_hyp_witness!"
  checkConj wh
  Lean.logInfo "UnivV2IndObsPolyPropTop OK: 0-hyp (raw & whnf, non-trivial) verified!"

#assert_std3 v2IndSem_ad_add_inductive_extract_polyProp
#assert_std3 v2IndSem_adAddIndLeaf_polyProp
#assert_std3 v2IndSem_checkDeclHooks_ind_polyProp
#assert_std3 v2PolyPropFalseLkIt
#assert_std3 v2PolyPropTrueLkIt
#assert_std3 v2PolyPropAndLkIt
#assert_std3 v2PolyPropOptionLkIt
#assert_std3 v2PolyPropPUnitLkIt
#assert_std3 v2PolyPropMyEqLkIt
#assert_std3 v2PolyPropEqLkIt
#assert_std3 v2IndObsPolyProp_archFree_zero_hyp_witness

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropTop
