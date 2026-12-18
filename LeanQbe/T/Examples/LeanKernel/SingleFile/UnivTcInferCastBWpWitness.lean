/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp
import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Positive Concrete Non-Vacuity Witness for 19-Rule CastB `Infer` (`UnivTcInferCastBWpWitness`)

Architecture-free (`0` ISA imports, `0` `sorry`, `0` `axiom`, `0` `unsafe`, `0` `maxHeartbeats`,
`<= std3`, 100% direct `#assert_std3`) Wave-D Worker `SF-D4a` module providing:
1. **`freshOwnedH_existing_heap_obj_obstruction`**: formal candid obstruction proving that under
   read-only `UnivTcDefEqDeltaWpBase.LkDecStep` (which checks `lkRcGt 2 → lkRcGt 1` without
   preserving `lkRcStuckSt` or `rc - 1`), NO existing stuck heap object `o` can satisfy
   `LkHeapExt H H' ∧ ∀ S, LiveFootprint H S → FreshOwnedH H H' S o` (because `LkHandlesSafe H S
   [o, o]` holds via `lkHandlesSafe_of_inc2`, whereas `LkHandlesSafe H' S [o, o, o]` fails after
   two valid `LkDecStep` transitions `lkRcStuckSt → 2#32 → 1#32`!).
2. **`nv_tcLowerDeepInferCastB_concrete`**: unconditional (`0`-hypothesis!) positive concrete
   non-vacuity witness jointly inhabiting:
   - Real 19-rule `Sort 0..8`
     `WFStd3CastB (fun k => k ≤ 8) budSubC budC nvEnv (fun _ _ _ _ _ _ => False)`
     on a non-empty `SpecVEnv` declaring `nvConstNm : Prop` via `AddDeclCastB.thm`;
   - `TcInferCastBMeta` with unscoped `TcCastMeta`, unscoped `const_inv`, unscoped
     `tr_defeq_castB`, unscoped `lam_inv`, ZERO `pi_app_type_isType`, and **non-vacuous**
     `dom`-linked `pi_dom_eq` on a heap containing a live `.forallE` (`Prop → Prop : Type 0`
     at `0x3100#64`, discharged semantically via `IsDefEqCastB.sound` + `sPi_ne_USetoid`,
     NOT by `cases hE`!);
   - `TcEnvProjCastBMeta` and polymorphic-`Frame` `TcInferCastBLowerExt` (`NvFrame` carrying
     `(ext, head, P)`) over literal `LiveExprIn`/`LiveNameIn`/`LiveLevelIn`/`LiveNatIn` (ZERO
     `toLevelEquivHeapDen` wrapper!) and `SF-C2`-aligned `LiveFootprint`/`BorrowStepH`/
     `FreshOwnedH`/`LkDecDropSafe`;
   - ALL `8/8` fields of `TcLowerDeepInferCastB` via `tcLowerDeepInferCastB_of_lower`, plus
     concrete positive executions of literal `lkCtorGetSpec` (on both `0x3000#64` `.const` and
     `0x3100#64` `.forallE`), `lk_obj_tag` (`7#32` on `.forallE`), real `H.erase` leaf free on
     `rc = 1#32` via `lk_dec`, `lk_inc` on scalar `1#64`, non-OOM `lk_level_mk_imax`,
     `lk_box`/`lk_tc_to_proj_idx`, and the full `u64Vec` alloc → write → non-null grow
     (`capB = 16 → 32`) → read-back → free cycle!
   - **Candid Witness Disclosure (`SF-D3`-blocked non-scalar `lk_inc`)**: because read-only
     `UnivTcDefEqDeltaWpBase.LkDecStep` blocks `FreshOwnedH` on any existing stuck heap object
     (proved formally in `freshOwnedH_existing_heap_obj_obstruction`), `nvGammaExt "lk_inc"`
     positively executes `(h2 ▸ Q) () m` on all scalars (`o = 0#64 ∨ isTaggedScalar o = true`,
     including `1#64 = head`) and uses `else True` ONLY on non-scalar heap pointers (matching
     `UnivTcFullCicSound.lean:1514`); every other extern executes concretely with ZERO `True`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpWitness

open Std.ExtHashMap LeanQbe.T.Rep LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCastEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpBase2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCoreWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpMeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpDefs
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWp

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcInferCastBWpWitness leaked arch imports: {arch.toList}"

/-! ## 1. Candid Obstruction: `UnivTcDefEqDeltaWpBase.LkDecStep` & Existing Heap Objects -/

private theorem lkHeapWf_rcUpd {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj} {rc : BitVec 32}
    (hwf : LkHeapWf H) (ho : H o = some obj) :
    LkHeapWf (H.insert o { obj with hdr := { obj.hdr with rc := rc } }) := fun p op hp => by
  by_cases hpo : p = o
  · subst hpo; exact hwf p obj ho
  · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp; exact hwf p op hp

private theorem lkHeapNoDanglingH_rcUpd {H : LkHeapMap} {o : BitVec 64} {obj : LkHeapObj}
    {rc : BitVec 32} (hnd : LkHeapNoDanglingH H) (ho : H o = some obj) :
    LkHeapNoDanglingH (H.insert o { obj with hdr := { obj.hdr with rc := rc } }) :=
  fun p op hp q hmem => by
  have hle : LkHeapLe H (H.insert o { obj with hdr := { obj.hdr with rc := rc } }) :=
    lkHeapLe_of_rcUpdate ho
  by_cases hpo : p = o
  · subst hpo; simp only [LkHeapMap.insert, ↓reduceIte] at hp; cases hp
    exact lkLiveObjAtH_mono_on (S := fun _ => True) hle.to_on trivial (hnd p obj ho q hmem)
  · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp
    exact lkLiveObjAtH_mono_on (S := fun _ => True) hle.to_on trivial (hnd p op hp q hmem)

private theorem lkDecStep_rcUpd {S : BitVec 64 → Prop} {H : LkHeapMap} {o : BitVec 64}
    {obj : LkHeapObj} {rc : BitVec 32} (ho : H o = some obj)
    (hgt2 : lkRcGt 2 obj.hdr.rc → lkRcGt 1 rc) :
    LkDecStep S o H (H.insert o { obj with hdr := { obj.hdr with rc := rc } }) := by
  refine ⟨(lkHeapLe_of_rcUpdate ho).to_on, fun p o0 o' hp hp' => ?_,
    fun p op hp hnr => ?_, fun objA hA _ => ?_⟩
  · by_cases hpo : p = o
    · subst hpo; rw [ho] at hp; cases hp; simp only [LkHeapMap.insert, ↓reduceIte] at hp'
      cases hp'; rfl
    · simp only [LkHeapMap.insert, hpo, ↓reduceIte] at hp'; rw [hp] at hp'; cases hp'; rfl
  · have hne : p ≠ o := fun heq => hnr (heq ▸ TwoZoneReach.root rfl)
    simp [LkHeapMap.insert, hne, hp]
  · rw [ho] at hA; cases hA
    exact ⟨fun p op hne hp => by simp [LkHeapMap.insert, hne, hp],
      { obj with hdr := { obj.hdr with rc := rc } }, by simp [LkHeapMap.insert], hgt2⟩

private theorem lkWorklistDropOomSafe_last_free {H : LkHeapMap} {S : BitVec 64 → Prop}
    {o : BitVec 64} {eo : LkHeapObj} (ho : H o = some eo) (hS : S o) :
    ∀ steps p_cur o_cur H_h Q H_q, H_h o = none →
      ¬ LkWorklistDropOomSafe LkPersistMap.empty
          (fun H' => LkDecStep S o H H') steps p_cur o_cur H_h Q H_q := by
  have haux : ∀ cs H_h Q H_q (P : LkHeapMap → List (BitVec 64) → LkHeapMap → Prop),
      (∀ H1 Q1 Hq1, P H1 Q1 Hq1 → H1 o = none → False) →
      LkDecChildrenOomPost LkPersistMap.empty H_h Q H_q cs P → H_h o = none → False := by
    intro cs; induction cs with
    | nil => intro _ _ _ _ hP h hnone; exact hP _ _ _ h hnone
    | cons c rest ih =>
      intro H_h Q H_q P hP h hnone
      dsimp only [LkDecChildrenOomPost, LkDecChildOomPost, LkPersistMap.empty] at h
      split at h
      · exact ih H_h Q H_q P hP h hnone
      · cases hc : H_h c with
        | none => rw [hc] at h; exact False.elim h
        | some eo =>
          rw [hc] at h; dsimp only at h
          have hoc : o ≠ c := fun hEq => by subst hEq; rw [hnone] at hc; cases hc
          split at h
          · exact ih _ _ _ P hP h.1 (by simp [LkHeapMap.erase, hoc, hnone])
          · exact ih _ _ _ P hP h (by
              simp [LkHeapMap.decSharedAt, hc, LkHeapMap.insert, hoc, hnone])
  intro steps; induction steps with
  | zero =>
    intro p_cur o_cur H_h Q H_q hnone h
    exact haux _ H_h Q H_q _ (fun H1 _ _ ⟨_, _, hst⟩ h1n => by
      obtain ⟨o', ho', _⟩ := hst.1 o eo hS ho; rw [h1n] at ho'; cases ho') h hnone
  | succ k ih =>
    intro p_cur o_cur H_h Q H_q hnone h
    exact haux _ H_h Q H_q _ (fun H1 _ _ h1 h1n => by
      rcases h1 with ⟨_, _, hst⟩ | ⟨_, _, _, _, _, hnext⟩
      · obtain ⟨o', ho', _⟩ := hst.1 o eo hS ho; rw [h1n] at ho'; cases ho'
      · exact ih _ _ _ _ _ h1n hnext) h hnone

public section

/-- **Candid Obstruction Theorem (`freshOwnedH_existing_heap_obj_obstruction`)**:
Under read-only `UnivTcDefEqDeltaWpBase.LkDecStep` (which checks `lkRcGt 2 → lkRcGt 1` without
preserving `lkRcStuckSt` or `rc - 1`), NO existing stuck heap object `o` (`H o = some obj`,
`obj.hdr.rc = lkRcStuckSt`) in a well-formed heap `H` can satisfy
`LkHeapExt H H' ∧ ∀ S, LiveFootprint H S → FreshOwnedH H H' S o`:
`lkHandlesSafe_of_inc2` yields `LkHandlesSafe H S [o, o]`, so `FreshOwnedH` forces
`LkHandlesSafe H' S [o, o, o]`, which is refuted by two valid `LkDecStep` transitions
`lkRcStuckSt → 2#32 → 1#32` leaving `o ∈ S` at `rc = 1#32`! -/
theorem freshOwnedH_existing_heap_obj_obstruction {H H' : LkHeapMap} {o : BitVec 64}
    {obj : LkHeapObj} (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H)
    (hwf' : LkHeapWf H') (hnd' : LkHeapNoDanglingH H')
    (ho : H o = some obj) (hst : obj.hdr.rc = lkRcStuckSt)
    (hext : LkHeapExt H H')
    (hfr : ∀ S, LiveFootprint H S → FreshOwnedH H H' S o) : False := by
  let S := HeapReach H (fun p => p = o)
  have hfp : LiveFootprint H S :=
    liveFootprint_reach hnd fun p hp => hp ▸ Or.inr (Or.inr ⟨obj, ho⟩)
  have hSafe2 : LkHandlesSafe H S [o, o] :=
    lkHandlesSafe_of_inc2 ⟨obj, ho, Or.inr hst⟩ ⟨obj, ho, Or.inr hst⟩
      (fun _ => ⟨obj, ho, Or.inr hst⟩)
  have hSafe3 : LkHandlesSafe H' S [o, o, o] :=
    (hfr S hfp).2.2 S [] [o, o] hfp (fun _ h => h)
      (fun x hx => by
        simp only [List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact TwoZoneReach.root rfl) hSafe2
  obtain ⟨obj', ho', _⟩ := hext.1 o obj trivial ho
  let H1 := H'.insert o { obj' with hdr := { obj'.hdr with rc := 2#32 } }
  have hwf1 : LkHeapWf H1 := lkHeapWf_rcUpd hwf' ho'
  have hnd1 : LkHeapNoDanglingH H1 := lkHeapNoDanglingH_rcUpd hnd' ho'
  have hst1 : LkDecStep (HeapReach H' (fun p => S p ∨ ∃ x ∈ [o, o], p = x)) o H' H1 :=
    lkDecStep_rcUpd ho' fun _ => Or.inl ⟨by decide, by decide⟩
  have hSafe2' : LkHandlesSafe H1 S [o, o] :=
    (hSafe3 H' hwf' hnd' (LkHeapExt.refl H')).2 H1 hwf1 hnd1 hst1
  let obj1 : LkHeapObj := { obj' with hdr := { obj'.hdr with rc := 2#32 } }
  have ho1 : H1 o = some obj1 := by simp [H1, LkHeapMap.insert, obj1]
  let H2 := H1.insert o { obj1 with hdr := { obj1.hdr with rc := 1#32 } }
  have hwf2 : LkHeapWf H2 := lkHeapWf_rcUpd hwf1 ho1
  have hnd2 : LkHeapNoDanglingH H2 := lkHeapNoDanglingH_rcUpd hnd1 ho1
  have hst2 : LkDecStep (HeapReach H1 (fun p => S p ∨ ∃ x ∈ [o], p = x)) o H1 H2 :=
    lkDecStep_rcUpd ho1 fun hgt2 => by
      rcases hgt2 with ⟨h2, _⟩ | hs
      · simp [obj1] at h2
      · simp [obj1, lkRcStuckSt] at hs
  have hSafe1' : LkHandlesSafe H2 S [o] :=
    (hSafe2' H1 hwf1 hnd1 (LkHeapExt.refl H1)).2 H2 hwf2 hnd2 hst2
  have hDrop : LkDecDropSafe H2 (HeapReach H2 (fun p => S p ∨ ∃ x ∈ [], p = x)) o :=
    (hSafe1' H2 hwf2 hnd2 (LkHeapExt.refl H2)).1
  have ho2 : H2 o = some { obj1 with hdr := { obj1.hdr with rc := 1#32 } } := by
    simp [H2, LkHeapMap.insert]
  have ⟨ho0, hons⟩ := hwf o obj ho
  rcases hDrop with rfl | hsc | ⟨op, hop, hgt⟩ | ⟨eo, steps, hop, _, hwork⟩
  · exact ho0 rfl
  · rw [hons] at hsc; cases hsc
  · rw [ho2] at hop; cases hop
    rcases hgt with ⟨h1, _⟩ | hs
    · simp at h1
    · simp [lkRcStuckSt] at hs
  · rw [ho2] at hop; cases hop
    exact lkWorklistDropOomSafe_last_free ho2
      (TwoZoneReach.root (Or.inl (TwoZoneReach.root rfl : S o))) steps o _ (H2.erase o) []
      LkHeapMap.empty (by simp [LkHeapMap.erase]) hwork

end

/-! ## 2. Concrete `WFStd3CastB (fun k => k ≤ 8)` Environment & Unscoped `lam_inv` -/

private abbrev nvTc : BitVec 64 := 0x1000#64
private abbrev nvTcSt : BitVec 64 := 0x1100#64
private abbrev nvPool : BitVec 64 := 0x1200#64
private abbrev nvEnvP : BitVec 64 := 0x1300#64
private abbrev nvRt : BitVec 64 := 0x2000#64
private abbrev nvConstP : BitVec 64 := 0x3000#64
private abbrev nvPiP : BitVec 64 := 0x3100#64
private abbrev nvSort0P : BitVec 64 := 0x3180#64
private abbrev nvNameP : BitVec 64 := 0x3200#64
private abbrev nvTempP : BitVec 64 := 0x3300#64
private abbrev nvTempMeta : BitVec 64 := 0x3fe0#64
private abbrev nvVecMeta : BitVec 64 := 0x3ff0#64
private abbrev nvVec1 : BitVec 64 := 0x4000#64
private abbrev nvVec2 : BitVec 64 := 0x4020#64

private def nvConstNm : LkName := .num .anonymous 99

private def nvEnv : SpecVEnv :=
  VEnv.empty.addConstRaw (lkNameToVName nvConstNm) ⟨0, .sort .zero⟩

private theorem nvEnv_noDefEqs : ∀ df, ¬ nvEnv.defeqs df := fun _ h => h

private theorem nvEnv_wfStd3CastB :
    WFStd3CastB (fun k => k ≤ 8) VBudget.top VBudget.top nvEnv (fun _ _ _ _ _ _ => False) := by
  let val : VExpr := .forallE (.sort .zero) (.bvar 0)
  have hvalT : ∀ us, us.length = 0 → VBudget.top.okConst (lkNameToVName nvConstNm) us →
      HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun i => us.getD i 0) [] val (.sort .zero) := fun us _ _ => by
    have hS0 : HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun i => us.getD i 0) [] (.sort .zero) (.sort (.succ .zero)) :=
      .sortDF trivial trivial (VLevel.equiv_refl _) (by simp [VLevel.eval])
    have hB0 : HasTypeCastB (fun k => k ≤ 8) VBudget.top VEnv.empty (fun _ _ _ _ _ _ => False) 0
        (fun i => us.getD i 0) [.sort .zero] (.bvar 0) (.sort .zero) := .bvar .zero
    exact HasTypeCastB.sort_equiv
      (.forallEDF (by simp [VLevel.eval]) (by simp [VLevel.eval]) hS0 hB0)
      ⟨trivial, trivial⟩ trivial (fun _ => rfl) (by simp [VLevel.eval])
  have hResp : RespectsStdHooks (.thm (lkNameToVName nvConstNm) 0 (.sort .zero) val) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
      simp [declDeclaredNames, nvConstNm, lkNameToVName, vNameEq, vNameIff, vNameNonempty,
        vNameQuot, vNameQuotMk, stdFalseName, VName.mkStr1, VName.mkStr2] at h
  have hAdd : AddDeclCastB (fun k => k ≤ 8) VBudget.top VBudget.top VEnv.empty
      (fun _ _ _ _ _ _ => False) (.thm (lkNameToVName nvConstNm) 0 (.sort .zero) val)
      VBudget.top VBudget.top nvEnv :=
    .thm rfl hResp ⟨trivial, trivial⟩ ⟨⟨trivial, trivial⟩, ⟨trivial, Nat.zero_lt_one⟩⟩
      rfl rfl rfl (fun _ _ h => h)
      (fun _ _ _ _ => trivial) (fun _ _ _ => trivial) (fun _ _ _ => trivial) hvalT
  have hwf := WFStd3CastB.decl (WFStd3CastB.empty rfl (fun _ _ h => h)) hAdd
  have hocEq : (fun I np ni nf nrecs curIdx =>
      False ∨ ModelCastBase.DeclOneCtorField (.thm (lkNameToVName nvConstNm) 0 (.sort .zero) val)
        I np ni nf nrecs curIdx) = (fun _ _ _ _ _ _ => False) := by
    funext _ _ _ _ _ _; simp [ModelCastBase.DeclOneCtorField]
  rwa [hocEq] at hwf

private theorem isDefEqCastB_lam_inv_both_noDefEq {InBound : Nat → Prop} {bud : VBudget}
    {env : SpecVEnv} (hcl : env.Closed) (hnd : ∀ df, ¬ env.defeqs df) :
    ∀ {U v Γ e1 e2 T}, IsDefEqCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ e1 e2 T →
      (∀ A b, e1 = .lam A b → ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) b B) ∧
      (∀ A b, e2 = .lam A b → ∃ uA B, InBound (uA.eval v) ∧
        HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ A (.sort uA) ∧
        HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ) b B) := by
  intro U v Γ e1 e2 T h
  induction h with
  | bvar _ | sortDF _ _ _ _ | constDF _ _ _ _ _ _ _ | appDF _ _ | forallEDF _ _ _ _ =>
    exact ⟨(fun _ _ hc => by cases hc), (fun _ _ hc => by cases hc)⟩
  | symm _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @lamDF _ A1 A2 b1 b2 B u hBu hA hb _ _ =>
    refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
    · cases hc; exact ⟨u, B, hBu, IsDefEqCastB.refl_l hA, IsDefEqCastB.refl_l hb⟩
    · cases hc
      exact ⟨u, B, hBu, IsDefEqCastB.refl_r hA,
        .ctx_conv (pre := []) hBu hA (IsDefEqCastB.refl_r hb)⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta Γ' A b a B u hBu hA hb ha _ ihb iha =>
    refine ⟨(fun _ _ hc => by cases hc), fun A' b' heq => ?_⟩
    cases b with
    | bvar i =>
      cases i with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at heq
        exact iha.1 A' b' heq
      | succ j => simp [VExpr.inst] at heq
    | lam A0 b0 =>
      simp only [VExpr.inst, VExpr.lam.injEq] at heq; rcases heq with ⟨rfl, rfl⟩
      obtain ⟨uA0, B0, hBuA0, hA0, hb0⟩ := ihb.1 A0 b0 rfl
      have hA0' : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v Γ'
          (A0.inst a 0) (.sort uA0) := by
        simpa [HasTypeCastB, VExpr.inst] using hA0.subst0 hcl (fun h => h.elim) ha
      have hb0' : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v
          (A0.inst a 0 :: Γ') (b0.inst a 1) (B0.inst a 1) :=
        hb0.subst hcl (fun h => h.elim) (CtxSubstCastB.succ (A := A0) (CtxSubstCastB.zero ha))
      exact ⟨uA0, B0.inst a 1, hBuA0, hA0', hb0'⟩
    | sort _ | const _ _ | app _ _ | forallE _ _ => simp [VExpr.inst] at heq
  | @eta Γ' f A B u hBu hf hA ihf _ =>
    refine ⟨fun A' b' hc => ?_, ihf.1⟩
    cases hc
    have hfW : HasTypeCastB InBound bud env (fun _ _ _ _ _ _ => False) U v (A :: Γ')
        (f.liftN 1 0) (.forallE (A.liftN 1 0) (B.liftN 1 1)) := by
      simpa [HasTypeCastB, VExpr.liftN] using
        hf.liftN hcl (fun h => h.elim) (CtxLift.zero (Δ := [A]) rfl)
    exact ⟨u, _, hBu, hA, .appDF hfW (.bvar .zero)⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | extra hdf => exact False.elim (hnd _ hdf)
  | defeq_cast _ _ ih1 _ => exact ih1
  | @ctx_conv pre _ _ _ _ _ _ _ hBu hA _ _ ihe =>
    refine ⟨fun A b hc => ?_, fun A b hc => ?_⟩
    · obtain ⟨uA, B, hBuA, hAT, hbT⟩ := ihe.1 A b hc
      exact ⟨uA, B, hBuA, .ctx_conv (pre := pre) hBu hA hAT,
        .ctx_conv (pre := A :: pre) hBu hA hbT⟩
    · obtain ⟨uA, B, hBuA, hAT, hbT⟩ := ihe.2 A b hc
      exact ⟨uA, B, hBuA, .ctx_conv (pre := pre) hBu hA hAT,
        .ctx_conv (pre := A :: pre) hBu hA hbT⟩
  | @lam_congr_dom _ A1 A2 b T u hBu hA _ _ ihL =>
    refine ⟨ihL.1, fun A b' hc => ?_⟩
    cases hc
    obtain ⟨_, B, _, _, hbT⟩ := ihL.1 A1 b rfl
    exact ⟨u, B, hBu, IsDefEqCastB.refl_r hA, .ctx_conv (pre := []) hBu hA hbT⟩
  | proj_coherence_prop _ _ _ _ _ _ ih3 ih4 => exact ⟨ih3.1, ih4.1⟩
  | proj_coherence_sort h1c | proj_coherence_eqTy h1c => exact False.elim h1c

private theorem trExprCastB_uniq_emptyEnv {InBound bud env oc lps v} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprCastB InBound bud env oc {} lps v Δ e e1 →
      TrExprCastB InBound bud env oc {} lps v Δ e e2 → e1 = e2 := by
  intro Δ e e1 e2 h1
  induction h1 generalizing e2 with
  | bvar hlu1 =>
    intro h2; cases h2 with | bvar hlu2 => rw [hlu1] at hlu2; exact Option.some.inj hlu2
  | fvar hlu1 =>
    intro h2; cases h2 with | fvar hlu2 => rw [hlu1] at hlu2; exact Option.some.inj hlu2
  | sort hu1 => intro h2; cases h2 with | sort hu2 => rw [hu1] at hu2; cases hu2; rfl
  | const hus1 => intro h2; cases h2 with | const hus2 => rw [hus1] at hus2; cases hus2; rfl
  | app _ _ ih1 ih2 => intro h2; cases h2 with | app h2f h2a => rw [ih1 h2f, ih2 h2a]
  | lam _ _ ih1 ih2 =>
    intro h2; cases h2 with | lam h2t h2b => have ht := ih1 h2t; subst ht; rw [ih2 h2b]
  | forallE _ _ ih1 ih2 =>
    intro h2; cases h2 with | forallE h2t h2b => have ht := ih1 h2t; subst ht; rw [ih2 h2b]
  | letE _ _ _ _ _ _ iht ihv ihb =>
    intro h2; cases h2 with | letE h2t h2v _ _ _ h2b =>
      have ht := iht h2t; have hv := ihv h2v; subst ht; subst hv; exact ihb h2b
  | lit => intro h2; cases h2; rfl
  | mdata _ ih => intro h2; cases h2 with | mdata h2' => exact ih h2'
  | proj _ _ hpr => obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := hpr; cases hf

/-! ## 3. Concrete Heap Objects (`nvH0`, `nvH1`) & Literal `Live*In` Inversions -/

private def nvSort0E : LkExpr := .sort .zero
private def nvPiE : LkExpr := .forallE .anonymous (.sort .zero) (.sort .zero) .default

private def nvObjName : LkHeapObj :=
  { hdr := { lkMkCtorHdr 2 2 8 with rc := lkRcStuckSt }, cap := 32,
    pay := .ctor [1#64, (99#64 <<< 1#64) ||| 1#64] (scalarToBytes i64 nvConstNm.hash) }
private def nvObjConst : LkHeapObj :=
  { hdr := { lkMkCtorHdr 4 2 8 with rc := lkRcStuckSt }, cap := 32,
    pay := .ctor [nvNameP, 1#64] (scalarToBytes i64 (LkExpr.const nvConstNm []).data) }
private def nvObjSort0 : LkHeapObj :=
  { hdr := { lkMkCtorHdr 3 1 8 with rc := lkRcStuckSt }, cap := 24,
    pay := .ctor [1#64] (scalarToBytes i64 nvSort0E.data) }
private def nvObjPi : LkHeapObj :=
  { hdr := { lkMkCtorHdr 7 3 9 with rc := lkRcStuckSt }, cap := 48,
    pay := .ctor [1#64, nvSort0P, nvSort0P]
      (scalarToBytes i64 nvPiE.data ++ [LkBinderInfo.default.toU8.toNat.toUInt8]) }
private def nvObjTemp : LkHeapObj :=
  { hdr := lkMkCtorHdr 200 0 0, cap := 16, pay := .ctor [] [] }
private def nvH0 : LkHeapMap :=
  (((LkHeapMap.empty.insert nvNameP nvObjName).insert nvSort0P nvObjSort0).insert
    nvPiP nvObjPi).insert nvConstP nvObjConst
private def nvH1 : LkHeapMap := nvH0.insert nvTempP nvObjTemp

private theorem nvH1_erase_temp : nvH1.erase nvTempP = nvH0 := by
  funext q; unfold LkHeapMap.erase nvH1 LkHeapMap.insert
  by_cases hq : q = nvTempP
  · subst hq
    simp [nvH0, LkHeapMap.insert, LkHeapMap.empty, show nvTempP ≠ nvConstP by decide,
      show nvTempP ≠ nvPiP by decide, show nvTempP ≠ nvSort0P by decide,
      show nvTempP ≠ nvNameP by decide]
  · simp [hq]

private theorem nvH0_const : nvH0 nvConstP = some nvObjConst := by simp [nvH0, LkHeapMap.insert]
private theorem nvH0_pi : nvH0 nvPiP = some nvObjPi := by
  simp [nvH0, LkHeapMap.insert, show nvPiP ≠ nvConstP by decide]
private theorem nvH0_sort0 : nvH0 nvSort0P = some nvObjSort0 := by
  simp [nvH0, LkHeapMap.insert, show nvSort0P ≠ nvConstP by decide, show nvSort0P ≠ nvPiP by decide]
private theorem nvH0_name : nvH0 nvNameP = some nvObjName := by
  simp [nvH0, LkHeapMap.insert, show nvNameP ≠ nvConstP by decide,
    show nvNameP ≠ nvPiP by decide, show nvNameP ≠ nvSort0P by decide]
private theorem nvH0_temp : nvH0 nvTempP = none := by
  simp [nvH0, LkHeapMap.insert, LkHeapMap.empty, show nvTempP ≠ nvConstP by decide,
    show nvTempP ≠ nvPiP by decide, show nvTempP ≠ nvSort0P by decide,
    show nvTempP ≠ nvNameP by decide]
private theorem nvH1_temp : nvH1 nvTempP = some nvObjTemp := by simp [nvH1, LkHeapMap.insert]
private theorem nvH_of0 {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (h : H = nvH0 ∨ H = nvH1) (hne : p ≠ nvTempP) (h0 : nvH0 p = some o) : H p = some o :=
  h.elim (· ▸ h0) (· ▸ by simp [nvH1, LkHeapMap.insert, hne, h0])
private theorem nvH_const {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1) :
    H nvConstP = some nvObjConst := nvH_of0 h (by decide) nvH0_const
private theorem nvH_pi {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1) :
    H nvPiP = some nvObjPi := nvH_of0 h (by decide) nvH0_pi
private theorem nvH_sort0 {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1) :
    H nvSort0P = some nvObjSort0 := nvH_of0 h (by decide) nvH0_sort0
private theorem nvH_name {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1) :
    H nvNameP = some nvObjName := nvH_of0 h (by decide) nvH0_name

private theorem nvH_cases {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {obj : LkHeapObj} (hp : H p = some obj) :
    (p = nvConstP ∧ obj = nvObjConst) ∨ (p = nvPiP ∧ obj = nvObjPi) ∨
    (p = nvSort0P ∧ obj = nvObjSort0) ∨ (p = nvNameP ∧ obj = nvObjName) ∨
    (p = nvTempP ∧ H = nvH1 ∧ obj = nvObjTemp) := by
  have h0 : ∀ {q o}, nvH0 q = some o →
      (q = nvConstP ∧ o = nvObjConst) ∨ (q = nvPiP ∧ o = nvObjPi) ∨
      (q = nvSort0P ∧ o = nvObjSort0) ∨ (q = nvNameP ∧ o = nvObjName) ∨
      (q = nvTempP ∧ H = nvH1 ∧ o = nvObjTemp) := fun {q o} hq => by
    simp only [nvH0, LkHeapMap.insert, LkHeapMap.empty] at hq
    split at hq; · cases hq; exact Or.inl ⟨‹_›, rfl⟩
    split at hq; · cases hq; exact Or.inr (Or.inl ⟨‹_›, rfl⟩)
    split at hq; · cases hq; exact Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩))
    split at hq; · cases hq; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨‹_›, rfl⟩)))
    cases hq
  rcases h with rfl | rfl
  · exact h0 hp
  · simp only [nvH1, LkHeapMap.insert] at hp
    split at hp; · cases hp; exact Or.inr (Or.inr (Or.inr (Or.inr ⟨‹_›, rfl, rfl⟩)))
    exact h0 hp

private theorem nvH_wf {H : LkHeapMap} (h : H = nvH0 ∨ H = nvH1) :
    LkHeapWf H ∧ LkHeapNoDanglingH H := by
  refine ⟨fun p obj hp => ?_, fun p obj hp q hmem => ?_⟩
  · rcases nvH_cases h hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩ <;>
      exact ⟨by decide, by decide⟩
  · rcases nvH_cases h hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp only [nvObjConst, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inr (Or.inr ⟨nvObjName, nvH_name h⟩)
      · exact Or.inr (Or.inl (by decide))
    · simp only [nvObjPi, LkObjPayload.children, List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨nvObjSort0, nvH_sort0 h⟩)
      · exact Or.inr (Or.inr ⟨nvObjSort0, nvH_sort0 h⟩)
    · simp only [nvObjSort0, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      subst hmem; exact Or.inr (Or.inl (by decide))
    · simp only [nvObjName, LkObjPayload.children, List.mem_cons, List.not_mem_nil,
        or_false] at hmem
      rcases hmem with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    · simp only [nvObjTemp, LkObjPayload.children, List.not_mem_nil] at hmem

private theorem nv_ctor_cases {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {tag : Nat} {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    (p = nvConstP ∧ tag = 4 ∧ objs = [nvNameP, 1#64] ∧
      sc = scalarToBytes i64 (LkExpr.const nvConstNm []).data) ∨
    (p = nvPiP ∧ tag = 7 ∧ objs = [1#64, nvSort0P, nvSort0P] ∧
      sc = scalarToBytes i64 nvPiE.data ++ [LkBinderInfo.default.toU8.toNat.toUInt8]) ∨
    (p = nvSort0P ∧ tag = 3 ∧ objs = [1#64] ∧ sc = scalarToBytes i64 nvSort0E.data) ∨
    (p = nvNameP ∧ tag = 2 ∧ objs = [1#64, (99#64 <<< 1#64) ||| 1#64] ∧
      sc = scalarToBytes i64 nvConstNm.hash) ∨
    (p = nvTempP ∧ tag = 200 ∧ objs = [] ∧ sc = []) := by
  rcases hc with ⟨_, _, ⟨o, ho, htag, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · rcases nvH_cases hH ho with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, _, rfl⟩
    · simp only [nvObjConst, lkMkCtorHdr, LkObjPayload.ctor.injEq] at htag hpay
      exact Or.inl ⟨rfl, htag.symm, hpay.1.symm, hpay.2.symm⟩
    · simp only [nvObjPi, lkMkCtorHdr, LkObjPayload.ctor.injEq] at htag hpay
      exact Or.inr (Or.inl ⟨rfl, htag.symm, hpay.1.symm, hpay.2.symm⟩)
    · simp only [nvObjSort0, lkMkCtorHdr, LkObjPayload.ctor.injEq] at htag hpay
      exact Or.inr (Or.inr (Or.inl ⟨rfl, htag.symm, hpay.1.symm, hpay.2.symm⟩))
    · simp only [nvObjName, lkMkCtorHdr, LkObjPayload.ctor.injEq] at htag hpay
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, htag.symm, hpay.1.symm, hpay.2.symm⟩)))
    · simp only [nvObjTemp, lkMkCtorHdr, LkObjPayload.ctor.injEq] at htag hpay
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, htag.symm, hpay.1.symm, hpay.2.symm⟩)))
  · cases hp

private theorem nv_liveNatIn_inv {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {n : Nat} (hn : LiveNatIn H p n) :
    n ≤ lkMaxSmallNat ∧ p = lkBox (BitVec.ofNat 64 n) := by
  rcases hn with (h1 | ⟨_, _, _, _, _, _, _, ho, _, hpay, _⟩) | ⟨_, _, _, _, hp, _⟩
  · exact h1
  · rcases nvH_cases hH ho with
      ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> cases hpay
  · cases hp

private theorem nv_box_and_one (x : BitVec 64) : (((x <<< 1#64) ||| 1#64) &&& 1#64) = 1#64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  cases k with | zero => simp | succ _ => simp [BitVec.getLsbD_one]

private theorem nv_box_isTaggedScalar (x : BitVec 64) :
    isTaggedScalar ((x <<< 1#64) ||| 1#64) = true := by
  unfold isTaggedScalar; rw [nv_box_and_one]; decide

private theorem nv_box_unbox (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (((x <<< 1#64) ||| 1#64) >>> 1#64) = x := by
  apply BitVec.eq_of_toNat_eq
  have hsh : (x <<< 1#64).toNat = x.toNat * 2 := by
    change (x <<< 1).toNat = x.toNat * 2
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.pow_one, Nat.mod_eq_of_lt (by omega)]
  have hor : ((x <<< 1#64) ||| 1#64).toNat = x.toNat * 2 + 1 := by
    rw [BitVec.toNat_or, hsh, show (1#64 : BitVec 64).toNat = 1 from rfl]
    apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ i' =>
      rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ]
      have h1 : (x.toNat * 2) / 2 = x.toNat := by omega
      have h2 : (1 : Nat) / 2 = 0 := rfl
      have h3 : (x.toNat * 2 + 1) / 2 = x.toNat := by omega
      rw [h1, h2, h3, Nat.zero_testBit, Bool.or_false]
  change ((x <<< 1#64 ||| 1#64) >>> 1).toNat = x.toNat
  rw [BitVec.toNat_ushiftRight, hor, Nat.shiftRight_eq_div_pow, Nat.pow_one]; omega

private theorem nv_lkBox_and_one (x : BitVec 64) : (lkBox x &&& 1#64) = 1#64 := nv_box_and_one x
private theorem nv_lkBox_isTaggedScalar (x : BitVec 64) : isTaggedScalar (lkBox x) = true :=
  nv_box_isTaggedScalar x
private theorem nv_lkBox_unbox (x : BitVec 64) (hx : x.toNat < 2 ^ 63) :
    (lkBox x >>> 1#64) = x := nv_box_unbox x hx
private theorem nv_liveNameIn_intro {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1) :
    LiveNameIn H nvNameP nvConstNm :=
  ⟨1#64, (99#64 <<< 1#64) ||| 1#64,
   ⟨by decide, by decide, Or.inl ⟨nvObjName, nvH_name hH, rfl, rfl, rfl⟩⟩,
   rfl, Or.inl (Or.inl ⟨by decide, by decide⟩)⟩
private theorem nv_levelZero_db : LkLevel.zero.DepthBounded := by
  unfold LkLevel.DepthBounded LkLevel.structDepth lkLevelMaxDepth; decide
private theorem nv_liveExprIn_intro {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1) :
    LiveExprIn H nvConstP (.const nvConstNm []) :=
  ⟨nvNameP, 1#64,
   ⟨by decide, by decide, Or.inl ⟨nvObjConst, nvH_const hH, rfl, rfl, rfl⟩⟩,
   nv_liveNameIn_intro hH, rfl, fun _ h => by cases h⟩
private theorem nv_liveExprIn_sort0_intro {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1) :
    LiveExprIn H nvSort0P nvSort0E :=
  ⟨1#64, ⟨by decide, by decide, Or.inl ⟨nvObjSort0, nvH_sort0 hH, rfl, rfl, rfl⟩⟩,
   rfl, nv_levelZero_db⟩
private theorem nv_liveExprIn_pi_intro {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1) :
    LiveExprIn H nvPiP nvPiE :=
  ⟨1#64, nvSort0P, nvSort0P,
   ⟨by decide, by decide, Or.inl ⟨nvObjPi, nvH_pi hH, rfl, rfl, rfl⟩⟩,
   rfl, nv_liveExprIn_sort0_intro hH, nv_liveExprIn_sort0_intro hH⟩

private theorem nv_liveNameIn_inv {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {nm : LkName} (h : LiveNameIn H p nm) :
    (p = 1#64 ∧ nm = .anonymous) ∨ (p = nvNameP ∧ nm = nvConstNm) := by
  cases nm with
  | anonymous => exact Or.inl ⟨h, rfl⟩
  | str _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;> cases ht
  | num pre n =>
    obtain ⟨pp, np, hc, hpre, hnat⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨rfl, _, hobjs, _⟩ | ⟨_, ht, _⟩
    all_goals first | cases ht | (
      simp only [List.cons.injEq, and_true] at hobjs; rcases hobjs with ⟨rfl, rfl⟩
      have hpreAnon : pre = .anonymous := by
        cases pre with
        | anonymous => rfl
        | str _ _ | num _ _ => obtain ⟨_, _, hc', _, _⟩ := hpre; exact absurd hc'.2.1 (by decide)
      obtain ⟨hle, hbox⟩ := nv_liveNatIn_inv hH hnat
      have hlt : n < 2 ^ 63 := by unfold lkMaxSmallNat at hle; omega
      have htoN : (BitVec.ofNat 64 n).toNat = n := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hn99 : n = 99 := by
        have h1 := congrArg (fun x => (x >>> 1#64).toNat) hbox
        rw [show (((99#64 <<< 1#64) ||| 1#64) >>> 1#64).toNat = 99 by decide,
          nv_lkBox_unbox (BitVec.ofNat 64 n) (by rw [htoN]; exact hlt), htoN] at h1
        exact h1.symm
      subst hpreAnon; subst hn99; exact Or.inr ⟨rfl, rfl⟩)

private theorem nv_liveLevelIn_inv {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {u : LkLevel} (h : LiveLevelIn H p u) : p = 1#64 ∧ u = .zero := by
  cases u with
  | zero => exact ⟨h, rfl⟩
  | max _ u2 =>
    obtain ⟨_, vp, hc, _, hu2⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨rfl, _, hobjs, _⟩ | ⟨_, ht, _⟩
    all_goals first | cases ht | (
      simp only [List.cons.injEq, and_true] at hobjs; rcases hobjs with ⟨rfl, rfl⟩
      exact absurd (nv_liveLevelIn_inv hH hu2).1 (by decide))
  | succ _ | param _ | mvar _ =>
    obtain ⟨_, hc, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ |
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ <;> simp at ht hobjs
  | imax _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ |
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ <;> simp at ht hobjs

private theorem nv_liveLevelsIn_inv {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {us : List LkLevel} (h : LiveLevelsIn H p us) : p = 1#64 ∧ us = [] := by
  cases us with
  | nil => exact ⟨h, rfl⟩
  | cons _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;> cases ht

private theorem nv_liveLpsIn_inv {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {xs : List LkName} (h : LiveLpsIn H p xs) : p = 1#64 ∧ xs = [] := by
  cases xs with
  | nil => exact ⟨h, rfl⟩
  | cons _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;> cases ht

private theorem nv_liveCInfoIn_false {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {ci : LkConstInfo} (h : LiveCInfoIn H p ci) : False := by
  cases ci <;> (
    obtain ⟨_, hc, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, hobjs, hsc⟩ | ⟨_, ht, hobjs, hsc⟩ | ⟨_, ht, hobjs, hsc⟩ |
      ⟨_, ht, hobjs, hsc⟩ | ⟨_, ht, hobjs, hsc⟩ <;>
      first | (simp at ht hobjs; done) |
        (have hlen := congrArg List.length hsc; simp [scalarToBytes_length] at hlen))

private theorem nv_liveIndVal_false {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {iv : LkInductiveVal} (h : iv.Realizes H LkPersistMap.empty p) : False := by
  obtain ⟨_, _, _, _, _, _, _, hc, _⟩ := h
  rcases nv_ctor_cases hH hc with
    ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ |
    ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ <;> simp at hobjs

private theorem nv_liveDefnVal_false {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {dv : LkDefinitionVal} (h : dv.Realizes H LkPersistMap.empty p) : False := by
  obtain ⟨_, _, _, _, hc, _⟩ := h
  rcases nv_ctor_cases hH hc with
    ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ |
    ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ <;> simp at hobjs

private theorem nv_liveExprIn_inv {H : LkHeapMap} (hH : H = nvH0 ∨ H = nvH1)
    {p : BitVec 64} {e : LkExpr} (h : LiveExprIn H p e) :
    (p = nvConstP ∧ e = .const nvConstNm []) ∨
    (p = nvSort0P ∧ e = nvSort0E) ∨ (p = nvPiP ∧ e = nvPiE) := by
  cases e with
  | bvar _ | fvar _ | mvar _ | lit _ =>
    obtain ⟨_, hc, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ |
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ <;> simp at ht hobjs
  | sort u =>
    obtain ⟨up, hc, hu, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨rfl, _, hobjs, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
    all_goals first | cases ht | (
      simp only [List.cons.injEq, and_true] at hobjs; subst hobjs
      have ⟨_, hu0⟩ := nv_liveLevelIn_inv hH hu; subst hu0; exact Or.inr (Or.inl ⟨rfl, rfl⟩))
  | const nm us =>
    obtain ⟨np, usp, hc, hnm, hus, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨rfl, _, hobjs, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
    all_goals first | cases ht | (
      simp only [List.cons.injEq, and_true] at hobjs; rcases hobjs with ⟨rfl, rfl⟩
      have hnmEq : nm = nvConstNm := (nv_liveNameIn_inv hH hnm).elim
        (fun h1 => absurd h1.1 (by decide)) (fun h2 => h2.2)
      have husEq : us = [] := (nv_liveLevelsIn_inv hH hus).2
      subst hnmEq; subst husEq; exact Or.inl ⟨rfl, rfl⟩)
  | app _ _ | mdata _ _ =>
    obtain ⟨_, _, hc, _, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ <;> cases ht
  | lam _ _ _ _ | proj _ _ _ =>
    obtain ⟨_, _, _, hc, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ |
      ⟨_, ht, hobjs, _⟩ | ⟨_, ht, hobjs, _⟩ <;> simp at ht hobjs
  | forallE nm domE bodyE bi =>
    obtain ⟨np, dp, bp, hc, hnm, hdom, hbody⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, ht, _⟩ | ⟨rfl, _, hobjs, hsc⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩ | ⟨_, ht, _⟩
    all_goals first | cases ht | (
      simp only [List.cons.injEq, and_true] at hobjs; rcases hobjs with ⟨rfl, rfl, rfl⟩
      have hnmEq : nm = .anonymous := (nv_liveNameIn_inv hH hnm).elim
        (fun h1 => h1.2) (fun h2 => absurd h2.1 (by decide))
      have hdomEq : domE = nvSort0E := by
        rcases nv_liveExprIn_inv hH hdom with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact absurd h1 (by decide)
        · exact h2
        · exact absurd h3 (by decide)
      have hbodyEq : bodyE = nvSort0E := by
        rcases nv_liveExprIn_inv hH hbody with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h3, _⟩
        · exact absurd h1 (by decide)
        · exact h2
        · exact absurd h3 (by decide)
      have hbiEq : bi = .default := by
        have hlast := congrArg (fun xs => xs[8]?) hsc
        rw [List.getElem?_append_right (by rw [scalarToBytes_length]; decide),
          List.getElem?_append_right (by rw [scalarToBytes_length]; decide)] at hlast
        simp only [scalarToBytes_length, Ty.bytes, Ty.size] at hlast
        cases bi <;> simp [LkBinderInfo.toU8] at hlast <;> rfl
      subst hnmEq; subst hdomEq; subst hbodyEq; subst hbiEq; exact Or.inr (Or.inr ⟨rfl, rfl⟩))
  | letE _ _ _ _ _ =>
    obtain ⟨_, _, _, _, hc, _⟩ := h
    rcases nv_ctor_cases hH hc with
      ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ |
      ⟨_, _, hobjs, _⟩ | ⟨_, _, hobjs, _⟩ <;> simp at hobjs

/-! ## 4. Polymorphic `NvFrame`, Slab Memory, & `SF-C2` RC Transitions -/

private structure NvFrame where
  ext  : AllocMap
  head : BitVec 64
  P    : Mem 64 → Prop

private def nvByteAt (addr : BitVec 64) (b : UInt8) : Mem 64 := (∅ : Mem 64).insert addr b

private def nvExprCellsMem : Mem 64 → Prop :=
  cell64 (nvConstP + 8#64) nvNameP ⋆ (cell64 (nvConstP + 16#64) 1#64 ⋆
  (cell64 (nvPiP + 8#64) 1#64 ⋆ (cell64 (nvPiP + 16#64) nvSort0P ⋆
  (cell64 (nvPiP + 24#64) nvSort0P ⋆ cell64 (nvSort0P + 8#64) 1#64))))

private def nvCellsMem (head : BitVec 64) : Mem 64 → Prop :=
  cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) head ⋆ (cell64 (nvTc + 16#64) 0#64 ⋆
  (cell (t := i32) (nvTc + 32#64) 0#32 ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
  (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆ (cell64 (nvTcSt + 16#64) nvEnvP ⋆
  nvExprCellsMem)))))))

private def nvTempMem (H : LkHeapMap) (m : Mem 64) : Prop :=
  (H = nvH0 ∧ nvByteAt nvTempMeta 0 = m) ∨ (H = nvH1 ∧ nvByteAt nvTempMeta 1 = m)

private def nvSlabMem (ext : AllocMap) (m : Mem 64) : Prop :=
  (ext = AllocMap.empty ∧ (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) m) ∨
  (ext = allocMapAdd AllocMap.empty nvVec1 1#64 16 ∧
    (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32) m) ∨
  (ext = allocMapAdd AllocMap.empty nvVec2 3#64 32 ∧
    (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) m)

private def nvInvHCore (H : LkHeapMap) (ext : AllocMap) (head : BitVec 64) (Δ : VLCtx)
    (lps : List LkName) (_k : Nat) (m : Mem 64) : Prop :=
  (H = nvH0 ∨ H = nvH1) ∧ head = 1#64 ∧ Δ = .empty ∧ lps = [] ∧
  (ext = AllocMap.empty ∨ ext = allocMapAdd AllocMap.empty nvVec1 1#64 16 ∨
    ext = allocMapAdd AllocMap.empty nvVec2 3#64 32) ∧
  (nvCellsMem head ⋆ (nvTempMem H ⋆ nvSlabMem ext)) m

private def nvInvH (H : LkHeapMap) (Fr : NvFrame) (Δ : VLCtx) (lps : List LkName) (k : Nat)
    (m : Mem 64) : Prop :=
  (nvInvHCore H Fr.ext Fr.head Δ lps k ⋆ Fr.P) m

private theorem nv_h1_ne_h0 : nvH1 ≠ nvH0 := fun h => by
  have h1 := congrFun h nvTempP; rw [nvH1_temp, nvH0_temp] at h1; cases h1
private theorem nv_tempMem_eq0 : nvTempMem nvH0 = Eq (nvByteAt nvTempMeta 0) :=
  funext fun _ => propext ⟨fun h => h.elim And.right fun ⟨hc, _⟩ => (nv_h1_ne_h0 hc.symm).elim,
    fun h => Or.inl ⟨rfl, h⟩⟩
private theorem nv_tempMem_eq1 : nvTempMem nvH1 = Eq (nvByteAt nvTempMeta 1) :=
  funext fun _ => propext ⟨fun h => h.elim (fun ⟨hc, _⟩ => (nv_h1_ne_h0 hc).elim) And.right,
    fun h => Or.inr ⟨rfl, h⟩⟩
private theorem nv_ext1_ne_empty : allocMapAdd AllocMap.empty nvVec1 1#64 16 ≠ AllocMap.empty :=
  fun h => by have h1 := congrFun h nvVec1; rw [allocMapAdd_lookup_self (by decide)] at h1; cases h1
private theorem nv_ext2_ne_empty : allocMapAdd AllocMap.empty nvVec2 3#64 32 ≠ AllocMap.empty :=
  fun h => by have h1 := congrFun h nvVec2; rw [allocMapAdd_lookup_self (by decide)] at h1; cases h1
private theorem nv_ext2_ne_ext1 :
    allocMapAdd AllocMap.empty nvVec2 3#64 32 ≠ allocMapAdd AllocMap.empty nvVec1 1#64 16 := by
  intro h; have h1 := congrFun h nvVec2; rw [allocMapAdd_lookup_self (by decide)] at h1
  simp [allocMapAdd, AllocMap.insert, AllocMap.empty, show nvVec2 ≠ nvVec1 by decide] at h1
private theorem nv_slabMem_0 :
    nvSlabMem AllocMap.empty =
      (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) :=
  funext fun _ => propext ⟨fun h => h.elim And.right fun h => h.elim
    (fun ⟨hc, _⟩ => (nv_ext1_ne_empty hc.symm).elim)
    (fun ⟨hc, _⟩ => (nv_ext2_ne_empty hc.symm).elim), fun h => Or.inl ⟨rfl, h⟩⟩
private theorem nv_slabMem_1 :
    nvSlabMem (allocMapAdd AllocMap.empty nvVec1 1#64 16) =
      (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32) :=
  funext fun _ => propext ⟨fun h => h.elim (fun ⟨hc, _⟩ => (nv_ext1_ne_empty hc).elim) fun h =>
    h.elim And.right fun ⟨hc, _⟩ => (nv_ext2_ne_ext1 hc.symm).elim,
    fun h => Or.inr (Or.inl ⟨rfl, h⟩)⟩
private theorem nv_slabMem_2 :
    nvSlabMem (allocMapAdd AllocMap.empty nvVec2 3#64 32) =
      (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) :=
  funext fun _ => propext ⟨fun h => h.elim (fun ⟨hc, _⟩ => (nv_ext2_ne_empty hc).elim) fun h =>
    h.elim (fun ⟨hc, _⟩ => (nv_ext2_ne_ext1 hc).elim) And.right,
    fun h => Or.inr (Or.inr ⟨rfl, h⟩)⟩

private theorem nv_bv_mul8 {x : BitVec 64} (hx : x.toNat * 8 < 2 ^ 64) :
    x * 8#64 = BitVec.ofNat 64 (x.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (8 : Nat) % 2 ^ 64 = 8 by decide, Nat.mod_eq_of_lt hx]

private theorem nv_u64VecMem_to_bytes {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {m : Mem 64} (hc : cap ≠ 0#64)
    (hv : u64VecMem data sz cap capB ptrs m) :
    ∃ bs : List UInt8, bs.length = capB ∧
      bs.take (sz.toNat * 8) = bytesOf (t := i64) ptrs ∧ bytes data bs m := by
  simp only [u64VecMem, hc, ↓reduceIte] at hv
  rcases hv with ⟨_, _, hlen, hszLe, _, _, _, hcapAc, hfit, hsep⟩
  have hmul : data + sz * 8#64 = data + BitVec.ofNat 64 (sz.toNat * 8) := by
    rw [nv_bv_mul8 (by omega)]
  rw [array64_eq_bytes data ptrs (by omega), hmul] at hsep
  obtain ⟨m1, m2, hu, hd, h1, ⟨tail, htailLen, h2⟩⟩ := sep_iff.mp hsep
  have hprefLen : (bytesOf (t := i64) ptrs).length = sz.toNat * 8 := by
    rw [bytesOf_length]; change 8 * ptrs.length = sz.toNat * 8; omega
  refine ⟨bytesOf (t := i64) ptrs ++ tail, by simp [hprefLen, htailLen]; omega,
    by rw [← hprefLen, List.take_left], ?_⟩
  exact bytes_append_imp_len data (bytesOf (t := i64) ptrs) tail (sz.toNat * 8) hprefLen
    (by omega) m (sep_iff.mpr ⟨m1, m2, hu, hd, h1, h2.symm⟩)

private theorem nv_u64VecMem_to_region {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {m : Mem 64} (hc : cap ≠ 0#64)
    (hv : u64VecMem data sz cap capB ptrs m) : region data capB m := by
  obtain ⟨bs, hbsLen, _, hbytes⟩ := nv_u64VecMem_to_bytes hc hv
  exact ⟨bs, hbsLen, hbytes.symm⟩

private theorem nv_byte_get_set {addr : BitVec 64} {b0 b1 : UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq (nvByteAt addr b0) ⋆ R) m) :
    m[addr]? = some b0 ∧ (Eq (nvByteAt addr b1) ⋆ R) (m.insert addr b1) := by
  obtain ⟨m1, m2, hu, hd, rfl, hR⟩ := sep_iff.mp h
  have hmem1 : addr ∈ nvByteAt addr b0 := by simp [nvByteAt]
  have hnm2 : addr ∉ m2 := fun h2 =>
    (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd addr)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem1, h2⟩)
  have hget : m[addr]? = some b0 := by
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnm2]; simp [nvByteAt]
  refine ⟨hget, sep_iff.mpr ⟨nvByteAt addr b1, m2, ?_, ?_, rfl, hR⟩⟩
  · apply Std.ExtHashMap.ext_getElem?; intro k
    rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_insert]
    by_cases hk : addr = k
    · subst hk; rw [Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_eq_none hnm2]
      simp [nvByteAt]
    · simp [nvByteAt, hk, Std.ExtHashMap.getElem?_union]
  · rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at hk
    have hkEq : addr = k := by simpa [nvByteAt] using hk.1
    exact hnm2 (hkEq ▸ hk.2)

private def nvCopyAt (m0 m : Mem 64) (src dst : BitVec 64) : Nat → Mem 64
  | 0 => m
  | k + 1 =>
    let m' := nvCopyAt m0 m src dst k
    match m0[src + BitVec.ofNat 64 k]? with
    | some b => m'.insert (dst + BitVec.ofNat 64 k) b
    | none => m'

private theorem nvCopyAt_getElem? (m0 m : Mem 64) (src dst : BitVec 64)
    (hfit : dst.toNat + 16 < 2 ^ 64) :
    ∀ (k : Nat) (_hk : k ≤ 16) (a : BitVec 64),
      (∀ (j : Nat), j < k → a = dst + BitVec.ofNat 64 j →
        ∀ b, m0[src + BitVec.ofNat 64 j]? = some b →
          (nvCopyAt m0 m src dst k)[a]? = some b) ∧
      ((∀ (j : Nat), j < k → a ≠ dst + BitVec.ofNat 64 j) →
        (nvCopyAt m0 m src dst k)[a]? = m[a]?)
  | 0, _, a => ⟨fun _ hj => absurd hj (Nat.not_lt_zero _), fun _ => rfl⟩
  | k + 1, hk, a => by
    have ih := nvCopyAt_getElem? m0 m src dst hfit k (by omega) a
    have hinj : ∀ j < k, dst + BitVec.ofNat 64 k ≠ dst + BitVec.ofNat 64 j := fun j hj heq => by
      have h1 := congrArg BitVec.toNat heq
      rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1
      omega
    dsimp only [nvCopyAt]
    refine ⟨fun j hj ha b hb => ?_, fun hne => ?_⟩
    · by_cases hjk : j = k
      · subst hjk; rw [hb, Std.ExtHashMap.getElem?_insert, beq_iff_eq.mpr ha.symm]; rfl
      · have hjlt : j < k := by omega
        have hneK : dst + BitVec.ofNat 64 k ≠ a := by rw [ha]; exact hinj j hjlt
        cases hmk : m0[src + BitVec.ofNat 64 k]? with
        | none => exact ih.1 j hjlt ha b hb
        | some bk =>
          rw [Std.ExtHashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hneK]
          exact ih.1 j hjlt ha b hb
    · have hneK : dst + BitVec.ofNat 64 k ≠ a := (hne k (Nat.lt_succ_self k)).symm
      cases hmk : m0[src + BitVec.ofNat 64 k]? with
      | none => exact ih.2 fun j hj => hne j (Nat.lt_succ_of_lt hj)
      | some bk =>
        rw [Std.ExtHashMap.getElem?_insert, beq_eq_false_iff_ne.mpr hneK]
        exact ih.2 fun j hj => hne j (Nat.lt_succ_of_lt hj)

private theorem nv_at_getElem? {bs : List UInt8} {base : BitVec 64}
    (hfit : bs.length ≤ 2 ^ 64) {j : Nat} (hj : j < bs.length) :
    (bs.At base)[base + BitVec.ofNat 64 j]? = some bs[j] := by
  rw [← Std.ExtHashMap.get?_eq_getElem?, get?_At_idx bs base j (by omega) hfit,
    List.getElem?_eq_getElem hj]

private theorem nv_copy16_sep {bs1 bs2a : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (h1 : bs1.length = 16) (h2 : bs2a.length = 16)
    (hm : (bytes nvVec1 bs1 ⋆ (bytes nvVec2 bs2a ⋆ R)) m) :
    (bytes nvVec1 bs1 ⋆ (bytes nvVec2 bs1 ⋆ R)) (nvCopyAt m m nvVec1 nvVec2 16) := by
  obtain ⟨m1, m23, hu1, hd1, hb1, hm23⟩ := sep_iff.mp hm
  obtain ⟨m2, mR, hu2, hd2, hb2, hR⟩ := sep_iff.mp hm23
  have hm1Eq : m1 = bs1.At nvVec1 := hb1.symm
  have hm2Eq : m2 = bs2a.At nvVec2 := hb2.symm
  have hnm : ∀ a, a ∈ bs2a.At nvVec2 ↔ a ∈ bs1.At nvVec2 := fun a => by simp [mem_At_iff, h1, h2]
  have hd2' : bs1.At nvVec2 ∩ mR = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2 a)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]
          exact ⟨hm2Eq ▸ (hnm a).mpr ha.1, ha.2⟩)
  have hd1' : m1 ∩ (bs1.At nvVec2 ∪ mR) = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    have ha23 : a ∈ m23 := by
      have hs := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha.2
      rw [Std.ExtHashMap.getElem?_union] at hs
      rw [← hu2, Std.ExtHashMap.mem_iff_isSome_getElem?, Std.ExtHashMap.union_eq,
        Std.ExtHashMap.getElem?_union]
      cases hmR : mR[a]? with
      | some _ => simp
      | none =>
        rw [hmR] at hs
        have h1a : a ∈ bs1.At nvVec2 :=
          Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa using hs)
        have h2a : a ∈ m2 := hm2Eq ▸ (hnm a).mpr h1a
        simpa using Std.ExtHashMap.mem_iff_isSome_getElem?.mp h2a
    exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 a)
      (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha.1, ha23⟩)
  refine sep_iff.mpr ⟨m1, bs1.At nvVec2 ∪ mR, ?_, hd1', hb1,
    sep_iff.mpr ⟨bs1.At nvVec2, mR, rfl, hd2', rfl, hR⟩⟩
  apply Std.ExtHashMap.ext_getElem?; intro a
  have hcopy := nvCopyAt_getElem? m m nvVec1 nvVec2 (by decide) 16 (Nat.le_refl _) a
  by_cases ha2 : a ∈ bs1.At nvVec2
  · rw [mem_At_iff] at ha2; obtain ⟨j, hj, rfl⟩ := ha2
    have hsrc : m[nvVec1 + BitVec.ofNat 64 j]? = some bs1[j] := by
      have ha1 : nvVec1 + BitVec.ofNat 64 j ∈ m1 :=
        hm1Eq ▸ ((mem_At_iff bs1 nvVec1 _).mpr ⟨j, hj, rfl⟩)
      have hna23 : nvVec1 + BitVec.ofNat 64 j ∉ m23 := fun hx =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd1 _)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨ha1, hx⟩)
      rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hna23, hm1Eq]
      exact nv_at_getElem? (by rw [h1]; decide) hj
    rw [hcopy.1 j (by omega) rfl _ hsrc]
    have hnaR : nvVec2 + BitVec.ofNat 64 j ∉ mR := fun hx =>
      (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd2' _)
        (by rw [Std.ExtHashMap.mem_inter_iff]
            exact ⟨(mem_At_iff bs1 nvVec2 _).mpr ⟨j, hj, rfl⟩, hx⟩)
    rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union, Std.ExtHashMap.getElem?_union,
      Std.ExtHashMap.getElem?_eq_none hnaR, nv_at_getElem? (by rw [h1]; decide) hj]
    rfl
  · have hne : ∀ j < 16, a ≠ nvVec2 + BitVec.ofNat 64 j := fun j hj heq =>
      ha2 ((mem_At_iff bs1 nvVec2 _).mpr ⟨j, by omega, heq⟩)
    rw [hcopy.2 hne, ← hu1, ← hu2]
    have hna2 : a ∉ m2 := fun hx => ha2 ((hnm a).mp (hm2Eq ▸ hx))
    simp only [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]
    rw [Std.ExtHashMap.getElem?_eq_none hna2, Std.ExtHashMap.getElem?_eq_none ha2]

private def nvCellEqTemp (m : Mem 64) (a : BitVec 64) : Bool :=
  (List.range 8).all fun i => m[a + BitVec.ofNat 64 i]? == (scalarToBytes i64 nvTempP)[i]?

private def nvSliceHasTemp (m : Mem 64) (data : BitVec 64) : Nat → Bool
  | 0 => false
  | k + 1 => nvCellEqTemp m (data + BitVec.ofNat 64 (k * 8)) || nvSliceHasTemp m data k

private theorem nv_scalarToBytes_inj {x y : BitVec 64}
    (h : scalarToBytes i64 x = scalarToBytes i64 y) : x = y := by
  have h1 := congrArg (scalarFromBytes i64) h
  rwa [scalarFromBytes_toBytes i64 rfl, scalarFromBytes_toBytes i64 rfl] at h1

private theorem nv_cellEqTemp_iff {a v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a v ⋆ R) m) : nvCellEqTemp m a = decide (v = nvTempP) := by
  obtain ⟨m1, m2, hu, hd, h1, _⟩ := sep_iff.mp hm
  have hget : ∀ i (hi : i < 8), m[a + BitVec.ofNat 64 i]? = (scalarToBytes i64 v)[i]? :=
    fun i hi => by
      have hlen : (scalarToBytes i64 v).length = 8 := by rw [scalarToBytes_length]; rfl
      have hm1Eq : m1 = (scalarToBytes i64 v).At a := h1.symm
      have hmem1 : a + BitVec.ofNat 64 i ∈ m1 :=
        hm1Eq ▸ (mem_At_iff (scalarToBytes i64 v) a _).mpr ⟨i, by omega, rfl⟩
      have hnm2 : a + BitVec.ofNat 64 i ∉ m2 := fun h2 =>
        (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmem1, h2⟩)
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
        Std.ExtHashMap.getElem?_eq_none hnm2, hm1Eq,
        nv_at_getElem? (by rw [hlen]; decide) (by omega),
        List.getElem?_eq_getElem (by omega)]
      rfl
  unfold nvCellEqTemp
  by_cases hv : v = nvTempP
  · subst hv; rw [decide_eq_true rfl, List.all_eq_true]
    intro i hi; rw [List.mem_range] at hi; rw [hget i hi]; simp
  · rw [decide_eq_false hv]; apply Bool.eq_false_iff.mpr; intro hall
    rw [List.all_eq_true] at hall
    have heq : scalarToBytes i64 v = scalarToBytes i64 nvTempP := by
      apply List.ext_getElem (by simp [scalarToBytes_length])
      intro i hi1 hi2
      have hi8 : i < 8 := by rw [scalarToBytes_length] at hi1; exact hi1
      have hbi := hall i (List.mem_range.mpr hi8)
      rw [hget i hi8, beq_iff_eq, List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2] at hbi
      exact Option.some.inj hbi
    exact hv (nv_scalarToBytes_inj heq)

private theorem nv_sliceHasTemp_iff {data sz cap : BitVec 64} {capB : Nat}
    {ptrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64}
    (hc : cap ≠ 0#64) (hm : (u64VecMem data sz cap capB ptrs ⋆ F) m) :
    nvSliceHasTemp m data sz.toNat = decide (nvTempP ∈ ptrs) := by
  obtain ⟨_, _, _, _, hv, _⟩ := sep_iff.mp hm
  simp only [u64VecMem, hc, ↓reduceIte] at hv
  rcases hv with ⟨_, _, hlen, hszLe, _, _, _, hcapAc, hfit, _⟩
  have haux : ∀ k (hk : k ≤ ptrs.length),
      nvSliceHasTemp m data k = decide (nvTempP ∈ ptrs.take k) := by
    intro k; induction k with
    | zero => intro _; rfl
    | succ j ih =>
      intro hk
      have hjLt : j < ptrs.length := by omega
      have htake : ptrs.take (j + 1) = ptrs.take j ++ [ptrs[j]'hjLt] :=
        List.take_succ_eq_append_getElem hjLt
      have hbj : (BitVec.ofNat 64 j).toNat = j := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      obtain ⟨R, hcell⟩ := u64VecMem_getElem_cell (i := BitVec.ofNat 64 j) hm (by omega)
      have hmul : BitVec.ofNat 64 j * 8#64 = BitVec.ofNat 64 (j * 8) := by
        rw [nv_bv_mul8 (by omega), hbj]
      have hget : ptrs[(BitVec.ofNat 64 j).toNat]'(by omega) = ptrs[j]'hjLt := by simp [hbj]
      rw [hmul, hget] at hcell
      have h1 := nv_cellEqTemp_iff hcell
      simp only [nvSliceHasTemp, h1, ih (by omega), htake, List.mem_append, List.mem_singleton]
      by_cases hA : ptrs[j]'hjLt = nvTempP <;> by_cases hB : nvTempP ∈ ptrs.take j
      · simp [hA, hB]
      · simp [hA, hB]
      · simp [hA, hB, Ne.symm hA]
      · simp [hA, hB, Ne.symm hA]
  rw [← hlen, haux ptrs.length (Nat.le_refl _), List.take_length]

private theorem nv_mem_disj_union {P Q : Mem 64 → Prop} {lo1 hi1 lo2 hi2 : Nat} {m1 m2 : Mem 64}
    (h1 : P m1) (h2 : Q m2)
    (hb1 : ∀ a ∈ m1, lo1 ≤ a.toNat ∧ a.toNat < hi1)
    (hb2 : ∀ a ∈ m2, lo2 ≤ a.toNat ∧ a.toNat < hi2)
    (hle1 : lo1 ≤ hi1) (hle2 : lo2 ≤ hi2) (hdisj : hi1 ≤ lo2) :
    (P ⋆ Q) (m1 ∪ m2) ∧ ∀ a ∈ (m1 ∪ m2), lo1 ≤ a.toNat ∧ a.toNat < hi2 := by
  have hd : m1 ∩ m2 = ∅ := by
    rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
    rw [Std.ExtHashMap.mem_inter_iff] at ha
    have := hb1 a ha.1; have := hb2 a ha.2; omega
  refine ⟨sep_iff.mpr ⟨m1, m2, rfl, hd, h1, h2⟩, fun a ha => ?_⟩
  have hsome : (m1 ∪ m2)[a]?.isSome := Std.ExtHashMap.mem_iff_isSome_getElem?.mp ha
  rw [Std.ExtHashMap.getElem?_union] at hsome
  cases hm2 : m2[a]? with
  | some _ =>
    have ha2 : a ∈ m2 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm2])
    have := hb2 a ha2; omega
  | none =>
    rw [hm2] at hsome
    have ha1 : a ∈ m1 := Std.ExtHashMap.mem_iff_isSome_getElem?.mpr (by simpa using hsome)
    have := hb1 a ha1; omega

private theorem nv_at_range {bs : List UInt8} {base : BitVec 64}
    (hfit : base.toNat + bs.length < 2 ^ 64) :
    ∀ a ∈ bs.At base, base.toNat ≤ a.toNat ∧ a.toNat < base.toNat + bs.length := by
  intro a ha
  rw [mem_At_iff] at ha; obtain ⟨i, hi, rfl⟩ := ha
  have hadd : (base + BitVec.ofNat 64 i).toNat = base.toNat + i := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  omega

private theorem nv_m1_exists :
    ∃ m1 : Mem 64, nvInvH nvH1 ⟨AllocMap.empty, 1#64, emp⟩ .empty [] 0 m1 := by
  have mkC : ∀ (t : Ty) (a : BitVec 64) (v : Val t), a.toNat + t.bytes < 2 ^ 64 →
      ∀ x ∈ (scalarToBytes t v).At a, a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + t.bytes :=
    fun t a v h => by
      simpa [scalarToBytes_length] using nv_at_range (bs := scalarToBytes t v) (base := a)
        (by rw [scalarToBytes_length]; exact h)
  have mkB : ∀ (a : BitVec 64) (b : UInt8),
      ∀ x ∈ nvByteAt a b, a.toNat ≤ x.toNat ∧ x.toNat < a.toNat + 1 := fun a b x hx => by
    have heq : a = x := by simpa [nvByteAt] using hx
    subst heq; omega
  have add64 : ∀ {P : Mem 64 → Prop} {lo hi : Nat} {m1 : Mem 64} (a v : BitVec 64),
      P m1 → (∀ x ∈ m1, lo ≤ x.toNat ∧ x.toNat < hi) → lo ≤ hi → hi ≤ a.toNat →
      a.toNat + 8 < 2 ^ 64 →
      (P ⋆ cell64 a v) (m1 ∪ (scalarToBytes i64 v).At a) ∧
      ∀ x ∈ (m1 ∪ (scalarToBytes i64 v).At a), lo ≤ x.toNat ∧ x.toNat < a.toNat + 8 :=
    fun a v h1 hb1 hle1 hdisj hfit =>
      nv_mem_disj_union h1 rfl hb1 (mkC i64 a v hfit) hle1 (Nat.le_add_right _ _) hdisj
  have add32 : ∀ {P : Mem 64 → Prop} {lo hi : Nat} {m1 : Mem 64} (a : BitVec 64) (v : BitVec 32),
      P m1 → (∀ x ∈ m1, lo ≤ x.toNat ∧ x.toNat < hi) → lo ≤ hi → hi ≤ a.toNat →
      a.toNat + 4 < 2 ^ 64 →
      (P ⋆ cell (t := i32) a v) (m1 ∪ (scalarToBytes i32 v).At a) ∧
      ∀ x ∈ (m1 ∪ (scalarToBytes i32 v).At a), lo ≤ x.toNat ∧ x.toNat < a.toNat + 4 :=
    fun a v h1 hb1 hle1 hdisj hfit =>
      nv_mem_disj_union h1 rfl hb1 (mkC i32 a v hfit) hle1 (Nat.le_add_right _ _) hdisj
  have h12 := add64 (nvTc + 8#64) 1#64 (P := cell64 nvTc nvTcSt) rfl
    (mkC i64 nvTc nvTcSt (by decide)) (by decide) (by decide) (by decide)
  have h13 := add64 (nvTc + 16#64) 0#64 h12.1 h12.2 (by decide) (by decide) (by decide)
  have h14 := add32 (nvTc + 32#64) 0#32 h13.1 h13.2 (by decide) (by decide) (by decide)
  have h15 := add32 (nvTc + 72#64) 0#32 h14.1 h14.2 (by decide) (by decide) (by decide)
  have h16 := add64 nvTcSt nvRt h15.1 h15.2 (by decide) (by decide) (by decide)
  have h17 := add64 (nvTcSt + 8#64) nvPool h16.1 h16.2 (by decide) (by decide) (by decide)
  have h18 := add64 (nvTcSt + 16#64) nvEnvP h17.1 h17.2 (by decide) (by decide) (by decide)
  have h19 := add64 (nvConstP + 8#64) nvNameP h18.1 h18.2 (by decide) (by decide) (by decide)
  have h20 := add64 (nvConstP + 16#64) 1#64 h19.1 h19.2 (by decide) (by decide) (by decide)
  have h21 := add64 (nvPiP + 8#64) 1#64 h20.1 h20.2 (by decide) (by decide) (by decide)
  have h22 := add64 (nvPiP + 16#64) nvSort0P h21.1 h21.2 (by decide) (by decide) (by decide)
  have h23 := add64 (nvPiP + 24#64) nvSort0P h22.1 h22.2 (by decide) (by decide) (by decide)
  have h24 := add64 (nvSort0P + 8#64) 1#64 h23.1 h23.2 (by decide) (by decide) (by decide)
  have cv1 := nv_at_range (bs := List.replicate 16 0) (base := nvVec1) (by decide)
  have cv2 := nv_at_range (bs := List.replicate 32 0) (base := nvVec2) (by decide)
  simp only [List.length_replicate] at cv1 cv2
  have hv12 := nv_mem_disj_union (P := region nvVec1 16) (Q := region nvVec2 32)
    ⟨List.replicate 16 0, List.length_replicate, rfl⟩
    ⟨List.replicate 32 0, List.length_replicate, rfl⟩ cv1 cv2 (by decide) (by decide) (by decide)
  have hmv := nv_mem_disj_union (P := Eq (nvByteAt nvVecMeta 0)) rfl hv12.1 (mkB _ _) hv12.2
    (by decide) (by decide) (by decide)
  have htmv := nv_mem_disj_union (P := Eq (nvByteAt nvTempMeta 1)) rfl hmv.1 (mkB _ _) hmv.2
    (by decide) (by decide) (by decide)
  have hall := nv_mem_disj_union h24.1 htmv.1 h24.2 htmv.2 (by decide) (by decide) (by decide)
  obtain ⟨m1, h1⟩ : ∃ m1 : Mem 64, (nvCellsMem 1#64 ⋆ (Eq (nvByteAt nvTempMeta 1) ⋆
      (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)))) m1 :=
    ⟨_, by simpa only [nvCellsMem, nvExprCellsMem, sep_assoc] using hall.1⟩
  refine ⟨m1, ?_⟩
  rw [nvInvH, sep_emp]
  refine ⟨Or.inr rfl, rfl, rfl, rfl, Or.inl rfl, ?_⟩
  exact sep_mono_r (fun _ ht =>
    sep_mono (fun _ h => Or.inr ⟨rfl, h⟩) (sep_mono_r (fun _ hs => Or.inl ⟨rfl, hs⟩) ht)) h1

private def nvGammaExt : Env := fun nm as bs xs m Q _ =>
  match nm with
  | "lk_inc" =>
    if h1 : as = [i64] then if h2 : bs = [] then
      let o := (h1 ▸ xs).1
      if o = 0#64 ∨ isTaggedScalar o = true then (h2 ▸ Q) () m
      else True
    else False else False
  | "lk_dec" =>
    if h1 : as = [i64, i64] then if h2 : bs = [i32] then
      let (_, o, ()) := h1 ▸ xs
      if o = nvTempP ∧ m[nvTempMeta]? = some 1 then (h2 ▸ Q) (0#32, ()) (m.insert nvTempMeta 0)
      else (h2 ▸ Q) (0#32, ()) m
    else False else False
  | "lk_tc_set_err" => if h : bs = [] then (h ▸ Q) () m else False
  | "lk_obj_tag" =>
    if h1 : as = [i64] then if h2 : bs = [i32] then
      let e := (h1 ▸ xs).1
      (h2 ▸ Q) (if e = nvConstP then 4#32 else if e = nvSort0P then 3#32
        else if e = nvPiP then 7#32 else 0#32, ()) m
    else False else False
  | "lk_ctor_get" =>
    if h1 : as = [i64, i32] then if h2 : bs = [i64] then
      lkCtorGetSpec (h1 ▸ xs) m (h2 ▸ Q) (fun _ _ _ _ => False)
    else False else False
  | "lk_expr_binder_info" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_expr_has_loose_bvars" => if h : bs = [i32] then (h ▸ Q) (0#32, ()) m else False
  | "lk_list_length" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_check_level" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_name_eq" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [i32] then
      let (_, a, b, ()) := h1 ▸ xs
      (h2 ▸ Q) (if a = b then 1#32 else 0#32, ()) m
    else False else False
  | "lk_env_find_rt" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_to_proj_idx" =>
    if h1 : as = [i64] then if h2 : bs = [i64] then
      let x := (h1 ▸ xs).1
      (h2 ▸ Q) (if (x &&& 1#64) = 0#64 then 0xFFFFFFFFFFFFFFFF#64 else x >>> 1#64, ()) m
    else False else False
  | "lk_box" =>
    if h1 : as = [i64] then if h2 : bs = [i64] then
      let i := (h1 ▸ xs).1
      (h2 ▸ Q) ((i <<< 1#64) ||| 1#64, ()) m
    else False else False
  | "lk_expr_mk_proj" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_mk_sort" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_level_mk_imax" => if h : bs = [i64] then (h ▸ Q) (1#64, ()) m else False
  | "lk_expr_instantiate_lparams" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_cheap_beta_reduce" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_instantiate1" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_instantiate_rev" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_cdecl_fresh" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_ldecl_fresh" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_mk_pi" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_lctx_validate_fvars" => if h : bs = [i32] then (h ▸ Q) (1#32, ()) m else False
  | "lk_tc_vec_next_cap" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_expr_get_app_num_args" => if h : bs = [i64] then (h ▸ Q) (0#64, ()) m else False
  | "lk_tc_u64_vec_alloc" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [i64] then
      let (_, d, n, ()) := h1 ▸ xs
      if d = 0#64 ∧ n = 1#64 ∧ m[nvVecMeta]? = some 0 then
        (h2 ▸ Q) (nvVec1, ()) (m.insert nvVecMeta 1)
      else if d = nvVec1 ∧ n = 3#64 ∧ m[nvVecMeta]? = some 1 then
        (h2 ▸ Q) (nvVec2, ()) ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2)
      else (h2 ▸ Q) (0#64, ()) m
    else False else False
  | "lk_tc_u64_vec_free" =>
    if h1 : as = [i64, i64] then if h2 : bs = [] then
      let (_, d, ()) := h1 ▸ xs
      if (d = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨ (d = nvVec2 ∧ m[nvVecMeta]? = some 2) then
        (h2 ▸ Q) () (m.insert nvVecMeta 0)
      else (h2 ▸ Q) () m
    else False else False
  | "lk_tc_obj_vec_free" =>
    if h1 : as = [i64, i64, i64] then if h2 : bs = [] then
      let (_, d, sz, ()) := h1 ▸ xs
      let m1 :=
        if (d = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨ (d = nvVec2 ∧ m[nvVecMeta]? = some 2) then
          m.insert nvVecMeta 0
        else m
      let m2 :=
        if d ≠ 0#64 ∧ m[nvTempMeta]? = some 1 ∧ nvSliceHasTemp m d sz.toNat then
          m1.insert nvTempMeta 0
        else m1
      (h2 ▸ Q) () m2
    else False else False
  | _ => False

/-! ## 5. Concrete Slab & RC Verification Lemmas for `nvInvH` -/

private theorem nv_peel {A B X : Mem 64 → Prop} {mx : Mem 64}
    (hm : (A ⋆ B) mx) (hk : ∀ m', B m' → ∃ R, (X ⋆ R) m') : ∃ R, (X ⋆ R) mx := by
  obtain ⟨ma, mb, hua, hda, hA, hB⟩ := sep_iff.mp hm
  obtain ⟨R, hXR⟩ := hk mb hB
  exact ⟨A ⋆ R, by have t : (A ⋆ (X ⋆ R)) _ := sep_iff.mpr ⟨ma, mb, hua, hda, hA, hXR⟩
                   rwa [sep_comm_l] at t⟩

private theorem nv_inv_ptrs {H Fr Δ lps k m} (h : nvInvH H Fr Δ lps k m) :
    (∃ R1, (cell64 nvTc nvTcSt ⋆ R1) m) ∧ (∃ R2, (cell64 nvTcSt nvRt ⋆ R2) m) ∧
    (∃ R3, (cell64 (nvTcSt + 8#64) nvPool ⋆ R3) m) ∧
    (∃ R4, (cell64 (nvTcSt + 16#64) nvEnvP ⋆ R4) m) ∧
    (∃ ds R5, (cell (t := i32) (nvTc + 32#64) ds ⋆ R5) m) ∧
    (∃ err R6, (cell (t := i32) (nvTc + 72#64) err ⋆ R6) m) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, hmem⟩, hF⟩ := sep_iff.mp h
  have hmem' : (nvCellsMem Fr.head ⋆ (nvTempMem H ⋆ nvSlabMem Fr.ext ⋆ Fr.P)) m := by
    have t : ((nvCellsMem Fr.head ⋆ (nvTempMem H ⋆ nvSlabMem Fr.ext)) ⋆ Fr.P) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    simpa only [sep_assoc] using t
  unfold nvCellsMem at hmem'; simp only [sep_assoc] at hmem'
  have p5 : ∀ {X}, (∀ m', (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆
      (cell64 (nvTcSt + 16#64) nvEnvP ⋆ (nvExprCellsMem ⋆
      (nvTempMem H ⋆ (nvSlabMem Fr.ext ⋆ Fr.P)))))) m' → ∃ R, (X ⋆ R) m') → ∃ R, (X ⋆ R) m :=
    fun hk => nv_peel hmem' fun _ h => nv_peel h fun _ h => nv_peel h fun _ h =>
      nv_peel h fun _ h => nv_peel h hk
  exact ⟨⟨_, hmem'⟩, p5 fun _ h => ⟨_, h⟩, p5 fun _ h => nv_peel h fun _ h => ⟨_, h⟩,
    p5 fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => ⟨_, h⟩,
    ⟨0#32, nv_peel hmem' fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => ⟨_, h⟩⟩,
    ⟨0#32, nv_peel hmem' fun _ h => nv_peel h fun _ h => nv_peel h fun _ h =>
      nv_peel h fun _ h => ⟨_, h⟩⟩⟩

private theorem nv_expr_cells {H Fr Δ lps k m} (hm : nvInvH H Fr Δ lps k m) :
    (∃ R, (cell64 (nvConstP + 8#64) nvNameP ⋆ R) m) ∧
    (∃ R, (cell64 (nvConstP + 16#64) 1#64 ⋆ R) m) ∧
    (∃ R, (cell64 (nvPiP + 8#64) 1#64 ⋆ R) m) ∧
    (∃ R, (cell64 (nvPiP + 16#64) nvSort0P ⋆ R) m) ∧
    (∃ R, (cell64 (nvPiP + 24#64) nvSort0P ⋆ R) m) ∧
    (∃ R, (cell64 (nvSort0P + 8#64) 1#64 ⋆ R) m) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, _, _, _, _, hmem⟩, hF⟩ := sep_iff.mp hm
  have hm' : (nvCellsMem Fr.head ⋆ (nvTempMem H ⋆ nvSlabMem Fr.ext ⋆ Fr.P)) m := by
    have t : ((nvCellsMem Fr.head ⋆ (nvTempMem H ⋆ nvSlabMem Fr.ext)) ⋆ Fr.P) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    simpa only [sep_assoc] using t
  unfold nvCellsMem nvExprCellsMem at hm'; simp only [sep_assoc] at hm'
  have p8 : ∀ {X : Mem 64 → Prop},
      (∀ m', (cell64 (nvConstP + 8#64) nvNameP ⋆ (cell64 (nvConstP + 16#64) 1#64 ⋆
        (cell64 (nvPiP + 8#64) 1#64 ⋆ (cell64 (nvPiP + 16#64) nvSort0P ⋆
        (cell64 (nvPiP + 24#64) nvSort0P ⋆ (cell64 (nvSort0P + 8#64) 1#64 ⋆
        (nvTempMem H ⋆ (nvSlabMem Fr.ext ⋆ Fr.P)))))))) m' → ∃ R, (X ⋆ R) m') →
      ∃ R, (X ⋆ R) m := fun hk =>
    nv_peel hm' fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => nv_peel h fun _ h =>
    nv_peel h fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => nv_peel h hk
  exact ⟨p8 fun _ h => ⟨_, h⟩, p8 fun _ h => nv_peel h fun _ h => ⟨_, h⟩,
    p8 fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => ⟨_, h⟩,
    p8 fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => ⟨_, h⟩,
    p8 fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => nv_peel h fun _ h =>
      nv_peel h fun _ h => ⟨_, h⟩,
    p8 fun _ h => nv_peel h fun _ h => nv_peel h fun _ h => nv_peel h fun _ h =>
      nv_peel h fun _ h => nv_peel h fun _ h => ⟨_, h⟩⟩

private theorem nv_inv_lctx_save {H Fr Δ lps k m} (hm : nvInvH H Fr Δ lps k m) :
    let sh := Fr.head
    LkLiveObjAtH H sh ∧
    ∃ sn R, (cell64 (nvTc + 8#64) sh ⋆ cell64 (nvTc + 16#64) sn ⋆ R) m ∧
      ∀ H' ext' head' P' Δ' k' m' (S : BitVec 64 → Prop),
        HeapClosed H S → S sh → LkHeapLeOn S H H' →
        nvInvH H' ⟨ext', head', P' ⋆ Fr.P⟩ Δ' lps k' m' →
        LkLiveObjAtH H' head' ∧
        ∃ oldN R', (cell64 (nvTc + 8#64) head' ⋆ cell64 (nvTc + 16#64) oldN ⋆ R') m' ∧
          ∀ m'', (cell64 (nvTc + 8#64) sh ⋆ cell64 (nvTc + 16#64) sn ⋆ R') m'' →
            nvInvH H' ⟨ext', sh, P' ⋆ Fr.P⟩ Δ lps k' m'' := by
  have hsplit : ∀ {Hx Frx Δx lpsx kx mx}, nvInvH Hx Frx Δx lpsx kx mx →
      ∃ Rx, (cell64 (nvTc + 8#64) Frx.head ⋆ cell64 (nvTc + 16#64) 0#64 ⋆ Rx) mx ∧
        ∀ m'', (cell64 (nvTc + 8#64) Frx.head ⋆ cell64 (nvTc + 16#64) 0#64 ⋆ Rx) m'' →
          nvInvH Hx Frx Δx lpsx kx m'' := by
    intro Hx Frx Δx lpsx kx mx hmx
    obtain ⟨m1, m2, hu, hd, ⟨hHx, hhd, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hmx
    let Tail : Mem 64 → Prop :=
      cell (t := i32) (nvTc + 32#64) 0#32 ⋆ (cell (t := i32) (nvTc + 72#64) 0#32 ⋆
      (cell64 nvTcSt nvRt ⋆ (cell64 (nvTcSt + 8#64) nvPool ⋆ (cell64 (nvTcSt + 16#64) nvEnvP ⋆
      (nvExprCellsMem ⋆ ((nvTempMem Hx ⋆ nvSlabMem Frx.ext) ⋆ Frx.P))))))
    have h0 : (cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) Frx.head ⋆
        (cell64 (nvTc + 16#64) 0#64 ⋆ Tail))) mx := by
      have t : ((nvCellsMem Frx.head ⋆ (nvTempMem Hx ⋆ nvSlabMem Frx.ext)) ⋆ Frx.P) mx :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
      simpa only [nvCellsMem, Tail, sep_assoc] using t
    have h1 : (cell64 (nvTc + 8#64) Frx.head ⋆ cell64 (nvTc + 16#64) 0#64 ⋆
        (cell64 nvTc nvTcSt ⋆ Tail)) mx := by
      rw [← sep_assoc (cell64 (nvTc + 8#64) Frx.head) (cell64 (nvTc + 16#64) 0#64),
        sep_comm_l] at h0; exact h0
    refine ⟨cell64 nvTc nvTcSt ⋆ Tail, h1, fun m'' hm'' => ?_⟩
    have h2 : (cell64 nvTc nvTcSt ⋆ (cell64 (nvTc + 8#64) Frx.head ⋆
        (cell64 (nvTc + 16#64) 0#64 ⋆ Tail))) m'' := by
      rw [sep_comm_l, sep_assoc] at hm''; exact hm''
    have h3 : ((nvCellsMem Frx.head ⋆ (nvTempMem Hx ⋆ nvSlabMem Frx.ext)) ⋆ Frx.P) m'' := by
      simpa only [nvCellsMem, Tail, sep_assoc] using h2
    exact sep_mono (fun _ h => ⟨hHx, hhd, rfl, rfl, hext, h⟩) h3
  obtain ⟨_, _, _, _, ⟨_, hhead, hΔ, hlps, _, _⟩, _⟩ := sep_iff.mp hm
  subst hΔ; subst hlps
  obtain ⟨R, hR, _⟩ := hsplit hm
  refine ⟨hhead ▸ Or.inr (Or.inl (by decide)), 0#64, R, hR,
    fun H' ext' head' P' Δ' k' m' _ _ _ _ hm' => ?_⟩
  obtain ⟨_, _, _, _, ⟨_, hhead', hΔ', _, _, _⟩, _⟩ := sep_iff.mp hm'
  subst hΔ'; have hEqH : head' = Fr.head := hhead'.trans hhead.symm; subst hEqH
  obtain ⟨R', hR', hback⟩ := hsplit hm'
  exact ⟨hhead' ▸ Or.inr (Or.inl (by decide)), 0#64, R', hR', hback⟩

private theorem nv_temp_meta_get_set {H H' : LkHeapMap} {Fr Δ lps k m} {b0 b1 : UInt8}
    (hH' : H' = nvH0 ∨ H' = nvH1)
    (hb0 : nvTempMem H = Eq (nvByteAt nvTempMeta b0))
    (hb1 : nvTempMem H' = Eq (nvByteAt nvTempMeta b1))
    (hm : nvInvH H Fr Δ lps k m) :
    m[nvTempMeta]? = some b0 ∧ nvInvH H' Fr Δ lps k (m.insert nvTempMeta b1) := by
  obtain ⟨m1, m2, hu, hd, ⟨_, hhd, rfl, rfl, hext, hmem⟩, hF⟩ := sep_iff.mp hm
  rw [hb0] at hmem
  have hmS :
      (Eq (nvByteAt nvTempMeta b0) ⋆ (nvCellsMem Fr.head ⋆ (nvSlabMem Fr.ext ⋆ Fr.P))) m := by
    have t : ((nvCellsMem Fr.head ⋆ (Eq (nvByteAt nvTempMeta b0) ⋆ nvSlabMem Fr.ext)) ⋆ Fr.P) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    rw [sep_assoc, sep_assoc, sep_comm_l] at t; exact t
  obtain ⟨hget, hmUpd⟩ := nv_byte_get_set (b1 := b1) hmS
  refine ⟨hget, ?_⟩
  have hmFin : ((nvCellsMem Fr.head ⋆ (Eq (nvByteAt nvTempMeta b1) ⋆ nvSlabMem Fr.ext)) ⋆ Fr.P)
      (m.insert nvTempMeta b1) := by
    rw [sep_comm_l, ← sep_assoc (Eq (nvByteAt nvTempMeta b1)),
      ← sep_assoc (nvCellsMem Fr.head)] at hmUpd
    exact hmUpd
  exact sep_mono (fun _ h => ⟨hH', hhd, rfl, rfl, hext, by rw [hb1]; exact h⟩) hmFin

private theorem nv_alloc_fresh_step {H k m} {F : Mem 64 → Prop}
    (hm : nvInvH H ⟨AllocMap.empty, 1#64, F⟩ .empty [] k m) :
    m[nvVecMeta]? = some 0 ∧
    nvInvH H ⟨allocMapAdd AllocMap.empty nvVec1 1#64 16, 1#64, region nvVec1 16 ⋆ F⟩
      .empty [] k (m.insert nvVecMeta 1) := by
  obtain ⟨m1, m2, hu, hd, ⟨hH, _, _, _, _, hmem⟩, hF⟩ := sep_iff.mp hm
  rw [nv_slabMem_0] at hmem
  have hmS : (Eq (nvByteAt nvVecMeta 0) ⋆
      (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (region nvVec1 16 ⋆ (region nvVec2 32 ⋆ F))))) m := by
    have t : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        (Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)))) ⋆ F) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, hmem, hF⟩
    rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
      sep_comm_l (nvCellsMem 1#64)] at t
    simpa only [sep_assoc] using t
  obtain ⟨hget0, hmUpd⟩ := nv_byte_get_set (b1 := 1) hmS
  refine ⟨hget0, ?_⟩
  have hmFin : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆
      (region nvVec1 16 ⋆ F)) (m.insert nvVecMeta 1) := by
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at hmUpd
    have hA : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        ((Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32) ⋆ (region nvVec1 16 ⋆ F))))
        (m.insert nvVecMeta 1) := by
      refine sep_mono_r (fun _ h1 => ?_) hmUpd
      rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at h1
      refine sep_mono_r (fun _ h2 => ?_) h1
      have h3 : (Eq (nvByteAt nvVecMeta 1) ⋆ (region nvVec2 32 ⋆ (region nvVec1 16 ⋆ F))) _ :=
        sep_mono_r (fun _ h4 => by rw [sep_comm_l (region nvVec1 16)] at h4; exact h4) h2
      rw [← sep_assoc (Eq (nvByteAt nvVecMeta 1))] at h3; exact h3
    simpa only [sep_assoc] using hA
  exact sep_mono (fun _ h => ⟨hH, rfl, rfl, rfl, Or.inr (Or.inl rfl),
    by rw [nv_slabMem_1]; exact h⟩) hmFin

private theorem nv_alloc_grow_step {H k sz cap ptrs m} {F : Mem 64 → Prop} (hc : cap ≠ 0#64)
    (hm : nvInvH H ⟨allocMapAdd AllocMap.empty nvVec1 cap 16, 1#64,
      u64VecMem nvVec1 sz cap 16 ptrs ⋆ F⟩ .empty [] k m) :
    m[nvVecMeta]? = some 1 ∧
    nvInvH H ⟨allocMapAdd AllocMap.empty nvVec2 3#64 32, 1#64,
      u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F⟩ .empty [] k
      ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
  have heqExt1 : allocMapAdd AllocMap.empty nvVec1 cap 16 =
      allocMapAdd AllocMap.empty nvVec1 1#64 16 := by
    simp [allocMapAdd, hc, show (1#64 : BitVec 64) ≠ 0#64 by decide]
  unfold nvInvH at hm ⊢; dsimp only at hm ⊢; rw [heqExt1] at hm
  obtain ⟨mI, mVF, huI, hdI, ⟨hH, _, _, _, _, hmemI⟩, hVF⟩ := sep_iff.mp hm
  obtain ⟨mV, mF, huV, hdV, hV, hF⟩ := sep_iff.mp hVF
  have hV' := hV; simp only [u64VecMem, hc, ↓reduceIte] at hV'
  rcases hV' with ⟨_, _, hlen, hszLe, _, _, _, hcap16, _, _⟩
  obtain ⟨bs1, hbs1Len, hbs1Take, hbytes1⟩ := nv_u64VecMem_to_bytes hc hV
  rw [nv_slabMem_1] at hmemI
  let R0 : Mem 64 → Prop := nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ F)
  have hmA : (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆ (region nvVec2 32 ⋆ R0))) m := by
    have t0 : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆ (bytes nvVec1 bs1 ⋆ F)) m :=
      sep_iff.mpr ⟨mI, mVF, huI, hdI, hmemI, sep_iff.mpr ⟨mV, mF, huV, hdV, hbytes1, hF⟩⟩
    have t1 : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆ (region nvVec2 32 ⋆ F))))) m := by
      rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (region nvVec2 32)] at t0
      simpa only [sep_assoc] using t0
    rw [sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at t1
    refine sep_mono_r (fun _ hx => ?_) t1
    rw [sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at hx
    refine sep_mono_r (fun _ hy => ?_) hx
    rw [sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at hy; exact hy
  have hget1 : m[nvVecMeta]? = some 1 := (nv_byte_get_set (b1 := 1) hmA).1
  refine ⟨hget1, ?_⟩
  have hmB : (bytes nvVec1 bs1 ⋆ (region nvVec2 32 ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ R0))) m := by
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at hmA
    refine sep_mono_r (fun _ hx => ?_) hmA
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 1))] at hx; exact hx
  have hmSplit : (bytes nvVec1 bs1 ⋆ (region nvVec2 16 ⋆
      (region (nvVec2 + 16#64) 16 ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ R0)))) m := by
    refine sep_mono_r (fun _ hx => ?_) hmB
    have hsp : region nvVec2 32 = (region nvVec2 16 ⋆ region (nvVec2 + BitVec.ofNat 64 16) 16) :=
      region_split (a := nvVec2) (n1 := 16) (n2 := 16) (by decide)
    rw [hsp, sep_assoc] at hx; exact hx
  obtain ⟨ma, mb, hua, hda, hba, hmb⟩ := sep_iff.mp hmSplit
  obtain ⟨mc, md, huc, hdc, ⟨bs2a, hbs2aLen, hbc⟩, hmd⟩ := sep_iff.mp hmb
  have hmPre : (bytes nvVec1 bs1 ⋆ (bytes nvVec2 bs2a ⋆
      (region (nvVec2 + 16#64) 16 ⋆ (Eq (nvByteAt nvVecMeta 1) ⋆ R0)))) m :=
    sep_iff.mpr ⟨ma, mb, hua, hda, hba, sep_iff.mpr ⟨mc, md, huc, hdc, hbc.symm, hmd⟩⟩
  have hmCopied := nv_copy16_sep hbs1Len hbs2aLen hmPre
  have hmMeta1 : (Eq (nvByteAt nvVecMeta 1) ⋆ (bytes nvVec1 bs1 ⋆
      (bytes nvVec2 bs1 ⋆ (region (nvVec2 + 16#64) 16 ⋆ R0)))) (nvCopyAt m m nvVec1 nvVec2 16) := by
    have t := hmCopied
    rw [sep_comm_l (region (nvVec2 + 16#64) 16), sep_comm_l (bytes nvVec2 bs1),
      sep_comm_l (bytes nvVec1 bs1)] at t
    exact t
  have hmMeta2 := (nv_byte_get_set (b1 := 2) hmMeta1).2
  have hmVec2 : (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆
      (Eq (nvByteAt nvVecMeta 2) ⋆ (region nvVec1 16 ⋆ R0)))
      ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
    have h1 : ((bytes nvVec2 bs1 ⋆ region (nvVec2 + 16#64) 16) ⋆
        (Eq (nvByteAt nvVecMeta 2) ⋆ (region nvVec1 16 ⋆ R0)))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      have t1 : (Eq (nvByteAt nvVecMeta 2) ⋆ (region nvVec1 16 ⋆
          ((bytes nvVec2 bs1 ⋆ region (nvVec2 + 16#64) 16) ⋆ R0)))
          ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
        refine sep_mono_r (fun _ hx => sep_mono (fun _ (h1 : bytes nvVec1 bs1 _) =>
          ⟨bs1, hbs1Len, h1.symm⟩) ?_) hmMeta2
        refine sep_mono_r (fun _ hy => ?_) hx; rw [← sep_assoc] at hy; exact hy
      rw [sep_comm_l (region nvVec1 16), sep_comm_l (Eq (nvByteAt nvVecMeta 2))] at t1
      exact t1
    refine sep_mono (fun mx hmx => ?_) h1
    have hsz8 : sz.toNat * 8 ≤ 16 := by omega
    have hsp1 : bytes nvVec2 bs1 =
        (bytes nvVec2 (bs1.take (sz.toNat * 8)) ⋆
          bytes (nvVec2 + BitVec.ofNat 64 (sz.toNat * 8)) (bs1.drop (sz.toNat * 8))) := by
      have hcat : bs1.take (sz.toNat * 8) ++ bs1.drop (sz.toNat * 8) = bs1 :=
        List.take_append_drop _ _
      have hlt : (bs1.take (sz.toNat * 8)).length = sz.toNat * 8 := by
        rw [List.length_take, hbs1Len]; omega
      have hb := bytes_append_split nvVec2 (bs1.take (sz.toNat * 8)) (bs1.drop (sz.toNat * 8))
        (sz.toNat * 8) hlt (by rw [hcat, hbs1Len]; decide)
      rwa [hcat] at hb
    rw [hsp1, hbs1Take, sep_assoc] at hmx
    have hjoin : (bytes nvVec2 (bytesOf (t := i64) ptrs) ⋆
        region (nvVec2 + BitVec.ofNat 64 (sz.toNat * 8)) (32 - sz.toNat * 8)) mx := by
      refine sep_mono_r (fun my hmy => ?_) hmx
      have hr : (region (nvVec2 + BitVec.ofNat 64 (sz.toNat * 8)) (16 - sz.toNat * 8) ⋆
          region (nvVec2 + 16#64) 16) my :=
        sep_mono (fun _ hd => ⟨bs1.drop (sz.toNat * 8), by rw [List.length_drop, hbs1Len], hd.symm⟩)
          hmy
      have haddr : nvVec2 + 16#64 =
          nvVec2 + BitVec.ofNat 64 (sz.toNat * 8) + BitVec.ofNat 64 (16 - sz.toNat * 8) := by
        apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [haddr, ← region_split (by omega), show (16 - sz.toNat * 8) + 16 = 32 - sz.toNat * 8
        by omega] at hr
      exact hr
    simp only [u64VecMem, show (3#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    have hszLe3 : sz.toNat ≤ (3#64 : BitVec 64).toNat := by
      have h3 : (3#64 : BitVec 64).toNat = 3 := rfl; omega
    refine ⟨by decide, by decide, hlen, hszLe3, by decide, by decide, by decide, by decide,
      by decide, ?_⟩
    rw [array64_eq_bytes nvVec2 ptrs (by omega), nv_bv_mul8 (by omega)]; exact hjoin
  have hmFin : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆
      (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F))
      ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
    have t1 : (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆
        ((Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) ⋆
          (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ F))))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      refine sep_mono_r (fun _ hx => ?_) hmVec2; rw [← sep_assoc] at hx; exact hx
    rw [sep_comm_l (u64VecMem nvVec2 sz 3#64 32 ptrs)] at t1
    have t1' : ((Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) ⋆
        (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F))))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      refine sep_mono_r (fun _ hx => ?_) t1
      rw [sep_comm_l (u64VecMem nvVec2 sz 3#64 32 ptrs)] at hx
      refine sep_mono_r (fun _ hy => ?_) hx
      rw [sep_comm_l (u64VecMem nvVec2 sz 3#64 32 ptrs)] at hy; exact hy
    rw [sep_comm_l (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16)] at t1'
    have t2 : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
        ((Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16) ⋆
          (u64VecMem nvVec2 sz 3#64 32 ptrs ⋆ F))))
        ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2) := by
      refine sep_mono_r (fun _ hx => ?_) t1'
      rw [sep_comm_l (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16)] at hx; exact hx
    simpa only [sep_assoc] using t2
  exact sep_mono (fun _ h => ⟨hH, rfl, rfl, rfl, Or.inr (Or.inr rfl),
    by rw [nv_slabMem_2]; exact h⟩) hmFin

private theorem nv_free_common {H extBase head Δ lps k data sz cap capB ptrs m} {F : Mem 64 → Prop}
    (hnone : cap ≠ 0#64 → extBase data = none)
    (hm : nvInvH H ⟨allocMapAdd extBase data cap capB, head, u64VecMem data sz cap capB ptrs ⋆ F⟩
      Δ lps k m) :
    ∃ m',
      m' = (if (data = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨ (data = nvVec2 ∧ m[nvVecMeta]? = some 2)
            then m.insert nvVecMeta 0 else m) ∧
      nvInvH H ⟨extBase, head, F⟩ Δ lps k m' := by
  unfold nvInvH at hm ⊢; dsimp only at hm ⊢
  obtain ⟨mI, mVF, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hVF⟩ := sep_iff.mp hm
  obtain ⟨mV, mF, huV, hdV, hV, hF⟩ := sep_iff.mp hVF
  by_cases hc0 : cap = 0#64
  · subst hc0
    rw [allocMapAdd_zero] at hext hmemI
    simp only [u64VecMem, ↓reduceIte] at hV; rcases hV with ⟨rfl, _, _, hEmp⟩
    have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
    have hmF : mF = mVF := by
      rw [← huV]; apply Std.ExtHashMap.ext_getElem?; intro a
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
    subst hmF
    refine ⟨m, by simp [show (0#64 : BitVec 64) ≠ nvVec1 by decide,
      show (0#64 : BitVec 64) ≠ nvVec2 by decide],
      sep_iff.mpr ⟨mI, mF, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hF⟩⟩
  · have hneEmp : allocMapAdd extBase data cap capB ≠ AllocMap.empty := fun heq => by
      have h1 := congrFun heq data; rw [allocMapAdd_lookup_self hc0] at h1; cases h1
    have hparse : ∀ v c0 cb0, c0 ≠ 0#64 →
        allocMapAdd extBase data cap capB = allocMapAdd AllocMap.empty v c0 cb0 →
        data = v ∧ capB = cb0 ∧ extBase = AllocMap.empty := fun v c0 cb0 hc0' heq => by
      have h1 := congrFun heq data; rw [allocMapAdd_lookup_self hc0] at h1
      simp only [allocMapAdd, hc0', ↓reduceIte, AllocMap.insert, AllocMap.empty] at h1
      by_cases hdv : data = v
      · subst hdv; simp only [↓reduceIte, Option.some.injEq] at h1
        refine ⟨rfl, h1, ?_⟩
        have h2 := congrArg (fun a => a.erase data) heq
        have ha1 := allocMapAdd_erase_self (ext := extBase) (data := data) (cap := cap)
          (capB := capB) hnone
        have ha2 := allocMapAdd_erase_self (ext := AllocMap.empty) (data := data) (cap := c0)
          (capB := cb0) (fun _ => rfl)
        rw [ite_eq_right hc0] at ha1; rw [ite_eq_right hc0'] at ha2; rw [ha1, ha2] at h2; exact h2
      · simp [hdv] at h1
    have hfin : ∀ {b0 : UInt8},
        (Eq (nvByteAt nvVecMeta b0) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
          (region nvVec1 16 ⋆ (region nvVec2 32 ⋆ F))))) m →
        m[nvVecMeta]? = some b0 ∧
        (nvInvHCore H AllocMap.empty 1#64 .empty [] k ⋆ F) (m.insert nvVecMeta 0) := fun hmS => by
      obtain ⟨hget, hmUpd⟩ := nv_byte_get_set (b1 := 0) hmS
      refine ⟨hget, sep_mono (fun _ h =>
        ⟨hH, rfl, rfl, rfl, Or.inl rfl, by rw [nv_slabMem_0]; exact h⟩) ?_⟩
      rw [sep_comm_l (Eq (nvByteAt nvVecMeta 0))] at hmUpd
      have hA : (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
          ((Eq (nvByteAt nvVecMeta 0) ⋆ (region nvVec1 16 ⋆ region nvVec2 32)) ⋆ F)))
          (m.insert nvVecMeta 0) := by
        refine sep_mono_r (fun _ h1 => ?_) hmUpd
        rw [sep_comm_l (Eq (nvByteAt nvVecMeta 0))] at h1
        refine sep_mono_r (fun _ h2 => ?_) h1
        rw [← sep_assoc (region nvVec1 16), ← sep_assoc (Eq (nvByteAt nvVecMeta 0))] at h2; exact h2
      simpa only [sep_assoc] using hA
    rcases hext.resolve_left hneEmp with heq1 | heq2
    · rcases hparse nvVec1 1#64 16 (by decide) heq1 with ⟨rfl, rfl, rfl⟩
      have hreg : region nvVec1 16 mV := nv_u64VecMem_to_region hc0 hV
      rw [heq1, nv_slabMem_1] at hmemI
      obtain ⟨hget1, hm1⟩ := hfin (b0 := 1) (by
        have t0 : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            (Eq (nvByteAt nvVecMeta 1) ⋆ region nvVec2 32))) ⋆ (region nvVec1 16 ⋆ F)) m :=
          sep_iff.mpr ⟨mI, mVF, huI, hdI, hmemI, sep_iff.mpr ⟨mV, mF, huV, hdV, hreg, hF⟩⟩
        rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (region nvVec2 32),
          sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)] at t0
        simpa only [sep_assoc] using t0)
      exact ⟨m.insert nvVecMeta 0, by simp [hget1], hm1⟩
    · rcases hparse nvVec2 3#64 32 (by decide) heq2 with ⟨rfl, rfl, rfl⟩
      have hreg : region nvVec2 32 mV := nv_u64VecMem_to_region hc0 hV
      rw [heq2, nv_slabMem_2] at hmemI
      obtain ⟨hget2, hm2⟩ := hfin (b0 := 2) (by
        have t0 : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆
            (Eq (nvByteAt nvVecMeta 2) ⋆ region nvVec1 16))) ⋆ (region nvVec2 32 ⋆ F)) m :=
          sep_iff.mpr ⟨mI, mVF, huI, hdI, hmemI, sep_iff.mpr ⟨mV, mF, huV, hdV, hreg, hF⟩⟩
        rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H),
          sep_comm_l (nvCellsMem 1#64)] at t0
        simpa only [sep_assoc] using t0)
      exact ⟨m.insert nvVecMeta 0, by simp [hget2], hm2⟩

private theorem nv_lkDecStep_of_noop {S : BitVec 64 → Prop} {H : LkHeapMap} {o : BitVec 64}
    (ho : H o = none) : LkDecStep S o H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ hp hp' => by rw [hp] at hp'; cases hp'; rfl,
   fun _ _ hp _ => hp, fun _ h => by rw [ho] at h; cases h⟩

private theorem nv_lkDecStep_of_stuck {S : BitVec 64 → Prop} {H : LkHeapMap} {o : BitVec 64}
    {obj : LkHeapObj} (ho : H o = some obj) (hst : obj.hdr.rc = lkRcStuckSt) :
    LkDecStep S o H H :=
  ⟨LkHeapLeOn.refl S H, fun _ _ _ hp hp' => by rw [hp] at hp'; cases hp'; rfl,
   fun _ _ hp _ => hp, fun objA hA _ => by
     rw [ho] at hA; cases hA; exact ⟨fun _ _ _ hp => hp, obj, ho, fun _ => Or.inr hst⟩⟩

private theorem nv_freshOwnedH_of_scalar {H : LkHeapMap} {S : BitVec 64 → Prop} {r : BitVec 64}
    (hsc : r = 0#64 ∨ isTaggedScalar r = true) : FreshOwnedH H H S r :=
  ⟨borrowStepH_refl S H,
   hsc.elim (fun h0 => h0 ▸ Or.inl rfl) (fun hs => Or.inr (Or.inl hs)),
   fun _ _ _ _ _ _ h => lkHandlesSafe_insert_scalar hsc h⟩

private theorem nv_dec_step_of_dropSafe {H : LkHeapMap} {S : BitVec 64 → Prop} {o : BitVec 64}
    (hH : H = nvH0 ∨ H = nvH1) (hDrop : LkDecDropSafe H S o) :
    (o = nvTempP ∧ H = nvH1 → LkDecStep S o nvH1 nvH0) ∧
    (¬ (o = nvTempP ∧ H = nvH1) → LkDecStep S o H H) := by
  refine ⟨fun ⟨ho, hEq⟩ => ?_, fun hnot => ?_⟩
  · subst ho; subst hEq
    rcases hDrop with h0 | hsc | ⟨obj, hop, hgt⟩ | ⟨eo, steps, hop, _, hwork⟩
    · exact absurd h0 (by decide)
    · exact absurd hsc (by decide)
    · rw [nvH1_temp] at hop; cases hop
      rcases hgt with ⟨hgt1, _⟩ | hst
      · exact absurd hgt1 (by decide)
      · exact absurd hst (by decide)
    · rw [nvH1_temp] at hop; cases hop
      cases steps with
      | zero =>
        simp only [LkWorklistDropOomSafe, LkDecChildrenOomPost, nvObjTemp,
          LkObjPayload.children] at hwork
        obtain ⟨_, _, hst⟩ := hwork; rwa [nvH1_erase_temp] at hst
      | succ _ =>
        simp only [LkWorklistDropOomSafe, LkDecChildrenOomPost, nvObjTemp,
          LkObjPayload.children] at hwork
        rcases hwork with ⟨_, _, hst⟩ | ⟨_, _, _, hq, _, _⟩
        · rwa [nvH1_erase_temp] at hst
        · simp at hq
  · cases ho : H o with
    | none => exact nv_lkDecStep_of_noop ho
    | some obj =>
      rcases nvH_cases hH ho with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, h1, rfl⟩
      · exact nv_lkDecStep_of_stuck ho rfl
      · exact nv_lkDecStep_of_stuck ho rfl
      · exact nv_lkDecStep_of_stuck ho rfl
      · exact nv_lkDecStep_of_stuck ho rfl
      · exact (hnot ⟨rfl, h1⟩).elim

private theorem nv_handles_step_all {S : BitVec 64 → Prop} :
    ∀ {ptrs : List (BitVec 64)} {H : LkHeapMap},
      (H = nvH0 ∨ H = nvH1) → LkHandlesSafe H S ptrs →
      ∃ H', (H = nvH1 ∧ nvTempP ∈ ptrs → H' = nvH0) ∧
        (¬ (H = nvH1 ∧ nvTempP ∈ ptrs) → H' = H) ∧
        LkHandlesStepC S ptrs H H'
  | [], H, _, _ => ⟨H, (fun ⟨_, hc⟩ => by cases hc), fun _ => rfl, .nil⟩
  | o :: rest, H, hH, hSafe => by
    have ⟨hwfH, hndH⟩ := nvH_wf hH
    have hDrop := lkHandlesSafe_head_dropSafe hwfH hndH hSafe
    have ⟨hFree, hKeep⟩ := nv_dec_step_of_dropSafe hH hDrop
    by_cases hHit : o = nvTempP ∧ H = nvH1
    · rcases hHit with ⟨rfl, rfl⟩
      have hst : LkDecStep (withRootsC nvH1 S rest) nvTempP nvH1 nvH0 := hFree ⟨rfl, rfl⟩
      have ⟨hwf0, hnd0⟩ := nvH_wf (Or.inl rfl)
      have hRest := lkHandlesSafe_step_tail hwfH hndH hwf0 hnd0 hSafe hst
      obtain ⟨H', _, hKeep', hRec⟩ := nv_handles_step_all (Or.inl rfl) hRest
      have hEq : H' = nvH0 := hKeep' fun ⟨hc, _⟩ => nv_h1_ne_h0 hc.symm
      subst hEq
      exact ⟨nvH0, fun _ => rfl, fun h => (h ⟨rfl, List.mem_cons_self⟩).elim,
        .cons hwfH hndH hst hwf0 hnd0 hRec⟩
    · have hst : LkDecStep (withRootsC H S rest) o H H := hKeep hHit
      have hRest := lkHandlesSafe_step_tail hwfH hndH hwfH hndH hSafe hst
      obtain ⟨H', h1', h2', hRec⟩ := nv_handles_step_all hH hRest
      refine ⟨H', fun ⟨h1, hmem⟩ => ?_, fun hnot => ?_, .cons hwfH hndH hst hwfH hndH hRec⟩
      · rcases List.mem_cons.mp hmem with rfl | htl
        · exact (hHit ⟨rfl, h1⟩).elim
        · exact h1' ⟨h1, htl⟩
      · exact h2' fun ⟨h1, htl⟩ => hnot ⟨h1, List.mem_cons_of_mem _ htl⟩

private theorem nv_vecMeta_eq {H : LkHeapMap} {ext : AllocMap} {Q1 R : Mem 64 → Prop} {b : UInt8}
    {m : Mem 64} (hm : ((nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ nvSlabMem ext)) ⋆ R) m)
    (hs : nvSlabMem ext = (Eq (nvByteAt nvVecMeta b) ⋆ Q1)) : m[nvVecMeta]? = some b := by
  rw [hs] at hm
  have h1 : (Eq (nvByteAt nvVecMeta b) ⋆ (nvCellsMem 1#64 ⋆ (nvTempMem H ⋆ (Q1 ⋆ R)))) m := by
    rw [sep_assoc, sep_assoc, sep_assoc, sep_comm_l (nvTempMem H), sep_comm_l (nvCellsMem 1#64)]
      at hm
    exact hm
  exact (nv_byte_get_set (b1 := b) h1).1

private theorem nv_u64VecAlloc_grow_ok :
    ∀ H (Fr : NvFrame) extBase head P Δ lps k data sz cap capB ptrs ncap m (Q : Post t1),
      (cap ≠ 0#64 → extBase data = none) →
      nvInvH H ⟨allocMapAdd extBase data cap capB, head,
        (u64VecMem data sz cap capB ptrs ⋆ P) ⋆ Fr.P⟩ Δ lps k m →
      cap.toNat < ncap.toNat → ncap.toNat * 8 < 2 ^ 64 →
      (∀ raw m',
        (raw = 0#64 → nvInvH H ⟨allocMapAdd extBase data cap capB, head,
          (u64VecMem data sz cap capB ptrs ⋆ P) ⋆ Fr.P⟩ Δ lps k m') →
        (raw ≠ 0#64 → ∃ newCapB,
          ncap.toNat * 8 ≤ newCapB ∧ newCapB ≤ max capB (allocCap (ncap.toNat * 8)) ∧
          16 ≤ newCapB ∧ newCapB % 16 = 0 ∧ extBase raw = none ∧
          nvInvH H ⟨allocMapAdd extBase raw ncap newCapB, head,
            (u64VecMem raw sz ncap newCapB ptrs ⋆ P) ⋆ Fr.P⟩ Δ lps k m') →
        Q (raw, ()) m') →
      nvGammaExt "lk_tc_u64_vec_alloc" t3 t1 (nvRt, data, ncap, ()) m Q (fun _ _ _ _ => False) := by
  intro H Fr extBase head P Δ lps k data sz cap capB ptrs ncap m Q hnone hm _ _ hQ
  simp only [nvGammaExt, t3, t1, ↓reduceDIte]
  have hmA : nvInvH H ⟨allocMapAdd extBase data cap capB, head,
      u64VecMem data sz cap capB ptrs ⋆ (P ⋆ Fr.P)⟩ Δ lps k m :=
    sep_mono_r (fun _ h => by rw [← sep_assoc]; exact h) hm
  by_cases hcan1 : data = 0#64 ∧ ncap = 1#64 ∧ m[nvVecMeta]? = some 0
  · rcases hcan1 with ⟨rfl, rfl, hget0⟩
    rw [ite_eq_left ⟨rfl, rfl, hget0⟩]
    obtain ⟨mI, mVF, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hVF⟩ := sep_iff.mp hmA
    obtain ⟨mV, mF, huV, hdV, hV, hF⟩ := sep_iff.mp hVF
    have hc0 : cap = 0#64 := by
      by_cases hc : cap = 0#64
      · exact hc
      · simp only [u64VecMem, hc, ↓reduceIte] at hV; exact absurd rfl hV.1
    subst hc0
    rw [allocMapAdd_zero] at hext hmemI
    simp only [u64VecMem, ↓reduceIte] at hV; rcases hV with ⟨_, rfl, rfl, hEmp⟩
    have hmV : mV = ∅ := emp_iff.mp hEmp; subst hmV
    have hmF : mF = mVF := by
      rw [← huV]; apply Std.ExtHashMap.ext_getElem?; intro a
      rw [Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union]; simp
    subst hmF
    have hemp : extBase = AllocMap.empty := by
      rcases hext with rfl | heq1 | heq2
      · rfl
      · have h1 := nv_vecMeta_eq (sep_iff.mpr ⟨mI, mF, huI, hdI, hmemI, hF⟩) (heq1 ▸ nv_slabMem_1)
        rw [h1] at hget0; cases hget0
      · have h2 := nv_vecMeta_eq (sep_iff.mpr ⟨mI, mF, huI, hdI, hmemI, hF⟩) (heq2 ▸ nv_slabMem_2)
        rw [h2] at hget0; cases hget0
    subst hemp
    have hmInv : nvInvH H ⟨AllocMap.empty, 1#64, P ⋆ Fr.P⟩ .empty [] k m :=
      sep_iff.mpr ⟨mI, mF, huI, hdI, ⟨hH, rfl, rfl, rfl, Or.inl rfl, hmemI⟩, hF⟩
    obtain ⟨_, hmStep⟩ := nv_alloc_fresh_step hmInv
    refine hQ nvVec1 (m.insert nvVecMeta 1) (fun h => by cases h) fun _ =>
      ⟨16, by decide, by
        rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, show allocCap 8 = 16 by decide]
        exact Nat.le_max_right _ _, by decide, by decide, rfl, ?_⟩
    refine sep_mono_r (fun _ hRF => ?_) hmStep
    rw [sep_assoc]
    refine sep_mono (fun _ hR => ?_) hRF
    simp only [u64VecMem, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
    exact ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide,
      by decide, by simpa [array64_nil, emp_sep] using hR⟩
  · rw [ite_eq_right hcan1]
    by_cases hcan2 : data = nvVec1 ∧ ncap = 3#64 ∧ m[nvVecMeta]? = some 1
    · rcases hcan2 with ⟨rfl, rfl, hget1⟩
      rw [ite_eq_left ⟨rfl, rfl, hget1⟩]
      obtain ⟨mI, mVF, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hVF⟩ := sep_iff.mp hmA
      dsimp only at hext hmemI hVF
      obtain ⟨mV, mF, huV, hdV, hV, hF⟩ := sep_iff.mp hVF
      have hcNe0 : cap ≠ 0#64 := fun hc => by
        subst hc; simp only [u64VecMem, ↓reduceIte] at hV; exact absurd hV.1 (by decide)
      have heq1 : allocMapAdd extBase nvVec1 cap capB =
          allocMapAdd AllocMap.empty nvVec1 1#64 16 := by
        rcases hext with hemp | h1 | h2
        · exfalso; have h := congrFun hemp nvVec1; rw [allocMapAdd_lookup_self hcNe0] at h; cases h
        · exact h1
        · have h2' :=
            nv_vecMeta_eq (sep_iff.mpr ⟨mI, mVF, huI, hdI, hmemI, hVF⟩) (h2 ▸ nv_slabMem_2)
          rw [h2'] at hget1; cases hget1
      have hcapB16 : capB = 16 := by
        have h := congrFun heq1 nvVec1
        rw [allocMapAdd_lookup_self hcNe0, allocMapAdd_lookup_self (by decide)] at h
        cases h; rfl
      subst hcapB16
      have hextB : extBase = AllocMap.empty := by
        have h1 := congrArg (fun a => a.erase nvVec1) heq1
        have ha1 := allocMapAdd_erase_self (ext := extBase) (data := nvVec1) (cap := cap)
          (capB := 16) hnone
        rw [ite_eq_right hcNe0] at ha1
        have ha2 := allocMapAdd_erase_self (ext := AllocMap.empty) (data := nvVec1)
          (cap := 1#64) (capB := 16) (fun _ => rfl)
        rw [ite_eq_right (by decide)] at ha2; rw [ha1, ha2] at h1; exact h1
      subst hextB
      obtain ⟨_, hmGrow⟩ := nv_alloc_grow_step hcNe0 hmA
      refine hQ nvVec2 ((nvCopyAt m m nvVec1 nvVec2 16).insert nvVecMeta 2)
        (fun h => by cases h) fun _ =>
        ⟨32, by decide, by
          rw [show (3#64 : BitVec 64).toNat * 8 = 24 by decide, show allocCap 24 = 32 by decide]
          exact Nat.le_max_right _ _, by decide, by decide, rfl,
          sep_mono_r (fun _ h => by rw [sep_assoc]; exact h) hmGrow⟩
    · rw [ite_eq_right hcan2]; exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)

private theorem nv_objVecFree_ok :
    ∀ H S (Fr : NvFrame) extBase head P Δ lps k data sz cap capB ptrs m (Q : Post []),
      (cap ≠ 0#64 → extBase data = none) → LkHandlesSafe H S ptrs →
      nvInvH H ⟨allocMapAdd extBase data cap capB, head,
        (u64VecMem data sz cap capB ptrs ⋆ P) ⋆ Fr.P⟩ Δ lps k m →
      (∀ H' m', LkHandlesStepC S ptrs H H' →
        nvInvH H' ⟨extBase, head, P ⋆ Fr.P⟩ Δ lps k m' → Q () m') →
      nvGammaExt "lk_tc_obj_vec_free" t3 [] (nvRt, data, sz, ()) m Q (fun _ _ _ _ => False) := by
  intro H S Fr extBase head P Δ lps k data sz cap capB ptrs m Q hnone hSafe hm hQ
  simp only [nvGammaExt, t3, ↓reduceDIte]
  have hmA : nvInvH H ⟨allocMapAdd extBase data cap capB, head,
      u64VecMem data sz cap capB ptrs ⋆ (P ⋆ Fr.P)⟩ Δ lps k m :=
    sep_mono_r (fun _ h => by rw [← sep_assoc]; exact h) hm
  obtain ⟨_, _, _, _, ⟨hH, _, _, _, _, _⟩, hVF⟩ := sep_iff.mp hmA
  obtain ⟨m1, hm1Eq, hm1⟩ := nv_free_common hnone hmA
  obtain ⟨H', hH'Hit, hH'Keep, hStep⟩ := nv_handles_step_all hH hSafe
  by_cases hc0 : cap = 0#64
  · subst hc0
    obtain ⟨_, _, _, _, hV, _⟩ := sep_iff.mp hVF
    simp only [u64VecMem, ↓reduceIte] at hV; rcases hV with ⟨rfl, rfl, rfl, _⟩
    have hEqH : H' = H := hH'Keep fun ⟨_, hc⟩ => by cases hc
    cases hEqH
    simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
    rw [← hm1Eq]; exact hQ H m1 hStep hm1
  · have hdataNe0 : data ≠ 0#64 := by
      obtain ⟨_, _, _, _, hV, _⟩ := sep_iff.mp hVF
      simp only [u64VecMem, hc0, ↓reduceIte] at hV; exact hV.1
    have hslice : nvSliceHasTemp m data sz.toNat = decide (nvTempP ∈ ptrs) := by
      have hmV : (u64VecMem data sz cap capB ptrs ⋆
          (nvInvHCore H (allocMapAdd extBase data cap capB) head Δ lps k ⋆ (P ⋆ Fr.P))) m := by
        have t : (nvInvHCore H (allocMapAdd extBase data cap capB) head Δ lps k ⋆
            (u64VecMem data sz cap capB ptrs ⋆ (P ⋆ Fr.P))) m := hmA
        rw [sep_comm_l] at t; exact t
      exact nv_sliceHasTemp_iff hc0 hmV
    rw [hslice]
    by_cases hHit : H = nvH1 ∧ nvTempP ∈ ptrs
    · rcases hHit with ⟨rfl, hmem⟩
      have hEqH : H' = nvH0 := hH'Hit ⟨rfl, hmem⟩; subst hEqH
      have hget1_m : m[nvTempMeta]? = some 1 :=
        (nv_temp_meta_get_set (H' := nvH1) (Or.inr rfl) nv_tempMem_eq1 nv_tempMem_eq1 hmA).1
      obtain ⟨_, hm2⟩ := nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl)
        nv_tempMem_eq1 nv_tempMem_eq0 hm1
      rw [ite_eq_left ⟨hdataNe0, hget1_m, decide_eq_true hmem⟩, ← hm1Eq]
      exact hQ nvH0 (m1.insert nvTempMeta 0) hStep hm2
    · have hEqH : H' = H := hH'Keep hHit; cases hEqH
      have hnotCond : ¬ (data ≠ 0#64 ∧ m[nvTempMeta]? = some 1 ∧
          decide (nvTempP ∈ ptrs) = true) := by
        intro ⟨_, hget1, hdec⟩
        have hmem := of_decide_eq_true hdec
        rcases hH with rfl | rfl
        · have h0 := (nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl) nv_tempMem_eq0
            nv_tempMem_eq0 hmA).1
          rw [h0] at hget1; cases hget1
        · exact hHit ⟨rfl, hmem⟩
      rw [ite_eq_right hnotCond, ← hm1Eq]; exact hQ H m1 hStep hm1

private theorem nv_lkApps_ne_nonApp : ∀ {hd e' : LkExpr} {args : List LkExpr},
    args ≠ [] → (∀ f a, e' ≠ .app f a) → lkApps hd args ≠ e'
  | _, _, [], h, _ => (h rfl).elim
  | hd, e', [a], _, hna => fun heq => hna hd a heq.symm
  | hd, _, a :: _ :: _, _, hna => nv_lkApps_ne_nonApp (hd := .app hd a) (by simp) hna

private theorem nvInvH_heap {H Fr Δ lps k m} (hm : nvInvH H Fr Δ lps k m) :
    H = nvH0 ∨ H = nvH1 :=
  let ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm; h1.1

private theorem nvInvH_ctx {H Fr Δ lps k m} (hm : nvInvH H Fr Δ lps k m) : Δ = .empty :=
  let ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm; h1.2.2.1

private theorem typeCompat_sPi_USetoid_false {InBound : Nat → Prop} {H : SemHierarchy InBound}
    {S : H.Val} {B : H.Val → H.Val} {k : Nat} {hk : InBound k}
    (hR : H.IsRespFam S B) (hc : TypeCompat H (H.sPi S B) (H.USetoid k hk)) : False := by
  generalize hE1 : H.sPi S B = T1 at hc
  generalize hE2 : H.USetoid k hk = T2 at hc
  cases hc with
  | refl => exact sPi_ne_USetoid hR (hE1.trans hE2.symm)
  | sort => exact sPi_ne_USetoid hR hE1
  | sPi _ hRb _ _ _ _ _ => exact sPi_ne_USetoid hRb hE2.symm

private def nv_lower_ext (bud : VBudget) :
    TcInferCastBLowerExt NvFrame (fun k => k ≤ 8) bud nvEnv (fun _ _ _ _ _ _ => False) {}
      (fun _ => 0) nvRt nvPool nvTcSt nvTc nvInvH nvGammaExt where
  envP := nvEnvP
  extOf := NvFrame.ext
  headOf := NvFrame.head
  frUpd := fun Fr ext head P => ⟨ext, head, P ⋆ Fr.P⟩
  invH_frUpd_id := by intro H Fr Δ lps k m; simp [nvInvH, emp_sep]
  invH_frUpd_sep := by
    intro H Fr ext head P Δ lps k m; unfold nvInvH; dsimp only
    rw [emp_sep, sep_comm P Fr.P, ← sep_assoc]
  invH_frUpd_congr := fun hPQ hm => sep_mono_r (fun _ h => sep_mono hPQ h) hm
  invH_wf := fun hm => by
    obtain ⟨_, _, _, _, ⟨hH, hhd, _, _, _, _⟩, _⟩ := sep_iff.mp hm
    have ⟨hwf, hnd⟩ := nvH_wf hH
    exact ⟨hwf, hnd, hhd ▸ Or.inr (Or.inl (by decide))⟩
  invH_frUpd_head_live := fun hm => by
    obtain ⟨_, _, _, _, ⟨_, hhd, _, _, _, _⟩, _⟩ := sep_iff.mp hm
    dsimp only at hhd; exact hhd ▸ Or.inr (Or.inl (by decide))
  invH_appNumArgs_lt := fun hm hde => by
    rcases nv_liveExprIn_inv (nvInvH_heap hm) hde with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      simp [nvSort0E, nvPiE, lkExprAppNumArgs]
  invH_cinfo_levels_wf := fun hm hci =>
    False.elim (nv_liveCInfoIn_false (nvInvH_heap hm) hci)
  invH_lvls_offset_lt := fun hm hls _ hu => by
    have ⟨_, hus⟩ := nv_liveLevelsIn_inv (nvInvH_heap hm) hls
    subst hus; cases hu
  inv_ptrs := fun hm => nv_inv_ptrs hm
  inv_lctx_save := fun hm => nv_inv_lctx_save hm
  inc_ok := fun H S Fr Δ lps k o m Q hm _ _ hQ => by
    simp only [nvGammaExt, t1, ↓reduceDIte]
    by_cases hsc : o = 0#64 ∨ isTaggedScalar o = true
    · rw [ite_eq_left hsc]
      exact hQ H m (borrowStepH_refl S H) (nv_freshOwnedH_of_scalar hsc) hm
    · rw [ite_eq_right hsc]; trivial
  dec_ok := fun H S Fr Δ lps k o m Q hm _ hDrop hQ => by
    simp only [nvGammaExt, t2, ↓reduceDIte]
    have hH := nvInvH_heap hm
    have ⟨hFree, hKeep⟩ := nv_dec_step_of_dropSafe hH hDrop
    by_cases hTmp : o = nvTempP ∧ H = nvH1
    · rcases hTmp with ⟨rfl, rfl⟩
      obtain ⟨hget1, hm0⟩ := nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl)
        nv_tempMem_eq1 nv_tempMem_eq0 hm
      rw [ite_eq_left ⟨rfl, hget1⟩]
      exact hQ (0#32, ()) nvH0 (m.insert nvTempMeta 0) (hFree ⟨rfl, rfl⟩) hm0
    · have hnotCond : ¬ (o = nvTempP ∧ m[nvTempMeta]? = some 1) := by
        intro ⟨ho, hget1⟩; subst ho
        rcases hH with rfl | rfl
        · have h0 := (nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl) nv_tempMem_eq0
            nv_tempMem_eq0 hm).1
          rw [h0] at hget1; cases hget1
        · exact hTmp ⟨rfl, rfl⟩
      rw [ite_eq_right hnotCond]; exact hQ (0#32, ()) H m (hKeep hTmp) hm
  setErr_ok := fun H _ _ _ _ _ _ _ _ m _ hm _ _ _ hQ => hQ H m (LkHeapExt.refl H) hm
  tag_ok := fun H _ _ _ _ _ _ m _ hm hde hQ => by
    simp only [nvGammaExt, t1, ↓reduceDIte]
    rcases nv_liveExprIn_inv (nvInvH_heap hm) hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp only [↓reduceIte]
      exact hQ 4#32 m hm (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun _ => ⟨nvConstNm, [], rfl⟩) (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    · simp only [show nvSort0P ≠ nvConstP by decide, ↓reduceIte]
      exact hQ 3#32 m hm (fun h => by cases h) (fun h => by cases h) (fun h => by cases h)
        (fun h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)
    · simp only [show nvPiP ≠ nvConstP by decide, show nvPiP ≠ nvSort0P by decide, ↓reduceIte]
      exact hQ 7#32 m hm (fun h => by cases h)
        (fun _ => ⟨.anonymous, .sort .zero, .sort .zero, .default, rfl⟩)
        (fun h => by cases h) (fun h => by cases h) (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ => rfl) (fun _ _ _ _ _ h => by cases h)
  ctorGet_ok := fun H _ _ _ _ o _ idx m _ hm hde hval hQ => by
    have hH := nvInvH_heap hm
    simp only [nvGammaExt, t1, ↓reduceDIte, lkCtorGetSpec]
    obtain ⟨⟨Rc0, hRc0⟩, ⟨Rc1, hRc1⟩, ⟨Rp0, hRp0⟩, ⟨Rp1, hRp1⟩, ⟨Rp2, hRp2⟩, ⟨Rs0, hRs0⟩⟩ :=
      nv_expr_cells hm
    rcases nv_liveExprIn_inv hH hde with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hCtor : LkTwoZoneCtor H LkPersistMap.empty nvConstP 4 [nvNameP, 1#64]
          (scalarToBytes i64 (LkExpr.const nvConstNm []).data) :=
        ⟨by decide, by decide, Or.inl ⟨nvObjConst, nvH_const hH, rfl, rfl, rfl⟩⟩
      rcases hval with rfl | rfl
      · refine ⟨nvNameP, Rc0, by simpa using hRc0, ?_⟩
        refine hQ nvNameP m hm
          (fun S hcl hS => hcl nvConstP nvNameP hS (Or.inl ⟨4, [nvNameP, 1#64], _, hCtor,
            List.mem_cons_self⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | (intro _ _ _ heq; injection heq with h1 _; subst h1; exact nv_liveNameIn_intro hH)
          | (intros; contradiction)
      · refine ⟨1#64, Rc1, by rwa [show nvConstP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) =
            nvConstP + 16#64 by decide], ?_⟩
        refine hQ 1#64 m hm
          (fun S hcl hS => hcl nvConstP 1#64 hS (Or.inl ⟨4, [nvNameP, 1#64], _, hCtor,
            List.mem_cons_of_mem _ List.mem_cons_self⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | (intro _ _ _ heq; injection heq with _ h2; subst h2; rfl)
          | (intros; contradiction)
    · have hCtor : LkTwoZoneCtor H LkPersistMap.empty nvSort0P 3 [1#64]
          (scalarToBytes i64 nvSort0E.data) :=
        ⟨by decide, by decide, Or.inl ⟨nvObjSort0, nvH_sort0 hH, rfl, rfl, rfl⟩⟩
      cases hval
      refine ⟨1#64, Rs0, by simpa using hRs0, ?_⟩
      refine hQ 1#64 m hm
        (fun S hcl hS => hcl nvSort0P 1#64 hS (Or.inl ⟨3, [1#64], _, hCtor, List.mem_cons_self⟩))
        ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      all_goals first
        | (intro _ _ heq; injection heq with h1; subst h1; rfl)
        | (intros; contradiction)
    · have hCtor : LkTwoZoneCtor H LkPersistMap.empty nvPiP 7 [1#64, nvSort0P, nvSort0P]
          (scalarToBytes i64 nvPiE.data ++ [LkBinderInfo.default.toU8.toNat.toUInt8]) :=
        ⟨by decide, by decide, Or.inl ⟨nvObjPi, nvH_pi hH, rfl, rfl, rfl⟩⟩
      rcases hval with rfl | rfl | rfl
      · refine ⟨1#64, Rp0, by simpa using hRp0, ?_⟩
        refine hQ 1#64 m hm
          (fun S hcl hS => hcl nvPiP 1#64 hS (Or.inl ⟨7, [1#64, nvSort0P, nvSort0P], _, hCtor,
            List.mem_cons_self⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | (intro _ _ _ _ _ heq; injection heq with h1 _ _ _; subst h1; rfl)
          | (intros; contradiction)
      · refine ⟨nvSort0P, Rp1, by rwa [show nvPiP + 8#64 + ((1#32 : BitVec 32).setWidth 64 <<< 3) =
            nvPiP + 16#64 by decide], ?_⟩
        refine hQ nvSort0P m hm
          (fun S hcl hS => hcl nvPiP nvSort0P hS (Or.inl ⟨7, [1#64, nvSort0P, nvSort0P], _,
            hCtor, List.mem_cons_of_mem _ List.mem_cons_self⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | (intro _ _ _ _ _ heq; injection heq with _ h2 _ _; subst h2
             exact nv_liveExprIn_sort0_intro hH)
          | (intros; contradiction)
      · refine ⟨nvSort0P, Rp2, by rwa [show nvPiP + 8#64 + ((2#32 : BitVec 32).setWidth 64 <<< 3) =
            nvPiP + 24#64 by decide], ?_⟩
        refine hQ nvSort0P m hm
          (fun S hcl hS => hcl nvPiP nvSort0P hS (Or.inl ⟨7, [1#64, nvSort0P, nvSort0P], _,
            hCtor, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)⟩))
          ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
        all_goals first
          | (intro _ _ _ _ _ heq; injection heq with _ _ h3 _; subst h3
             exact nv_liveExprIn_sort0_intro hH)
          | (intros; contradiction)
  binderInfo_ok := fun _ _ _ _ _ _ _ m _ hm hde h hQ => by
    rcases nv_liveExprIn_inv (nvInvH_heap hm) hde with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    · rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ <;> cases h
    · exact hQ 0#32 m hm (fun _ _ _ _ h => by cases h)
        (fun _ _ _ _ heq => by injection heq with _ _ _ hbi; subst hbi; decide)
  hasLooseBvars_ok := fun _ _ _ _ _ _ _ m _ hm hde hQ => by
    rcases nv_liveExprIn_inv (nvInvH_heap hm) hde with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
      exact hQ 0#32 m hm fun _ => rfl
  listLen_ok := fun _ _ _ _ _ _ m _ hm _ hQ =>
    hQ 0#64 m hm
      (fun _ h => by rw [(nv_liveLpsIn_inv (nvInvH_heap hm) h).2]; rfl)
      (fun _ h => by rw [(nv_liveLevelsIn_inv (nvInvH_heap hm) h).2]; rfl)
  listHead_ok := fun _ _ _ _ _ _ m _ hm h => by
    have hH := nvInvH_heap hm
    rcases h with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact absurd (nv_liveLevelsIn_inv hH h).2 (by simp)
    · exact absurd (nv_liveLpsIn_inv hH h).2 (by simp)
  listTail_ok := fun _ _ _ _ _ _ _ _ m _ hm h =>
    absurd (nv_liveLevelsIn_inv (nvInvH_heap hm) h).2 (by simp)
  checkLevel_ok := fun H _ _ _ _ _ _ m _ hm hu hQ => by
    have ⟨_, huE⟩ := nv_liveLevelIn_inv (nvInvH_heap hm) hu; subst huE
    exact hQ 1#32 H m (LkHeapExt.refl H) hm fun _ => ⟨.zero, rfl⟩
  nameEq_ok := fun H _ _ _ _ a b _ _ m _ hm ha hb hQ => by
    simp only [nvGammaExt, t3, ↓reduceDIte]
    have hH := nvInvH_heap hm
    exact hQ _ m hm fun hne => by
      by_cases hab : a = b
      · subst hab; exact liveNameIn_func (nvH_wf hH).1 ha hb
      · rw [ite_eq_right hab] at hne; exact (hne rfl).elim
  envFind_ok := fun H _ _ _ _ _ _ m _ hm _ _ hQ =>
    hQ 0#64 H m (LkHeapExt.refl H) hm fun h => (h rfl).elim
  cinfoLparams_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveCInfoIn_false (nvInvH_heap hm) h).elim
  cinfoType_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveCInfoIn_false (nvInvH_heap hm) h).elim
  cinfoIsUnsafe_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveCInfoIn_false (nvInvH_heap hm) h).elim
  cinfoIsDefn_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveCInfoIn_false (nvInvH_heap hm) h).elim
  cinfoIsInduct_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveCInfoIn_false (nvInvH_heap hm) h).elim
  cinfoVal_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveCInfoIn_false (nvInvH_heap hm) h).elim
  defnValSafety_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveDefnVal_false (nvInvH_heap hm) h).elim
  indHasProjs_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveIndVal_false (nvInvH_heap hm) h).elim
  indNparams_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveIndVal_false (nvInvH_heap hm) h).elim
  indCtors_ok := fun _ _ _ _ _ _ _ _ _ hm h => (nv_liveIndVal_false (nvInvH_heap hm) h).elim
  toProjIdx_ok := fun _ _ _ _ _ _ n m _ hm hn hQ => by
    obtain ⟨hle, hb⟩ := nv_liveNatIn_inv (nvInvH_heap hm) hn
    subst hb; simp only [nvGammaExt, t1, ↓reduceDIte]
    rw [nv_lkBox_and_one, ite_eq_right (by decide)]
    have hnLt : n < 2 ^ 63 := by unfold lkMaxSmallNat at hle; omega
    have hlt : (BitVec.ofNat 64 n).toNat < 2 ^ 63 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hnLt
    exact hQ _ m hm fun _ => by
      rw [nv_lkBox_unbox _ hlt, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact ⟨rfl, hnLt⟩
  box_ok := fun _ _ _ _ _ i m _ hm hi hQ => by
    simp only [nvGammaExt, t1, ↓reduceDIte]
    have hle : i.toNat ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
    exact hQ ((i <<< 1#64) ||| 1#64) m hm
      (Or.inl (Or.inl ⟨hle, by simp [lkBox]⟩)) (nv_box_isTaggedScalar i)
  mkProj_ok := fun H S _ _ _ _ snP bi peP _ idx _ m _ hm hsn hbi hpe _ hQ => by
    simp only [nvGammaExt, t1, ↓reduceDIte]
    have hH := nvInvH_heap hm
    have ⟨hwfH, hndH⟩ := nvH_wf hH
    obtain ⟨_, hbiEq⟩ := nv_liveNatIn_inv hH hbi; subst hbiEq
    have hbiNone : H (lkBox (BitVec.ofNat 64 idx)) = none := by
      cases h : H (lkBox (BitVec.ofNat 64 idx)) with
      | none => rfl
      | some o =>
        have hns := (hwfH _ o h).2; rw [nv_lkBox_isTaggedScalar] at hns; cases hns
    have hsnStep :
        LkDecStep (withRootsC H S [lkBox (BitVec.ofNat 64 idx), peP]) snP H H := by
      rcases nv_liveNameIn_inv hH hsn with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact nv_lkDecStep_of_noop (by
          cases h : H 1#64 with
          | none => rfl
          | some o => have hns := (hwfH _ o h).2; simp [isTaggedScalar] at hns)
      · exact nv_lkDecStep_of_stuck (nvH_name hH) rfl
    have hpeStep : LkDecStep (withRootsC H S []) peP H H := by
      rcases nv_liveExprIn_inv hH hpe with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact nv_lkDecStep_of_stuck (nvH_const hH) rfl
      · exact nv_lkDecStep_of_stuck (nvH_sort0 hH) rfl
      · exact nv_lkDecStep_of_stuck (nvH_pi hH) rfl
    exact hQ 0#64 H m hm
      (fun _ => .cons hwfH hndH hsnStep hwfH hndH
        (.cons hwfH hndH (nv_lkDecStep_of_noop hbiNone) hwfH hndH
          (.cons hwfH hndH hpeStep hwfH hndH .nil)))
      (fun h => (h rfl).elim)
  mkSort_ok := fun H _ _ _ _ _ u _ m _ hm hu _ _ hQ => by
    have hH := nvInvH_heap hm
    have ⟨huEq, _⟩ := nv_liveLevelIn_inv hH hu; subst huEq
    have h1None : H 1#64 = none := by
      cases h : H 1#64 with
      | none => rfl
      | some o => have hns := ((nvH_wf hH).1 _ o h).2; simp [isTaggedScalar] at hns
    exact hQ 0#64 H m hm (fun _ => nv_lkDecStep_of_noop h1None) (fun h => (h rfl).elim)
  levelMkIMax_ok := fun H _ _ _ _ _ _ _ _ _ _ _ m _ _ hm hu hv _ _ _ _ hQ => by
    have hH := nvInvH_heap hm
    have ⟨_, huE⟩ := nv_liveLevelIn_inv hH hu; subst huE
    have ⟨_, hvE⟩ := nv_liveLevelIn_inv hH hv; subst hvE
    exact hQ 1#64 H m (borrowStepH_refl _ _) hm fun _ =>
      ⟨nv_freshOwnedH_of_scalar (Or.inr (by decide)), .zero, .zero, rfl, nv_levelZero_db, rfl,
       fun _ => rfl⟩
  instLParams_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ _ _ hQ =>
    hQ 0#64 H m (borrowStepH_refl _ _) hm fun h => (h rfl).elim
  inst1_ok := fun H _ _ _ _ _ _ _ _ _ m _ _ hm _ _ hQ =>
    hQ 0#64 H m (borrowStepH_refl _ _) hm fun h => (h rfl).elim
  instRev_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ hQ =>
    hQ 0#64 H m (borrowStepH_refl _ _) hm fun h => (h rfl).elim
  cheapBeta_ok := fun H _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ _ hQ =>
    hQ 0#64 H m (borrowStepH_refl _ _) hm fun h => (h rfl).elim
  mkCdeclFresh_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ _ _ hQ =>
    hQ 0#64 H m (fun _ => ⟨borrowStepH_refl _ _, hm⟩) fun h => (h rfl).elim
  mkLdeclFresh_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ _ _ _ _ hQ =>
    hQ 0#64 H m (fun _ => ⟨borrowStepH_refl _ _, hm⟩) fun h => (h rfl).elim
  mkPiLam_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ hQ =>
    hQ 0#64 H m (borrowStepH_refl _ _) hm fun h => (h rfl).elim
  mkPiLet_ok := fun H _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ _ hm _ _ _ _ _ hQ =>
    hQ 0#64 H m (borrowStepH_refl _ _) hm fun h => (h rfl).elim
  validateFvars_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ m _ hm _ hQ => hQ 1#32 m hm
  vecNextCap_ok := fun _ _ _ _ _ _ _ m _ hm hQ => hQ 0#64 m hm fun h => (h rfl).elim
  u64VecAlloc_grow_ok := nv_u64VecAlloc_grow_ok
  u64VecAlloc_fresh_ok := fun H Fr ext head P Δ lps k n m Q hm _ hQ => by
    simp only [nvGammaExt, t3, t1, ↓reduceDIte]
    obtain ⟨mI, mPF, huI, hdI, ⟨hH, rfl, rfl, rfl, hext, hmemI⟩, hPF⟩ := sep_iff.mp hm
    by_cases hcan : n = 1#64 ∧ ext = AllocMap.empty
    · rcases hcan with ⟨rfl, rfl⟩
      obtain ⟨hget0, hmStep⟩ := nv_alloc_fresh_step hm
      rw [ite_eq_left ⟨trivial, rfl, hget0⟩]
      exact hQ nvVec1 (m.insert nvVecMeta 1) (fun h => by cases h) fun _ =>
        ⟨16, by decide, by decide, by decide, by decide, by decide,
          by rw [show (1#64 : BitVec 64).toNat * 8 = 8 by decide, show allocCap 8 = 16 by decide]
             exact Nat.le_refl _,
          by decide, rfl, sep_mono_r (fun _ h => by rw [sep_assoc]; exact h) hmStep⟩
    · have hfalse1 : ¬ (True ∧ n = 1#64 ∧ m[nvVecMeta]? = some 0) := by
        intro ⟨_, hn1, hget0⟩
        rcases hext.resolve_left (fun hemp => hcan ⟨hn1, hemp⟩) with heq1 | heq2
        · have h1 := nv_vecMeta_eq (sep_iff.mpr ⟨mI, mPF, huI, hdI, hmemI, hPF⟩)
            (heq1 ▸ nv_slabMem_1)
          rw [h1] at hget0; cases hget0
        · have h2 := nv_vecMeta_eq (sep_iff.mpr ⟨mI, mPF, huI, hdI, hmemI, hPF⟩)
            (heq2 ▸ nv_slabMem_2)
          rw [h2] at hget0; cases hget0
      have hfalse2 : ¬ (0#64 = nvVec1 ∧ n = 3#64 ∧ m[nvVecMeta]? = some 1) :=
        fun ⟨h, _⟩ => absurd h (by decide)
      rw [ite_eq_right hfalse1, ite_eq_right hfalse2]
      exact hQ 0#64 m (fun _ => hm) (fun h => (h rfl).elim)
  u64VecFree_ok := fun _ _ _ _ _ _ _ _ data _ _ _ _ m _ hnone hm hQ => by
    simp only [nvGammaExt, t2, ↓reduceDIte]
    have hmA : nvInvH _ ⟨_, _, u64VecMem data _ _ _ _ ⋆ (_ ⋆ _)⟩ _ _ _ m :=
      sep_mono_r (fun _ h => by rw [← sep_assoc]; exact h) hm
    obtain ⟨m', hmEq, hm'⟩ := nv_free_common hnone hmA
    by_cases hcond : (data = nvVec1 ∧ m[nvVecMeta]? = some 1) ∨
        (data = nvVec2 ∧ m[nvVecMeta]? = some 2)
    · rw [ite_eq_left hcond] at hmEq ⊢; rw [← hmEq]; exact hQ m' hm'
    · rw [ite_eq_right hcond] at hmEq ⊢; rw [← hmEq]; exact hQ m' hm'
  objVecFree_ok := nv_objVecFree_ok
  getAppNumArgs_ok := fun _ _ _ _ _ _ _ m _ hm hde hQ => by
    rcases nv_liveExprIn_inv (nvInvH_heap hm) hde with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact hQ 0#64 m hm ⟨.const nvConstNm [], [], rfl, rfl, fun _ _ h => by cases h⟩
    · exact hQ 0#64 m hm ⟨nvSort0E, [], rfl, rfl, fun _ _ h => by cases h⟩
    · exact hQ 0#64 m hm ⟨nvPiE, [], rfl, rfl, fun _ _ h => by cases h⟩
  fillFwd_ok := fun _ _ _ _ _ _ _ _ _ _ _ args _ _ _ m _ hm hde hsp hlen hn0 => by
    have hne : args ≠ [] := fun hnil => hn0 (BitVec.eq_of_toNat_eq (by rw [hlen, hnil]; rfl))
    rcases nv_liveExprIn_inv (nvInvH_heap hm) hde with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
    · exact absurd hsp.symm (nv_lkApps_ne_nonApp hne fun _ _ h => by cases h)
    · exact absurd hsp.symm (nv_lkApps_ne_nonApp hne fun _ _ h => by cases h)
    · exact absurd hsp.symm (nv_lkApps_ne_nonApp hne fun _ _ h => by cases h)

private theorem nv_env_proj_meta (bud : VBudget) :
    TcEnvProjCastBMeta (fun k => k ≤ 8) bud nvEnv (fun _ _ _ _ _ _ => False) {} where
  consts_tr := fun _ _ h => by cases h
  const_proj_instL := fun _ _ => fun {_ _ _ _ _ _ _} htr => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hf, _⟩ := htr; cases hf
  hasProj_wf := fun h => by cases h
  hasProj_param_wellTyped := fun h => by cases h
  hasProj_field_rec := fun h => by cases h

public section

/-- **Unconditional (`0`-Hypothesis!) Positive Concrete Non-Vacuity Witness for 19-Rule CastB
`Infer` (`SF-D4a`)**:
Jointly inhabits:
- Real 19-rule `Sort 0..8`
  `WFStd3CastB (fun k => k ≤ 8) budSubC budC nvEnv (fun _ _ _ _ _ _ => False)`;
- Polymorphic-`Frame` `TcInferCastBLowerExt` (`NvFrame`), `TcInferCastBMeta` (with **non-vacuous**
  `dom`-linked `pi_dom_eq` on a concrete heap containing live `Prop → Prop : Type 0` at `0x3100#64`,
  discharged via `IsDefEqCastB.sound` + `sPi_ne_USetoid`, ZERO `cases hE`!), `TcEnvProjCastBMeta`,
  and ALL `8/8` fields of `TcLowerDeepInferCastB` (`tcLowerDeepInferCastB_of_lower`) with literal
  `LiveExprIn`/`LiveNameIn`/`LiveLevelIn`/`LiveNatIn` (ZERO `toLevelEquivHeapDen` wrapper!);
AND positively executes:
1. Literal `lkCtorGetSpec` via `Γext "lk_ctor_get"` on `0x3000#64` (`.const`, fields 0 and 1) and
   `0x3100#64` (live `.forallE` `Prop → Prop`, field 1 → `0x3180#64` `.sort .zero`), plus
   `lk_obj_tag` returning `7#32` on `0x3100#64`;
2. Real `lk_inc` on scalar `1#64` (`head`) returning `FreshOwnedH` (note: non-scalar heap-pointer
   `lk_inc` in `nvGammaExt` uses `else True` solely due to the `SF-D3`-blocked read-only
   `LkDecStep` obstruction proved in `freshOwnedH_existing_heap_obj_obstruction`; all other
   externs execute concretely with ZERO `True`);
3. Real `H.erase` leaf free via `Γext "lk_dec"` on `rc = 1#32` `0x3300#64` (`H1 ↦ H1.erase 0x3300`);
4. Non-OOM `lk_level_mk_imax` (`1#64`, literal `LiveLevelIn`) and `lk_box`/`lk_tc_to_proj_idx`;
5. Full `u64Vec` lifecycle: fresh alloc (`0x4000#64`, `cap = 1, capB = 16`) → write `[0x3000#64]` →
   **non-null byte-copying grow `lk_tc_u64_vec_alloc (0x2000#64, 0x4000#64, 3#64)` returning
   `0x4020#64 ≠ 0#64` with `newCapB = 32` preserving
   `u64VecMem 0x4020#64 1#64 3#64 32 [0x3000#64]`**
   → read-back `cell64 0x4020#64 0x3000#64` → `lk_tc_u64_vec_free`! -/
theorem nv_tcLowerDeepInferCastB_concrete :
    ∃ (Frame : Type) (budSubC budC : VBudget) (env : SpecVEnv)
      (H1 : LkHeapMap) (Fr0 : Frame) (m1 : Mem 64)
      (invH : LkHeapMap → Frame → VLCtx → List LkName → Nat → Mem 64 → Prop) (Γext : Env),
      ∃ (hl : TcInferCastBLowerExt Frame (fun k => k ≤ 8) budC env (fun _ _ _ _ _ _ => False) {}
          (fun _ => 0) 0x2000#64 0x1200#64 0x1100#64 0x1000#64 invH Γext),
        WFStd3CastB (fun k => k ≤ 8) budSubC budC env (fun _ _ _ _ _ _ => False) ∧
        TcInferCastBMeta (fun k => k ≤ 8) budC env (fun _ _ _ _ _ _ => False) {} hl.domExpr ∧
        TcEnvProjCastBMeta (fun k => k ≤ 8) budC env (fun _ _ _ _ _ _ => False) {} ∧
        TcLowerDeepInferCastB Frame (fun k => k ≤ 8) budC env (fun _ _ _ _ _ _ => False) {}
          (fun _ => 0) (fun _ => True) 0x2000#64 0x1200#64 0x1100#64 0x1000#64 invH Γext ∧
        invH H1 Fr0 .empty [] 0 m1 ∧
        (∃ eo, H1 0x3300#64 = some eo ∧ eo.hdr.rc = 1#32) ∧
        LiveExprIn H1 0x3000#64 (.const (.num .anonymous 99) []) ∧
        LiveExprIn H1 0x3100#64 (.forallE .anonymous (.sort .zero) (.sort .zero) .default) ∧
        LiveLevelIn H1 1#64 .zero ∧
        -- 1. Literal `lkCtorGetSpec` & `lk_obj_tag` on `.const` (`0x3000`) & `.forallE` (`0x3100`)
        (Γext "lk_ctor_get" [i64, i32] t1 (0x3000#64, 0#32, ()) m1
          (fun (v, ()) _ => v = 0x3200#64 ∧ LiveNameIn H1 v (.num .anonymous 99))
          (fun _ _ _ _ => False)) ∧
        (Γext "lk_ctor_get" [i64, i32] t1 (0x3000#64, 1#32, ()) m1
          (fun (v, ()) _ => v = 1#64 ∧ LiveLevelsIn H1 v []) (fun _ _ _ _ => False)) ∧
        (Γext "lk_obj_tag" t1 [i32] (0x3100#64, ()) m1
          (fun (t, ()) _ => t = 7#32) (fun _ _ _ _ => False)) ∧
        (Γext "lk_ctor_get" [i64, i32] t1 (0x3100#64, 1#32, ()) m1
          (fun (v, ()) _ => v = 0x3180#64 ∧ LiveExprIn H1 v (.sort .zero))
          (fun _ _ _ _ => False)) ∧
        -- 2. Scalar `lk_inc` on `1#64`
        (Γext "lk_inc" t1 [] (1#64, ()) m1
          (fun () m1' => invH H1 Fr0 .empty [] 0 m1') (fun _ _ _ _ => False)) ∧
        -- 3. Real `H.erase` leaf free on `rc = 1#32` object `0x3300#64`
        (Γext "lk_dec" t2 [i32] (0x2000#64, 0x3300#64, ()) m1
          (fun (_, ()) m0 =>
            (H1.erase 0x3300#64) 0x3300#64 = none ∧
            invH (H1.erase 0x3300#64) Fr0 .empty [] 0 m0 ∧
            -- 4. Non-OOM `lk_level_mk_imax` & `lk_box`/`lk_tc_to_proj_idx`
            Γext "lk_level_mk_imax" t4 t1 (0x2000#64, 0x1200#64, 1#64, 1#64, ()) m0
              (fun (r, ()) _ => r = 1#64 ∧ r ≠ 0#64 ∧ LiveLevelIn (H1.erase 0x3300#64) r .zero)
              (fun _ _ _ _ => False) ∧
            Γext "lk_box" t1 t1 (3#64, ()) m0
              (fun (b, ()) mb => b = 7#64 ∧
                Γext "lk_tc_to_proj_idx" t1 t1 (b, ()) mb
                  (fun (idx, ()) _ => idx = 3#64 ∧ idx.toNat < 2 ^ 63) (fun _ _ _ _ => False))
              (fun _ _ _ _ => False) ∧
            -- 5. Full `u64Vec` lifecycle including non-null GROW `capB = 16 → newCapB = 32`!
            Γext "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, 0#64, 1#64, ()) m0
              (fun (raw1, ()) ma => raw1 = 0x4000#64 ∧ raw1 ≠ 0#64 ∧
                invH (H1.erase 0x3300#64)
                  (hl.frUpd Fr0 (allocMapAdd (hl.extOf Fr0) raw1 1#64 16) (hl.headOf Fr0)
                    (u64VecMem raw1 0#64 1#64 16 [])) .empty [] 0 ma ∧
                ∃ mb, invH (H1.erase 0x3300#64)
                    (hl.frUpd Fr0 (allocMapAdd (hl.extOf Fr0) raw1 1#64 16) (hl.headOf Fr0)
                      (u64VecMem raw1 1#64 1#64 16 [0x3000#64])) .empty [] 0 mb ∧
                  Γext "lk_tc_u64_vec_alloc" t3 t1 (0x2000#64, raw1, 3#64, ()) mb
                    (fun (raw2, ()) mc => raw2 = 0x4020#64 ∧ raw2 ≠ 0#64 ∧
                      invH (H1.erase 0x3300#64)
                        (hl.frUpd Fr0 (allocMapAdd (hl.extOf Fr0) raw2 3#64 32) (hl.headOf Fr0)
                          (u64VecMem raw2 1#64 3#64 32 [0x3000#64])) .empty [] 0 mc ∧
                      (∃ R, (cell64 raw2 0x3000#64 ⋆ R) mc) ∧
                      Γext "lk_tc_u64_vec_free" t2 [] (0x2000#64, raw2, ()) mc
                        (fun () md => invH (H1.erase 0x3300#64) Fr0 .empty [] 0 md)
                        (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              (fun _ _ _ _ => False))
          (fun _ _ _ _ => False)) := by
  obtain ⟨budSubC, budC, _, _, _, hwfC, _, hpi, happ, hconst, hsort⟩ :=
    wfStd3CastB_to_cum nvEnv_wfStd3CastB
  let hl := nv_lower_ext budC
  have hclC : nvEnv.Closed := hwfC.closed
  obtain ⟨hclM, husesM, _, M, hM, _, _, hDefM, h1cM⟩ :=
    wfStd3CastB_model_exists_cast boundedHierarchy8 hwfC
  have hmI : TcInferCastBMeta (fun k => k ≤ 8) budC nvEnv (fun _ _ _ _ _ _ => False) {}
      hl.domExpr :=
    { inBound_wf := inBoundWf_le8
      metaCast := tcEnvMetaCastB_of_wfStd3CastB_exact hwfC hpi happ hconst
      curIdx_lt := fun h => False.elim h
      sort_inv := fun h => isDefEqCastB_sort_inv hsort h
      const_inv := fun h => isDefEqCastB_const_inv hconst h
      tr_defeq_castB := fun h1 h2 hT => by cases trExprCastB_uniq_emptyEnv h1 h2; exact hT
      lam_inv := fun h => (isDefEqCastB_lam_inv_both_noDefEq hclC nvEnv_noDefEqs h).1 _ _ rfl
      pi_dom_eq := fun {lps v Δ fE piE subst nm domE bodyE bi f A1 A2 B1 B2}
          hdomF hdomPi _ hinst htrF htrPi hf1 _ => by
        obtain ⟨Hf, _, _, _, mf, pf, hmf, hdef⟩ := hdomF
        obtain ⟨Hp, _, _, _, mp, pp, hmp, hdep⟩ := hdomPi
        have hΔ : Δ = VLCtx.empty := nvInvH_ctx hmf
        subst hΔ
        have hPiEq : piE = nvPiE := by
          rcases nv_liveExprIn_inv (nvInvH_heap hmp) hdep with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
          · rw [h1] at hinst; simp [LkExpr.instantiatePure] at hinst
          · rw [h2] at hinst; simp [nvSort0E, LkExpr.instantiatePure] at hinst
          · exact h3
        rw [hPiEq] at hinst
        have hInstPi : nvPiE.instantiatePure 0 subst true = nvPiE := by
          simp [nvPiE, LkExpr.instantiatePure]
        rw [hInstPi] at hinst; cases hinst
        cases htrPi with | forallE htrD htrB =>
        cases htrD with | sort huD =>
          cases huD
          cases htrB with | sort huB =>
            cases huB
            have hSnd :=
              hf1.sound hclM husesM hM hDefM h1cM (fun _ hm => False.elim (List.not_mem_nil hm))
                .nil
            have hSem := hSnd.2.2.2.1
            have hEvalPi :
                evalExpr boundedHierarchy8 M v [] (.forallE (.sort .zero) (.sort .zero)) =
                boundedHierarchy8.sPi (boundedHierarchy8.USetoid 0 (by decide))
                  (fun _ => boundedHierarchy8.USetoid 0 (by decide)) := by
              change boundedHierarchy8.sPi (evalExpr boundedHierarchy8 M v [] (.sort .zero))
                (fun x => evalExpr boundedHierarchy8 M v (x :: []) (.sort .zero)) = _
              rw [evalExpr_sort_inBound boundedHierarchy8 M v [] .zero (by simp [VLevel.eval])]
              congr 1; funext x
              exact evalExpr_sort_inBound boundedHierarchy8 M v [x] .zero (by simp [VLevel.eval])
            rw [hEvalPi] at hSem
            have hResp : boundedHierarchy8.IsRespFam (boundedHierarchy8.USetoid 0 (by decide))
                (fun _ => boundedHierarchy8.USetoid 0 (by decide)) :=
              ⟨boundedHierarchy8.isSetoid_USetoid 0 (by decide),
               fun _ _ => boundedHierarchy8.isSetoid_USetoid 0 (by decide), fun _ _ _ => rfl⟩
            rcases nv_liveExprIn_inv (nvInvH_heap hmf) hdef with ⟨_, h1⟩ | ⟨_, h2⟩ | ⟨_, h3⟩
            · rw [h1] at htrF; cases htrF with | const hls =>
              cases hls
              simp only [SemHasType, nvEnv, VEnv.addConstRaw, ↓reduceIte, VExpr.instL,
                VLevel.inst] at hSem
              rw [evalExpr_sort_inBound boundedHierarchy8 M v [] .zero
                (by simp [VLevel.eval])] at hSem
              exact False.elim (typeCompat_sPi_USetoid_false hResp hSem)
            · rw [h2] at htrF; cases htrF with | sort hu =>
              obtain ⟨k, hk, hc⟩ := hSem
              exact False.elim (typeCompat_sPi_USetoid_false hResp hc)
            · rw [h3] at htrF; cases htrF with | forallE _ _ =>
              obtain ⟨k, hk, hc⟩ := hSem
              exact False.elim (typeCompat_sPi_USetoid_false hResp hc) }
  let heP := nv_env_proj_meta budC
  let Fr0 : NvFrame := ⟨AllocMap.empty, 1#64, emp⟩
  obtain ⟨m1, hm1⟩ := nv_m1_exists
  have hH1 : nvH1 = nvH0 ∨ nvH1 = nvH1 := Or.inr rfl
  have hdConst1 : LiveExprIn nvH1 nvConstP (.const nvConstNm []) := nv_liveExprIn_intro hH1
  have hdPi1 : LiveExprIn nvH1 nvPiP nvPiE := nv_liveExprIn_pi_intro hH1
  refine ⟨NvFrame, budSubC, budC, nvEnv, nvH1, Fr0, m1, nvInvH, nvGammaExt, hl, hwfC, hmI, heP,
    tcLowerDeepInferCastB_of_lower hl hmI heP, hm1, ⟨nvObjTemp, nvH1_temp, rfl⟩, hdConst1, hdPi1,
    rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact hl.ctorGet_ok nvH1 Fr0 .empty [] 0 nvConstP (.const nvConstNm []) 0#32 m1 _ hm1 hdConst1
      (Or.inl rfl) fun v _ _ _ _ hnm _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have hdn := hnm rfl nvConstNm [] rfl
        have hvEq : v = nvNameP := by
          rcases nv_liveNameIn_inv hH1 hdn with ⟨_, h0⟩ | ⟨h1, _⟩
          · cases h0
          · exact h1
        ⟨hvEq, hdn⟩
  · exact hl.ctorGet_ok nvH1 Fr0 .empty [] 0 nvConstP (.const nvConstNm []) 1#32 m1 _ hm1 hdConst1
      (Or.inr rfl) fun v _ _ _ _ _ hls _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        have hdl := hls rfl nvConstNm [] rfl
        ⟨(nv_liveLevelsIn_inv hH1 hdl).1, hdl⟩
  · exact hl.tag_ok nvH1 Fr0 .empty [] 0 nvPiP nvPiE m1 _ hm1 hdPi1
      fun t _ _ _ _ _ _ _ h7 _ => h7 .anonymous (.sort .zero) (.sort .zero) .default rfl
  · exact hl.ctorGet_ok nvH1 Fr0 .empty [] 0 nvPiP nvPiE 1#32 m1 _ hm1 hdPi1
      (Or.inr (Or.inl rfl)) fun v _ _ _ _ _ _ _ _ _ _ hdom _ _ _ _ _ _ _ _ =>
        have hdd := hdom rfl .anonymous (.sort .zero) (.sort .zero) .default rfl
        have hvEq : v = nvSort0P := by
          rcases nv_liveExprIn_inv hH1 hdd with ⟨_, h1⟩ | ⟨h2, _⟩ | ⟨_, h3⟩
          · cases h1
          · exact h2
          · cases h3
        ⟨hvEq, hdd⟩
  · simp only [nvGammaExt, t1, ↓reduceDIte]; rw [ite_eq_left (Or.inr (by decide))]; exact hm1
  · obtain ⟨hget1, hm0⟩ := nv_temp_meta_get_set (H' := nvH0) (Or.inl rfl)
      nv_tempMem_eq1 nv_tempMem_eq0 hm1
    have hDecEq : ∀ Q E, nvGammaExt "lk_dec" t2 [i32] (0x2000#64, 0x3300#64, ()) m1 Q E =
        Q (0#32, ()) (m1.insert nvTempMeta 0) := fun _ _ => by
      simp only [nvGammaExt, t2, nvTempP, hget1, and_self, ↓reduceDIte, ↓reduceIte]
    rw [hDecEq]
    let m0 := m1.insert nvTempMeta 0
    rw [nvH1_erase_temp]
    refine ⟨nvH0_temp, hm0, ?_, ?_, ?_⟩
    · simp only [nvGammaExt, t1, ↓reduceDIte]; exact ⟨trivial, by decide, rfl⟩
    · simp only [nvGammaExt, t1, ↓reduceDIte]
      exact ⟨by decide, by decide, by decide⟩
    · have h0 : nvInvH nvH0 ⟨AllocMap.empty, 1#64, emp⟩ .empty [] 0 m0 := hm0
      obtain ⟨hget0, hma⟩ := nv_alloc_fresh_step h0
      have hAlloc1 : ∀ Q E, nvGammaExt "lk_tc_u64_vec_alloc" t3 t1
          (0x2000#64, 0#64, 1#64, ()) m0 Q E = Q (nvVec1, ()) (m0.insert nvVecMeta 1) :=
        fun _ _ => by simp only [nvGammaExt, t3, t1, hget0, and_self, ↓reduceDIte, ↓reduceIte]
      rw [hAlloc1]
      let ma := m0.insert nvVecMeta 1
      have hmaVec : nvInvH nvH0
          (hl.frUpd Fr0 (allocMapAdd (hl.extOf Fr0) nvVec1 1#64 16) (hl.headOf Fr0)
            (u64VecMem nvVec1 0#64 1#64 16 [])) .empty [] 0 ma := by
        refine sep_mono_r (fun _ hRF => sep_mono (fun _ hR => ?_) hRF) hma
        simp only [u64VecMem, show (1#64 : BitVec 64) ≠ 0#64 by decide, ↓reduceIte]
        exact ⟨by decide, by decide, rfl, by decide, by decide, by decide, by decide, by decide,
          by decide, by simpa [array64_nil, emp_sep] using hR⟩
      refine ⟨rfl, by decide, hmaVec, ?_⟩
      have hmaS : (nvInvHCore nvH0 (allocMapAdd AllocMap.empty nvVec1 1#64 16) 1#64 .empty [] 0 ⋆
          u64VecMem nvVec1 0#64 1#64 16 []) ma := by
        have h := hmaVec; unfold nvInvH at h; dsimp only [hl, nv_lower_ext, Fr0] at h
        rwa [sep_emp] at h
      obtain ⟨old, R, hcell, hupd⟩ := u64VecMem_push_write (o := nvConstP) (by decide) hmaS
      obtain ⟨mW, mR, huW, hdW, hW, hR⟩ := sep_iff.mp hcell
      have hWrite : (cell64 (nvVec1 + 0#64 * 8#64) nvConstP ⋆ R)
          ((scalarToBytes i64 nvConstP).At (nvVec1 + 0#64 * 8#64) ∪ mR) := by
        refine sep_iff.mpr ⟨(scalarToBytes i64 nvConstP).At (nvVec1 + 0#64 * 8#64), mR, rfl, ?_,
          rfl, hR⟩
        rw [Std.ExtHashMap.eq_empty_iff_forall_not_mem]; intro a ha
        rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff] at ha
        have hmemOld : a ∈ mW := by
          have hmWEq : mW = (scalarToBytes i64 old).At (nvVec1 + 0#64 * 8#64) := hW.symm
          rw [hmWEq, mem_At_iff]; rw [mem_At_iff] at ha
          simpa [scalarToBytes_length] using ha.1
        exact (Std.ExtHashMap.eq_empty_iff_forall_not_mem.mp hdW a)
          (by rw [Std.ExtHashMap.inter_eq, Std.ExtHashMap.mem_inter_iff]; exact ⟨hmemOld, ha.2⟩)
      let mb := (scalarToBytes i64 nvConstP).At (nvVec1 + 0#64 * 8#64) ∪ mR
      have hmb : nvInvH nvH0
          (hl.frUpd Fr0 (allocMapAdd (hl.extOf Fr0) nvVec1 1#64 16) (hl.headOf Fr0)
            (u64VecMem nvVec1 1#64 1#64 16 [nvConstP])) .empty [] 0 mb := by
        have h := hupd mb hWrite
        unfold nvInvH; dsimp only [hl, nv_lower_ext, Fr0]; rwa [sep_emp]
      refine ⟨mb, hmb, ?_⟩
      obtain ⟨hget1b, hmc⟩ := nv_alloc_grow_step (by decide) hmb
      have hGrow : ∀ Q E, nvGammaExt "lk_tc_u64_vec_alloc" t3 t1
          (0x2000#64, nvVec1, 3#64, ()) mb Q E =
          Q (nvVec2, ()) ((nvCopyAt mb mb nvVec1 nvVec2 16).insert nvVecMeta 2) := fun _ _ => by
        simp only [nvGammaExt, t3, t1, hget1b, show nvVec1 ≠ 0#64 by decide, false_and,
          ↓reduceDIte, ↓reduceIte, and_self]
      rw [hGrow]
      let mc := (nvCopyAt mb mb nvVec1 nvVec2 16).insert nvVecMeta 2
      have hmcRead : ∃ R, (cell64 nvVec2 nvConstP ⋆ R) mc := by
        have hV : (u64VecMem nvVec2 1#64 3#64 32 [nvConstP] ⋆
            nvInvHCore nvH0 (allocMapAdd AllocMap.empty nvVec2 3#64 32) 1#64 .empty [] 0) mc := by
          have h := hmc; unfold nvInvH at h; dsimp only [Fr0] at h
          rw [sep_emp, sep_comm] at h; exact h
        obtain ⟨R, hR⟩ := u64VecMem_getElem_cell (i := 0#64) hV (by decide)
        exact ⟨R, by simpa using hR⟩
      refine ⟨rfl, by decide, hmc, hmcRead, ?_⟩
      have hmc' : nvInvH nvH0
          (hl.frUpd Fr0 (allocMapAdd (hl.extOf Fr0) nvVec2 3#64 32) (hl.headOf Fr0)
            (u64VecMem nvVec2 1#64 3#64 32 [nvConstP] ⋆ emp)) .empty [] 0 mc := by
        refine sep_mono_r (fun _ h => ?_) hmc; rwa [sep_emp]
      exact hl.u64VecFree_ok nvH0 Fr0 AllocMap.empty 1#64 emp .empty [] 0 nvVec2 1#64 3#64 32
        [nvConstP] mc _ (fun _ => rfl) hmc' fun md hmd => hl.invH_frUpd_id.mp hmd

end

/-! ## `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 freshOwnedH_existing_heap_obj_obstruction
#assert_std3 nv_tcLowerDeepInferCastB_concrete

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcInferCastBWpWitness
