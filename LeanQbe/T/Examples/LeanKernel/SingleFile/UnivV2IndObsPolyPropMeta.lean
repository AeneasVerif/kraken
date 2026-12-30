/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTdOk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsWireStages02
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 IndObs Polymorphic + `Prop` Closure — Shard 1a: Syntax-Directed Typing, `hTyEquiv`,
  Ceiling-Free Field Sorts, & Semantic Context Strengthening
  (`SingleFile/UnivV2IndObsPolyPropMeta`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option autoImplicit false`,
`<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`,
**ZERO new public/open `structure`/`inductive`/`class`/`abbrev .*Hyp`**):

1. **13-Rule → 7-Rule Syntax-Directed Typing Bridge (`v2IndSem_hasTypeB_to_hasTypeSynB`) &
   Unrestricted Polymorphic Telescope Level-Equivalence (`v2IndSem_tyEquiv_poly`):**
   - Proves `HasTypeB → ∃ T0, HasTypeSynB ∧ SpineTyEq` on any `CtxWfB Γ` from `S : GEnvIndState`
     + `DefEqsConstInvB` + `hvPos` (even at the `Sort 8` ceiling!).
   - Discharges `hTyEquiv` (`v2IndSem_tyEquiv_poly`) for **arbitrary `lps : List LkName`**,
     arbitrary `U'`, and arbitrary `v' : Nat → Nat` (even when `v' i = 0`!) by factoring through
     `HasTypeSynB.instL_equiv`!
2. **Ceiling-Free `Prop` + `Type u` Constructor Field-Sort Discharge
   (`v2IndSem_ctorFields_castB_to_wfb_polyProp`, `v2IndSem_fieldSorts_le8_polyProp`):**
   - Lifts `V2IndObsCtorFieldsWFCastB` → `∃ us', VLevel.ListEquiv us us' ∧ VCtorFieldsWFB` for
     BOTH `Prop` (`resLvl.IsZero`) AND `Type u` (`¬ resLvl.IsZero`) inductives without requiring
     `u.eval v + 1 ≤ 8` on `Prop` constructor fields (preserving `u` verbatim whenever
     `u.eval v + 1 ≤ 8`!).
3. **Unconditional Semantic Context Strengthening (`v2IndSem_ctx_strengthen_isDefEqB`) &
   Polymorphic `Prop`/Recursive `hDummyLvl` (`v2IndSem_dummyLvl_poly`):**
   - Strengthens ANY `HasTypeB` across ANY `CtxLift k n Γ Γ'` from `S : GEnvIndState` (even
     dropping uninhabited `Prop` / `Sort u` / `PSigma` binders in a single step!).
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
    throwError "SingleFile.UnivV2IndObsPolyPropMeta leaked arch imports: {arch.toList}"

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropMeta

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.ProofsTwoZone
open Core.ProofsCoreAlgLevel (lkListMemAt)
open Env.Spec Env.Decl Env.ProofsEnv Env.AddDeclProofs Env.InductiveCicBridge
open Env.DeclCicBridge
open FullWpL1Env2 (sfLocalCtxMem sfLctxInitSpec sfNameGenMem)
open FullWpL3Plain (sfCtxMem)
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open Kernel SimpleInductV2 Wp
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase
open UnivTcCicEnvWpBase (liveCtor_sep)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_malloc_buf)
open UnivMetaCicDepth UnivMetaCrNormEnc UnivMetaCrNormGlue UnivMetaCrNormSoundBase
open UnivMetaCrNormSound UnivMetaCrNormCastBase UnivMetaCrNormTop
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivGEnvIndBase UnivGEnvIndDecl
open UnivV2SimpleIndSoundBase UnivV2SimpleIndSoundTop
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open UnivV2SimpleIndSafeState UnivV2SimpleIndSafeSpecs UnivV2SimpleIndSafeBase
open UnivV2SimpleIndSafeChecksBase (v2_ctor_obj_cell64)
open UnivV2IndObsBase (v2ObsEnvConj V2IndObsEntryInv)
open UnivV2IndObsHeader (V2IndObsHeaderCallees v2Obs_call1_of_has v2Obs_call0_of_has
  v2Obs_call1_conj v2Obs_call0_conj)
open UnivV2IndObsStage3Base (V2IndObsCtorFieldsWFCastB v2Stage3CheckOkCastB)
open UnivV2IndObsWireBase (V2IndObsWireEntryInv V2IndObsWireSt0)
open UnivV2IndObsWireTcVer (v2ObsWireNgenInitKfSpec)
open UnivV2IndObsWireStages02 (v2ObsWire_header_walk_decl)
open UnivV2IndObsDischargeL1 (v2Obs_vLevelOfNat v2Obs_castB_sort_to_hasTypeB
  v2Obs_castB_sort_to_hasTypeB_ex)
open UnivV2IndObsStage13SemProps (v2Obs_vLevel_wf0_equiv_ofNat)
open UnivV2IndObsSemCloseTdOk (v2IndSem_fieldSorts_le8_of_nonZero)
open scoped LeanQbe.T.FC

/-! ## 1. 13-Rule → 7-Rule Syntax-Directed Typing & Polymorphic `hTyEquiv` -/

private theorem pp_tyEqGen_transfer_hasTypeSynB_iff {InBound : Nat → Prop} {bud : VBudget}
    {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {u : VLevel} {Γ : List VExpr}
    (hBu : InBound (u.eval v)) {X Y : VExpr}
    (hEq : TyEqGen InBound bud env U v u Γ X Y) :
    ∀ {e : VExpr},
      HasTypeSynB InBound bud env U v Γ e X ↔ HasTypeSynB InBound bud env U v Γ e Y := by
  induction hEq with
  | base hstep =>
    obtain ⟨l', _, heq', hd⟩ := hstep
    have hBl' : InBound (l'.eval v) := heq' v ▸ hBu
    exact fun {_} => ⟨fun h => .conv hBl' hd h, fun h => .conv hBl' hd.symm h⟩
  | symm _ ih => exact fun {_} => ih.symm
  | trans _ _ ih1 ih2 => exact fun {_} => ih1.trans ih2

private theorem pp_hasTypeSynB_spineSort {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {e TD : VExpr} {u : VLevel}
    (hD : HasTypeSynB InBound bud env U v Γ e TD)
    (hS : SpineTyEq InBound bud env U v Γ TD (.sort u)) :
    ∃ u1 : VLevel, u.Equiv u1 ∧
      (∀ (_ : u.WF U), u1.WF U) ∧
      (∀ (_ : InBound (u.eval v)), InBound (u1.eval v)) ∧
      HasTypeSynB InBound bud env U v Γ e (.sort u1) := by
  cases hS with
  | ofTy hBw ht =>
    exact ⟨u, VLevel.equiv_refl u, id, id,
      (pp_tyEqGen_transfer_hasTypeSynB_iff hBw ht).mp hD⟩
  | sort hw1 _ heq _ =>
    exact ⟨_, VLevel.equiv_symm heq, fun _ => hw1, fun hBu => heq v ▸ hBu, hD⟩

private theorem pp_const_hasTypeSynB {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    (hConst : DefEqsConstInvB bud env)
    {U : Nat} {v : Nat → Nat} {Γ : List VExpr} {c : VName} {ls : List VLevel} :
    ∀ {Γ0 e1 e2 A0}, IsDefEqB InBound bud env U v Γ0 e1 e2 A0 →
      (e1 = .const c ls → ∃ T0, HasTypeSynB InBound bud env U v Γ (.const c ls) T0) ∧
      (e2 = .const c ls → ∃ T0, HasTypeSynB InBound bud env U v Γ (.const c ls) T0) := by
  intro Γ0 e1 e2 A0 hd
  induction hd with
  | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
    exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
  | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 hw1 hw2 hleq hok =>
    refine ⟨fun heq => by
        injection heq with hcc hll; subst hcc; subst hll
        exact ⟨ci'.type.instL ls1, .const hc' hl1 hw1 hok⟩,
      fun heq => by
        injection heq with hcc hll; subst hcc; subst hll
        have hmeq := vLevel_listEquiv_map_eval hleq v
        exact ⟨ci'.type.instL ls2, .const hc' hl2 hw2 (hmeq ▸ hok)⟩⟩
  | defeq _ _ _ _ ihe => exact ihe
  | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
    refine ⟨(fun hc => nomatch hc), fun heq => ?_⟩
    cases b with
    | bvar j =>
      cases j with
      | zero =>
        simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at heq
        exact iha.1 heq
      | succ _ =>
        simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at heq
        cases heq
    | const _ _ => simp only [VExpr.inst] at heq; exact ihb.1 heq
    | sort _ | app _ _ | lam _ _ | forallE _ _ => cases heq
  | eta _ _ _ ihf _ => exact ⟨(fun hc => nomatch hc), ihf.1⟩
  | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
  | @extra _ df ls' hdf hlen hwf' hok =>
    have hMap : ∀ ls0 : List VLevel,
        (ls0.map (VLevel.inst ls')).map (VLevel.eval v) =
          ls0.map (VLevel.eval (fun i => (ls'.map (VLevel.eval v)).getD i 0)) := fun ls0 => by
      rw [List.map_map]
      exact List.map_congr_left fun l _ => vLevel_eval_inst_d v ls' l
    have hSide : ∀ (e : VExpr),
        (∀ c0 ls0, e = .const c0 ls0 →
          ∃ ci, env.constants c0 = some ci ∧ ls0.length = ci.uvars ∧
            bud.okConst c0 (ls0.map (VLevel.eval (fun i => (ls'.map (VLevel.eval v)).getD i 0)))) →
        e.instL ls' = .const c ls →
        ∃ T0, HasTypeSynB InBound bud env U v Γ (.const c ls) T0 := by
      intro e hC heq
      cases e with
      | const c0 ls0 =>
        simp only [VExpr.instL, VExpr.const.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        obtain ⟨ci, hci, hl0, hok0⟩ := hC c0 ls0 rfl
        have hwfL : ∀ l ∈ ls0.map (VLevel.inst ls'), l.WF U := fun l hm => by
          obtain ⟨_, _, rfl⟩ := List.mem_map.mp hm
          exact VLevel.inst_wf _ hwf'
        exact ⟨ci.type.instL (ls0.map (VLevel.inst ls')),
          .const hci (by simp [hl0]) hwfL (by rw [hMap]; exact hok0)⟩
      | bvar _ | sort _ | app _ _ | lam _ _ | forallE _ _ =>
        simp [VExpr.instL] at heq
    have hCAll := hConst df (ls'.map (VLevel.eval v)) hdf (by simp [hlen]) hok
    exact ⟨hSide df.lhs hCAll.1, hSide df.rhs hCAll.2⟩

private theorem pp_teleWFB_append {InBound : Nat → Prop} {bud : VBudget} {env : Spec.VEnv}
    {U : Nat} {v : Nat → Nat} :
    ∀ {Γ xs ys : List VExpr},
      VTelescopeWFB InBound bud env U v Γ xs →
      VTelescopeWFB InBound bud env U v (xs.reverse ++ Γ) ys →
      VTelescopeWFB InBound bud env U v Γ (xs ++ ys)
  | _, [], _, .nil, hy => hy
  | _, _ :: _, _, .cons hB hA hR, hy =>
    .cons hB hA (pp_teleWFB_append hR (by simpa [List.reverse_cons, List.append_assoc] using hy))

private theorem pp_teleWFB_to_foralls_hasTypeB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {U : Nat} {v : Nat → Nat} {resLvl : VLevel}
    (hResWf : resLvl.WF U) (hResB1 : InBound (resLvl.eval v + 1)) :
    ∀ {Γ tele : List VExpr},
      VTelescopeWFB InBound bud env U v Γ tele →
      ∃ u : VLevel, InBound (u.eval v) ∧
        HasTypeB InBound bud env U v Γ (VExpr.foralls tele (.sort resLvl)) (.sort u)
  | _, [], .nil =>
    ⟨.succ resLvl, hResB1, .sortDF hResWf hResWf (VLevel.equiv_refl _) hResB1⟩
  | _, _ :: _, .cons (u := uA) hBuA hA hR => by
    obtain ⟨uR, hBuR, hForall⟩ := pp_teleWFB_to_foralls_hasTypeB H hResWf hResB1 hR
    exact ⟨.imax uA uR, inBound_imax H hBuA hBuR, .forallEDF hBuA hBuR hA hForall⟩

private theorem pp_ctxLift_lookup_inv {k n : Nat} {Γ Γ' : List VExpr}
    (hl : CtxLift k n Γ Γ') :
    ∀ {i : Nat}, (if k ≤ i then i + n else i) < Γ'.length → ∃ A, VLookup Γ i A := by
  induction hl with
  | @zero n0 Γ0 Δ hlen =>
    intro i hi; subst hlen
    simp only [Nat.zero_le, ↓reduceIte, List.length_append] at hi
    have hlt : i < Γ0.length := by omega
    have go : ∀ (xs : List VExpr) (j : Nat), j < xs.length → ∃ A, VLookup xs j A := by
      intro xs; induction xs with
      | nil => intro _ hj; cases hj
      | cons x xs ih =>
        intro j hj; cases j with
        | zero => exact ⟨x.liftN 1 0, .zero⟩
        | succ j' =>
          obtain ⟨A, hA⟩ := ih j' (Nat.lt_of_succ_lt_succ hj)
          exact ⟨A.liftN 1 0, .succ hA⟩
    exact go Γ0 i hlt
  | @succ k0 n0 Γ0 Γ'0 A0 hl0 ih =>
    intro i hi
    cases i with
    | zero => exact ⟨_, .zero⟩
    | succ j =>
      simp only [List.length_cons] at hi
      have hj : (if k0 ≤ j then j + n0 else j) < Γ'0.length := by
        by_cases hle : k0 ≤ j
        · rw [ite_eq_left (Nat.succ_le_succ hle)] at hi
          rw [ite_eq_left hle]; omega
        · rw [ite_eq_right (fun h => hle (Nat.le_of_succ_le_succ h))] at hi
          rw [ite_eq_right hle]; omega
      obtain ⟨A, hA⟩ := ih hj
      exact ⟨A.liftN 1 0, .succ hA⟩

public section

/-- **13-Rule → 7-Rule Syntax-Directed Typing Bridge (`v2IndSem_hasTypeB_to_hasTypeSynB`):**
for ANY `S : GEnvIndState H bud env`, `DefEqsConstInvB bud env`, positive valuation `hvPos`,
and well-formed context `CtxWfB Γ`, every 13-rule typing derivation `HasTypeB Γ e T` refines to
a syntax-directed 7-rule derivation `HasTypeSynB Γ e T0` with `SpineTyEq Γ T0 T` (working even
at the `Sort 8` ceiling!). -/
theorem v2IndSem_hasTypeB_to_hasTypeSynB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv}
    (S : GEnvIndState H bud env) (hConst : DefEqsConstInvB bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ (e : VExpr) {Γ : List VExpr} {T : VExpr},
      CtxWfB InBound bud env U v Γ →
      HasTypeB InBound bud env U v Γ e T →
      ∃ T0, HasTypeSynB InBound bud env U v Γ e T0 ∧
        SpineTyEq InBound bud env U v Γ T0 T := by
  have hcl := S.closed
  obtain ⟨M, hM, _⟩ := S.to_gEnvModel_with_tag U v hvPos
  intro e; induction e with
  | bvar i =>
    intro Γ T hwf h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨A, hl, _⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM S.syn_inv h hS0.to_envRel).1.1 i rfl
    exact ⟨A, .bvar hl, isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf (.bvar hl) h⟩
  | sort l =>
    intro Γ T hwf h
    have hwl : l.WF U := (isDefEqB_levelWF hcl h).1
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    have hEq :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM S.syn_inv h hS0.to_envRel).1.2.1 l rfl
    have hGT := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h hS0.to_envRel).2.1
    have hBs : InBound (l.eval v + 1) := by
      cases T with
      | sort _ =>
        have hEv := gSort_inj_lvl H bud env U v hEq v
        simp only [VLevel.eval] at hEv
        rw [← hEv]; exact hGT.2
      | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ (.succ l) hEq)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hmem⟩ := hGT
        rw [hEq] at hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
        have hLvl : decLvlSet H (gLvl H (gSort H bud env U v (.succ l))) u := by
          rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        unfold gSort at hLvl; dsimp only at hLvl
        rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
        have hev : (VLevel.succ l).eval v + 1 = u.eval v := hLvl v
        exact H.inBound_down (by simp [VLevel.eval] at hev; omega) hBu
    have hS : HasTypeSynB InBound bud env U v Γ (.sort l) (.sort (.succ l)) := .sort hwl hBs
    exact ⟨.sort (.succ l), hS,
      isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf hS.to_hasTypeB h⟩
  | const c ls =>
    intro Γ T hwf h
    obtain ⟨T0, hSyn⟩ := (pp_const_hasTypeSynB hConst h).1 rfl
    exact ⟨T0, hSyn,
      isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf hSyn.to_hasTypeB h⟩
  | app f a ihf iha =>
    intro Γ T hwf h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨A', B', hf', ha', _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM S.syn_inv h hS0.to_envRel).1 f a rfl
    obtain ⟨Tf, hfSyn, hSf⟩ := ihf hwf hf'
    obtain ⟨Ta, haSyn, hSa⟩ := iha hwf ha'
    have hf0 := hfSyn.to_hasTypeB; have ha0 := haSyn.to_hasTypeB
    have hEvTf := hSf.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
    have hEvTa := hSa.gEval_eq H bud env U v hcl hvPos hM hS0.to_envRel
    have hGTf0 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf0 hS0.to_envRel).2.1
    have hSynf0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hf0 hS0).1
    have hSyna0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha0 hS0).1
    have hIdTf : vExprInstSub (idSub Γ.length) 0 Tf = Tf :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0)
    have hIdTa : vExprInstSub (idSub Γ.length) 0 Ta = Ta :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed ha0)
    obtain ⟨uA', _, hBuA', hAuA', _⟩ :=
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf' hS0.to_envRel).2.1
    have hIsA' := isGType_of_mem_gSortCar H bud env U v hBuA' hAuA'
    have hSyna' : decKSet H (gSyn H (gEval H bud env U v M ρ0 A')) Γ Ta := by
      have hs := gSpineSyn_of_isGType H bud env U v M (hEvTa.symm ▸ hIsA') hSyna0
      rwa [hIdTa, hEvTa] at hs
    obtain ⟨_, _, _, synA', _, _, _, _, hA'eq, _, _, hTyA', _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hAuA'
    by_cases hIsTf : IsGType H bud env U v (gEval H bud env U v M ρ0 Tf)
    · have hSynPi := gSpineSyn_of_isGType H bud env U v M hIsTf hSynf0
      rw [hIdTf, hEvTf] at hSynPi; simp only [gEval, gSyn_gPi] at hSynPi
      unfold gPiSyn at hSynPi; rw [decKSet_encKSet] at hSynPi
      obtain ⟨A0, B0, lPi, hA0syn, _, hLvlPi, hTfPi⟩ := hSynPi
      have hBlPi : InBound (lPi.eval v) := by
        rw [hEvTf] at hIsTf
        rcases hIsTf with ⟨_, hBuPi, hGtPi⟩ | ⟨uPi, _, _, hSortEq⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hPeq, _⟩ := hGtPi
          have hL : decLvlSet H (gLvl H (gEval H bud env U v M ρ0 (.forallE A' B'))) lPi := by
            simp only [gEval, gLvl_gPi]; exact hLvlPi
          rw [hPeq, gLvl_gType, decLvlSet_encLvlSet] at hL; exact hL v ▸ hBuPi
        · exact False.elim (gPi_ne_gSort H bud env U v _ _ uPi hSortEq)
      rw [hA'eq, gSyn_gType] at hA0syn hSyna'
      have hfPi : HasTypeSynB InBound bud env U v Γ f (.forallE A0 B0) :=
        (pp_tyEqGen_transfer_hasTypeSynB_iff hBlPi hTfPi).mp hfSyn
      have haA0 : HasTypeSynB InBound bud env U v Γ a A0 :=
        (pp_tyEqGen_transfer_hasTypeSynB_iff hBuA' (hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn)).mp haSyn
      have hApp : HasTypeSynB InBound bud env U v Γ (.app f a) (B0.inst a 0) := .app hfPi haA0
      exact ⟨B0.inst a 0, hApp,
        isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf hApp.to_hasTypeB h⟩
    · cases Tf with
      | forallE A0 B0 =>
        have hIdA0 : vExprInstSub (idSub Γ.length) 0 A0 = A0 :=
          instSub_idSub (k := 0) (by
            simpa using
              (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0).1)
        have hA0syn0 : decKSet H (gSyn H (gEval H bud env U v M ρ0 A0)) Γ A0 := by
          simpa only [hIdA0] using hSynf0.2.1
        have hGTEq := hSf.to_gTypeEq H bud env U v hcl hvPos hM hS0.to_envRel
        have hEqA0 : gEval H bud env U v M ρ0 A0 = gEval H bud env U v M ρ0 A' :=
          (hGTEq.2 hIsTf).1
        rw [hEqA0, hA'eq, gSyn_gType] at hA0syn0; rw [hA'eq, gSyn_gType] at hSyna'
        have haA0 : HasTypeSynB InBound bud env U v Γ a A0 :=
          (pp_tyEqGen_transfer_hasTypeSynB_iff hBuA'
            (hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn0)).mp haSyn
        have hApp : HasTypeSynB InBound bud env U v Γ (.app f a) (B0.inst a 0) := .app hfSyn haA0
        exact ⟨B0.inst a 0, hApp,
          isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf hApp.to_hasTypeB h⟩
      | sort _ => exact False.elim (hIsTf (isGType_gSort H bud env U v hGTf0.1 hGTf0.2))
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨_, _, hBu, hm⟩ := hGTf0
        exact False.elim (hIsTf (isGType_of_mem_gSortCar H bud env U v hBu hm))
  | lam D b ihD ihb =>
    intro Γ T hwf h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u, _, _, hBu, hD', hb', _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM S.syn_inv h hS0.to_envRel).2.2.1 D b rfl
    obtain ⟨TD, hDSyn, hSD⟩ := ihD hwf hD'
    obtain ⟨u1, _, _, hBu1, hD1⟩ := pp_hasTypeSynB_spineSort hDSyn hSD
    obtain ⟨B0, hbSyn, _⟩ := ihb (.cons hwf (hBu1 hBu) hD1.to_hasTypeB) hb'
    have hLam : HasTypeSynB InBound bud env U v Γ (.lam D b) (.forallE D B0) :=
      .lam (hBu1 hBu) hD1 hbSyn
    exact ⟨.forallE D B0, hLam,
      isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf hLam.to_hasTypeB h⟩
  | forallE D B ihD ihB =>
    intro Γ T hwf h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨u, w, _, _, hBu, hBw, hD', hB', _⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM S.syn_inv h hS0.to_envRel).1.2.2.2.2.2
        D B rfl
    obtain ⟨TD, hDSyn, hSD⟩ := ihD hwf hD'
    obtain ⟨u1, _, _, hBu1, hD1⟩ := pp_hasTypeSynB_spineSort hDSyn hSD
    obtain ⟨TB, hBSyn, hSB⟩ := ihB (.cons hwf (hBu1 hBu) hD1.to_hasTypeB) hB'
    obtain ⟨w1, _, _, hBw1, hB1⟩ := pp_hasTypeSynB_spineSort hBSyn hSB
    have hPi : HasTypeSynB InBound bud env U v Γ (.forallE D B) (.sort (.imax u1 w1)) :=
      .forallE (hBu1 hBu) (hBw1 hBw) hD1 hB1
    exact ⟨.sort (.imax u1 w1), hPi,
      isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf hPi.to_hasTypeB h⟩

/-- **Unrestricted Polymorphic Telescope Level-Equivalence (`v2IndSem_tyEquiv_poly`):**
discharges Stage-3 `hTyEquiv` for **ARBITRARY universe-polymorphic `lps : List LkName`** (both
`lps = []` and `lps ≠ []`!), arbitrary `U'`, and arbitrary `v' : Nat → Nat` (even when `v' i = 0`!)
directly from `S : GEnvIndState`, `DefEqsConstInvB`, `v2Stage1CheckOk`, `hPos`, and `hRes8`! -/
theorem v2IndSem_tyEquiv_poly {budSub : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {lkIt : LkInductiveType} {params indices : List VExpr}
    {resLvl : VLevel} {okInd : List Nat → Prop}
    (S : GEnvIndState boundedHierarchy8 budSub env) (hConst : DefEqsConstInvB budSub env)
    (h1 : v2Stage1CheckOk (fun k => k ≤ 8) budSub env lkenv lps lkIt params indices resLvl okInd)
    (hPos : ∀ us, us.length = lps.length → okInd us → ∀ i < lps.length, 1 ≤ us.getD i 0)
    (hRes8 : ∀ us, us.length = lps.length → okInd us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8) :
    ∀ {ls1 ls2 : List VLevel} {U' : Nat} {v' : Nat → Nat},
      ls1.length = lps.length → ls2.length = lps.length →
      (∀ l ∈ ls1, l.WF U') → (∀ l ∈ ls2, l.WF U') →
      VLevel.ListEquiv ls1 ls2 → okInd (ls1.map (VLevel.eval v')) →
      ∃ u : VLevel, u.eval v' ≤ 8 ∧
        IsDefEqB (fun k => k ≤ 8) budSub env U' v' []
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls1)
          ((VExpr.foralls (params ++ indices) (.sort resLvl)).instL ls2) (.sort u) := by
  intro ls1 ls2 U' v' hl1 _ hw1 hw2 heq hok
  let us := ls1.map (VLevel.eval v')
  have husL : us.length = lps.length := by simp [us, hl1]
  have hvPos0 : ∀ i < lps.length, 1 ≤ us.getD i 0 := hPos us husL hok
  obtain ⟨_, hP, hI⟩ := h1.2.2.2.2.2 us husL hok
  have hTele := pp_teleWFB_append hP (by simpa using hI)
  obtain ⟨u0, hBu0, hTy0⟩ :=
    pp_teleWFB_to_foralls_hasTypeB boundedHierarchy8 h1.2.1 (hRes8 us husL hok) hTele
  obtain ⟨T0, hSyn0, hSp0⟩ :=
    v2IndSem_hasTypeB_to_hasTypeSynB boundedHierarchy8 S hConst hvPos0 _ .nil hTy0
  obtain ⟨u1, _, _, hBu1, hSyn1⟩ := pp_hasTypeSynB_spineSort hSyn0 hSp0
  have hDef := hSyn1.instL_equiv hw1 hw2 heq
  exact ⟨u1.inst ls1, by rw [vLevel_eval_inst_d]; exact hBu1 hBu0,
    by simpa [VExpr.instL] using hDef⟩

/-! ## 2. Ceiling-Free `Prop` + `Type u` Constructor Field-Sort Discharge -/

/-- **Ceiling-Free `Prop` + `Type u` Field-Sort Discharge
(`v2IndSem_ctorFields_castB_to_wfb_polyProp`):**
lifts `V2IndObsCtorFieldsWFCastB` into 13-rule `VCtorFieldsWFB` for BOTH `Prop` (`resLvl.IsZero`)
AND `Type u` (`¬ resLvl.IsZero`) inductives with **ZERO `u.eval v + 1 ≤ 8` requirement** on
constructor fields! Every field sort with `u.eval v + 1 ≤ 8` is preserved verbatim; any `Sort 8`
field sort is replaced by a level-equivalent `u1` (`u.Equiv u1`) via
`v2Obs_castB_sort_to_hasTypeB_ex`. -/
theorem v2IndSem_ctorFields_castB_to_wfb_polyProp {InBound : Nat → Prop}
    (H : SemHierarchy InBound) {bud : VBudget} {decl : VInductDecl} {envInd : Spec.VEnv}
    {v : Nat → Nat} {M : VName → List VLevel → H.Val}
    (hcl : envInd.Closed) (hvPos : ∀ i < decl.uvars, 1 ≤ v i)
    (hM : GEnvModel H bud envInd decl.uvars v M) (hSyn : DefEqsSynInvB InBound bud envInd) :
    ∀ {fi : Nat} {Γ fs : List VExpr} {us : List VLevel},
      CtxWfCastB InBound bud envInd (fun _ _ _ _ _ _ => False) decl.uvars v Γ →
      V2IndObsCtorFieldsWFCastB InBound bud decl envInd (fun _ _ _ _ _ _ => False) v fi Γ fs us →
      ∃ us' : List VLevel,
        VLevel.ListEquiv us us' ∧
        ((∀ u ∈ us, InBound (u.eval v + 1)) → us' = us) ∧
        VCtorFieldsWFB InBound bud decl envInd v fi Γ fs us'
  | _, _, [], [], _, _ => ⟨[], .nil, fun _ => rfl, .nil⟩
  | _, _, [], _ :: _, _, h => False.elim h
  | _, _, _ :: _, [], _, h => False.elim h
  | _, _, _ :: _, u :: urest, hwf, ⟨h1, h2, h3, h4, h5, hRest⟩ => by
    obtain ⟨urest', hEqR, hKeepR, hWfbR⟩ :=
      v2IndSem_ctorFields_castB_to_wfb_polyProp H hcl hvPos hM hSyn (.cons hwf h3 h4) hRest
    by_cases hB1 : InBound (u.eval v + 1)
    · exact ⟨u :: urest', .cons (VLevel.equiv_refl u) hEqR,
        fun hAll => congrArg (u :: ·) (hKeepR fun x hx => hAll x (List.mem_cons_of_mem _ hx)),
        .cons h1 h2 h3 (v2Obs_castB_sort_to_hasTypeB H hcl hvPos hM hSyn hwf h1 hB1 h4) h5 hWfbR⟩
    · obtain ⟨u1, hwu1, heq1, hBu1, hA1⟩ :=
        v2Obs_castB_sort_to_hasTypeB_ex H hcl hvPos hM hSyn hwf h3 h4
      have h2' : u1.LE decl.level ∨ decl.level.IsZero :=
        h2.imp (fun hle ρ => by rw [← heq1 ρ]; exact hle ρ) id
      exact ⟨u1 :: urest', .cons heq1 hEqR,
        fun hAll => False.elim (hB1 (hAll u List.mem_cons_self)),
        .cons hwu1 h2' hBu1 hA1 h5 hWfbR⟩

/-- **Polymorphic + `Prop` Field-Sort Bound Summary (`v2IndSem_fieldSorts_le8_polyProp`):**
unconditionally extracts `u.eval v ≤ 8` on EVERY field sort of EVERY constructor (for BOTH `Prop`
`resLvl.IsZero` AND `Type u` `¬ resLvl.IsZero`), and `u.eval v + 1 ≤ 8` whenever `¬ resLvl.IsZero`
OR `c.fields = []` (e.g. `Nat`, `List.{u}`, `Option.{u}`, `Prod.{u, v}`, `False`, `True`,
`Eq.{u}`)! -/
theorem v2IndSem_fieldSorts_le8_polyProp {budSub : VBudget} {env : Spec.VEnv}
    {lkenv : LkEnv} {lps : List LkName} {lkIt : LkInductiveType}
    {params indices : List VExpr} {resLvl : VLevel} {vCtors : List VInductCtor}
    {okInd : List Nat → Prop} {isRecB isImpredB' isKB hasProjsB' hasLEB : Bool}
    (hRes8 : ∀ us, us.length = lps.length → okInd us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8)
    (h3 : v2Stage3CheckOkCastB (fun k => k ≤ 8) budSub env (fun _ _ _ _ _ _ => False) lkenv lps
      lkIt params indices resLvl vCtors okInd isRecB isImpredB' isKB hasProjsB' hasLEB) :
    ∀ us, us.length = lps.length → okInd us →
      let v := fun i => us.getD i 0
      (∀ c ∈ vCtors, ∀ u ∈ c.fieldSorts, u.eval v ≤ 8) ∧
      (∀ c ∈ vCtors, (¬ resLvl.IsZero ∨ c.fields = []) →
        ∀ u ∈ c.fieldSorts, u.eval v + 1 ≤ 8) := by
  have hMem8 : ∀ {bud : VBudget} {vd : VInductDecl} {envInd : Spec.VEnv} {v : Nat → Nat}
      {fi : Nat} {Γ fs : List VExpr} {ss : List VLevel},
      V2IndObsCtorFieldsWFCastB (fun k => k ≤ 8) bud vd envInd (fun _ _ _ _ _ _ => False) v
        fi Γ fs ss →
      (∀ u ∈ ss, u.eval v ≤ 8) ∧ (fs = [] → ss = []) := by
    intro bud vd envInd v fi Γ fs ss h
    induction fs generalizing fi Γ ss with
    | nil =>
      cases ss with
      | nil => exact ⟨(fun _ hu => nomatch hu), fun _ => rfl⟩
      | cons _ _ => exact False.elim h
    | cons _ _ ih =>
      cases ss with
      | nil => exact False.elim h
      | cons _ _ =>
        exact ⟨fun u hu => (List.mem_cons.mp hu).elim (fun e => e ▸ h.2.2.1)
          ((ih h.2.2.2.2.2).1 u), fun hn => by cases hn⟩
  intro us hlen hok
  refine ⟨fun c hc u hu => (hMem8 (h3.2.2.2.2.2.2.2.2.2.1 us hlen hok c hc).1).1 u hu,
    fun c hc hOr u hu => ?_⟩
  rcases hOr with hNz | hNil
  · exact v2IndSem_fieldSorts_le8_of_nonZero hRes8 h3 hNz us hlen hok c hc u hu
  · rw [(hMem8 (h3.2.2.2.2.2.2.2.2.2.1 us hlen hok c hc).1).2 hNil] at hu; cases hu

/-! ## 3. Unconditional Semantic Context Strengthening & Polymorphic `hDummyLvl` -/

/-- **Unconditional Semantic Context Strengthening from `GEnvIndState`
(`v2IndSem_ctx_strengthen_isDefEqB`):**
strengthens ANY `HasTypeB` across ANY `CtxLift k n Γ Γ'` (even dropping uninhabited `Prop` /
`Sort u` / `PSigma` binders from the bottom of `Γ` in a single step!). -/
theorem v2IndSem_ctx_strengthen_isDefEqB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} (S : GEnvIndState H bud env)
    {U : Nat} {v : Nat → Nat} (hvPos : ∀ i < U, 1 ≤ v i) :
    ∀ (e0 : VExpr) {k n : Nat} {Γ Γ' : List VExpr} {T : VExpr},
      CtxWfB InBound bud env U v Γ →
      CtxWfB InBound bud env U v Γ' →
      CtxLift k n Γ Γ' →
      HasTypeB InBound bud env U v Γ' (e0.liftN n k) T →
      ∃ T0, HasTypeB InBound bud env U v Γ e0 T0 := by
  have hcl := S.closed
  obtain ⟨M, hM, _⟩ := S.to_gEnvModel_with_tag U v hvPos
  intro e0; induction e0 with
  | bvar i =>
    intro k n Γ Γ' T _ _ hl h
    have hclE := (isDefEqB_closedN hcl h).1
    simp only [VExpr.liftN] at hclE
    have hlt : (if k ≤ i then i + n else i) < Γ'.length := by
      by_cases hk : k ≤ i <;> simp only [hk, ↓reduceIte] at hclE ⊢ <;> exact hclE
    obtain ⟨A, hlu⟩ := pp_ctxLift_lookup_inv hl hlt
    exact ⟨A, .bvar hlu⟩
  | sort l =>
    intro k n Γ Γ' T _ hwf' _ h
    simp only [VExpr.liftN] at h
    have hwl : l.WF U := (isDefEqB_levelWF hcl h).1
    obtain ⟨ρ', hS'⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf'
    have hEq :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM S.syn_inv h hS'.to_envRel).1.2.1 l rfl
    have hGT := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM h hS'.to_envRel).2.1
    have hBs : InBound (l.eval v + 1) := by
      cases T with
      | sort _ =>
        have hEv := gSort_inj_lvl H bud env U v hEq v
        simp only [VLevel.eval] at hEv
        rw [← hEv]; exact hGT.2
      | forallE _ _ => exact False.elim (gPi_ne_gSort H bud env U v _ _ (.succ l) hEq)
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨u, _, hBu, hmem⟩ := hGT
        rw [hEq] at hmem
        obtain ⟨_, _, _, _, _, _, _, _, hEqG, _⟩ := mem_gSortCar_isGTypeAt H bud env U v hmem
        have hLvl : decLvlSet H (gLvl H (gSort H bud env U v (.succ l))) u := by
          rw [hEqG, gLvl_gType, decLvlSet_encLvlSet]; exact VLevel.equiv_refl _
        unfold gSort at hLvl; dsimp only at hLvl
        rw [gLvl_gType, decLvlSet_encLvlSet] at hLvl
        have hev : (VLevel.succ l).eval v + 1 = u.eval v := hLvl v
        exact H.inBound_down (by simp [VLevel.eval] at hev; omega) hBu
    exact ⟨.sort (.succ l), .sortDF hwl hwl (VLevel.equiv_refl l) hBs⟩
  | const c ls =>
    intro k n Γ Γ' T _ _ _ h
    simp only [VExpr.liftN] at h
    have haux : ∀ {Γ0 e1 e2 A0}, IsDefEqB InBound bud env U v Γ0 e1 e2 A0 →
        (e1 = .const c ls → ∃ T0, HasTypeB InBound bud env U v Γ (.const c ls) T0) ∧
        (e2 = .const c ls → ∃ T0, HasTypeB InBound bud env U v Γ (.const c ls) T0) := by
      intro Γ0 e1 e2 A0 hd; induction hd with
      | bvar _ | sortDF _ _ _ _ | appDF _ _ _ _ | lamDF _ _ _ _ _ | forallEDF _ _ _ _ _ _ =>
        exact ⟨(fun hc => nomatch hc), (fun hc => nomatch hc)⟩
      | symm _ ih => exact ih.symm
      | trans _ _ ih1 ih2 => exact ⟨ih1.1, ih2.2⟩
      | @constDF _ c' ci' ls1 ls2 hc' hl1 hl2 hw1 hw2 hleq hok =>
        refine ⟨fun heq => by
            injection heq with hcc hll; subst hcc; subst hll
            exact ⟨ci'.type.instL ls1,
              .constDF hc' hl1 hl1 hw1 hw1 (VLevel.listEquiv_refl _) hok⟩,
          fun heq => by
            injection heq with hcc hll; subst hcc; subst hll
            have hmeq := vLevel_listEquiv_map_eval hleq v
            exact ⟨ci'.type.instL ls2,
              .constDF hc' hl2 hl2 hw2 hw2 (VLevel.listEquiv_refl _) (hmeq ▸ hok)⟩⟩
      | defeq _ _ _ _ ihe => exact ihe
      | @beta _ _ b a _ _ _ _ _ _ _ ihb iha =>
        refine ⟨(fun hc => nomatch hc), fun heq => ?_⟩
        cases b with
        | bvar j =>
          cases j with
          | zero =>
            simp only [VExpr.inst, Nat.lt_irrefl, ↓reduceIte, VExpr.liftN_zero] at heq
            exact iha.1 heq
          | succ _ =>
            simp only [VExpr.inst, Nat.not_lt_zero, ↓reduceIte, Nat.succ_ne_zero] at heq
            cases heq
        | const _ _ => simp only [VExpr.inst] at heq; exact ihb.1 heq
        | sort _ | app _ _ | lam _ _ | forallE _ _ => cases heq
      | eta _ _ _ ihf _ => exact ⟨(fun hc => nomatch hc), ihf.1⟩
      | proofIrrel _ _ _ _ ih1 ih2 => exact ⟨ih1.1, ih2.1⟩
      | @extra _ df ls' hdf hlen hwf' hok =>
        exact ⟨fun heq => ⟨df.type.instL ls', heq ▸ IsDefEqB.refl_l (.extra hdf hlen hwf' hok)⟩,
               fun heq => ⟨df.type.instL ls', heq ▸ IsDefEqB.refl_r (.extra hdf hlen hwf' hok)⟩⟩
    exact (haux h).1 rfl
  | app f a ihf iha =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨A', B', hf', ha', _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM S.syn_inv h hG').1
        (f.liftN n k) (a.liftN n k) rfl
    obtain ⟨Tf, hf0⟩ := ihf hwf hwf' hl hf'
    obtain ⟨Ta, ha0⟩ := iha hwf hwf' hl ha'
    have hSf := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf'
      (IsDefEqB.liftN hcl hl hf0) hf'
    have hSa := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf'
      (IsDefEqB.liftN hcl hl ha0) ha'
    have hEvTf : gEval H bud env U v M ρ0 Tf =
        gEval H bud env U v M (pre ++ mid ++ suf) (.forallE A' B') := by
      have h1 := hSf.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M Tf pre mid suf] at h1
      simpa only [← hρ0] using h1
    have hEvTa : gEval H bud env U v M ρ0 Ta = gEval H bud env U v M (pre ++ mid ++ suf) A' := by
      have h1 := hSa.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M Ta pre mid suf] at h1
      simpa only [← hρ0] using h1
    have hGTf0 := (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf0 hS0.to_envRel).2.1
    have hSynf0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hf0 hS0).1
    have hSyna0 := (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM ha0 hS0).1
    have hIdTf : vExprInstSub (idSub Γ.length) 0 Tf = Tf :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0)
    have hIdTa : vExprInstSub (idSub Γ.length) 0 Ta = Ta :=
      instSub_idSub (k := 0) (by
        simpa using isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed ha0)
    obtain ⟨uA', _, hBuA', hAuA', _⟩ :=
      (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hf' hG').2.1
    have hIsA' := isGType_of_mem_gSortCar H bud env U v hBuA' hAuA'
    have hSyna' : decKSet H (gSyn H (gEval H bud env U v M (pre ++ mid ++ suf) A')) Γ Ta := by
      have hs := gSpineSyn_of_isGType H bud env U v M (hEvTa.symm ▸ hIsA') hSyna0
      rwa [hIdTa, hEvTa] at hs
    obtain ⟨_, _, _, synA', _, _, _, _, hA'eq, _, _, hTyA', _⟩ :=
      mem_gSortCar_isGTypeAt H bud env U v hAuA'
    by_cases hIsTf : IsGType H bud env U v (gEval H bud env U v M ρ0 Tf)
    · have hSynPi := gSpineSyn_of_isGType H bud env U v M hIsTf hSynf0
      rw [hIdTf, hEvTf] at hSynPi; simp only [gEval, gSyn_gPi] at hSynPi
      unfold gPiSyn at hSynPi; rw [decKSet_encKSet] at hSynPi
      obtain ⟨A0, B0, lPi, hA0syn, _, hLvlPi, hTfPi⟩ := hSynPi
      have hBlPi : InBound (lPi.eval v) := by
        rw [hEvTf] at hIsTf
        rcases hIsTf with ⟨_, hBuPi, hGtPi⟩ | ⟨uPi, _, _, hSortEq⟩
        · obtain ⟨_, _, _, _, _, _, _, _, hPeq, _⟩ := hGtPi
          have hL : decLvlSet H (gLvl H (gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE A' B'))) lPi := by simp only [gEval, gLvl_gPi]; exact hLvlPi
          rw [hPeq, gLvl_gType, decLvlSet_encLvlSet] at hL; exact hL v ▸ hBuPi
        · exact False.elim (gPi_ne_gSort H bud env U v _ _ uPi hSortEq)
      rw [hA'eq, gSyn_gType] at hA0syn hSyna'
      exact ⟨B0.inst a 0, .appDF (hTfPi.transfer_isDefEqB hBlPi hf0)
        ((hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn).transfer_isDefEqB hBuA' ha0)⟩
    · cases Tf with
      | forallE A0 B0 =>
        have hIdA0 : vExprInstSub (idSub Γ.length) 0 A0 = A0 :=
          instSub_idSub (k := 0) (by
            simpa using
              (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hf0).1)
        have hA0syn0 : decKSet H (gSyn H (gEval H bud env U v M ρ0 A0)) Γ A0 := by
          simpa only [hIdA0] using hSynf0.2.1
        have hGTEq := hSf.to_gTypeEq H bud env U v hcl hvPos hM hG'
        simp only [VExpr.liftN] at hGTEq
        have hNotIs' : ¬ IsGType H bud env U v (gEval H bud env U v M (pre ++ mid ++ suf)
            (.forallE (A0.liftN n k) (B0.liftN n (k + 1)))) := by
          have h1 : gEval H bud env U v M (pre ++ mid ++ suf)
              (.forallE (A0.liftN n k) (B0.liftN n (k + 1))) =
              gEval H bud env U v M ρ0 (.forallE A0 B0) := by
            rw [← hmid, ← hpre, hρ0]
            exact gEval_liftN H bud env U v M (.forallE A0 B0) pre mid suf
          rwa [h1]
        have hEqA0 : gEval H bud env U v M ρ0 A0 =
            gEval H bud env U v M (pre ++ mid ++ suf) A' := by
          have h2 := (hGTEq.2 hNotIs').1
          rw [← hmid, ← hpre] at h2; rw [gEval_liftN H bud env U v M A0 pre mid suf] at h2
          simpa only [← hρ0] using h2
        rw [hEqA0, hA'eq, gSyn_gType] at hA0syn0; rw [hA'eq, gSyn_gType] at hSyna'
        exact ⟨B0.inst a 0, .appDF hf0
          ((hTyA'.2.2.2.1 Γ Ta A0 hSyna' hA0syn0).transfer_isDefEqB hBuA' ha0)⟩
      | sort _ => exact False.elim (hIsTf (isGType_gSort H bud env U v hGTf0.1 hGTf0.2))
      | bvar _ | const _ _ | app _ _ | lam _ _ =>
        obtain ⟨_, _, hBu, hm⟩ := hGTf0
        exact False.elim (hIsTf (isGType_of_mem_gSortCar H bud env U v hBu hm))
  | lam D b ihD ihb =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨u, _, hwu, hBu, hD', hb', _⟩ :=
      (isDefEqB_gTypeEq_inv H bud env U v hcl hvPos hM S.syn_inv h hG').2.2.1
        (D.liftN n k) (b.liftN n (k + 1)) rfl
    obtain ⟨TD, hD0⟩ := ihD hwf hwf' hl hD'
    have hSD := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf'
      (IsDefEqB.liftN hcl hl hD0) hD'
    have hEvTD : gEval H bud env U v M ρ0 TD = gSort H bud env U v u := by
      have h1 := hSD.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M TD pre mid suf] at h1
      simpa only [← hρ0, gEval] using h1
    have hSD0 : SpineTyEq InBound bud env U v Γ TD (.sort u) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hD0) trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hD0 hS0.to_envRel).2.1 ⟨hwu, hBu⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hD0 hS0).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hwu Γ)
        (hEvTD.symm ▸ isGType_gSort H bud env U v hwu hBu) hEvTD
    obtain ⟨u1, _, heq1, hD1⟩ := ((IsDefEqTopB.ofB hD0 hSD0).to_tyEqGen_sort hcl).hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    obtain ⟨B0, hb0⟩ := ihb (.cons hwf hBu1 hD1) (.cons hwf' hBu hD') (.succ hl) hb'
    exact ⟨.forallE D B0, .lamDF hBu1 hD1 hb0⟩
  | forallE D B ihD ihB =>
    intro k n Γ Γ' T hwf hwf' hl h
    simp only [VExpr.liftN] at h
    obtain ⟨ρ0, hS0⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf
    obtain ⟨pre, mid, suf, hpre, hmid, hρ0, hG'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM hl hwf' hS0.to_envRel
    obtain ⟨u, w, hwu, hww, hBu, hBw, hD', hB', _⟩ :=
      (isDefEqB_sem_type_inv H bud env U v hcl hvPos hM S.syn_inv h hG').1.2.2.2.2.2
        (D.liftN n k) (B.liftN n (k + 1)) rfl
    obtain ⟨TD, hD0⟩ := ihD hwf hwf' hl hD'
    have hSD := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf'
      (IsDefEqB.liftN hcl hl hD0) hD'
    have hEvTD : gEval H bud env U v M ρ0 TD = gSort H bud env U v u := by
      have h1 := hSD.gEval_eq H bud env U v hcl hvPos hM hG'
      rw [← hmid, ← hpre] at h1; rw [gEval_liftN H bud env U v M TD pre mid suf] at h1
      simpa only [← hρ0, gEval] using h1
    have hSD0 : SpineTyEq InBound bud env U v Γ TD (.sort u) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS0.to_envRel.ctxClosed hD0) trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hD0 hS0.to_envRel).2.1 ⟨hwu, hBu⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hD0 hS0).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hwu Γ)
        (hEvTD.symm ▸ isGType_gSort H bud env U v hwu hBu) hEvTD
    obtain ⟨u1, _, heq1, hD1⟩ := ((IsDefEqTopB.ofB hD0 hSD0).to_tyEqGen_sort hcl).hasType_l
    have hBu1 : InBound (u1.eval v) := heq1 v ▸ hBu
    have hwf1 : CtxWfB InBound bud env U v (D :: Γ) := .cons hwf hBu1 hD1
    have hwf1' : CtxWfB InBound bud env U v (D.liftN n k :: Γ') := .cons hwf' hBu hD'
    obtain ⟨TB, hB0⟩ := ihB hwf1 hwf1' (.succ hl) hB'
    obtain ⟨ρ1, hS1⟩ := gSubRel_id_of_ctxWfB H bud env U v hcl hvPos hM hwf1
    obtain ⟨pre1, mid1, suf1, hpre1, hmid1, hρ1, hG1'⟩ :=
      gEnvRel_ctxLift H bud env U v hcl hvPos hM (.succ hl) hwf1' hS1.to_envRel
    have hSB := isDefEqB_type_uniq_wf H bud env U v hcl hvPos hM S.syn_inv hwf1'
      (IsDefEqB.liftN hcl (.succ hl) hB0) hB'
    have hEvTB : gEval H bud env U v M ρ1 TB = gSort H bud env U v w := by
      have h1 := hSB.gEval_eq H bud env U v hcl hvPos hM hG1'
      rw [← hmid1, ← hpre1] at h1; rw [gEval_liftN H bud env U v M TB pre1 mid1 suf1] at h1
      simpa only [← hρ1, gEval] using h1
    have hSB0 : SpineTyEq InBound bud env U v (D :: Γ) TB (.sort w) :=
      spineTyEq_of_gEval_eq_id H bud env U v hcl hvPos
        (isDefEqB_closedN_type InBound bud env U v hcl hS1.to_envRel.ctxClosed hB0) trivial
        (gEval_sound_sem_isDefEqB H bud env U v hcl hvPos hM hB0 hS1.to_envRel).2.1 ⟨hww, hBw⟩
        (gEval_sound_rel_isDefEqB H bud env U v hcl hvPos hM hB0 hS1).1
        (by simp only [gSpineSyn, gEval, vExprInstSub]; unfold gSort; dsimp only
            rw [gSyn_gType, decKSet_encKSet]; exact gSortSyn_self InBound bud env U v hww (D :: Γ))
        (hEvTB.symm ▸ isGType_gSort H bud env U v hww hBw) hEvTB
    obtain ⟨w1, _, heqW1, hB1⟩ := ((IsDefEqTopB.ofB hB0 hSB0).to_tyEqGen_sort hcl).hasType_l
    exact ⟨.sort (.imax u1 w1), .forallEDF hBu1 (heqW1 v ▸ hBw) hD1 hB1⟩

/-- **Polymorphic `Prop` / Recursive / Monomorphic `hDummyLvl` Discharge
(`v2IndSem_dummyLvl_poly`):**
discharges `v2Obs_stage3Model_of_gEnvIndState`'s `hDummyLvl` obligation whenever `isRecB = true`
(e.g. `List.{u}`, `Nat`), `resLvl.IsZero` (e.g. `False`, `True`, `And`, `Eq.{u}`, `Exists.{u}`),
OR `lps = []` (monomorphic inductives) — with ZERO `lps = []` requirement on `Prop` or recursive
polymorphic inductives! (For non-recursive polymorphic `Type u` inductives like `Option.{u}` and
`Prod.{u, v}`, `UnivV2IndObsPolyPropStage3.v2IndSem_stage3_checkOk_polyProp` uses
`v2IndSem_nonRec_strengthen_polyProp` directly and needs NO `hDummyLvl` at all!) -/
theorem v2IndSem_dummyLvl_poly {budSub : VBudget} {env : Spec.VEnv}
    {lps : List LkName} {params indices : List VExpr} {resLvl : VLevel}
    {okInd : List Nat → Prop} {isRecB : Bool}
    (hResWf : resLvl.WF lps.length)
    (hRes8 : ∀ us, us.length = lps.length → okInd us →
      resLvl.eval (fun i => us.getD i 0) + 1 ≤ 8)
    (hCase : isRecB = true ∨ lps = [] ∨
      (resLvl.IsZero ∧
        ∀ us, us.length = lps.length → okInd us →
          VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
          VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0)
            params.reverse indices)) :
    isRecB = false →
      (∀ us, us.length = lps.length → okInd us →
        lps = [] ∨
        (VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0) [] params ∧
         VTelescopeWFB (fun k => k ≤ 7) budSub env lps.length (fun i => us.getD i 0)
           params.reverse indices)) ∧
      ∀ us, us.length = lps.length → okInd us →
        let v := fun i => us.getD i 0
        ∀ ls1 : List VLevel, ls1.length = lps.length → (∀ l ∈ ls1, l.WF lps.length) →
          okInd (ls1.map (VLevel.eval v)) →
          (resLvl.inst ls1).eval v = 0 ∨
          ((resLvl.inst ls1).eval v + 1 ≤ 8 ∧
           (resLvl.inst ls1).Equiv (v2Obs_vLevelOfNat ((resLvl.inst ls1).eval v))) := by
  intro hRecF
  rcases hCase with hRecT | hNil | ⟨hZ, hT7⟩
  · rw [hRecT] at hRecF; cases hRecF
  · subst hNil
    refine ⟨fun _ _ _ => Or.inl rfl, fun us hlen hok ls1 hls1 _ _ => ?_⟩
    have hLNil : ls1 = [] := List.eq_nil_of_length_eq_zero hls1; subst hLNil
    have hWfI : (resLvl.inst []).WF 0 := VLevel.inst_wf resLvl (fun _ h => nomatch h)
    have hEvEq : (resLvl.inst []).eval (fun i => us.getD i 0) =
        resLvl.eval (fun i => us.getD i 0) := by
      have h0 := v2Obs_vLevel_wf0_equiv_ofNat (v := fun i => us.getD i 0) hResWf
      rw [vLevel_eval_inst_d]
      have hEqV := h0
        (fun i => (([] : List VLevel).map (VLevel.eval (fun i => us.getD i 0))).getD i 0)
      have hOfNat : ∀ n ρ, (v2Obs_vLevelOfNat n).eval ρ = n := by
        intro n; induction n with
        | zero => intro _; rfl
        | succ k ih => intro ρ; simp [v2Obs_vLevelOfNat, VLevel.eval, ih]
      rw [hOfNat] at hEqV; exact hEqV
    exact Or.inr ⟨hEvEq ▸ hRes8 us hlen hok, v2Obs_vLevel_wf0_equiv_ofNat hWfI⟩
  · refine ⟨fun us hl hok => Or.inr (hT7 us hl hok), fun us _ _ ls1 _ _ _ => Or.inl ?_⟩
    rw [vLevel_eval_inst_d]; exact hZ _

end

/-! ## 4. Exact `nparams = np` Header Walk (`v2IndSem_header_walk_np_decl`) -/

private def pp_npHdrEnv (Γc : Env) (declV : LkDecl) : Env :=
  fun f as bs xs m Q X =>
    if h : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32] then
      let st : BitVec 64 := (h.2.1 ▸ xs).1
      (∀ lps np tys isU, declV = .inductDecl lps np tys isU →
        np ≤ 16 ∧ loadVal m i64 (st + 48#64) = some (BitVec.ofNat 64 np)) ∧
      Γc f as bs xs m Q X
    else Γc f as bs xs m Q X

private theorem pp_npHdrEnv_callees {Γc : Env} {declV : LkDecl}
    (hCal : V2IndObsHeaderCallees Γc) : V2IndObsHeaderCallees (pp_npHdrEnv Γc declV) := by
  obtain ⟨hM, hC, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := hCal
  have hN : ∀ {f : Sym} {as bs : List Ty} {S : Spec as bs}, f ≠ "lk_v2_ind_check_type" →
      Γc.Has f S → (pp_npHdrEnv Γc declV).Has f S := fun hne hH xs m Q X hS => by
    dsimp only [pp_npHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact hH xs m Q X hS
  refine ⟨?_, ?_, hN (by decide) h1, hN (by decide) h2, hN (by decide) h3, hN (by decide) h4,
    hN (by decide) h5, hN (by decide) h6, hN (by decide) h7, hN (by decide) h8,
    hN (by decide) h9, hN (by decide) h10, hN (by decide) h11, hN (by decide) h12,
    hN (by decide) h13, hN (by decide) h14, hN (by decide) h15⟩
  · intro f as bs xs m P Q X hPQ h; dsimp only [pp_npHdrEnv] at h ⊢
    by_cases hf : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left hf] at h ⊢; exact ⟨h.1, hM f as bs xs m P Q X hPQ h.2⟩
    · rw [dite_eq_right hf] at h ⊢; exact hM f as bs xs m P Q X hPQ h
  · intro f as bs xs m P Q X hP hQ; dsimp only [pp_npHdrEnv] at hP hQ ⊢
    by_cases hf : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left hf] at hP hQ ⊢; exact ⟨hP.1, hC hP.2 hQ.2⟩
    · rw [dite_eq_right hf] at hP hQ ⊢; exact hC hP hQ

private theorem pp_v2AdStage2_sub {G1 G2 : Env}
    (hG : ∀ f as bs xs m0 Q0 X0, f ≠ "lk_v2_ind_check_type" →
      G1 f as bs xs m0 Q0 X0 → G2 f as bs xs m0 Q0 X0)
    {st rt env outErr : BitVec 64} {Q : Post [i32]} {rc0 : BitVec 32} {m0 : Mem 64}
    (h : v2AdStage2 G1 st rt env outErr Q rc0 m0) :
    v2AdStage2 G2 st rt env outErr Q rc0 m0 := by
  have hC1 : ∀ {f as b xs m k}, f ≠ "lk_v2_ind_check_type" →
      v2Call1 G1 f as b xs k m → v2Call1 G2 f as b xs k m :=
    fun hne ⟨Q0, hQ0, hk0⟩ => ⟨Q0, hG _ _ _ _ _ _ _ hne hQ0, hk0⟩
  have hC0 : ∀ {f as xs m k}, f ≠ "lk_v2_ind_check_type" →
      v2Call0 G1 f as xs k m → v2Call0 G2 f as xs k m :=
    fun hne ⟨Q0, hQ0, hk0⟩ => ⟨Q0, hG _ _ _ _ _ _ _ hne hQ0, hk0⟩
  have hFin : ∀ rc m, v2AdFin G1 st rt env outErr Q rc m → v2AdFin G2 st rt env outErr Q rc m := by
    intro rc m h1; unfold v2AdFin at h1 ⊢; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at h1 ⊢
      exact v2Rd64_mono h1 fun _ _ h2 => v2Rd64_mono h2 fun _ _ ⟨Q0, hQ0, hk0⟩ =>
        ⟨Q0, hG _ _ _ _ _ _ _ (by decide) hQ0, fun r m' hq => hC0 (by decide) (hk0 r m' hq)⟩
    · rw [ite_eq_right h0] at h1 ⊢; exact hC0 (by decide) h1
  have hStep : ∀ {nm : Sym} {k1 k2 : BitVec 32 → Mem 64 → Prop} {rc m},
      nm ≠ "lk_v2_ind_check_type" → (∀ r m', k1 r m' → k2 r m') →
      (if rc = 0#32 then v2Call1 G1 nm [i64] i32 (st, ()) k1 m else k1 rc m) →
      (if rc = 0#32 then v2Call1 G2 nm [i64] i32 (st, ()) k2 m else k2 rc m) := by
    intro nm k1 k2 rc m hne hk h1; by_cases h0 : rc = 0#32
    · rw [ite_eq_left h0] at h1 ⊢; exact hC1 hne (v2Call1_mono h1 hk)
    · rw [ite_eq_right h0] at h1 ⊢; exact hk rc m h1
  exact hStep (by decide) (fun _ _ => hStep (by decide) (fun _ _ => hStep (by decide)
    (fun _ _ => hStep (by decide) (fun _ _ => hStep (by decide) hFin)))) h

private theorem pp_v2AdAddInd_mono {G1 G2 : Env} (hSub : v2EnvSub G1 G2)
    {xs m Q X} (h : v2AdAddInductiveSpec G1 xs m Q X) :
    v2AdAddInductiveSpec G2 xs m Q X := by
  have hC1 : ∀ {f as b xs' m' k1 k2}, (∀ r mx, k1 r mx → k2 r mx) →
      v2Call1 G1 f as b xs' k1 m' → v2Call1 G2 f as b xs' k2 m' :=
    fun hk ⟨Q0, hQ0, hk0⟩ => ⟨Q0, hSub _ _ _ _ _ _ _ hQ0, fun r mx hq => hk r.1 mx (hk0 r mx hq)⟩
  have hC0 : ∀ {f as xs' m' k1 k2}, (∀ mx, k1 mx → k2 mx) →
      v2Call0 G1 f as xs' k1 m' → v2Call0 G2 f as xs' k2 m' :=
    fun hk ⟨Q0, hQ0, hk0⟩ => ⟨Q0, hSub _ _ _ _ _ _ _ hQ0, fun _ mx hq => hk mx (hk0 () mx hq)⟩
  have hR64 : ∀ {a m' k1 k2}, (∀ v mx, k1 v mx → k2 v mx) →
      v2Rd64 a k1 m' → v2Rd64 a k2 m' := fun hk ⟨v, F, hm, h1⟩ => ⟨v, F, hm, hk v _ h1⟩
  have hW64 : ∀ {a v m' k1 k2}, (∀ mx, k1 mx → k2 mx) →
      v2Wr64 a v k1 m' → v2Wr64 a v k2 m' :=
    fun hk ⟨o, F, hm, h1⟩ => ⟨o, F, hm, fun mx h => hk mx (h1 mx h)⟩
  have hW32 : ∀ {a v m' k1 k2}, (∀ mx, k1 mx → k2 mx) →
      v2Wr32 a v k1 m' → v2Wr32 a v k2 m' :=
    fun hk ⟨o, F, hm, h1⟩ => ⟨o, F, hm, fun mx h => hk mx (h1 mx h)⟩
  have hIte : ∀ {P0 : Prop} [Decidable P0] {A B C : Prop},
      (B → C) → (if P0 then A else B) → (if P0 then A else C) := by
    intro P0 _ A B C hBC h0; by_cases hp : P0
    · rw [ite_eq_left hp] at h0 ⊢; exact h0
    · rw [ite_eq_right hp] at h0 ⊢; exact hBC h0
  rcases xs with ⟨tcCtx, rt, pool, env, decl, outErr, ⟨⟩⟩
  unfold v2AdAddInductiveSpec at h ⊢; dsimp only at h ⊢
  refine hIte (fun h => ?_) h; refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h
  refine hC1 (fun _ _ h => hC1 (fun _ _ h => hC1 (fun _ _ h => hIte (fun h => ?_) h) h) h) h
  refine hR64 (fun _ _ h => hIte (fun h => ?_) h) h
  refine hC1 (fun _ _ h => hIte (fun h => ?_) h) h
  unfold v2AdInitFields at h ⊢
  refine hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hR64 (fun _ _ h => hW64 (fun _ h =>
    hR64 (fun _ _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hC1 (fun _ _ h => hW64 (fun _ h => hC1 (fun _ _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h =>
    hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => hW32 (fun _ h => ?_) h) h) h) h) h) h)
    h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h
  unfold v2AdInitTail at h ⊢
  refine hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hR64 (fun _ _ h => hW64 (fun _ h =>
    hW64 (fun _ h => hW64 (fun _ h => hW64 (fun _ h => hW32 (fun _ h => hW32 (fun _ h =>
    hC0 (fun _ h => hC1 (fun _ _ h => ?_) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h) h
  split
  · rename_i hc; rw [ite_eq_left hc] at h; exact hC0 (fun _ => hC0 fun _ h => h) h
  · rename_i hc; rw [ite_eq_right hc] at h; unfold v2AdPipeline at h ⊢
    exact hC1 (fun _ _ => pp_v2AdStage2_sub fun _ _ _ _ _ _ _ _ => hSub _ _ _ _ _ _ _) h

private theorem pp_reg_dom {a : BitVec 64} {n : Nat} {mA : Mem 64} (hn : n ≤ 8)
    (hR : region a n mA) : ∀ p, p ∈ mA ↔ ∃ i < n, p = a + BitVec.ofNat 64 i := by
  obtain ⟨bs, hlen, hmA⟩ := hR; intro p
  rw [hmA, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; omega)]
  simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, hlen]
  constructor
  · rintro ⟨_, hlt, _⟩
    exact ⟨(p - a).toNat, hlt, BitVec.eq_of_toNat_eq (by
      simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)⟩
  · rintro ⟨i, hi, rfl⟩
    have hsub : (a + BitVec.ofNat 64 i - a).toNat = i := by
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    exact ⟨bs[i]'(by omega), by rw [hsub]; exact hi, by simp [hsub]⟩

private theorem pp_wr_keep {t : Ty} {a : BitVec 64} {v : Val t} {m mKeep : Mem 64}
    {k1 k2 : Mem 64 → Prop} (hSmall : t.bytes ≤ 8)
    (hToReg : ∀ (x : Val t) (mx : Mem 64), cell (t := t) a x mx → region a t.bytes mx)
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (h1 : ∃ old F, (cell (t := t) a old ⋆ F) m ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k1 m')
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ mA', cell (t := t) a v mA' →
        ∀ (p : BitVec 64) (b : UInt8), mA'[p]? = some b → m'[p]? = some b) →
      k1 m' → k2 m') :
    ∃ old F, (cell (t := t) a old ⋆ F) m ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k2 m' := by
  obtain ⟨old, F, hm, hk1⟩ := h1; obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  have hDomA := pp_reg_dom hSmall (hToReg old mA hmA)
  refine ⟨old, Eq mF, sep_iff.mpr ⟨mA, mF, hu, hd, hmA, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mA', _, hu', hd', hmA', rfl⟩ := sep_iff.mp hm'
  have hDomA' := pp_reg_dom hSmall (hToReg v mA' hmA')
  refine hK m' (fun p => by
    rw [← hu', ← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDomA', hDomA]) (fun p b hp => ?_)
    (fun mA2 hmA2 p b hp => by
      have hEq : mA' = mA2 := hmA'.symm.trans hmA2
      have hpA : p ∈ mA' := by rw [hEq, ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      have hnf : p ∉ mF := fun hpf => by
        have hi : p ∈ mA'.inter mF := ExtHashMap.mem_inter_iff.mpr ⟨hpA, hpf⟩
        rw [hd'] at hi; exact absurd hi (by simp)
      rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hnf, Option.none_or, hEq, hp])
    (hk1 m' (sep_iff.mpr ⟨mA', mF, hu', hd', hmA', hmF⟩))
  have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
  have hNotA : p ∉ mA := fun hpa => let ⟨i, hi, heq⟩ := (hDomA p).mp hpa; hDisj p hpm i hi heq
  have hNotA' : p ∉ mA' := fun hpa => let ⟨i, hi, heq⟩ := (hDomA' p).mp hpa; hDisj p hpm i hi heq
  have hmp := hSub p b hp
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
    ExtHashMap.getElem?_eq_none hNotA, Option.or_none] at hmp
  rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union,
    ExtHashMap.getElem?_eq_none hNotA', Option.or_none]; exact hmp

private theorem pp_wr64_keep_np {a v : BitVec 64} {m mKeep : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hSub : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hDisj : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (h1 : v2Wr64 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), ((Int.toBytes 8 v.toInt).At a)[p]? = some b →
        m'[p]? = some b) →
      k1 m' → k2 m') :
    v2Wr64 a v k2 m := by
  obtain ⟨old, F, hm, hk1⟩ := h1; obtain ⟨mA, mF, hu, hd, hmA, hmF⟩ := sep_iff.mp hm
  have hDomA := pp_reg_dom (by decide) (cell_to_region (b := 8) hmA)
  refine ⟨old, Eq mF, sep_iff.mpr ⟨mA, mF, hu, hd, hmA, rfl⟩, fun m' hm' => ?_⟩
  obtain ⟨mA', _, hu', hd', hmA', rfl⟩ := sep_iff.mp hm'
  have hmA'Eq : mA' = (Int.toBytes 8 v.toInt).At a := hmA'.symm
  have hDomA' := pp_reg_dom (by decide) (cell_to_region (b := 8) hmA')
  refine hK m' (fun p => by
    rw [← hu', ← hu, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
      ExtHashMap.union_eq, ExtHashMap.mem_union_iff, hDomA', hDomA]) (fun p b hp => ?_)
    (fun p b hp => by
      have hpA : p ∈ mA' := by rw [hmA'Eq, ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      have hnf : p ∉ mF := fun hpf => by
        have hi : p ∈ mA'.inter mF := ExtHashMap.mem_inter_iff.mpr ⟨hpA, hpf⟩
        rw [hd'] at hi; exact absurd hi (by simp)
      rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union,
        ExtHashMap.getElem?_eq_none hnf, Option.none_or, hmA'Eq, hp])
    (hk1 m' (sep_iff.mpr ⟨mA', mF, hu', hd', hmA', hmF⟩))
  have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
  have hNotA : p ∉ mA := fun hpa => let ⟨i, hi, heq⟩ := (hDomA p).mp hpa; hDisj p hpm i hi heq
  have hNotA' : p ∉ mA' := fun hpa => let ⟨i, hi, heq⟩ := (hDomA' p).mp hpa; hDisj p hpm i hi heq
  have hmp := hSub p b hp
  rw [← hu, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
    ExtHashMap.getElem?_eq_none hNotA, Option.or_none] at hmp
  rw [← hu', ExtHashMap.union_eq, ExtHashMap.getElem?_union,
    ExtHashMap.getElem?_eq_none hNotA', Option.or_none]; exact hmp

private theorem pp_wr_k2 {t : Ty} {a : BitVec 64} {v : Val t} {m m16 mKeep mNP : Mem 64}
    {k1 k2 : Mem 64 → Prop} (hSm : t.bytes ≤ 8)
    (hReg : ∀ (x : Val t) (my : Mem 64), cell (t := t) a x my → region a t.bytes my)
    (hNotK : ∀ p, p ∈ mNP → p ∉ mKeep) (hD : ∀ p, p ∈ m ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hN : ∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m[p]? = some b)
    (hDK : ∀ p, p ∈ mKeep → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (hDN : ∀ p, p ∈ mNP → ∀ i < t.bytes, p ≠ a + BitVec.ofNat 64 i)
    (h0 : ∃ old F, (cell (t := t) a old ⋆ F) m ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k1 m')
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    ∃ old F, (cell (t := t) a old ⋆ F) m ∧ ∀ m', (cell (t := t) a v ⋆ F) m' → k2 m' := by
  have hU : ∀ (p : BitVec 64) (b : UInt8), (mKeep.union mNP)[p]? = some b → m[p]? = some b := by
    intro p b hp; rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hp
    cases hb : mNP[p]? with
    | some b0 => rw [hb, Option.some_or] at hp; cases hp; exact hN p b hb
    | none => rw [hb, Option.none_or] at hp; exact hS p b hp
  refine pp_wr_keep (t := t) (mKeep := mKeep.union mNP) hSm hReg hU
    (fun p hp i hi => by
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp
      exact hp.elim (fun h => hDK p h i hi) (fun h => hDN p h i hi)) h0 fun m' hDm hU' _ hk =>
    hK m' (fun p => (hDm p).trans (hD p)) (fun p b hp => hU' p b (by
      have hpm : p ∈ mKeep := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hnn : mNP[p]? = none := ExtHashMap.getElem?_eq_none fun h => hNotK p h hpm
      rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hnn, Option.none_or, hp]))
      (fun p b hp => hU' p b (by
        rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hp, Option.some_or])) hk

private theorem pp_wr64_k2 {a v : BitVec 64} {m m16 mKeep mNP : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hNotK : ∀ p, p ∈ mNP → p ∉ mKeep) (hD : ∀ p, p ∈ m ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hN : ∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m[p]? = some b)
    (hDK : ∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i)
    (hDN : ∀ p, p ∈ mNP → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i) (h0 : v2Wr64 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    v2Wr64 a v k2 m :=
  pp_wr_k2 (t := i64) (by decide) (fun _ _ hx => cell_to_region (b := 8) hx)
    hNotK hD hS hN hDK hDN h0 hK

private theorem pp_wr32_k2 {a : BitVec 64} {v : BitVec 32} {m m16 mKeep mNP : Mem 64}
    {k1 k2 : Mem 64 → Prop} (hNotK : ∀ p, p ∈ mNP → p ∉ mKeep) (hD : ∀ p, p ∈ m ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m[p]? = some b)
    (hN : ∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m[p]? = some b)
    (hDK : ∀ p, p ∈ mKeep → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i)
    (hDN : ∀ p, p ∈ mNP → ∀ i < 4, p ≠ a + BitVec.ofNat 64 i) (h0 : v2Wr32 a v k1 m)
    (hK : ∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m'[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m'[p]? = some b) → k1 m' → k2 m') :
    v2Wr32 a v k2 m :=
  pp_wr_k2 (t := i32) (by decide) (fun _ _ hx => cell_to_region (b := 4) hx)
    hNotK hD hS hN hDK hDN h0 hK

private theorem pp_sep_of_subMem {P : Mem 64 → Prop} {mP m : Mem 64}
    (hP : P mP) (hSub : ∀ (p : BitVec 64) (b : UInt8), mP[p]? = some b → m[p]? = some b) :
    (P ⋆ (fun _ => True)) m := by
  let mR : Mem 64 := m.filter (fun p _ => !(p ∈ mP))
  refine sep_iff.mpr ⟨mP, mR, ?_, ?_, hP, trivial⟩
  · apply ExtHashMap.ext_getElem?; intro p; rw [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
    cases hp : mP[p]? with
    | some b =>
      have hmemP : p ∈ mP := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
      have hmrNone : mR[p]? = none := ExtHashMap.getElem?_eq_none fun hr => by
        dsimp only [mR] at hr; rw [ExtHashMap.mem_filter] at hr; simp [hmemP] at hr
      rw [hmrNone, Option.none_or, hSub p b hp]
    | none =>
      have hnm : p ∉ mP := by rw [ExtHashMap.mem_iff_isSome_getElem?, hp]; simp
      rw [Option.or_none]
      by_cases hmem : p ∈ m
      · have hmemR : p ∈ mR := by
          dsimp only [mR]; rw [ExtHashMap.mem_filter]; exact ⟨hmem, by simp [hnm]⟩
        rw [ExtHashMap.getElem?_eq_some_getElem hmemR, ExtHashMap.getElem?_eq_some_getElem hmem]
        dsimp only [mR]; rw [ExtHashMap.getElem_filter]
      · have hnmR : p ∉ mR := fun hr => hmem (ExtHashMap.mem_filter.mp hr).1
        rw [ExtHashMap.getElem?_eq_none hnmR, ExtHashMap.getElem?_eq_none hmem]
  · simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
      ExtHashMap.mem_inter_iff]
    intro p ⟨hp1, hp2⟩; dsimp only [mR] at hp2; rw [ExtHashMap.mem_filter] at hp2; simp [hp1] at hp2

private theorem pp_listRealizes_len_memAt {α : Type} {rt : BitVec 64} {H : LkHeapMap}
    {m : Mem 64} {P : α → BitVec 64 → Prop} (hinv : LkLiveHeapInv rt H m) :
    ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      xs.length < 2 ^ 64 ∧ lkListMemAt (fun _ _ => True) m xs p := by
  have hAt : ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      lkListMemAt (fun _ _ => True) m xs p := by
    intro xs; induction xs with
    | nil => intro p h; exact h
    | cons _ _ ih =>
      intro p ⟨hp, tp, hc, _, hrest⟩
      obtain ⟨hdr, R, htag, _, _, hm⟩ := liveCtor_sep hinv hc
      refine ⟨hc.2.1, hdr, hp, tp, bytes (p + 24#64) [] ⋆ R,
        BitVec.eq_of_toNat_eq (by simpa using htag), ?_, trivial, ih hrest⟩
      simp only [array64, List.length_cons, List.length_nil] at hm
      have h24 : BitVec.ofNat 64 (8 + (0 + 1 + 1) * 8) = 24#64 := by decide
      rw [h24, show (8 : BitVec 64) = 8#64 from rfl] at hm
      have hm1 : (LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) hp ⋆
          cell64 (p + 8#64 + 8#64) tp ⋆ (bytes (p + 24#64) [] ⋆ R)) m := by fperm hm
      rw [BitVec.add_assoc] at hm1; exact hm1
  have hDet : ∀ {xs1 xs2 : List α} {p : BitVec 64},
      LkListRealizes H LkPersistMap.empty P xs1 p →
      LkListRealizes H LkPersistMap.empty P xs2 p → xs1.length = xs2.length := by
    intro xs1; induction xs1 with
    | nil => intro xs2 p h1 h2; subst h1; cases xs2 with
      | nil => rfl | cons _ _ => rcases h2 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
    | cons _ _ ih => intro xs2 p h1 h2; cases xs2 with
      | nil => subst h2; rcases h1 with ⟨_, _, hc, _, _⟩; exact absurd hc.2.1 (by decide)
      | cons _ _ =>
        rcases h1 with ⟨_, tp1, hc1, _, ht1⟩; rcases h2 with ⟨_, tp2, hc2, _, ht2⟩
        rcases hc1.2.2 with ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩
        · rcases hc2.2.2 with ⟨o2, ho2, _, _, hp2⟩ | ⟨_, hp2, _⟩
          · rw [ho1] at ho2; cases ho2; rw [hp1] at hp2; cases hp2
            simp only [List.length_cons, ih ht1 ht2]
          · simp [LkPersistMap.empty] at hp2
        · simp [LkPersistMap.empty] at hp1
  have hPtrs : ∀ {xs : List α} {p : BitVec 64}, LkListRealizes H LkPersistMap.empty P xs p →
      ∃ ps : List (BitVec 64), ps.length = xs.length ∧ ps.Nodup ∧
        ∀ q ∈ ps, q ≠ 0#64 ∧ ∃ ys : List α, ys.length ≤ xs.length ∧
          LkListRealizes H LkPersistMap.empty P ys q := by
    intro xs; induction xs with
    | nil => intro _ _; exact ⟨[], rfl, .nil, fun _ h => nomatch h⟩
    | cons x rest ih =>
      intro p ⟨hp, tp, hc, hx, hrest⟩
      obtain ⟨ps, hlen, hnd, hall⟩ := ih hrest
      have hnp : p ∉ ps := fun hm => by
        obtain ⟨_, ys, hyl, hys⟩ := hall p hm
        have heq := hDet (xs1 := x :: rest) (xs2 := ys) ⟨hp, tp, hc, hx, hrest⟩ hys
        simp only [List.length_cons] at heq; omega
      refine ⟨p :: ps, by simp [hlen], List.nodup_cons.mpr ⟨hnp, hnd⟩, fun q hq => ?_⟩
      rcases List.mem_cons.mp hq with rfl | hq'
      · exact ⟨hc.1, x :: rest, Nat.le_refl _, ⟨hp, tp, hc, hx, hrest⟩⟩
      · obtain ⟨hne, ys, hyl, hys⟩ := hall q hq'; exact ⟨hne, ys, Nat.le_succ_of_le hyl, hys⟩
  have hBnd : ∀ (n : Nat) (L : List Nat), L.Nodup → (∀ x ∈ L, x < n) → L.length ≤ n := by
    intro n; induction n with
    | zero => intro L _ hb; cases L with
      | nil => exact Nat.le_refl 0
      | cons x _ => exact absurd (hb x List.mem_cons_self) (Nat.not_lt_zero _)
    | succ n ih =>
      intro L hnd hb; by_cases hm : n ∈ L
      · have hNot : n ∉ L.erase n := by
          clear hb ih hm; induction L with
          | nil => simp
          | cons y ys ih' =>
            rw [List.nodup_cons] at hnd; by_cases hy : y == n
            · rw [eq_of_beq hy] at hnd ⊢; simp [List.erase_cons_head, hnd.1]
            · simp only [List.erase_cons_tail hy, List.mem_cons]
              rintro (rfl | h)
              · exact hy (beq_self_eq_true _)
              · exact ih' hnd.2 h
        have h1 := ih (L.erase n) (hnd.erase n) fun x hx =>
          by have := hb x (List.mem_of_mem_erase hx); have hne : x ≠ n := fun h => hNot (h ▸ hx)
             omega
        have h2 : (L.erase n).length + 1 = L.length := by
          rw [List.length_erase_of_mem hm]; have := List.length_pos_of_mem hm; omega
        omega
      · exact Nat.le_succ_of_le (ih L hnd fun x hx => by
          have := hb x hx; have hne : x ≠ n := fun h => hm (h ▸ hx); omega)
  intro xs p h; refine ⟨?_, hAt h⟩
  obtain ⟨ps, hlen, hnd, hall⟩ := hPtrs h
  let L := ps.map (fun q => q.toNat - 1)
  have hndL : L.Nodup := by
    have hne0 : ∀ q ∈ ps, q ≠ 0#64 := fun q hq => (hall q hq).1
    clear hall hlen h; induction ps with
    | nil => exact .nil
    | cons a as ih =>
      rw [List.nodup_cons] at hnd
      refine List.nodup_cons.mpr ⟨fun hm => ?_,
        ih hnd.2 fun q hq => hne0 q (List.mem_cons_of_mem a hq)⟩
      rcases List.mem_map.mp hm with ⟨b, hb, hba⟩; dsimp only at hba
      have ha0 : a.toNat ≠ 0 := fun hz => hne0 a List.mem_cons_self (BitVec.eq_of_toNat_eq hz)
      have hb0 : b.toNat ≠ 0 := fun hz =>
        hne0 b (List.mem_cons_of_mem a hb) (BitVec.eq_of_toNat_eq hz)
      exact hnd.1 ((BitVec.eq_of_toNat_eq (by omega : b.toNat = a.toNat)) ▸ hb)
  have hL := hBnd (2 ^ 64 - 1) L hndL fun x hx => by
    rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
    have hq0 : q.toNat ≠ 0 := fun hz => (hall q hq).1 (BitVec.eq_of_toNat_eq hz)
    have := q.isLt; omega
  have hll : L.length = ps.length := List.length_map _; omega

private theorem pp_header_lift_np_tail {Γc : Env} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool}
    {tcCtx rt pool envRaw outErr stRaw hooks mrdP fuelP npPtr st : BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    {m16 m41 mKeep mRestK mRest0 : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hFr0 : LkExtFramed ext0 (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      ed0.mem (H0, ext0) envRaw ⋆ sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
    (hNpEq : npPtr >>> 1 = BitVec.ofNat 64 np) (hNpLe : np ≤ 16)
    (huK : mKeep.union mRestK = m16) (hdK : mKeep.inter mRestK = ∅)
    (hmKeep : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) mKeep)
    (hRestSub : ∀ p, p ∈ mRest0 → p ∈ mRestK) (hStRest : st ∈ mRestK)
    (hmRest0 : ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mRest0)
    (hD41 : ∀ p, p ∈ m41 ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m41[p]? = some b)
    (hN : ∀ (p : BitVec 64) (b : UInt8),
      ((Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64))[p]? = some b → m41[p]? = some b)
    (hNotK_NP : ∀ p, p ∈ (Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64) → p ∉ mKeep)
    (h41 : v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 168#64, pool, ()) (fun m42 =>
      v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ()) (fun ok m43 =>
        if ok = 0#32 then
          v2Call0 Γc "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ()) (fun m44 =>
          v2Call0 Γc "c0_mheap_free" [i64, i64] (rt, st, ())
            (v2AdRetErr outErr 15#32 Q) m44) m43
        else v2AdPipeline Γc st rt envRaw outErr Q m43) m42) m41) :
    let Γ' := pp_npHdrEnv Γc (.inductDecl lps np tys isU)
    v2Call0 Γ' "lk_lctx_init" [i64, i64] (st + 168#64, pool, ()) (fun m42 =>
      v2Call1 Γ' "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ()) (fun ok m43 =>
        if ok = 0#32 then
          v2Call0 Γ' "lk_lctx_destroy" [i64, i64] (rt, st + 168#64, ()) (fun m44 =>
          v2Call0 Γ' "c0_mheap_free" [i64, i64] (rt, st, ())
            (v2AdRetErr outErr 15#32 Q) m44) m43
        else v2AdPipeline Γ' st rt envRaw outErr Q m43) m42) m41 := by
  let Γ' := pp_npHdrEnv Γc (.inductDecl lps np tys isU)
  have hEqNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 Q0 X0},
      f ≠ "lk_v2_ind_check_type" → Γc f as bs xs m0 Q0 X0 → Γ' f as bs xs m0 Q0 X0 :=
    fun hne h => by dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  let mNP : Mem 64 := (Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64)
  obtain ⟨mK', mF41, hu41, hd41, hmK', _⟩ := sep_iff.mp (pp_sep_of_subMem (P := Eq mKeep) rfl hS)
  subst hmK'
  have hmF41Dom : ∀ p, p ∈ mRestK → p ∈ mF41 := fun p hpR => by
    have hnpK : p ∉ mKeep := fun hpK => by
      have h0 := congrArg (fun mp => p ∈ mp) hdK
      simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hpK, hpR] at h0
    have hp41 : p ∈ m41 := (hD41 p).mpr (by
      rw [← huK, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hpR)
    rw [← hu41, ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hp41
    exact hp41.resolve_left hnpK
  have hm41' : (region (st + 168#64) 24 ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
       ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       region (st + 192#64) 16 ⋆ Eq mF41)) m41 := by
    have t := sep_iff.mpr ⟨mKeep, mF41, hu41, hd41, hmKeep, rfl⟩; fperm t
  have hmLc41 : ∃ v0 v1 v2, (sfLocalCtxMem (st + 168#64) v0 v1 v2 ⋆
      (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
       ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       region (st + 192#64) 16 ⋆ Eq mF41)) m41 := by
    obtain ⟨m1, m2, hu, hd, hr1, hR⟩ := sep_iff.mp hm41'
    obtain ⟨xs, hlen, hxs⟩ := region_to_array64 3 (by decide) hr1
    rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | _⟩⟩⟩ <;> simp at hlen
    refine ⟨v0, v1, v2, sep_iff.mpr ⟨m1, m2, hu, hd, ?_, hR⟩⟩
    unfold sfLocalCtxMem; simp only [array64, sep_emp] at hxs
    rw [show (8 : BitVec 64) = 8#64 from rfl, BitVec.add_assoc (st + 168#64) 8#64 8#64,
      show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hxs; fperm hxs
  obtain ⟨v0, v1, v2, hmLc41⟩ := hmLc41
  have hLctxRun : v2Call0 Γc "lk_lctx_init" [i64, i64] (st + 168#64, pool, ())
      (fun m42 => (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
        region (st + 192#64) 16 ⋆
        (ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
         sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
         sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41)) m42) m41 :=
    v2Obs_call0_of_has hLctx ⟨v0, v1, v2, _, hmLc41,
      fun _ hm42 => by dsimp only; fperm hm42⟩
  obtain ⟨Q42, hQ42, hk42⟩ := v2Obs_call0_conj hConj h41 hLctxRun
  refine ⟨Q42, hEqNe (by decide) hQ42, fun _ m42 hq42 => ?_⟩
  obtain ⟨h42, hm42⟩ := hk42 () m42 hq42
  have hFr42 : LkExtFramed (ext0.insert st stCap) (region (st + 192#64) 16 ⋆
      (ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41)) := by
    intro q c hq mx hmx; by_cases hqs : q = st
    · rw [hqs]
      exact sep_mem_of_left (by fperm hmx : (Eq mF41 ⋆ _) mx) (fun _ h => h ▸ hmF41Dom st hStRest)
    · have hq0 : ext0 q = some c := by simpa [AllocMap.insert, hqs] using hq
      obtain ⟨mT, mB, huT, hdT, hmT, hmB⟩ := sep_iff.mp (by fperm hmx :
        ((td0.mem (H0, ext0) stRaw rt pool envRaw ⋆ ed0.mem (H0, ext0) envRaw ⋆
          sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP) ⋆
         (Eq mF41 ⋆ (region (st + 192#64) 16 ⋆ sfLocalCtxMem (st + 168#64) 1#64 0#64 pool))) mx)
      obtain ⟨_, _, huB, _, rfl, _⟩ := sep_iff.mp hmB
      have hDisjT0 : mT.inter mRest0 = ∅ := by
        simp only [ExtHashMap.eq_empty_iff_forall_not_mem, ExtHashMap.inter_eq,
          ExtHashMap.mem_inter_iff]
        intro p ⟨hp1, hp2⟩
        have hpB : p ∈ mB := by
          rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
          exact Or.inl (hmF41Dom p (hRestSub p hp2))
        have h0 := congrArg (fun mp => p ∈ mp) hdT
        simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp1, hpB] at h0
      have hIn := hFr0 q c hq0 (mT.union mRest0) (by
        have hU := sep_iff.mpr ⟨mT, mRest0, rfl, hDisjT0, hmT, hmRest0⟩; fperm hU)
      rw [ExtHashMap.union_eq, ExtHashMap.mem_union_iff] at hIn
      rw [← huT, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
      exact hIn.imp id fun hR0 => by
        rw [← huB, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (hmF41Dom q (hRestSub q hR0))
  have hNgenRun : v2Call1 Γc "lk_ngen_init_kernel_fresh" [i64, i64] i32 (rt, st + 192#64, ())
      (fun ok m43 => ok = 0#32 ∨ (Eq mF41 ⋆ (fun _ => True)) m43) m42 :=
    v2Obs_call1_of_has hNgen
      ⟨H0, ext0.insert st stCap, bagAdd td0.bag (bagAdd ed0.bag R0),
       ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
       sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
       sfLocalCtxMem (st + 168#64) 1#64 0#64 pool ⋆ Eq mF41,
       hInv0, hFr42, hm42, fun _ _ _ _ _ => Or.inl rfl,
       fun pfx _ H' m43 _ _ _ hm43 => Or.inr (sep_mono_r (fun _ _ => trivial)
         (by fperm hm43 : (Eq mF41 ⋆ (LkTwoZoneExtInv rt H' LkPersistMap.empty
           (ext0.insert st stCap) ⋆ sfNameGenMem (st + 192#64) pfx 0#64 ⋆
           ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
           sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
           sfLocalCtxMem (st + 168#64) 1#64 0#64 pool)) m43))⟩
  obtain ⟨Q43, hQ43, hk43⟩ := v2Obs_call1_conj hConj h42 hNgenRun
  refine ⟨Q43, hEqNe (by decide) hQ43, fun r43 m43 hq43 => ?_⟩
  obtain ⟨h43, hng⟩ := hk43 r43 m43 hq43
  by_cases hok0 : r43.1 = 0#32
  · rw [ite_eq_left hok0] at h43 ⊢
    obtain ⟨Qa, hQa, hka⟩ := h43
    exact ⟨Qa, hEqNe (by decide) hQa, fun _ m44 ha =>
      let ⟨Qb, hQb, hkb⟩ := hka () m44 ha; ⟨Qb, hEqNe (by decide) hQb, hkb⟩⟩
  · rw [ite_eq_right hok0] at h43 ⊢
    rcases hng with h0 | hmF43
    · exact absurd h0 hok0
    · have hNpSubF41 : ∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → mF41[p]? = some b := by
        intro p b hp
        have hpm : p ∈ mNP := ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
        have hm41p := hN p b hp
        rw [← hu41, ExtHashMap.union_eq, ExtHashMap.getElem?_union] at hm41p
        cases hf : mF41[p]? with
        | some b0 => rw [hf, Option.some_or] at hm41p; cases hm41p; rfl
        | none =>
          rw [hf, Option.none_or] at hm41p
          exact absurd (ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hm41p])) (hNotK_NP p hpm)
      have hCellF41 : (cell64 (st + 48#64) (BitVec.ofNat 64 np) ⋆ (fun _ => True)) mF41 :=
        pp_sep_of_subMem (P := cell64 (st + 48#64) (BitVec.ofNat 64 np)) (mP := mNP)
          (by dsimp only [mNP]; rw [hNpEq]; rfl) hNpSubF41
      have hCell43 : (cell64 (st + 48#64) (BitVec.ofNat 64 np) ⋆ (fun _ => True)) m43 :=
        sep_mono_r (fun _ _ => trivial) (by
          have h1 := sep_mono (fun mx hmx => hmx ▸ hCellF41) hmF43
          fperm h1 : (cell64 (st + 48#64) (BitVec.ofNat 64 np) ⋆
            ((fun _ => True) ⋆ (fun _ => True))) m43)
      unfold v2AdPipeline at h43 ⊢
      obtain ⟨Qp, hQp, hkp⟩ := h43
      refine ⟨Qp, ?_, fun r m1 hp =>
        pp_v2AdStage2_sub (fun _ _ _ _ _ _ _ hne => hEqNe hne) (hkp r m1 hp)⟩
      dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]
      exact ⟨fun _ _ _ _ hEq => by cases hEq; exact ⟨hNpLe, loadVal_cell64 hCell43⟩, hQp⟩

private theorem pp_header_lift_np_init_mid {st oty ct nc : BitVec 64}
    {m16 m11 mKeep mNP : Mem 64} {k1 k2 : Mem 64 → Prop}
    (hNotK : ∀ p, p ∈ mNP → p ∉ mKeep)
    (hLoD : ∀ (off w : Nat), off + w ≤ 168 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hNPDisj : ∀ (off w : Nat), 56 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mNP → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hD : ∀ p, p ∈ m11 ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m11[p]? = some b)
    (hN : ∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m11[p]? = some b)
    (h11 : v2Wr64 (st + 72#64) oty (fun m12 => v2Wr64 (st + 80#64) ct (fun m13 =>
      v2Wr64 (st + 88#64) nc (fun m14 => v2Wr64 (st + 96#64) 0#64 (fun m15 =>
      v2Wr64 (st + 104#64) 0#64 (fun m16a => v2Wr64 (st + 112#64) 0#64 (fun m17 =>
      v2Wr64 (st + 120#64) 0#64 (fun m18 => v2Wr64 (st + 128#64) 0#64 (fun m19 =>
      v2Wr32 (st + 136#64) 0#32 (fun m20 => v2Wr32 (st + 140#64) 0#32 (fun m21 =>
      v2Wr32 (st + 144#64) 0#32 (fun m22 => v2Wr32 (st + 148#64) 0#32 (fun m23 =>
      v2Wr32 (st + 152#64) 0#32 (fun m24 => v2Wr32 (st + 156#64) 0#32 (fun m25 =>
      v2Wr32 (st + 160#64) 0#32 (fun m26 => v2Wr32 (st + 164#64) 0#32 k1 m26) m25) m24) m23)
      m22) m21) m20) m19) m18) m17) m16a) m15) m14) m13) m12) m11)
    (hK : ∀ m27, (∀ p, p ∈ m27 ↔ p ∈ m16) →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m27[p]? = some b) →
      (∀ (p : BitVec 64) (b : UInt8), mNP[p]? = some b → m27[p]? = some b) → k1 m27 → k2 m27) :
    v2Wr64 (st + 72#64) oty (fun m12 => v2Wr64 (st + 80#64) ct (fun m13 =>
      v2Wr64 (st + 88#64) nc (fun m14 => v2Wr64 (st + 96#64) 0#64 (fun m15 =>
      v2Wr64 (st + 104#64) 0#64 (fun m16a => v2Wr64 (st + 112#64) 0#64 (fun m17 =>
      v2Wr64 (st + 120#64) 0#64 (fun m18 => v2Wr64 (st + 128#64) 0#64 (fun m19 =>
      v2Wr32 (st + 136#64) 0#32 (fun m20 => v2Wr32 (st + 140#64) 0#32 (fun m21 =>
      v2Wr32 (st + 144#64) 0#32 (fun m22 => v2Wr32 (st + 148#64) 0#32 (fun m23 =>
      v2Wr32 (st + 152#64) 0#32 (fun m24 => v2Wr32 (st + 156#64) 0#32 (fun m25 =>
      v2Wr32 (st + 160#64) 0#32 (fun m26 => v2Wr32 (st + 164#64) 0#32 k2 m26) m25) m24) m23)
      m22) m21) m20) m19) m18) m17) m16a) m15) m14) m13) m12) m11 := by
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 72 8 (by omega)) (hNPDisj 72 8 (by omega) (by omega))
    h11 fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 80 8 (by omega)) (hNPDisj 80 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 88 8 (by omega)) (hNPDisj 88 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 96 8 (by omega)) (hNPDisj 96 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 104 8 (by omega)) (hNPDisj 104 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 112 8 (by omega)) (hNPDisj 112 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 120 8 (by omega)) (hNPDisj 120 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hLoD 128 8 (by omega)) (hNPDisj 128 8 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 136 4 (by omega)) (hNPDisj 136 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 140 4 (by omega)) (hNPDisj 140 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 144 4 (by omega)) (hNPDisj 144 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 148 4 (by omega)) (hNPDisj 148 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 152 4 (by omega)) (hNPDisj 152 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 156 4 (by omega)) (hNPDisj 156 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hLoD 160 4 (by omega)) (hNPDisj 160 4 (by omega) (by omega))
    h fun _ hD hS hN h => ?_
  exact pp_wr32_k2 hNotK hD hS hN (hLoD 164 4 (by omega)) (hNPDisj 164 4 (by omega) (by omega)) h hK

private theorem pp_header_lift_np_init2 {Γc : Env} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool}
    {tcCtx rt pool envRaw outErr stRaw hooks mrdP fuelP npPtr st : BitVec 64}
    {errP padP oe0 : BitVec 32} {stCap : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    {m16 m27 mKeep mRestK mRest0 : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hFr0 : LkExtFramed ext0 (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      ed0.mem (H0, ext0) envRaw ⋆ sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
    (hNpEq : npPtr >>> 1 = BitVec.ofNat 64 np) (hNpLe : np ≤ 16)
    (huK : mKeep.union mRestK = m16) (hdK : mKeep.inter mRestK = ∅)
    (hmKeep : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) mKeep)
    (hRestSub : ∀ p, p ∈ mRest0 → p ∈ mRestK) (hStRest : st ∈ mRestK)
    (hmRest0 : ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mRest0)
    (hHiD : ∀ (off w : Nat), 208 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hNPDisj : ∀ (off w : Nat), 56 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ (Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64) →
      ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
    (hNotK : ∀ p, p ∈ (Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64) → p ∉ mKeep)
    (hD : ∀ p, p ∈ m27 ↔ p ∈ m16)
    (hS : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m27[p]? = some b)
    (hN : ∀ (p : BitVec 64) (b : UInt8),
      ((Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64))[p]? = some b → m27[p]? = some b)
    (h27 : v2AdInitTail Γc st tcCtx rt pool envRaw outErr Q m27) :
    v2AdInitTail (pp_npHdrEnv Γc (.inductDecl lps np tys isU)) st tcCtx rt pool envRaw
      outErr Q m27 := by
  have hRd : ∀ {a : BitVec 64} {mx : Mem 64} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      v2Rd64 a k1 mx → (∀ v, k1 v mx → k2 v mx) → v2Rd64 a k2 mx :=
    fun ⟨v, Fr, hm, hk⟩ hK => ⟨v, Fr, hm, hK v hk⟩
  unfold v2AdInitTail at h27 ⊢
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 208 8 (by omega) (by omega))
    (hNPDisj 208 8 (by omega) (by omega)) h27 fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 216 8 (by omega) (by omega))
    (hNPDisj 216 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 224 8 (by omega) (by omega))
    (hNPDisj 224 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 232 8 (by omega) (by omega))
    (hNPDisj 232 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 240 8 (by omega) (by omega))
    (hNPDisj 240 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 248 8 (by omega) (by omega))
    (hNPDisj 248 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 256 8 (by omega) (by omega))
    (hNPDisj 256 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 264 8 (by omega) (by omega))
    (hNPDisj 264 8 (by omega) (by omega)) h fun _ hD hS hN h => hRd h fun _ h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 4912 8 (by omega) (by omega))
    (hNPDisj 4912 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 4920 8 (by omega) (by omega))
    (hNPDisj 4920 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 4928 8 (by omega) (by omega))
    (hNPDisj 4928 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr64_k2 hNotK hD hS hN (hHiD 4936 8 (by omega) (by omega))
    (hNPDisj 4936 8 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hHiD 4944 4 (by omega) (by omega))
    (hNPDisj 4944 4 (by omega) (by omega)) h fun _ hD hS hN h => ?_
  refine pp_wr32_k2 hNotK hD hS hN (hHiD 4948 4 (by omega) (by omega))
    (hNPDisj 4948 4 (by omega) (by omega)) h fun _ hD hS hN h41 => ?_
  exact pp_header_lift_np_tail hConj hLctx hNgen hInv0 hFr0 hNpEq hNpLe huK hdK hmKeep
    hRestSub hStRest hmRest0 hD hS hN hNotK h41

private theorem pp_header_lift_np_init {Γc : Env} {lps : List LkName} {np : Nat}
    {tys : List LkInductiveType} {isU : Bool}
    {tcCtx rt pool envRaw outErr stRaw hooks mrdP fuelP lpPtr npPtr itPtr ctPtr ncPtr st :
      BitVec 64} {errP padP oe0 : BitVec 32} {stCap : Nat}
    {H0 : LkHeapMap} {ext0 : AllocMap} {ed0 : LkDecodeEnvData} {td0 : LkDecodeTcStateData}
    {R0 : Bag} {F : Mem 64 → Prop} {Q : Post [i32]}
    {m16 mKeep mRestK mRest0 mLo mHi : Mem 64}
    (hConj : v2ObsEnvConj Γc)
    (hInm : Γc.Has "lk_indtype_name" (lkFieldGetSpec 0))
    (hIty : Γc.Has "lk_indtype_type" (lkFieldGetSpec 1))
    (hLctx : Γc.Has "lk_lctx_init" sfLctxInitSpec)
    (hNgen : Γc.Has "lk_ngen_init_kernel_fresh" v2NgenInitSpec)
    (hInv0 : v2HeapInv H0 (bagAdd td0.bag (bagAdd ed0.bag R0)))
    (hFr0 : LkExtFramed ext0 (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      ed0.mem (H0, ext0) envRaw ⋆ sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
    (hInmCell : ∀ mx, LkLiveHeapInv rt H0 mx →
      lkFieldGetSpec 0 (itPtr, ()) mx (fun _ m' => m' = mx) (fun _ _ _ _ => False))
    (hItyCell : ∀ mx, LkLiveHeapInv rt H0 mx →
      lkFieldGetSpec 1 (itPtr, ()) mx (fun _ m' => m' = mx) (fun _ _ _ _ => False))
    (hNpEq : npPtr >>> 1 = BitVec.ofNat 64 np) (hNpLe : np ≤ 16)
    (hcap4952 : 4952 ≤ stCap) (hstFit : st.toNat + stCap < 2 ^ 64)
    (huK : mKeep.union mRestK = m16) (hdK : mKeep.inter mRestK = ∅)
    (hmKeep : (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
      ed0.mem (H0, ext0) envRaw ⋆ td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
      sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
      region (st + 168#64) 24 ⋆ region (st + 192#64) 16) mKeep)
    (huR : (mLo.union mHi).union mRest0 = mRestK)
    (hmLo : region st 168 mLo) (hmHi : region (st + 208#64) (stCap - 208) mHi)
    (hmRest0 : ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F) mRest0)
    (hDisjLo : mKeep.inter mLo = ∅) (hDisjHi : mKeep.inter mHi = ∅)
    (hSub16 : ∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → m16[p]? = some b)
    (h16 : v2AdInitFields Γc st tcCtx rt pool envRaw lpPtr (npPtr >>> 1) itPtr ctPtr ncPtr
      outErr Q m16) :
    v2AdInitFields (pp_npHdrEnv Γc (.inductDecl lps np tys isU)) st tcCtx rt pool envRaw
      lpPtr (npPtr >>> 1) itPtr ctPtr ncPtr outErr Q m16 := by
  let Γ' := pp_npHdrEnv Γc (.inductDecl lps np tys isU)
  let mNP : Mem 64 := (Int.toBytes 8 (npPtr >>> 1).toInt).At (st + 48#64)
  have hEqNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 Q0 X0},
      f ≠ "lk_v2_ind_check_type" → Γc f as bs xs m0 Q0 X0 → Γ' f as bs xs m0 Q0 X0 :=
    fun hne h => by dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  have hInReg : ∀ {a : BitVec 64} {n : Nat} {mR : Mem 64} (_hn : n < 2 ^ 64), region a n mR →
      ∀ j < n, a + BitVec.ofNat 64 j ∈ mR := by
    intro a n mR hn ⟨bs, hlen, hmR⟩ j hj
    rw [hmR, ExtHashMap.mem_iff_isSome_getElem?, get?_At _ _ _ (by rw [hlen]; omega)]
    have ha := a.isLt
    have hsub : (a + BitVec.ofNat 64 j - a).toNat = j := by
      simp [BitVec.toNat_sub, BitVec.toNat_add]; omega
    rw [hsub]; simp [hlen, hj]
  have hLoD : ∀ (off w : Nat), off + w ≤ 168 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hle p hp i hi heq
    have hIn : p ∈ mLo := by
      have hEq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i = st + BitVec.ofNat 64 (off + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
      rw [heq, hEq]; exact hInReg (by omega) hmLo (off + i) (by omega)
    have h0 := congrArg (fun mp => p ∈ mp) hDisjLo
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp, hIn] at h0
  have hHiD : ∀ (off w : Nat), 208 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mKeep → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq
    have hIn : p ∈ mHi := by
      have hEq : st + BitVec.ofNat 64 off + BitVec.ofNat 64 i =
          st + 208#64 + BitVec.ofNat 64 (off - 208 + i) :=
        BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add]; omega)
      rw [heq, hEq]; exact hInReg (by omega) hmHi (off - 208 + i) (by omega)
    have h0 := congrArg (fun mp => p ∈ mp) hDisjHi
    simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp, hIn] at h0
  have hNPDisj : ∀ (off w : Nat), 56 ≤ off → off + w ≤ 4952 →
      ∀ p, p ∈ mNP → ∀ i < w, p ≠ st + BitVec.ofNat 64 off + BitVec.ofNat 64 i := by
    intro off w hlo hhi p hp i hi heq; dsimp only [mNP] at hp
    rw [ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hp
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hp
    obtain ⟨_, hlt, _⟩ := hp
    have h2 : (p - (st + 48#64)).toNat = off + i - 48 := by
      rw [heq, show st + BitVec.ofNat 64 off + BitVec.ofNat 64 i - (st + 48#64) =
        BitVec.ofNat 64 (off + i - 48) from
          BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_sub]; omega)]
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have hNotK_NP : ∀ p, p ∈ mNP → p ∉ mKeep := fun p hpm hpK => by
    dsimp only [mNP] at hpm
    rw [ExtHashMap.mem_iff_isSome_getElem?,
      get?_At _ _ _ (by rw [Int.toBytes_length]; decide)] at hpm
    simp only [Option.isSome_iff_exists, List.getElem?_eq_some_iff, Int.toBytes_length] at hpm
    obtain ⟨_, hlt, _⟩ := hpm
    exact hLoD 48 8 (by omega) p hpK _ hlt
      (BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add, BitVec.toNat_sub]; omega))
  have hS1 : ∀ {a v : BitVec 64} {mx : Mem 64} {k1 k2 : Mem 64 → Prop},
      (∀ p, p ∈ mx ↔ p ∈ m16) → (∀ p b, mKeep[p]? = some b → mx[p]? = some b) →
      (∀ p, p ∈ mKeep → ∀ i < 8, p ≠ a + BitVec.ofNat 64 i) → v2Wr64 a v k1 mx →
      (∀ m', (∀ p, p ∈ m' ↔ p ∈ m16) → (∀ p b, mKeep[p]? = some b → m'[p]? = some b) →
        k1 m' → k2 m') → v2Wr64 a v k2 mx := fun hD hS hDj h1 hK =>
    pp_wr_keep (t := i64) (by decide) (fun _ _ h => cell_to_region (b := 8) h) hS hDj h1
      fun m' hDm hS' _ hk => hK m' (fun p => (hDm p).trans (hD p)) hS' hk
  have hRoGet : ∀ {nm : Sym} {k : Nat} {mx : Mem 64} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      nm ≠ "lk_v2_ind_check_type" →
      (∀ (p : BitVec 64) (b : UInt8), mKeep[p]? = some b → mx[p]? = some b) →
      Γc.Has nm (lkFieldGetSpec k) →
      (∀ my, LkLiveHeapInv rt H0 my →
        lkFieldGetSpec k (itPtr, ()) my (fun _ m' => m' = my) (fun _ _ _ _ => False)) →
      v2Call1 Γc nm [i64] i64 (itPtr, ()) k1 mx → (∀ r, k1 r mx → k2 r mx) →
      v2Call1 Γ' nm [i64] i64 (itPtr, ()) k2 mx := by
    intro nm k mx k1 k2 hne hS hHas hCell h1 hK
    have hK0 := pp_sep_of_subMem hmKeep hS
    have hLh := lkTwoZoneExt_to_liveHeapInv (by fperm hK0) hInv0.1.2.2.2.2.2.1
    obtain ⟨Q0, hQ0, hk0⟩ := v2Obs_call1_conj hConj h1
      (v2Obs_call1_of_has (k := fun _ m' => m' = mx) hHas (hCell mx hLh))
    exact ⟨Q0, hEqNe hne hQ0, fun r m' hq => by
      obtain ⟨hr1, hmeq⟩ := hk0 r m' hq; cases hmeq; exact hK r.1 hr1⟩
  have hRd : ∀ {a : BitVec 64} {mx : Mem 64} {k1 k2 : BitVec 64 → Mem 64 → Prop},
      v2Rd64 a k1 mx → (∀ v, k1 v mx → k2 v mx) → v2Rd64 a k2 mx :=
    fun ⟨v, Fr, hm, hk⟩ hK => ⟨v, Fr, hm, hK v hk⟩
  unfold v2AdInitFields at h16 ⊢
  refine hS1 (fun _ => Iff.rfl) hSub16
    (fun p hp i hi h => hLoD 0 8 (by omega) p hp i hi (by simpa using h)) h16 fun _ hD hS h => ?_
  refine hS1 hD hS (hLoD 8 8 (by omega)) h fun _ hD hS h => ?_
  refine hS1 hD hS (hLoD 16 8 (by omega)) h fun _ hD hS h => hRd h fun _ h => ?_
  refine hS1 hD hS (hLoD 24 8 (by omega)) h fun _ hD hS h => hRd h fun _ h => ?_
  refine hS1 hD hS (hLoD 32 8 (by omega)) h fun _ hD hS h => ?_
  refine hS1 hD hS (hLoD 40 8 (by omega)) h fun _ hD hS h => ?_
  refine pp_wr64_keep_np hS (hLoD 48 8 (by omega)) h fun _ hDm hS hN h => ?_
  have hD := fun p => (hDm p).trans (hD p)
  refine pp_wr64_k2 hNotK_NP hD hS hN (hLoD 56 8 (by omega)) (hNPDisj 56 8 (by omega) (by omega))
    h fun _ hD hS hN h => hRoGet (by decide) hS hInm hInmCell h fun _ h => ?_
  refine pp_wr64_k2 hNotK_NP hD hS hN (hLoD 64 8 (by omega)) (hNPDisj 64 8 (by omega) (by omega))
    h fun _ hD hS hN h => hRoGet (by decide) hS hIty hItyCell h fun _ h => ?_
  refine pp_header_lift_np_init_mid hNotK_NP hLoD hNPDisj hD hS hN h fun _ hD hS hN h27 => ?_
  exact pp_header_lift_np_init2 hConj hLctx hNgen hInv0 hFr0 hNpEq hNpLe huK hdK hmKeep
    (fun p hp => by rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff]; exact Or.inr hp)
    (by rw [← huR, ExtHashMap.union_eq, ExtHashMap.mem_union_iff,
          ExtHashMap.union_eq, ExtHashMap.mem_union_iff]
        exact Or.inl (Or.inl (by simpa using hInReg (by omega) hmLo 0 (by omega))))
    hmRest0 hHiD hNPDisj hNotK_NP hD hS hN h27

private theorem pp_header_lift_np {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl} {m : Mem 64} {Q : Post [i32]}
    (hCal : V2IndObsHeaderCallees Γc)
    (hEntry : V2IndObsEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec (pp_npHdrEnv Γc declV)
      (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q (fun _ _ _ _ => False) := by
  let Γ' := pp_npHdrEnv Γc declV
  have hEqNe : ∀ {f : Sym} {as bs : List Ty} {xs : Tup Val as} {m0 Q0 X0},
      f ≠ "lk_v2_ind_check_type" → Γc f as bs xs m0 Q0 X0 → Γ' f as bs xs m0 Q0 X0 :=
    fun hne h => by dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h
  obtain ⟨_, hConj, hScal, hDk, hUn, hNp, hTys, hLps, hGet, hDup, hCt, hLen,
    hInm, hIty, hMal, hLctx, hNgen⟩ := hCal
  obtain ⟨stRaw, hooks, mrdP, fuelP, errP, padP, oe0, H0, ext0, ed0, td0, R0, F,
    hrtNe, htcNe, henvNe, _, hdeclNe, _, _, _, _, hLh0, hPair0,
    hDecl0, _, hInv0, _, hFr0, hm0, _, _⟩ := hEntry
  have hC1 : ∀ {nm as b xs mx k1 k2} {P : Val b → Mem 64 → Prop},
      nm ≠ "lk_v2_ind_check_type" → v2Call1 Γc nm as b xs k1 mx →
      v2Call1 Γc nm as b xs P mx → (∀ r m', k1 r m' → P r m' → k2 r m') →
      v2Call1 Γ' nm as b xs k2 mx := fun hne h1 hP hK =>
    let ⟨Q0, hQ0, hk0⟩ := v2Obs_call1_conj hConj h1 hP
    ⟨Q0, hEqNe hne hQ0, fun r m' hq => let ⟨a, b⟩ := hk0 r m' hq; hK r.1 m' a b⟩
  have hRo1 : ∀ {nm as b xs mx k1 k2}, nm ≠ "lk_v2_ind_check_type" →
      v2Call1 Γc nm as b xs k1 mx → v2Call1 Γc nm as b xs (fun _ m' => m' = mx) mx →
      (∀ r, k1 r mx → k2 r mx) → v2Call1 Γ' nm as b xs k2 mx := fun hne h1 hR hK =>
    hC1 hne h1 hR fun r _ h1' hEq => by cases hEq; exact hK r h1'
  have hNotNull : ¬ (tcCtx = 0#64 ∨ rt = 0#64 ∨ envRaw = 0#64 ∨ decl = 0#64) := by
    rintro (rfl | rfl | rfl | rfl) <;> contradiction
  unfold v2AdAddInductiveSpec at hPre ⊢; dsimp only at hPre ⊢
  rw [ite_eq_right hNotNull] at hPre ⊢
  have hScalD : v2Call1 Γc "lk_is_scalar" [i64] i32 (decl, ())
      (fun scD m1 => scD = (if isTaggedScalar decl then 1#32 else 0#32) ∧ m1 = m) m :=
    v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
  refine hC1 (by decide) hPre hScalD fun scD m1 h1 ⟨hscD, hm1⟩ => ?_
  cases hm1; by_cases hsc : scD ≠ 0#32
  · rw [ite_eq_left hsc] at h1 ⊢; exact h1
  · rw [ite_eq_right hsc] at h1 ⊢
    cases declV with
    | quotDecl =>
      have hsc1 : isTaggedScalar decl = true := by rw [hDecl0]; decide
      simp only [hsc1, ↓reduceIte] at hscD; exact False.elim (hsc (hscD ▸ by decide))
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases hDecl0 with ⟨_, hc, _⟩; obtain ⟨hdr, _, htg, _, _, hmh⟩ := liveCtor_sep hLh0 hc
      have hDkRun : v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ())
          (fun dk m2 => dk = BitVec.setWidth 32 hdr.tag ∧ m2 = m) m :=
        v2Obs_call1_of_has hDk (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hc.2.1]; decide)]
          exact ⟨hdr, _, by fperm hmh, rfl, rfl⟩)
      refine hC1 (by decide) h1 hDkRun fun dk m2 h2 ⟨hdk, hm2⟩ => ?_
      cases hdk; cases hm2
      have hNe6 : BitVec.setWidth 32 hdr.tag ≠ 6#32 := fun he => by
        have := congrArg BitVec.toNat he; simp [htg] at this
      rw [ite_eq_left hNe6] at h2 ⊢; exact h2
    | inductDecl lps np tys isUnsafe =>
      rcases hDecl0 with ⟨lpPtr, npPtr, tpPtr, hcD, hLps0, hNp0, hTys0⟩
      have ⟨_, _, hLpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 0) (by simp) (by simp)
      have ⟨_, _, hNpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 1) (by simp) (by simp)
      have ⟨_, _, hTpCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcD (k := 2) (by simp) (by simp)
      obtain ⟨hdrD, _, htgD, _, _, hmhD⟩ := liveCtor_sep hLh0 hcD
      have hDkRun : v2Call1 Γc "lk_decl_kind" [i64] i32 (decl, ())
          (fun dk m2 => dk = 6#32 ∧ m2 = m) m :=
        v2Obs_call1_of_has hDk (by
          dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hcD.2.1]; decide)]
          exact ⟨hdrD, _, by fperm hmhD, BitVec.eq_of_toNat_eq (by simp [htgD]), rfl⟩)
      refine hC1 (by decide) h1 hDkRun fun dk m2 h2 ⟨hdk, hm2⟩ => ?_
      cases hdk; cases hm2
      rw [ite_eq_right (by decide : ¬ ((6#32 : BitVec 32) ≠ 6#32))] at h2 ⊢
      have htag6 : hdrD.tag = 6#8 := BitVec.eq_of_toNat_eq (by simpa using htgD)
      have hscU8 : ∃ Ru, (bytes (decl + 32#64) [if isUnsafe then 1 else 0] ⋆ Ru) m := by
        have h32 : BitVec.ofNat 64 (8 + [lpPtr, npPtr, tpPtr].length * 8) = 32#64 := rfl
        rw [h32] at hmhD; exact ⟨_, by fperm hmhD⟩
      obtain ⟨RuU8, hRuU8⟩ := hscU8
      have hUnRun : v2Call1 Γc "lk_decl_is_unsafe_induct" [i64] i32 (decl, ())
          (fun iu m3 => iu = (if isUnsafe then 1#32 else 0#32) ∧ m3 = m) m :=
        v2Obs_call1_of_has hUn (by
          refine ⟨hcD.2.1, hdrD, _, by fperm hmhD, ?_⟩; rw [ite_eq_left htag6]
          exact ⟨if isUnsafe then 1#8 else 0#8, RuU8, by cases isUnsafe <;> exact hRuU8,
            by cases isUnsafe <;> decide, rfl⟩)
      refine hC1 (by decide) h2 hUnRun fun iu m3 h3 ⟨_, hm3⟩ => ?_
      cases hm3; by_cases hiuNe : iu ≠ 0#32
      · rw [ite_eq_left hiuNe] at h3 ⊢; exact h3
      · rw [ite_eq_right hiuNe] at h3 ⊢
        have hNpRun : v2Call1 Γc "lk_decl_induct_nparams" [i64] i64 (decl, ())
            (fun npb m4 => npb = npPtr ∧ m4 = m) m :=
          v2Obs_call1_of_has hNp (hNpCell m hLh0 _ _ ⟨rfl, rfl⟩)
        refine hC1 (by decide) h3 hNpRun fun npb m4 h4 ⟨hnpb, hm4⟩ => ?_
        cases hnpb; cases hm4
        have hScalN : v2Call1 Γc "lk_is_scalar" [i64] i32 (npPtr, ())
            (fun scN m5 => scN = (if isTaggedScalar npPtr then 1#32 else 0#32) ∧ m5 = m) m :=
          v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
        refine hC1 (by decide) h4 hScalN fun scN m5 h5 ⟨hscN, hm5⟩ => ?_
        cases hm5; by_cases hscN0 : scN = 0#32
        · rw [ite_eq_left hscN0] at h5 ⊢; exact h5
        · rw [ite_eq_right hscN0] at h5 ⊢
          have hNpSc : isTaggedScalar npPtr = true := by
            cases hs : isTaggedScalar npPtr
            · simp only [hs, Bool.false_eq_true, ↓reduceIte] at hscN; exact False.elim (hscN0 hscN)
            · rfl
          have hNpShift : (npPtr >>> 1).toNat = np := by
            rcases hNp0 with (⟨hlt, rfl⟩ | ⟨_, e, _, _, _, _, _, he, _⟩) | ⟨_, _, hns, _⟩
            · unfold lkMaxSmallNat at hlt
              have h1 : lkBox (BitVec.ofNat 64 np) = BitVec.ofNat 64 (2 * np + 1) := by
                unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i hi; cases i with
                | zero =>
                  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat,
                    show (0 : Nat) < 64 by omega, decide_true, Bool.true_and, Nat.testBit_zero]
                  simp [show (2 * np + 1) % 2 = 1 by omega]
                | succ j =>
                  have hj1 : (1#64 : BitVec 64).getLsbD (j + 1) = false := by
                    simp [BitVec.getLsbD_ofNat, Nat.testBit_succ]
                  simp only [BitVec.getLsbD_or, hj1, Bool.or_false, BitVec.getLsbD_shiftLeft,
                    BitVec.getLsbD_ofNat, hi, decide_true, Bool.true_and,
                    show ¬ (j + 1 < 1) by omega, decide_false, Bool.not_false, Nat.add_sub_cancel,
                    show j < 64 by omega, Nat.testBit_succ]
                  simp [show (2 * np + 1) / 2 = np by omega]
              rw [h1, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : 2 * np + 1 < 2 ^ 64)]; omega
            · have hns := (hInv0.1.1 npPtr e he).2; rw [hns] at hNpSc; cases hNpSc
            · rw [hns] at hNpSc; cases hNpSc
          have hTysRun : v2Call1 Γc "lk_decl_induct_types" [i64] i64 (decl, ())
              (fun tysP m6 => tysP = tpPtr ∧ m6 = m) m :=
            v2Obs_call1_of_has hTys (hTpCell m hLh0 _ _ ⟨rfl, rfl⟩)
          refine hC1 (by decide) h5 hTysRun fun tysP m6 h6 ⟨htysP, hm6⟩ => ?_
          cases htysP; cases hm6
          by_cases hnpU : (16#64 : BitVec 64).ult (npPtr >>> 1) = true
          · rw [ite_eq_left hnpU] at h6 ⊢; exact h6
          · rw [ite_eq_right hnpU] at h6 ⊢
            have hNpLe : np ≤ 16 := by
              simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat, hNpShift] at hnpU; omega
            have hNpEq : npPtr >>> 1 = BitVec.ofNat 64 np := BitVec.eq_of_toNat_eq
              (by rw [hNpShift, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            have hScalT : v2Call1 Γc "lk_is_scalar" [i64] i32 (tpPtr, ())
                (fun scT m7 => scT = (if isTaggedScalar tpPtr then 1#32 else 0#32) ∧ m7 = m) m :=
              v2Obs_call1_of_has hScal ⟨rfl, rfl⟩
            refine hC1 (by decide) h6 hScalT fun scT m7 h7 ⟨hscT, hm7⟩ => ?_
            cases hm7; by_cases hscTne : scT ≠ 0#32
            · rw [ite_eq_left hscTne] at h7 ⊢; exact h7
            · rw [ite_eq_right hscTne] at h7 ⊢
              cases tys with
              | nil =>
                subst hTys0
                have h1sc : isTaggedScalar 1#64 = true := by decide
                simp only [h1sc, ↓reduceIte] at hscT; exact False.elim (hscTne (hscT ▸ by decide))
              | cons lkIt restTys =>
                rcases hTys0 with ⟨itPtr, tpTail, hcTp, hIndT0, _⟩
                have ⟨_, _, _, hTpGet0⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 0)
                  (by simp) (by simp)
                have ⟨_, _, _, hTpGet1⟩ := v2_ctor_obj_cell64 (rt := rt) hcTp (k := 1)
                  (by simp) (by simp)
                have hTlRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 1#32, ())
                    (fun tl m8 => tl = tpTail ∧ m8 = m) m :=
                  v2Obs_call1_of_has hGet (hTpGet1 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
                refine hC1 (by decide) h7 hTlRun fun tl m8 h8 ⟨htl, hm8⟩ => ?_
                cases htl; cases hm8
                refine hRo1 (by decide) h8 (v2Obs_call1_of_has hScal rfl) fun scTl h9 => ?_
                by_cases hscTl : scTl = 0#32
                · rw [ite_eq_left hscTl] at h9 ⊢; exact h9
                · rw [ite_eq_right hscTl] at h9 ⊢
                  have hLpRun : v2Call1 Γc "lk_decl_induct_lparams" [i64] i64 (decl, ())
                      (fun lpsP m10 => lpsP = lpPtr ∧ m10 = m) m :=
                    v2Obs_call1_of_has hLps (hLpCell m hLh0 _ _ ⟨rfl, rfl⟩)
                  refine hC1 (by decide) h9 hLpRun fun lpsP m10 h10 ⟨hlpsP, hm10⟩ => ?_
                  cases hlpsP; cases hm10
                  refine hRo1 (by decide) h10
                    (v2Obs_call1_of_has hDup ⟨H0, rt, lps, hLh0, hPair0, hLps0, rfl⟩)
                    fun drc h11 => ?_
                  by_cases hdrc : drc ≠ 0#32
                  · rw [ite_eq_left hdrc] at h11 ⊢; exact h11
                  · rw [ite_eq_right hdrc] at h11 ⊢
                    have hItRun : v2Call1 Γc "lk_ctor_get" [i64, i32] i64 (tpPtr, 0#32, ())
                        (fun it m12 => it = itPtr ∧ m12 = m) m :=
                      v2Obs_call1_of_has hGet (hTpGet0 (by decide) m hLh0 _ _ ⟨rfl, rfl⟩)
                    refine hC1 (by decide) h11 hItRun fun it m12 h12 ⟨hit, hm12⟩ => ?_
                    cases hit; cases hm12
                    rcases hIndT0 with ⟨_, _, ctPtr, hcInd, _, _, hCtors0⟩
                    have ⟨_, _, hInmCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 0)
                      (by simp) (by simp)
                    have ⟨_, _, hItyCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 1)
                      (by simp) (by simp)
                    have ⟨_, _, hCtCell, _⟩ := v2_ctor_obj_cell64 (rt := rt) hcInd (k := 2)
                      (by simp) (by simp)
                    have hCtRun : v2Call1 Γc "lk_indtype_ctors" [i64] i64 (itPtr, ())
                        (fun ct m13 => ct = ctPtr ∧ m13 = m) m :=
                      v2Obs_call1_of_has hCt (hCtCell m hLh0 _ _ ⟨rfl, rfl⟩)
                    refine hC1 (by decide) h12 hCtRun fun ct m13 h13c ⟨hct, hm13⟩ => ?_
                    cases hct; cases hm13
                    have hCtInfo := pp_listRealizes_len_memAt hLh0 hCtors0
                    refine hRo1 (by decide) h13c (v2Obs_call1_of_has hLen
                      ⟨LkConstructor, fun _ _ => True, lkIt.ctors,
                        hCtInfo.1, hCtInfo.2, rfl⟩) fun nc h14 => ?_
                    by_cases hncU : (64#64 : BitVec 64).ult nc = true
                    · rw [ite_eq_left hncU] at h14 ⊢; exact h14
                    · rw [ite_eq_right hncU] at h14 ⊢
                      obtain ⟨pst, Fpst, hmPst, h15⟩ := h14; refine ⟨pst, Fpst, hmPst, ?_⟩
                      by_cases hpst : pst = 0#64
                      · rw [ite_eq_left hpst] at h15 ⊢; exact h15
                      · rw [ite_eq_right hpst] at h15 ⊢
                        have hMalRun : v2Call1 Γc "c0_mheap_malloc" [i64, i64] i64
                            (rt, 4952#64, ())
                            (fun st m16 => st = 0#64 ∨
                              ∃ stCap, st ≠ 0#64 ∧ 4952 ≤ stCap ∧ st.toNat + stCap < 2 ^ 64 ∧
                                (LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
                                 region st stCap ⋆ ed0.mem (H0, ext0) envRaw ⋆
                                 (td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                                  sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
                                  (if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆ F))
                                  m16) m :=
                          v2Obs_call1_of_has hMal (lkTwoZoneExt_malloc_buf (by fperm hm0)
                            fun st mx hres => by
                              rcases hres with ⟨rfl, _⟩ |
                                ⟨cap, hne, _, hsz, _, _, _, hfit, _, _, hmx⟩
                              · exact Or.inl rfl
                              · exact Or.inr ⟨cap, hne, hsz, hfit, by fperm hmx⟩)
                        refine hC1 (by decide) h15 hMalRun fun st m16 h16 hmal => ?_
                        by_cases hst0 : st = 0#64
                        · rw [ite_eq_left hst0] at h16 ⊢; exact h16
                        · rw [ite_eq_right hst0] at h16 ⊢
                          rcases hmal with rfl | ⟨stCap, _, hcap4952, hstFit, hm16⟩
                          · exact absurd rfl hst0
                          · rw [region_split_at (p := st) (a := 168) (b := stCap) (by omega)
                              (by omega), region_split_at (p := st + 168#64) (a := 24)
                              (b := stCap - 168) (by omega) (by omega),
                              region_split_at (p := st + 168#64 + 24#64) (a := 16)
                              (b := stCap - 168 - 24) (by omega) (by omega)] at hm16
                            have h192 : st + 168#64 + 24#64 = st + 192#64 :=
                              BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
                            have h208 : st + 192#64 + 16#64 = st + 208#64 :=
                              BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_add])
                            have hsub : stCap - 168 - 24 - 16 = stCap - 208 := by omega
                            rw [h192, h208, hsub] at hm16
                            obtain ⟨mKeep, mRestK, huK, hdK, hmKeep, hmRestK⟩ := sep_iff.mp
                              (by fperm hm16 :
                                ((LkTwoZoneExtInv rt H0 LkPersistMap.empty (ext0.insert st stCap) ⋆
                                  ed0.mem (H0, ext0) envRaw ⋆
                                  td0.mem (H0, ext0) stRaw rt pool envRaw ⋆
                                  sfCtxMem tcCtx stRaw hooks mrdP fuelP errP padP ⋆
                                  region (st + 168#64) 24 ⋆ region (st + 192#64) 16) ⋆
                                 ((region st 168 ⋆ region (st + 208#64) (stCap - 208)) ⋆
                                  ((if outErr = 0#64 then emp else cell (t := i32) outErr oe0) ⋆
                                   F))) m16)
                            obtain ⟨mWr, mRest0, huR, _, hmWr, hmRest0⟩ := sep_iff.mp hmRestK
                            obtain ⟨mLo, mHi, huW, _, hmLo, hmHi⟩ := sep_iff.mp hmWr
                            have hDj : ∀ {mSub : Mem 64}, (∀ p, p ∈ mSub → p ∈ mRestK) →
                                mKeep.inter mSub = ∅ := fun hSub => by
                              simp only [ExtHashMap.eq_empty_iff_forall_not_mem,
                                ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]
                              intro p ⟨hp1, hp2⟩; have h0 := congrArg (fun mp => p ∈ mp) hdK
                              simp [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, hp1,
                                hSub p hp2] at h0
                            have hSub16 : ∀ (p : BitVec 64) (b : UInt8),
                                mKeep[p]? = some b → m16[p]? = some b := fun p b hp => by
                              have hpm : p ∈ mKeep :=
                                ExtHashMap.mem_iff_isSome_getElem?.mpr (by simp [hp])
                              have hnr : p ∉ mRestK := fun hpr => by
                                have hi : p ∈ mKeep.inter mRestK :=
                                  ExtHashMap.mem_inter_iff.mpr ⟨hpm, hpr⟩
                                rw [hdK] at hi; exact absurd hi (by simp)
                              rw [← huK, ExtHashMap.union_eq, ExtHashMap.getElem?_union,
                                ExtHashMap.getElem?_eq_none hnr, Option.none_or, hp]
                            exact pp_header_lift_np_init hConj hInm hIty hLctx hNgen hInv0
                              (fun q c hq mx hmx => hFr0 q c hq mx (by fperm hmx))
                              (fun mx hL => hInmCell mx hL _ _ rfl)
                              (fun mx hL => hItyCell mx hL _ _ rfl)
                              hNpEq hNpLe hcap4952 hstFit huK hdK hmKeep (huW ▸ huR) hmLo hmHi
                              hmRest0
                              (hDj fun p hp => by rw [← huR, ← huW, ExtHashMap.union_eq,
                                ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
                                ExtHashMap.mem_union_iff]; exact Or.inl (Or.inl hp))
                              (hDj fun p hp => by rw [← huR, ← huW, ExtHashMap.union_eq,
                                ExtHashMap.mem_union_iff, ExtHashMap.union_eq,
                                ExtHashMap.mem_union_iff]; exact Or.inl (Or.inr hp))
                              hSub16 h16

public section

/-- Strengthens `v2ObsWire_header_walk_decl` to additionally preserve exact
`np ≤ 16 ∧ loadVal m43 i64 (st + 48#64) = some (BitVec.ofNat 64 np)` at entry to Stage 1. -/
theorem v2IndSem_header_walk_np_decl {Γc : Env} {env : Spec.VEnv} {lkenv : LkEnv}
    {tcCtx rt pool envRaw decl outErr : BitVec 64} {declV : LkDecl}
    {m : Mem 64} {Q : Post [i32]} {PRes : Prop}
    (hCal : V2IndObsHeaderCallees Γc)
    (hNgenKf : Γc.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec)
    (hEntry : V2IndObsWireEntryInv env lkenv tcCtx rt pool envRaw decl outErr declV m)
    (hPipeExt : ∀ (st : BitVec 64) (lps : List LkName) (lkIt : LkInductiveType) (m43 : Mem 64),
      (∃ np, declV = .inductDecl lps np [lkIt] false ∧
        np ≤ 16 ∧ loadVal m43 i64 (st + 48#64) = some (BitVec.ofNat 64 np)) →
      lps.Nodup → V2IndObsWireSt0 env lkenv rt pool st lps lkIt m43 →
      v2AdPipeline Γc st rt envRaw outErr Q m43 →
      v2AdPipeline Γc st rt envRaw outErr (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) m43)
    (hPre : v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m Q
      (fun _ _ _ _ => False)) :
    v2AdAddInductiveSpec Γc (tcCtx, rt, pool, envRaw, decl, outErr, ()) m
      (fun r m' => Q r m' ∧ (r.1 = 0#32 → PRes)) (fun _ _ _ _ => False) := by
  let Γ' := pp_npHdrEnv Γc declV
  have hSub : v2EnvSub Γ' Γc := fun f as bs xs mx Qx Xx h => by
    dsimp only [Γ', pp_npHdrEnv] at h
    by_cases hf : f = "lk_v2_ind_check_type" ∧ as = [i64] ∧ bs = [i32]
    · rw [dite_eq_left hf] at h; exact h.2
    · rw [dite_eq_right hf] at h; exact h
  have hNgenKf' : Γ'.Has "lk_ngen_init_kernel_fresh" v2ObsWireNgenInitKfSpec :=
    fun xs mx Qx Xx h => by
      dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_right (by intro hc; cases hc.1)]
      exact hNgenKf xs mx Qx Xx h
  have hRes' := v2ObsWire_header_walk_decl (pp_npHdrEnv_callees hCal) hNgenKf' hEntry
    (fun st lps lkIt m43 ⟨np, hDecl⟩ hNd hSt0 hPipe' => by
      unfold v2AdPipeline at hPipe' ⊢
      obtain ⟨Qp, hQp', hkp'⟩ := hPipe'
      dsimp only [Γ', pp_npHdrEnv] at hQp'; rw [dite_eq_left ⟨rfl, rfl, rfl⟩] at hQp'
      obtain ⟨hNpAll, hQp⟩ := hQp'
      obtain ⟨hNpLe, hLoad⟩ := hNpAll lps np [lkIt] false hDecl
      have hPipeReal : v2AdPipeline Γc st rt envRaw outErr Q m43 :=
        ⟨Qp, hQp, fun r m1 hp =>
          pp_v2AdStage2_sub (fun f as bs xs mx Qx Xx _ h => hSub f as bs xs mx Qx Xx h)
            (hkp' r m1 hp)⟩
      obtain ⟨Qout, hQout, hkout⟩ := hPipeExt st lps lkIt m43 ⟨np, hDecl, hNpLe, hLoad⟩ hNd hSt0
        hPipeReal
      refine ⟨Qout, ?_, fun r m1 hp =>
        pp_v2AdStage2_sub (fun f as bs xs mx Qx Xx hne h => by
          dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_right (fun hc => hne hc.1)]; exact h)
          (hkout r m1 hp)⟩
      dsimp only [Γ', pp_npHdrEnv]; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact ⟨hNpAll, hQout⟩)
    (pp_header_lift_np hCal hEntry.1 hPre)
  exact pp_v2AdAddInd_mono hSub hRes'

end

#assert_std3 v2IndSem_hasTypeB_to_hasTypeSynB
#assert_std3 v2IndSem_tyEquiv_poly
#assert_std3 v2IndSem_ctorFields_castB_to_wfb_polyProp
#assert_std3 v2IndSem_fieldSorts_le8_polyProp
#assert_std3 v2IndSem_ctx_strengthen_isDefEqB
#assert_std3 v2IndSem_dummyLvl_poly
#assert_std3 v2IndSem_header_walk_np_decl

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropMeta
