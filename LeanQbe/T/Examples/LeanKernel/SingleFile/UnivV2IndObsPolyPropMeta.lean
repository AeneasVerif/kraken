/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsSemCloseTdOk
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepInd
import LeanQbe.T.Native.Std3Guard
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

open Core.Spec Env.Spec Env.Decl
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.ModelCastBase
open LeanQbe.T.Examples.LeanKernel.Spec.Consistency
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open UnivMetaCicDepth UnivMetaCrNormEnc UnivMetaCrNormGlue UnivMetaCrNormSoundBase
open UnivMetaCrNormSound UnivMetaCrNormCastBase UnivMetaCrNormTop
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivGEnvIndBase UnivGEnvIndDecl
open UnivV2SimpleIndExtractTop (v2Stage1CheckOk)
open UnivV2IndObsStage3Base (V2IndObsCtorFieldsWFCastB v2Stage3CheckOkCastB)
open UnivV2IndObsDischargeL1 (v2Obs_vLevelOfNat v2Obs_castB_sort_to_hasTypeB
  v2Obs_castB_sort_to_hasTypeB_ex)
open UnivV2IndObsStage13SemProps (v2Obs_vLevel_wf0_equiv_ofNat)
open UnivV2IndObsSemCloseTdOk (v2IndSem_fieldSorts_le8_of_nonZero)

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

#assert_std3 v2IndSem_hasTypeB_to_hasTypeSynB
#assert_std3 v2IndSem_tyEquiv_poly
#assert_std3 v2IndSem_ctorFields_castB_to_wfb_polyProp
#assert_std3 v2IndSem_fieldSorts_le8_polyProp
#assert_std3 v2IndSem_ctx_strengthen_isDefEqB
#assert_std3 v2IndSem_dummyLvl_poly

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2IndObsPolyPropMeta
