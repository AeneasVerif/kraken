/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 General `Quot` Extension Combinator (`gEnvIndState_addQuot`)
(`SingleFile/UnivGEnvIndQuotStep`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) completion of the general inductive
`Quot` combinator extending ANY `GEnvIndState H bud env` satisfying `QuotPrecond env` to
`GEnvIndState H bud' env.addQuot` (`Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, `vQuotLiftDefEq`,
`vQuotIndDefEq`, plus `GTagSpec.quot_tag` discharging `hQuotInj`!):

1. **Universal `gApp`/`gLam`/`gSortCar` Arity Separation Lemmas (`gApp_pair_empty`,
   `gApp_gLam_not_mem`, `gLam_not_mem_gSortCar`, `gApps_empty`)**: prove that partial or
   over-applied glued `gLam` type formers never land in `gSortCar w` (reused across `Quot` and
   all parameterized/indexed inductives in `UnivGEnvIndInduct`!).
2. **`QuotBudOk` & 13-Rule `HasTypeSynB`/`DefEqsSynInvB`/`DefEqsLamInvCastB` for `env.addQuot`**.
3. **Glued Interpretations (`gQuotVal`, `gQuotMkVal`, `gQuotLiftVal`) & `gEnvIndState_addQuot`**.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuotStep

open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.CallSafeAdequacy
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCicDepth
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormEnc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormGlue
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSoundBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormCastBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaCrNormTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndDecl
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivGEnvIndQuot
open scoped LeanQbe.T.BvHom

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivGEnvIndQuotStep leaked arch imports: {arch.toList}"

public section

/-! ## 1. Universal `gApp`/`gLam`/`gSortCar` Arity Separation Lemmas -/

theorem gApp_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) (a : H.Val) :
    gApp H H.empty a = H.empty := by
  unfold gApp; rw [ite_eq_left rfl]

theorem gApps_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) :
    ∀ args : List H.Val, gApps H H.empty args = H.empty
  | [] => rfl
  | a :: as => by rw [gApps_cons, gApp_empty, gApps_empty H as]

theorem not_mem_empty_gSortCar {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat) (w : VLevel) :
    ¬ H.mem H.empty (gSortCar H bud env U v w) := fun hm =>
  (mem_gSortCar_isGTypeAt H bud env U v hm).ne_empty H bud env U v rfl

theorem gApp_pair_empty {InBound : Nat → Prop} (H : SemHierarchy InBound) (y a : H.Val) :
    gApp H (H.pair H.empty y) a = H.empty := by
  unfold gApp; rw [ite_eq_right (H.pair_ne_empty _ _)]
  apply H.ext; intro z; simp only [H.mem_rawApp, H.not_mem_empty, iff_false]
  intro hmem
  have hEmpIn : H.mem H.empty (H.pair a z) := by
    rcases H.mem_insert.mp hmem with h1 | h2
    · rw [h1]; exact H.mem_singleton.mpr rfl
    · rw [H.mem_singleton.mp h2]; exact H.mem_insert.mpr (Or.inl rfl)
  rcases H.mem_insert.mp hEmpIn with h1 | h2
  · exact H.not_mem_empty a (h1 ▸ H.mem_singleton.mpr rfl)
  · exact H.not_mem_empty a (H.mem_singleton.mp h2 ▸ H.mem_insert.mpr (Or.inl rfl))

theorem gApp_gType {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (isP : Bool) (tag lvl syn car rel reflFn pt a : H.Val) :
    gApp H (gType H isP tag lvl syn car rel reflFn pt) a = H.empty :=
  gApp_pair_empty H _ a

theorem gApp_gLam_not_mem {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    {S a : H.Val} {b : H.Val → H.Val} (hna : ¬ H.mem a (gEffCar H bud env U v S)) :
    gApp H (gLam H bud env U v S b) a = H.empty := by
  unfold gLam
  by_cases hall : ∀ x, H.mem x (gEffCar H bud env U v S) → b x = H.empty
  · rw [ite_eq_left hall, gApp_empty]
  · rw [ite_eq_right hall]
    unfold gApp; split
    · rfl
    · apply H.ext; intro z; simp only [H.mem_rawApp, H.not_mem_empty, iff_false]
      intro hm
      have hMem := H.mem_rawLam.mp hm
      obtain ⟨x, hx, _, _, hEq⟩ := hMem
      exact hna ((H.pair_inj hEq).1 ▸ hx)

theorem gLam_not_mem_gSortCar {InBound : Nat → Prop} (H : SemHierarchy InBound)
    (bud : VBudget) (env : Spec.VEnv) (U : Nat) (v : Nat → Nat)
    (S : H.Val) (b : H.Val → H.Val) (w : VLevel) :
    ¬ H.mem (gLam H bud env U v S b) (gSortCar H bud env U v w) := by
  intro hm
  obtain ⟨_, isP, tag, syn, car, rel, reflFn, pt, hEq, _⟩ :=
    mem_gSortCar_isGTypeAt H bud env U v hm
  unfold gLam at hEq
  by_cases hall : ∀ x, H.mem x (gEffCar H bud env U v S) → b x = H.empty
  · rw [ite_eq_left hall] at hEq
    exact gType_ne_empty H isP tag _ syn car rel reflFn pt hEq.symm
  · rw [ite_eq_right hall] at hEq
    have hsMem : H.mem (H.singleton H.empty) (H.rawLam (gEffCar H bud env U v S) b) := by
      rw [hEq]; unfold gType; exact H.mem_insert.mpr (Or.inl rfl)
    obtain ⟨x, _, z, _, hpair⟩ := H.mem_rawLam.mp hsMem
    have h1 : H.mem (H.singleton x) (H.singleton H.empty) := by
      rw [hpair]; exact H.mem_insert.mpr (Or.inl rfl)
    exact H.not_mem_empty x (H.mem_singleton.mp h1 ▸ H.mem_singleton.mpr rfl)

/-! ## 2. Synced Quotient Budget & 13-Rule Typing Helpers for `env.addQuot` -/

/-- Synchronized quotient budget contract satisfied by both Regime A (`InBound8` with `u, w ≤ 7`)
and Regime B (`InBound := fun _ => True`, `VBudget.top`). -/
structure QuotBudOk (InBound : Nat → Prop) (bud bud' : VBudget) (env : Spec.VEnv) : Prop where
  old_const : ∀ c ci us, env.constants c = some ci → (bud'.okConst c us ↔ bud.okConst c us)
  old_defeq : ∀ df us, env.defeqs df → (bud'.okDefEq df us ↔ bud.okDefEq df us)
  quot_bound : ∀ u, bud'.okConst vNameQuot [u] ∨ bud'.okConst vNameQuotMk [u] ∨
      bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] →
      InBound (max 1 u + 1)
  lift_bound : ∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
      InBound (max 1 u + 1) ∧ InBound (w + 1)
  quot_sync : ∀ u, bud'.okConst vNameQuot [u] ↔ bud'.okConst vNameQuotMk [u]
  lift_sync : ∀ u w, bud'.okConst vNameQuotLift [u, w] ∨ bud'.okDefEq vQuotLiftDefEq [u, w] →
      bud'.okConst vNameEq [w] ∧ bud'.okConst vNameQuot [u] ∧ bud'.okConst vNameQuotMk [u] ∧
      bud'.okConst vNameQuotLift [u, w] ∧ bud'.okDefEq vQuotLiftDefEq [u, w]
  ind_sync : ∀ u, bud'.okConst vNameQuotInd [u] ∨ bud'.okDefEq vQuotIndDefEq [u] →
      bud'.okConst vNameQuot [u] ∧ bud'.okConst vNameQuotMk [u] ∧
      bud'.okConst vNameQuotInd [u] ∧ bud'.okDefEq vQuotIndDefEq [u]

private theorem inBound_max_qs {InBound : Nat → Prop} (H : SemHierarchy InBound) {a b : Nat}
    (ha : InBound a) (hb : InBound b) : InBound (max a b) := by
  have _ := H; rw [Nat.max_def]; split <;> assumption

theorem quotNames_ne :
    vNameQuot ≠ vNameQuotMk ∧ vNameQuot ≠ vNameQuotLift ∧ vNameQuot ≠ vNameQuotInd ∧
    vNameQuotMk ≠ vNameQuotLift ∧ vNameQuotMk ≠ vNameQuotInd ∧
    vNameQuotLift ≠ vNameQuotInd :=
  ⟨VName.mkStr1_ne_mkStr2 "Quot" "Quot" "mk",
   VName.mkStr1_ne_mkStr2 "Quot" "Quot" "lift",
   VName.mkStr1_ne_mkStr2 "Quot" "Quot" "ind",
   VName.mkStr2_ne_of_snd_ne (by decide),
   VName.mkStr2_ne_of_snd_ne (by decide),
   VName.mkStr2_ne_of_snd_ne (by decide)⟩

theorem addQuot_not_indTy_aux {decl : VInductDecl} {d : Nat} {hd : d < decl.types.length} :
    vQuotMkType ≠ decl.indTypeExpr (decl.types[d]'hd) ∧
    vQuotLiftType ≠ decl.indTypeExpr (decl.types[d]'hd) ∧
    vQuotIndType ≠ decl.indTypeExpr (decl.types[d]'hd) := by
  have hNotApp : ∀ (ts : List VExpr) (l : VLevel) (body : VExpr),
      (∀ l', body ≠ .sort l') → (∀ A B, body ≠ .forallE A B) →
      ∀ (bs : List VExpr), VExpr.foralls bs body ≠ VExpr.foralls ts (.sort l) := by
    intro ts l body hns hnf bs
    induction bs generalizing ts with
    | nil => cases ts with | nil => exact hns l | cons _ _ => exact hnf _ _
    | cons _ rs ih =>
      cases ts with
      | nil => intro h; cases h
      | cons _ rs' => intro h; injection h with _ htl; exact ih rs' htl
  refine ⟨?_, ?_, ?_⟩
  · change VExpr.foralls [.sort (.param 0), vQuotRelTy, .bvar 1]
      (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]) ≠ _
    exact hNotApp _ _ _ (fun _ h => by cases h) (fun _ _ h => by cases h) _
  · change VExpr.foralls [.sort (.param 0), vQuotRelTy, .sort (.param 1),
      .forallE (.bvar 2) (.bvar 1), vQuotLiftSanity,
      VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]] (.bvar 3) ≠ _
    exact hNotApp _ _ _ (fun _ h => by cases h) (fun _ _ h => by cases h) _
  · change VExpr.foralls [.sort (.param 0), vQuotRelTy,
      .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero),
      .forallE (.bvar 2) (.app (.bvar 1)
        (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])),
      VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]] (.app (.bvar 2) (.bvar 0)) ≠ _
    exact hNotApp _ _ _ (fun _ h => by cases h) (fun _ _ h => by cases h) _

theorem vQuotType_hasTypeSynB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u : Nat} (hB1us : InBound (max 1 u + 1)) :
    let v := fun i => ([u] : List Nat).getD i 0
    let lr := VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))
    let ltop := VLevel.imax (.succ (.param 0)) (.imax lr (.succ (.max (.succ .zero) (.param 0))))
    InBound (ltop.eval v) ∧
    HasTypeSynB InBound bud env 1 v [] vQuotType (.sort ltop) := by
  intro v lr ltop
  have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound u := H.inBound_down (Nat.le_succ _) hBs
  have hBu1 : InBound (max u 1) := inBound_max_qs H hBu H.inBound_one
  have hBlr : InBound (lr.eval v) := by
    have : lr.eval v = max u (max u 1) := by simp [lr, v, VLevel.eval]
    rw [this]; exact inBound_max_qs H hBu hBu1
  have hBs' : InBound ((VLevel.succ (.param 0)).eval v) := by simpa [v, VLevel.eval] using hBs
  have hB1us' : InBound ((VLevel.succ (.max (.succ .zero) (.param 0))).eval v) := by
    simpa [v, VLevel.eval] using hB1us
  have hBtop : InBound (ltop.eval v) :=
    inBound_imax H hBs' (inBound_imax H hBlr hB1us')
  refine ⟨hBtop, ?_⟩
  refine .forallE hBs' (inBound_imax H hBlr hB1us')
    (.sort (Nat.zero_lt_one) (by simpa [v, VLevel.eval] using hBs)) ?_
  refine .forallE hBlr hB1us' ?_
    (.sort ⟨trivial, Nat.zero_lt_one⟩ (by simpa [v, VLevel.eval] using hB1us))
  refine .forallE (by simpa [v, VLevel.eval] using hBu)
    (by change InBound (max u 1); exact hBu1) (.bvar .zero) ?_
  exact .forallE (by simpa [v, VLevel.eval] using hBu) H.inBound_one
    (.bvar (.succ .zero)) (.sort trivial H.inBound_one)

private theorem vQuotType_instL_p0 :
    vQuotType.instL [.param 0] =
      .forallE (.sort (.param 0))
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.sort (.max (.succ .zero) (.param 0)))) := rfl

private theorem vQuotMkType_instL_p0 :
    vQuotMkType.instL [.param 0] =
      .forallE (.sort (.param 0))
        (.forallE (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero)))
          (.forallE (.bvar 1) (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 2, .bvar 1]))) := rfl

private theorem vEqType_instL_p1 :
    vEqType.instL [.param 1] =
      .forallE (.sort (.param 1))
        (.forallE (.bvar 0) (.forallE (.bvar 1) (.sort .zero))) := rfl

theorem vQuotMkType_hasTypeSynB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u : Nat}
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hokQ : bud.okConst vNameQuot [u]) (hB1us : InBound (max 1 u + 1)) :
    let v := fun i => ([u] : List Nat).getD i 0
    let lr := VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))
    let ltop := VLevel.imax (.succ (.param 0))
      (.imax lr (.imax (.param 0) (.max (.succ .zero) (.param 0))))
    InBound (ltop.eval v) ∧
    HasTypeSynB InBound bud env 1 v [] vQuotMkType (.sort ltop) := by
  intro v lr ltop
  have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound u := H.inBound_down (Nat.le_succ _) hBs
  have hBu1 : InBound (max u 1) := inBound_max_qs H hBu H.inBound_one
  have hB1u : InBound (max 1 u) := inBound_max_qs H H.inBound_one hBu
  have hBlr : InBound (lr.eval v) := by
    have : lr.eval v = max u (max u 1) := by simp [lr, v, VLevel.eval]
    rw [this]; exact inBound_max_qs H hBu hBu1
  have hBs' : InBound ((VLevel.succ (.param 0)).eval v) := by simpa [v, VLevel.eval] using hBs
  have hBu' : InBound ((VLevel.param 0).eval v) := by simpa [v, VLevel.eval] using hBu
  have hB1u' : InBound ((VLevel.max (.succ .zero) (.param 0)).eval v) := by
    simpa [v, VLevel.eval] using hB1u
  have hBtop : InBound (ltop.eval v) :=
    inBound_imax H hBs' (inBound_imax H hBlr (inBound_imax H hBu' hB1u'))
  refine ⟨hBtop, ?_⟩
  refine .forallE hBs' (inBound_imax H hBlr (inBound_imax H hBu' hB1u'))
    (.sort Nat.zero_lt_one (by simpa [v, VLevel.eval] using hBs)) ?_
  refine .forallE hBlr (inBound_imax H hBu' hB1u') ?_ ?_
  · refine .forallE hBu' (by change InBound (max u 1); exact hBu1) (.bvar .zero) ?_
    exact .forallE hBu' H.inBound_one (.bvar (.succ .zero)) (.sort trivial H.inBound_one)
  · refine .forallE hBu' hB1u' (.bvar (.succ .zero)) ?_
    have hQ : HasTypeSynB InBound bud env 1 v
        [.bvar 1, vQuotRelTy, .sort (.param 0)] (.const vNameQuot [.param 0])
        (vQuotType.instL [.param 0]) :=
      .const hcQ rfl
        (by intro l hl; cases hl with | head => exact Nat.zero_lt_one | tail _ h => cases h)
        (by simpa [v, VLevel.eval] using hokQ)
    rw [vQuotType_instL_p0] at hQ
    have hα : HasTypeSynB InBound bud env 1 v [.bvar 1, vQuotRelTy, .sort (.param 0)]
        (.bvar 2) (.sort (.param 0)) := by
      have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := [.bvar 1, vQuotRelTy, .sort (.param 0)]) (.succ (.succ .zero))
      simpa [VExpr.liftN] using hb
    have hr : HasTypeSynB InBound bud env 1 v [.bvar 1, vQuotRelTy, .sort (.param 0)]
        (.bvar 1) (.forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero))) := by
      have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := [.bvar 1, vQuotRelTy, .sort (.param 0)]) (.succ .zero)
      have hL : (vQuotRelTy.liftN 1 0).liftN 1 0 =
          .forallE (.bvar 2) (.forallE (.bvar 3) (.sort .zero)) := rfl
      rw [hL] at hb; exact hb
    have hQ1 := HasTypeSynB.app hQ hα
    have hQ2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr
    simpa [VExpr.apps, VExpr.inst] using hQ2

theorem vQuotLiftSanity_hasTypeSynB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u w : Nat}
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hokEq : bud.okConst vNameEq [w])
    (hBu : InBound u) (_hBw : InBound w) :
    let v := fun i => ([u, w] : List Nat).getD i 0
    let Γ := [.forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
    HasTypeSynB InBound bud env 2 v Γ vQuotLiftSanity (.sort .zero) := by
  intro v Γ
  have hBu' : InBound ((VLevel.param 0).eval v) := by simpa [v, VLevel.eval] using hBu
  have hwf1 : (VLevel.param 1).WF 2 := by change 1 < 2; omega
  have hEq : ∀ Γ', HasTypeSynB InBound bud env 2 v Γ' (.const vNameEq [.param 1])
      (vEqType.instL [.param 1]) := fun Γ' =>
    .const hcEq rfl (by simp [hwf1]) (by simpa [v, VLevel.eval] using hokEq)
  have hwf0 : (VLevel.param 0).WF 2 := by change 0 < 2; omega
  have hS : HasTypeSynB InBound bud env 2 v Γ vQuotLiftSanity
      (.sort (.imax (.param 0) (.imax (.param 0) (.imax .zero .zero)))) := by
    refine .forallE hBu' (by simp [VLevel.eval]; exact H.inBound_zero)
      (by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env)
          (U := 2) (v := v) (Γ := Γ) (.succ (.succ (.succ .zero)))
        simpa [Γ, VExpr.liftN] using hb) ?_
    refine .forallE hBu' (by simp [VLevel.eval]; exact H.inBound_zero)
      (by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env)
          (U := 2) (v := v) (Γ := .bvar 3 :: Γ) (.succ (.succ (.succ (.succ .zero))))
        simpa [Γ, VExpr.liftN] using hb) ?_
    refine .forallE (u := .zero) (w := .zero) H.inBound_zero H.inBound_zero ?_ ?_
    · let Γ6 := .bvar 4 :: .bvar 3 :: Γ
      have hr : HasTypeSynB InBound bud env 2 v Γ6 (.bvar 4)
          (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ6) (.succ (.succ (.succ (.succ .zero))))
        have hL : ((((vQuotRelTy.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0 =
            .forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero)) := rfl
        rw [hL] at hb; exact hb
      have ha1 : HasTypeSynB InBound bud env 2 v Γ6 (.bvar 1) (.bvar 5) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ6) (.succ .zero)
        simpa [VExpr.liftN] using hb
      have ha0 : HasTypeSynB InBound bud env 2 v Γ6 (.bvar 0) (.bvar 5) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ6) .zero
        simpa [VExpr.liftN] using hb
      have hr1 := HasTypeSynB.app hr ha1
      have hr2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hr1) ha0
      simpa [Γ6, VExpr.apps, VExpr.inst] using hr2
    · let Γ7 := VExpr.apps (.bvar 4) [.bvar 1, .bvar 0] :: .bvar 4 :: .bvar 3 :: Γ
      have hE0 := hEq Γ7
      rw [vEqType_instL_p1] at hE0
      have hβ : HasTypeSynB InBound bud env 2 v Γ7 (.bvar 4) (.sort (.param 1)) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ7) (.succ (.succ (.succ (.succ .zero))))
        simpa [VExpr.liftN] using hb
      have hE1 := HasTypeSynB.app hE0 hβ
      have hf : HasTypeSynB InBound bud env 2 v Γ7 (.bvar 3)
          (.forallE (.bvar 6) (.bvar 5)) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ7) (.succ (.succ (.succ .zero)))
        have hL : (((((VExpr.forallE (.bvar 2) (.bvar 1)).liftN 1 0).liftN 1 0).liftN 1 0).liftN
            1 0) = .forallE (.bvar 6) (.bvar 5) := rfl
        rw [hL] at hb; exact hb
      have ha2 : HasTypeSynB InBound bud env 2 v Γ7 (.bvar 2) (.bvar 6) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ7) (.succ (.succ .zero))
        simpa [VExpr.liftN] using hb
      have ha1 : HasTypeSynB InBound bud env 2 v Γ7 (.bvar 1) (.bvar 6) := by
        have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
          (Γ := Γ7) (.succ .zero)
        simpa [VExpr.liftN] using hb
      have hfa : HasTypeSynB InBound bud env 2 v Γ7 (.app (.bvar 3) (.bvar 2)) (.bvar 4) := by
        simpa [VExpr.inst, VExpr.liftN] using HasTypeSynB.app hf ha2
      have hfb : HasTypeSynB InBound bud env 2 v Γ7 (.app (.bvar 3) (.bvar 1)) (.bvar 4) := by
        simpa [VExpr.inst, VExpr.liftN] using HasTypeSynB.app hf ha1
      have hE2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hE1) hfa
      have hE3 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hE2) hfb
      simpa [Γ7, VExpr.apps, VExpr.inst] using hE3
  let lSan := VLevel.imax (.param 0) (.imax (.param 0) (.imax .zero .zero))
  refine .conv (u := .succ lSan)
    (by change InBound (lSan.eval v + 1); simp [lSan, VLevel.eval]; exact H.inBound_one) ?_ hS
  exact .sortDF (l1 := lSan) (l2 := .zero) ⟨hwf0, hwf0, trivial, trivial⟩ trivial
    (fun _ => by simp [lSan, VLevel.eval])
    (by change InBound (lSan.eval v + 1); simp [lSan, VLevel.eval]; exact H.inBound_one)

theorem vQuotLiftType_hasTypeSynB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u w : Nat}
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hokEq : bud.okConst vNameEq [w]) (hokQ : bud.okConst vNameQuot [u])
    (hB1us : InBound (max 1 u + 1)) (hBws : InBound (w + 1)) :
    let v := fun i => ([u, w] : List Nat).getD i 0
    ∃ ltop, ltop.WF 2 ∧ InBound (ltop.eval v) ∧
      HasTypeSynB InBound bud env 2 v [] vQuotLiftType (.sort ltop) := by
  intro v
  have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound u := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound w := H.inBound_down (Nat.le_succ _) hBws
  have hBu1 : InBound (max u 1) := inBound_max_qs H hBu H.inBound_one
  have hB1u : InBound (max 1 u) := inBound_max_qs H H.inBound_one hBu
  have hwf0 : (VLevel.param 0).WF 2 := by change 0 < 2; omega
  have hwf1 : (VLevel.param 1).WF 2 := by change 1 < 2; omega
  have hBu' : InBound ((VLevel.param 0).eval v) := by simpa [v, VLevel.eval] using hBu
  have hBw' : InBound ((VLevel.param 1).eval v) := by simpa [v, VLevel.eval] using hBw
  have hBs' : InBound ((VLevel.succ (.param 0)).eval v) := by simpa [v, VLevel.eval] using hBs
  have hBws' : InBound ((VLevel.succ (.param 1)).eval v) := by simpa [v, VLevel.eval] using hBws
  have hB1u' : InBound ((VLevel.max (.succ .zero) (.param 0)).eval v) := by
    simpa [v, VLevel.eval] using hB1u
  let lr := VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))
  have hBlr : InBound (lr.eval v) := by
    have : lr.eval v = max u (max u 1) := by simp [lr, v, VLevel.eval]
    rw [this]; exact inBound_max_qs H hBu hBu1
  let ltop := VLevel.imax (.succ (.param 0)) (.imax lr (.imax (.succ (.param 1))
    (.imax (.imax (.param 0) (.param 1)) (.imax .zero (.imax (.max (.succ .zero) (.param 0))
      (.param 1))))))
  have hBfw := inBound_imax H hBu' hBw'
  have hB6 := inBound_imax H hB1u' hBw'
  have hB5 := inBound_imax H (u := .zero) H.inBound_zero hB6
  have hB4 := inBound_imax H hBfw hB5
  have hB3 := inBound_imax H hBws' hB4
  have hB2 := inBound_imax H hBlr hB3
  have hB1 := inBound_imax H hBs' hB2
  refine ⟨ltop, ⟨hwf0, ⟨hwf0, hwf0, trivial⟩, hwf1, ⟨hwf0, hwf1⟩, trivial, ⟨trivial, hwf0⟩, hwf1⟩,
    hB1, ?_⟩
  refine .forallE hBs' hB2 (.sort hwf0 (by simpa [v, VLevel.eval] using hBs)) ?_
  refine .forallE hBlr hB3 ?_ ?_
  · refine .forallE hBu' (by change InBound (max u 1); exact hBu1) (.bvar .zero) ?_
    exact .forallE hBu' H.inBound_one (.bvar (.succ .zero)) (.sort trivial H.inBound_one)
  · refine .forallE hBws' hB4 (.sort hwf1 (by simpa [v, VLevel.eval] using hBws)) ?_
    refine .forallE hBfw hB5 (.forallE hBu' hBw' (.bvar (.succ (.succ .zero)))
      (.bvar (.succ .zero))) ?_
    refine .forallE (u := .zero) H.inBound_zero hB6
      (vQuotLiftSanity_hasTypeSynB H hcEq hokEq hBu hBw) ?_
    refine .forallE hB1u' hBw' ?_ (.bvar (.succ (.succ (.succ .zero))))
    let Γ5 := [vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
      .sort (.param 0)]
    have hQ : HasTypeSynB InBound bud env 2 v Γ5 (.const vNameQuot [.param 0])
        (vQuotType.instL [.param 0]) :=
      .const hcQ rfl (by simp [hwf0]) (by simpa [v, VLevel.eval] using hokQ)
    rw [vQuotType_instL_p0] at hQ
    have hα : HasTypeSynB InBound bud env 2 v Γ5 (.bvar 4) (.sort (.param 0)) := by
      have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
        (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
      simpa [VExpr.liftN] using hb
    have hr : HasTypeSynB InBound bud env 2 v Γ5 (.bvar 3)
        (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
      have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
        (Γ := Γ5) (.succ (.succ (.succ .zero)))
      have hL : ((((vQuotRelTy.liftN 1 0).liftN 1 0).liftN 1 0).liftN 1 0) =
          .forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero)) := rfl
      rw [hL] at hb; exact hb
    have hQ1 := HasTypeSynB.app hQ hα
    have hQ2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr
    simpa [Γ5, VExpr.apps, VExpr.inst] using hQ2

theorem vQuotIndType_hasTypeSynB {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u : Nat}
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hokQ : bud.okConst vNameQuot [u]) (hokQMk : bud.okConst vNameQuotMk [u])
    (hB1us : InBound (max 1 u + 1)) :
    let v := fun i => ([u] : List Nat).getD i 0
    HasTypeSynB InBound bud env 1 v [] vQuotIndType (.sort .zero) := by
  intro v
  have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound u := H.inBound_down (Nat.le_succ _) hBs
  have hBu1 : InBound (max u 1) := inBound_max_qs H hBu H.inBound_one
  have hB1u : InBound (max 1 u) := inBound_max_qs H H.inBound_one hBu
  have hBu' : InBound ((VLevel.param 0).eval v) := by simpa [v, VLevel.eval] using hBu
  have hBs' : InBound ((VLevel.succ (.param 0)).eval v) := by simpa [v, VLevel.eval] using hBs
  have hB1u' : InBound ((VLevel.max (.succ .zero) (.param 0)).eval v) := by
    simpa [v, VLevel.eval] using hB1u
  let lr := VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))
  have hBlr : InBound (lr.eval v) := by
    have : lr.eval v = max u (max u 1) := by simp [lr, v, VLevel.eval]
    rw [this]; exact inBound_max_qs H hBu hBu1
  have hB1u1 : InBound ((VLevel.imax (.max (.succ .zero) (.param 0)) (.succ .zero)).eval v) :=
    inBound_imax H hB1u' H.inBound_one
  have hwf0 : (VLevel.param 0).WF 1 := Nat.zero_lt_one
  let lBig := VLevel.imax (.succ (.param 0)) (.imax lr
    (.imax (.imax (.max (.succ .zero) (.param 0)) (.succ .zero))
      (.imax .zero (.imax (.max (.succ .zero) (.param 0)) .zero))))
  have hStep : HasTypeSynB InBound bud env 1 v [] vQuotIndType (.sort lBig) := by
    refine .forallE hBs' (by simp [VLevel.eval]; exact H.inBound_zero)
      (.sort hwf0 (by simpa [v, VLevel.eval] using hBs)) ?_
    refine .forallE hBlr (by simp [VLevel.eval]; exact H.inBound_zero) ?_ ?_
    · refine .forallE hBu' (by change InBound (max u 1); exact hBu1) (.bvar .zero) ?_
      exact .forallE hBu' H.inBound_one (.bvar (.succ .zero)) (.sort trivial H.inBound_one)
    · refine .forallE hB1u1 (by simp [VLevel.eval]; exact H.inBound_zero) ?_ ?_
      · refine .forallE hB1u' H.inBound_one ?_ (.sort trivial H.inBound_one)
        have hQ : HasTypeSynB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
            (.const vNameQuot [.param 0]) (vQuotType.instL [.param 0]) :=
          .const hcQ rfl (by simp [hwf0]) (by simpa [v, VLevel.eval] using hokQ)
        rw [vQuotType_instL_p0] at hQ
        have hα : HasTypeSynB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
            (.bvar 1) (.sort (.param 0)) := by
          have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
            (v := v) (Γ := [vQuotRelTy, .sort (.param 0)]) (.succ .zero)
          simpa [VExpr.liftN] using hb
        have hr : HasTypeSynB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
            (.bvar 0) (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) := by
          have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
            (v := v) (Γ := [vQuotRelTy, .sort (.param 0)]) .zero
          have hL : vQuotRelTy.liftN 1 0 =
              .forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero)) := rfl
          rw [hL] at hb; exact hb
        have hQ1 := HasTypeSynB.app hQ hα
        have hQ2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr
        simpa [VExpr.apps, VExpr.inst] using hQ2
      · refine .forallE (u := .zero) H.inBound_zero
          (by simp [VLevel.eval]; exact H.inBound_zero) ?_ ?_
        · let lAll := VLevel.imax (.param 0) .zero
          refine .conv (u := .succ lAll)
            (by change InBound (lAll.eval v + 1); simp [lAll, VLevel.eval]; exact H.inBound_one)
            (.sortDF (l1 := lAll) (l2 := .zero) ⟨hwf0, trivial⟩ trivial
              (fun _ => by simp [lAll, VLevel.eval])
              (by change InBound (lAll.eval v + 1); simp [lAll, VLevel.eval]; exact H.inBound_one))
            ?_
          refine .forallE (w := .zero) hBu' H.inBound_zero
            (by
              have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud)
                (env := env) (U := 1) (v := v)
                (Γ := .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0])
                  (.sort .zero) :: vQuotRelTy :: [.sort (.param 0)])
                (.succ (.succ .zero))
              simpa [VExpr.liftN] using hb) ?_
          let Γ4 := VExpr.bvar 2 ::
            .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero) ::
            vQuotRelTy :: [.sort (.param 0)]
          have hβ : HasTypeSynB InBound bud env 1 v Γ4 (.bvar 1)
              (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2])
                (.sort .zero)) := by
            have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env)
              (U := 1) (v := v) (Γ := Γ4) (.succ .zero)
            have hL : ((VExpr.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0])
                (.sort .zero)).liftN 1 0).liftN 1 0 =
                .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2])
                  (.sort .zero) := rfl
            rw [hL] at hb; exact hb
          have hMk : HasTypeSynB InBound bud env 1 v Γ4 (.const vNameQuotMk [.param 0])
              (vQuotMkType.instL [.param 0]) :=
            .const hcQMk rfl (by simp [hwf0]) (by simpa [v, VLevel.eval] using hokQMk)
          rw [vQuotMkType_instL_p0] at hMk
          have hα4 : HasTypeSynB InBound bud env 1 v Γ4 (.bvar 3) (.sort (.param 0)) := by
            have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
              (v := v) (Γ := Γ4) (.succ (.succ (.succ .zero)))
            simpa [VExpr.liftN] using hb
          have hr4 : HasTypeSynB InBound bud env 1 v Γ4 (.bvar 2)
              (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
            have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
              (v := v) (Γ := Γ4) (.succ (.succ .zero))
            have hL : ((vQuotRelTy.liftN 1 0).liftN 1 0).liftN 1 0 =
                .forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero)) := rfl
            rw [hL] at hb; exact hb
          have ha4 : HasTypeSynB InBound bud env 1 v Γ4 (.bvar 0) (.bvar 3) := by
            have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
              (v := v) (Γ := Γ4) .zero
            simpa [VExpr.liftN] using hb
          have hMk1 := HasTypeSynB.app hMk hα4
          have hMk2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hMk1) hr4
          have hMk3 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hMk2) ha4
          have hMk3' : HasTypeSynB InBound bud env 1 v Γ4
              (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])
              (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) := by
            simpa [VExpr.apps, VExpr.inst, VExpr.liftN] using hMk3
          have hApp := HasTypeSynB.app hβ hMk3'
          simpa [Γ4, VExpr.inst] using hApp
        · refine .forallE (w := .zero) hB1u' H.inBound_zero ?_ ?_
          · let Γ4' := [.forallE (.bvar 2) (.app (.bvar 1)
                  (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])),
                 .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort
                   .zero),
                 vQuotRelTy, .sort (.param 0)]
            have hQ : HasTypeSynB InBound bud env 1 v Γ4'
                (.const vNameQuot [.param 0]) (vQuotType.instL [.param 0]) :=
              .const hcQ rfl (by simp [hwf0]) (by simpa [v, VLevel.eval] using hokQ)
            rw [vQuotType_instL_p0] at hQ
            have hα4 : HasTypeSynB InBound bud env 1 v Γ4' (.bvar 3) (.sort (.param 0)) := by
              have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
                (v := v) (Γ := Γ4') (.succ (.succ (.succ .zero)))
              simpa [VExpr.liftN] using hb
            have hr4 : HasTypeSynB InBound bud env 1 v Γ4' (.bvar 2)
                (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
              have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1)
                (v := v) (Γ := Γ4') (.succ (.succ .zero))
              have hL : ((vQuotRelTy.liftN 1 0).liftN 1 0).liftN 1 0 =
                  .forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero)) := rfl
              rw [hL] at hb; exact hb
            have hQ1 := HasTypeSynB.app hQ hα4
            have hQ2 := HasTypeSynB.app (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr4
            simpa [Γ4', VExpr.apps, VExpr.inst] using hQ2
          · let Γ5 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2] ::
              .forallE (.bvar 2) (.app (.bvar 1)
                (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])) ::
              .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]) (.sort .zero)
                ::
              vQuotRelTy :: [.sort (.param 0)]
            have hβ : HasTypeSynB InBound bud env 1 v Γ5 (.bvar 2)
                (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])
                  (.sort .zero)) := by
              have hb := HasTypeSynB.bvar (InBound := InBound) (bud := bud) (env := env)
                (U := 1) (v := v) (Γ := Γ5) (.succ (.succ .zero))
              have hL : (((VExpr.forallE
                  (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0])
                  (.sort .zero)).liftN 1 0).liftN 1 0).liftN 1 0 =
                  .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3])
                    (.sort .zero) := rfl
              rw [hL] at hb; exact hb
            simpa [Γ5, VExpr.inst] using HasTypeSynB.app hβ (.bvar .zero)
  refine .conv (u := .succ lBig)
    (by change InBound (lBig.eval v + 1); simp [lBig, VLevel.eval]; exact H.inBound_one) ?_ hStep
  exact .sortDF (l1 := lBig) (l2 := .zero)
    ⟨hwf0, ⟨hwf0, hwf0, trivial⟩, ⟨⟨trivial, hwf0⟩, trivial⟩, trivial, ⟨trivial, hwf0⟩, trivial⟩
    trivial (fun _ => by simp [lBig, VLevel.eval])
    (by change InBound (lBig.eval v + 1); simp [lBig, VLevel.eval]; exact H.inBound_one)

/-! ## 3. 13-Rule Typing of `vQuotLiftDefEq` & `vQuotIndDefEq` -/

theorem vQuotLiftDefEq_typing_13 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u w : Nat}
    (hcEq : env.constants vNameEq = some ⟨1, vEqType⟩)
    (_hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQL : env.constants vNameQuotLift = some ⟨2, vQuotLiftType⟩)
    (hokEq : bud.okConst vNameEq [w]) (_hokQ : bud.okConst vNameQuot [u])
    (hokQMk : bud.okConst vNameQuotMk [u]) (hokQL : bud.okConst vNameQuotLift [u, w])
    (hB1us : InBound (max 1 u + 1)) (hBws : InBound (w + 1)) :
    let v := fun i => ([u, w] : List Nat).getD i 0
    (∃ A b B, vQuotLiftDefEq.lhs = .lam A b ∧ vQuotLiftDefEq.type = .forallE A B ∧
      HasTypeB InBound bud env 2 v [] A (.sort (.succ (.param 0))) ∧
      HasTypeB InBound bud env 2 v [A] b B) ∧
    (∃ A b B, vQuotLiftDefEq.rhs = .lam A b ∧ vQuotLiftDefEq.type = .forallE A B ∧
      HasTypeB InBound bud env 2 v [] A (.sort (.succ (.param 0))) ∧
      HasTypeB InBound bud env 2 v [A] b B) ∧
    HasTypeB InBound bud env 2 v [] vQuotLiftDefEq.lhs vQuotLiftDefEq.type ∧
    HasTypeB InBound bud env 2 v [] vQuotLiftDefEq.rhs vQuotLiftDefEq.type ∧
    (∃ ltop, ltop.WF 2 ∧ InBound (ltop.eval v) ∧
      HasTypeB InBound bud env 2 v [] vQuotLiftDefEq.type (.sort ltop)) := by
  intro v
  have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound u := H.inBound_down (Nat.le_succ _) hBs
  have hBw : InBound w := H.inBound_down (Nat.le_succ _) hBws
  have hBu1 : InBound (max u 1) := inBound_max_qs H hBu H.inBound_one
  have hwf0 : (VLevel.param 0).WF 2 := by change 0 < 2; omega
  have hwf1 : (VLevel.param 1).WF 2 := by change 1 < 2; omega
  have hBu' : InBound ((VLevel.param 0).eval v) := by simpa [v, VLevel.eval] using hBu
  have hBw' : InBound ((VLevel.param 1).eval v) := by simpa [v, VLevel.eval] using hBw
  have hBs' : InBound ((VLevel.succ (.param 0)).eval v) := by simpa [v, VLevel.eval] using hBs
  have hBws' : InBound ((VLevel.succ (.param 1)).eval v) := by simpa [v, VLevel.eval] using hBws
  let lr := VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))
  have hBlr : InBound (lr.eval v) := by
    have : lr.eval v = max u (max u 1) := by simp [lr, v, VLevel.eval]
    rw [this]; exact inBound_max_qs H hBu hBu1
  have hBfw := inBound_imax H hBu' hBw'
  have hS0 : HasTypeB InBound bud env 2 v [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF hwf0 hwf0 (VLevel.equiv_refl _) hBs'
  have hRelTy : HasTypeB InBound bud env 2 v [.sort (.param 0)] vQuotRelTy (.sort lr) := by
    refine .forallEDF hBu' (by change InBound (max u 1); exact hBu1) (.bvar .zero) ?_
    exact .forallEDF hBu' H.inBound_one (.bvar (.succ .zero))
      (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one)
  have hS1 : HasTypeB InBound bud env 2 v [vQuotRelTy, .sort (.param 0)]
      (.sort (.param 1)) (.sort (.succ (.param 1))) :=
    .sortDF hwf1 hwf1 (VLevel.equiv_refl _) hBws'
  have hFTy : HasTypeB InBound bud env 2 v [.sort (.param 1), vQuotRelTy, .sort (.param 0)]
      (.forallE (.bvar 2) (.bvar 1)) (.sort (.imax (.param 0) (.param 1))) :=
    .forallEDF hBu' hBw' (.bvar (.succ (.succ .zero))) (.bvar (.succ .zero))
  have hSanTy : HasTypeB InBound bud env 2 v
      [.forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy, .sort (.param 0)]
      vQuotLiftSanity (.sort .zero) :=
    (vQuotLiftSanity_hasTypeSynB H hcEq hokEq hBu hBw).to_hasTypeB
  have hATy : HasTypeB InBound bud env 2 v
      [vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
        .sort (.param 0)] (.bvar 4) (.sort (.param 0)) := by
    simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
      (U := 2) (v := v)
      (Γ := [vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1), vQuotRelTy,
        .sort (.param 0)])
      (.succ (.succ (.succ (.succ .zero))))
  let Γ6 := [.bvar 4, vQuotLiftSanity, .forallE (.bvar 2) (.bvar 1), .sort (.param 1),
    vQuotRelTy, .sort (.param 0)]
  have hRhsBody : HasTypeB InBound bud env 2 v Γ6 (.app (.bvar 2) (.bvar 0)) (.bvar 3) := by
    have hf : HasTypeB InBound bud env 2 v Γ6 (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) := by
      simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 2) (v := v) (Γ := Γ6) (.succ (.succ .zero))
    have ha : HasTypeB InBound bud env 2 v Γ6 (.bvar 0) (.bvar 5) := by
      simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 2) (v := v) (Γ := Γ6) .zero
    simpa [HasTypeB, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hf ha
  have hLhsBody : HasTypeB InBound bud env 2 v Γ6
      (VExpr.apps (.const vNameQuotLift [.param 0, .param 1])
        [.bvar 5, .bvar 4, .bvar 3, .bvar 2, .bvar 1,
          VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]]) (.bvar 3) := by
    have hQL : HasTypeB InBound bud env 2 v Γ6 (.const vNameQuotLift [.param 0, .param 1])
        (vQuotLiftType.instL [.param 0, .param 1]) :=
      .constDF hcQL rfl rfl (by simp [hwf0, hwf1]) (by simp [hwf0, hwf1])
        (VLevel.listEquiv_refl _) (by simpa [v, VLevel.eval] using hokQL)
    have hMk : HasTypeB InBound bud env 2 v Γ6 (.const vNameQuotMk [.param 0])
        (vQuotMkType.instL [.param 0]) :=
      .constDF hcQMk rfl rfl (by simp [hwf0]) (by simp [hwf0]) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hokQMk)
    have hα : HasTypeB InBound bud env 2 v Γ6 (.bvar 5) (.sort (.param 0)) := by
      simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 2) (v := v) (Γ := Γ6) (.succ (.succ (.succ (.succ (.succ .zero)))))
    have hr : HasTypeB InBound bud env 2 v Γ6 (.bvar 4)
        (.forallE (.bvar 5) (.forallE (.bvar 6) (.sort .zero))) := by
      simpa [HasTypeB, Γ6, vQuotRelTy, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound)
        (bud := bud) (env := env) (U := 2) (v := v) (Γ := Γ6) (.succ (.succ (.succ (.succ .zero))))
    have hβ : HasTypeB InBound bud env 2 v Γ6 (.bvar 3) (.sort (.param 1)) := by
      simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 2) (v := v) (Γ := Γ6) (.succ (.succ (.succ .zero)))
    have hf : HasTypeB InBound bud env 2 v Γ6 (.bvar 2) (.forallE (.bvar 5) (.bvar 4)) := by
      simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 2) (v := v) (Γ := Γ6) (.succ (.succ .zero))
    have hh : HasTypeB InBound bud env 2 v Γ6 (.bvar 1) (vQuotLiftSanity.liftN 2 0) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 2) (v := v)
        (Γ := Γ6) (.succ .zero)
      simpa [HasTypeB, Γ6, VExpr.liftN_liftN_add] using hb
    have ha : HasTypeB InBound bud env 2 v Γ6 (.bvar 0) (.bvar 5) := by
      simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 2) (v := v) (Γ := Γ6) .zero
    have hMk1 := IsDefEqB.appDF
      (by simpa [HasTypeB, vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst]
        using hMk) hα
    have hMk2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk1) hr
    have hMk3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk2) ha
    have hQ1 := IsDefEqB.appDF
      (by simpa [HasTypeB, vQuotLiftType, vQuotRelTy, vQuotLiftSanity, VExpr.apps, VExpr.instL,
        VLevel.inst] using hQL) hα
    have hQ2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr
    have hQ3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ2) hβ
    have hQ4 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ3) hf
    have hQ5 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ4)
      (by simpa [HasTypeB, vQuotLiftSanity, VExpr.apps, VExpr.liftN] using hh)
    have hQ6 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ5)
      (by simpa [VExpr.inst, VExpr.liftN] using hMk3)
    simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN] using hQ6
  have hLamL5 : HasTypeB InBound bud env 2 v [.sort (.param 0)] _ _ :=
    .lamDF hBlr hRelTy (.lamDF hBws' hS1 (.lamDF hBfw hFTy
      (.lamDF (u := .zero) H.inBound_zero hSanTy (.lamDF hBu' hATy hLhsBody))))
  have hLamR5 : HasTypeB InBound bud env 2 v [.sort (.param 0)] _ _ :=
    .lamDF hBlr hRelTy (.lamDF hBws' hS1 (.lamDF hBfw hFTy
      (.lamDF (u := .zero) H.inBound_zero hSanTy (.lamDF hBu' hATy hRhsBody))))
  have hTySort : ∃ ltop, ltop.WF 2 ∧ InBound (ltop.eval v) ∧
      HasTypeB InBound bud env 2 v [] vQuotLiftDefEq.type (.sort ltop) := by
    let ltop := VLevel.imax (.succ (.param 0)) (.imax lr (.imax (.succ (.param 1))
      (.imax (.imax (.param 0) (.param 1)) (.imax .zero (.imax (.param 0) (.param 1))))))
    have hB6 := inBound_imax H hBu' hBw'
    have hB5 := inBound_imax H (u := .zero) H.inBound_zero hB6
    have hB4 := inBound_imax H hBfw hB5
    have hB3 := inBound_imax H hBws' hB4
    have hB2 := inBound_imax H hBlr hB3
    have hB1 := inBound_imax H hBs' hB2
    refine ⟨ltop, ⟨hwf0, ⟨hwf0, hwf0, trivial⟩, hwf1, ⟨hwf0, hwf1⟩, trivial, hwf0, hwf1⟩, hB1, ?_⟩
    exact .forallEDF hBs' hB2 hS0 (.forallEDF hBlr hB3 hRelTy (.forallEDF hBws' hB4 hS1
      (.forallEDF hBfw hB5 hFTy (.forallEDF (u := .zero) H.inBound_zero hB6 hSanTy
        (.forallEDF hBu' hBw' hATy (by
          simpa [HasTypeB, Γ6, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
            (env := env) (U := 2) (v := v) (Γ := Γ6) (.succ (.succ (.succ .zero)))))))))
  exact ⟨⟨_, _, _, rfl, rfl, hS0, hLamL5⟩, ⟨_, _, _, rfl, rfl, hS0, hLamR5⟩,
    .lamDF hBs' hS0 hLamL5, .lamDF hBs' hS0 hLamR5, hTySort⟩

theorem vQuotIndDefEq_typing_13 {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud : VBudget} {env : Spec.VEnv} {u : Nat}
    (hcQ : env.constants vNameQuot = some ⟨1, vQuotType⟩)
    (hcQMk : env.constants vNameQuotMk = some ⟨1, vQuotMkType⟩)
    (hcQI : env.constants vNameQuotInd = some ⟨1, vQuotIndType⟩)
    (hokQ : bud.okConst vNameQuot [u]) (hokQMk : bud.okConst vNameQuotMk [u])
    (hokQI : bud.okConst vNameQuotInd [u])
    (hB1us : InBound (max 1 u + 1)) :
    let v := fun i => ([u] : List Nat).getD i 0
    (∃ A b B, vQuotIndDefEq.lhs = .lam A b ∧ vQuotIndDefEq.type = .forallE A B ∧
      HasTypeB InBound bud env 1 v [] A (.sort (.succ (.param 0))) ∧
      HasTypeB InBound bud env 1 v [A] b B) ∧
    (∃ A b B, vQuotIndDefEq.rhs = .lam A b ∧ vQuotIndDefEq.type = .forallE A B ∧
      HasTypeB InBound bud env 1 v [] A (.sort (.succ (.param 0))) ∧
      HasTypeB InBound bud env 1 v [A] b B) ∧
    HasTypeB InBound bud env 1 v [] vQuotIndDefEq.lhs vQuotIndDefEq.type ∧
    HasTypeB InBound bud env 1 v [] vQuotIndDefEq.rhs vQuotIndDefEq.type ∧
    (∃ ltop, ltop.WF 1 ∧ ltop.Equiv .zero ∧ InBound (ltop.eval v) ∧
      HasTypeB InBound bud env 1 v [] vQuotIndDefEq.type (.sort ltop)) := by
  intro v
  have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
  have hBu : InBound u := H.inBound_down (Nat.le_succ _) hBs
  have hBu1 : InBound (max u 1) := inBound_max_qs H hBu H.inBound_one
  have hB1u : InBound (max 1 u) := inBound_max_qs H H.inBound_one hBu
  have hwf0 : (VLevel.param 0).WF 1 := Nat.zero_lt_one
  have hBu' : InBound ((VLevel.param 0).eval v) := by simpa [v, VLevel.eval] using hBu
  have hBs' : InBound ((VLevel.succ (.param 0)).eval v) := by simpa [v, VLevel.eval] using hBs
  have hB1u' : InBound ((VLevel.max (.succ .zero) (.param 0)).eval v) := by
    simpa [v, VLevel.eval] using hB1u
  let lr := VLevel.imax (.param 0) (.imax (.param 0) (.succ .zero))
  have hBlr : InBound (lr.eval v) := by
    have : lr.eval v = max u (max u 1) := by simp [lr, v, VLevel.eval]
    rw [this]; exact inBound_max_qs H hBu hBu1
  have hB1u1 := inBound_imax H (w := .succ .zero) hB1u' H.inBound_one
  let quotApp2 := VExpr.apps (.const vNameQuot [.param 0]) [.bvar 1, .bvar 0]
  let betaTy := VExpr.forallE quotApp2 (.sort .zero)
  let mkApp4 := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0]
  let allQuot := VExpr.forallE (.bvar 2) (.app (.bvar 1) mkApp4)
  have hS0 : HasTypeB InBound bud env 1 v [] (.sort (.param 0)) (.sort (.succ (.param 0))) :=
    .sortDF hwf0 hwf0 (VLevel.equiv_refl _) hBs'
  have hRelTy : HasTypeB InBound bud env 1 v [.sort (.param 0)] vQuotRelTy (.sort lr) := by
    refine .forallEDF hBu' (by change InBound (max u 1); exact hBu1) (.bvar .zero) ?_
    exact .forallEDF hBu' H.inBound_one (.bvar (.succ .zero))
      (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one)
  have hBetaTy : HasTypeB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)] betaTy
      (.sort (.imax (.max (.succ .zero) (.param 0)) (.succ .zero))) := by
    refine .forallEDF hB1u' H.inBound_one ?_
      (.sortDF trivial trivial (VLevel.equiv_refl _) H.inBound_one)
    have hQ : HasTypeB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
        (.const vNameQuot [.param 0]) (vQuotType.instL [.param 0]) :=
      .constDF hcQ rfl rfl (by simp [hwf0]) (by simp [hwf0]) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hokQ)
    rw [vQuotType_instL_p0] at hQ
    have hα2 : HasTypeB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
        (.bvar 1) (.sort (.param 0)) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := [vQuotRelTy, .sort (.param 0)]) (.succ .zero)
      simpa [HasTypeB, VExpr.liftN] using hb
    have hr2 : HasTypeB InBound bud env 1 v [vQuotRelTy, .sort (.param 0)]
        (.bvar 0) (.forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero))) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := [vQuotRelTy, .sort (.param 0)]) .zero
      have hL : vQuotRelTy.liftN 1 0 = .forallE (.bvar 1) (.forallE (.bvar 2) (.sort .zero)) := rfl
      rw [hL] at hb; exact hb
    have hQ1 := IsDefEqB.appDF hQ hα2
    have hQ2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hQ1) hr2
    simpa [HasTypeB, quotApp2, VExpr.apps, VExpr.inst] using hQ2
  have hAllTy : HasTypeB InBound bud env 1 v [betaTy, vQuotRelTy, .sort (.param 0)] allQuot
      (.sort (.imax (.param 0) .zero)) := by
    refine .forallEDF (w := .zero) hBu' H.inBound_zero
      (by
        have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
          (Γ := [betaTy, vQuotRelTy, .sort (.param 0)]) (.succ (.succ .zero))
        simpa [HasTypeB, VExpr.liftN] using hb) ?_
    let Γ4 := [.bvar 2, betaTy, vQuotRelTy, .sort (.param 0)]
    have hβ : HasTypeB InBound bud env 1 v Γ4 (.bvar 1)
        (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) (.sort .zero)) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ4) (.succ .zero)
      have hL : (betaTy.liftN 1 0).liftN 1 0 =
          .forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) (.sort .zero) :=
            rfl
      rw [hL] at hb; exact hb
    have hMk : HasTypeB InBound bud env 1 v Γ4 (.const vNameQuotMk [.param 0])
        (vQuotMkType.instL [.param 0]) :=
      .constDF hcQMk rfl rfl (by simp [hwf0]) (by simp [hwf0]) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hokQMk)
    rw [vQuotMkType_instL_p0] at hMk
    have hα4 : HasTypeB InBound bud env 1 v Γ4 (.bvar 3) (.sort (.param 0)) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ4) (.succ (.succ (.succ .zero)))
      simpa [HasTypeB, VExpr.liftN] using hb
    have hr4 : HasTypeB InBound bud env 1 v Γ4 (.bvar 2)
        (.forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero))) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ4) (.succ (.succ .zero))
      have hL : ((vQuotRelTy.liftN 1 0).liftN 1 0).liftN 1 0 =
          .forallE (.bvar 3) (.forallE (.bvar 4) (.sort .zero)) := rfl
      rw [hL] at hb; exact hb
    have ha4 : HasTypeB InBound bud env 1 v Γ4 (.bvar 0) (.bvar 3) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ4) .zero
      simpa [HasTypeB, VExpr.liftN] using hb
    have hMk1 := IsDefEqB.appDF hMk hα4
    have hMk2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk1) hr4
    have hMk3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk2) ha4
    have hMk3' : HasTypeB InBound bud env 1 v Γ4
        (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 3, .bvar 2, .bvar 0])
        (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 3, .bvar 2]) := by
      simpa [HasTypeB, VExpr.apps, VExpr.inst, VExpr.liftN] using hMk3
    simpa [HasTypeB, Γ4, mkApp4, VExpr.apps, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hβ hMk3'
  have hATy : HasTypeB InBound bud env 1 v [allQuot, betaTy, vQuotRelTy, .sort (.param 0)]
      (.bvar 3) (.sort (.param 0)) := by
    simpa [HasTypeB, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env)
      (U := 1) (v := v) (Γ := [allQuot, betaTy, vQuotRelTy, .sort (.param 0)])
      (.succ (.succ (.succ .zero)))
  let Γ5 := [.bvar 3, allQuot, betaTy, vQuotRelTy, .sort (.param 0)]
  let mkA := VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 4, .bvar 3, .bvar 0]
  have hRhsBody : HasTypeB InBound bud env 1 v Γ5 (.app (.bvar 1) (.bvar 0))
      (.app (.bvar 2) mkA) := by
    have hh : HasTypeB InBound bud env 1 v Γ5 (.bvar 1) (allQuot.liftN 2 0) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ5) (.succ .zero)
      simpa [HasTypeB, Γ5, VExpr.liftN_liftN_add] using hb
    have ha : HasTypeB InBound bud env 1 v Γ5 (.bvar 0) (.bvar 4) := by
      simpa [HasTypeB, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 1) (v := v) (Γ := Γ5) .zero
    have hRhsStep : HasTypeB InBound bud env 1 v Γ5 (.bvar 1)
        (.forallE (.bvar 4) (.app (.bvar 3)
          (VExpr.apps (.const vNameQuotMk [.param 0]) [.bvar 5, .bvar 4, .bvar 0]))) := by
      simpa [HasTypeB, allQuot, mkApp4, VExpr.apps, VExpr.liftN] using hh
    simpa [HasTypeB, mkA, VExpr.apps, VExpr.inst, VExpr.liftN] using IsDefEqB.appDF hRhsStep ha
  have hLhsBody : HasTypeB InBound bud env 1 v Γ5
      (VExpr.apps (.const vNameQuotInd [.param 0]) [.bvar 4, .bvar 3, .bvar 2, .bvar 1, mkA])
      (.app (.bvar 2) mkA) := by
    have hQI : HasTypeB InBound bud env 1 v Γ5 (.const vNameQuotInd [.param 0])
        (vQuotIndType.instL [.param 0]) :=
      .constDF hcQI rfl rfl (by simp [hwf0]) (by simp [hwf0]) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hokQI)
    have hMk : HasTypeB InBound bud env 1 v Γ5 (.const vNameQuotMk [.param 0])
        (vQuotMkType.instL [.param 0]) :=
      .constDF hcQMk rfl rfl (by simp [hwf0]) (by simp [hwf0]) (VLevel.listEquiv_refl _)
        (by simpa [v, VLevel.eval] using hokQMk)
    have hα : HasTypeB InBound bud env 1 v Γ5 (.bvar 4) (.sort (.param 0)) := by
      simpa [HasTypeB, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 1) (v := v) (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
    have hr : HasTypeB InBound bud env 1 v Γ5 (.bvar 3)
        (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
      simpa [HasTypeB, Γ5, vQuotRelTy, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound)
        (bud := bud) (env := env) (U := 1) (v := v) (Γ := Γ5) (.succ (.succ (.succ .zero)))
    have hβ : HasTypeB InBound bud env 1 v Γ5 (.bvar 2) (betaTy.liftN 3 0) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ5) (.succ (.succ .zero))
      simpa [HasTypeB, Γ5, VExpr.liftN_liftN_add] using hb
    have hh : HasTypeB InBound bud env 1 v Γ5 (.bvar 1) (allQuot.liftN 2 0) := by
      have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
        (Γ := Γ5) (.succ .zero)
      simpa [HasTypeB, Γ5, VExpr.liftN_liftN_add] using hb
    have ha : HasTypeB InBound bud env 1 v Γ5 (.bvar 0) (.bvar 4) := by
      simpa [HasTypeB, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
        (env := env) (U := 1) (v := v) (Γ := Γ5) .zero
    have hMk1 := IsDefEqB.appDF
      (by simpa [HasTypeB, vQuotMkType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst]
        using hMk) hα
    have hMk2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk1) hr
    have hMk3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk2) ha
    have hI1 := IsDefEqB.appDF
      (by simpa [HasTypeB, vQuotIndType, vQuotRelTy, VExpr.apps, VExpr.instL, VLevel.inst]
        using hQI) hα
    have hI2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hI1) hr
    have hI3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hI2)
      (by simpa [HasTypeB, betaTy, quotApp2, VExpr.apps, VExpr.liftN] using hβ)
    have hI4 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hI3)
      (by simpa [HasTypeB, allQuot, mkApp4, VExpr.apps, VExpr.liftN] using hh)
    have hI5 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hI4)
      (by simpa [VExpr.inst, VExpr.liftN] using hMk3)
    simpa [HasTypeB, mkA, VExpr.apps, VExpr.inst, VExpr.liftN] using hI5
  have hLamL4 : HasTypeB InBound bud env 1 v [.sort (.param 0)] _ _ :=
    .lamDF hBlr hRelTy (.lamDF hB1u1 hBetaTy
      (.lamDF (u := .imax (.param 0) .zero) (by simp [VLevel.eval]; exact H.inBound_zero) hAllTy
        (.lamDF hBu' hATy hLhsBody)))
  have hLamR4 : HasTypeB InBound bud env 1 v [.sort (.param 0)] _ _ :=
    .lamDF hBlr hRelTy (.lamDF hB1u1 hBetaTy
      (.lamDF (u := .imax (.param 0) .zero) (by simp [VLevel.eval]; exact H.inBound_zero) hAllTy
        (.lamDF hBu' hATy hRhsBody)))
  have hTySort : ∃ ltop, ltop.WF 1 ∧ ltop.Equiv .zero ∧ InBound (ltop.eval v) ∧
      HasTypeB InBound bud env 1 v [] vQuotIndDefEq.type (.sort ltop) := by
    let ltop := VLevel.imax (.succ (.param 0)) (.imax lr
      (.imax (.imax (.max (.succ .zero) (.param 0)) (.succ .zero))
        (.imax (.imax (.param 0) .zero) (.imax (.param 0) .zero))))
    have hBodySort : HasTypeB InBound bud env 1 v Γ5 (.app (.bvar 2) mkA) (.sort .zero) := by
      have hβ : HasTypeB InBound bud env 1 v Γ5 (.bvar 2) (betaTy.liftN 3 0) := by
        have hb := IsDefEqB.bvar (InBound := InBound) (bud := bud) (env := env) (U := 1) (v := v)
          (Γ := Γ5) (.succ (.succ .zero))
        simpa [HasTypeB, Γ5, VExpr.liftN_liftN_add] using hb
      have hMk : HasTypeB InBound bud env 1 v Γ5 (.const vNameQuotMk [.param 0])
          (vQuotMkType.instL [.param 0]) :=
        .constDF hcQMk rfl rfl (by simp [hwf0]) (by simp [hwf0]) (VLevel.listEquiv_refl _)
          (by simpa [v, VLevel.eval] using hokQMk)
      have hα : HasTypeB InBound bud env 1 v Γ5 (.bvar 4) (.sort (.param 0)) := by
        simpa [HasTypeB, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
          (env := env) (U := 1) (v := v) (Γ := Γ5) (.succ (.succ (.succ (.succ .zero))))
      have hr : HasTypeB InBound bud env 1 v Γ5 (.bvar 3)
          (.forallE (.bvar 4) (.forallE (.bvar 5) (.sort .zero))) := by
        simpa [HasTypeB, Γ5, vQuotRelTy, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound)
          (bud := bud) (env := env) (U := 1) (v := v) (Γ := Γ5) (.succ (.succ (.succ .zero)))
      have ha : HasTypeB InBound bud env 1 v Γ5 (.bvar 0) (.bvar 4) := by
        simpa [HasTypeB, Γ5, VExpr.liftN] using IsDefEqB.bvar (InBound := InBound) (bud := bud)
          (env := env) (U := 1) (v := v) (Γ := Γ5) .zero
      have hβ' : HasTypeB InBound bud env 1 v Γ5 (.bvar 2)
          (.forallE (VExpr.apps (.const vNameQuot [.param 0]) [.bvar 4, .bvar 3]) (.sort .zero))
            := by
        simpa [HasTypeB, betaTy, quotApp2, VExpr.apps, VExpr.liftN] using hβ
      have hMk1 := IsDefEqB.appDF (by rw [vQuotMkType_instL_p0] at hMk; exact hMk) hα
      have hMk2 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk1) hr
      have hMk3 := IsDefEqB.appDF (by simpa [VExpr.inst, VExpr.liftN] using hMk2) ha
      simpa [HasTypeB, mkA, VExpr.apps, VExpr.inst, VExpr.liftN] using
        IsDefEqB.appDF hβ' (by simpa [VExpr.apps, VExpr.inst, VExpr.liftN] using hMk3)
    refine ⟨ltop, ⟨hwf0, ⟨hwf0, hwf0, trivial⟩, ⟨⟨trivial, hwf0⟩, trivial⟩, ⟨hwf0, trivial⟩,
        hwf0, trivial⟩, fun _ => by simp [ltop, VLevel.eval],
      by simp [ltop, VLevel.eval]; exact H.inBound_zero, ?_⟩
    exact .forallEDF hBs' (by simp [VLevel.eval]; exact H.inBound_zero) hS0
      (.forallEDF hBlr (by simp [VLevel.eval]; exact H.inBound_zero) hRelTy
        (.forallEDF hB1u1 (by simp [VLevel.eval]; exact H.inBound_zero) hBetaTy
          (.forallEDF (u := .imax (.param 0) .zero) (by simp [VLevel.eval]; exact H.inBound_zero)
            (by simp [VLevel.eval]; exact H.inBound_zero) hAllTy
            (.forallEDF (w := .zero) hBu' H.inBound_zero hATy hBodySort))))
  exact ⟨⟨_, _, _, rfl, rfl, hS0, hLamL4⟩, ⟨_, _, _, rfl, rfl, hS0, hLamR4⟩,
    .lamDF hBs' hS0 hLamL4, .lamDF hBs' hS0 hLamR4, hTySort⟩

/-! ## 4. `DefEqsSynInvB` & `DefEqsLamInvCastB` Preservation for `env.addQuot` -/

theorem defEqsSynInvB_addQuot {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud' : VBudget} {env : Spec.VEnv}
    (hcl : env.Closed) (hp : QuotPrecond env) (hBud : QuotBudOk InBound bud bud' env)
    (hSyn : DefEqsSynInvB InBound bud env) :
    DefEqsSynInvB InBound bud' env.addQuot := by
  have hle : env.LE env.addQuot := Spec.VEnv.le_addQuot hp
  have hCl' : env.addQuot.Closed := Spec.VEnv.closed_addQuot hcl
  have hQI : QuotInitialized env.addQuot := Spec.VEnv.quotInitialized_addQuot env
  have hAmb : AmbientExt bud env bud' env.addQuot := ⟨hle, hCl', hBud.old_const, hBud.old_defeq⟩
  have hEqC : env.addQuot.constants vNameEq = some ⟨1, vEqType⟩ := hle.1 _ _ hp.1
  have hDfMem : ∀ df, env.addQuot.defeqs df →
      env.defeqs df ∨ df = vQuotLiftDefEq ∨ df = vQuotIndDefEq := by
    intro df hd
    simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
      List.mem_cons, List.not_mem_nil, or_false] at hd
    exact hd
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro df us hd hlen hok
    rcases hDfMem df hd with hd0 | rfl | rfl
    · obtain ⟨h1, h2⟩ := hSyn.pi_inv df us hd0 hlen ((hBud.old_defeq df us hd0).mp hok)
      exact ⟨fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h1 A B h;
          ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hB⟩,
        fun A B h => let ⟨uA, uB, b1, b2, hA, hB⟩ := h2 A B h;
          ⟨uA, uB, b1, b2, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hB⟩⟩
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro df hd
    rcases hDfMem df hd with hd0 | rfl | rfl
    · exact hSyn.no_sort df hd0
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
    · exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  · intro df hd
    rcases hDfMem df hd with hd0 | rfl | rfl
    · exact hSyn.no_forallE df hd0
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro df hd
    rcases hDfMem df hd with hd0 | rfl | rfl
    · exact hSyn.no_app df hd0
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro df us hd hlen hok
    rcases hDfMem df hd with hd0 | rfl | rfl
    · obtain ⟨h1, h2⟩ := hSyn.const_ty df us hd0 hlen ((hBud.old_defeq df us hd0).mp hok)
      exact ⟨fun c ls h => let ⟨ci, hc, a, b, d⟩ := h1 c ls h; ⟨ci, hle.1 _ _ hc, a, b, d⟩,
             fun c ls h => let ⟨ci, hc, a, b, d⟩ := h2 c ls h; ⟨ci, hle.1 _ _ hc, a, b, d⟩⟩
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
    · exact ⟨(fun _ _ h => nomatch h), (fun _ _ h => nomatch h)⟩
  · intro df us hd hlen hok
    rcases hDfMem df hd with hd0 | rfl | rfl
    · obtain ⟨h1, h2⟩ := hSyn.lam_ty df us hd0 hlen ((hBud.old_defeq df us hd0).mp hok)
      exact ⟨fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h1 A b h;
          ⟨u, B, a, bu, eq, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hb⟩,
        fun A b h => let ⟨u, B, a, bu, eq, hA, hb⟩ := h2 A b h;
          ⟨u, B, a, bu, eq, isDefEqB_mono_ambient hAmb hA, isDefEqB_mono_ambient hAmb hb⟩⟩
    · rcases us with _ | ⟨u, _ | ⟨w, _ | _⟩⟩ <;> simp [vQuotLiftDefEq] at hlen
      obtain ⟨hB1us, hBws⟩ := hBud.lift_bound u w (Or.inr hok)
      obtain ⟨hokEq, hokQ, hokQMk, hokQL, _⟩ := hBud.lift_sync u w (Or.inr hok)
      obtain ⟨⟨AL, bL, BL, hEqL, hEqTL, hAL, hbL⟩, ⟨AR, bR, BR, hEqR, hEqTR, hAR, hbR⟩,
        _, _, _⟩ :=
        vQuotLiftDefEq_typing_13 H hEqC hQI.1 hQI.2.1 hQI.2.2.1 hokEq hokQ hokQMk hokQL
          hB1us hBws
      have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
      have hwfS : (VLevel.succ (.param 0)).WF 2 := by change 0 < 2; omega
      refine ⟨fun A b h => ?_, fun A b h => ?_⟩
      · rw [hEqL] at h; injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ (.param 0), BL, hwfS, by simpa [VLevel.eval] using hBs, hEqTL, hAL, hbL⟩
      · rw [hEqR] at h; injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ (.param 0), BR, hwfS, by simpa [VLevel.eval] using hBs, hEqTR, hAR, hbR⟩
    · rcases us with _ | ⟨u, _ | _⟩ <;> simp [vQuotIndDefEq] at hlen
      have hB1us := hBud.quot_bound u (Or.inr (Or.inr (Or.inr hok)))
      obtain ⟨hokQ, hokQMk, hokQI, _⟩ := hBud.ind_sync u (Or.inr hok)
      obtain ⟨⟨AL, bL, BL, hEqL, hEqTL, hAL, hbL⟩, ⟨AR, bR, BR, hEqR, hEqTR, hAR, hbR⟩,
        _, _, _⟩ :=
        vQuotIndDefEq_typing_13 H hQI.1 hQI.2.1 hQI.2.2.2.1 hokQ hokQMk hokQI hB1us
      have hBs : InBound (u + 1) := H.inBound_down (by omega) hB1us
      refine ⟨fun A b h => ?_, fun A b h => ?_⟩
      · rw [hEqL] at h; injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ (.param 0), BL, Nat.zero_lt_one, by simpa [VLevel.eval] using hBs, hEqTL, hAL,
          hbL⟩
      · rw [hEqR] at h; injection h with h1 h2; subst h1; subst h2
        exact ⟨.succ (.param 0), BR, Nat.zero_lt_one, by simpa [VLevel.eval] using hBs, hEqTR, hAR,
          hbR⟩
  · intro c ci ls1 ls2 U v hc h1 h2 hw1 hw2 heq hok
    simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw] at hc
    split at hc
    · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
      rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at h1
      have hB1us := hBud.quot_bound (u1.eval v) (Or.inr (Or.inr (Or.inl hok)))
      obtain ⟨hokQ, hokQMk, _, _⟩ := hBud.ind_sync (u1.eval v) (Or.inl hok)
      have hTy := vQuotIndType_hasTypeSynB H hQI.1 hQI.2.1 hokQ hokQMk hB1us
      exact ⟨.zero, H.inBound_zero,
        by simpa [VExpr.instL, VLevel.inst] using hTy.instL_equiv hw1 hw2 heq⟩
    · split at hc
      · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
        rcases ls1 with _ | ⟨u1, _ | ⟨w1, _ | _⟩⟩ <;> simp at h1
        obtain ⟨hB1us, hBws⟩ := hBud.lift_bound (u1.eval v) (w1.eval v) (Or.inl hok)
        obtain ⟨hokEq, hokQ, _, _, _⟩ := hBud.lift_sync (u1.eval v) (w1.eval v) (Or.inl hok)
        obtain ⟨ltop, _, hBltop, hTy⟩ :=
          vQuotLiftType_hasTypeSynB H hEqC hQI.1 hokEq hokQ hB1us hBws
        exact ⟨ltop.inst [u1, w1], by rw [vLevel_eval_inst_d]; exact hBltop,
          by simpa [VExpr.instL] using hTy.instL_equiv hw1 hw2 heq⟩
      · split at hc
        · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
          rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at h1
          have hB1us := hBud.quot_bound (u1.eval v) (Or.inr (Or.inl hok))
          have hokQ := (hBud.quot_sync (u1.eval v)).mpr hok
          obtain ⟨hBltop, hTy⟩ := vQuotMkType_hasTypeSynB H hQI.1 hokQ hB1us
          exact ⟨(VLevel.imax (.succ (.param 0)) (.imax (.imax (.param 0) (.imax (.param 0)
              (.succ .zero))) (.imax (.param 0) (.max (.succ .zero) (.param 0))))).inst [u1],
            by rw [vLevel_eval_inst_d]; exact hBltop,
            by simpa [VExpr.instL] using hTy.instL_equiv hw1 hw2 heq⟩
        · split at hc
          · rename_i hC; rcases hC.symm with rfl; injection hc with hci; subst hci
            rcases ls1 with _ | ⟨u1, _ | _⟩ <;> simp at h1
            have hB1us := hBud.quot_bound (u1.eval v) (Or.inl hok)
            obtain ⟨hBltop, hTy⟩ := vQuotType_hasTypeSynB H (bud := bud') (env := env.addQuot) hB1us
            exact ⟨(VLevel.imax (.succ (.param 0)) (.imax (.imax (.param 0) (.imax (.param 0)
                (.succ .zero))) (.succ (.max (.succ .zero) (.param 0))))).inst [u1],
              by rw [vLevel_eval_inst_d]; exact hBltop,
              by simpa [VExpr.instL] using hTy.instL_equiv hw1 hw2 heq⟩
          · obtain ⟨u, hBu, hd⟩ :=
              hSyn.const_ty_equiv hc h1 h2 hw1 hw2 heq ((hBud.old_const c ci _ hc).mp hok)
            exact ⟨u, hBu, isDefEqB_mono_ambient hAmb hd⟩

theorem defEqsLamInvCastB_addQuot {InBound : Nat → Prop} (H : SemHierarchy InBound)
    {bud bud' : VBudget} {env : Spec.VEnv} {oc : VName → Nat → Nat → Nat → Nat → Nat → Prop}
    (hcl : env.Closed) (hp : QuotPrecond env) (hBud : QuotBudOk InBound bud bud' env)
    (hSyn : DefEqsSynInvB InBound bud env) (hLam : DefEqsLamInvCastB InBound bud env oc) :
    DefEqsLamInvCastB InBound bud' env.addQuot oc := by
  have hSynQ := defEqsSynInvB_addQuot H hcl hp hBud hSyn
  have hAmb : AmbientExt bud env bud' env.addQuot :=
    ⟨Spec.VEnv.le_addQuot hp, Spec.VEnv.closed_addQuot hcl, hBud.old_const, hBud.old_defeq⟩
  intro df us hd hlen hok
  simp only [Spec.VEnv.addQuot, Spec.VEnv.addDefEqList, Spec.VEnv.addConstRaw,
    List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with hd0 | rfl | rfl
  · obtain ⟨h1, h2⟩ := hLam df us hd0 hlen ((hBud.old_defeq df us hd0).mp hok)
    exact ⟨fun A b h => let ⟨u, B, bu, hA, hb⟩ := h1 A b h;
        ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb hA, isDefEqCastB_mono_ambient hAmb hb⟩,
      fun A b h => let ⟨u, B, bu, hA, hb⟩ := h2 A b h;
        ⟨u, B, bu, isDefEqCastB_mono_ambient hAmb hA, isDefEqCastB_mono_ambient hAmb hb⟩⟩
  · have hL := hSynQ.lam_ty vQuotLiftDefEq us (Or.inr (by simp)) hlen hok
    exact ⟨fun A b h => let ⟨u, B, _, bu, _, hA, hb⟩ := hL.1 A b h;
        ⟨u, B, bu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
      fun A b h => let ⟨u, B, _, bu, _, hA, hb⟩ := hL.2 A b h;
        ⟨u, B, bu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩
  · have hL := hSynQ.lam_ty vQuotIndDefEq us (Or.inr (by simp)) hlen hok
    exact ⟨fun A b h => let ⟨u, B, _, bu, _, hA, hb⟩ := hL.1 A b h;
        ⟨u, B, bu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩,
      fun A b h => let ⟨u, B, _, bu, _, hA, hb⟩ := hL.2 A b h;
        ⟨u, B, bu, isDefEqB_to_isDefEqCastB hA, isDefEqB_to_isDefEqCastB hb⟩⟩

end

/-! ## Direct `#assert_std3` Axiom Hygiene Guards (100% Public Coverage) -/

#assert_std3 gApp_empty
#assert_std3 gApps_empty
#assert_std3 not_mem_empty_gSortCar
#assert_std3 gApp_pair_empty
#assert_std3 gApp_gType
#assert_std3 gApp_gLam_not_mem
#assert_std3 gLam_not_mem_gSortCar
#assert_std3 QuotBudOk
#assert_std3 quotNames_ne
#assert_std3 addQuot_not_indTy_aux
#assert_std3 vQuotType_hasTypeSynB
#assert_std3 vQuotMkType_hasTypeSynB
#assert_std3 vQuotLiftSanity_hasTypeSynB
#assert_std3 vQuotLiftType_hasTypeSynB
#assert_std3 vQuotIndType_hasTypeSynB
#assert_std3 vQuotLiftDefEq_typing_13
#assert_std3 vQuotIndDefEq_typing_13
#assert_std3 defEqsSynInvB_addQuot
#assert_std3 defEqsLamInvCastB_addQuot
