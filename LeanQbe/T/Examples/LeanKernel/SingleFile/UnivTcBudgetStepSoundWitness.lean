/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundTop
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
/-!
# Wave-E6 Zero-Hypothesis (`isForall = false`) Finite-Budget TC & `lk_sf_ad_*` Witness
(`SingleFile/UnivTcBudgetStepSoundWitness`)
Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
`isForall = false` witness over real `554`-fn `lkSfRtLiveMod` + Tarjan-SCC `witBudL2Mod` +
`0`-axiom `SfL2BudgetApi` (`maxB = sfTcSoundBudgetC 0 = 26`).
-/
set_option autoImplicit false
set_option framecalc.check true
namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundWitness
open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel Core.Spec
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpCore TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState SingleFile.Kernel SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivAddDeclIndWp SingleFile.UnivAddIndSnapWpBase
open SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcBudgetStepSoundBase
open SingleFile.UnivTcBudgetStepSoundScc SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop
open scoped LeanQbe.T.FC
#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepSoundWitness leaked arch imports: {arch.toList}"
attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb
public section
/-- Concrete Tarjan-SCC-ordered Layer-2 module over real `155`-fn `lkSfTcEngine_fns`. -/
@[expose] def witBudL2Mod : LeanQbe.T.Module :=
  { fns := (sccOrder lkSfTcEngine_fns).flatten, externs := lkSfTcEngineExterns, exits := [] }
/-- Concrete `RoState` binding all `5` `lk_sf_ad_*` callbacks to distinct non-zero pointers. -/
@[expose] def witBudRo : RoState :=
  { addr := fun _ => none, mem := ∅, codeAddr := fun
    | "lk_sf_ad_check" => some 0x80000100#64 | "lk_sf_ad_ensure_sort" => some 0x80000110#64
    | "lk_sf_ad_is_prop" => some 0x80000120#64 | "lk_sf_ad_is_def_eq" => some 0x80000130#64
    | "lk_sf_ad_add_inductive" => some 0x80000140#64 | _ => none }
/-- Concrete `0`-axiom budget-indexed Layer-2 semantics over real `155`-fn `lkSfTcEngineSccMod`. -/
@[expose] def witBudSemAt (Γ₀ : Env) : Nat → Env
  | 0 => fun nm as bs xs m Q X => (nm, as, bs) ∈ lkSfTcEngineSccMod.externs.map Extern.sig ∧
      nm ∉ lkSfTcEngineSccMod.fns.map Fn.name ∧ Γ₀ nm as bs xs m Q X
  | k + 1 => fun nm as bs xs m Q X => witBudSemAt Γ₀ k nm as bs xs m Q X ∨
      ∃ f ∈ lkSfTcEngineSccMod.fns, f.name = nm ∧ ∃ (ha : f.as = as) (hb : f.rs = bs),
        Func.wp (witBudSemAt Γ₀ k) f.body (ha ▸ xs) m (fun r m' => Q (hb ▸ r) m') X
/-- Concrete Layer-2 semantics at budget ceiling `sfTcSoundBudgetC 0 = 26`. -/
@[expose] def witBudSemL2 (Γ₀ : Env) : Env := witBudSemAt Γ₀ (sfTcSoundBudgetC 0)
end
private theorem witBudSemAt_mono (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witBudSemAt Γ₁ k) (witBudSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h; rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wp_env_mono ih (f.body Val Cont _) _ hwp⟩
private theorem witBudSemAt_bmono (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witBudSemAt Γ₀ k₁) (witBudSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx
private theorem witBudSemAt_xMono (Γ₀ : Env) (hx : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witBudSemAt Γ₀ k)
  | 0 => fun _ _ _ _ _ _ _ _ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hx _ _ _ _ _ _ _ _ hE h⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hE h => by
    rcases h with h1 | ⟨g, hg, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witBudSemAt_xMono Γ₀ hx k _ _ _ _ _ _ _ _ hE h1)
    · exact Or.inr ⟨g, hg, rfl, rfl, rfl, wp_mono (fun _ _ hq => hq) hE (g.body Val Cont _) _ hwp⟩
private theorem witBudApi :
    SfL2BudgetApi witBudSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      1 0 (sfTcSoundBudgetC 0) witBudSemAt where
  hmono := witBudSemAt_mono; hbmono := witBudSemAt_bmono; hsem _ _ _ _ _ _ _ _ h := h
  hext _ k _ _ _ hsig hnin _ _ _ _ h := by
    induction k with | zero => exact ⟨hsig, hnin, h⟩ | succ _ ih => exact Or.inl ih
  hstep _ k f hf _ hsc _ _ _ _ _ hwp := by
    cases k with | zero => omega | succ _ => exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩
private theorem witBud_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2
private theorem witBudL2Mod_fns_eq : witBudL2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witBudL2Mod]
private theorem witBud_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witBudL2Mod.fns := by
  rw [witBudL2Mod_fns_eq]
  have hS := sfBudSccCovers_b.1; simp only [sfCheckSccOnce, Bool.and_eq_true] at hS
  intro f hf; obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp
    (List.contains_iff_mem.mp (List.all_eq_true.mp hS.1.1 f.name (List.mem_map_of_mem hf)))
  have hEq : ∀ {fs : List Fn}, (fs.map Fn.name).Nodup → ∀ {a b}, a ∈ fs → b ∈ fs →
      a.name = b.name → a = b := by
    intro fs hnd; induction fs with | nil => exact fun ha => nomatch ha | cons _ _ ih =>
      rw [List.map_cons, List.nodup_cons] at hnd; intro a b ha hb hnm
      rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
      · rfl
      · exact (hnd.1 (hnm ▸ List.mem_map_of_mem hb')).elim
      · exact (hnd.1 (hnm.symm ▸ List.mem_map_of_mem ha')).elim
      · exact ih hnd.2 ha' hb' hnm
  exact hEq (listNodup_nodup hS.2) (mem_of_mem_sccOrder_flatten hg) hf hgnm ▸ hg
private theorem witBudDeps :
    Sf5StageCanonDeps lkSfRtLiveMod witBudL2Mod witBudL2Mod witBudSemL2 witBudSemL2 where
  hL1Wf := lkSfRtLive_fns_wf; hL2PlainNames := congrArg (List.map Fn.name) witBudL2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witBudL2Mod_fns_eq
  hAllNodup := by
    rw [witBudL2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witBud_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => witBud_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witBud_disj hD.1.1.1.2 a ha b (by
        simp only [List.mem_append] at hb ⊢; rcases hb with h2 | h3a | h3b
        · exact Or.inl (Or.inl (hSub2 b h2))
        · exact Or.inl (Or.inr h3a)
        · exact Or.inr h3b)⟩
    have hL {xs ys : List String} (h : (xs.all fun s => !sfLiveTree.mem s && !ys.contains s) = true)
        {a} (ha : a ∈ xs) : sfLiveTree.mem a = false := by
      have h1 := List.all_eq_true.mp h a ha
      simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1; exact h1.1
    have hAll := List.nodup_append.mpr ⟨UnivLeafQuotSafeWitness.lkSfRtLiveMod_fns_nodup, h1b23,
      fun a ha b hb heq => by
        subst heq; simp only [List.mem_append] at hb; rcases hb with h1b | h2 | h3a | h3b
        · exact hNotLive (hL hD.1.1.1.2 h1b) ha
        · exact hNotLive (hL hD.1.1.2 (hSub2 a h2)) ha
        · exact hNotLive (hL hD.1.2 h3a) ha
        · exact hNotLive (by simpa using List.all_eq_true.mp hD.2 a h3b) ha⟩
    simpa only [lkSfRtLiveMod, lkSfIndLayerMod, List.append_assoc] using hAll
  hSemPlainMono _ _ h := witBudSemAt_mono _ _ _ h; hSemPlainXMono _ h := witBudSemAt_xMono _ h _
  hSemMono _ _ h := witBudSemAt_mono _ _ _ h; hSemXMono _ h := witBudSemAt_xMono _ h _
public section
/-- **Master `0`-Hypothesis (`isForall = false`!) Wave-E6 Finite-Budget Witness:**
concretely instantiates `sfTcSoundBudgetC 0 = 26`, executes compiled `lk_env_is_quot_init` (live
`Mem 64` at `0x40000#64 + 32#64`) via `sfTcCompiledExtEnv_115_le_semAt` and `lk_sf_tc_err_to_ad_err`
(`14#32 ↦ 16#32`) via `sfCanonΓ3aPre_has_cb_alloc_free`, and realizes ALL `4/4` `lk_sf_ad_*`
callbacks in `sfCanonΓWithNb` & `sf3bAdCodeWithNb` (`[bvSolveVerifiedBin]`) with `0` hypotheses! -/
theorem nv_univTcBudgetStepSound_zero_hyp :
    let mEnv : Mem 64 := ([1, 0, 0, 0] : List UInt8).At (0x40000#64 + 32#64)
    let Γrec : Env := fun g a b xs m Q _ => lkTcFullRecBelow (sfTcCompiledExtEnv sfBotCodeSpec)
      (kBudget 0 0 6 0 + 1) g a b xs m Q (fun _ _ _ _ => False)
    sfTcSoundBudgetC 0 = 26 ∧ sfTcNonRecDepth + kBudget 0 0 6 0 ≤ sfTcSoundBudgetC 0 ∧
    witBudSemAt (sfCanonΓ1b lkSfRtLiveMod witBudL2Mod witBudSemL2 true witBudRo)
      sfTcNonRecDepth "lk_env_is_quot_init" [i64] [i32] (0x40000#64, ()) mEnv
      (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) ∧
    sfCanonΓ3aPre lkSfRtLiveMod witBudL2Mod witBudL2Mod witBudSemL2 witBudSemL2 true witBudRo
      "lk_sf_tc_err_to_ad_err" [i32] [i32] (14#32, ()) ∅
      (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    sfAd4SpecsAt (sfCanonΓWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witBudSemL2 witBudSemL2
        [bvSolveVerifiedBin] witBudRo)
      (sf3bAdCodeWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witBudSemL2 witBudSemL2
        [bvSolveVerifiedBin] witBudRo)
      0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64
      (Γrec "lk_tc_check" [i64, i64, i64] [i64]) (Γrec "lk_tc_ensure_sort" [i64, i64, i64] [i64])
      (Γrec "lk_tc_is_prop" [i64, i64] [i32]) (Γrec "lk_tc_is_def_eq" [i64, i64, i64] [i32]) := by
  let mEnv : Mem 64 := ([1, 0, 0, 0] : List UInt8).At (0x40000#64 + 32#64)
  have hΨM : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hΨLe : CodeSpecLe sfBotCodeSpec
      (sfCanonΨ1b lkSfRtLiveMod witBudL2Mod witBudSemL2 true witBudRo) :=
    fun _ _ _ _ _ _ _ h => h.elim
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witBudRo) (sfCanonΓL1 lkSfRtLiveMod witBudRo) :=
    fun _ _ _ _ _ _ _ h => h
  have hQI : witBudSemAt (sfCanonΓ1b lkSfRtLiveMod witBudL2Mod witBudSemL2 true witBudRo)
      sfTcNonRecDepth "lk_env_is_quot_init" [i64] [i32] (0x40000#64, ()) mEnv
      (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) := by
    have hL := sfTcCompiledExtEnv_115_le_semAt witBudDeps witBudApi witBud_l2Sub true witBudRo
      hL1Le hΨM hΨLe (by decide) (ex := Extern.mk "lk_env_is_quot_init" [i64] [i32])
      (by dsimp only [lkTcFullRecMod, lkTcFullRecExterns]
          repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
      (xs := (0x40000#64, ())) (m := mEnv) (Q := fun (r, ()) m' => r = 1#32 ∧ m' = mEnv)
      (X1 := fun _ _ _ _ => False) (X2 := fun _ _ _ _ => False)
    have hspec : sfTcCompiledExtEnv sfBotCodeSpec "lk_env_is_quot_init" [i64] [i32]
        (0x40000#64, ()) mEnv (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) := by
      dsimp only [sfTcCompiledExtEnv]; rw [ite_eq_left rfl]; refine ⟨rfl, rfl, ?_⟩
      dsimp only [Wp.lkSfEnvIsQuotInitSpec]
      rw [ite_eq_right (by decide : (0x40000#64 : BitVec 64) ≠ 0#64)]
      exact ⟨1#32, Std.ExtHashMap.emp, by rw [Std.ExtHashMap.sep_emp]; rfl, ⟨by decide, rfl⟩⟩
    simpa [Nat.zero_add, Nat.mul_one] using hL hspec
  have hCb := sfCanonΓ3aPre_has_cb_alloc_free witBudDeps witBudApi witBud_l2Sub true witBudRo
    hL1Le hΨM hΨLe (by decide)
  have h3b := sfBudgetStep_all4_ad_in_sf3bAdCode witBudDeps witBudApi witBud_l2Sub true witBudRo
    hL1Le hΨM hΨLe 0 0 (by decide) (⟨rfl, rfl, rfl, rfl, rfl⟩ :
      SfAdOpsRoMatch witBudRo 0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64 0x80000140#64)
  have hLiftΓ : Env.le (sfCanonΓ3bPre lkSfRtLiveMod witBudL2Mod witBudL2Mod witBudSemL2
      witBudSemL2 true witBudRo) (sfCanonΓWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod
      witBudSemL2 witBudSemL2 [bvSolveVerifiedBin] witBudRo) := fun g a b x m P E h =>
    sfCanonΓ_le_withNb witBudDeps [bvSolveVerifiedBin] witBudRo g a b x m P E
      (sfCanonΓ_of_L3bPre witBudDeps true witBudRo g a b x m P E h)
  have hLiftΨ := sf3bAdCode_le_sf3bAdCodeWithNb witBudDeps [bvSolveVerifiedBin] witBudRo
  have lG := fun {nm as bs} {S : Spec as bs} (h : (sfCanonΓ3bPre lkSfRtLiveMod witBudL2Mod
      witBudL2Mod witBudSemL2 witBudSemL2 true witBudRo).Has nm S) xs m Q X s =>
    hLiftΓ _ _ _ xs m Q X (h xs m Q X s)
  have lP := fun {p as bs} {S : Spec as bs} (h : ∀ xs m Q X, S xs m Q X →
      UnivArenaDriverWpExt.sf3bAdCode lkSfRtLiveMod witBudL2Mod witBudL2Mod witBudSemL2
        witBudSemL2 true witBudRo p as bs xs m Q X) xs m Q X s =>
    hLiftΨ _ _ _ xs m Q X (h xs m Q X s)
  exact ⟨sfTcSoundBudgetC_zero, sfTcSound_steps_le_C 0 0 6 (by decide), hQI,
    hCb.1 (14#32, ()) ∅ (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False)
      ⟨by decide, rfl⟩, ⟨lG h3b.1.1, lG h3b.1.2.1, lG h3b.1.2.2.1, lG h3b.1.2.2.2⟩,
    lP h3b.2.1, lP h3b.2.2.1, lP h3b.2.2.2.1, lP h3b.2.2.2.2⟩
end
#eval show Lean.MetaM Unit from do
  let nm := ``nv_univTcBudgetStepSound_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"
#assert_std3 witBudL2Mod
#assert_std3 witBudRo
#assert_std3 witBudSemAt
#assert_std3 witBudSemL2
#assert_std3 nv_univTcBudgetStepSound_zero_hyp
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundWitness
