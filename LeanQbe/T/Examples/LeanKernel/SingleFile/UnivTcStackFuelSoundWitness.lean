/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundWitness
import LeanQbe.T.WPLemmas
import LeanQbe.T.MainLinkSccAuto
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Zero-Hypothesis (`isForall = false`) Stack-Decoupled `65536`-Fuel / `64`-Depth / `8 MiB`
Witness (`SingleFile/UnivTcStackFuelSoundWitness`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3`, `0` `sorry`, `0` open structures)
`isForall = false` witness over REAL `592`-fn `lkSfRtLiveMod` + Tarjan-SCC `witBudL2Mod` (`136` fns)
+ `0`-axiom **`8 MiB` (`8_388_608` B, `stepCost = 2048` B) `SfL2BudgetApi`**:
- Instantiates **`fl = 65536`** AND **`fl = 2^64 - 1` (`18446744073709551615`)** with
  **`max_rec_depth = 64`**, **`M = 0`**, and `ndCap ∈ {0, 64, 256}` strictly inside **`8 MiB`**
  (`3,444,736 B ≤ 8,388,608 B` at `ndCap = 0`, `4,493,312 B ≤ 8,388,608 B` at `ndCap = 64`,
  `7,639,040 B ≤ 8,388,608 B` at `ndCap = 256`), whereas the old coupled bound required
  `3,489,714,176 B > 8 MiB` (`26 * 65537 * 2048`, `416x` overflow) at `fl = 65536`!
- Uses `sfStackBelowSpec` (carrying `sfTcStackExt`: `sfTcGuardMem` framing, `.mdata` bound `M = 0`,
  vector-buffer disjointness, `noEta` / `lk_induct_val_has_eta = 0#32`, plus runtime guards
  `maxRd.toNat - rd.toNat ≤ 64` and `sfTcNatDepthRem nd ≤ 64`).
- Realizes ALL `4/4` `lk_sf_ad_{check,ensure_sort,is_prop,is_def_eq}` callbacks in
  `sfCanonΓWithNb` & `sf3bAdCodeWithNb` (`[bvSolveVerifiedBin]`) at **`fl = 65536`** AND
  **`fl = 2^64 - 1`** (`rdCap = 64`, `ndCap = 64`) inside the exact `8 MiB` `SfL2BudgetApi`
  (`0` hypotheses!).
- Executes live compiled `lk_env_is_quot_init` and `lk_sf_tc_err_to_ad_err` (`14#32 ↦ 16#32`)
  directly inside the `8 MiB` stack-budgeted semantics (`0` hypotheses!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWitness

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel Core.Spec
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpCore TypeChecker.EngineWpFullCic
open TypeChecker.EngineWpState SingleFile.Kernel SingleFile.Wp SingleFile.NativeBinCb
open SingleFile.NativeBinMulti SingleFile.FullWpCanon SingleFile.FullWpL2Api
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivAddDeclIndWp SingleFile.UnivAddIndSnapWpBase
open SingleFile.UnivTcEnvBridgeBase SingleFile.UnivTcBudgetStepSoundBase
open SingleFile.UnivTcBudgetStepSoundScc SingleFile.UnivTcBudgetStepSoundLift
open SingleFile.UnivTcBudgetStepSoundTop SingleFile.UnivTcBudgetStepSoundWitness
open SingleFile.UnivTcStackFuelSoundBase SingleFile.UnivTcStackFuelSoundLift
open SingleFile.UnivTcStackFuelSoundTop
open scoped LeanQbe.T.FC

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundWitness leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1 sfCanonΓ1b sfCanonΓ2 sfCanonΓ3aPre sfCanonΓ3a
  sfCanonΓ3bPre sfCanonΓ sfCanonΓWithNb

public section

/-- Concrete `0`-axiom `2 KiB`-frame (`stepCost = 2048` B) budget-indexed Layer-2 semantics over
REAL `136`-fn `lkSfTcEngineSccMod`, stepping at byte granularity `k / 2048`. -/
@[expose] def witStackSemAt (Γ₀ : Env) (k : Nat) : Env :=
  witBudSemAt Γ₀ (k / 2048)

/-- Concrete Layer-2 semantics at exact Linux x86-64 `8 MiB` (`8_388_608` B) stack ceiling. -/
@[expose] def witStackSemL2 (Γ₀ : Env) : Env :=
  witStackSemAt Γ₀ 8388608

end

private theorem witBudSemAt_mono_w (Γ₁ Γ₂ : Env) (k : Nat) (hle : Env.le Γ₁ Γ₂) :
    Env.le (witBudSemAt Γ₁ k) (witBudSemAt Γ₂ k) := by
  induction k with
  | zero => exact fun _ _ _ _ _ _ _ ⟨hs, hn, h⟩ => ⟨hs, hn, hle _ _ _ _ _ _ _ h⟩
  | succ _ ih =>
    intro _ _ _ _ _ _ _ h; rcases h with h1 | ⟨f, hf, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (ih _ _ _ _ _ _ _ h1)
    · exact Or.inr ⟨f, hf, rfl, rfl, rfl, wp_env_mono ih (f.body Val Cont _) _ hwp⟩

private theorem witBudSemAt_bmono_w (Γ₀ : Env) (k₁ k₂ : Nat) (hle : k₁ ≤ k₂) :
    Env.le (witBudSemAt Γ₀ k₁) (witBudSemAt Γ₀ k₂) := by
  induction k₂ with
  | zero => cases Nat.le_zero.mp hle; exact fun _ _ _ _ _ _ _ h => h
  | succ _ ih =>
    exact (Nat.le_succ_iff.mp hle).elim
      (fun h _ _ _ _ _ _ _ hx => Or.inl (ih h _ _ _ _ _ _ _ hx))
      fun he => he ▸ fun _ _ _ _ _ _ _ hx => hx

private theorem witBudSemAt_xMono_w (Γ₀ : Env) (hx : EnvXMono Γ₀) :
    ∀ k, EnvXMono (witBudSemAt Γ₀ k)
  | 0 => fun _ _ _ _ _ _ _ _ hE ⟨hs, hn, h⟩ => ⟨hs, hn, hx _ _ _ _ _ _ _ _ hE h⟩
  | k + 1 => fun _ _ _ _ _ _ _ _ hE h => by
    rcases h with h1 | ⟨g, hg, rfl, rfl, rfl, hwp⟩
    · exact Or.inl (witBudSemAt_xMono_w Γ₀ hx k _ _ _ _ _ _ _ _ hE h1)
    · exact Or.inr ⟨g, hg, rfl, rfl, rfl, wp_mono (fun _ _ hq => hq) hE (g.body Val Cont _) _ hwp⟩

private theorem witStackApi :
    SfL2BudgetApi witStackSemL2 lkSfTcEngineSccMod (lkSfTcEngineSccMod.externs.map Extern.sig)
      2048 0 8388608 witStackSemAt where
  hmono Γ₁ Γ₂ k hle := witBudSemAt_mono_w Γ₁ Γ₂ (k / 2048) hle
  hbmono Γ₀ k₁ k₂ hle := witBudSemAt_bmono_w Γ₀ (k₁ / 2048) (k₂ / 2048) (Nat.div_le_div_right hle)
  hsem _ _ _ _ _ _ _ _ h := h
  hext Γ₀ k _ _ _ hsig hnin _ _ _ _ h := by
    unfold witStackSemAt
    induction (k / 2048) with
    | zero => exact ⟨hsig, hnin, h⟩
    | succ _ ih => exact Or.inl ih
  hstep Γ₀ k f hf _ hsc _ xs m Q X hwp := by
    unfold witStackSemAt at hwp ⊢
    have hdiv : k / 2048 = (k - 2048) / 2048 + 1 := by omega
    rw [hdiv]; exact Or.inr ⟨f, hf, rfl, rfl, rfl, hwp⟩

private theorem witStack_disj {xs ys : List String} {p : String → Bool}
    (hb : xs.all (fun s => p s && !ys.contains s) = true) :
    ∀ a ∈ xs, ∀ b ∈ ys, a ≠ b := fun a ha b hbM heq => by
  subst heq; have h1 := List.all_eq_true.mp hb a ha
  simp only [Bool.and_eq_true, Bool.not_eq_true'] at h1
  rw [List.contains_iff_mem.mpr hbM] at h1; cases h1.2

private theorem witStackL2Mod_fns_eq :
    witBudL2Mod.fns = (sccOrder lkSfTcEngine_fns).flatten := by
  simp only [witBudL2Mod]

private theorem witStack_l2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ witBudL2Mod.fns := by
  rw [witStackL2Mod_fns_eq]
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

private theorem witStackDeps :
    Sf5StageCanonDeps lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2 where
  hL1Wf := lkSfRtLive_fns_wf
  hL2PlainNames := congrArg (List.map Fn.name) witStackL2Mod_fns_eq
  hL2Names := congrArg (List.map Fn.name) witStackL2Mod_fns_eq
  hAllNodup := by
    rw [witStackL2Mod_fns_eq]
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
      ⟨sfAddIndLayer3a_nodup, listNodup_nodup hD.1.1.1.1.2, witStack_disj hD.1.2⟩
    have h23 := List.nodup_append.mpr
      ⟨listNodup_nodup hS.1.2, h3ab, fun a ha b hb => witStack_disj hD.1.1.2 a (hSub2 a ha) b hb⟩
    have h1b23 := List.nodup_append.mpr ⟨listNodup_nodup hD.1.1.1.1.1.2, h23, fun a ha b hb =>
      witStack_disj hD.1.1.1.2 a ha b (by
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
  hSemPlainMono _ _ h := witBudSemAt_mono_w _ _ _ h
  hSemPlainXMono _ h := witBudSemAt_xMono_w _ h _
  hSemMono _ _ h := witBudSemAt_mono_w _ _ _ h
  hSemXMono _ h := witBudSemAt_xMono_w _ h _

public section

/-- **Master `0`-Hypothesis (`isForall = false`!) Wave-E6 Stack-Decoupled `65536`-Fuel / `64`-Depth
/ `8 MiB` Witness:**
concretely instantiates **`fuel = 65536`** AND **`fuel = 2^64 - 1` (`18446744073709551615`)** with
**`max_rec_depth = 64`**, **`ndCap = 64`** (`sfTcNatDepthRem nd ≤ 64`), **`M = 0`**, and
**`stepCost = 2048` B** strictly inside **`8_388_608` B (`8 MiB`)** `SfL2BudgetApi` over REAL
`592`-fn `lkSfRtLiveMod` + `136`-fn `lkSfTcEngineSccMod` (under `sfTcStackExt`: `sfTcGuardMem`
framing, `.mdata` bound `M = 0`, vector-buffer disjointness, `noEta` /
`lk_induct_val_has_eta = 0#32`), executing live compiled `lk_env_is_quot_init` and
`lk_sf_tc_err_to_ad_err` (`14#32 ↦ 16#32`) and realizing ALL `4/4` `lk_sf_ad_*` callbacks in
`sfCanonΓWithNb` & `sf3bAdCodeWithNb` (`[bvSolveVerifiedBin]`) at BOTH `fl = 65536` AND
`fl = 2^64 - 1` with `0` hypotheses! -/
theorem nv_univTcStackFuelSound_zero_hyp :
    let mEnv : Mem 64 := ([1, 0, 0, 0] : List UInt8).At (0x40000#64 + 32#64)
    let Γ65k := sfStackBelowSpec 0x60000#64 64 64 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 65536 6 0 + 1)
    let Γu64 := sfStackBelowSpec 0x60000#64 64 64 0 (fun _ => 0)
      (sfTcCompiledExtEnv sfBotCodeSpec) (kBudget 0 (2 ^ 64 - 1) 6 0 + 1)
    ((sfTcNonRecDepth + kStackBudget 0 64 0 6 0) * 2048 ≤ 8388608 ∧
     (sfTcNonRecDepth + kStackBudget 0 64 64 6 0) * 2048 ≤ 8388608 ∧
     (sfTcNonRecDepth + kStackBudget 0 64 256 6 0) * 2048 ≤ 8388608 ∧
     8388608 < sfTcSoundBudgetC 0 * (65536 + 1) * 2048) ∧
    witStackSemAt (sfCanonΓ1b lkSfRtLiveMod witBudL2Mod witStackSemL2 true witBudRo)
      (sfTcNonRecDepth * 2048) "lk_env_is_quot_init" [i64] [i32] (0x40000#64, ()) mEnv
      (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) ∧
    sfCanonΓ3aPre lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2 true witBudRo
      "lk_sf_tc_err_to_ad_err" [i32] [i32] (14#32, ()) ∅
      (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False) ∧
    sfAd4SpecsAt (sfCanonΓWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2
        [bvSolveVerifiedBin] witBudRo)
      (sf3bAdCodeWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2
        [bvSolveVerifiedBin] witBudRo)
      0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64
      (Γ65k "lk_tc_check" t3 t1) (Γ65k "lk_tc_ensure_sort" t3 t1)
      (Γ65k "lk_tc_is_prop" t2 [i32]) (Γ65k "lk_tc_is_def_eq" t3 [i32]) ∧
    sfAd4SpecsAt (sfCanonΓWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2
        [bvSolveVerifiedBin] witBudRo)
      (sf3bAdCodeWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2 witStackSemL2
        [bvSolveVerifiedBin] witBudRo)
      0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64
      (Γu64 "lk_tc_check" t3 t1) (Γu64 "lk_tc_ensure_sort" t3 t1)
      (Γu64 "lk_tc_is_prop" t2 [i32]) (Γu64 "lk_tc_is_def_eq" t3 [i32]) := by
  let mEnv : Mem 64 := ([1, 0, 0, 0] : List UInt8).At (0x40000#64 + 32#64)
  have hΨM : ∀ p as bs, SpecMono (sfBotCodeSpec p as bs) := fun _ _ _ _ _ _ _ _ _ h => h.elim
  have hΨLe : CodeSpecLe sfBotCodeSpec
      (sfCanonΨ1b lkSfRtLiveMod witBudL2Mod witStackSemL2 true witBudRo) :=
    fun _ _ _ _ _ _ _ h => h.elim
  have hL1Le : Env.le (sfCanonΓL1 lkSfRtLiveMod witBudRo) (sfCanonΓL1 lkSfRtLiveMod witBudRo) :=
    fun _ _ _ _ _ _ _ h => h
  have hQI : witStackSemAt (sfCanonΓ1b lkSfRtLiveMod witBudL2Mod witStackSemL2 true witBudRo)
      (sfTcNonRecDepth * 2048) "lk_env_is_quot_init" [i64] [i32] (0x40000#64, ()) mEnv
      (fun (r, ()) m' => r = 1#32 ∧ m' = mEnv) (fun _ _ _ _ => False) := by
    have hL := sfTcCompiledExtEnv_115_le_semAt witStackDeps witStackApi witStack_l2Sub true witBudRo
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
    simpa [Nat.zero_add] using hL hspec
  have hCb := sfCanonΓ3aPre_has_cb_alloc_free witStackDeps witStackApi witStack_l2Sub true witBudRo
    hL1Le hΨM hΨLe (by decide)
  have hAdM : SfAdOpsRoMatch witBudRo 0x80000100#64 0x80000110#64 0x80000120#64 0x80000130#64
      0x80000140#64 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have h3b65k := sfStackFuel_all4_ad_in_sf3bAdCode witStackDeps witStackApi witStack_l2Sub true
    witBudRo hL1Le hΨM hΨLe 0x60000#64 0 64 64 65536 (fun _ => 0) (fun _ => Nat.le_refl 0)
    (by decide) hAdM
  have h3bu64 := sfStackFuel_all4_ad_in_sf3bAdCode witStackDeps witStackApi witStack_l2Sub true
    witBudRo hL1Le hΨM hΨLe 0x60000#64 0 64 64 (2 ^ 64 - 1) (fun _ => 0) (fun _ => Nat.le_refl 0)
    (by decide) hAdM
  have hLiftΓ : Env.le (sfCanonΓ3bPre lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2
      witStackSemL2 true witBudRo) (sfCanonΓWithNb lkSfRtLiveMod witBudL2Mod witBudL2Mod
      witStackSemL2 witStackSemL2 [bvSolveVerifiedBin] witBudRo) := fun g a b x m P E h =>
    sfCanonΓ_le_withNb witStackDeps [bvSolveVerifiedBin] witBudRo g a b x m P E
      (sfCanonΓ_of_L3bPre witStackDeps true witBudRo g a b x m P E h)
  have hLiftΨ := sf3bAdCode_le_sf3bAdCodeWithNb witStackDeps [bvSolveVerifiedBin] witBudRo
  have lG := fun {nm as bs} {S : Spec as bs} (h : (sfCanonΓ3bPre lkSfRtLiveMod witBudL2Mod
      witBudL2Mod witStackSemL2 witStackSemL2 true witBudRo).Has nm S) xs m Q X s =>
    hLiftΓ _ _ _ xs m Q X (h xs m Q X s)
  have lP := fun {p as bs} {S : Spec as bs} (h : ∀ xs m Q X, S xs m Q X →
      UnivArenaDriverWpExt.sf3bAdCode lkSfRtLiveMod witBudL2Mod witBudL2Mod witStackSemL2
        witStackSemL2 true witBudRo p as bs xs m Q X) xs m Q X s =>
    hLiftΨ _ _ _ xs m Q X (h xs m Q X s)
  have hB8 := sfTcStackFuel_8MiB_decoupled_bounds
  exact ⟨⟨hB8.1, hB8.2.1, hB8.2.2.1, hB8.2.2.2.2⟩, hQI,
    hCb.1 (14#32, ()) ∅ (fun (r, ()) m' => r = 16#32 ∧ m' = ∅) (fun _ _ _ _ => False)
      ⟨by decide, rfl⟩,
    ⟨⟨lG h3b65k.1.1, lG h3b65k.1.2.1, lG h3b65k.1.2.2.1, lG h3b65k.1.2.2.2⟩,
     lP h3b65k.2.1, lP h3b65k.2.2.1, lP h3b65k.2.2.2.1, lP h3b65k.2.2.2.2⟩,
    ⟨⟨lG h3bu64.1.1, lG h3bu64.1.2.1, lG h3bu64.1.2.2.1, lG h3bu64.1.2.2.2⟩,
     lP h3bu64.2.1, lP h3bu64.2.2.1, lP h3bu64.2.2.2.1, lP h3bu64.2.2.2.2⟩⟩

end

#eval show Lean.MetaM Unit from do
  let nm := ``nv_univTcStackFuelSound_zero_hyp
  let some ci := (← Lean.getEnv).find? nm | throwError "missing {nm}"
  if ci.type.isForall || (← Lean.Meta.whnf ci.type).isForall then
    throwError "{nm} must be 0-hypothesis (isForall = false), got: {ci.type}"

#assert_std3 witStackSemAt
#assert_std3 witStackSemL2
#assert_std3 nv_univTcStackFuelSound_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWitness
