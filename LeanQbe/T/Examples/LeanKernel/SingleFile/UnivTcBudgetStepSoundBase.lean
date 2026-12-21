/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL2Api
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundScc
public import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpL3Plain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaDriverWpPlain
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Budget-Stepped TypeChecker Functional CIC Soundness Base
(`SingleFile/UnivTcBudgetStepSoundBase`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) finite-budget stepping foundation lifting `lkTcFullRecEnv`
and compiled lower-layer TypeChecker environments directly onto `SfL2BudgetApi` (`semAt`, `semL2`,
`sfCanonΓ2`, `sfCanonΓWithNb`) with tight constant `sfTcSoundBudgetC M = 13 * (M + 2)`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.State TypeChecker.Recursor TypeChecker.Whnf TypeChecker.Infer TypeChecker.DefEq
open TypeChecker.Engine TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpWhnf
open TypeChecker.EngineWpInfer TypeChecker.EngineWpRecursor TypeChecker.EngineWpDefEq3
open TypeChecker.EngineWpFullRec TypeChecker.EngineWpFullCic SingleFile.Kernel
open SingleFile.NativeBinCb SingleFile.FullWpCanon SingleFile.FullWpL2Api SingleFile.FullWpL3Plain
open SingleFile.UnivArenaDriverWpPlain SingleFile.UnivTcFullAssemblyWpBase
open SingleFile.UnivTcZeroAlgBase

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcBudgetStepSoundBase leaked arch imports: {arch.toList}"

private theorem lkTcFullRecFns_ne_setErr_unfold_b :
    (lkTcFullRecFns.all fun f =>
      (f.name != "lk_tc_set_err") && (f.name != "lk_tc_unfold_definition")) = true := by
  t_kernel_rfl
private theorem lkTcFullRecFns_disj_3aH_b :
    (lkTcFullRecFns.all fun f => !(lkSfIndHelperSrc_fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl
private theorem lkTcFullRecFns_disj_3aP_b :
    (lkTcFullRecFns.all fun f => !(sf3aPostFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl
private theorem lkTcFullRecFns_disj_3bPre_b :
    (lkTcFullRecFns.all fun f => !(lkSfAdCbSrc_fns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl
private theorem not_mem_of_all_not_any {fs gs : List Fn}
    (h : (fs.all fun f => !(gs.any fun g => g.name == f.name)) = true)
    {f : Fn} (hf : f ∈ fs) : f.name ∉ gs.map Fn.name := fun hm => by
  obtain ⟨g, hg, hEq⟩ := List.mem_map.mp hm; have hall := List.all_eq_true.mp h f hf
  have hany : (gs.any fun g => g.name == f.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hEq⟩
  rw [hany] at hall; cases hall
local macro "mlistB" : tactic =>
  `(tactic| repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem))
private theorem lkTcFullRecFns_sub_engineOwn :
    ∀ fn ∈ lkTcFullRecFns, fn ∈ lkTcEngineOwn_fns := by
  intro fn hfn
  have hW : ∀ {f}, f ∈ lkTcWhnf_fns → f ∈ lkTcEngineOwn_fns := fun h => by
    dsimp only [lkTcEngineOwn_fns]; simp only [List.mem_append]; exact Or.inl (Or.inl (Or.inr h))
  have hI : ∀ {f}, f ∈ lkTcInfer_fns → f ∈ lkTcEngineOwn_fns := fun h => by
    dsimp only [lkTcEngineOwn_fns]; simp only [List.mem_append]; exact Or.inl (Or.inr h)
  have hR : ∀ {f}, f ∈ lkTcRecursor_fns → f ∈ lkTcEngineOwn_fns := fun h => by
    dsimp only [lkTcEngineOwn_fns]; simp only [List.mem_append]
    exact Or.inl (Or.inl (Or.inl (Or.inr h)))
  have hD : ∀ {f}, f ∈ lkTcDefEq_fns → f ∈ lkTcEngineOwn_fns := fun h => by
    dsimp only [lkTcEngineOwn_fns]; simp only [List.mem_append]; exact Or.inr h
  dsimp only [lkTcFullRecFns] at hfn; simp only [List.mem_append] at hfn
  rcases hfn with (((h | h) | h) | h) | h
  · dsimp only [lkTcCoreRecFns] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|
      rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | (apply hW; dsimp only [lkTcWhnf_fns, lkTcWhnfSrc_fns]; mlistB; done)
      | (apply hI; dsimp only [lkTcInfer_fns, lkTcInferSrc_fns]; mlistB; done)
      | (apply hR; dsimp only [lkTcRecursor_fns, lkTcRecursorSrc_fns]; mlistB; done)
      | (apply hD; dsimp only [lkTcDefEq_fns, lkTcDefEqSrc_fns]; mlistB; done)
  · dsimp only [lkTcInferRemFns] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals (apply hI; dsimp only [lkTcInfer_fns, lkTcInferSrc_fns]; mlistB; done)
  · dsimp only [lkTcWhnfRemFns] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals (apply hW; dsimp only [lkTcWhnf_fns, lkTcWhnfSrc_fns]; mlistB; done)
  · dsimp only [lkTcRecursorRemFns] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals (apply hR; dsimp only [lkTcRecursor_fns, lkTcRecursorSrc_fns]; mlistB; done)
  · dsimp only [lkTcDefEqExtFns] at h; simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals (apply hD; dsimp only [lkTcDefEq_fns, lkTcDefEqSrc_fns]; mlistB; done)
private theorem xPost_eq_bot {X E : XPost} (hX : ∀ f cs ys m, ¬ X f cs ys m)
    (hE : ∀ f cs ys m, E f cs ys m → X f cs ys m) : E = (fun _ _ _ _ => False) :=
  funext fun _ => funext fun _ => funext fun _ => funext fun _ =>
    propext ⟨fun hx => (hX _ _ _ _ (hE _ _ _ _ hx)).elim, False.elim⟩
mutual
private theorem wpRoInd_botX_env_xFree_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)}
      {e₁ : Expr Val Cont rs} {e₂ : Expr (fun _ => Unit) (fun _ => Unit) rs}, Wf G D e₁ e₂ →
      ∀ {Q : Post rs} {X : XPost}, (∀ f cs ys m, ¬ X f cs ys m) → ∀ (m : Mem 64),
        wpRoInd ro Γ Ψ Q X e₁ m →
        wpRoInd ro (fun g a b y m0 P _ => Γ g a b y m0 P (fun _ _ _ _ => False)) Ψ Q X e₁ m
  | _, _, _, _, .let_ _ hk, _, _, hX, m, h => by
    dsimp only [wpRoInd] at h ⊢
    exact Op.wp_mono (fun r => wpRoInd_botX_env_xFree_aux (hk r (Tup.units _)) hX m) h
  | _, _, _, _, .roAddr _ hk, _, _, hX, m, ⟨p, hp, h⟩ =>
    ⟨p, hp, wpRoInd_botX_env_xFree_aux (hk p ()) hX m h⟩
  | _, _, _, _, .fnAddr _ hk, _, _, hX, m, ⟨p, hp, h⟩ =>
    ⟨p, hp, wpRoInd_botX_env_xFree_aux (hk p ()) hX m h⟩
  | _, _, _, _, .load _ _ hk, _, _, hX, m, ⟨v, hv, h⟩ =>
    ⟨v, hv, wpRoInd_botX_env_xFree_aux (hk v ()) hX m h⟩
  | _, _, _, _, .store _ _ hk, _, _, hX, _, ⟨hok, h⟩ =>
    ⟨hok, wpRoInd_botX_env_xFree_aux hk hX _ h⟩
  | _, _, _, _, .call _ _ hk, _, _, hX, _, ⟨P, _, hG, hP, hE⟩ => by
    have hEq := xPost_eq_bot hX hE; subst hEq
    exact ⟨P, _, hG, fun r m' hr =>
      wpRoInd_botX_env_xFree_aux (hk r (Tup.units _)) hX m' (hP r m' hr), hE⟩
  | _, _, _, _, .callTable _ _ _ hk, _, _, hX, _, ⟨f, hf, P, _, hG, hP, hE⟩ => by
    have hEq := xPost_eq_bot hX hE; subst hEq
    exact ⟨f, hf, P, _, hG, fun r m' hr =>
      wpRoInd_botX_env_xFree_aux (hk r (Tup.units _)) hX m' (hP r m' hr), hE⟩
  | _, _, _, _, .callInd _ _ hk, _, _, hX, _, ⟨P, E, hP0, hP, hE⟩ =>
    ⟨P, E, hP0, fun r m' hr =>
      wpRoInd_botX_env_xFree_aux (hk r (Tup.units _)) hX m' (hP r m' hr), hE⟩
  | _, _, _, _, .stackalloc _ _ hbody hk, _, _, hX, _, ⟨hok, h⟩ =>
    ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone =>
      wpRoInd_botX_env_xFree_aux (hbody p () done ())
        (fun _ _ _ _ hx => let ⟨_, _, _, _, hxx, _⟩ := sep_iff.mp hx; hX _ _ _ _ hxx) m_all
        (h p bs hal hlen hdisj m_all hm done fun res m_out ⟨m', hm', hk'⟩ =>
          hdone res m_out ⟨m', hm', wpRoInd_botX_env_xFree_aux (hk res (Tup.units _)) hX m' hk'⟩)⟩
  | _, _, _, _, .jnz _ ht he, _, _, hX, m, ⟨h1, h2⟩ =>
    ⟨fun hc => wpRoInd_botX_env_xFree_aux ht hX m (h1 hc),
     fun hc => wpRoInd_botX_env_xFree_aux he hX m (h2 hc)⟩
  | _, _, _, _, .jump _ _, _, _, _, _, h => h | _, _, _, _, .ret _, _, _, _, _, h => h
  | _, _, _, _, .exit _ _, _, _, _, _, h => h | _, _, _, _, .hlt, _, _, _, _, h => h
  | _, _, _, _, .group hbs hk, _, _, hX, m, h => fun Js hcl =>
    wpRoInd_botX_env_xFree_aux (hk Js (Tup.units _)) hX m (h Js (by
      rw [closedRoInd_iff] at hcl ⊢; intro _ i xs m' hb
      exact hcl i xs m' (wpRoInd_botX_blocks_xFree_aux (hbs Js (Tup.units _)) hX i xs m' hb)))
private theorem wpRoInd_botX_blocks_xFree_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} :
    ∀ {G : Ctx Val (fun _ => Unit)} {D : Ctx Cont (fun _ => Unit)} {sig : List (List Ty)}
      {bs₁ : Blocks Val Cont rs sig} {bs₂ : Blocks (fun _ => Unit) (fun _ => Unit) rs sig},
      WfB G D bs₁ bs₂ → ∀ {Q : Post rs} {X : XPost}, (∀ f cs ys m, ¬ X f cs ys m) →
        ∀ {ts : List Ty} (i : Member ts sig) (xs : Tup Val ts) (m : Mem 64),
        wpRoInd ro Γ Ψ Q X (Blocks.get bs₁ i xs) m →
        wpRoInd ro (fun g a b y m0 P _ => Γ g a b y m0 P (fun _ _ _ _ => False))
          Ψ Q X (Blocks.get bs₁ i xs) m
  | _, _, _, _, _, .nil, _, _, _, _, i, _, _, _ => nomatch i
  | _, _, _, _, _, .cons hb _, _, _, hX, _, .here, xs, m, h =>
    wpRoInd_botX_env_xFree_aux (hb xs (Tup.units _)) hX m h
  | _, _, _, _, _, .cons _ hbs, _, _, hX, _, .there i', xs, m, h =>
    wpRoInd_botX_blocks_xFree_aux hbs hX i' xs m h
end

public section
/-- Erase arbitrary call-site `XPost` inside `Func.wpRoInd` whenever the top-level exit post
is `⊥` (`fun _ _ _ _ => False`). -/
theorem func_wpRoInd_botX_env_xFree {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fn : Fn} (hwf : fn.Wf) {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs}
    (h : Func.wpRoInd ro Γ Ψ fn.body xs m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro (fun g a b y m0 P _ => Γ g a b y m0 P (fun _ _ _ _ => False))
      Ψ fn.body xs m Q (fun _ _ _ _ => False) :=
  wpRoInd_botX_env_xFree_aux (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    (fun _ _ _ _ hx => hx) m h
/-- Exact Layer-2 non-cyclic DAG depth (`lk_tc_state_clear_caches` → `lk_tc_sync_env` →
`lk_tc_unfold_definition_core` → `lk_sf_tc_unfold_app_spine` → `lk_tc_unfold_definition`). -/
@[expose] def sfTcNonRecDepth : Nat := 5
/-- Explicit tight DAG-depth budget constant `C(M) = 13 * (M + 2)` covering BOTH all `5`
non-cyclic Layer-2 steps AND all `102`-fn cyclic TypeChecker ranks `rk ≤ 6` up to `.mdata`
depth `M` (`sfTcSoundBudgetC 0 = 26`). -/
@[expose] def sfTcSoundBudgetC (M : Nat) : Nat := 13 * (M + 2)
/-- At `.mdata` depth `M = 0`, the tight budget constant evaluates to `26`. -/
theorem sfTcSoundBudgetC_zero : sfTcSoundBudgetC 0 = 26 := rfl
/-- Exact budget-step absorption: for EVERY `.mdata` bound `M`, fuel `fl`, and top-level TC rank
`rk ≤ 6`, all `5` non-cyclic Layer-2 steps plus `kBudget M fl rk 0` cyclic steps fit strictly
inside `sfTcSoundBudgetC M * (fl + 1)`. -/
theorem sfTcSound_steps_le_C (M fl rk : Nat) (hrk : rk ≤ 6) :
    sfTcNonRecDepth + kBudget M fl rk 0 ≤ sfTcSoundBudgetC M * (fl + 1) := by
  unfold sfTcNonRecDepth sfTcSoundBudgetC kBudget
  have h1 : rk * (M + 2) ≤ 6 * (M + 2) := Nat.mul_le_mul_right (M + 2) hrk
  have h2 : 13 * (M + 2) * (fl + 1) = fl * (13 * (M + 2)) + 13 * (M + 2) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm (13 * (M + 2)) fl]
  omega
/-- Monotonicity of `kBudget` in the fuel parameter `fl`. -/
theorem sfTcSound_kBudget_mono {M fl₁ fl₂ rk : Nat} (hle : fl₁ ≤ fl₂) :
    kBudget M fl₁ rk 0 ≤ kBudget M fl₂ rk 0 := by
  unfold kBudget; have h1 : fl₁ * (13 * (M + 2)) ≤ fl₂ * (13 * (M + 2)) :=
    Nat.mul_le_mul_right _ hle; omega
/-- **Exact `102/102` Literal Membership (`lkTcFullRecMod_fns_sub_l2`):**
EVERY compiled function `fn ∈ lkTcFullRecMod.fns` is literally an element of Layer-2
`lkSfTcEngineSccMod.fns` (`0` body mismatches, `0` rewrites!). -/
theorem lkTcFullRecMod_fns_sub_l2 :
    ∀ fn ∈ lkTcFullRecMod.fns, fn ∈ lkSfTcEngineSccMod.fns := by
  intro fn hfn
  have hCheck := List.all_eq_true.mp lkTcFullRecFns_ne_setErr_unfold_b fn hfn
  simp only [Bool.and_eq_true] at hCheck
  have hNotUnf : (fn.name == "lk_tc_unfold_definition") = false := by
    cases h : (fn.name == "lk_tc_unfold_definition")
    · rfl
    · simp [bne, h] at hCheck
  dsimp only [lkSfTcEngineSccMod, lkSfTcEngine_fns]; apply List.mem_cons_of_mem
  exact List.mem_map.mpr ⟨fn, List.mem_filter.mpr ⟨lkTcFullRecFns_sub_engineOwn fn hfn, hCheck.1⟩,
    by simp [hNotUnf]⟩

section
variable {semL2 : Env → Env} {extSigs : List SigEntry} {stepCost minFloor maxB : Nat}
  {semAt : Env → Nat → Env}
  (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
include api
/-- **Core Finite-Depth Budget-Step Lift (`lkTcFullRecEnv_le_semAt`):**
lifts EVERY `fn ∈ lkTcFullRecMod.fns` from `lkTcFullRecEnv Γext n` directly into
`semAt Γ₀ (B_ext + n * stepCost)` (`0` `Env.ofModuleRec`!). -/
theorem lkTcFullRecEnv_le_semAt {Γ₀ Γext : Env} {B_ext : Nat} (hFloor : minFloor ≤ B_ext)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
      Γext ex.name ex.as ex.rs xs m Q X → semAt Γ₀ B_ext ex.name ex.as ex.rs xs m Q X) :
    ∀ (n : Nat), B_ext + n * stepCost ≤ maxB →
      ∀ fn ∈ lkTcFullRecMod.fns, ∀ xs m Q X,
        lkTcFullRecEnv Γext n fn.name fn.as fn.rs xs m Q X →
        semAt Γ₀ (B_ext + n * stepCost) fn.name fn.as fn.rs xs m Q X := by
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro hB fn hfn xs m Q X hrec; cases n with
    | zero => exact False.elim hrec
    | succ j =>
      have hkSc : stepCost ≤ B_ext + (j + 1) * stepCost := by
        have h1 : 1 * stepCost ≤ (j + 1) * stepCost :=
          Nat.mul_le_mul_right stepCost (Nat.succ_le_succ (Nat.zero_le j))
        omega
      have hkSub : B_ext + (j + 1) * stepCost - stepCost = B_ext + j * stepCost := by
        have h1 : (j + 1) * stepCost = j * stepCost + stepCost := Nat.succ_mul j stepCost
        omega
      refine api.step (lkTcFullRecMod_fns_sub_l2 fn hfn) (by omega) hkSc hB ?_; rw [hkSub]
      refine lkTcFullRecMod_step_wp (semAt Γ₀ (B_ext + j * stepCost))
        (lkTcFullStepPrev Γext j) ?_ fn hfn xs m Q X hrec
      intro g as bs ys m0 P0 E0 hprev; rcases hprev with ⟨hsig, hbelow⟩ | ⟨hsig, he⟩
      · obtain ⟨f', hf', hE⟩ := List.mem_map.mp hsig
        have h1 : f'.name = g := congrArg Prod.fst hE
        have h2 : f'.as = as := congrArg (fun t => t.2.1) hE
        have h3 : f'.rs = bs := congrArg (fun t => t.2.2) hE; subst h1 h2 h3
        obtain ⟨i, hiLt, hiRec⟩ := (lkTcFullRecBelow_iff Γext (j + 1) _ _ _ _ _ _ _).mp hbelow
        have hiMul := Nat.mul_le_mul_right stepCost (Nat.lt_succ_iff.mp hiLt)
        have hj1 := Nat.mul_le_mul_right stepCost (Nat.le_succ j)
        exact api.hbmono Γ₀ (B_ext + i * stepCost) (B_ext + j * stepCost) (by omega)
          _ _ _ ys m0 P0 E0 (ih i hiLt (by omega) f' hf' ys m0 P0 E0 hiRec)
      · obtain ⟨ex, hex, hE⟩ := List.mem_map.mp hsig
        have h1 : ex.name = g := congrArg Prod.fst hE
        have h2 : ex.as = as := congrArg (fun t => t.2.1) hE
        have h3 : ex.rs = bs := congrArg (fun t => t.2.2) hE; subst h1 h2 h3
        exact api.hbmono Γ₀ B_ext (B_ext + j * stepCost) (Nat.le_add_right _ _)
          _ _ _ ys m0 P0 E0 (hExt ex hex ys m0 P0 E0 he)
/-- Lift `lkTcFullRecEnv Γext n` directly into compiled Layer-2 `semL2 Γ₀`. -/
theorem lkTcFullRecEnv_le_semL2 {Γ₀ Γext : Env} {B_ext n : Nat} (hFloor : minFloor ≤ B_ext)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
      Γext ex.name ex.as ex.rs xs m Q X → semAt Γ₀ B_ext ex.name ex.as ex.rs xs m Q X)
    (hB : B_ext + n * stepCost ≤ maxB) {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv Γext n fn.name fn.as fn.rs xs m Q X) :
    semL2 Γ₀ fn.name fn.as fn.rs xs m Q X :=
  api.hsem Γ₀ _ _ _ xs m Q X (api.hbmono Γ₀ (B_ext + n * stepCost) maxB hB _ _ _ xs m Q X
    (lkTcFullRecEnv_le_semAt api hFloor hExt n hB fn hfn xs m Q X hrec))
/-- Lift `lkTcFullRecEnv Γext n` directly into Pass-2 `sfCanonΓ2` (`0` `hL2`/`hL2Asm`!). -/
theorem lkTcFullRecEnv_le_sfCanonΓ2 {L1Mod L2PlainMod L2Mod : Module} {semL2Plain : Env → Env}
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (modeV : Bool) (ro : RoState) {Γext : Env} {B_ext n : Nat} (hFloor : minFloor ≤ B_ext)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
      Γext ex.name ex.as ex.rs xs m Q X →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain modeV ro) B_ext ex.name ex.as ex.rs xs m Q X)
    (hB : B_ext + n * stepCost ≤ maxB) {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv Γext n fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓ2 L1Mod L2PlainMod L2Mod semL2Plain semL2 modeV ro fn.name fn.as fn.rs xs m Q X :=
  sfCanonΓ2_of_l2Api api hL2Sub modeV ro (lkTcFullRecMod_fns_sub_l2 fn hfn)
    (api.hbmono _ (B_ext + n * stepCost) maxB hB _ _ _ xs m Q _
      (lkTcFullRecEnv_le_semAt api hFloor hExt n hB fn hfn xs m Q _ hrec))
/-- Lift `lkTcFullRecEnv Γext n` directly into Pass-2 `sfCanonΓWithNb` (Mode-V + verified native
binaries!). -/
theorem lkTcFullRecEnv_le_sfCanonΓWithNb {L1Mod L2PlainMod L2Mod : Module} {semL2Plain : Env → Env}
    (deps : Sf5StageCanonDeps L1Mod L2PlainMod L2Mod semL2Plain semL2)
    (hL2Sub : ∀ f ∈ lkSfTcEngineSccMod.fns, f ∈ L2Mod.fns)
    (bins : List VerifiedNativeBin) (ro : RoState) {Γext : Env} {B_ext n : Nat}
    (hFloor : minFloor ≤ B_ext)
    (hExt : ∀ ex ∈ lkTcFullRecMod.externs, ∀ xs m Q X,
      Γext ex.name ex.as ex.rs xs m Q X →
      semAt (sfCanonΓ1b L1Mod L2PlainMod semL2Plain true ro) B_ext ex.name ex.as ex.rs xs m Q X)
    (hB : B_ext + n * stepCost ≤ maxB) {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv Γext n fn.name fn.as fn.rs xs m Q (fun _ _ _ _ => False)) :
    sfCanonΓWithNb L1Mod L2PlainMod L2Mod semL2Plain semL2 bins ro fn.name fn.as fn.rs xs m Q X :=
  sfCanonΓ_le_withNb deps bins ro _ _ _ xs m Q X
    (sfCanonΓ_of_L3bPre deps true ro _ _ _ xs m Q X
      (sfCanonΓ3bPre_of_Γ2 true ro (not_mem_of_all_not_any lkTcFullRecFns_disj_3aH_b hfn)
        (not_mem_of_all_not_any lkTcFullRecFns_disj_3aP_b hfn)
        (not_mem_of_all_not_any lkTcFullRecFns_disj_3bPre_b hfn)
        (lkTcFullRecEnv_le_sfCanonΓ2 api hL2Sub true ro hFloor hExt hB hfn hrec)))
/-- Zero-extern-hypothesis specialization lifting `lkTcFullRecEnv (semAt Γ₀ B_ext) n` directly into
`semL2 Γ₀`! -/
theorem lkTcFullRecEnv_self_le_semL2 {Γ₀ : Env} {B_ext n : Nat} (hFloor : minFloor ≤ B_ext)
    (hB : B_ext + n * stepCost ≤ maxB) {fn : Fn} (hfn : fn ∈ lkTcFullRecMod.fns)
    {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost}
    (hrec : lkTcFullRecEnv (semAt Γ₀ B_ext) n fn.name fn.as fn.rs xs m Q X) :
    semL2 Γ₀ fn.name fn.as fn.rs xs m Q X :=
  lkTcFullRecEnv_le_semL2 api hFloor (fun _ _ _ _ _ _ h => h) hB hfn hrec
end
/-- Lift a compiled `Γ_src` backed by `Func.wpRoInd` across a topologically ordered acyclic
function list `fs` directly into `foldFnEnv ro Ψ' Γ_base fs` on any computable callee-closed
subset `sb : Sym → Bool`. -/
theorem env_le_foldFnEnv_of_topo {ro : RoState} {Ψ Ψ' : CodeSpecEnv} {Γ_src Γ_base : Env}
    {fs : List Fn} {extAllowed : List SigEntry} {sb : Sym → Bool}
    (hxBase : EnvXFree Γ_base) (hnd : (fs.map Fn.name).Nodup) (hwf : ∀ f ∈ fs, f.Wf)
    (hDisjExt : ∀ g as bs, (g, as, bs) ∈ extAllowed → g ∉ fs.map Fn.name)
    (hExtLe : ∀ g as bs, (g, as, bs) ∈ extAllowed →
      ∀ xs m Q, Γ_src g as bs xs m Q (fun _ _ _ _ => False) →
        Γ_base g as bs xs m Q (fun _ _ _ _ => False))
    (hSound : ∀ f ∈ fs, sb f.name = true →
      ∀ xs m Q, Γ_src f.name f.as f.rs xs m Q (fun _ _ _ _ => False) →
        Func.wpRoInd ro Γ_src Ψ f.body xs m Q (fun _ _ _ _ => False))
    (hTopo : ∀ (i : Nat) (hi : i < fs.length), sb fs[i].name = true →
      fs[i].callsOk (((fs.take i).filter fun g => sb g.name).map Fn.sig ++ extAllowed) [] ∧
      (fnNoCallInd fs[i] = false → ∀ p a b xs m Q X, Ψ p a b xs m Q X → Ψ' p a b xs m Q X)) :
    ∀ f ∈ fs, sb f.name = true →
      ∀ xs m Q X, Γ_src f.name f.as f.rs xs m Q (fun _ _ _ _ => False) →
        foldFnEnv ro Ψ' Γ_base fs f.name f.as f.rs xs m Q X := by
  have hPref : ∀ (k : Nat), k ≤ fs.length → ∀ (i : Nat) (_ : i < k) (_ : i < fs.length),
      sb fs[i].name = true → ∀ (xs : Tup Val fs[i].as) (m : Mem 64) (Q : Post fs[i].rs) (X : XPost),
        Γ_src fs[i].name fs[i].as fs[i].rs xs m Q (fun _ _ _ _ => False) →
        foldFnEnv ro Ψ' Γ_base (fs.take k) fs[i].name fs[i].as fs[i].rs xs m Q X := by
    intro k; induction k with
    | zero => intro _ i hi; exact (Nat.not_lt_zero i hi).elim
    | succ k ih =>
      intro hk i hi hLt hSf xs m Q X hsrc; have hkLt : k < fs.length := Nat.lt_of_succ_le hk
      have hTake : fs.take (k + 1) = fs.take k ++ [fs[k]] := List.take_succ_eq_append_getElem hkLt
      rw [hTake, foldFnEnv_append ro Ψ' hxBase]
      have hndPref : ((fs.take k ++ [fs[k]]).map Fn.name).Nodup := by
        rw [← hTake]; exact ((List.take_sublist (k + 1) fs).map Fn.name).nodup hnd
      rw [List.map_append, List.map_singleton] at hndPref
      have hNotInPref : fs[k].name ∉ (fs.take k).map Fn.name := fun hm =>
        (List.nodup_append.mp hndPref).2.2 fs[k].name hm fs[k].name List.mem_cons_self rfl
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hiLt | rfl
      · have hne : fs[i].name ≠ fs[k].name := fun heq => hNotInPref
          (heq ▸ List.mem_map.mpr ⟨fs[i], List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩, rfl⟩)
        dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_right hne]
        exact ih (Nat.le_of_lt hkLt) i hiLt hLt hSf xs m Q (fun _ _ _ _ => False) hsrc
      · have hfkMem : fs[i] ∈ fs := List.getElem_mem hkLt
        obtain ⟨hCalls, hPsi⟩ := hTopo i hkLt hSf
        dsimp only [foldFnEnv, extendFnEnv]; rw [ite_eq_left rfl]; refine ⟨rfl, rfl, ?_⟩
        refine func_wpRoInd_callsOk_conseq (hwf fs[i] hfkMem) hCalls ?_
          (fun hnf p a b y m0 P0 E0 hp => hPsi hnf p a b y m0 P0 E0 hp)
          (func_wpRoInd_botX_env_xFree (hwf fs[i] hfkMem) (hSound fs[i] hfkMem hSf xs m Q hsrc))
        intro g as bs hmem y m0 P0 E0 hG; rcases List.mem_append.mp hmem with hInPref | hInExt
        · obtain ⟨fg, hfgFilt, hfgSig⟩ := List.mem_map.mp hInPref
          obtain ⟨hfgTake, hfgS⟩ := List.mem_filter.mp hfgFilt
          obtain ⟨j, hjLt, hfgEq⟩ := List.mem_take_iff_getElem.mp hfgTake
          have hjI : j < i := by omega
          have hnm : fg.name = g := congrArg Prod.fst hfgSig
          have has : fg.as = as := congrArg (fun t => t.2.1) hfgSig
          have hrs : fg.rs = bs := congrArg (fun t => t.2.2) hfgSig; subst hfgEq hnm has hrs
          exact ih (Nat.le_of_lt hkLt) j hjI (Nat.lt_trans hjI hkLt) hfgS y m0 P0 E0 hG
        · have hNotInP : g ∉ (fs.take i).map Fn.name := fun hm =>
            hDisjExt g as bs hInExt (((List.take_sublist i fs).map Fn.name).subset hm)
          rw [foldFnEnv_eq_of_not_mem hNotInP]
          exact hxBase g as bs y m0 P0 _ _ (hExtLe g as bs hInExt y m0 P0 hG)
  intro f hf hSf xs m Q X hsrc; obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  simpa only [List.take_length] using hPref fs.length (Nat.le_refl _) i hi hi hSf xs m Q X hsrc
/-- Lift a compiled `Γ_src` backed by `Func.wpRoInd RoState.empty` across a depth-stratified
non-cyclic Layer-2 subset (`1 ≤ depth f.name ≤ D`, `fnNoCallInd f = true`) directly into
`semAt Γ₀ (minFloor + d * stepCost)` via `SfL2BudgetApi`! -/
theorem env_le_semAt_of_l2Depth {semL2 : Env → Env} {extSigs : List SigEntry}
    {stepCost minFloor maxB : Nat} {semAt : Env → Nat → Env}
    (api : SfL2BudgetApi semL2 lkSfTcEngineSccMod extSigs stepCost minFloor maxB semAt)
    {Γ₀ Γ_src : Env} {Ψ : CodeSpecEnv} {depth : Sym → Nat} {D : Nat}
    (hB : minFloor + D * stepCost ≤ maxB)
    (hDisjExt : ∀ g as bs, (g, as, bs) ∈ extSigs → g ∉ lkSfTcEngineSccMod.fns.map Fn.name)
    (hExtLe : ∀ g as bs, (g, as, bs) ∈ extSigs →
      ∀ xs m Q X, Γ_src g as bs xs m Q X → Γ₀ g as bs xs m Q X)
    (hSound : ∀ f ∈ lkSfTcEngineSccMod.fns, 1 ≤ depth f.name → depth f.name ≤ D →
      ∀ xs m Q X, Γ_src f.name f.as f.rs xs m Q X →
        Func.wpRoInd RoState.empty Γ_src Ψ f.body xs m Q X)
    (hStrat : ∀ f ∈ lkSfTcEngineSccMod.fns, 1 ≤ depth f.name → depth f.name ≤ D →
      f.Wf ∧ fnNoCallInd f = true ∧ f.callsOk ((lkSfTcEngineSccMod.fns.filter fun g =>
        1 ≤ depth g.name && depth g.name < depth f.name).map Fn.sig ++ extSigs) []) :
    ∀ d, d ≤ D → ∀ f ∈ lkSfTcEngineSccMod.fns, 1 ≤ depth f.name → depth f.name ≤ d →
      ∀ xs m Q X, Γ_src f.name f.as f.rs xs m Q X →
        semAt Γ₀ (minFloor + d * stepCost) f.name f.as f.rs xs m Q X := by
  intro d; induction d with
  | zero => intro _ f _ h1 h0; omega
  | succ d ih =>
    intro hd f hf h1 hle xs m Q X hsrc; have hdD : depth f.name ≤ D := Nat.le_trans hle hd
    obtain ⟨hwf, hnoInd, hcalls⟩ := hStrat f hf h1 hdD
    have hsc : stepCost ≤ minFloor + (d + 1) * stepCost := by
      have h1s : 1 * stepCost ≤ (d + 1) * stepCost :=
        Nat.mul_le_mul_right stepCost (Nat.succ_le_succ (Nat.zero_le d))
      omega
    have hmb : minFloor + (d + 1) * stepCost ≤ maxB := by
      have hm1 : (d + 1) * stepCost ≤ D * stepCost := Nat.mul_le_mul_right stepCost hd; omega
    have hsub : minFloor + (d + 1) * stepCost - stepCost = minFloor + d * stepCost := by
      have h1s : (d + 1) * stepCost = d * stepCost + stepCost := Nat.succ_mul d stepCost; omega
    refine api.step hf (Nat.le_add_right _ _) hsc hmb ?_; rw [hsub]
    refine (wp_iff_wpRoInd_empty _ m).mpr (func_wpRoInd_callsOk_conseq
      (Ψ₂ := fun _ _ _ _ _ _ _ => False) hwf hcalls ?_
      (fun hnf => by rw [hnoInd] at hnf; cases hnf) (hSound f hf h1 hdD xs m Q X hsrc))
    intro g as bs hmem y m0 P0 E0 hG; rcases List.mem_append.mp hmem with hL2 | hExt
    · obtain ⟨fg, hfgFilt, hfgSig⟩ := List.mem_map.mp hL2
      obtain ⟨hfgMem, hfgB⟩ := List.mem_filter.mp hfgFilt
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hfgB
      have h1 : fg.name = g := congrArg Prod.fst hfgSig
      have h2 : fg.as = as := congrArg (fun t => t.2.1) hfgSig
      have h3 : fg.rs = bs := congrArg (fun t => t.2.2) hfgSig; subst h1 h2 h3
      exact ih (Nat.le_of_succ_le hd) fg hfgMem hfgB.1 (by omega) y m0 P0 E0 hG
    · exact api.hext Γ₀ (minFloor + d * stepCost) g as bs hExt (hDisjExt g as bs hExt)
        y m0 P0 E0 (hExtLe g as bs hExt y m0 P0 E0 hG)
end
#assert_std3 func_wpRoInd_botX_env_xFree
#assert_std3 sfTcNonRecDepth
#assert_std3 sfTcSoundBudgetC
#assert_std3 sfTcSoundBudgetC_zero
#assert_std3 sfTcSound_steps_le_C
#assert_std3 sfTcSound_kBudget_mono
#assert_std3 lkTcFullRecMod_fns_sub_l2
#assert_std3 lkTcFullRecEnv_le_semAt
#assert_std3 lkTcFullRecEnv_le_semL2
#assert_std3 lkTcFullRecEnv_le_sfCanonΓ2
#assert_std3 lkTcFullRecEnv_le_sfCanonΓWithNb
#assert_std3 lkTcFullRecEnv_self_le_semL2
#assert_std3 env_le_foldFnEnv_of_topo
#assert_std3 env_le_semAt_of_l2Depth
end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcBudgetStepSoundBase
