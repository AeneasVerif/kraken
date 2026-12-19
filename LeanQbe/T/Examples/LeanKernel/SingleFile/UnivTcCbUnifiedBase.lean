/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgWhnf
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpTop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Unified Zero-Shadowing `725`-Fn TypeChecker + Callback Bridge Environment
(`SingleFile/UnivTcCbUnifiedBase`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) closed environment foundation
snapping together:
- `SF-E4-TcZeroAlg` (`sfFullTcEnv Ψ Γrem`: `614` unique real C0 fns across `1,225` entries covering
  ALL `25/25` algebraic externs + `102`-fn cyclic `lkTcFullRecMod`), AND
- `SF-E3-CbBridge` (`sfCbWrapperFns`: ALL `9/9` real compiled C0 callback wrappers literally in
  `lkSfFullMod.fns` and `lkSfFullSwarMod.fns`)

strictly with **ZERO shadowing** (`0` `Env.override` collisions across all `725` unique compiled
functions, `0` mocks, `0` externs, `0` exits!):

1. **Zero-Shadowing `725`-Unique-Fn Module & Disjointness (`t_kernel_rfl`):**
   - `sfMasterTcCbMod` (`9` `sfCbWrapperFns` + `102` cyclic `lkTcFullRecMod` + `614` unique
     `sfFullCompiledTcMod` = **`725`** unique real compiled C0 functions, `0` externs, `0` exits),
   - `sfCbWrapperFns_disjoint_fullTc`: kernel-checked (`t_kernel_rfl`) proof that `sfCbWrapperFns`
     has `0` name overlap with BOTH `sfFullCompiledTcMod.fns` AND `lkTcFullRecMod.fns`, paired with
     `sfFullCompiledTcEnv_disjoint_fullRec` and `sfCbWrapperFns_nodup`,
   - `sfMasterTcCbEnv ro Ψ Γrem` & closed zero-mock `sfMasterTcCbClosedEnv ro Ψ`.
2. **Closed Zero-Mock `725`-Fn Soundness & Zero-Shadowing Embeddings:**
   - `sfFullTcEnv_bot_sound` (`102 + 614`-unique-fn closed soundness at `Γrem := False`),
   - `sfMasterTcCbEnv_sound` (ALL `725` unique real compiled C0 functions in `sfMasterTcCbMod.fns`
     with `Func.wpRoInd` soundness at `Γrem := sfMasterBotRemEnv`, `0` mocks, `0` shadowing!),
   - `sfFullCompiledTcEnv_sub_master`, `sfFullTcEnv_sub_master`, `sfCbFullEnv_sub_master`,
     `sfCbFullEnv_alg_sub_master`, and 1-line `Func.wpRoInd` lift combinators.
3. **ALL `34/34` Wave-E3 Targets (`25` Algebraic Externs + `9` Callback Wrappers):**
   - `sfMasterAll34TargetFns` (`sfAlgAll25TargetFns ++ sfCbWrapperFns`, length `34`, `Nodup`),
   - `sfMasterAll34Targets_mem_lkSfFullMod` (`34/34` literally `∈ lkSfFullMod.fns`),
   - `sfMasterAll34Targets_mem_masterMod` (`34/34` literally `∈ sfMasterTcCbMod.fns`),
   - `sfMasterTcCbEnv_has_all9_wrappers`, `sfMasterTcCbEnv_has_all25_alg`, and
     `sfMasterTcCbEnv_has_all34_targets` (ALL `34/34` `.Has` specs directly in `sfMasterTcCbEnv`,
     even at `Γrem := sfMasterBotRemEnv`!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase

open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLctxValidateFvarsSpec)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore (EnvSub)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpCanon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase (lkSfEnvFindRtLocalSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled (envOr)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpMpzAdd (lkNatSuccViewSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpNat
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBeta
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpScope
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBindCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivCbBridgeWpBase

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCbUnifiedBase leaked arch imports: {arch.toList}"

private theorem sfCbWrapperFns_disj_algNatRec_bool :
    (sfCbWrapperFns.all fun f =>
      !(sfAlgNatRecExtraFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfCbWrapperFns_disj_algExpr_bool :
    (sfCbWrapperFns.all fun f =>
      !(sfAlgExprExtraFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfCbWrapperFns_disj_algLctx_bool :
    (sfCbWrapperFns.all fun f =>
      !(sfAlgLctxExtraFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem sfCbWrapperFns_disj_algLevel_bool :
    (sfCbWrapperFns.all fun f =>
      !(sfAlgLevelExtraFns.any fun g => g.name == f.name)) = true := by
  t_kernel_rfl

private theorem cb_disj_of_bool_u {gs : List Fn}
    (hb : (sfCbWrapperFns.all fun f => !(gs.any fun g => g.name == f.name)) = true) :
    ∀ f ∈ sfCbWrapperFns, f.name ∉ gs.map Fn.name := by
  intro f hf hmem
  have hall := List.all_eq_true.mp hb f hf
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
  have hany : (gs.any fun g => g.name == f.name) = true :=
    List.any_eq_true.mpr ⟨g, hg, beq_iff_eq.mpr hgnm⟩
  rw [hany] at hall; cases hall

private theorem wpRoInd_env_lift_u {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (hle : EnvSub Γ1 Γ2) (h : Func.wpRoInd ro Γ1 Ψ f xs m Q X) :
    Func.wpRoInd ro Γ2 Ψ f xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) hle (fun _ _ _ _ _ _ _ hp => hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m h

private theorem wpRoInd_xFalse_to_any_u {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro Γ Ψ f xs m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq (RoState.CodeExtends.refl ro) (fun _ _ _ _ _ _ _ hg => hg)
    (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq) (fun _ _ _ _ hx => False.elim hx) _ m h

private theorem foldFnEnv_mem_sound_u {ro : RoState} {Ψ : CodeSpecEnv} :
    ∀ {fns : List Fn} {Γ₀ : Env} {dom : List Sym},
      EnvXFree Γ₀ → EnvDomSub Γ₀ dom →
      (fns.map Fn.name).Nodup → (∀ nm ∈ fns.map Fn.name, nm ∉ dom) →
      ∀ nm as bs xs m Q X,
        nm ∈ fns.map Fn.name →
        foldFnEnv ro Ψ Γ₀ fns nm as bs xs m Q X →
        ∃ f ∈ fns, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (foldFnEnv ro Ψ Γ₀ fns) Ψ f.body (has ▸ xs) m
            (fun r m' => Q (hrs ▸ r) m') X
  | [], _, _, _, _, _, _, _, _, _, _, _, _, _, hmem, _ => nomatch hmem
  | f0 :: fs, Γ₀, dom, hx, hdom, hnd, hdisj, nm, as, bs, xs, m, Q, X, hmem, hF => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hnot0 : f0.name ∉ dom := hdisj f0.name List.mem_cons_self
    have hdisjFs : ∀ x ∈ fs.map Fn.name, x ∉ f0.name :: dom := fun x hxM hm => by
      rcases List.mem_cons.mp hm with rfl | hd
      · exact hnd.1 hxM
      · exact hdisj x (List.mem_cons_of_mem _ hxM) hd
    by_cases hnm : nm = f0.name
    · subst hnm
      rw [foldFnEnv, foldFnEnv_eq_of_not_mem hnd.1] at hF
      dsimp only [extendFnEnv] at hF
      rw [ite_eq_left rfl] at hF
      rcases hF with ⟨ha, hr, hwp⟩
      subst ha; subst hr
      have hle1 : Env.le Γ₀ (extendFnEnv ro Ψ Γ₀ f0) :=
        extendFnEnv_le_of_not_mem hx hdom hnot0
      have hle2 : Env.le (extendFnEnv ro Ψ Γ₀ f0)
          (foldFnEnv ro Ψ (extendFnEnv ro Ψ Γ₀ f0) fs) :=
        foldFnEnv_le (extendFnEnv_xFree ro Ψ Γ₀ f0) (envDomSub_extendFn hdom) hnd.2 hdisjFs
      refine ⟨f0, List.mem_cons_self, rfl, rfl, rfl,
        wpRoInd_conseq (RoState.CodeExtends.refl ro)
          (fun g a b y m' P' E' hg => hle2 g a b y m' P' E' (hle1 g a b y m' P' E' hg))
          (fun _ _ _ _ _ _ _ hp => hp) (fun _ _ hq => hq)
          (fun _ _ _ _ hf => False.elim hf) _ m hwp⟩
    · simp only [List.map_cons, List.mem_cons] at hmem
      have hmemFs : nm ∈ fs.map Fn.name := hmem.resolve_left (fun h => hnm h)
      obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        foldFnEnv_mem_sound_u (extendFnEnv_xFree ro Ψ Γ₀ f0) (envDomSub_extendFn hdom)
          hnd.2 hdisjFs nm as bs xs m Q X hmemFs hF
      exact ⟨f, List.mem_cons_of_mem _ hf, hfn, has, hrs, hwp⟩

private theorem wpRoInd_env_lift_xFalse_aux {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty}
    (hle : ∀ f as bs xs m0 P,
      Γ1 f as bs xs m0 P (fun _ _ _ _ => False) →
      Γ2 f as bs xs m0 P (fun _ _ _ _ => False))
    (e : Expr Val Cont rs) :
    ∀ {Q : Post rs} {X : XPost}, (∀ g cs ys m', X g cs ys m' → False) →
      ∀ m, wpRoInd ro Γ1 Ψ Q X e m → wpRoInd ro Γ2 Ψ Q X e m := by
  induction e using Expr.induct with
  | let_ op k ih =>
    intro Q X hX m h; dsimp only [wpRoInd] at h ⊢
    exact Op.wp_mono (fun r => ih r hX m) h
  | roAddr sym k ih =>
    intro Q X hX m ⟨p, hp, h⟩; exact ⟨p, hp, ih p hX m h⟩
  | fnAddr sym k ih =>
    intro Q X hX m ⟨p, hp, h⟩; exact ⟨p, hp, ih p hX m h⟩
  | load t a k ih =>
    intro Q X hX m ⟨v, hv, h⟩; exact ⟨v, hv, ih v hX m h⟩
  | store v a k ih =>
    intro Q X hX m ⟨hok, h⟩; exact ⟨hok, ih hX _ h⟩
  | call f args k ih =>
    intro Q X hX m ⟨P, E, hG, hP, hE⟩
    have hEq : E = fun _ _ _ _ => False :=
      funext fun g => funext fun cs => funext fun ys => funext fun m' =>
        propext ⟨fun he => hX g cs ys m' (hE g cs ys m' he), False.elim⟩
    subst hEq
    exact ⟨P, fun _ _ _ _ => False, hle _ _ _ _ m P hG, fun r m' hr => ih r hX m' (hP r m' hr), hE⟩
  | callTable tbl idx args k ih =>
    intro Q X hX m ⟨f, hf, P, E, hG, hP, hE⟩
    have hEq : E = fun _ _ _ _ => False :=
      funext fun g => funext fun cs => funext fun ys => funext fun m' =>
        propext ⟨fun he => hX g cs ys m' (hE g cs ys m' he), False.elim⟩
    subst hEq
    exact ⟨f, hf, P, fun _ _ _ _ => False, hle _ _ _ _ m P hG,
      fun r m' hr => ih r hX m' (hP r m' hr), hE⟩
  | callInd fn args k ih =>
    intro Q X hX m ⟨P, E, hG, hP, hE⟩
    exact ⟨P, E, hG, fun r m' hr => ih r hX m' (hP r m' hr), hE⟩
  | stackalloc size align body k ihb ihk =>
    intro Q X hX m ⟨hok, h⟩
    refine ⟨hok, fun p bs hal hlen hdisj m_all hm done hdone => ?_⟩
    have hXsep : ∀ g cs ys m_out, (X g cs ys ⋆ region p size) m_out → False :=
      fun g cs ys _ hm' => let ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm'
        hX g cs ys _ h1
    have hdone0 : ∀ res m_out,
        (∃ m', (Eq m' ⋆ region p size) m_out ∧ wpRoInd ro Γ1 Ψ Q X (k res) m') → done res m_out :=
      fun res m_out ⟨m', hm', hk⟩ => hdone res m_out ⟨m', hm', ihk res hX m' hk⟩
    exact ihb p done hXsep m_all (h p bs hal hlen hdisj m_all hm done hdone0)
  | jnz c t e iht ihe =>
    intro Q X hX m h; exact ⟨fun hc => iht hX m (h.1 hc), fun hc => ihe hX m (h.2 hc)⟩
  | jump _ _ => intro _ _ _ _ h; exact h
  | ret _ => intro _ _ _ _ h; exact h
  | exit f _ => intro _ _ _ _ h; exact h
  | hlt => intro _ _ _ _ h; exact h
  | group bodies k ihb ihk =>
    intro Q X hX m h Js hc
    refine ihk Js hX m (h Js ?_)
    rw [closedRoInd_iff] at hc ⊢
    exact fun i xs m' hb => hc i xs m' (ihb Js i xs hX m' hb)

private theorem func_wpRoInd_lift_xFalse_u {ro : RoState} {Γ1 Γ2 : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs}
    (hle : ∀ nm a b ys m0 P,
      Γ1 nm a b ys m0 P (fun _ _ _ _ => False) →
      Γ2 nm a b ys m0 P (fun _ _ _ _ => False))
    (h : Func.wpRoInd ro Γ1 Ψ f xs m Q (fun _ _ _ _ => False)) :
    Func.wpRoInd ro Γ2 Ψ f xs m Q (fun _ _ _ _ => False) :=
  wpRoInd_env_lift_xFalse_aux hle _ (fun _ _ _ _ hf => hf) m h

private theorem sfAlg25_mem_fullCompiledTcMod_u :
    ∀ f ∈ sfAlgAll25TargetFns, f ∈ sfFullCompiledTcMod.fns := by
  have hmemNat : ∀ g ∈ sfAlgNatRecExtraFns, g ∈ sfFullCompiledTcMod.fns := fun g hg => by
    dsimp only [sfFullCompiledTcMod]; simp [hg]
  have hmemExpr : ∀ g ∈ sfAlgExprExtraFns, g ∈ sfFullCompiledTcMod.fns := fun g hg => by
    dsimp only [sfFullCompiledTcMod]; simp [hg]
  have hmemLctx : ∀ g ∈ sfAlgLctxExtraFns, g ∈ sfFullCompiledTcMod.fns := fun g hg => by
    dsimp only [sfFullCompiledTcMod]; simp [hg]
  have hmemLvl : ∀ g ∈ sfAlgLevelExtraFns, g ∈ sfFullCompiledTcMod.fns := fun g hg => by
    dsimp only [sfFullCompiledTcMod]; simp [hg]
  have hmemLive : ∀ g ∈ lkTcStateLiveCertMod.fns, g ∈ sfFullCompiledTcMod.fns := fun g hg => by
    dsimp only [sfFullCompiledTcMod]; simp [hg]
  have hGetRec : lk_tc_get_rec_rule_for ∈ lkTcStateLiveCertMod.fns := by
    dsimp only [lkTcStateLiveCertMod, lkTcStateFullCertMod]
    apply List.mem_append_left; apply List.mem_append_right
    dsimp only [lkTcStateClosed_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  have hIsQuot : lk_tc_is_quot_name ∈ lkTcStateLiveCertMod.fns := by
    dsimp only [lkTcStateLiveCertMod, lkTcStateFullCertMod]
    apply List.mem_append_left; apply List.mem_append_right
    dsimp only [lkTcStateClosed_fns]
    repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
  intro f hf
  simp only [sfAlgAll25TargetFns, sfAlgAll23TargetFns, List.cons_append,
    List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hmemNat _ (by simp [sfAlgNatRecExtraFns])
  · exact hmemNat _ (by simp [sfAlgNatRecExtraFns])
  · exact hmemNat _ (by simp [sfAlgNatRecExtraFns])
  · exact hmemNat _ (by simp [sfAlgNatRecExtraFns])
  · exact hmemLive _ hGetRec
  · exact hmemNat _ (by simp [sfAlgNatRecExtraFns])
  · exact hmemLive _ hIsQuot
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemExpr _ (by simp [sfAlgExprExtraFns])
  · exact hmemLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hmemLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hmemLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hmemLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hmemLctx _ (by simp [sfAlgLctxExtraFns])
  · exact hmemLvl _ (by simp [sfAlgLevelExtraFns])
  · exact hmemLvl _ (by simp [sfAlgLevelExtraFns])

public section

/-! ## 1. Unified Zero-Shadowing `725`-Fn Closed Module & Environment (`sfMasterTcCbEnv`) -/

/-- Backing closed compiled module (`725` unique real compiled C0 functions: `9` callback wrappers
in `sfCbWrapperFns` + `102` cyclic functions in `lkTcFullRecMod` + `614` unique (`1,225` entries)
compiled functions in `sfFullCompiledTcMod`, `0` externs, `0` exits, pairwise disjoint!). -/
@[expose] def sfMasterTcCbMod : LeanQbe.T.Module :=
  { fns := sfCbWrapperFns ++ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns
    externs := []
    exits := [] }

/-- Zero-mock bottom residual environment (`0` mocks, `0` external assumptions). -/
@[expose] def sfMasterBotRemEnv : Env := fun _ _ _ _ _ _ _ => False

/-- **Unified Zero-Shadowing `725`-Fn TypeChecker + Callback Bridge Execution Environment
(`sfMasterTcCbEnv ro Ψ Γrem`)**:
combines `sfFullTcEnv Ψ Γrem` (`614` unique real C0 compiled fns + `102` cyclic `lkTcFullRecMod`)
AND `sfCbWrapperFns` (`9` real C0 callback wrappers folded over both `envOr (sfAlgAllCompiledEnv Ψ)
Γrem` and `Γrem`) strictly via **`envOr`** (`0` mocks, `0` `Env.override` shadowing across all
`725` unique compiled functions!). -/
abbrev sfMasterTcCbEnv (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) : Env :=
  envOr (sfFullTcEnv Ψ Γrem)
    (envOr (sfCbFullEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem))
      (sfCbFullEnv ro Ψ Γrem))

/-- Closed zero-mock specialization of `sfMasterTcCbEnv` (`Γrem := sfMasterBotRemEnv`, `0` mocks!).
-/
abbrev sfMasterTcCbClosedEnv (ro : RoState) (Ψ : CodeSpecEnv) : Env :=
  sfMasterTcCbEnv ro Ψ sfMasterBotRemEnv

/-- **Complete Three-Way Zero-Shadowing Disjointness (`sfCbWrapperFns_disjoint_fullTc`)**:
verified via `t_kernel_rfl` that ALL `9` real C0 callback wrappers in `sfCbWrapperFns` have `0`
name overlap with `sfFullCompiledTcMod.fns` (`1,225` entries / `614` unique fns) AND `0` name
overlap with `lkTcFullRecMod.fns` (`102` cyclic fns), paired with
`sfFullCompiledTcEnv_disjoint_fullRec` and `sfCbWrapperFns_nodup`! -/
theorem sfCbWrapperFns_disjoint_fullTc :
    (∀ f ∈ sfCbWrapperFns, f.name ∉ sfFullCompiledTcMod.fns.map Fn.name) ∧
    (∀ f ∈ sfCbWrapperFns, f.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (∀ fn ∈ sfFullCompiledTcMod.fns, fn.name ∉ lkTcFullRecMod.fns.map Fn.name) ∧
    (sfCbWrapperFns.map Fn.name).Nodup := by
  obtain ⟨hFullRec, hCore, hLive⟩ := sfCbWrapperFns_zero_shadowing
  refine ⟨fun f hf hmem => ?_, hFullRec, sfFullCompiledTcEnv_disjoint_fullRec,
    sfCbWrapperFns_nodup⟩
  obtain ⟨g, hg, hgnm⟩ := List.mem_map.mp hmem
  dsimp only [sfFullCompiledTcMod] at hg
  simp only [List.mem_append, or_assoc] at hg
  rcases hg with h1 | h2 | h3 | h4 | h5 | h6
  · exact hCore f hf (List.mem_map.mpr ⟨g, h1, hgnm⟩)
  · exact hLive f hf (List.mem_map.mpr ⟨g, h2, hgnm⟩)
  · exact cb_disj_of_bool_u sfCbWrapperFns_disj_algNatRec_bool f hf (List.mem_map.mpr ⟨g, h3, hgnm⟩)
  · exact cb_disj_of_bool_u sfCbWrapperFns_disj_algExpr_bool f hf (List.mem_map.mpr ⟨g, h4, hgnm⟩)
  · exact cb_disj_of_bool_u sfCbWrapperFns_disj_algLctx_bool f hf (List.mem_map.mpr ⟨g, h5, hgnm⟩)
  · exact cb_disj_of_bool_u sfCbWrapperFns_disj_algLevel_bool f hf (List.mem_map.mpr ⟨g, h6, hgnm⟩)

/-! ## 2. Closed Zero-Mock `725`-Fn `Func.wpRoInd` Soundness & Zero-Shadowing Embeddings -/

/-- Closed zero-mock soundness of `sfFullTcEnv Ψ sfMasterBotRemEnv` (`102 + 614` unique fns):
EVERY call accepted is implemented by `f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns`! -/
theorem sfFullTcEnv_bot_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfFullTcEnv Ψ sfMasterBotRemEnv nm as bs xs m Q X →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfFullTcEnv Ψ sfMasterBotRemEnv) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  by_cases hmem : nm ∈ lkTcFullRecMod.fns.map Fn.name
  · have hRec := (Env.override_pos hmem).mp h
    rcases hRec with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
    · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
      have hfn : f.name = nm := congrArg Prod.fst hsigEq
      have has : f.as = as := congrArg (fun t => t.2.1) hsigEq
      have hrs : f.rs = bs := congrArg (fun t => t.2.2) hsigEq
      subst hfn; subst has; subst hrs
      have hwp := lkTcFullRecMod_sound_rec (sfFullTcExtEnv Ψ sfMasterBotRemEnv) f hf xs m Q X
        (Or.inl ⟨hsig, k, hk⟩)
      exact ⟨f, List.mem_append_left _ hf, rfl, rfl, rfl,
        func_wp_to_wpRoInd (wp_env_mono (sfFullRec_envSub_full Ψ sfMasterBotRemEnv) _ m hwp)⟩
    · obtain ⟨ex, hex, hsigEq⟩ := List.mem_map.mp hsig
      have hExNm : ex.name = nm := congrArg Prod.fst hsigEq
      exact absurd (hExNm.symm ▸ hmem) (lkTcFullRecExterns_no_internal ex hex)
  · have hExt := (Env.override_neg hmem).mp h
    have hComp : sfFullCompiledTcEnv Ψ nm as bs xs m Q X := by
      rcases hExt with h1 | (h2 | hBot)
      · exact Or.inl h1
      · exact Or.inr h2
      · exact False.elim hBot
    obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfFullCompiledTcEnv_sound ro Ψ hΨM nm as bs xs m Q X hComp
    exact ⟨f, List.mem_append_right _ hf, hfn, has, hrs,
      wpRoInd_env_lift_u (sfFullCompiledTc_envSub_full ro Ψ hΨM sfMasterBotRemEnv) hwp⟩

/-- **Zero-Shadowing `EnvSub`: `sfFullCompiledTcEnv Ψ` embeds UNSHADOWED into
`sfMasterTcCbEnv ro Ψ Γrem` (for ALL `Γrem` and ALL `X`)!** -/
theorem sfFullCompiledTcEnv_sub_master (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) (Γrem : Env) :
    EnvSub (sfFullCompiledTcEnv Ψ) (sfMasterTcCbEnv ro Ψ Γrem) :=
  fun f as bs xs m Q X h => Or.inl (sfFullCompiledTc_envSub_full ro Ψ hΨM Γrem f as bs xs m Q X h)

/-- **Zero-Shadowing `EnvSub`: `sfFullTcEnv Ψ Γrem` embeds directly into
`sfMasterTcCbEnv ro Ψ Γrem`!** -/
theorem sfFullTcEnv_sub_master (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvSub (sfFullTcEnv Ψ Γrem) (sfMasterTcCbEnv ro Ψ Γrem) :=
  fun _ _ _ _ _ _ _ h => Or.inl h

/-- **Zero-Shadowing `EnvSub`: `sfCbFullEnv ro Ψ Γrem` embeds directly into
`sfMasterTcCbEnv ro Ψ Γrem`!** -/
theorem sfCbFullEnv_sub_master (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvSub (sfCbFullEnv ro Ψ Γrem) (sfMasterTcCbEnv ro Ψ Γrem) :=
  fun _ _ _ _ _ _ _ h => Or.inr (Or.inr h)

/-- **Zero-Shadowing `EnvSub`: `sfCbFullEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)` embeds
directly into `sfMasterTcCbEnv ro Ψ Γrem`!** -/
theorem sfCbFullEnv_alg_sub_master (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    EnvSub (sfCbFullEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem))
      (sfMasterTcCbEnv ro Ψ Γrem) :=
  fun _ _ _ _ _ _ _ h => Or.inr (Or.inl h)

theorem sfMasterTcCbEnv_lift_wpRoInd_fullTc {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ f xs m Q X) :
    Func.wpRoInd ro (sfMasterTcCbEnv ro Ψ Γrem) Ψ f xs m Q X :=
  wpRoInd_env_lift_u (sfFullTcEnv_sub_master ro Ψ Γrem) h

theorem sfMasterTcCbEnv_lift_wpRoInd_compiled {ro : RoState} {Ψ : CodeSpecEnv}
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) {Γrem : Env}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro (sfFullCompiledTcEnv Ψ) Ψ f xs m Q X) :
    Func.wpRoInd ro (sfMasterTcCbEnv ro Ψ Γrem) Ψ f xs m Q X :=
  wpRoInd_env_lift_u (sfFullCompiledTcEnv_sub_master ro Ψ hΨM Γrem) h

theorem sfMasterTcCbEnv_lift_wpRoInd_cb {ro : RoState} {Ψ : CodeSpecEnv} {Γrem : Env}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wpRoInd ro (sfCbFullEnv ro Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γrem)) Ψ f xs m Q X) :
    Func.wpRoInd ro (sfMasterTcCbEnv ro Ψ Γrem) Ψ f xs m Q X :=
  wpRoInd_env_lift_u (sfCbFullEnv_alg_sub_master ro Ψ Γrem) h

/-- **Closed Zero-Mock `725`-Fn `Func.wpRoInd` Soundness (`sfMasterTcCbEnv_sound`)**:
EVERY call accepted by `sfMasterTcCbClosedEnv ro Ψ` (`sfMasterTcCbEnv ro Ψ sfMasterBotRemEnv`) is
implemented by a real compiled C0 function `f ∈ sfMasterTcCbMod.fns` (`9` callback wrappers +
`102` cyclic TypeChecker fns + `614` unique compiled lower/algebraic fns = **`725` unique fns**,
`0` mocks, `0` `Env.override` shadowing, `0` externs, `0` exits!) whose `.body` satisfies
`Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ`! -/
theorem sfMasterTcCbEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfMasterTcCbClosedEnv ro Ψ nm as bs xs m Q X →
      ∃ f ∈ sfMasterTcCbMod.fns,
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfMasterTcCbClosedEnv ro Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  let Γbot := sfMasterBotRemEnv
  let Γmaster := sfMasterTcCbClosedEnv ro Ψ
  let domFull : List Sym := lkTcFullRecMod.fns.map Fn.name ++ sfFullCompiledTcMod.fns.map Fn.name
  obtain ⟨hDisjComp, hDisjRec, _, hNdCb⟩ := sfCbWrapperFns_disjoint_fullTc
  have hDisjDom : ∀ x ∈ sfCbWrapperFns.map Fn.name, x ∉ domFull := by
    intro x hx hmem
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hx
    rcases List.mem_append.mp hmem with h1 | h2
    · exact hDisjRec f hf h1
    · exact hDisjComp f hf h2
  have hDomFull : EnvDomSub (sfCbBaseEnv Ψ (envOr (sfAlgAllCompiledEnv Ψ) Γbot)) domFull := by
    intro g a b y m0 P _ hg
    obtain ⟨f, hf, hfn, _⟩ := sfFullTcEnv_bot_sound ro Ψ hΨM g a b y m0 P _ hg
    subst hfn
    rcases List.mem_append.mp hf with h1 | h2
    · exact List.mem_append_left _ (List.mem_map_of_mem h1)
    · exact List.mem_append_right _ (List.mem_map_of_mem h2)
  have hAsmSound : ∀ g a b y m0 P E,
      sfAssemblyFullEnv Ψ Γbot g a b y m0 P E →
      ∃ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
        f.name = g ∧ ∃ (has : f.as = a) (hrs : f.rs = b),
          Func.wpRoInd ro (sfAssemblyFullEnv Ψ Γbot) Ψ f.body
            (has ▸ y) m0 (fun r m' => P (hrs ▸ r) m') E := by
    intro g a b y m0 P E h
    by_cases hmem : g ∈ lkTcFullRecMod.fns.map Fn.name
    · have hRec := (Env.override_pos hmem).mp h
      rcases hRec with ⟨hsig, k, hk⟩ | ⟨hsig, _⟩
      · obtain ⟨f, hf, hsigEq⟩ := List.mem_map.mp hsig
        have hfn : f.name = g := congrArg Prod.fst hsigEq
        have has : f.as = a := congrArg (fun t => t.2.1) hsigEq
        have hrs : f.rs = b := congrArg (fun t => t.2.2) hsigEq
        subst hfn; subst has; subst hrs
        have hwp := lkTcFullRecMod_sound_rec (sfAssemblyExtEnv Ψ Γbot) f hf y m0 P E
          (Or.inl ⟨hsig, k, hk⟩)
        exact ⟨f, List.mem_append_left _ hf, rfl, rfl, rfl,
          func_wp_to_wpRoInd (wp_env_mono (sfAssemblyRec_envSub_full Ψ Γbot) _ m0 hwp)⟩
      · obtain ⟨ex, hex, hsigEq⟩ := List.mem_map.mp hsig
        have hExNm : ex.name = g := congrArg Prod.fst hsigEq
        exact absurd (hExNm.symm ▸ hmem) (lkTcFullRecExterns_no_internal ex hex)
    · have hExt := (Env.override_neg hmem).mp h
      rcases hExt with hComp | hBot
      · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
          sfAssemblyCompiledEnv_sound ro Ψ hΨM g a b y m0 P E hComp
        refine ⟨f, List.mem_append_right _ ?_, hfn, has, hrs,
          wpRoInd_env_lift_u (sfAssemblyCompiled_envSub_full ro Ψ hΨM Γbot) hwp⟩
        dsimp only [sfFullCompiledTcMod]
        rcases List.mem_append.mp hf with h1 | h2
        · simp [h1]
        · simp [h2]
      · exact False.elim hBot
  have hDomAsm : EnvDomSub (sfCbBaseEnv Ψ Γbot) domFull := by
    intro g a b y m0 P _ hg
    obtain ⟨f, hf, hfn, _⟩ := hAsmSound g a b y m0 P _ hg
    subst hfn
    rcases List.mem_append.mp hf with h1 | h2
    · exact List.mem_append_left _ (List.mem_map_of_mem h1)
    · exact List.mem_append_right _ (List.mem_map_of_mem h2)
  have hMemTail : ∀ f ∈ lkTcFullRecMod.fns ++ sfFullCompiledTcMod.fns,
      f ∈ sfMasterTcCbMod.fns := fun f hf => by
    dsimp only [sfMasterTcCbMod]
    rcases List.mem_append.mp hf with h1 | h2
    · simp [h1]
    · simp [h2]
  intro nm as bs xs m Q X h
  rcases h with hFull | (hCbAlg | hCbBot)
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfFullTcEnv_bot_sound ro Ψ hΨM nm as bs xs m Q X hFull
    exact ⟨f, hMemTail f hf, hfn, has, hrs,
      wpRoInd_env_lift_u (sfFullTcEnv_sub_master ro Ψ Γbot) hwp⟩
  · by_cases hcb : nm ∈ sfCbWrapperFns.map Fn.name
    · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        foldFnEnv_mem_sound_u (fun _ _ _ _ _ _ _ _ hg => hg) hDomFull hNdCb hDisjDom
          nm as bs xs m Q X hcb hCbAlg
      exact ⟨f, by dsimp only [sfMasterTcCbMod]; simp [hf], hfn, has, hrs,
        wpRoInd_env_lift_u (sfCbFullEnv_alg_sub_master ro Ψ Γbot) hwp⟩
    · rw [sfCbFullEnv, foldFnEnv_eq_of_not_mem hcb] at hCbAlg
      obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        sfFullTcEnv_bot_sound ro Ψ hΨM nm as bs xs m Q (fun _ _ _ _ => False) hCbAlg
      exact ⟨f, hMemTail f hf, hfn, has, hrs,
        wpRoInd_xFalse_to_any_u (wpRoInd_env_lift_u (sfFullTcEnv_sub_master ro Ψ Γbot) hwp)⟩
  · by_cases hcb : nm ∈ sfCbWrapperFns.map Fn.name
    · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        foldFnEnv_mem_sound_u (fun _ _ _ _ _ _ _ _ hg => hg) hDomAsm hNdCb hDisjDom
          nm as bs xs m Q X hcb hCbBot
      exact ⟨f, by dsimp only [sfMasterTcCbMod]; simp [hf], hfn, has, hrs,
        wpRoInd_env_lift_u (sfCbFullEnv_sub_master ro Ψ Γbot) hwp⟩
    · rw [sfCbFullEnv, foldFnEnv_eq_of_not_mem hcb] at hCbBot
      obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
        hAsmSound nm as bs xs m Q (fun _ _ _ _ => False) hCbBot
      have hLeBot : Env.le (sfCbBaseEnv Ψ Γbot) (sfCbFullEnv ro Ψ Γbot) :=
        foldFnEnv_le (fun _ _ _ _ _ _ _ _ hg => hg) hDomAsm hNdCb hDisjDom
      have hwpMaster := func_wpRoInd_lift_xFalse_u
        (fun g a b y m0 P (hg : sfAssemblyFullEnv Ψ Γbot g a b y m0 P (fun _ _ _ _ => False)) =>
          sfCbFullEnv_sub_master ro Ψ Γbot g a b y m0 P _ (hLeBot g a b y m0 P _ hg)) hwp
      exact ⟨f, hMemTail f hf, hfn, has, hrs, wpRoInd_xFalse_to_any_u hwpMaster⟩

/-! ## 3. ALL `34/34` Wave-E3 Targets (`25` Algebraic + `9` Callback Wrappers) -/

/-- Complete ordered list of ALL **`34/34`** Wave-E3 real compiled C0 targets (`25` algebraic
externs: `7` `AlgNatRec` + `11` `AlgExpr` + `5` `AlgLctx` + `2` `AlgLevel`, PLUS `9` real C0
callback wrappers in `sfCbWrapperFns`). -/
@[expose] def sfMasterAll34TargetFns : List Fn :=
  sfAlgAll25TargetFns ++ sfCbWrapperFns

theorem sfMasterAll34TargetFns_length : sfMasterAll34TargetFns.length = 34 := rfl

theorem sfMasterAll34TargetFns_nodup : (sfMasterAll34TargetFns.map Fn.name).Nodup := by
  decide

/-- **Literal `lkSfFullMod.fns` Membership of ALL `34/34` Wave-E3 Targets** (`25` algebraic externs
+ `9` callback wrappers, `0` mocks!). -/
theorem sfMasterAll34Targets_mem_lkSfFullMod :
    ∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns := by
  intro f hf
  rcases List.mem_append.mp hf with h25 | h9
  · exact sfAlgAll25Targets_mem_lkSfFullMod f h25
  · exact sfCbWrapperFns_sub_lkSfFullMod f h9

/-- **Literal `sfMasterTcCbMod.fns` Membership of ALL `34/34` Wave-E3 Targets** (`25` algebraic
externs + `9` callback wrappers)! -/
theorem sfMasterAll34Targets_mem_masterMod :
    ∀ f ∈ sfMasterAll34TargetFns, f ∈ sfMasterTcCbMod.fns := by
  intro f hf
  dsimp only [sfMasterTcCbMod]
  rcases List.mem_append.mp hf with h25 | h9
  · exact List.mem_append_right _ (sfAlg25_mem_fullCompiledTcMod_u f h25)
  · exact List.mem_append_left _ (List.mem_append_left _ h9)

/-- Direct extraction of ALL **`9/9`** real compiled C0 callback wrappers inside
`sfMasterTcCbEnv ro Ψ Γrem` (`0` `Γrem` needed!). -/
theorem sfMasterTcCbEnv_has_all9_wrappers (ro : RoState) (Ψ : CodeSpecEnv) (Γrem : Env) :
    let Γ := sfMasterTcCbEnv ro Ψ Γrem
    let Γalg := envOr (sfAlgAllCompiledEnv Ψ) Γrem
    Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
    Γ.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) ∧
    Γ.Has "lk_sf_alloc_tc" sfCbAllocTcSpec ∧
    Γ.Has "lk_sf_free_tc" sfCbFreeTcSpec ∧
    Γ.Has "lk_sf_ind_is_def_eq"
      (lkSfIndIsDefEqSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ad_check"
      (lkSfAdExprCbSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_check" [i64, i64, i64] [i64]) sfCbFreeTcSpec 13#32) ∧
    Γ.Has "lk_sf_ad_ensure_sort"
      (lkSfAdExprCbSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" [i64, i64, i64] [i64]) sfCbFreeTcSpec 7#32) ∧
    Γ.Has "lk_sf_ad_is_prop"
      (lkSfAdIsPropSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_prop" [i64, i64] [i32]) sfCbFreeTcSpec) ∧
    Γ.Has "lk_sf_ad_is_def_eq"
      (lkSfAdIsDefEqSpec sfCbAllocTcSpec
        (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32]) sfCbFreeTcSpec) := by
  let Γalg := envOr (sfAlgAllCompiledEnv Ψ) Γrem
  have hL : ∀ {nm as bs} {S : Spec as bs},
      (sfCbFullEnv ro Ψ Γalg).Has nm S → (sfMasterTcCbEnv ro Ψ Γrem).Has nm S :=
    fun h xs m Q X hs => sfCbFullEnv_alg_sub_master ro Ψ Γrem _ _ _ xs m Q X (h xs m Q X hs)
  have h5 := sfCbFullEnv_has_all_5_callbacks ro Ψ Γalg
  exact ⟨hL (sfCbFullEnv_has_tc_err_to_ad_err ro Ψ Γalg),
    hL (sfCbFullEnv_has_sync_ctx_env ro Ψ Γalg),
    hL (sfCbFullEnv_has_alloc_tc ro Ψ Γalg),
    hL (sfCbFullEnv_has_free_tc ro Ψ Γalg),
    hL h5.1, hL h5.2.1, hL h5.2.2.1, hL h5.2.2.2.1, hL h5.2.2.2.2⟩

/-- Direct extraction of ALL **`25/25`** real compiled C0 algebraic externs (`7` `AlgNatRec` +
`11` `AlgExpr` + `5` `AlgLctx` + `2` `AlgLevel`) inside `sfMasterTcCbEnv ro Ψ Γrem`
(`0` `Γrem` needed!). -/
theorem sfMasterTcCbEnv_has_all25_alg (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) (Γrem : Env) :
    let Γ := sfMasterTcCbEnv ro Ψ Γrem
    (Γ.Has "lk_nat_succ" lkNatSuccViewSpec ∧
     Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec ∧
     Γ.Has "lk_nat_lit_to_ctor" lkNatLitToCtorLiveSpec ∧
     Γ.Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec ∧
     Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec ∧
     Γ.Has "lk_tc_is_constructor_app" (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec) ∧
     Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec) ∧
    SfAlgExprUnifiedBundle Γ ∧
    (Γ.Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec ∧
     Γ.Has "lk_lctx_mk_ldecl_fresh" lkLctxMkLdeclFreshExtSpec ∧
     Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec ∧
     Γ.Has "lk_lctx_mk_binding"
       (lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     Γ.Has "lk_lctx_mk_pi"
       (lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     Γ.Has "lk_lctx_mk_lambda"
       (lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec)) ∧
    (Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentTwoZoneSpec ∧
     Γ.Has "lk_tc_level_list_equiv" (lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec)) := by
  have hSub := sfFullCompiledTcEnv_sub_master ro Ψ hΨM Γrem
  have hL : ∀ {nm as bs} {S : Spec as bs},
      (sfFullCompiledTcEnv Ψ).Has nm S → (sfMasterTcCbEnv ro Ψ Γrem).Has nm S :=
    fun h xs m Q X hs => hSub _ _ _ xs m Q X (h xs m Q X hs)
  have hN := sfFullCompiledTcEnv_algNatRec Ψ
  have hE := sfFullCompiledTcEnv_algExpr Ψ
  have hC := sfFullCompiledTcEnv_algLctx Ψ
  have hV := sfFullCompiledTcEnv_algLevel Ψ
  exact ⟨⟨hL hN.1, hL hN.2.1, hL hN.2.2.1, hL hN.2.2.2.1, hL hN.2.2.2.2.1,
      hL hN.2.2.2.2.2.1, hL hN.2.2.2.2.2.2⟩,
    { hMkBVar := hL hE.hMkBVar, hMkLam := hL hE.hMkLam, hMkProj := hL hE.hMkProj
      hMkIMax := hL hE.hMkIMax, hMkDontCare := hL hE.hMkDontCare
      hObjVecFree := hL hE.hObjVecFree, hMkAppSlice := hL hE.hMkAppSlice
      hInstRev := hL hE.hInstRev, hInst := hL hE.hInst, hInst1 := hL hE.hInst1
      hCheapBeta := hL hE.hCheapBeta },
    ⟨hL hC.1, hL hC.2.1, hL hC.2.2.1, hL hC.2.2.2.1, hL hC.2.2.2.2.1, hL hC.2.2.2.2.2⟩,
    ⟨hL hV.1, hL hV.2⟩⟩

/-- **Master `34/34` Target Certificate (`sfMasterTcCbEnv_has_all34_targets`)**:
jointly proves literal membership in BOTH `lkSfFullMod.fns` and `sfMasterTcCbMod.fns`, pairwise
distinctness (`34` unique names), AND direct `.Has` callability of ALL `25/25` algebraic externs
+ ALL `9/9` real C0 callback wrappers inside `sfMasterTcCbEnv ro Ψ Γrem` (`0` `Γrem` needed!). -/
theorem sfMasterTcCbEnv_has_all34_targets (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, TypeChecker.EngineWpState.SpecMono (Ψ p as bs)) (Γrem : Env) :
    let Γ := sfMasterTcCbEnv ro Ψ Γrem
    let Γalg := envOr (sfAlgAllCompiledEnv Ψ) Γrem
    sfMasterAll34TargetFns.length = 34 ∧
    (sfMasterAll34TargetFns.map Fn.name).Nodup ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ lkSfFullMod.fns) ∧
    (∀ f ∈ sfMasterAll34TargetFns, f ∈ sfMasterTcCbMod.fns) ∧
    (Γ.Has "lk_nat_succ" lkNatSuccViewSpec ∧
     Γ.Has "lk_expr_to_nat_val" lkExprToNatValLiveSpec ∧
     Γ.Has "lk_nat_lit_to_ctor" lkNatLitToCtorLiveSpec ∧
     Γ.Has "lk_reduce_nat_binop" lkReduceNatBinopLiveSpec ∧
     Γ.Has "lk_tc_get_rec_rule_for" lkTcGetRecRuleForSpec ∧
     Γ.Has "lk_tc_is_constructor_app" (lkTcIsConstructorAppSpec lkSfEnvFindRtLocalSpec) ∧
     Γ.Has "lk_tc_is_quot_name" lkTcIsQuotNameSpec) ∧
    SfAlgExprUnifiedBundle Γ ∧
    (Γ.Has "lk_lctx_mk_cdecl_fresh" lkLctxMkCdeclFreshExtSpec ∧
     Γ.Has "lk_lctx_mk_ldecl_fresh" lkLctxMkLdeclFreshExtSpec ∧
     Γ.Has "lk_lctx_validate_fvars" lkLctxValidateFvarsSpec ∧
     Γ.Has "lk_lctx_mk_binding"
       (lkLctxMkBindingExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     Γ.Has "lk_lctx_mk_pi"
       (lkLctxMkPiExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec) ∧
     Γ.Has "lk_lctx_mk_lambda"
       (lkLctxMkLambdaExtSpec lkExprAbstractFastSpec lkExprHasLooseBVarFastSpec
         lkExprLowerLooseBVarsFastSpec)) ∧
    (Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentTwoZoneSpec ∧
     Γ.Has "lk_tc_level_list_equiv" (lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec)) ∧
    (Γ.Has "lk_sf_tc_err_to_ad_err" lkSfTcErrToAdErrSpec ∧
     Γ.Has "lk_sf_sync_ctx_env" (lkSfSyncCtxEnvSpec lkTcStateClearCachesSpec) ∧
     Γ.Has "lk_sf_alloc_tc" sfCbAllocTcSpec ∧
     Γ.Has "lk_sf_free_tc" sfCbFreeTcSpec ∧
     Γ.Has "lk_sf_ind_is_def_eq"
       (lkSfIndIsDefEqSpec sfCbAllocTcSpec
         (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32]) sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ad_check"
       (lkSfAdExprCbSpec sfCbAllocTcSpec
         (sfAsmCallSpec Ψ Γalg "lk_tc_check" [i64, i64, i64] [i64]) sfCbFreeTcSpec 13#32) ∧
     Γ.Has "lk_sf_ad_ensure_sort"
       (lkSfAdExprCbSpec sfCbAllocTcSpec
         (sfAsmCallSpec Ψ Γalg "lk_tc_ensure_sort" [i64, i64, i64] [i64]) sfCbFreeTcSpec 7#32) ∧
     Γ.Has "lk_sf_ad_is_prop"
       (lkSfAdIsPropSpec sfCbAllocTcSpec
         (sfAsmCallSpec Ψ Γalg "lk_tc_is_prop" [i64, i64] [i32]) sfCbFreeTcSpec) ∧
     Γ.Has "lk_sf_ad_is_def_eq"
       (lkSfAdIsDefEqSpec sfCbAllocTcSpec
         (sfAsmCallSpec Ψ Γalg "lk_tc_is_def_eq" [i64, i64, i64] [i32]) sfCbFreeTcSpec)) :=
  let ⟨hN, hE, hC, hV⟩ := sfMasterTcCbEnv_has_all25_alg ro Ψ hΨM Γrem
  ⟨sfMasterAll34TargetFns_length, sfMasterAll34TargetFns_nodup,
   sfMasterAll34Targets_mem_lkSfFullMod, sfMasterAll34Targets_mem_masterMod,
   hN, hE, hC, hV, sfMasterTcCbEnv_has_all9_wrappers ro Ψ Γrem⟩

/-- Exact component counts (`9` callback wrappers + `102` cyclic `lkTcFullRecMod` + `34` Wave-E3
targets: `25` algebraic externs + `9` callback wrappers). -/
theorem sfMasterTcCbMod_slice_counts :
    sfCbWrapperFns.length = 9 ∧ lkTcFullRecMod.fns.length = 102 ∧
    sfMasterAll34TargetFns.length = 34 :=
  ⟨rfl, by decide, rfl⟩

end

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfMasterTcCbMod
#assert_std3 sfMasterBotRemEnv
#assert_std3 sfMasterTcCbEnv
#assert_std3 sfMasterTcCbClosedEnv
#assert_std3 sfCbWrapperFns_disjoint_fullTc
#assert_std3 sfFullTcEnv_bot_sound
#assert_std3 sfFullCompiledTcEnv_sub_master
#assert_std3 sfFullTcEnv_sub_master
#assert_std3 sfCbFullEnv_sub_master
#assert_std3 sfCbFullEnv_alg_sub_master
#assert_std3 sfMasterTcCbEnv_lift_wpRoInd_fullTc
#assert_std3 sfMasterTcCbEnv_lift_wpRoInd_compiled
#assert_std3 sfMasterTcCbEnv_lift_wpRoInd_cb
#assert_std3 sfMasterTcCbEnv_sound
#assert_std3 sfMasterAll34TargetFns
#assert_std3 sfMasterAll34TargetFns_length
#assert_std3 sfMasterAll34TargetFns_nodup
#assert_std3 sfMasterAll34Targets_mem_lkSfFullMod
#assert_std3 sfMasterAll34Targets_mem_masterMod
#assert_std3 sfMasterTcCbEnv_has_all9_wrappers
#assert_std3 sfMasterTcCbEnv_has_all25_alg
#assert_std3 sfMasterTcCbEnv_has_all34_targets
#assert_std3 sfMasterTcCbMod_slice_counts

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCbUnifiedBase
