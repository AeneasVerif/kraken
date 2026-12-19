/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObsSort8
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Additive `BetaSafe` `102`-Fn `lkTcFullRecMod` Lift & Exact `tag = 6#32` Sharpness Theorem
(`SingleFile/UnivTcFullCicBetaSafe`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) additive analysis of lifting
`lkTcFullRecMod`'s `102`-fn mutual induction (`lkTcFullH_sound`) directly onto `SF-E3-Meta2`'s
`TcLowerDeepBetaSafeInvH` (`0` `BetaOneSoundCastB`!):

1. **Exact Surgical Diagnosis — Why `whnf_core` Hits `betaOneSoundCastB_iff_all_betaSafeExpr` on
   ONE Single Branch (`tag = 6#32` `.lam`)**:
   - **`whnfCore_nonLam_branches_betaSafe`** (**`0` `BetaOneSoundCastB`**!): proves that ALL
     non-`.lam` `TrExprS` return paths of `lean__tc_whnf_core_cached` (`sort`, `const`, `forallE`,
     `app`, `proj`, `lit`, and non-let `fvar` looking up `.bvar`) unconditionally satisfy
     `BetaSafeExpr` via `betaSafeExpr_of_nonLam`.
   - **HOWEVER**, `whnf_core_app_betaSafe_realizes` (`TcLowerDeepBetaSafeInvH.whnfPart`) calls
     `lean__tc_whnf_core` via `TcCalleeWhnfCoreBetaSafeH` on arbitrary application heads `f0` —
     which CAN be a `.lam` (`tag = 6#32`)! In `lean__tc_whnf_core_cached`, `tag = 6#32` takes the
     `heasy` fast path (`cInc` + return `e` unchanged!), so returning `r = e` forces
     `BetaSafeExpr` on that `.lam`!
   - **`LamBetaSafeCastB`** & **`lamBetaSafeCastB_iff_betaOneSoundCastB`**: refines
     `betaOneSoundCastB_iff_all_betaSafeExpr` to ONLY well-typed `.lam` expressions, proving
     `LamBetaSafeCastB ↔ BetaOneSoundCastB`!
   - **`whnfCore_tag6_betaSafe_forces_betaSafeExpr`**: directly unfolds real compiled
     `lkTcFullRecEnv Γext n "lean__tc_whnf_core"` → `lean__tc_whnf_core_cached` on the `tag = 6#32`
     branch for any live `.proj`-free `.lam` `e`, proving that `TcCalleeWhnfCoreBetaSafeH` on
     `lkTcFullRecEnv` literally extracts `BetaSafeExpr` on `e`'s lambda!
   - **`obstruct_lamBetaSafeCastB_quot_sort8`** (**`0` hypotheses, `isForall = false`!**): on
     genuine `WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot`, proves
     `¬ LamBetaSafeCastB` and exhibits a well-typed `.lam` refuting `BetaSafeExpr` — showing
     honestly (ZERO `→ False` smuggling!) why an unconditional `0`-`BetaOneSoundCastB` lift of
     `lkTcFullRecMod`'s `102`-fn mutual induction over `TcLowerDeepBetaSafeInvH` is mathematically
     blocked at `Sort 8` without `+1` binder headroom (`LamBetaSafeCastB`).
2. **Positive `TcLowerDeepBetaSafeInvH` + `LamBetaSafeCastB` `102`-Fn & `102 + 614`-Fn Lifts**:
   - `tcLowerDeepInvH_of_betaSafe_and_lamBetaSafe`,
   - `lkTcFullH_betaSafe_sound` (all 6 top-level `102`-fn `lkTcFullRecMod` entry points),
   - `sfZeroAlg_lkTcFullWithLive_betaSafe_sound` (all 6 top-level `102 + 614`-fn `sfFullTcEnv`
     entry points directly from `TcLowerDeepBetaSafeInvH` + `LamBetaSafeCastB`!).
3. **`0`-Hypothesis Joint Sharpness & Lift Witness (`nv_betaSafe_sharpness_and_lift_zero_hyp`)**:
   - Verified `isForall = false` at compile time, exercising the `(budQuot8Top, envQuot)` `Sort 8`
     obstruction, the **non-vacuous biconditional at `n = 2`** (`TcCalleeWhnfCoreBetaSafeH ...
     (lkTcFullRecEnv (bsExt2 pLam pSort0) 2) ... ↔ BetaSafeExpr ... (.lam (.sort .zero) (.sort
     .zero))`) on a memory-tracking `invH` + complete `bsExt2` (`pLam ↦ 6#32`, `pSort0 ↦ 3#32`,
     `lk_inc`, `lk_tc_set_err`), AND the `0`-`BetaOneSoundCastB` non-`.lam` path! -/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBetaSafe

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Cert (envQuot envEq vEqDecl)
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound (lkExprNoProj trProjFields_extract)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Whnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Infer
open LeanQbe.T.Examples.LeanKernel.TypeChecker.DefEq
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpWhnf
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullRec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (kBudget)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
  (SfUnifiedTcCfg SfUnifiedCicMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase (TcDeltaCastMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqStructCastBWpBase (TcDefEqStructCastBMeta)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicSound
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObs (addInduct_defeqs_iff)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMetaWhnfRecObsSort8
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpTop
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgTop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcFullCicBetaSafe leaked arch imports: {arch.toList}"

private theorem trExprS_noProj_det_bs {env : Spec.VEnv} {lkenv : LkEnv} {lps : List LkName} :
    ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      lkExprNoProj e →
      TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 → e1 = e2 := by
  intro Δ e e1 e2 hnp h1 h2
  induction h1 generalizing e2 with
  | bvar hl =>
    cases h2 with | bvar hl2 => rw [hl] at hl2; exact Option.some.inj hl2
  | fvar hl =>
    cases h2 with | fvar hl2 => rw [hl] at hl2; exact Option.some.inj hl2
  | sort hl =>
    cases h2 with | sort hl2 => rw [hl] at hl2; exact congrArg VExpr.sort (Option.some.inj hl2)
  | const hl =>
    cases h2 with
    | const hl2 => rw [hl] at hl2; exact congrArg (VExpr.const _) (Option.some.inj hl2)
  | app _ _ ihf iha =>
    cases h2 with
    | app hf2 ha2 => rw [ihf hnp.1 hf2, iha hnp.2 ha2]
  | lam _ _ ihd ihb =>
    cases h2 with
    | lam hd2 hb2 =>
      have hdeq := ihd hnp.1 hd2
      subst hdeq
      exact congrArg (VExpr.lam _) (ihb hnp.2 hb2)
  | forallE _ _ ihd ihb =>
    cases h2 with
    | forallE hd2 hb2 =>
      have hdeq := ihd hnp.1 hd2
      subst hdeq
      exact congrArg (VExpr.forallE _) (ihb hnp.2 hb2)
  | letE _ _ _ _ _ ihd ihv ihb =>
    cases h2 with
    | letE hd2 hv2 _ _ hb2 =>
      have hdeq := ihd hnp.1 hd2
      have hveq := ihv hnp.2.1 hv2
      subst hdeq; subst hveq
      exact ihb hnp.2.2 hb2
  | lit => cases h2; rfl
  | mdata _ ih => cases h2 with | mdata h2' => exact ih hnp h2'
  | proj => exact False.elim hnp

private theorem lkTcFullRecEnv_whnfCore_elim {Γext : Env} {n : Nat} {xs : Tup Val t3bb}
    {m : Mem 64} {Q : Post tExpE} {X : XPost}
    (h : lkTcFullRecEnv Γext n "lean__tc_whnf_core" t3bb tExpE xs m Q X) :
    ∃ n0, n = n0 + 1 ∧
      leanTcWhnfCoreSpec (lkTcFullStepPrev Γext n0) xs m Q X := by
  cases n with
  | zero => exact False.elim h
  | succ n0 =>
    refine ⟨n0, rfl, ?_⟩
    have hmem : lean__tc_whnf_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    have h' : lkTcFullStepEnv (lkTcFullStepPrev Γext n0) lean__tc_whnf_core.name
        t3bb tExpE xs m Q X := h
    have hcore := (lkTcFullStepEnv_core (Γc := lkTcFullStepPrev Γext n0) hmem).mp h'
    dsimp only [lkTcCoreStepEnv, lean__tc_whnf_core, Fn.name] at hcore
    exact hcore

private theorem lkTcFullRecEnv_whnfCoreCached_elim {Γext : Env} {n : Nat} {xs : Tup Val t3bbb}
    {m : Mem 64} {Q : Post tExpE} {X : XPost}
    (h : lkTcFullRecEnv Γext n "lean__tc_whnf_core_cached" t3bbb tExpE xs m Q X) :
    ∃ n0, n = n0 + 1 ∧
      leanTcWhnfCoreCachedSpec (lkTcFullStepPrev Γext n0) xs m Q X := by
  cases n with
  | zero => exact False.elim h
  | succ n0 =>
    refine ⟨n0, rfl, ?_⟩
    have hmem : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by
      dsimp only [lkTcWhnfRemFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    have h' : lkTcFullStepEnv (lkTcFullStepPrev Γext n0) lean__tc_whnf_core_cached.name
        t3bbb tExpE xs m Q X := h
    have hrem := (lkTcFullStepEnv_whnfRem (Γc := lkTcFullStepPrev Γext n0) hmem).mp h'
    dsimp only [lkTcWhnfRemStepEnv, lean__tc_whnf_core_cached, Fn.name] at hrem
    exact hrem

private theorem lkTcFullStepPrev_ext_elim {Γext : Env} {n0 : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hNotFn : (nm, as, bs) ∉ lkTcFullRecMod.fns.map Fn.sig)
    (h : lkTcFullStepPrev Γext n0 nm as bs xs m Q X) :
    Γext nm as bs xs m Q X := by
  rcases h with ⟨hfn, _⟩ | ⟨_, hext⟩
  · exact absurd hfn hNotFn
  · exact hext

private theorem lkTcFullStepPrev_fn_elim {Γext : Env} {n0 : Nat} {nm : Sym} {as bs : List Ty}
    {xs : Tup Val as} {m : Mem 64} {Q : Post bs} {X : XPost}
    (hNotExt : (nm, as, bs) ∉ lkTcFullRecMod.externs.map Extern.sig)
    (h : lkTcFullStepPrev Γext n0 nm as bs xs m Q X) :
    ∃ j < n0 + 1, lkTcFullRecEnv Γext j nm as bs xs m Q X := by
  rcases h with ⟨_, hbel⟩ | ⟨hex, _⟩
  · exact (lkTcFullRecBelow_iff Γext (n0 + 1) nm as bs xs m Q X).mp hbel
  · exact absurd hex hNotExt

private theorem whnfCoreCached_not_ext_bs :
    ("lean__tc_whnf_core_cached", t3bbb, tExpE) ∉ lkTcFullRecMod.externs.map Extern.sig := by
  intro hm
  obtain ⟨e, he, hsig⟩ := List.mem_map.mp hm
  have hno := lkTcFullRecExterns_no_internal e he
  have hnm : e.name = "lean__tc_whnf_core_cached" := congrArg Prod.fst hsig
  rw [hnm] at hno
  exact hno (List.mem_map.mpr ⟨lean__tc_whnf_core_cached,
    lkTcFullRecMod_mem_whnfRem (by
      dsimp only [lkTcWhnfRemFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)), rfl⟩)

private theorem lkObjTag_not_fn_bs :
    ("lk_obj_tag", t1, [i32]) ∉ lkTcFullRecMod.fns.map Fn.sig := by
  intro hm
  obtain ⟨f, hf, hsig⟩ := List.mem_map.mp hm
  have hnm : f.name = "lk_obj_tag" := congrArg Prod.fst hsig
  have hex : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs := by
    have hbool : (lkTcFullRecExterns.any fun e =>
        e.name == "lk_obj_tag" && Ty.listBeq e.as t1 && Ty.listBeq e.rs [i32]) = true := by decide
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hbool
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
    rcases e with ⟨nm', as', rs'⟩; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he
  exact lkTcFullRecExterns_no_internal _ hex (List.mem_map.mpr ⟨f, hf, hnm⟩)

private theorem lkInc_not_fn_bs :
    ("lk_inc", t1, []) ∉ lkTcFullRecMod.fns.map Fn.sig := by
  intro hm
  obtain ⟨f, hf, hsig⟩ := List.mem_map.mp hm
  have hnm : f.name = "lk_inc" := congrArg Prod.fst hsig
  have hex : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs := by
    have hbool : (lkTcFullRecExterns.any fun e =>
        e.name == "lk_inc" && Ty.listBeq e.as t1 && Ty.listBeq e.rs []) = true := by decide
    obtain ⟨e, he, heq⟩ := List.any_eq_true.mp hbool
    simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
    rcases e with ⟨nm', as', rs'⟩; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he
  exact lkTcFullRecExterns_no_internal _ hex (List.mem_map.mpr ⟨f, hf, hnm⟩)

private theorem trLit_ne_lam_bs (l : LkLiteral) (A b : VExpr) : trLit l ≠ .lam A b := by
  cases l with
  | natVal n =>
    cases n <;> simp [trLit, trNatLit, vNatZero, vNatSucc]
  | strVal bs =>
    simp [trLit, trStrLit]

private theorem trProj_ne_lam_bs {env : Spec.VEnv} {lkenv : LkEnv} {U : Nat} {Γ : List VExpr}
    {sname : LkName} {idx : Nat} {e' eTy projE projTy : VExpr}
    (h : TrProj env lkenv U Γ sname idx e' eTy projE projTy) (A b : VExpr) :
    projE ≠ .lam A b := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfields⟩ := h
  obtain ⟨_, _, _, hrec⟩ := trProjFields_extract hfields
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hEq, _⟩ := hrec
  rw [hEq, VExpr.apps_append]
  simp only [VExpr.apps, List.foldl_cons, List.foldl_nil]
  intro hc; cases hc

private theorem envQuot_defeqs_appInv_bs :
    DefEqsAppInvCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) := by
  intro df _ hd _ _
  have hAllLams : (∃ A b, df.lhs = .lam A b) ∧ (∃ A b, df.rhs = .lam A b) := by
    simp only [envQuot, VEnv.addQuot, VEnv.addDefEqList, VEnv.addConstRaw, List.mem_cons,
      List.not_mem_nil, or_false] at hd
    rcases hd with hEq | rfl | rfl
    · rw [show envEq = VInductDecl.addInduct vEqDecl Spec.VEnv.empty from rfl,
        addInduct_defeqs_iff] at hEq
      rcases hEq with hE | hEqDF
      · exact False.elim hE
      · have hAllBool : vEqDecl.allDefEqs.all (fun d =>
            match d.lhs, d.rhs with
            | .lam _ _, .lam _ _ => true
            | _, _ => false) = true := by decide
        have hdB := List.all_eq_true.mp hAllBool df hEqDF
        cases hL : df.lhs <;> cases hR : df.rhs <;> simp [hL, hR] at hdB
        exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
    · exact ⟨⟨_, _, rfl⟩, ⟨_, _, rfl⟩⟩
  obtain ⟨⟨_, _, hL⟩, ⟨_, _, hR⟩⟩ := hAllLams
  rw [hL, hR]; exact ⟨(fun _ _ h => by cases h), (fun _ _ h => by cases h)⟩

private theorem loadVal_cell32_bs {p : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) p v ⋆ R) m) : loadVal m i32 p = some v :=
  loadVal_cell (t := i32) (by decide) h

private theorem bsAt_cons {a b : BitVec 64} {bs1 bs2 : List UInt8} {P : Mem 64 → Prop}
    (haddr : a + BitVec.ofNat 64 bs1.length = b) (hlen : bs1.length + bs2.length ≤ 2 ^ 64)
    (hP : Eq (bs2.At b) = P) : Eq ((bs1 ++ bs2).At a) = (Eq (bs1.At a) ⋆ P) := by
  rw [← hP, ← haddr]; exact Mem.At_append_sep bs1 bs2 a hlen

private theorem lkDecStep_pres_allStuck_bs {H H0 H1 : LkHeapMap} {S_prot : BitVec 64 → Prop}
    {o : BitVec 64} (hStuck : ∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt)
    (hextH0 : LkHeapExt H H0) (hst : LkDecStep S_prot o H0 H1) : LkHeapExt H H1 := by
  have hall : ∀ p oH, H p = some oH → ∃ o1, H1 p = some o1 ∧ o1.pay = oH.pay ∧
      o1.hdr.tag = oH.hdr.tag ∧ o1.hdr.other = oH.hdr.other ∧ o1.hdr.csSz = oH.hdr.csSz ∧
      o1.hdr.rc = lkRcStuckSt := fun p oH hp => by
    obtain ⟨o0, ho0, hpay0, ht0, ho0', hcs0⟩ := hextH0.1 p oH trivial hp
    have hsk0 : o0.hdr.rc = lkRcStuckSt := by
      rcases hextH0.2 p oH o0 (2 ^ 31) hp ho0 (Or.inr (hStuck p oH hp)) with ⟨hlt, hub⟩ | hsk'
      · omega
      · exact hsk'
    exact ⟨o0, hst.2.2.2.2 p o0 ho0 hsk0, hpay0, ht0, ho0', hcs0, hsk0⟩
  refine ⟨fun p oH _ hp => let ⟨o1, h1, h2, h3, h4, h5, _⟩ := hall p oH hp
    ⟨o1, h1, h2, h3, h4, h5⟩,
    fun p oH o1 _ hp h1 _ => let ⟨o1', h1', _, _, _, _, hsk⟩ := hall p oH hp
      by rw [h1] at h1'; cases h1'; exact Or.inr hsk⟩

private theorem lkHandlesSafe_of_allStuck_bs {H : LkHeapMap} {S0 : BitVec 64 → Prop}
    (hStuck : ∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt) :
    ∀ {l : List (BitVec 64)} {Hcur : LkHeapMap},
      LkHeapExt H Hcur → (∀ x ∈ l, LkLiveObjAtH H x) → LkHandlesSafe Hcur S0 l
  | [], _, _, _ => trivial
  | a :: rest, Hcur, hextC, hAll => by
    intro H0 _ _ hext0
    have hextH0 := hextC.trans hext0
    refine ⟨?_, fun H1 _ _ hst => lkHandlesSafe_of_allStuck_bs hStuck
      (lkDecStep_pres_allStuck_bs hStuck hextH0 hst)
      fun x hx => hAll x (List.mem_cons_of_mem _ hx)⟩
    rcases hAll a List.mem_cons_self with rfl | hsc | ⟨oa, hoa⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl hsc)
    · obtain ⟨oa0, hoa0, _⟩ := hextH0.1 a oa trivial hoa
      have hsk0 : oa0.hdr.rc = lkRcStuckSt := by
        rcases hextH0.2 a oa oa0 (2 ^ 31) hoa hoa0 (Or.inr (hStuck a oa hoa)) with
          ⟨hlt, hub⟩ | hsk'
        · omega
        · exact hsk'
      exact Or.inr (Or.inr (Or.inl ⟨oa0, hoa0, Or.inr hsk0⟩))

private theorem freshOwnedH_of_allStuck_bs {H : LkHeapMap} {S0 : BitVec 64 → Prop} {r : BitVec 64}
    (hStuck : ∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt)
    (hfp : LiveFootprint H S0) (hr : LkLiveObjAtH H r) : FreshOwnedH H H S0 r := by
  refine ⟨borrowStepH_refl S0 H, ?_, fun S1 hs1 hs2 _ _ hhs _ =>
    lkHandlesSafe_of_allStuck_bs hStuck (LkHeapExt.refl H) fun x hx => by
      simp only [List.mem_append, List.mem_cons] at hx
      rcases hx with h1 | rfl | h2
      · exact hfp.2 x (hhs x (List.mem_append_left _ h1))
      · exact hr
      · exact hfp.2 x (hhs x (List.mem_append_right _ h2))⟩
  rcases hr with rfl | hsc | ⟨or, hor⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr (Or.inl ⟨or, hor, Or.inr (hStuck r or hor)⟩))

private theorem lkExtern_mem_bs {nm : Sym} {as bs : List Ty}
    (h : (lkTcFullRecExterns.any fun e =>
      e.name == nm && Ty.listBeq e.as as && Ty.listBeq e.rs bs) = true) :
    Extern.mk nm as bs ∈ lkTcFullRecMod.externs := by
  obtain ⟨e, he, heq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq, Ty.listBeq_iff_eq] at heq
  rcases e with ⟨nm', as', rs'⟩; rcases heq with ⟨⟨rfl, rfl⟩, rfl⟩; exact he

public section

/-! ## 1. Exact `.lam`-Only Sharpness Equivalence & Non-`.lam` `whnf_core` Classification -/

/-- Complete concrete external environment (`bsExt2 pLam pSort0`) for our 2-object live heap
(`pLam ↦ 6#32`, `pSort0 ↦ 3#32`, no-op `lk_inc` on stuck `pLam`/`pSort0`, and `lk_tc_set_err`)
enabling a genuinely non-vacuous `TcCalleeWhnfCoreBetaSafeH ↔ BetaSafeExpr` biconditional at
`n = 2`! -/
@[expose] def bsExt2 (pLam pSort0 : BitVec 64) : Env := fun nm as bs xs m Q _ =>
  (nm = "lk_obj_tag" ∧ ∃ (ha : as = t1) (hb : bs = [i32]),
    (((ha ▸ xs).1 = pLam ∧ Q (hb ▸ (6#32, ())) m) ∨
     ((ha ▸ xs).1 = pSort0 ∧ Q (hb ▸ (3#32, ())) m))) ∨
  (nm = "lk_inc" ∧ ∃ (ha : as = t1) (hb : bs = []),
    ((ha ▸ xs).1 = pLam ∨ (ha ▸ xs).1 = pSort0) ∧ Q (hb ▸ ()) m) ∨
  (nm = "lk_tc_set_err" ∧ ∃ (hb : bs = []), Q (hb ▸ ()) m)

/-- **Exact `.lam`-Only Beta-Safety Property (`LamBetaSafeCastB`):**
The exact residual required on the `tag = 6#32` (`.lam`) `heasy` branch of
`lean__tc_whnf_core_cached` when `whnf_core_app_betaSafe_realizes` invokes `lean__tc_whnf_core`
(`TcCalleeWhnfCoreBetaSafeH`) on arbitrary application heads `f0`. -/
@[expose] def LamBetaSafeCastB (InBound : Nat → Prop) (bud : VBudget) (env : SpecVEnv)
    (oc : VName → Nat → Nat → Nat → Nat → Nat → Prop) (v : Nat → Nat) : Prop :=
  ∀ {lps : List LkName} {Δ : VLCtx} {A b : VExpr},
    (∃ T, HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.lam A b) T) →
    BetaSafeExpr InBound bud env oc lps v Δ (.lam A b)

/-- **Exact Sharpness Equivalence (`lamBetaSafeCastB_iff_betaOneSoundCastB`):**
Refines `SF-E3-Meta2`'s `betaOneSoundCastB_iff_all_betaSafeExpr` to ONLY well-typed `.lam`
expressions (the exact expressions returned unchanged on `lean__tc_whnf_core_cached`'s `tag =
6#32` branch!): `LamBetaSafeCastB` is **mathematically equivalent** to `BetaOneSoundCastB`! -/
theorem lamBetaSafeCastB_iff_betaOneSoundCastB {InBound bud env oc v}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf) :
    LamBetaSafeCastB InBound bud env oc v ↔ BetaOneSoundCastB InBound bud env oc v := by
  refine ⟨fun hLam => ?_, fun hBeta _ _ _ _ _ => betaSafeExpr_of_betaOne hcl happ hcur hBeta⟩
  intro lps Δ A b a T hT
  obtain ⟨_, _, hLamT, _⟩ := isDefEqCastB_app_inv hcl happ hcur hT
  have h1 := hLam ⟨_, hLamT⟩ [A] b [a] T rfl (Nat.le_refl 1) hT
  simpa [VExpr.apps, VExpr.instList] using h1

/-- **Zero-`BetaOneSoundCastB` Non-`.lam` `whnf_core` Return-Path Classification
(`whnfCore_nonLam_branches_betaSafe`):**
Proves with **`0` `BetaOneSoundCastB`** and **`0` `LamBetaSafeCastB`** that EVERY non-`.lam`
return path of `lean__tc_whnf_core_cached` (`sort`, `const`, `forallE`, `app`, `proj`, `lit`, and
non-let `fvar` looking up `.bvar k`) unconditionally satisfies `BetaSafeExpr` — pinpointing
`tag = 6#32` (`.lam`) as the **SOLE** branch where `BetaOneSoundCastB` is forced! -/
theorem whnfCore_nonLam_branches_betaSafe {InBound bud env oc lkenv lps v Δ eE r'}
    (htr : TrExprS env lkenv lps Δ eE r')
    (hNonLamTag :
      (∃ u, eE = .sort u) ∨
      (∃ nm us, eE = .const nm us) ∨
      (∃ nm d b bi, eE = .forallE nm d b bi) ∨
      (∃ f a, eE = .app f a) ∨
      (∃ sn idx pe, eE = .proj sn idx pe) ∨
      (∃ l, eE = .lit l) ∨
      (∃ id k, eE = .fvar id ∧ Δ.lookupFVar id = some (.bvar k))) :
    BetaSafeExpr InBound bud env oc lps v Δ r' := by
  refine betaSafeExpr_of_nonLam fun A b heq => ?_
  rcases hNonLamTag with ⟨u, rfl⟩ | ⟨nm, us, rfl⟩ | ⟨nm, d, bd, bi, rfl⟩ |
      ⟨f, a, rfl⟩ | ⟨sn, idx, pe, rfl⟩ | ⟨l, rfl⟩ | ⟨id, k, rfl, hlu⟩
  · cases htr; cases heq
  · cases htr; cases heq
  · cases htr; cases heq
  · cases htr; cases heq
  · cases htr with | proj _ _ hproj => exact trProj_ne_lam_bs hproj A b heq
  · cases htr; exact trLit_ne_lam_bs l A b heq
  · cases htr with | fvar hlu' => rw [hlu] at hlu'; cases hlu'; cases heq

/-! ## 2. Executable C0 `tag = 6#32` Sharpness Theorem & `0`-Hyp `Sort 8` Obstruction -/

/-- **Executable C0 `tag = 6#32` Sharpness Theorem (`whnfCore_tag6_betaSafe_forces_betaSafeExpr`):**
Directly unfolds real compiled `lkTcFullRecEnv Γext n "lean__tc_whnf_core"` →
`lean__tc_whnf_core_cached` on the `tag = 6#32` (`heasy`) branch for ANY live `.proj`-free closed
`.lam` `e` (`err = 0`, `rd < maxRd`, `fuel > 0`): if `lkTcFullRecEnv Γext n` satisfies
`TcCalleeWhnfCoreBetaSafeH` (as required by `TcLowerDeepBetaSafeInvH.whnfPart`), then executing
the `tag = 6#32` branch on `e` **forces `BetaSafeExpr InBound bud env oc lps v Δ (.lam A b)`**! -/
theorem whnfCore_tag6_betaSafe_forces_betaSafeExpr
    {Frame : Type} {InBound bud env oc lkenv v rt tc invH Γext n}
    {H : LkHeapMap} {S : BitVec 64 → Prop} {Fr : Frame} {k : Nat} {Δ : VLCtx} {lps : List LkName}
    {e : BitVec 64} {nm : LkName} {dE bE : LkExpr} {bi : LkBinderInfo} {A b T : VExpr}
    {cr cp : Bool} {rd maxRd fuel : BitVec 64} {Rerr Rrec : Mem 64 → Prop} {m : Mem 64}
    (hInvWf : ∀ {H' Fr' Δ' lps' k' m'}, invH H' Fr' Δ' lps' k' m' → LkHeapWf H')
    (hm : invH H Fr Δ lps k m) (hfp : LiveFootprint H S) (hSe : S e)
    (hd : LiveExprIn H e (.lam nm dE bE bi))
    (hnp : lkExprNoProj (.lam nm dE bE bi)) (hlc : lkExprLC (.lam nm dE bE bi))
    (hcoh : TrExprCohSub InBound bud env oc lkenv lps v Δ (.lam nm dE bE bi))
    (htr : TrExprS env lkenv lps Δ (.lam nm dE bE bi) (.lam A b))
    (hLamT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx (.lam A b) T)
    (hErr0 : (cell (t := i32) (tc + 72#64) 0#32 ⋆ Rerr) m)
    (hRec0 : (cell64 (tc + 48#64) rd ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell64 (tc + 64#64) fuel ⋆ Rrec) m)
    (hUlt : rd.ult maxRd = true) (hFuel : fuel ≠ 0#64)
    (hTagExact : ∀ (m1 : Mem 64) (Q1 : Post [i32]) (X1 : XPost),
      Γext "lk_obj_tag" t1 [i32] (e, ()) m1 Q1 X1 → Q1 (6#32, ()) m1)
    (hIncExact : ∀ (m1 : Mem 64) (Q1 : Post []) (X1 : XPost),
      Γext "lk_inc" t1 [] (e, ()) m1 Q1 X1 → Q1 () m1)
    (hBS : TcCalleeWhnfCoreBetaSafeH Frame InBound bud env oc lkenv rt tc invH
      (lkTcFullRecEnv Γext n) k Δ lps v) :
    BetaSafeExpr InBound bud env oc lps v Δ (.lam A b) := by
  let Qtarget : Post tExpE := fun (ok, r, _, ()) m' =>
    ∃ H1, BorrowStepH S H H1 ∧ invH H1 Fr Δ lps k m' ∧
      (ok = true → FreshOwnedH H H1 S r ∧
        ∃ r', denVOfHC InBound bud env oc lkenv lps v H1 Δ r r' ∧
          IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx (.lam A b) r' T ∧
          BetaSafeExpr InBound bud env oc lps v Δ r')
  have hCall : lkTcFullRecEnv Γext n "lean__tc_whnf_core" t3bb tExpE (rt, tc, e, cr, cp, ()) m
      Qtarget (fun _ _ _ _ => False) :=
    hBS hm hfp hSe ⟨.lam nm dE bE bi, hd, hlc, hcoh, htr⟩ hLamT
      fun ok r err H1 m' hbr hm' hres => ⟨H1, hbr, hm', hres⟩
  obtain ⟨n0, _, hCore⟩ := lkTcFullRecEnv_whnfCore_elim hCall
  dsimp only [leanTcWhnfCoreSpec, cCall] at hCore
  obtain ⟨Q1, hWccCall, hImp1⟩ := hCore
  obtain ⟨j, _, hWcc⟩ := lkTcFullStepPrev_fn_elim whnfCoreCached_not_ext_bs hWccCall
  obtain ⟨j0, _, hCached⟩ := lkTcFullRecEnv_whnfCoreCached_elim hWcc
  dsimp only [leanTcWhnfCoreCachedSpec, scopedRecDepthEnter, mRd32] at hCached
  obtain ⟨errV, Rerr', hErr', hAfterErr⟩ := hCached
  have herrEq : errV = 0#32 :=
    Option.some.inj ((loadVal_cell32_bs hErr').symm.trans (loadVal_cell32_bs hErr0))
  subst herrEq
  rw [ite_eq_right (by decide)] at hAfterErr
  obtain ⟨rd', maxRd', fuel', Rrec', hRec', hAfterRec⟩ := hAfterErr
  have hrdEq : rd' = rd :=
    Option.some.inj ((loadVal_cell64 (by fperm hRec')).symm.trans
      (loadVal_cell64 (by fperm hRec0)))
  have hmaxEq : maxRd' = maxRd :=
    Option.some.inj ((loadVal_cell64 (by fperm hRec')).symm.trans
      (loadVal_cell64 (by fperm hRec0)))
  have hflEq : fuel' = fuel :=
    Option.some.inj ((loadVal_cell64 (by fperm hRec')).symm.trans
      (loadVal_cell64 (by fperm hRec0)))
  rw [hrdEq, hmaxEq, hflEq] at hRec' hAfterRec
  rw [ite_eq_right (by rw [hUlt]; decide), ite_eq_right hFuel] at hAfterRec
  let mMid := storeMem m i64 (tc + 48#64) (rd + 1#64)
  have hmMid : (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell64 (tc + 64#64) fuel ⋆ Rrec') mMid := by
    have h48 : (cell64 (tc + 48#64) rd ⋆
        (cell64 (tc + 56#64) maxRd ⋆ cell64 (tc + 64#64) fuel ⋆ Rrec')) m := by fperm hRec'
    have hs := (store_cell64 (rd + 1#64) h48).2
    fperm hs
  let m1 := storeMem mMid i64 (tc + 64#64) (fuel - 1#64)
  have hm1 : (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆
      cell64 (tc + 64#64) (fuel - 1#64) ⋆ Rrec') m1 := by
    have h64 : (cell64 (tc + 64#64) fuel ⋆
        (cell64 (tc + 48#64) (rd + 1#64) ⋆ cell64 (tc + 56#64) maxRd ⋆ Rrec')) mMid := by
      fperm hmMid
    have hs := (store_cell64 (fuel - 1#64) h64).2
    fperm hs
  have hTagStep := hAfterRec m1 hm1
  dsimp only [cTag, cCall1, cCall] at hTagStep
  obtain ⟨Qt, hTagCall, hImpT⟩ := hTagStep
  have hTagRet := hImpT (6#32, ()) m1
    (hTagExact m1 Qt _ (lkTcFullStepPrev_ext_elim lkObjTag_not_fn_bs hTagCall))
  dsimp only at hTagRet
  rw [ite_eq_left (by decide)] at hTagRet
  dsimp only [cInc, cCall0, cCall] at hTagRet
  obtain ⟨Qi, hIncCall, hImpI⟩ := hTagRet
  have hIncRet := hImpI () m1
    (hIncExact m1 Qi _ (lkTcFullStepPrev_ext_elim lkInc_not_fn_bs hIncCall))
  dsimp only [scopedRecDepthExit, mUpd64] at hIncRet
  obtain ⟨v0, R0, hv0, hExit⟩ := hIncRet
  let m2 := storeMem m1 i64 (tc + 48#64) (v0 - 1#64)
  have hm2 : (cell64 (tc + 48#64) (v0 - 1#64) ⋆ R0) m2 := (store_cell64 (v0 - 1#64) hv0).2
  have hQ1 : Q1 (true, e, 0#32, ()) m2 := hExit m2 hm2
  obtain ⟨H1, hbr, hm1', hres⟩ := hImp1 (true, e, 0#32, ()) m2 hQ1
  obtain ⟨_, r', ⟨eE2, hd2, _, _, htr2⟩, _, hbetaR'⟩ := hres rfl
  have hd1 : LiveExprIn H1 e (.lam nm dE bE bi) := liveExprIn_mono_on hbr.1 hfp.1 hSe hd
  have heEq : eE2 = .lam nm dE bE bi := liveExprIn_func (hInvWf hm1') hd2 hd1
  subst heEq
  have hrEq : r' = .lam A b := trExprS_noProj_det_bs hnp htr2 htr
  exact hrEq ▸ hbetaR'

/-- **Zero-Hypothesis `Sort 8` Sharpness Obstruction (`obstruct_lamBetaSafeCastB_quot_sort8`,
`isForall = false`!):**
Directly from `obstruct_betaOneSoundCastB_quot_sort8` + `lamBetaSafeCastB_iff_betaOneSoundCastB`,
proves on genuine `WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot` that:
1. `¬ LamBetaSafeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False) (fun _ =>
   0)`,
2. There exists a well-typed `.lam A b` (`HasTypeCastB ... (.lam A b) T`) whose `BetaSafeExpr`
   is **PROVABLY FALSE** (`¬ BetaSafeExpr ... (.lam A b)`)! -/
theorem obstruct_lamBetaSafeCastB_quot_sort8 :
    WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot (fun _ _ _ _ _ _ => False) ∧
    ¬ LamBetaSafeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
        (fun _ => 0) ∧
    ∃ (lps : List LkName) (Δ : VLCtx) (A b T : VExpr),
      HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 0) Δ.toVCtx (.lam A b) T ∧
      ¬ BetaSafeExpr (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
          lps (fun _ => 0) Δ (.lam A b) := by
  obtain ⟨hwf, hNoBeta⟩ := obstruct_betaOneSoundCastB_quot_sort8
  have hNoLam : ¬ LamBetaSafeCastB (fun k => k ≤ 8) budQuot8Top envQuot
      (fun _ _ _ _ _ _ => False) (fun _ => 0) := fun hLam =>
    hNoBeta ((lamBetaSafeCastB_iff_betaOneSoundCastB hwf.closed envQuot_defeqs_appInv_bs
      (fun h => h.elim)).mp hLam)
  have hEx : ∃ (lps : List LkName) (Δ : VLCtx) (A b T : VExpr),
      HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
        lps.length (fun _ => 0) Δ.toVCtx (.lam A b) T ∧
      ¬ BetaSafeExpr (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
          lps (fun _ => 0) Δ (.lam A b) := by
    apply Classical.byContradiction
    intro hNotEx
    apply hNoLam
    intro lps Δ A b ⟨T, hT⟩
    apply Classical.byContradiction
    intro hNotBS
    exact hNotEx ⟨lps, Δ, A, b, T, hT, hNotBS⟩
  exact ⟨hwf, hNoLam, hEx⟩

/-! ## 3. Positive `TcLowerDeepBetaSafeInvH` + `LamBetaSafeCastB` `102`-Fn & `102 + 614`-Fn Lifts -/

/-- Exact bridge from `TcLowerDeepBetaSafeInvH` + the minimal `.lam`-only `LamBetaSafeCastB`
condition directly into verbatim `TcLowerDeepInvH`! -/
theorem tcLowerDeepInvH_of_betaSafe_and_lamBetaSafe
    {Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hBS : TcLowerDeepBetaSafeInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hLamBS : LamBetaSafeCastB InBound bud env oc v) :
    TcLowerDeepInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext :=
  tcLowerDeepInvH_of_betaSafe_and_betaOne hcl happ hcur hBS
    ((lamBetaSafeCastB_iff_betaOneSoundCastB hcl happ hcur).mp hLamBS)

/-- **Positive `102`-Fn `lkTcFullRecMod` Soundness Lift (`lkTcFullH_betaSafe_sound`):**
Lifts `TcLowerDeepBetaSafeInvH` + the minimal `.lam`-only `LamBetaSafeCastB` into ALL 6 top-level
`102`-fn `lkTcFullRecMod` entry points (`whnf`, `infer`, `isDefEq`, `check`, `ensureSort`,
`isProp`)! -/
theorem lkTcFullH_betaSafe_sound
    {Frame : Type} {InBound bud env oc lkenv v okV rt pool st tc invH M Γext}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hmE : TcCastMeta InBound bud env oc lkenv)
    (hs : TcLowerCicInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH M Γext)
    (hBS : TcLowerDeepBetaSafeInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext)
    (hLamBS : LamBetaSafeCastB InBound bud env oc v)
    (hdE : TcLowerDefEqInvH Frame InBound bud env oc lkenv v okV rt pool st tc invH Γext) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_whnf.body (tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
      LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_infer.body (tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → invH H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_is_def_eq.body (tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → invH H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_check.body (tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S →
      S e → (s = 0#64 ∨ S s) → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      InBound (w.eval v) → HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_ensure_sort_core.body (tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → invH H Fr Δ lps k m → LiveFootprint H S → S e →
      LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wp (Env.ofModuleRec lkTcFullRecMod (lkTcFullRecEnv Γext) Γext)
        lk_tc_is_prop.body (tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ invH H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X) :=
  let hdI := tcLowerDeepInvH_of_betaSafe_and_lamBetaSafe hcl happ hcur hBS hLamBS
  ⟨fun hv hm hfp hSe hd heT => lkTcFullH_whnf_sound hmE hs hdI hdE hv hm hfp hSe hd heT,
   fun hv hm hfp hSe hd hlc hpre => lkTcFullH_infer_sound hmE hs hdI hdE hv hm hfp hSe hd hlc hpre,
   fun hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS htrT htrS hpair =>
     lkTcFullH_isDefEq_sound hmE hs hdI hdE hv hm hfp hSt hSs hdt hds hlcT hlcS hcohT hcohS
       htrT htrS hpair,
   fun hv hm hfp hSe hd hdlp hΔ hLvlB =>
     lkTcFullH_check_sound hmE hs hdI hdE hv hm hfp hSe hd hdlp hΔ hLvlB,
   fun hv hm hfp hSe hSs hd hBw hx heT =>
     lkTcFullH_ensureSort_sound hmE hs hdI hdE hv hm hfp hSe hSs hd hBw hx heT,
   fun hv hm hfp hSe hd hlc hpre => lkTcFullH_isProp_sound hmE hs hdI hdE hv hm hfp hSe hd hlc hpre⟩

/-- **Positive `102 + 614`-Fn `sfFullTcEnv` Soundness Lift
(`sfZeroAlg_lkTcFullWithLive_betaSafe_sound`):**
Delegates to `sfUnified_lkTcFullWithLive_sound` via `lamBetaSafeCastB_iff_betaOneSoundCastB`,
lifting `SfUnifiedCicMeta` + `WhnfRecCicRulesCastB` + `LamBetaSafeCastB` into ALL 6 compiled
TypeChecker entry points inside zero-shadowing `sfFullTcEnv Ψ Γrem` (`102` cyclic + `614` unique
compiled fns, `0` `Env.override` shadowing)! -/
theorem sfZeroAlg_lkTcFullWithLive_betaSafe_sound
    {ro : RoState} {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ : CodeSpecEnv} {Γrem : Env}
    (hcl : env.Closed) (happ : DefEqsAppInvCastB InBound bud env oc)
    (hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf)
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hr : WhnfRecCicRulesCastB InBound bud env oc lkenv v)
    (hmS : TcDefEqStructCastBMeta InBound bud env oc lkenv v)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hnoEta : ∀ nm iv, lkenv.find? nm = some (.inductInfo iv) → iv.hasEta = false)
    (hLamBS : LamBetaSafeCastB InBound bud env oc v)
    (R : SfZeroAlgRemExt cfg Ψ Γrem) :
    (∀ {H S Fr k Δ lps e e' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' A →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_whnf.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ r', denVOfHC InBound bud env oc lkenv lps v H' Δ r r' ∧
              IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' r' A)) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_infer.body (cfg.base.tc, e, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps t s tE sE t' s' A m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S t → S s → LiveExprIn H t tE → LiveExprIn H s sE →
      UnivTcFullCicBase.lkExprLC tE → UnivTcFullCicBase.lkExprLC sE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ tE →
      TrExprCohSub InBound bud env oc lkenv lps v Δ sE →
      TrExprS env lkenv lps Δ tE t' → TrExprS env lkenv lps Δ sE s' →
      TcDefEqPairCastB InBound bud env oc lps v Δ tE sE t' s' A →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_is_def_eq.body (cfg.base.tc, t, s, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 → IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx t' s' A)) X) ∧
    (∀ {H S Fr k Δ lpsOld lps e lp eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lpsOld k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → LiveLpsIn H lp lps →
      lps = lpsOld → LkExprLevelsBound InBound bud env lps v eE →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_check.body (cfg.base.tc, e, lp, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lpsOld k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            TcInferPostCastB InBound bud env oc lkenv lps v H' Δ eE r)) X) ∧
    (∀ {H S Fr k Δ lps e s x' e' w m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → (s = 0#64 ∨ S s) →
      denVOfHC InBound bud env oc lkenv lps v H Δ e e' → InBound (w.eval v) →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' e' →
      HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort w) →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_ensure_sort_core.body (cfg.base.tc, e, s, ()) m
        (fun (r, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (r ≠ 0#64 → FreshOwnedH H H' S r ∧
            ∃ uE u', u'.WF lps.length ∧ LiveExprIn H' r (.sort uE) ∧
              lkLevelToVLevel lps uE = some u' ∧ InBound (u'.eval v) ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx x' (.sort u'))) X) ∧
    (∀ {H S Fr k Δ lps e eE m X}, okV lps → SfAssemblyInvH cfg Ψ H Fr Δ lps k m →
      LiveFootprint H S → S e → LiveExprIn H e eE → UnivTcFullCicBase.lkExprLC eE →
      (TcInferPreCastB InBound bud env oc lkenv lps v Δ true eE ∨
        ∃ uE u', lkStripMData eE = .sort uE ∧ lkLevelToVLevel lps uE = some u') →
      Func.wpRoInd ro (sfFullTcEnv Ψ Γrem) Ψ lk_tc_is_prop.body (cfg.base.tc, e, ()) m
        (fun (res, ()) m' => ∃ H', BorrowStepH S H H' ∧ SfAssemblyInvH cfg Ψ H' Fr Δ lps k m' ∧
          (res = 1#32 →
            (∀ uE u', lkStripMData eE = .sort uE → lkLevelToVLevel lps uE = some u' → False) ∧
            ∃ e', TrExprS env lkenv lps Δ eE e' ∧
              HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' (.sort .zero))) X) :=
  sfUnified_lkTcFullWithLive_sound
    { hMeta := hMeta
      hr := hr
      hbeta := (lamBetaSafeCastB_iff_betaOneSoundCastB hcl happ hcur).mp hLamBS
      hrc := R.hrc
      haW := R.haW.to_sfAssemblyWhnfAlgExt
      hInfPart := R.hInfPart
      hmS := hmS
      hdm := hdm
      haS := R.haS
      haD := R.haD
      hnoEta := hnoEta }

/-! ## 4. `0`-Hypothesis (`isForall = false`) Joint Sharpness & Positive Lift Witness -/

/-- **Zero-Hypothesis Joint `BetaSafe` Sharpness & Positive Lift Witness
(`nv_betaSafe_sharpness_and_lift_zero_hyp`, `isForall = false`!):**
Jointly certifies with **`0` hypotheses**:
1. **(A) `Sort 8` `Quot` Obstruction**: `WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top
   envQuot` holds while `¬ LamBetaSafeCastB` holds (with an explicit well-typed `.lam` refuting
   `BetaSafeExpr`), proving `0`-`BetaOneSoundCastB` lifting of `lean__tc_whnf_core` is blocked at
   `Sort 8` without `+1` binder headroom!
2. **(B) Non-Vacuous Executable C0 `tag = 6#32` Biconditional at `n = 2`**: on a concrete finite
   4-cell `Mem 64` + 2-object live stuck `LkHeapMap` containing `pSort0 := Sort 0` and
   `pLam := fun _ : Prop => Prop`, with memory-tracking `invH` and complete `bsExt2 pLam pSort0`
   (`pLam ↦ 6#32`, `pSort0 ↦ 3#32`, `lk_inc`, `lk_tc_set_err`), real compiled
   `lkTcFullRecEnv (bsExt2 pLam pSort0) 2 "lean__tc_whnf_core"` satisfies the **genuinely
   non-vacuous biconditional**:
   `TcCalleeWhnfCoreBetaSafeH ... (lkTcFullRecEnv (bsExt2 pLam pSort0) 2) ... ↔
    BetaSafeExpr ... (.lam (.sort .zero) (.sort .zero))`
   (proving via `←` that `TcCalleeWhnfCoreBetaSafeH` is NOT `False` at `n = 2`, while `→` invokes
   `whnfCore_tag6_betaSafe_forces_betaSafeExpr`)!
3. **(C) Zero-`BetaOneSoundCastB` Non-`.lam` Path**: `whnfCore_nonLam_branches_betaSafe` proves
   `BetaSafeExpr` on `.sort .zero` unconditionally (`0` `BetaOneSoundCastB`)! -/
theorem nv_betaSafe_sharpness_and_lift_zero_hyp :
    (WFStd3CastB (fun k => k ≤ 8) budQuot8Top budQuot8Top envQuot (fun _ _ _ _ _ _ => False) ∧
     ¬ LamBetaSafeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
         (fun _ => 0) ∧
     ∃ (lps : List LkName) (Δ : VLCtx) (A b T : VExpr),
       HasTypeCastB (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
         lps.length (fun _ => 0) Δ.toVCtx (.lam A b) T ∧
       ¬ BetaSafeExpr (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
           lps (fun _ => 0) Δ (.lam A b)) ∧
    (∃ (rt tc pLam pSort0 : BitVec 64) (H : LkHeapMap) (m0 : Mem 64)
       (invH : LkHeapMap → Unit → VLCtx → List LkName → Nat → Mem 64 → Prop),
      invH H () .empty [] 1 m0 ∧
      LiveExprIn H pSort0 (.sort .zero) ∧
      LiveExprIn H pLam (.lam .anonymous (.sort .zero) (.sort .zero) .default) ∧
      (TcCalleeWhnfCoreBetaSafeH Unit (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) {} rt tc invH
          (lkTcFullRecEnv (bsExt2 pLam pSort0) 2) 1 .empty [] (fun _ => 0) ↔
        BetaSafeExpr (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) [] (fun _ => 0) .empty (.lam (.sort .zero) (.sort .zero)))) ∧
    BetaSafeExpr (fun k => k ≤ 8) budQuot8Top envQuot (fun _ _ _ _ _ _ => False)
      [] (fun _ => 0) .empty (.sort .zero) := by
  let rt : BitVec 64 := 0x0800#64
  let tc : BitVec 64 := 0x1000#64
  let pSort0 : BitVec 64 := 0x2000#64
  let pLam : BitVec 64 := 0x2040#64
  let eSort0 : LkExpr := .sort .zero
  let eLam : LkExpr := .lam .anonymous eSort0 eSort0 .default
  let oSort0 : LkHeapObj :=
    { hdr := { rc := lkRcStuckSt, csSz := 24#16, other := 1#8, tag := 3#8 }
      cap := 24, pay := .ctor [1#64] (scalarToBytes i64 eSort0.data) }
  let oLam : LkHeapObj :=
    { hdr := { rc := lkRcStuckSt, csSz := 41#16, other := 3#8, tag := 6#8 }
      cap := 48
      pay := .ctor [1#64, pSort0, pSort0]
        (scalarToBytes i64 eLam.data ++ [LkBinderInfo.default.toU8.toNat.toUInt8]) }
  let H : LkHeapMap := (LkHeapMap.empty.insert pSort0 oSort0).insert pLam oLam
  have hHsort : H pSort0 = some oSort0 := by simp [H, LkHeapMap.insert, pSort0, pLam]
  have hHlam : H pLam = some oLam := by simp [H, LkHeapMap.insert, pLam]
  have hwfH : LkHeapWf H := fun q o hq => by
    dsimp only [H] at hq
    by_cases h1 : q = pLam; · subst h1; exact ⟨by decide, by decide⟩
    simp only [LkHeapMap.insert, h1, ↓reduceIte] at hq
    by_cases h2 : q = pSort0; · subst h2; exact ⟨by decide, by decide⟩
    simp [h2, LkHeapMap.empty] at hq
  have hStuckH : ∀ p obj, H p = some obj → obj.hdr.rc = lkRcStuckSt := fun p obj hp => by
    dsimp only [H] at hp
    by_cases h1 : p = pLam
    · subst h1; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp; rfl
    simp only [LkHeapMap.insert, h1, ↓reduceIte] at hp
    by_cases h2 : p = pSort0
    · subst h2; simp only [↓reduceIte, Option.some.injEq] at hp; subst hp; rfl
    simp [h2, LkHeapMap.empty] at hp
  have hLiveSort : LiveExprIn H pSort0 eSort0 :=
    ⟨1#64, ⟨by decide, by decide, Or.inl ⟨oSort0, hHsort, by decide, by decide, rfl⟩⟩, rfl,
      Nat.zero_le _⟩
  have hLiveLam : LiveExprIn H pLam eLam :=
    ⟨1#64, pSort0, pSort0,
      ⟨by decide, by decide, Or.inl ⟨oLam, hHlam, by decide, by decide, rfl⟩⟩,
      rfl, hLiveSort, hLiveSort⟩
  have hDomH : ∀ x eE, LiveExprIn H x eE → x = pLam ∨ x = pSort0 := fun x eE hd => by
    have hctor : ∃ tag objs sc, LkTwoZoneCtor H LkPersistMap.empty x tag objs sc := by
      cases eE with
      | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases hd with ⟨_, hc, _⟩; exact ⟨_, _, _, hc⟩
      | const _ _ | app _ _ | mdata _ _ => rcases hd with ⟨_, _, hc, _⟩; exact ⟨_, _, _, hc⟩
      | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
        rcases hd with ⟨_, _, _, hc, _⟩; exact ⟨_, _, _, hc⟩
      | letE _ _ _ _ _ => rcases hd with ⟨_, _, _, _, hc, _⟩; exact ⟨_, _, _, hc⟩
    obtain ⟨_, _, _, _, _, ⟨obj, hobj, _⟩ | ⟨_, hp, _⟩⟩ := hctor
    · dsimp only [H] at hobj
      by_cases h1 : x = pLam; · exact Or.inl h1
      simp only [LkHeapMap.insert, h1, ↓reduceIte] at hobj
      by_cases h2 : x = pSort0; · exact Or.inr h2
      simp [h2, LkHeapMap.empty] at hobj
    · cases hp
  let S : BitVec 64 → Prop := fun p => p = 1#64 ∨ p = pSort0 ∨ p = pLam
  have hfpS : LiveFootprint H S := by
    refine ⟨fun q c hq hc => ?_, fun q hq => ?_⟩
    · rcases hq with rfl | rfl | rfl
      · rcases hc with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
          exact absurd hns (by decide)
      · rcases hc with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩, hmem⟩ |
            ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩, hmem⟩
        · rw [hHsort] at ho1; cases ho1; injection hp1 with hos _; subst hos
          simp only [List.mem_singleton] at hmem; exact Or.inl hmem
        · cases hp1
        · rw [hHsort] at ho1; cases ho1; cases hp1
        · cases hp1
      · rcases hc with ⟨_, _, _, ⟨_, _, ⟨o1, ho1, _, _, hp1⟩ | ⟨_, hp1, _⟩⟩, hmem⟩ |
            ⟨_, ⟨_, _, ⟨o1, _, ho1, _, hp1⟩ | ⟨_, _, _, hp1, _⟩⟩, hmem⟩
        · rw [hHlam] at ho1; cases ho1; injection hp1 with hos _; subst hos
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
          rcases hmem with rfl | rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inl rfl)
        · cases hp1
        · rw [hHlam] at ho1; cases ho1; cases hp1
        · cases hp1
    · rcases hq with rfl | rfl | rfl
      · exact Or.inr (Or.inl (by decide))
      · exact Or.inr (Or.inr ⟨oSort0, hHsort⟩)
      · exact Or.inr (Or.inr ⟨oLam, hHlam⟩)
  let b0 := Int.toBytes 8 (0#64 : BitVec 64).toInt
  let b1 := Int.toBytes 8 (10#64 : BitVec 64).toInt
  let b2 := Int.toBytes 8 (1#64 : BitVec 64).toInt
  let b3 := Int.toBytes 4 ((toBits i32 0#32).setWidth 32).toInt
  let bs := b0 ++ (b1 ++ (b2 ++ b3))
  let m0 : Mem 64 := bs.At (tc + 48#64)
  have hm0Sep : (cell64 (tc + 48#64) 0#64 ⋆ (cell64 (tc + 56#64) 10#64 ⋆
      (cell64 (tc + 64#64) 1#64 ⋆ cell (t := i32) (tc + 72#64) 0#32))) m0 := by
    have hEq : Eq (bs.At (tc + 48#64)) =
        (cell64 (tc + 48#64) 0#64 ⋆ (cell64 (tc + 56#64) 10#64 ⋆
          (cell64 (tc + 64#64) 1#64 ⋆ cell (t := i32) (tc + 72#64) 0#32))) := by
      unfold cell64 cell
      refine bsAt_cons (by simp only [b0, Int.toBytes_length]; decide)
        (by simp only [b0, b1, b2, b3, List.length_append, Int.toBytes_length]; omega)
        (bsAt_cons (by simp only [b1, Int.toBytes_length]; decide)
        (by simp only [b1, b2, b3, List.length_append, Int.toBytes_length]; omega)
        (bsAt_cons (by simp only [b2, Int.toBytes_length]; decide)
        (by simp only [b2, b3, Int.toBytes_length]; omega) rfl))
    exact hEq ▸ rfl
  let invH : LkHeapMap → Unit → VLCtx → List LkName → Nat → Mem 64 → Prop :=
    fun H' _ _ _ k m =>
      H' = H ∧ ∃ rd maxRd fl err, fl.toNat ≤ k ∧
        (cell64 (tc + 48#64) rd ⋆ (cell64 (tc + 56#64) maxRd ⋆
          (cell64 (tc + 64#64) fl ⋆ cell (t := i32) (tc + 72#64) err))) m
  have hm0Inv : invH H () .empty [] 1 m0 := ⟨rfl, 0#64, 10#64, 1#64, 0#32, by decide, hm0Sep⟩
  have hTrLam : TrExprS Spec.VEnv.empty {} [] .empty eLam (.lam (.sort .zero) (.sort .zero)) :=
    .lam (.sort rfl) (.sort rfl)
  have hCohLam : TrExprCohSub (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) {} [] (fun _ => 0) .empty eLam :=
    ⟨fun _ _ h1 h2 => by
      have heq := trExprS_noProj_det_bs (by simp [eSort0, lkExprNoProj]) h1 h2
      subst heq; exact .same,
     ⟨fun _ _ h1 h2 => by dsimp only [eSort0] at h1 h2; cases h1; cases h2; exact .sort, trivial⟩⟩
  have hLamT : HasTypeCastB (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] (.lam (.sort .zero) (.sort .zero))
      (.forallE (.sort .zero) (.sort (.succ .zero))) :=
    .lamDF (by decide)
      (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide))
      (.sortDF trivial trivial (VLevel.equiv_refl _) (by decide))
  refine ⟨obstruct_lamBetaSafeCastB_quot_sort8,
    ⟨rt, tc, pLam, pSort0, H, m0, invH, hm0Inv, hLiveSort, hLiveLam, ?_, ?_⟩,
    whnfCore_nonLam_branches_betaSafe (lkenv := {}) (.sort (lps := []) (Δ := .empty) rfl)
      (Or.inl ⟨.zero, rfl⟩)⟩
  · -- `→`: executable `tag = 6#32` extraction via `whnfCore_tag6_betaSafe_forces_betaSafeExpr`
    intro hBS
    exact whnfCore_tag6_betaSafe_forces_betaSafeExpr
      (invH := invH) (Γext := bsExt2 pLam pSort0) (n := 2) (rt := rt) (tc := tc) (Fr := ()) (k := 1)
      (cr := false) (cp := false) (m := m0)
      (hInvWf := fun ⟨hH, _⟩ => hH ▸ hwfH)
      (hm := hm0Inv) (hfp := hfpS) (hSe := Or.inr (Or.inr rfl)) (hd := hLiveLam)
      (hnp := by simp [eSort0, lkExprNoProj]) (hlc := rfl) (hcoh := hCohLam)
      (htr := hTrLam) (hLamT := hLamT)
      (hErr0 := (by fperm hm0Sep : (cell (t := i32) (tc + 72#64) 0#32 ⋆
        (cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 10#64 ⋆ cell64 (tc + 64#64) 1#64)) m0))
      (hRec0 := (by fperm hm0Sep : (cell64 (tc + 48#64) 0#64 ⋆ cell64 (tc + 56#64) 10#64 ⋆
        cell64 (tc + 64#64) 1#64 ⋆ cell (t := i32) (tc + 72#64) 0#32) m0))
      (hUlt := by decide) (hFuel := by decide)
      (hTagExact := fun _ _ _ h => by
        rcases h with ⟨_, ha, hb, hbr⟩ | ⟨hnm, _⟩ | ⟨hnm, _⟩
        · cases ha; cases hb
          rcases hbr with ⟨_, hq⟩ | ⟨heq, _⟩
          · exact hq
          · exact absurd heq (by decide)
        · cases hnm
        · cases hnm)
      (hIncExact := fun _ _ _ h => by
        rcases h with ⟨hnm, _⟩ | ⟨_, ha, hb, _, hq⟩ | ⟨hnm, _⟩
        · cases hnm
        · cases ha; cases hb; exact hq
        · cases hnm)
      (fun {_ _ Fr0 _ _ _ _ _ _ _} => hBS (Fr0 := Fr0))
  · -- `←`: direct non-vacuous construction of `TcCalleeWhnfCoreBetaSafeH` at `n = 2`!
    intro hBSLam H0 S0 Fr0 x x' T cr' cp' m' Q' hm' hfp0 _ hd0 hT0 hQ0
    rcases hm' with ⟨rfl, rd, maxRd, fl, err, hflLe, hmCells⟩
    have hm'Pack : invH H Fr0 .empty [] 1 m' := ⟨rfl, rd, maxRd, fl, err, hflLe, hmCells⟩
    have hmemWC : lean__tc_whnf_core ∈ lkTcCoreRecFns := by
      dsimp only [lkTcCoreRecFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    have hmemWCC : lean__tc_whnf_core_cached ∈ lkTcWhnfRemFns := by
      dsimp only [lkTcWhnfRemFns]
      repeat (first | exact List.mem_cons_self | apply List.mem_cons_of_mem)
    have hExTag : Extern.mk "lk_obj_tag" t1 [i32] ∈ lkTcFullRecMod.externs :=
      lkExtern_mem_bs (by decide)
    have hExInc : Extern.mk "lk_inc" t1 [] ∈ lkTcFullRecMod.externs :=
      lkExtern_mem_bs (by decide)
    have hExErr : Extern.mk "lk_tc_set_err" [i64, i32, i64, i64, i64] [] ∈
        lkTcFullRecMod.externs := lkExtern_mem_bs (by decide)
    refine lkTcFullRecEnv_core_intro (k := 1) (fn := lean__tc_whnf_core) hmemWC ?_
    dsimp only [lkTcCoreStepEnv, leanTcWhnfCoreSpec]
    refine cCall_fullRec_fn (j := 1) (Nat.le_refl 1) (lkTcFullRecMod_mem_whnfRem hmemWCC) ?_
    refine lkTcFullRecEnv_whnfRem_intro (k := 0) (fn := lean__tc_whnf_core_cached) hmemWCC ?_
    dsimp only [lkTcWhnfRemStepEnv, leanTcWhnfCoreCachedSpec, scopedRecDepthEnter, mRd32]
    have hFail : mTcErrCode (lkTcFullStepPrev (bsExt2 pLam pSort0) 0) tc 14#32
        (fun ec m1 => Q' (false, 0#64, ec, ()) m1) m' := by
      dsimp only [mTcErrCode, mRd32]
      refine ⟨err, _, by fperm hmCells, ?_⟩
      by_cases he0 : err ≠ 0#32
      · rw [ite_eq_left he0]
        exact hQ0 false 0#64 err H m' (borrowStepH_refl S0 H) hm'Pack fun hc => by cases hc
      · rw [ite_eq_right he0]
        dsimp only [mTcFail, cErr, cCall0]
        refine cCall_fullRec_ext hExErr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
        dsimp only [mRd32]
        refine ⟨err, _, by fperm hmCells,
          hQ0 false 0#64 _ H m' (borrowStepH_refl S0 H) hm'Pack fun hc => by cases hc⟩
    refine ⟨err, _, by fperm hmCells, ?_⟩
    by_cases herr0 : err ≠ 0#32
    · rw [ite_eq_left herr0]; exact hFail
    · rw [ite_eq_right herr0]
      refine ⟨rd, maxRd, fl, cell (t := i32) (tc + 72#64) err, by fperm hmCells, ?_⟩
      by_cases hult : rd.ult maxRd = false
      · rw [ite_eq_left hult]; dsimp only [cErr, cCall0]
        exact cCall_fullRec_ext hExErr (Or.inr (Or.inr ⟨rfl, rfl, hFail⟩))
      · rw [ite_eq_right hult]
        by_cases hfl0 : fl = 0#64
        · rw [ite_eq_left hfl0]; dsimp only [cErr, cCall0]
          exact cCall_fullRec_ext hExErr (Or.inr (Or.inr ⟨rfl, rfl, hFail⟩))
        · rw [ite_eq_right hfl0]; intro m1 hm1
          have hflSubLe : (fl - 1#64).toNat ≤ 1 := by
            have hflNe : fl.toNat ≠ 0 := fun hz => hfl0 (BitVec.eq_of_toNat_eq hz)
            have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1]; omega
          have hd0Copy := hd0
          obtain ⟨eE, hdE, _, _, htrE⟩ := hd0
          have hExitOk : ∀ (hLiveX : LkLiveObjAtH H x)
              (hBetaX : BetaSafeExpr (fun k => k ≤ 8) VBudget.top Spec.VEnv.empty
                (fun _ _ _ _ _ _ => False) [] (fun _ => 0) .empty x'),
              scopedRecDepthExit tc (fun m2 => Q' (true, x, 0#32, ()) m2) m1 := by
            intro hLiveX hBetaX
            dsimp only [scopedRecDepthExit, mUpd64]
            refine ⟨rd + 1#64, _, by fperm hm1, fun m2 hm2 => ?_⟩
            have hm2Inv : invH H Fr0 .empty [] 1 m2 :=
              ⟨rfl, rd + 1#64 - 1#64, maxRd, fl - 1#64, err, hflSubLe, by fperm hm2⟩
            exact hQ0 true x 0#32 H m2 (borrowStepH_refl S0 H) hm2Inv fun _ =>
              ⟨freshOwnedH_of_allStuck_bs hStuckH hfp0 hLiveX, x', hd0Copy, hT0, hBetaX⟩
          rcases hDomH x eE hdE with rfl | rfl
          · have heEq : eE = eLam := liveExprIn_func hwfH hdE hLiveLam
            subst heEq
            have hxEq : x' = .lam (.sort .zero) (.sort .zero) :=
              trExprS_noProj_det_bs (by simp [eLam, eSort0, lkExprNoProj]) htrE hTrLam
            subst hxEq
            dsimp only [cTag, cCall1]
            refine cCall_fullRec_ext hExTag (Or.inl ⟨rfl, rfl, rfl, Or.inl ⟨rfl, ?_⟩⟩)
            dsimp only; rw [ite_eq_left (by decide)]
            dsimp only [cInc, cCall0]
            refine cCall_fullRec_ext hExInc (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl, ?_⟩))
            exact hExitOk (Or.inr (Or.inr ⟨oLam, hHlam⟩)) hBSLam
          · have heEq : eE = eSort0 := liveExprIn_func hwfH hdE hLiveSort
            subst heEq
            have hxEq : x' = .sort .zero :=
              trExprS_noProj_det_bs (by simp [eSort0, lkExprNoProj]) htrE (.sort rfl)
            subst hxEq
            dsimp only [cTag, cCall1]
            refine cCall_fullRec_ext hExTag (Or.inl ⟨rfl, rfl, rfl, Or.inr ⟨rfl, ?_⟩⟩)
            dsimp only; rw [ite_eq_left (by decide)]
            dsimp only [cInc, cCall0]
            refine cCall_fullRec_ext hExInc (Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr rfl, ?_⟩))
            exact hExitOk (Or.inr (Or.inr ⟨oSort0, hHsort⟩))
              (betaSafeExpr_of_nonLam fun _ _ h => by cases h)

end

-- Compile-time `isForall = false` (0-hypothesis!) verification on both 0-hyp theorems!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``obstruct_lamBetaSafeCastB_quot_sort8,
             ``nv_betaSafe_sharpness_and_lift_zero_hyp] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 bsExt2
#assert_std3 LamBetaSafeCastB
#assert_std3 lamBetaSafeCastB_iff_betaOneSoundCastB
#assert_std3 whnfCore_nonLam_branches_betaSafe
#assert_std3 whnfCore_tag6_betaSafe_forces_betaSafeExpr
#assert_std3 obstruct_lamBetaSafeCastB_quot_sort8
#assert_std3 tcLowerDeepInvH_of_betaSafe_and_lamBetaSafe
#assert_std3 lkTcFullH_betaSafe_sound
#assert_std3 sfZeroAlg_lkTcFullWithLive_betaSafe_sound
#assert_std3 nv_betaSafe_sharpness_and_lift_zero_hyp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBetaSafe
