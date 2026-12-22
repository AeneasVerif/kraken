/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Fuel Guard-Lifting for `Whnf` & `Nat` Specs (`SingleFile/UnivTcStackFuelSoundWhnf`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) guard-preserving lifting lemmas for ALL `15` reachable `Whnf`
and `Nat` `lean__tc_*` CPS specifications in `lkTcFullStepEnv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWhnf

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.EngineWpCore TypeChecker.EngineWpWhnf TypeChecker.EngineWpFullRec
open SingleFile.UnivTcStackFuelSoundBase

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundWhnf leaked arch imports: {arch.toList}"

private theorem whnfTcFindCinfo_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : whnfTcFindCinfo Γ₁ tc nm k1 m)
    (hk : ∀ ci m', sfTcGuardMem tc rd maxRd nd m' → k1 ci m' → k2 ci m') :
    whnfTcFindCinfo Γ₂ tc nm k2 m :=
  mRd64_g hg h fun _ _ hg1 h1 => mRd64_g hg1 h1 fun env m0 hg2 h2 => by
    by_cases he : env ≠ 0#64
    · rw [ite_eq_left he] at h2 ⊢
      exact mRd64_g hg2 h2 fun _ _ hg3 h3 => mRd64_g hg3 h3 fun _ _ hg4 h4 =>
        cCall_ext_g hext (by decide) hg4 h4 fun ⟨ci, ⟨⟩⟩ m' hg' h' => hk ci m' hg' h'
    · rw [ite_eq_right he] at h2 ⊢; exact hk 0#64 m0 hg2 h2

private theorem whnfTcGetCinfo_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : whnfTcGetCinfo Γ₁ tc nm onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ ci m', sfTcGuardMem tc rd maxRd nd m' → onO1 ci m' → onO2 ci m') :
    whnfTcGetCinfo Γ₂ tc nm onE2 onO2 m :=
  whnfTcFindCinfo_g hext hg h fun ci m1 hg1 h1 => by
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h1 ⊢; exact mTcFail_g hext hg1 h1 hE
    · rw [ite_eq_right hci] at h1 ⊢; exact hO ci m1 hg1 h1

private theorem whnfNameEq_g {tc rd maxRd pool a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : whnfNameEq Γ₁ pool a b k1 m)
    (hk : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → k1 eq m' → k2 eq m') :
    whnfNameEq Γ₂ pool a b k2 m := by
  dsimp only [whnfNameEq] at h ⊢
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢; exact hk true m hg h
  · rw [ite_eq_right hab] at h ⊢
    exact cCall_ext_g hext (by decide) hg h fun ⟨r, ⟨⟩⟩ m' hg' h' => hk _ m' hg' h'

private theorem whnfCollectAppRevArgs_g {tc rd maxRd mh e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env}
    {k1 k2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : whnfCollectAppRevArgs Γ₁ mh e k1 m)
    (hk : ∀ raw n hd m', sfTcGuardMem tc rd maxRd nd m' → k1 raw n hd m' → k2 raw n hd m') :
    whnfCollectAppRevArgs Γ₂ mh e k2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨n, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hn : n = 0#64
    · rw [ite_eq_left hn] at h1 ⊢; exact hk 0#64 0#64 e m1 hg1 h1
    · rw [ite_eq_right hn] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨raw, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hr : raw = 0#64
        · rw [ite_eq_left hr] at h2 ⊢; exact hk 0#64 0#64 0#64 m2 hg2 h2
        · rw [ite_eq_right hr] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨hd, ⟨⟩⟩ m3 hg3 h3 => hk raw n hd m3 hg3 h3

public section

/-! ## 1. `Whnf` Core Specs (`ensure_sort_core`, `ensure_pi_core`, `ensure_sort`, `is_prop`,
`whnf_fvar`, `reduce_proj`, `reduce_proj_core`, `whnf_core`, `whnf`, `whnf_core_cached`) -/

theorem leanTcEnsureSortCoreSpec_g {tc rd maxRd rt e s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcEnsureSortCoreSpec Γ₁ (rt, tc, e, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcEnsureSortCoreSpec Γ₂ (rt, tc, e, s, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨t, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases ht : t = 3#32
    · rw [ite_eq_left ht] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun _ m2 hg2 h2 => hQ _ m2 hg2 h2
    · rw [ite_eq_right ht] at h1 ⊢
      exact cCall_g hW hg1 h1 fun ⟨ok, nw, err, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢; cases ok
        · simp only [↓reduceIte] at h2 ⊢; exact hQ _ m2 hg2 h2
        · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨t2, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢
            by_cases ht2 : t2 = 3#32
            · rw [ite_eq_left ht2] at h3 ⊢; exact hQ _ m3 hg3 h3
            · rw [ite_eq_right ht2] at h3 ⊢
              exact mTcFail_g hext hg3 h3 fun _ _ hg4 h4 =>
                cCall_ext_g hext (by decide) hg4 h4 fun _ m5 hg5 h5 => hQ _ m5 hg5 h5

theorem leanTcEnsurePiCoreSpec_g {tc rd maxRd rt e s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcEnsurePiCoreSpec Γ₁ (rt, tc, e, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcEnsurePiCoreSpec Γ₂ (rt, tc, e, s, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨t, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases ht : t = 7#32
    · rw [ite_eq_left ht] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun _ m2 hg2 h2 => hQ _ m2 hg2 h2
    · rw [ite_eq_right ht] at h1 ⊢
      exact cCall_g hW hg1 h1 fun ⟨ok, nw, err, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢; cases ok
        · simp only [↓reduceIte] at h2 ⊢; exact hQ _ m2 hg2 h2
        · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨t2, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢
            by_cases ht2 : t2 = 7#32
            · rw [ite_eq_left ht2] at h3 ⊢; exact hQ _ m3 hg3 h3
            · rw [ite_eq_right ht2] at h3 ⊢
              exact mTcFail_g hext hg3 h3 fun _ _ hg4 h4 =>
                cCall_ext_g hext (by decide) hg4 h4 fun _ m5 hg5 h5 => hQ _ m5 hg5 h5

theorem leanTcEnsureSortSpec_g {tc rd maxRd rt e s : BitVec 64} {nd : BitVec 32} {Γ₁ Γ₂ : Env}
    {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hEsc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_ensure_sort_core" t4 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcEnsureSortSpec Γ₁ (rt, tc, e, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcEnsureSortSpec Γ₂ (rt, tc, e, s, ()) m Q2 X2 :=
  cCall_g hEsc hg h hQ

theorem leanTcIsPropSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hEs : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_ensure_sort" t4 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsPropSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsPropSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_g hInf hg h fun ⟨raw, ⟨⟩⟩ _ hg1 h1 =>
    mAdoptTcRes_g hext hg1 h1 (fun _ m' hg' h' => hQ _ m' hg' h') fun _ _ hg2 h2 =>
      cCall_g hEs hg2 h2 fun ⟨okS, _, _, ⟨⟩⟩ _ hg3 h3 => by
        dsimp only at h3 ⊢; cases okS
        · simp only [↓reduceIte] at h3 ⊢
          exact cCall_ext_g hext (by decide) hg3 h3 fun _ m' hg' h' => hQ _ m' hg' h'
        · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
          exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
            cCall_ext_g hext (by decide) hg4 h4 fun ⟨z, ⟨⟩⟩ _ hg5 h5 => by
              dsimp only at h5 ⊢
              by_cases hz : z = 2#32
              · rw [ite_eq_left hz] at h5 ⊢
                exact mTcFail_g hext hg5 h5 fun _ _ hg6 h6 =>
                  cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
              · rw [ite_eq_right hz] at h5 ⊢
                exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                  cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcWhnfFvarSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {cr cp : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf_core" t3bb tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcWhnfFvarSpec Γ₁ (rt, tc, e, cr, cp, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcWhnfFvarSpec Γ₂ (rt, tc, e, cr, cp, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨v, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hv : v ≠ 0#64
    · rw [ite_eq_left hv] at h1 ⊢
      exact cCall_g hWc hg1 h1 fun _ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'
    · rw [ite_eq_right hv] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcReduceProjSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {cr cp : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hRpc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_reduce_proj_core" t5 tExpOE)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf_core" t3bb tExpE)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceProjSpec Γ₁ (rt, tc, e, cr, cp, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceProjSpec Γ₂ (rt, tc, e, cr, cp, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨idx, ⟨⟩⟩ m2 hg2 h2 => by
    dsimp only at h2 ⊢
    by_cases hi : idx = 0xFFFFFFFFFFFFFFFF#64
    · rw [ite_eq_left hi] at h2 ⊢; exact hQ _ m2 hg2 h2
    · rw [ite_eq_right hi] at h2 ⊢
      refine cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ m3 hg3 h3 => ?_
      have hAfter : ∀ c m4, sfTcGuardMem tc rd maxRd nd m4 →
          cGet Γ₁ e 0#32 (fun sn => cCall Γ₁ "lean__tc_reduce_proj_core" t5 tExpOE
            (rt, tc, c, sn, idx, ()) (fun res => cDec Γ₁ rt c (fun m' => Q1 res m'))) m4 →
          cGet Γ₂ e 0#32 (fun sn => cCall Γ₂ "lean__tc_reduce_proj_core" t5 tExpOE
            (rt, tc, c, sn, idx, ()) (fun res => cDec Γ₂ rt c (fun m' => Q2 res m'))) m4 :=
        fun c _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
          cCall_g hRpc hg5 h5 fun _ _ hg6 h6 =>
            cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
      dsimp only at h3 ⊢; cases cp
      · simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
        exact cCall_g hW hg3 h3 fun ⟨ok, w, _, ⟨⟩⟩ _ hg4 h4 => by
          dsimp only at h4 ⊢; cases ok
          · simp only [↓reduceIte] at h4 ⊢
            exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
          · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
            exact cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
              cCall_ext_g hext (by decide) hg5 h5 fun _ m6 hg6 h6 => hAfter w m6 hg6 h6
      · simp only [↓reduceIte] at h3 ⊢
        exact cCall_g hWc hg3 h3 fun ⟨ok, wc, _, ⟨⟩⟩ _ hg4 h4 => by
          dsimp only at h4 ⊢; cases ok
          · simp only [↓reduceIte] at h4 ⊢
            exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
          · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
            exact cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
              cCall_ext_g hext (by decide) hg5 h5 fun _ m6 hg6 h6 => hAfter wc m6 hg6 h6

theorem leanTcReduceProjCoreSpec_g {tc rd maxRd rt c sname idx : BitVec 64} {nd : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceProjCoreSpec Γ₁ (rt, tc, c, sname, idx, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceProjCoreSpec Γ₂ (rt, tc, c, sname, idx, ()) m Q2 X2 := by
  have hBody : ∀ ownC cur m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcReduceProjCoreBody Γ₁ rt tc sname idx ownC cur Q1 m0 →
      leanTcReduceProjCoreBody Γ₂ rt tc sname idx ownC cur Q2 m0 := fun ownC cur m0 hg0 hb =>
    collectAppArgsSpec_g hext hg0 hb fun data sz mk m1 hg1 h1 => by
      have hCl : ∀ res m2, sfTcGuardMem tc rd maxRd nd m2 →
          cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ())
            (cDec Γ₁ rt ownC (fun m' => Q1 res m')) m2 →
          cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ())
            (cDec Γ₂ rt ownC (fun m' => Q2 res m')) m2 := fun _ _ hg2 hc =>
        cCall_ext_g hext (by decide) hg2 hc fun _ _ hg3 hc3 =>
          cCall_ext_g hext (by decide) hg3 hc3 fun _ m' hg' h' => hQ _ m' hg' h'
      dsimp only at h1 ⊢
      by_cases hmk : mk = 0#64
      · rw [ite_eq_left hmk] at h1 ⊢; exact mTcFail_g hext hg1 h1 fun _ m' hg' h' => hCl _ m' hg' h'
      · rw [ite_eq_right hmk] at h1 ⊢
        exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨mt, ⟨⟩⟩ m2 hg2 h2 => by
          dsimp only at h2 ⊢
          by_cases hmt : mt ≠ 4#32
          · rw [ite_eq_left hmt] at h2 ⊢; exact hCl _ m2 hg2 h2
          · rw [ite_eq_right hmt] at h2 ⊢
            exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
              whnfTcGetCinfo_g hext hg3 h3 (fun _ m' hg' h' => hCl _ m' hg' h') fun _ _ hg4 h4 =>
              cCall_ext_g hext (by decide) hg4 h4 fun ⟨isc, ⟨⟩⟩ m5 hg5 h5 => by
                dsimp only at h5 ⊢
                by_cases hisc : isc = 0#32
                · rw [ite_eq_left hisc] at h5 ⊢; exact hCl _ m5 hg5 h5
                · rw [ite_eq_right hisc] at h5 ⊢
                  exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                    mTcStPool_g hg7 h7 fun _ _ _ hg8 h8 =>
                    whnfNameEq_g hext hg8 h8 fun eqN m9 hg9 h9 => by
                      cases eqN
                      · simp only [↓reduceIte] at h9 ⊢; exact hCl _ m9 hg9 h9
                      · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢
                        exact cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                          cCall_ext_g hext (by decide) hgA hA fun ⟨np, ⟨⟩⟩ mB hgB hB => by
                            dsimp only at hB ⊢
                            by_cases hbn : idx.ult sz = true ∧ np.ult (sz - idx) = true
                            · rw [ite_eq_left hbn] at hB ⊢
                              exact mRd64_g hgB hB fun _ _ hgC hC =>
                                cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                                  hCl _ m' hg' h'
                            · rw [ite_eq_right hbn] at hB ⊢; exact hCl _ mB hgB hB
  exact cCall_ext_g hext (by decide) hg h fun ⟨ct, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hct : ct = 9#32
    · rw [ite_eq_left hct] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun ⟨lt, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases hlt : lt = 1#32
          · rw [ite_eq_left hlt] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              mAdoptExpr_g hext hg4 h4
                (fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' =>
                  hQ _ m' hg' h')
                fun _ _ hg5 h5 => cCall_g hW hg5 h5 fun ⟨okW, wc, _, ⟨⟩⟩ _ hg6 h6 => by
                  dsimp only at h6 ⊢; cases okW
                  · simp only [↓reduceIte] at h6 ⊢
                    exact cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                  · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                    exact cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m9 hg9 h9 => hBody wc wc m9 hg9 h9
          · rw [ite_eq_right hlt] at h3 ⊢; exact hBody 1#64 c m3 hg3 h3
    · rw [ite_eq_right hct] at h1 ⊢; exact hBody 1#64 c m1 hg1 h1

theorem leanTcWhnfCoreSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {cr cp : Bool}
    {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hWcc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf_core_cached" t3bbb tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcWhnfCoreSpec Γ₁ (rt, tc, e, cr, cp, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcWhnfCoreSpec Γ₂ (rt, tc, e, cr, cp, ()) m Q2 X2 :=
  cCall_g hWcc hg h hQ

/-- Guard-lifting for `lean__tc_whnf`: handles `.mdata` self-recursion strictly decreasing `mdOf`,
and `leanTcWhnfLoop` with disjoint `tc + 64#64` fuel decrement (`sfDisjGuard64_tc64`). -/
theorem leanTcWhnfSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf_core" t3bb tExpE)
    (hRn : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_reduce_nat" t3 tExpOE)
    (hWhnfMd : ∀ inner, mdOf inner < mdOf e →
      ∀ m0 P, sfTcGuardMem tc rd maxRd nd m0 →
        Γ₁ "lean__tc_whnf" t3 tExpE (rt, tc, inner, ()) m0 P (fun _ _ _ _ => False) →
        ∃ P', Γ₂ "lean__tc_whnf" t3 tExpE (rt, tc, inner, ()) m0 P' (fun _ _ _ _ => False) ∧
          ∀ r m', P' r m' → sfTcGuardMem tc rd maxRd nd m' ∧ P r m')
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcWhnfSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcWhnfSpec Γ₂ (rt, tc, e, ()) m Q2 X2 := by
  have hLoop : ∀ st pool n t m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcWhnfLoop Γ₁ rt tc st pool e Q1 n t m0 →
      leanTcWhnfLoop Γ₂ rt tc st pool e Q2 n t m0 := by
    intro st pool n; induction n with
    | zero => intro _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro t m0 hg0 h0
      exact cCall_g hWc hg0 h0 fun ⟨ok1, t1, _, ⟨⟩⟩ m1 hg1 h1 => by
        dsimp only at h1 ⊢; cases ok1
        · simp only [↓reduceIte] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'
        · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
          exact cCall_g hRn hg1 h1 fun ⟨okN, hasV, _, _, ⟨⟩⟩ m2 hg2 h2 => by
            dsimp only at h2 ⊢; cases okN
            · simp only [↓reduceIte] at h2 ⊢
              exact cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
                cCall_ext_g hext (by decide) hg3 h3 fun _ m' hg' h' => hQ _ m' hg' h'
            · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢; cases hasV
              · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢
                exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
                  mAdoptTcOptRes_g hext hg3 h3
                    (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
                      cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h')
                    (fun _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun ⟨ins, ⟨⟩⟩ _ hg5 h5 =>
                      by
                      dsimp only at h5 ⊢
                      by_cases hi : ins = 2#32
                      · rw [ite_eq_left hi] at h5 ⊢
                        exact mTcFail_g hext hg5 h5 fun _ _ hg6 h6 =>
                          cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                            cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                      · rw [ite_eq_right hi] at h5 ⊢
                        exact cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h')
                    fun nxt m4 hg4 h4 => by
                      obtain ⟨flV, Rfl, hmfl, hbr⟩ := h4
                      obtain ⟨Rfl', hmfl', hpost⟩ :=
                        sfTcGuardMem_upd64_disj (v := flV - 1#64) (sfDisjGuard64_tc64 tc) hg4 hmfl
                      refine ⟨flV, Rfl', hmfl', ?_⟩
                      by_cases hfl0 : flV = 0#64
                      · rw [ite_eq_left hfl0] at hbr ⊢
                        exact mTcFail_g hext hg4 hbr fun _ _ hg5 h5 =>
                          cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                            cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                              cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                      · rw [ite_eq_right hfl0] at hbr ⊢; intro m5 hm5
                        obtain ⟨hR5, hg5⟩ := hpost m5 hm5
                        exact cCall_ext_g hext (by decide) hg5 (hbr m5 hR5) fun _ _ hg6 h6 =>
                          cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                            cCall_ext_g hext (by decide) hg7 h7 fun _ m8 hg8 h8 => ih nxt m8 hg8 h8
              · simp only [↓reduceIte] at h2 ⊢
                exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨ins, ⟨⟩⟩ _ hg3 h3 => by
                  dsimp only at h3 ⊢
                  by_cases hi : ins = 2#32
                  · rw [ite_eq_left hi] at h3 ⊢
                    exact mTcFail_g hext hg3 h3 fun _ _ hg4 h4 =>
                      cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
                        cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                          cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
                  · rw [ite_eq_right hi] at h3 ⊢
                    exact cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
                      cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
  have hAfter : ∀ tag m2, sfTcGuardMem tc rd maxRd nd m2 →
      leanTcWhnfAfterFvar Γ₁ rt tc e tag Q1 m2 → leanTcWhnfAfterFvar Γ₂ rt tc e tag Q2 m2 :=
    fun tag m2 hg2 h2 =>
      cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
      mTcStPool_g hg3 h3 fun st pool _ hg4 h4 =>
      cCall_ext_g hext (by decide) hg4 h4 fun ⟨hit, ⟨⟩⟩ m5 hg5 h5 => by
        dsimp only at h5 ⊢
        by_cases hh2 : hit = 2#64
        · rw [ite_eq_left hh2] at h5 ⊢; exact mTcFail_g hext hg5 h5 fun _ m' hg' h' =>
          hQ _ m' hg' h'
        · rw [ite_eq_right hh2] at h5 ⊢
          by_cases hh0 : hit ≠ 0#64
          · rw [ite_eq_left hh0] at h5 ⊢
            exact cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h'
          · rw [ite_eq_right hh0] at h5 ⊢
            have hRun : ∀ m6, sfTcGuardMem tc rd maxRd nd m6 →
                cInc Γ₁ e (fun m7 => ∃ n, leanTcWhnfLoop Γ₁ rt tc st pool e Q1 n e m7) m6 →
                cInc Γ₂ e (fun m7 => ∃ n, leanTcWhnfLoop Γ₂ rt tc st pool e Q2 n e m7) m6 :=
              fun _ hg6 hr => cCall_ext_g hext (by decide) hg6 hr fun _ m7 hg7 ⟨n, hn⟩ =>
                ⟨n, hLoop st pool n e m7 hg7 hn⟩
            exact mRd64_g hg5 h5 fun hooks m6 hg6 h6 => by
              by_cases hhk : hooks ≠ 0#64 ∧ tag = 5#32
              · rw [ite_eq_left hhk] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                  mAdoptTcOptRes_g hext hg7 h7 (fun _ m' hg' h' => hQ _ m' hg' h') hRun
                    fun _ _ hg8 h8 => cCall_ext_g hext (by decide) hg8 h8 fun ⟨ins,
                      ⟨⟩⟩ m9 hg9 h9 => by
                      dsimp only at h9 ⊢
                      by_cases hi : ins = 2#32
                      · rw [ite_eq_left hi] at h9 ⊢
                        exact mTcFail_g hext hg9 h9 fun _ _ hgA hA =>
                          cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
                      · rw [ite_eq_right hi] at h9 ⊢; exact hQ _ m9 hg9 h9
              · rw [ite_eq_right hhk] at h6 ⊢; exact hRun m6 hg6 h6
  dsimp only [leanTcWhnfSpec] at h ⊢
  refine mRd32_g hg h fun err0 m0 hg0 h0 => ?_
  by_cases herr : err0 ≠ 0#32
  · rw [ite_eq_left herr] at h0 ⊢; exact hQ _ m0 hg0 h0
  · rw [ite_eq_right herr] at h0 ⊢
    obtain ⟨P, hP, hcont⟩ := h0
    refine ⟨fun r m1 => sfTcGuardMem tc rd maxRd nd m1 ∧ (r.1 = 10#32 → 0 < mdOf e) ∧ P r m1,
      hext.2.1 e m0 P hg0 hP, fun ⟨tag, ⟨⟩⟩ m1 ⟨hg1, htagMd, hp1⟩ => ?_⟩
    have h1 := hcont (tag, ()) m1 hp1; dsimp only at h1 ⊢
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'
    · rw [ite_eq_right heasy] at h1 ⊢
      by_cases h10 : tag = 10#32
      · rw [ite_eq_left h10] at h1 ⊢
        have hposMd : 0 < mdOf e := htagMd h10
        obtain ⟨P2, hP2, hcont2⟩ := h1
        refine ⟨fun r m2 => sfTcGuardMem tc rd maxRd nd m2 ∧
          (1#32 = 1#32 → 0 < mdOf e → mdOf r.1 < mdOf e) ∧ P2 r m2,
          hext.2.2.1 e 1#32 m1 P2 hg1 hP2, fun ⟨inner, ⟨⟩⟩ m2 ⟨hg2, hltMd, hp2⟩ => ?_⟩
        have h2 := hcont2 (inner, ()) m2 hp2
        obtain ⟨Pw, hPw, hcw⟩ := h2
        obtain ⟨Pw', hPw', himpW⟩ := hWhnfMd inner (hltMd rfl hposMd) m2 Pw hg2 hPw
        exact ⟨Pw', hPw', fun r m' hpw' => let ⟨hg', hpw⟩ := himpW r m' hpw'
        hQ r m' hg' (hcw r m' hpw)⟩
      · rw [ite_eq_right h10] at h1 ⊢
        by_cases h1t : tag = 1#32
        · rw [ite_eq_left h1t] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨il, ⟨⟩⟩ m2 hg2 h2 => by
            dsimp only at h2 ⊢
            by_cases hil : il = 0#32
            · rw [ite_eq_left hil] at h2 ⊢
              exact cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'
            · rw [ite_eq_right hil] at h2 ⊢; exact hAfter tag m2 hg2 h2
        · rw [ite_eq_right h1t] at h1 ⊢; exact hAfter tag m1 hg1 h1

/-- Guard-lifting for Rank-0 `ScopedRecDepth` cut #1 (`lean__tc_whnf_core_cached`):
strictly increments `rd ↦ rd + 1#64` inside `scopedRecDepthEnter` (using `hext1` and inner callee
hypotheses at `rd + 1#64`) and restores `rd + 1#64 ↦ rd` via `scopedRecDepthExit_g`! -/
theorem leanTcWhnfCoreCachedSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32}
    {cr cp cache : Bool} {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64}
    {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext0 : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hext1 : rd.toNat < maxRd.toNat → sfGuardExtOk tc (rd + 1#64) maxRd nd M mdOf Γ₁ Γ₂)
    (hWcc : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_whnf_core_cached" t3bbb tExpE)
    (hWf : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_whnf_fvar" t3bb tExpE)
    (hRp : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_reduce_proj" t3bb tExpOE)
    (hWc : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_whnf_core" t3bb tExpE)
    (hRr : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lk_tc_reduce_recursor" t2ii t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcWhnfCoreCachedSpec Γ₁ (rt, tc, e, cr, cp, cache, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcWhnfCoreCachedSpec Γ₂ (rt, tc, e, cr, cp, cache, ()) m Q2 X2 := by
  refine scopedRecDepthEnter_g hext0 hg h
    (fun m' hg' hf => mTcErrCode_g hext0 hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h'')
    fun hlt m0 hg0 h0 => ?_
  have he1 := hext1 hlt
  have hExit : ∀ res m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      scopedRecDepthExit tc (fun m'' => Q1 res m'') m' →
      scopedRecDepthExit tc (fun m'' => Q2 res m'') m' :=
    fun _ _ hg' hex => scopedRecDepthExit_g hg' hex fun m'' hg'' h'' => hQ _ m'' hg'' h''
  have hStore : ∀ st pool r m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      leanTcWhnfCoreCacheStore Γ₁ rt tc st pool e cr cp cache r Q1 m' →
      leanTcWhnfCoreCacheStore Γ₂ rt tc st pool e cr cp cache r Q2 m' := fun st pool r m' hg' hs =>
        by
    dsimp only [leanTcWhnfCoreCacheStore] at hs ⊢
    by_cases hc : cache = true ∧ cr = false ∧ cp = false
    · rw [ite_eq_left hc] at hs ⊢
      exact cCall_ext_g he1 (by decide) hg' hs fun ⟨ins, ⟨⟩⟩ m1 hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases hi : ins = 2#32
        · rw [ite_eq_left hi] at h1 ⊢
          exact mTcFail_g he1 hg1 h1 fun _ _ hg2 h2 =>
            cCall_ext_g he1 (by decide) hg2 h2 fun _ m3 hg3 h3 => hExit _ m3 hg3 h3
        · rw [ite_eq_right hi] at h1 ⊢; exact hExit _ m1 hg1 h1
    · rw [ite_eq_right hc] at hs ⊢; exact hExit _ m' hg' hs
  have hBetaLoop : ∀ numArgs {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop},
      (∀ cf mc m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' → k1 cf mc m' → k2 cf mc m') →
      ∀ n cf mc m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
        leanTcWhnfBetaLoop Γ₁ numArgs k1 n cf mc m' →
        leanTcWhnfBetaLoop Γ₂ numArgs k2 n cf mc m' := by
    intro numArgs k1 k2 hk n; induction n with
    | zero => intro _ _ _ _ h; exact h.elim
    | succ n ih =>
      intro cf mc m' hg' hb
      exact cCall_ext_g he1 (by decide) hg' hb fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
        cCall_ext_g he1 (by decide) hg1 h1 fun ⟨bt, ⟨⟩⟩ m2 hg2 h2 => by
          dsimp only at h2 ⊢
          by_cases hbt : bt = 6#32 ∧ mc.ult numArgs = true
          · rw [ite_eq_left hbt] at h2 ⊢
            exact cCall_ext_g he1 (by decide) hg2 h2 fun ⟨b2, ⟨⟩⟩ m3 hg3 h3 => ih b2 _ m3 hg3 h3
          · rw [ite_eq_right hbt] at h2 ⊢; exact hk cf mc m2 hg2 h2
  have hFreeErr : ∀ data ec m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γ₁ rt 1#64
        (scopedRecDepthExit tc (fun m'' => Q1 (false, 0#64, ec, ()) m''))) m' →
      cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ()) (cDec Γ₂ rt 1#64
        (scopedRecDepthExit tc (fun m'' => Q2 (false, 0#64, ec, ()) m''))) m' := fun _ _ _ hg' hf =>
    cCall_ext_g he1 (by decide) hg' hf fun _ _ hg1 h1 =>
      cCall_ext_g he1 (by decide) hg1 h1 fun _ m2 hg2 h2 => hExit _ m2 hg2 h2
  have hSame : ∀ st pool data sz f same m4, sfTcGuardMem tc (rd + 1#64) maxRd nd m4 →
      leanTcWhnfSameCont Γ₁ rt tc st pool e data sz f cr cp cache Q1 same m4 →
      leanTcWhnfSameCont Γ₂ rt tc st pool e data sz f cr cp cache Q2 same m4 :=
    fun st pool data sz f same m4 hg4 h4 => by
      dsimp only [leanTcWhnfSameCont] at h4 ⊢
      by_cases hs2 : same = 2#32
      · rw [ite_eq_left hs2] at h4 ⊢
        exact mTcFail_g he1 hg4 h4 fun _ _ hg5 h5 =>
          cCall_ext_g he1 (by decide) hg5 h5 fun _ m6 hg6 h6 => hFreeErr data _ m6 hg6 h6
      · rw [ite_eq_right hs2] at h4 ⊢
        by_cases hs0 : same ≠ 0#32
        · rw [ite_eq_left hs0] at h4 ⊢
          exact cCall_g (hRr hlt) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            mAdoptTcOptRes_g he1 hg5 h5
              (fun _ _ hg6 h6 => cCall_ext_g he1 (by decide) hg6 h6 fun _ m7 hg7 h7 =>
                hFreeErr data _ m7 hg7 h7)
              (fun _ hg6 h6 => cCall_ext_g he1 (by decide) hg6 h6 fun _ _ hg7 h7 =>
                cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                cCall_ext_g he1 (by decide) hg8 h8 fun _ _ hg9 h9 =>
                cCall_ext_g he1 (by decide) hg9 h9 fun _ mA hgA hA => hExit _ mA hgA hA)
              fun _ _ hg6 h6 => cCall_g (hWcc hlt) hg6 h6 fun _ _ hg7 h7 =>
                cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                cCall_ext_g he1 (by decide) hg8 h8 fun _ _ hg9 h9 =>
                cCall_ext_g he1 (by decide) hg9 h9 fun _ _ hgA hA =>
                cCall_ext_g he1 (by decide) hgA hA fun _ mB hgB hB => hExit _ mB hgB hB
        · rw [ite_eq_right hs0] at h4 ⊢
          exact cCall_ext_g he1 (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            mAdoptExpr_g he1 hg5 h5
              (fun _ _ hg6 h6 => cCall_ext_g he1 (by decide) hg6 h6 fun _ m7 hg7 h7 =>
                hFreeErr data _ m7 hg7 h7)
              fun _ _ hg6 h6 => cCall_g (hWcc hlt) hg6 h6 fun ⟨okA, rA, _, ⟨⟩⟩ _ hg7 h7 => by
                dsimp only at h7 ⊢; cases okA
                · simp only [↓reduceIte] at h7 ⊢
                  exact cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                    cCall_ext_g he1 (by decide) hg8 h8 fun _ m9 hg9 h9 => hFreeErr data _ m9 hg9 h9
                · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢
                  exact cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                    cCall_ext_g he1 (by decide) hg8 h8 fun _ _ hg9 h9 =>
                    cCall_ext_g he1 (by decide) hg9 h9 fun _ _ hgA hA =>
                    cCall_ext_g he1 (by decide) hgA hA fun _ _ hgB hB =>
                    cCall_ext_g he1 (by decide) hgB hB fun _ mC hgC hC =>
                      hStore st pool rA mC hgC hC
  have hDisp : ∀ st pool tag m2, sfTcGuardMem tc (rd + 1#64) maxRd nd m2 →
      leanTcWhnfCoreDisp Γ₁ rt tc st pool e tag cr cp cache Q1 m2 →
      leanTcWhnfCoreDisp Γ₂ rt tc st pool e tag cr cp cache Q2 m2 := fun st pool tag m2 hg2 h2 => by
    have hOnErrR : ∀ ec m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
        cDec Γ₁ rt 1#64 (scopedRecDepthExit tc (fun m'' => Q1 (false, 0#64, ec, ()) m'')) m' →
        cDec Γ₂ rt 1#64 (scopedRecDepthExit tc (fun m'' => Q2 (false, 0#64, ec, ()) m'')) m' :=
      fun _ _ hg' hr => cCall_ext_g he1 (by decide) hg' hr fun _ m'' hg'' h'' =>
        hExit _ m'' hg'' h''
    dsimp only [leanTcWhnfCoreDisp] at h2 ⊢
    by_cases ht1 : tag = 1#32
    · rw [ite_eq_left ht1] at h2 ⊢
      exact cCall_g (hWf hlt) hg2 h2 fun _ m3 hg3 h3 => hExit _ m3 hg3 h3
    · rw [ite_eq_right ht1] at h2 ⊢
      by_cases ht11 : tag = 11#32
      · rw [ite_eq_left ht11] at h2 ⊢
        exact cCall_g (hRp hlt) hg2 h2 fun ⟨okP, hasP, _, _, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢; cases okP
          · simp only [↓reduceIte] at h3 ⊢; exact hOnErrR _ m3 hg3 h3
          · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢; cases hasP
            · simp only [Bool.false_eq_true, ↓reduceIte] at h3 ⊢
              exact cCall_ext_g he1 (by decide) hg3 h3 fun _ _ hg4 h4 =>
                cCall_ext_g he1 (by decide) hg4 h4 fun _ m5 hg5 h5 => hStore st pool e m5 hg5 h5
            · simp only [↓reduceIte] at h3 ⊢
              exact cCall_g (hWcc hlt) hg3 h3 fun ⟨okW, rw', _, ⟨⟩⟩ _ hg4 h4 => by
                dsimp only at h4 ⊢; cases okW
                · simp only [↓reduceIte] at h4 ⊢
                  exact cCall_ext_g he1 (by decide) hg4 h4 fun _ m5 hg5 h5 => hOnErrR _ m5 hg5 h5
                · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
                  exact cCall_ext_g he1 (by decide) hg4 h4 fun _ _ hg5 h5 =>
                    cCall_ext_g he1 (by decide) hg5 h5 fun _ _ hg6 h6 =>
                    cCall_ext_g he1 (by decide) hg6 h6 fun _ m7 hg7 h7 =>
                      hStore st pool rw' m7 hg7 h7
      · rw [ite_eq_right ht11] at h2 ⊢
        by_cases ht5 : tag = 5#32
        · rw [ite_eq_left ht5] at h2 ⊢
          refine whnfCollectAppRevArgs_g he1 hg2 h2 fun data sz f0 m3 hg3 h3 => ?_
          dsimp only [leanTcWhnfAppAfterVec] at h3 ⊢
          by_cases hf0 : f0 = 0#64
          · rw [ite_eq_left hf0] at h3 ⊢
            exact mTcFail_g he1 hg3 h3 fun _ m4 hg4 h4 => hFreeErr data _ m4 hg4 h4
          · rw [ite_eq_right hf0] at h3 ⊢
            exact cCall_g (hWc hlt) hg3 h3 fun ⟨okF, f, _, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢; cases okF
              · simp only [↓reduceIte] at h4 ⊢; exact hFreeErr data _ m4 hg4 h4
              · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
                exact cCall_ext_g he1 (by decide) hg4 h4 fun ⟨ft, ⟨⟩⟩ m5 hg5 h5 => by
                  dsimp only at h5 ⊢
                  by_cases hft : ft = 6#32
                  · rw [ite_eq_left hft] at h5 ⊢
                    obtain ⟨n, hn⟩ := h5
                    refine ⟨n, hBetaLoop sz (fun cf mc m6 hg6 h6 => ?_) n f 1#64 m5 hg5 hn⟩
                    dsimp only [leanTcWhnfBetaCont] at h6 ⊢
                    exact cCall_ext_g he1 (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                      cCall_ext_g he1 (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                      mAdoptExpr_g he1 hg8 h8
                        (fun _ _ hg9 h9 => cCall_ext_g he1 (by decide) hg9 h9 fun _ mA hgA hA =>
                          hFreeErr data _ mA hgA hA)
                        fun _ _ hg9 h9 => cCall_ext_g he1 (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                        mAdoptExpr_g he1 hgA hA
                          (fun _ _ hgB hB => cCall_ext_g he1 (by decide) hgB hB fun _ _ hgC hC =>
                            cCall_ext_g he1 (by decide) hgC hC fun _ mD hgD hD =>
                              hFreeErr data _ mD hgD hD)
                          fun _ _ hgB hB => cCall_g (hWcc hlt) hgB hB fun ⟨okB, rB, _,
                            ⟨⟩⟩ _ hgC hC => by
                            dsimp only at hC ⊢; cases okB
                            · simp only [↓reduceIte] at hC ⊢
                              exact cCall_ext_g he1 (by decide) hgC hC fun _ _ hgD hD =>
                                cCall_ext_g he1 (by decide) hgD hD fun _ _ hgE hE =>
                                cCall_ext_g he1 (by decide) hgE hE fun _ mF hgF hF =>
                                  hFreeErr data _ mF hgF hF
                            · simp only [Bool.true_eq_false, ↓reduceIte] at hC ⊢
                              exact cCall_ext_g he1 (by decide) hgC hC fun _ _ hgD hD =>
                                cCall_ext_g he1 (by decide) hgD hD fun _ _ hgE hE =>
                                cCall_ext_g he1 (by decide) hgE hE fun _ _ hgF hF =>
                                cCall_ext_g he1 (by decide) hgF hF fun _ _ hgG hG =>
                                cCall_ext_g he1 (by decide) hgG hG fun _ _ hgH hH =>
                                cCall_ext_g he1 (by decide) hgH hH fun _ mI hgI hI =>
                                  hStore st pool rB mI hgI hI
                  · rw [ite_eq_right hft] at h5 ⊢
                    by_cases hff0 : f = f0
                    · rw [ite_eq_left hff0] at h5 ⊢; exact hSame st pool data sz f 1#32 m5 hg5 h5
                    · rw [ite_eq_right hff0] at h5 ⊢
                      exact cCall_ext_g he1 (by decide) hg5 h5 fun ⟨same, ⟨⟩⟩ m6 hg6 h6 =>
                        hSame st pool data sz f same m6 hg6 h6
        · rw [ite_eq_right ht5] at h2 ⊢
          exact cCall_ext_g he1 (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
            cCall_ext_g he1 (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
            cCall_ext_g he1 (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            mAdoptExpr_g he1 hg5 h5 hOnErrR fun _ _ hg6 h6 =>
              cCall_g (hWcc hlt) hg6 h6 fun ⟨okL, rl, _, ⟨⟩⟩ _ hg7 h7 => by
                dsimp only at h7 ⊢; cases okL
                · simp only [↓reduceIte] at h7 ⊢
                  exact cCall_ext_g he1 (by decide) hg7 h7 fun _ m8 hg8 h8 => hOnErrR _ m8 hg8 h8
                · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢
                  exact cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                    cCall_ext_g he1 (by decide) hg8 h8 fun _ _ hg9 h9 =>
                    cCall_ext_g he1 (by decide) hg9 h9 fun _ mA hgA hA =>
                      hStore st pool rl mA hgA hA
  have hAfterEasy : ∀ tag m1, sfTcGuardMem tc (rd + 1#64) maxRd nd m1 →
      leanTcWhnfCoreAfterEasy Γ₁ rt tc e tag cr cp cache Q1 m1 →
      leanTcWhnfCoreAfterEasy Γ₂ rt tc e tag cr cp cache Q2 m1 := fun tag m1 hg1 h1 =>
    mTcStPool_g hg1 h1 fun st pool m2 hg2 h2 => by
      cases cache
      · simp only [Bool.false_eq_true, ↓reduceIte] at h2 ⊢; exact hDisp st pool tag m2 hg2 h2
      · simp only [↓reduceIte] at h2 ⊢
        exact cCall_ext_g he1 (by decide) hg2 h2 fun _ _ hg3 h3 =>
          cCall_ext_g he1 (by decide) hg3 h3 fun ⟨hit, ⟨⟩⟩ m4 hg4 h4 => by
            dsimp only at h4 ⊢
            by_cases hh2 : hit = 2#64
            · rw [ite_eq_left hh2] at h4 ⊢
              exact mTcFail_g he1 hg4 h4 fun _ m5 hg5 h5 => hExit _ m5 hg5 h5
            · rw [ite_eq_right hh2] at h4 ⊢
              by_cases hh0 : hit ≠ 0#64
              · rw [ite_eq_left hh0] at h4 ⊢
                exact cCall_ext_g he1 (by decide) hg4 h4 fun _ m5 hg5 h5 => hExit _ m5 hg5 h5
              · rw [ite_eq_right hh0] at h4 ⊢; exact hDisp st pool tag m4 hg4 h4
  exact cCall_ext_g he1 (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases heasy : tag = 0#32 ∨ tag = 3#32 ∨ tag = 2#32 ∨ tag = 7#32 ∨ tag = 4#32 ∨
        tag = 6#32 ∨ tag = 9#32
    · rw [ite_eq_left heasy] at h1 ⊢
      exact cCall_ext_g he1 (by decide) hg1 h1 fun _ m2 hg2 h2 => hExit _ m2 hg2 h2
    · rw [ite_eq_right heasy] at h1 ⊢
      by_cases h10 : tag = 10#32
      · rw [ite_eq_left h10] at h1 ⊢
        exact cCall_ext_g he1 (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
          cCall_g (hWcc hlt) hg2 h2 fun _ m3 hg3 h3 => hExit _ m3 hg3 h3
      · rw [ite_eq_right h10] at h1 ⊢
        by_cases h1t : tag = 1#32
        · rw [ite_eq_left h1t] at h1 ⊢
          exact cCall_ext_g he1 (by decide) hg1 h1 fun ⟨il, ⟨⟩⟩ m2 hg2 h2 => by
            dsimp only at h2 ⊢
            by_cases hil : il = 0#32
            · rw [ite_eq_left hil] at h2 ⊢
              exact cCall_ext_g he1 (by decide) hg2 h2 fun _ m3 hg3 h3 => hExit _ m3 hg3 h3
            · rw [ite_eq_right hil] at h2 ⊢; exact hAfterEasy tag m2 hg2 h2
        · rw [ite_eq_right h1t] at h1 ⊢; exact hAfterEasy tag m1 hg1 h1

/-! ## 2. `Nat` Reduction Helpers (`reduce_bin_nat_op`, `reduce_pow`, `reduce_shiftLeft`,
`reduce_bin_nat_pred`, `reduce_nat`) -/

theorem leanTcReduceBinNatOpSpec_g {tc rd maxRd rt e : BitVec 64} {nd op : BitVec 32} {cs : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceBinNatOpSpec Γ₁ (rt, tc, op, e, cs, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceBinNatOpSpec Γ₂ (rt, tc, op, e, cs, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
  cCall_g hW hg2 h2 fun ⟨ok1, arg1, _, ⟨⟩⟩ m3 hg3 h3 => by
    dsimp only at h3 ⊢; cases ok1
    · simp only [↓reduceIte] at h3 ⊢; exact hQ _ m3 hg3 h3
    · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
      exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨v1, ⟨⟩⟩ _ hg4 h4 => by
        dsimp only at h4 ⊢
        by_cases hv1 : v1 = 0#64
        · rw [ite_eq_left hv1] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
        · rw [ite_eq_right hv1] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            cCall_g hW hg5 h5 fun ⟨ok2, arg2, _, ⟨⟩⟩ _ hg6 h6 => by
              dsimp only at h6 ⊢; cases ok2
              · simp only [↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
              · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨v2, ⟨⟩⟩ _ hg7 h7 => by
                  dsimp only at h7 ⊢
                  by_cases hv2 : v2 = 0#64
                  · rw [ite_eq_left hv2] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h'
                  · rw [ite_eq_right hv2] at h7 ⊢
                    exact mTcStPool_g hg7 h7 fun _ _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                      mAdoptExpr_g hext hg9 h9
                        (fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' => hQ _ m' hg' h')
                        fun res _ hgA hA => by
                          have hRetOk : ∀ m6, sfTcGuardMem tc rd maxRd nd m6 →
                              cDec Γ₁ rt arg2 (cDec Γ₁ rt arg1
                                (fun m' => Q1 (true, true, res, 0#32, ()) m')) m6 →
                              cDec Γ₂ rt arg2 (cDec Γ₂ rt arg1
                                (fun m' => Q2 (true, true, res, 0#32, ()) m')) m6 :=
                            fun _ hg6 hr => cCall_ext_g hext (by decide) hg6 hr fun _ _ hg7 h7 =>
                              cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                          cases cs
                          · simp only [Bool.false_eq_true, ↓reduceIte] at hA ⊢
                            exact hRetOk _ hgA hA
                          · simp only [↓reduceIte] at hA ⊢
                            exact cCall_ext_g hext (by decide) hgA hA fun ⟨_, ⟨⟩⟩ _ hgB hB =>
                              cCall_ext_g hext (by decide) hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                              cCall_ext_g hext (by decide) hgC hC fun ⟨_, ⟨⟩⟩ _ hgD hD =>
                              cCall_ext_g hext (by decide) hgD hD fun ⟨okS, ⟨⟩⟩ _ hgE hE => by
                                dsimp only at hE ⊢
                                by_cases hok : okS = 0#32
                                · rw [ite_eq_left hok] at hE ⊢
                                  exact mRd32_g hgE hE fun _ _ hgF hF =>
                                    cCall_ext_g hext (by decide) hgF hF fun _ _ hgG hG =>
                                    cCall_ext_g hext (by decide) hgG hG fun _ _ hgH hH =>
                                    cCall_ext_g hext (by decide) hgH hH fun _ m' hg' h' =>
                                      hQ _ m' hg' h'
                                · rw [ite_eq_right hok] at hE ⊢; exact hRetOk _ hgE hE

theorem leanTcReducePowSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReducePowSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReducePowSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
  cCall_g hW hg2 h2 fun ⟨ok1, arg1, _, ⟨⟩⟩ m3 hg3 h3 => by
    dsimp only at h3 ⊢; cases ok1
    · simp only [↓reduceIte] at h3 ⊢; exact hQ _ m3 hg3 h3
    · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
      exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨base, ⟨⟩⟩ _ hg4 h4 => by
        dsimp only at h4 ⊢
        by_cases hb : base = 0#64
        · rw [ite_eq_left hb] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
        · rw [ite_eq_right hb] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            cCall_g hW hg5 h5 fun ⟨ok2, arg2, _, ⟨⟩⟩ _ hg6 h6 => by
              dsimp only at h6 ⊢; cases ok2
              · simp only [↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
              · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨exp, ⟨⟩⟩ _ hg7 h7 => by
                  dsimp only at h7 ⊢
                  by_cases hex : exp = 0#64
                  · rw [ite_eq_left hex] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h'
                  · rw [ite_eq_right hex] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun ⟨k, ⟨⟩⟩ _ hg8 h8 => by
                      have hDoPow : ∀ m6, sfTcGuardMem tc rd maxRd nd m6 →
                          mTcStPool tc (fun _ pool =>
                            cCall1 Γ₁ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                              (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
                                mAdoptExpr Γ₁ tc rRaw
                                  (fun ec => cDec Γ₁ rt arg2 (cDec Γ₁ rt arg1
                                    (fun m' => Q1 (false, false, 0#64, ec, ()) m')))
                                  (fun res => cDec Γ₁ rt arg2 (cDec Γ₁ rt arg1
                                    (fun m' => Q1 (true, true, res, 0#32, ()) m'))))) m6 →
                          mTcStPool tc (fun _ pool =>
                            cCall1 Γ₂ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                              (rt, pool, 8#32, base, exp, ()) (fun rRaw =>
                                mAdoptExpr Γ₂ tc rRaw
                                  (fun ec => cDec Γ₂ rt arg2 (cDec Γ₂ rt arg1
                                    (fun m' => Q2 (false, false, 0#64, ec, ()) m')))
                                  (fun res => cDec Γ₂ rt arg2 (cDec Γ₂ rt arg1
                                    (fun m' => Q2 (true, true, res, 0#32, ()) m'))))) m6 :=
                        fun _ hg6 hp => mTcStPool_g hg6 hp fun _ _ _ hg7 h7 =>
                          cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                          mAdoptExpr_g hext hg8 h8
                            (fun _ _ hg9 h9 => cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                              cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h')
                            fun _ _ hg9 h9 => cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                              cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
                      dsimp only at h8 ⊢
                      by_cases hk : k = 0xFFFFFFFFFFFFFFFF#64
                      · rw [ite_eq_left hk] at h8 ⊢
                        exact mRd32_g hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                            cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
                      · rw [ite_eq_right hk] at h8 ⊢
                        by_cases hchk : base ≠ 1#64 ∧ base ≠ 3#64 ∧ k ≠ 0#64
                        · rw [ite_eq_left hchk] at h8 ⊢
                          exact cCall_ext_g hext (by decide) hg8 h8 fun ⟨bsz, ⟨⟩⟩ _ hg9 h9 =>
                            mRd64_g hg9 h9 fun maxSz _ hgA hA => by
                              by_cases hov : (maxSz / k).ult bsz = true
                              · rw [ite_eq_left hov] at hA ⊢
                                exact mTcFail_g hext hgA hA fun _ _ hgB hB =>
                                  cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                                    cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                                      hQ _ m' hg' h'
                              · rw [ite_eq_right hov] at hA ⊢; exact hDoPow _ hgA hA
                        · rw [ite_eq_right hchk] at h8 ⊢; exact hDoPow _ hg8 h8

theorem leanTcReduceShiftLeftSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceShiftLeftSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceShiftLeftSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
  cCall_g hW hg2 h2 fun ⟨ok1, arg1, _, ⟨⟩⟩ m3 hg3 h3 => by
    dsimp only at h3 ⊢; cases ok1
    · simp only [↓reduceIte] at h3 ⊢; exact hQ _ m3 hg3 h3
    · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
      exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨v, ⟨⟩⟩ _ hg4 h4 => by
        dsimp only at h4 ⊢
        by_cases hv : v = 0#64
        · rw [ite_eq_left hv] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
        · rw [ite_eq_right hv] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            cCall_g hW hg5 h5 fun ⟨ok2, arg2, _, ⟨⟩⟩ _ hg6 h6 => by
              dsimp only at h6 ⊢; cases ok2
              · simp only [↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
              · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨sh, ⟨⟩⟩ _ hg7 h7 => by
                  have hDoShl : ∀ m5, sfTcGuardMem tc rd maxRd nd m5 →
                      mTcStPool tc (fun _ pool =>
                        cCall1 Γ₁ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                          (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
                            mAdoptExpr Γ₁ tc rRaw
                              (fun ec => cDec Γ₁ rt arg2 (cDec Γ₁ rt arg1
                                (fun m' => Q1 (false, false, 0#64, ec, ()) m')))
                              (fun res => cDec Γ₁ rt arg2 (cDec Γ₁ rt arg1
                                (fun m' => Q1 (true, true, res, 0#32, ()) m'))))) m5 →
                      mTcStPool tc (fun _ pool =>
                        cCall1 Γ₂ "lk_reduce_nat_binop" [i64, i64, i32, i64, i64] i64
                          (rt, pool, 14#32, v, sh, ()) (fun rRaw =>
                            mAdoptExpr Γ₂ tc rRaw
                              (fun ec => cDec Γ₂ rt arg2 (cDec Γ₂ rt arg1
                                (fun m' => Q2 (false, false, 0#64, ec, ()) m')))
                              (fun res => cDec Γ₂ rt arg2 (cDec Γ₂ rt arg1
                                (fun m' => Q2 (true, true, res, 0#32, ()) m'))))) m5 :=
                    fun _ hg5 hs => mTcStPool_g hg5 hs fun _ _ _ hg6 h6 =>
                      cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                      mAdoptExpr_g hext hg7 h7
                        (fun _ _ hg8 h8 => cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' => hQ _ m' hg' h')
                        fun _ _ hg8 h8 => cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' => hQ _ m' hg' h'
                  dsimp only at h7 ⊢
                  by_cases hsh : sh = 0#64
                  · rw [ite_eq_left hsh] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h'
                  · rw [ite_eq_right hsh] at h7 ⊢
                    by_cases hv1 : v ≠ 1#64
                    · rw [ite_eq_left hv1] at h7 ⊢
                      exact cCall_ext_g hext (by decide) hg7 h7 fun ⟨k, ⟨⟩⟩ _ hg8 h8 => by
                        dsimp only at h8 ⊢
                        by_cases hk : k = 0xFFFFFFFFFFFFFFFF#64
                        · rw [ite_eq_left hk] at h8 ⊢
                          exact mRd32_g hg8 h8 fun _ _ hg9 h9 =>
                            cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                              cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
                        · rw [ite_eq_right hk] at h8 ⊢
                          exact cCall_ext_g hext (by decide) hg8 h8 fun ⟨bsz, ⟨⟩⟩ _ hg9 h9 =>
                            mRd64_g hg9 h9 fun maxSz _ hgA hA => by
                              by_cases hov : maxSz.ult bsz = true ∨
                                  (maxSz - bsz).ult ((k >>> 3#64) + 1#64) = true
                              · rw [ite_eq_left hov] at hA ⊢
                                exact mTcFail_g hext hgA hA fun _ _ hgB hB =>
                                  cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                                    cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                                      hQ _ m' hg' h'
                              · rw [ite_eq_right hov] at hA ⊢; exact hDoShl _ hgA hA
                    · rw [ite_eq_right hv1] at h7 ⊢; exact hDoShl _ hg7 h7

theorem leanTcReduceBinNatPredSpec_g {tc rd maxRd rt e : BitVec 64} {nd op : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceBinNatPredSpec Γ₁ (rt, tc, op, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceBinNatPredSpec Γ₂ (rt, tc, op, e, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
  cCall_g hW hg2 h2 fun ⟨ok1, _, _, ⟨⟩⟩ m3 hg3 h3 => by
    dsimp only at h3 ⊢; cases ok1
    · simp only [↓reduceIte] at h3 ⊢; exact hQ _ m3 hg3 h3
    · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
      exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨v1, ⟨⟩⟩ _ hg4 h4 => by
        dsimp only at h4 ⊢
        by_cases hv1 : v1 = 0#64
        · rw [ite_eq_left hv1] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
        · rw [ite_eq_right hv1] at h4 ⊢
          exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            cCall_g hW hg5 h5 fun ⟨ok2, _, _, ⟨⟩⟩ _ hg6 h6 => by
              dsimp only at h6 ⊢; cases ok2
              · simp only [↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
              · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨v2, ⟨⟩⟩ _ hg7 h7 => by
                  dsimp only at h7 ⊢
                  by_cases hv2 : v2 = 0#64
                  · rw [ite_eq_left hv2] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h'
                  · rw [ite_eq_right hv2] at h7 ⊢
                    exact mTcStPool_g hg7 h7 fun _ _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                      mAdoptExpr_g hext hg9 h9
                        (fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' => hQ _ m' hg' h')
                        fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' => hQ _ m' hg' h'

/-- Guard-lifting for Rank-0 `ScopedNatDepth` cut (`lean__tc_reduce_nat`):
strictly increments `nd ↦ nd + 1#32` (`sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1`)
inside `scopedNatDepthEnter_g` and restores `nd + 1#32 ↦ nd` via `scopedNatDepthExit_g`! -/
theorem leanTcReduceNatSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext0 : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hext1 : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardExtOk tc rd maxRd (nd + 1#32) M mdOf Γ₁ Γ₂)
    (hW : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardCallOk tc rd maxRd (nd + 1#32) Γ₁ Γ₂ "lean__tc_whnf" t3 tExpE)
    (hBin : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardCallOk tc rd maxRd (nd + 1#32) Γ₁ Γ₂ "lean__tc_reduce_bin_nat_op" tBinNat tExpOE)
    (hPow : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardCallOk tc rd maxRd (nd + 1#32) Γ₁ Γ₂ "lean__tc_reduce_pow" t3 tExpOE)
    (hPred : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardCallOk tc rd maxRd (nd + 1#32) Γ₁ Γ₂ "lean__tc_reduce_bin_nat_pred" tBinPred tExpOE)
    (hShl : 0 < sfTcNatDepthRem nd → sfTcNatDepthRem (nd + 1#32) = sfTcNatDepthRem nd - 1 →
      sfGuardCallOk tc rd maxRd (nd + 1#32) Γ₁ Γ₂ "lean__tc_reduce_shiftLeft" t3 tExpOE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceNatSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceNatSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_ext_g hext0 (by decide) hg h fun ⟨nargs, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hn1 : nargs = 1#64
    · rw [ite_eq_left hn1] at h1 ⊢
      exact cCall_ext_g hext0 (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext0 (by decide) hg2 h2 fun ⟨ft, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases hft : ft ≠ 4#32
          · rw [ite_eq_left hft] at h3 ⊢; exact hQ _ m3 hg3 h3
          · rw [ite_eq_right hft] at h3 ⊢
            exact cCall_ext_g hext0 (by decide) hg3 h3 fun ⟨lvls, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢
              by_cases hlv : (lvls &&& 1#64) = 0#64
              · rw [ite_eq_left hlv] at h4 ⊢; exact hQ _ m4 hg4 h4
              · rw [ite_eq_right hlv] at h4 ⊢
                exact cCall_ext_g hext0 (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                  cCall_ext_g hext0 (by decide) hg5 h5 fun ⟨op, ⟨⟩⟩ m6 hg6 h6 => by
                    dsimp only at h6 ⊢
                    by_cases hop : op ≠ 1#32
                    · rw [ite_eq_left hop] at h6 ⊢; exact hQ _ m6 hg6 h6
                    · rw [ite_eq_right hop] at h6 ⊢
                      refine scopedNatDepthEnter_g hext0 hg6 h6
                        (fun m' hg' hf => mTcErrCode_g hext0 hg' hf fun _ m'' hg'' h'' =>
                          hQ _ m'' hg'' h'')
                        fun hpos hdec m7 hg7 h7 => ?_
                      have he1 := hext1 hpos hdec
                      have hEx : ∀ res m', sfTcGuardMem tc rd maxRd (nd + 1#32) m' →
                          scopedNatDepthExit tc (fun m'' => Q1 res m'') m' →
                          scopedNatDepthExit tc (fun m'' => Q2 res m'') m' :=
                        fun _ _ hg' hx => scopedNatDepthExit_g hg' hx fun m'' hg'' h'' =>
                          hQ _ m'' hg'' h''
                      exact cCall_ext_g he1 (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                        cCall_g (hW hpos hdec) hg8 h8 fun ⟨okA, _, _, ⟨⟩⟩ m9 hg9 h9 => by
                          dsimp only at h9 ⊢; cases okA
                          · simp only [↓reduceIte] at h9 ⊢; exact hEx _ m9 hg9 h9
                          · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢
                            exact cCall_ext_g he1 (by decide) hg9 h9 fun ⟨v0, ⟨⟩⟩ _ hgA hA => by
                              dsimp only at hA ⊢
                              by_cases hv0 : v0 = 0#64
                              · rw [ite_eq_left hv0] at hA ⊢
                                exact cCall_ext_g he1 (by decide) hgA hA fun _ m' hg' h' =>
                                  hEx _ m' hg' h'
                              · rw [ite_eq_right hv0] at hA ⊢
                                exact mTcStPool_g hgA hA fun _ _ _ hgB hB =>
                                  cCall_ext_g he1 (by decide) hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                                  mAdoptExpr_g he1 hgC hC
                                    (fun _ _ hgD hD => cCall_ext_g he1 (by decide) hgD hD
                                      fun _ m' hg' h' => hEx _ m' hg' h')
                                    fun _ _ hgD hD =>
                                      cCall_ext_g he1 (by decide) hgD hD fun ⟨_, ⟨⟩⟩ _ hgE hE =>
                                      cCall_ext_g he1 (by decide) hgE hE fun ⟨okS, ⟨⟩⟩ _ hgF hF =>
                                        by
                                        dsimp only at hF ⊢
                                        by_cases hokS : okS = 0#32
                                        · rw [ite_eq_left hokS] at hF ⊢
                                          exact mRd32_g hgF hF fun _ _ hgG hG =>
                                            cCall_ext_g he1 (by decide) hgG hG fun _ _ hgH hH =>
                                            cCall_ext_g he1 (by decide) hgH hH fun _ m' hg' h' =>
                                              hEx _ m' hg' h'
                                        · rw [ite_eq_right hokS] at hF ⊢
                                          exact cCall_ext_g he1 (by decide) hgF hF fun ⟨_,
                                            ⟨⟩⟩ _ hgG hG =>
                                            mAdoptExpr_g he1 hgG hG
                                              (fun _ _ hgH hH => cCall_ext_g he1 (by decide) hgH hH
                                                fun _ _ hgI hI => cCall_ext_g he1 (by decide) hgI hI
                                                  fun _ m' hg' h' => hEx _ m' hg' h')
                                              fun _ _ hgH hH => cCall_ext_g he1 (by decide) hgH hH
                                                fun ⟨_, ⟨⟩⟩ _ hgI hI => mAdoptExpr_g he1 hgI hI
                                                  (fun _ _ hgJ hJ =>
                                                    cCall_ext_g he1 (by decide) hgJ hJ
                                                    fun _ _ hgK hK =>
                                                      cCall_ext_g he1 (by decide) hgK hK
                                                    fun _ _ hgL hL =>
                                                      cCall_ext_g he1 (by decide) hgL hL
                                                    fun _ m' hg' h' => hEx _ m' hg' h')
                                                  fun _ _ hgJ hJ =>
                                                    cCall_ext_g he1 (by decide) hgJ hJ
                                                    fun _ _ hgK hK =>
                                                      cCall_ext_g he1 (by decide) hgK hK
                                                    fun _ _ hgL hL =>
                                                      cCall_ext_g he1 (by decide) hgL hL
                                                    fun _ m' hg' h' => hEx _ m' hg' h'
    · rw [ite_eq_right hn1] at h1 ⊢
      by_cases hn2 : nargs = 2#64
      · rw [ite_eq_left hn2] at h1 ⊢
        exact cCall_ext_g hext0 (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
          cCall_ext_g hext0 (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          cCall_ext_g hext0 (by decide) hg3 h3 fun ⟨ft, ⟨⟩⟩ m4 hg4 h4 => by
            dsimp only at h4 ⊢
            by_cases hft : ft ≠ 4#32
            · rw [ite_eq_left hft] at h4 ⊢; exact hQ _ m4 hg4 h4
            · rw [ite_eq_right hft] at h4 ⊢
              exact cCall_ext_g hext0 (by decide) hg4 h4 fun ⟨lvls, ⟨⟩⟩ m5 hg5 h5 => by
                dsimp only at h5 ⊢
                by_cases hlv : (lvls &&& 1#64) = 0#64
                · rw [ite_eq_left hlv] at h5 ⊢; exact hQ _ m5 hg5 h5
                · rw [ite_eq_right hlv] at h5 ⊢
                  exact cCall_ext_g hext0 (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                    cCall_ext_g hext0 (by decide) hg6 h6 fun ⟨op, ⟨⟩⟩ m7 hg7 h7 => by
                      dsimp only at h7 ⊢
                      by_cases hop : op = 0#32 ∨ op = 1#32
                      · rw [ite_eq_left hop] at h7 ⊢; exact hQ _ m7 hg7 h7
                      · rw [ite_eq_right hop] at h7 ⊢
                        refine scopedNatDepthEnter_g hext0 hg7 h7
                          (fun m' hg' hf => mTcErrCode_g hext0 hg' hf fun _ m'' hg'' h'' =>
                            hQ _ m'' hg'' h'')
                          fun hpos hdec m8 hg8 h8 => ?_
                        have hEx : ∀ res m', sfTcGuardMem tc rd maxRd (nd + 1#32) m' →
                            scopedNatDepthExit tc (fun m'' => Q1 res m'') m' →
                            scopedNatDepthExit tc (fun m'' => Q2 res m'') m' :=
                          fun _ _ hg' hx => scopedNatDepthExit_g hg' hx fun m'' hg'' h'' =>
                            hQ _ m'' hg'' h''
                        dsimp only [leanTcReduceNatBinBody] at h8 ⊢
                        by_cases hc1 : op = 2#32 ∨ op = 3#32 ∨ op = 4#32
                        · rw [ite_eq_left hc1] at h8 ⊢; exact cCall_g (hBin hpos hdec) hg8 h8 hEx
                        · rw [ite_eq_right hc1] at h8 ⊢
                          by_cases hc2 : op = 8#32
                          · rw [ite_eq_left hc2] at h8 ⊢; exact cCall_g (hPow hpos hdec) hg8 h8 hEx
                          · rw [ite_eq_right hc2] at h8 ⊢
                            by_cases hc3 : op = 7#32 ∨ op = 6#32 ∨ op = 5#32 ∨ op = 11#32 ∨
                                op = 12#32 ∨ op = 13#32 ∨ op = 15#32
                            · rw [ite_eq_left hc3] at h8 ⊢
                              exact cCall_g (hBin hpos hdec) hg8 h8 hEx
                            · rw [ite_eq_right hc3] at h8 ⊢
                              by_cases hc4 : op = 9#32 ∨ op = 10#32
                              · rw [ite_eq_left hc4] at h8 ⊢
                                exact cCall_g (hPred hpos hdec) hg8 h8 hEx
                              · rw [ite_eq_right hc4] at h8 ⊢
                                by_cases hc5 : op = 14#32
                                · rw [ite_eq_left hc5] at h8 ⊢
                                  exact cCall_g (hShl hpos hdec) hg8 h8 hEx
                                · rw [ite_eq_right hc5] at h8 ⊢; exact hEx _ m8 hg8 h8
      · rw [ite_eq_right hn2] at h1 ⊢; exact hQ _ m1 hg1 h1

end

#assert_std3 leanTcEnsureSortCoreSpec_g
#assert_std3 leanTcEnsurePiCoreSpec_g
#assert_std3 leanTcEnsureSortSpec_g
#assert_std3 leanTcIsPropSpec_g
#assert_std3 leanTcWhnfFvarSpec_g
#assert_std3 leanTcReduceProjSpec_g
#assert_std3 leanTcReduceProjCoreSpec_g
#assert_std3 leanTcWhnfCoreSpec_g
#assert_std3 leanTcWhnfSpec_g
#assert_std3 leanTcWhnfCoreCachedSpec_g
#assert_std3 leanTcReduceBinNatOpSpec_g
#assert_std3 leanTcReducePowSpec_g
#assert_std3 leanTcReduceShiftLeftSpec_g
#assert_std3 leanTcReduceBinNatPredSpec_g
#assert_std3 leanTcReduceNatSpec_g

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundWhnf
