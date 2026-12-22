/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpCore2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Fuel Guard-Lifting for `DefEq` Specs Part 1
  (`SingleFile/UnivTcStackFuelSoundDefEq1`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) guard-preserving lifting lemmas for `14` reachable `DefEq`
`lean__tc_*` CPS specs (`args`, `offset`, `is_def_eq`, `proof_irrel`, `unit_like`,
`try_unfold_proj_app`, `str_lit`, `quick_is_def_eq`, `app`, `binding`, `eta_expand_iota`,
`try_eta_exp`, `try_eta_struct`, `is_unit_like`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundDefEq1

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.EngineWpCore TypeChecker.EngineWpCore2 TypeChecker.EngineWpDefEq
open TypeChecker.EngineWpDefEq2 TypeChecker.EngineWpFullRec
open SingleFile.UnivTcStackFuelSoundBase

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundDefEq1 leaked arch imports: {arch.toList}"

private theorem mTcFindCinfo_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcFindCinfo Γ₁ tc nm k1 m)
    (hk : ∀ ci m', sfTcGuardMem tc rd maxRd nd m' → k1 ci m' → k2 ci m') :
    mTcFindCinfo Γ₂ tc nm k2 m :=
  mRd64_g hg h fun _ _ hg1 h1 => mRd64_g hg1 h1 fun env m0 hg2 h2 => by
    by_cases he : env = 0#64
    · rw [ite_eq_left he] at h2 ⊢; exact hk 0#64 m0 hg2 h2
    · rw [ite_eq_right he] at h2 ⊢
      exact mRd64_g hg2 h2 fun _ _ hg3 h3 => mRd64_g hg3 h3 fun _ _ hg4 h4 =>
        cCall_ext_g hext (by decide) hg4 h4 fun ⟨ci, ⟨⟩⟩ m' hg' h' => hk ci m' hg' h'

private theorem mTcGetCinfo_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcGetCinfo Γ₁ tc nm onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ ci m', sfTcGuardMem tc rd maxRd nd m' → onO1 ci m' → onO2 ci m') :
    mTcGetCinfo Γ₂ tc nm onE2 onO2 m :=
  mTcFindCinfo_g hext hg h fun ci m1 hg1 h1 => by
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h1 ⊢; exact mTcFail_g hext hg1 h1 hE
    · rw [ite_eq_right hci] at h1 ⊢; exact hO ci m1 hg1 h1

/-- Under `sfGuardExtOk` (`noEta`), `mTcHasEta` ALWAYS returns `false` on success! -/
private theorem mTcHasEta_false_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcHasEta Γ₁ tc nm onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onO1 false m' → onO2 false m') :
    mTcHasEta Γ₂ tc nm onE2 onO2 m :=
  mTcGetCinfo_g hext hg h hE fun _ _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨isI, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases hi : isI ≠ 0#32
      · rw [ite_eq_left hi] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨iv, ⟨⟩⟩ m3 hg3 h3 => by
          obtain ⟨P, hP, hcont⟩ := h3
          refine ⟨fun r m4 => sfTcGuardMem tc rd maxRd nd m4 ∧ r.1 = 0#32 ∧ P r m4,
            hext.2.2.2.2.2.1 iv m3 P hg3 hP, fun ⟨he, ⟨⟩⟩ m4 ⟨hg4, hzero, hp4⟩ => ?_⟩
          have h4 := hcont (he, ()) m4 hp4; dsimp only at h4 hzero ⊢
          have hdec : decide (he ≠ 0#32) = false := by rw [hzero]; decide
          rw [hdec] at h4 ⊢; exact hO m4 hg4 h4
      · rw [ite_eq_right hi] at h2 ⊢; exact hO m2 hg2 h2

private theorem mTcExprEqv_g {tc rd maxRd rt a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcExprEqv Γ₁ rt tc a b onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → onO1 eq m' → onO2 eq m') :
    mTcExprEqv Γ₂ rt tc a b onE2 onO2 m := by
  dsimp only [mTcExprEqv] at h ⊢
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢; exact hO true m hg h
  · rw [ite_eq_right hab] at h ⊢
    exact mTcStPool_g hg h fun _ _ _ hg1 h1 =>
      cCall_ext_g hext (by decide) hg1 h1 fun ⟨eqv, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases he : eqv = 2#32
        · rw [ite_eq_left he] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
        · rw [ite_eq_right he] at h2 ⊢; exact hO _ m2 hg2 h2

private theorem mTcLctxMkLambda_g {tc rd maxRd rt num fvars body : BitVec 64} {nd : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcLctxMkLambda Γ₁ rt tc num fvars body onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ lam m', sfTcGuardMem tc rd maxRd nd m' → onO1 lam m' → onO2 lam m') :
    mTcLctxMkLambda Γ₂ rt tc num fvars body onE2 onO2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨lam, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hl : lam = 0#64
    · rw [ite_eq_left hl] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨ok, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hok : ok = 0#32
        · rw [ite_eq_left hok] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
        · rw [ite_eq_right hok] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
    · rw [ite_eq_right hl] at h1 ⊢; exact hO lam m1 hg1 h1

public section

/-! ## 1. `DefEq` Core Specs (`args`, `offset`, `is_def_eq`, `proof_irrel`, `unit_like`,
`try_unfold_proj_app`, `str_lit`, `quick_is_def_eq`) -/

theorem leanTcIsDefEqArgsSpec_g {tc rd maxRd rt t0 s0 : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqArgsSpec Γ₁ (rt, tc, t0, s0, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqArgsSpec Γ₂ (rt, tc, t0, s0, ()) m Q2 X2 := by
  obtain ⟨n, hn⟩ := h; refine ⟨n, ?_⟩
  induction n generalizing t0 s0 m with
  | zero => exact hn.elim
  | succ n ih =>
    have hEx : ∀ t s m1, sfTcGuardMem tc rd maxRd nd m1 →
        cTag Γ₁ t (fun tt m2 => if tt ≠ 5#32 then
          cTag Γ₁ s (fun ts m3 => Q1 (true, decide (ts ≠ 5#32), 0#32, ()) m3) m2
          else Q1 (true, false, 0#32, ()) m2) m1 →
        cTag Γ₂ t (fun tt m2 => if tt ≠ 5#32 then
          cTag Γ₂ s (fun ts m3 => Q2 (true, decide (ts ≠ 5#32), 0#32, ()) m3) m2
          else Q2 (true, false, 0#32, ()) m2) m1 := fun _ _ _ hg1 h1 =>
      cCall_ext_g hext (by decide) hg1 h1 fun ⟨tt, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases htt : tt ≠ 5#32
        · rw [ite_eq_left htt] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ m3 hg3 h3 => hQ _ m3 hg3 h3
        · rw [ite_eq_right htt] at h2 ⊢; exact hQ _ m2 hg2 h2
    exact cCall_ext_g hext (by decide) hg hn fun ⟨tt, ⟨⟩⟩ m1 hg1 h1 => by
      dsimp only at h1 ⊢
      by_cases htt : tt = 5#32
      · rw [ite_eq_left htt] at h1 ⊢
        exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨ts, ⟨⟩⟩ m2 hg2 h2 => by
          dsimp only at h2 ⊢
          by_cases hts : ts = 5#32
          · rw [ite_eq_left hts] at h2 ⊢
            exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
              cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              cCall_g hDeq hg4 h4 fun ⟨ok, eq, _, ⟨⟩⟩ m5 hg5 h5 => by
                dsimp only at h5 ⊢; cases ok
                · simp only [↓reduceIte] at h5 ⊢; exact hQ _ m5 hg5 h5
                · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢; cases eq
                  · simp only [↓reduceIte] at h5 ⊢; exact hQ _ m5 hg5 h5
                  · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                    exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨tf, ⟨⟩⟩ _ hg6 h6 =>
                      cCall_ext_g hext (by decide) hg6 h6 fun ⟨sf, ⟨⟩⟩ m7 hg7 h7 => ih hg7 h7
          · rw [ite_eq_right hts] at h2 ⊢; exact hEx t0 s0 m2 hg2 h2
      · rw [ite_eq_right htt] at h1 ⊢; exact hEx t0 s0 m1 hg1 h1

theorem leanTcIsDefEqOffsetSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpU} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqOffsetSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqOffsetSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 := by
  have hBody : ∀ m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcOffsetBody Γ₁ rt tc t s Q1 m0 → leanTcOffsetBody Γ₂ rt tc t s Q2 m0 := fun _ hg0 h0 =>
    cCall_ext_g hext (by decide) hg0 h0 fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
      mAdoptTcOptRes_g hext hg1 h1 (fun _ m' hg' h' => hQ _ m' hg' h')
        (fun _ hg2 h2 => cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          mAdoptTcOptRes_g hext hg3 h3 (fun _ m' hg' h' => hQ _ m' hg' h')
            (fun m' hg' h' => hQ _ m' hg' h')
            fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h')
        fun _ _ hg2 h2 => cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          mAdoptTcOptRes_g hext hg3 h3
            (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' =>
              hQ _ m' hg' h')
            (fun _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h')
            fun _ _ hg4 h4 => cCall_g hCore hg4 h4 fun ⟨ok, _, _, ⟨⟩⟩ _ hg5 h5 => by
              dsimp only at h5 ⊢; cases ok
              · simp only [↓reduceIte] at h5 ⊢
                exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                  cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
              · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                  cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
  exact cCall_ext_g hext (by decide) hg h fun ⟨zt, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hzt : zt ≠ 0#32
    · rw [ite_eq_left hzt] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨zs, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hzs : zs ≠ 0#32
        · rw [ite_eq_left hzs] at h2 ⊢; exact hQ _ m2 hg2 h2
        · rw [ite_eq_right hzs] at h2 ⊢; exact hBody m2 hg2 h2
    · rw [ite_eq_right hzt] at h1 ⊢; exact hBody m1 hg1 h1

theorem leanTcIsDefEqSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 :=
  cCall_g hCore hg h fun ⟨ok, r, _, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢; cases ok
    · simp only [↓reduceIte] at h1 ⊢; exact hQ _ m1 hg1 h1
    · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢; cases r
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact hQ _ m1 hg1 h1
      · simp only [↓reduceIte] at h1 ⊢
        exact mTcStPool_g hg1 h1 fun _ _ _ hg2 h2 =>
          cCall_ext_g hext (by decide) hg2 h2 fun ⟨ins, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢
            by_cases hi : ins = 2#32
            · rw [ite_eq_left hi] at h3 ⊢
              exact mTcFail_g hext hg3 h3 fun _ m' hg' h' => hQ _ m' hg' h'
            · rw [ite_eq_right hi] at h3 ⊢; exact hQ _ m3 hg3 h3

theorem leanTcIsDefEqProofIrrelSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpU} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hIp : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_prop" t2 [i32])
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqProofIrrelSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqProofIrrelSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 :=
  cCall_g hInf hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
    mAdoptTcRes_g hext hg1 h1 (fun _ m' hg' h' => hQ _ m' hg' h') fun _ _ hg2 h2 =>
      cCall_g hIp hg2 h2 fun ⟨p, ⟨⟩⟩ _ hg3 h3 => by
        dsimp only at h3 ⊢
        by_cases hp2 : p = 2#32
        · rw [ite_eq_left hp2] at h3 ⊢
          exact mTcErrCode_g hext hg3 h3 fun _ _ hg4 h4 =>
            cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
        · rw [ite_eq_right hp2] at h3 ⊢
          by_cases hp1 : p ≠ 1#32
          · rw [ite_eq_left hp1] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun _ m' hg' h' => hQ _ m' hg' h'
          · rw [ite_eq_right hp1] at h3 ⊢
            exact cCall_g hInf hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              mAdoptTcRes_g hext hg4 h4
                (fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' =>
                  hQ _ m' hg' h')
                fun _ _ hg5 h5 => cCall_g hDeq hg5 h5 fun ⟨ok, _, _, ⟨⟩⟩ _ hg6 h6 => by
                  dsimp only at h6 ⊢; cases ok
                  · simp only [↓reduceIte] at h6 ⊢
                    exact cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                  · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                    exact cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcIsDefEqUnitLikeSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hUl : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_unit_like" t3 tExpB)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqUnitLikeSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqUnitLikeSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 :=
  cCall_g hInf hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
    mAdoptTcRes_g hext hg1 h1 (fun _ m' hg' h' => hQ _ m' hg' h') fun _ _ hg2 h2 =>
      cCall_g hW hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        mAdoptTcRes_g hext hg3 h3
          (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h')
          fun _ _ hg4 h4 => cCall_g hUl hg4 h4 fun ⟨okU, ul, _, ⟨⟩⟩ _ hg5 h5 => by
            dsimp only at h5 ⊢; cases okU
            · simp only [↓reduceIte] at h5 ⊢
              exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
            · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢; cases ul
              · simp only [↓reduceIte] at h5 ⊢
                exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                  cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
              · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                exact cCall_g hInf hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                  mAdoptTcRes_g hext hg6 h6
                    (fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h')
                    fun _ _ hg7 h7 => cCall_g hCore hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                      cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                      cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcTryUnfoldProjAppSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcTryUnfoldProjAppSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcTryUnfoldProjAppSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨ft, ⟨⟩⟩ m2 hg2 h2 => by
    dsimp only at h2 ⊢
    by_cases hft : ft ≠ 11#32
    · rw [ite_eq_left hft] at h2 ⊢; exact hQ _ m2 hg2 h2
    · rw [ite_eq_right hft] at h2 ⊢
      exact cCall_g hWc hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        mAdoptTcRes_g hext hg3 h3 (fun _ m' hg' h' => hQ _ m' hg' h') fun en m4 hg4 h4 => by
          by_cases he : en = e
          · rw [ite_eq_left he] at h4 ⊢
            exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
          · rw [ite_eq_right he] at h4 ⊢
            exact mTcStPool_g hg4 h4 fun _ _ _ hg5 h5 =>
              cCall_ext_g hext (by decide) hg5 h5 fun ⟨eqv, ⟨⟩⟩ m6 hg6 h6 => by
                dsimp only at h6 ⊢
                by_cases h2e : eqv = 2#32
                · rw [ite_eq_left h2e] at h6 ⊢
                  exact mTcFail_g hext hg6 h6 fun _ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                · rw [ite_eq_right h2e] at h6 ⊢
                  by_cases h0e : eqv = 0#32
                  · rw [ite_eq_left h0e] at h6 ⊢; exact hQ _ m6 hg6 h6
                  · rw [ite_eq_right h0e] at h6 ⊢
                    exact cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcTryStrLitExpSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpU} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcTryStrLitExpSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcTryStrLitExpSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨tt, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases htt : tt ≠ 9#32
    · rw [ite_eq_left htt] at h1 ⊢; exact hQ _ m1 hg1 h1
    · rw [ite_eq_right htt] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun ⟨lt, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases hlt : lt ≠ 1#32
          · rw [ite_eq_left hlt] at h3 ⊢; exact hQ _ m3 hg3 h3
          · rw [ite_eq_right hlt] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨iso, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢
              by_cases hiso : iso = 0#32
              · rw [ite_eq_left hiso] at h4 ⊢; exact hQ _ m4 hg4 h4
              · rw [ite_eq_right hiso] at h4 ⊢
                exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                  mAdoptExpr_g hext hg5 h5 (fun _ m' hg' h' => hQ _ m' hg' h') fun _ _ hg6 h6 =>
                    cCall_g hW hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                    mAdoptTcRes_g hext hg7 h7
                      (fun _ _ hg8 h8 => cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' =>
                        hQ _ m' hg' h')
                      fun _ _ hg8 h8 => cCall_g hCore hg8 h8 fun ⟨ok, _, _, ⟨⟩⟩ _ hg9 h9 => by
                        dsimp only at h9 ⊢; cases ok
                        · simp only [↓reduceIte] at h9 ⊢
                          exact cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                            cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
                        · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢
                          exact cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                            cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcQuickIsDefEqSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpU} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hBind : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_binding" t4 tExpB)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcQuickIsDefEqSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcQuickIsDefEqSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 := by
  dsimp only [leanTcQuickIsDefEqSpec] at h ⊢
  by_cases hts : t = s
  · rw [ite_eq_left hts] at h ⊢; exact hQ _ m hg h
  · rw [ite_eq_right hts] at h ⊢
    exact mTcStPool_g hg h fun _ _ _ hg1 h1 =>
      cCall_ext_g hext (by decide) hg1 h1 fun ⟨eqv, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases h2e : eqv = 2#32
        · rw [ite_eq_left h2e] at h2 ⊢; exact mTcFail_g hext hg2 h2 fun _ m' hg' h' =>
          hQ _ m' hg' h'
        · rw [ite_eq_right h2e] at h2 ⊢
          by_cases h0e : eqv ≠ 0#32
          · rw [ite_eq_left h0e] at h2 ⊢; exact hQ _ m2 hg2 h2
          · rw [ite_eq_right h0e] at h2 ⊢
            exact mTcStPool_g hg2 h2 fun _ _ _ hg3 h3 =>
              cCall_ext_g hext (by decide) hg3 h3 fun ⟨sc, ⟨⟩⟩ m4 hg4 h4 => by
                dsimp only at h4 ⊢
                by_cases hsc2 : sc = 2#32
                · rw [ite_eq_left hsc2] at h4 ⊢
                  exact mTcFail_g hext hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
                · rw [ite_eq_right hsc2] at h4 ⊢
                  by_cases hsc0 : sc ≠ 0#32
                  · rw [ite_eq_left hsc0] at h4 ⊢; exact hQ _ m4 hg4 h4
                  · rw [ite_eq_right hsc0] at h4 ⊢
                    exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨tk, ⟨⟩⟩ _ hg5 h5 =>
                      cCall_ext_g hext (by decide) hg5 h5 fun ⟨sk, ⟨⟩⟩ m6 hg6 h6 => by
                        dsimp only at h6 ⊢
                        by_cases htk : tk = sk
                        · rw [ite_eq_left htk] at h6 ⊢
                          by_cases h67 : tk = 6#32 ∨ tk = 7#32
                          · rw [ite_eq_left h67] at h6 ⊢
                            exact cCall_g hBind hg6 h6 fun ⟨ok, _, _, ⟨⟩⟩ m7 hg7 h7 => by
                              dsimp only at h7 ⊢; cases ok
                              · simp only [↓reduceIte] at h7 ⊢; exact hQ _ m7 hg7 h7
                              · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢
                                exact hQ _ m7 hg7 h7
                          · rw [ite_eq_right h67] at h6 ⊢
                            by_cases h3t : tk = 3#32
                            · rw [ite_eq_left h3t] at h6 ⊢
                              exact mTcStPool_g hg6 h6 fun _ _ _ hg7 h7 =>
                                cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                                cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                                cCall_ext_g hext (by decide) hg9 h9 fun ⟨r, ⟨⟩⟩ mA hgA hA => by
                                  dsimp only at hA ⊢
                                  by_cases hr : r = 2#32
                                  · rw [ite_eq_left hr] at hA ⊢
                                    exact mTcFail_g hext hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
                                  · rw [ite_eq_right hr] at hA ⊢; exact hQ _ mA hgA hA
                            · rw [ite_eq_right h3t] at h6 ⊢
                              by_cases h10 : tk = 10#32
                              · rw [ite_eq_left h10] at h6 ⊢
                                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                                  cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                                  cCall_g hDeq hg8 h8 fun ⟨ok, _, _, ⟨⟩⟩ m9 hg9 h9 => by
                                    dsimp only at h9 ⊢; cases ok
                                    · simp only [↓reduceIte] at h9 ⊢; exact hQ _ m9 hg9 h9
                                    · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢
                                      exact hQ _ m9 hg9 h9
                              · rw [ite_eq_right h10] at h6 ⊢
                                by_cases h9t : tk = 9#32
                                · rw [ite_eq_left h9t] at h6 ⊢
                                  exact mTcStPool_g hg6 h6 fun _ _ _ hg7 h7 =>
                                    cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                                    cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                                    cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ mA hgA hA =>
                                      hQ _ mA hgA hA
                                · rw [ite_eq_right h9t] at h6 ⊢; exact hQ _ m6 hg6 h6
                        · rw [ite_eq_right htk] at h6 ⊢; exact hQ _ m6 hg6 h6

/-! ## 2. `DefEq` Extended Specs (`app`, `binding`, `eta_expand_iota`, `try_eta_exp`,
`try_eta_struct`, `is_unit_like`, `lazy_delta_*`, `is_def_eq_core`) -/

theorem leanTcIsDefEqAppSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqAppSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqAppSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 := by
  have hLoop : ∀ tData tSz sData {f1 f2 : Tup Val tExpB → Mem 64 → Prop},
      (∀ r m', sfTcGuardMem tc rd maxRd nd m' → f1 r m' → f2 r m') →
      ∀ n i m0, sfTcGuardMem tc rd maxRd nd m0 →
        leanTcDefEqAppLoop Γ₁ rt tc tData tSz sData f1 n i m0 →
        leanTcDefEqAppLoop Γ₂ rt tc tData tSz sData f2 n i m0 := by
    intro tData tSz sData f1 f2 hf n; induction n with
    | zero => intro _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro i m0 hg0 h0; dsimp only [leanTcDefEqAppLoop] at h0 ⊢
      by_cases hi : i.ult tSz = true
      · rw [ite_eq_left hi] at h0 ⊢
        exact mRd64_g hg0 h0 fun _ _ hg1 h1 => mRd64_g hg1 h1 fun _ _ hg2 h2 =>
          cCall_g hDeq hg2 h2 fun ⟨ok, eq, _, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢; cases ok
            · simp only [↓reduceIte] at h3 ⊢; exact hf _ m3 hg3 h3
            · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢; cases eq
              · simp only [↓reduceIte] at h3 ⊢; exact hf _ m3 hg3 h3
              · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢; exact ih (i + 1#64) m3 hg3 h3
      · rw [ite_eq_right hi] at h0 ⊢; exact hf _ m0 hg0 h0
  exact cCall_ext_g hext (by decide) hg h fun ⟨tt, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases htt : tt ≠ 5#32
    · rw [ite_eq_left htt] at h1 ⊢; exact hQ _ m1 hg1 h1
    · rw [ite_eq_right htt] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨ts, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hts : ts ≠ 5#32
        · rw [ite_eq_left hts] at h2 ⊢; exact hQ _ m2 hg2 h2
        · rw [ite_eq_right hts] at h2 ⊢
          refine collectAppArgsSpec_g hext hg2 h2 fun tData tSz tFn m3 hg3 h3 => ?_
          have hFB : ∀ sData res m', sfTcGuardMem tc rd maxRd nd m' →
              cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, sData, ())
                (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q1 res m'')) m' →
              cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, sData, ())
                (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, tData, ()) (fun m'' => Q2 res m'')) m' :=
            fun _ _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ _ hg4 h4 =>
              cCall_ext_g hext (by decide) hg4 h4 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
          by_cases htf : tFn = 0#64
          · rw [ite_eq_left htf] at h3 ⊢
            exact mTcFail_g hext hg3 h3 fun _ m' hg' h' => hFB 0#64 _ m' hg' h'
          · rw [ite_eq_right htf] at h3 ⊢
            exact collectAppArgsSpec_g hext hg3 h3 fun sData sSz sFn m4 hg4 h4 => by
              by_cases hsf : sFn = 0#64
              · rw [ite_eq_left hsf] at h4 ⊢
                exact mTcFail_g hext hg4 h4 fun _ m' hg' h' => hFB sData _ m' hg' h'
              · rw [ite_eq_right hsf] at h4 ⊢
                exact cCall_g hDeq hg4 h4 fun ⟨okF, feq, _, ⟨⟩⟩ m5 hg5 h5 => by
                  dsimp only at h5 ⊢; cases okF
                  · simp only [↓reduceIte] at h5 ⊢; exact hFB sData _ m5 hg5 h5
                  · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢; cases feq
                    · simp only [↓reduceIte] at h5 ⊢; exact hFB sData _ m5 hg5 h5
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                      by_cases hsz : tSz ≠ sSz
                      · rw [ite_eq_left hsz] at h5 ⊢; exact hFB sData _ m5 hg5 h5
                      · rw [ite_eq_right hsz] at h5 ⊢
                        obtain ⟨n, hn⟩ := h5
                        exact ⟨n, hLoop tData tSz sData (hFB sData) n 0#64 m5 hg5 hn⟩

theorem leanTcIsDefEqBindingSpec_g {tc rd maxRd rt t0 s0 : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqBindingSpec Γ₁ (rt, tc, t0, s0, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqBindingSpec Γ₂ (rt, tc, t0, s0, ()) m Q2 X2 := by
  have hClean : ∀ sh sn d s res m', sfTcGuardMem tc rd maxRd nd m' →
      leanTcBindClean Γ₁ rt tc sh sn d s Q1 res m' →
      leanTcBindClean Γ₂ rt tc sh sn d s Q2 res m' := fun _ _ _ _ _ _ hg' hc =>
    cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
      mScopedLctxExit_g hext hg1 h1 fun m'' hg'' h'' => hQ _ m'' hg'' h''
  have hFinish : ∀ sh sn d s t s' m', sfTcGuardMem tc rd maxRd nd m' →
      leanTcBindFinish Γ₁ rt tc sh sn d s t s' Q1 m' →
      leanTcBindFinish Γ₂ rt tc sh sn d s t s' Q2 m' := fun sh sn d sz _ _ _ hg' hf =>
    cCall_ext_g hext (by decide) hg' hf fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
      mAdoptExpr_g hext hg1 h1 (fun _ m'' hg'' h'' => hClean sh sn d sz _ m'' hg'' h'')
        fun _ _ hg2 h2 => cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          mAdoptExpr_g hext hg3 h3
            (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m'' hg'' h'' =>
              hClean sh sn d sz _ m'' hg'' h'')
            fun _ _ hg4 h4 => cCall_g hDeq hg4 h4 fun _ _ hg5 h5 =>
              cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
              cCall_ext_g hext (by decide) hg6 h6 fun _ m'' hg'' h'' =>
                hClean sh sn d sz _ m'' hg'' h''
  have hLoop : ∀ st sh sn k n d sz cap t s first m0, sfTcGuardMem tc rd maxRd nd m0 →
      sfVecDisjGuard tc d sz cap →
      leanTcDefEqBindLoop Γ₁ rt tc st sh sn k Q1 n d sz cap t s first m0 →
      leanTcDefEqBindLoop Γ₂ rt tc st sh sn k Q2 n d sz cap t s first m0 := by
    intro st sh sn k n; induction n with
    | zero => intro _ _ _ _ _ _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro d sz cap t s first m0 hg0 hv0 h0
      have hBody : ∀ m1, sfTcGuardMem tc rd maxRd nd m1 →
          leanTcBindBody Γ₁ rt tc st sh sn d sz cap t s
            (fun d' s' c' tb sb =>
              leanTcDefEqBindLoop Γ₁ rt tc st sh sn k Q1 n d' s' c' tb sb false)
            Q1 m1 →
          leanTcBindBody Γ₂ rt tc st sh sn d sz cap t s
            (fun d' s' c' tb sb =>
              leanTcDefEqBindLoop Γ₂ rt tc st sh sn k Q2 n d' s' c' tb sb false)
            Q2 m1 := fun _ hg1 hb =>
        cCall_ext_g hext (by decide) hg1 hb fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun ⟨sd, ⟨⟩⟩ _ hg3 h3 =>
        mTcExprEqv_g hext hg3 h3
          (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' =>
            hClean sh sn d sz _ m' hg' h')
          fun sameD m4 hg4 h4 => by
            have hAfterDom : ∀ vst hasVst m5, sfTcGuardMem tc rd maxRd nd m5 →
                cGet Γ₁ t 2#32 (fun tb => cGet Γ₁ s 2#32 (fun sb =>
                  let pushNext (d' s' c' vst' : BitVec 64) (m3 : Mem 64) : Prop :=
                    cDec Γ₁ rt vst'
                      (leanTcDefEqBindLoop Γ₁ rt tc st sh sn k Q1 n d' s' c' tb sb false) m3
                  let doLoose (m3 : Mem 64) : Prop :=
                    let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
                      cGet Γ₁ s 0#32 (fun sNm => cCall1 Γ₁ "lk_expr_binder_info" t1 i32 (s, ())
                        (fun sBi => cCall1 Γ₁ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64,
                          i32] i64
                          (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                            mAdoptExpr Γ₁ tc fvRaw (fun ec => cDec Γ₁ rt vstF
                              (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                              (fun fv => mObjVecPushExpr Γ₁ rt d sz cap fv (fun d' s' c' okP m5 =>
                                if okP = 0#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt vstF
                                  (leanTcBindClean Γ₁ rt tc sh sn d' s' Q1 (false, false, ec,
                                    ()))) m5
                                else pushNext d' s' c' vstF m5))))) m4
                    if hasVst = true then mkFresh vst m3
                    else cCall1 Γ₁ "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, d, ()) (fun rawV =>
                      mAdoptExpr Γ₁ tc rawV (fun ec => cDec Γ₁ rt vst
                        (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                        (fun vNew => cDec Γ₁ rt vst (mkFresh vNew))) m3
                  cCall1 Γ₁ "lk_expr_has_loose_bvars" t1 i32 (tb, ()) (fun htb m3 =>
                    if htb ≠ 0#32 then doLoose m3
                    else cCall1 Γ₁ "lk_expr_has_loose_bvars" t1 i32 (sb, ()) (fun hsb m4 =>
                      if hsb ≠ 0#32 then doLoose m4
                      else cCall1 Γ₁ "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
                        mAdoptExpr Γ₁ tc dcRaw (fun ec => cDec Γ₁ rt vst
                          (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                          (fun dc => mObjVecPushExpr Γ₁ rt d sz cap dc (fun d' s' c' okP m5 =>
                            if okP = 0#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt vst
                              (leanTcBindClean Γ₁ rt tc sh sn d' s' Q1 (false, false, ec, ()))) m5
                            else pushNext d' s' c' vst m5))) m4) m3))) m5 →
                cGet Γ₂ t 2#32 (fun tb => cGet Γ₂ s 2#32 (fun sb =>
                  let pushNext (d' s' c' vst' : BitVec 64) (m3 : Mem 64) : Prop :=
                    cDec Γ₂ rt vst'
                      (leanTcDefEqBindLoop Γ₂ rt tc st sh sn k Q2 n d' s' c' tb sb false) m3
                  let doLoose (m3 : Mem 64) : Prop :=
                    let mkFresh (vstF : BitVec 64) (m4 : Mem 64) : Prop :=
                      cGet Γ₂ s 0#32 (fun sNm => cCall1 Γ₂ "lk_expr_binder_info" t1 i32 (s, ())
                        (fun sBi => cCall1 Γ₂ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64,
                          i32] i64
                          (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                            mAdoptExpr Γ₂ tc fvRaw (fun ec => cDec Γ₂ rt vstF
                              (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                              (fun fv => mObjVecPushExpr Γ₂ rt d sz cap fv (fun d' s' c' okP m5 =>
                                if okP = 0#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt vstF
                                  (leanTcBindClean Γ₂ rt tc sh sn d' s' Q2 (false, false, ec,
                                    ()))) m5
                                else pushNext d' s' c' vstF m5))))) m4
                    if hasVst = true then mkFresh vst m3
                    else cCall1 Γ₂ "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, d, ()) (fun rawV =>
                      mAdoptExpr Γ₂ tc rawV (fun ec => cDec Γ₂ rt vst
                        (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                        (fun vNew => cDec Γ₂ rt vst (mkFresh vNew))) m3
                  cCall1 Γ₂ "lk_expr_has_loose_bvars" t1 i32 (tb, ()) (fun htb m3 =>
                    if htb ≠ 0#32 then doLoose m3
                    else cCall1 Γ₂ "lk_expr_has_loose_bvars" t1 i32 (sb, ()) (fun hsb m4 =>
                      if hsb ≠ 0#32 then doLoose m4
                      else cCall1 Γ₂ "lk_tc_mk_dont_care" t1 i64 (rt, ()) (fun dcRaw =>
                        mAdoptExpr Γ₂ tc dcRaw (fun ec => cDec Γ₂ rt vst
                          (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                          (fun dc => mObjVecPushExpr Γ₂ rt d sz cap dc (fun d' s' c' okP m5 =>
                            if okP = 0#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt vst
                              (leanTcBindClean Γ₂ rt tc sh sn d' s' Q2 (false, false, ec, ()))) m5
                            else pushNext d' s' c' vst m5))) m4) m3))) m5 :=
              fun vst hasVst _ hg5 ha =>
                cCall_ext_g hext (by decide) hg5 ha fun ⟨tb, ⟨⟩⟩ _ hg6 h6 =>
                cCall_ext_g hext (by decide) hg6 h6 fun ⟨sb, ⟨⟩⟩ _ hg7 h7 => by
                  have hMkF : ∀ vstF m8, sfTcGuardMem tc rd maxRd nd m8 →
                      cGet Γ₁ s 0#32 (fun sNm => cCall1 Γ₁ "lk_expr_binder_info" t1 i32 (s, ())
                        (fun sBi => cCall1 Γ₁ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64,
                          i32] i64
                          (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                            mAdoptExpr Γ₁ tc fvRaw (fun ec => cDec Γ₁ rt vstF
                              (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                              (fun fv => mObjVecPushExpr Γ₁ rt d sz cap fv (fun d' s' c' okP m5 =>
                                if okP = 0#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt vstF
                                  (leanTcBindClean Γ₁ rt tc sh sn d' s' Q1 (false, false, ec,
                                    ()))) m5
                                else cDec Γ₁ rt vstF (leanTcDefEqBindLoop Γ₁ rt tc st sh sn k Q1 n
                                  d' s' c' tb sb false) m5))))) m8 →
                      cGet Γ₂ s 0#32 (fun sNm => cCall1 Γ₂ "lk_expr_binder_info" t1 i32 (s, ())
                        (fun sBi => cCall1 Γ₂ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64,
                          i32] i64
                          (rt, tc + 8#64, st + 24#64, sNm, vstF, sBi, ()) (fun fvRaw =>
                            mAdoptExpr Γ₂ tc fvRaw (fun ec => cDec Γ₂ rt vstF
                              (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                              (fun fv => mObjVecPushExpr Γ₂ rt d sz cap fv (fun d' s' c' okP m5 =>
                                if okP = 0#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt vstF
                                  (leanTcBindClean Γ₂ rt tc sh sn d' s' Q2 (false, false, ec,
                                    ()))) m5
                                else cDec Γ₂ rt vstF (leanTcDefEqBindLoop Γ₂ rt tc st sh sn k Q2 n
                                  d' s' c' tb sb false) m5))))) m8 := fun _ _ hg8 hm =>
                    cCall_ext_g hext (by decide) hg8 hm fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                    cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                    cCall_ext_g hext (by decide) hgA hA fun ⟨_, ⟨⟩⟩ _ hgB hB =>
                    mAdoptExpr_g hext hgB hB
                      (fun _ _ hgC hC => cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                        hClean sh sn d sz _ m' hg' h')
                      fun _ _ hgC hC =>
                        mObjVecPushExpr_g hext hgC hv0 hC fun d' s' c' okP mD hgD hv' hD => by
                        by_cases hok : okP = 0#32
                        · rw [ite_eq_left hok] at hD ⊢
                          exact mTcFail_g hext hgD hD fun _ _ hgE hE =>
                            cCall_ext_g hext (by decide) hgE hE fun _ m' hg' h' =>
                              hClean sh sn d' s' _ m' hg' h'
                        · rw [ite_eq_right hok] at hD ⊢
                          exact cCall_ext_g hext (by decide) hgD hD fun _ mE hgE hE =>
                            ih d' s' c' tb sb false mE hgE hv' hE
                  have hDoL : ∀ m8, sfTcGuardMem tc rd maxRd nd m8 →
                      (if hasVst = true then cGet Γ₁ s 0#32 (fun sNm =>
                        cCall1 Γ₁ "lk_expr_binder_info"
                          t1 i32 (s, ()) (fun sBi => cCall1 Γ₁ "lk_lctx_mk_cdecl_fresh"
                          [i64, i64, i64, i64, i64, i32] i64 (rt, tc + 8#64, st + 24#64, sNm, vst,
                            sBi, ())
                          (fun fvRaw => mAdoptExpr Γ₁ tc fvRaw (fun ec => cDec Γ₁ rt vst
                            (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                            (fun fv => mObjVecPushExpr Γ₁ rt d sz cap fv (fun d' s' c' okP m5 =>
                              if okP = 0#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt vst
                                (leanTcBindClean Γ₁ rt tc sh sn d' s' Q1 (false, false, ec, ()))) m5
                              else cDec Γ₁ rt vst (leanTcDefEqBindLoop Γ₁ rt tc st sh sn k Q1 n
                                d' s' c' tb sb false) m5))))) m8
                        else cCall1 Γ₁ "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, d,
                          ()) (fun rawV =>
                          mAdoptExpr Γ₁ tc rawV (fun ec => cDec Γ₁ rt vst
                            (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                            (fun vNew => cDec Γ₁ rt vst (cGet Γ₁ s 0#32 (fun sNm =>
                              cCall1 Γ₁ "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
                              cCall1 Γ₁ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
                                (rt, tc + 8#64, st + 24#64, sNm, vNew, sBi, ()) (fun fvRaw =>
                                  mAdoptExpr Γ₁ tc fvRaw (fun ec => cDec Γ₁ rt vNew
                                    (leanTcBindClean Γ₁ rt tc sh sn d sz Q1 (false, false, ec, ())))
                                    (fun fv =>
                                      mObjVecPushExpr Γ₁ rt d sz cap fv (fun d' s' c' okP m5 =>
                                      if okP = 0#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt vNew
                                        (leanTcBindClean Γ₁ rt tc sh sn d' s' Q1 (false, false, ec,
                                          ()))) m5
                                      else cDec Γ₁ rt vNew
                                        (leanTcDefEqBindLoop Γ₁ rt tc st sh sn k Q1 n
                                        d' s' c' tb sb false) m5)))))))) m8) →
                      (if hasVst = true then cGet Γ₂ s 0#32 (fun sNm =>
                        cCall1 Γ₂ "lk_expr_binder_info"
                          t1 i32 (s, ()) (fun sBi => cCall1 Γ₂ "lk_lctx_mk_cdecl_fresh"
                          [i64, i64, i64, i64, i64, i32] i64 (rt, tc + 8#64, st + 24#64, sNm, vst,
                            sBi, ())
                          (fun fvRaw => mAdoptExpr Γ₂ tc fvRaw (fun ec => cDec Γ₂ rt vst
                            (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                            (fun fv => mObjVecPushExpr Γ₂ rt d sz cap fv (fun d' s' c' okP m5 =>
                              if okP = 0#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt vst
                                (leanTcBindClean Γ₂ rt tc sh sn d' s' Q2 (false, false, ec, ()))) m5
                              else cDec Γ₂ rt vst (leanTcDefEqBindLoop Γ₂ rt tc st sh sn k Q2 n
                                d' s' c' tb sb false) m5))))) m8
                        else cCall1 Γ₂ "lk_expr_instantiate_rev" t4 i64 (rt, sd, sz, d,
                          ()) (fun rawV =>
                          mAdoptExpr Γ₂ tc rawV (fun ec => cDec Γ₂ rt vst
                            (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                            (fun vNew => cDec Γ₂ rt vst (cGet Γ₂ s 0#32 (fun sNm =>
                              cCall1 Γ₂ "lk_expr_binder_info" t1 i32 (s, ()) (fun sBi =>
                              cCall1 Γ₂ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] i64
                                (rt, tc + 8#64, st + 24#64, sNm, vNew, sBi, ()) (fun fvRaw =>
                                  mAdoptExpr Γ₂ tc fvRaw (fun ec => cDec Γ₂ rt vNew
                                    (leanTcBindClean Γ₂ rt tc sh sn d sz Q2 (false, false, ec, ())))
                                    (fun fv =>
                                      mObjVecPushExpr Γ₂ rt d sz cap fv (fun d' s' c' okP m5 =>
                                      if okP = 0#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt vNew
                                        (leanTcBindClean Γ₂ rt tc sh sn d' s' Q2 (false, false, ec,
                                          ()))) m5
                                      else cDec Γ₂ rt vNew
                                        (leanTcDefEqBindLoop Γ₂ rt tc st sh sn k Q2 n
                                        d' s' c' tb sb false) m5)))))))) m8) := fun m8 hg8 hl => by
                    cases hasVst
                    · simp only [Bool.false_eq_true, ↓reduceIte] at hl ⊢
                      exact cCall_ext_g hext (by decide) hg8 hl fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                        mAdoptExpr_g hext hg9 h9
                          (fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' =>
                            hClean sh sn d sz _ m' hg' h')
                          fun vNew _ hgA hA =>
                            cCall_ext_g hext (by decide) hgA hA fun _ mB hgB hB =>
                            hMkF vNew mB hgB hB
                    · simp only [↓reduceIte] at hl ⊢; exact hMkF vst m8 hg8 hl
                  exact cCall_ext_g hext (by decide) hg7 h7 fun ⟨htb, ⟨⟩⟩ m8 hg8 h8 => by
                    dsimp only at h8 ⊢
                    by_cases htb0 : htb ≠ 0#32
                    · rw [ite_eq_left htb0] at h8 ⊢; exact hDoL m8 hg8 h8
                    · rw [ite_eq_right htb0] at h8 ⊢
                      exact cCall_ext_g hext (by decide) hg8 h8 fun ⟨hsb, ⟨⟩⟩ m9 hg9 h9 => by
                        dsimp only at h9 ⊢
                        by_cases hsb0 : hsb ≠ 0#32
                        · rw [ite_eq_left hsb0] at h9 ⊢; exact hDoL m9 hg9 h9
                        · rw [ite_eq_right hsb0] at h9 ⊢
                          exact cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                            mAdoptExpr_g hext hgA hA
                              (fun _ _ hgB hB => cCall_ext_g hext (by decide) hgB hB
                                fun _ m' hg' h' => hClean sh sn d sz _ m' hg' h')
                              fun _ _ hgB hB => mObjVecPushExpr_g hext hgB hv0 hB
                                fun d' s' c' okP mC hgC hv' hC => by
                                  by_cases hok : okP = 0#32
                                  · rw [ite_eq_left hok] at hC ⊢
                                    exact mTcFail_g hext hgC hC fun _ _ hgD hD =>
                                      cCall_ext_g hext (by decide) hgD hD fun _ m' hg' h' =>
                                        hClean sh sn d' s' _ m' hg' h'
                                  · rw [ite_eq_right hok] at hC ⊢
                                    exact cCall_ext_g hext (by decide) hgC hC fun _ mD hgD hD =>
                                      ih d' s' c' tb sb false mD hgD hv' hD
            cases sameD
            · simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
              exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                mAdoptExpr_g hext hg5 h5
                  (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' =>
                    hClean sh sn d sz _ m' hg' h')
                  fun vst _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                    mAdoptExpr_g hext hg8 h8
                      (fun _ _ hg9 h9 => cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                        hClean sh sn d sz _ m' hg' h')
                      fun _ _ hg9 h9 => cCall_g hDeq hg9 h9 fun ⟨ok, eq, _, ⟨⟩⟩ _ hgA hA => by
                        dsimp only at hA ⊢; cases ok
                        · simp only [↓reduceIte] at hA ⊢
                          exact cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                            cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' =>
                              hClean sh sn d sz _ m' hg' h'
                        · simp only [Bool.true_eq_false, ↓reduceIte] at hA ⊢; cases eq
                          · simp only [↓reduceIte] at hA ⊢
                            exact cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                              cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' =>
                                hClean sh sn d sz _ m' hg' h'
                          · simp only [Bool.true_eq_false, ↓reduceIte] at hA ⊢
                            exact cCall_ext_g hext (by decide) hgA hA fun _ mB hgB hB =>
                              hAfterDom vst true mB hgB hB
            · simp only [↓reduceIte] at h4 ⊢; exact hAfterDom 1#64 false m4 hg4 h4
      dsimp only [leanTcDefEqBindLoop] at h0 ⊢; cases first
      · simp only [Bool.false_eq_true, ↓reduceIte] at h0 ⊢
        exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tt, ⟨⟩⟩ m1 hg1 h1 => by
          dsimp only at h1 ⊢
          by_cases htt : tt = k
          · rw [ite_eq_left htt] at h1 ⊢
            exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨ts, ⟨⟩⟩ m2 hg2 h2 => by
              dsimp only at h2 ⊢
              by_cases hts : ts = k
              · rw [ite_eq_left hts] at h2 ⊢; exact hBody m2 hg2 h2
              · rw [ite_eq_right hts] at h2 ⊢; exact hFinish sh sn d sz t s m2 hg2 h2
          · rw [ite_eq_right htt] at h1 ⊢; exact hFinish sh sn d sz t s m1 hg1 h1
      · simp only [↓reduceIte] at h0 ⊢; exact hBody m0 hg0 h0
  exact mRd64_g hg h fun st _ hg1 h1 => mScopedLctxEnter_g hext hg1 h1 fun sh sn _ hg2 h2 =>
    cCall_ext_g hext (by decide) hg2 h2 fun ⟨k, ⟨⟩⟩ m3 hg3 ⟨n, hn⟩ =>
      ⟨n, hLoop st sh sn k n 0#64 0#64 0#64 t0 s0 true m3 hg3 (sfVecDisjGuard_empty tc) hn⟩

theorem leanTcEtaExpandIotaReduceRecSpec_g {tc rd maxRd rt s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hIrr : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_inductive_reduce_rec" t2ii t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcEtaExpandIotaReduceRecSpec Γ₁ (rt, tc, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcEtaExpandIotaReduceRecSpec Γ₂ (rt, tc, s, ()) m Q2 X2 := by
  have hClean : ∀ sh sn sData ty0 sType fd fs res m', sfTcGuardMem tc rd maxRd nd m' →
      leanTcEtaRecClean Γ₁ rt tc sh sn sData ty0 sType fd fs Q1 res m' →
      leanTcEtaRecClean Γ₂ rt tc sh sn sData ty0 sType fd fs Q2 res m' :=
    fun _ _ _ _ _ _ _ _ _ hg' hc =>
      cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
      mScopedLctxExit_g hext hg1 h1 fun _ hg2 h2 =>
      cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
      cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
      cCall_ext_g hext (by decide) hg4 h4 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
  have hLoop : ∀ st sh sn sData ty0 nExps n sType fd fs fc i m0, sfTcGuardMem tc rd maxRd nd m0 →
      sfVecDisjGuard tc fd fs fc →
      leanTcEtaRecLoop Γ₁ rt tc st s sh sn sData ty0 nExps Q1 n sType fd fs fc i m0 →
      leanTcEtaRecLoop Γ₂ rt tc st s sh sn sData ty0 nExps Q2 n sType fd fs fc i m0 := by
    intro st sh sn sData ty0 nExps n; induction n with
    | zero => intro _ _ _ _ _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro sType fd fs fc i m0 hg0 hv0 h0
      dsimp only [leanTcEtaRecLoop] at h0 ⊢
      by_cases hi : i.ult nExps = true
      · rw [ite_eq_left hi] at h0 ⊢
        exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ m1 hg1 h1 => by
          dsimp only at h1 ⊢
          by_cases ht7 : tag ≠ 7#32
          · rw [ite_eq_left ht7] at h1 ⊢; exact hClean sh sn sData ty0 sType fd fs _ m1 hg1 h1
          · rw [ite_eq_right ht7] at h1 ⊢
            exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
              cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
              cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
              mAdoptExpr_g hext hg5 h5
                (fun _ m' hg' h' => hClean sh sn sData ty0 sType fd fs _ m' hg' h')
                fun _ _ hg6 h6 => mObjVecPushExpr_g hext hg6 hv0 h6
                  fun fd' fs' fc' okP m7 hg7 hv' h7 => by
                    by_cases hok : okP = 0#32
                    · rw [ite_eq_left hok] at h7 ⊢
                      exact mTcFail_g hext hg7 h7 fun _ m' hg' h' =>
                        hClean sh sn sData ty0 sType fd' fs' _ m' hg' h'
                    · rw [ite_eq_right hok] at h7 ⊢
                      exact cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                        mRd64_g hg8 h8 fun _ _ hg9 h9 =>
                        cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                        mAdoptExpr_g hext hgA hA
                          (fun _ m' hg' h' => hClean sh sn sData ty0 sType fd' fs' _ m' hg' h')
                          fun _ _ hgB hB => cCall_g hW hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                            mAdoptTcRes_g hext hgC hC
                              (fun _ _ hgD hD => cCall_ext_g hext (by decide) hgD hD
                                fun _ m' hg' h' => hClean sh sn sData ty0 sType fd' fs' _ m' hg' h')
                              fun nxt _ hgD hD => cCall_ext_g hext (by decide) hgD hD
                                fun _ _ hgE hE => cCall_ext_g hext (by decide) hgE hE
                                fun _ mF hgF hF => ih nxt fd' fs' fc' (i + 1#64) mF hgF hv' hF
      · rw [ite_eq_right hi] at h0 ⊢
        exact cCall_ext_g hext (by decide) hg0 h0 fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
          mAdoptExpr_g hext hg2 h2
            (fun _ m' hg' h' => hClean sh sn sData ty0 sType fd fs _ m' hg' h')
            fun _ _ hg3 h3 => cCall_g hIrr hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              mAdoptTcOptRes_g hext hg4 h4
                (fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' =>
                  hClean sh sn sData ty0 sType fd fs _ m' hg' h')
                (fun _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' =>
                  hClean sh sn sData ty0 sType fd fs _ m' hg' h')
                fun _ _ hg5 h5 => mTcLctxMkLambda_g hext hg5 h5
                  (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                      hClean sh sn sData ty0 sType fd fs _ m' hg' h')
                  fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                      hClean sh sn sData ty0 sType fd fs _ m' hg' h'
  have hBody : ∀ st sData sSz majIdx m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcEtaRecBody Γ₁ rt tc st s sData sSz majIdx Q1 m0 →
      leanTcEtaRecBody Γ₂ rt tc st s sData sSz majIdx Q2 m0 := fun st sData sSz majIdx _ hg0 h0 =>
        by
    have hFS : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
        cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m'' => Q1 res m'') m' →
        cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m'' => Q2 res m'') m' :=
      fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
    exact cCall_g hInf hg0 h0 fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
      mAdoptTcRes_g hext hg1 h1 (fun _ m' hg' h' => hFS _ m' hg' h') fun ty0 _ hg2 h2 =>
        cCall_g hW hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        mAdoptTcRes_g hext hg3 h3
          (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hFS _ m' hg' h')
          fun sType0 _ hg4 h4 => mScopedLctxEnter_g hext hg4 h4 fun sh sn m5 hg5 ⟨n, hn⟩ =>
            ⟨n, hLoop st sh sn sData ty0 ((majIdx - sSz) + 1#64) n sType0 0#64 0#64 0#64 0#64
              m5 hg5 (sfVecDisjGuard_empty tc) hn⟩
  exact mRd64_g hg h fun st _ hg1 h1 =>
    collectAppArgsSpec_g hext hg1 h1 fun sData sSz sFn m2 hg2 h2 => by
      have hFS : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
          cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m'' => Q1 res m'') m' →
          cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, sData, ()) (fun m'' => Q2 res m'') m' :=
        fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ m'' hg'' h'' =>
          hQ _ m'' hg'' h''
      by_cases hsf : sFn = 0#64
      · rw [ite_eq_left hsf] at h2 ⊢; exact mTcFail_g hext hg2 h2 fun _ m' hg' h' => hFS _ m' hg' h'
      · rw [ite_eq_right hsf] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨ft, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases hft : ft ≠ 4#32
          · rw [ite_eq_left hft] at h3 ⊢; exact hFS _ m3 hg3 h3
          · rw [ite_eq_right hft] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              mTcFindCinfo_g hext hg4 h4 fun ci m5 hg5 h5 => by
                by_cases hci : ci = 0#64
                · rw [ite_eq_left hci] at h5 ⊢
                  exact mTcFail_g hext hg5 h5 fun _ m' hg' h' => hFS _ m' hg' h'
                · rw [ite_eq_right hci] at h5 ⊢
                  exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨isRec, ⟨⟩⟩ m6 hg6 h6 => by
                    dsimp only at h6 ⊢
                    by_cases hir : isRec = 0#32
                    · rw [ite_eq_left hir] at h6 ⊢; exact hFS _ m6 hg6 h6
                    · rw [ite_eq_right hir] at h6 ⊢
                      exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun ⟨majIdx, ⟨⟩⟩ m8 hg8 h8 => by
                          dsimp only at h8 ⊢
                          by_cases hm : majIdx.ult sSz = true ∨ majIdx = 0xFFFFFFFFFFFFFFFF#64
                          · rw [ite_eq_left hm] at h8 ⊢; exact hFS _ m8 hg8 h8
                          · rw [ite_eq_right hm] at h8 ⊢
                            exact cCall_ext_g hext (by decide) hg8 h8 fun ⟨isK, ⟨⟩⟩ m9 hg9 h9 => by
                              dsimp only at h9 ⊢
                              by_cases hk : isK ≠ 0#32
                              · rw [ite_eq_left hk] at h9 ⊢
                                exact hBody st sData sSz majIdx m9 hg9 h9
                              · rw [ite_eq_right hk] at h9 ⊢
                                exact cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                                  mTcHasEta_false_g hext hgA hA
                                    (fun _ m' hg' h' => hFS _ m' hg' h')
                                    fun mB hgB hB => by
                                      simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
                                      exact hFS _ mB hgB hB

theorem leanTcTryEtaExpansionCoreSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hEtaR : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_eta_expand_iota_reduce_recursor" t3
      tExpOE)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq" t4 tExpB)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcTryEtaExpansionCoreSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcTryEtaExpansionCoreSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 := by
  have hFb : ∀ m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcTryEtaExpFallback Γ₁ rt tc t s Q1 m0 →
      leanTcTryEtaExpFallback Γ₂ rt tc t s Q2 m0 := fun _ hg0 h0 =>
    cCall_g hEtaR hg0 h0 fun ⟨ok, hv, _, _, ⟨⟩⟩ m1 hg1 h1 => by
      dsimp only at h1 ⊢; cases ok
      · simp only [↓reduceIte] at h1 ⊢; exact hQ _ m1 hg1 h1
      · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢; cases hv
        · simp only [Bool.false_eq_true, ↓reduceIte] at h1 ⊢; exact hQ _ m1 hg1 h1
        · simp only [↓reduceIte] at h1 ⊢
          exact cCall_g hDeq hg1 h1 fun _ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'
  exact cCall_ext_g hext (by decide) hg h fun ⟨tt, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases htt : tt = 6#32
    · rw [ite_eq_left htt] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨ts, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hts : ts = 6#32
        · rw [ite_eq_left hts] at h2 ⊢; exact hFb m2 hg2 h2
        · rw [ite_eq_right hts] at h2 ⊢
          exact cCall_g hInf hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
            mAdoptTcRes_g hext hg3 h3 (fun _ m' hg' h' => hQ _ m' hg' h') fun _ _ hg4 h4 =>
              cCall_g hW hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
              mAdoptTcRes_g hext hg5 h5
                (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' =>
                  hQ _ m' hg' h')
                fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun ⟨stT, ⟨⟩⟩ _ hg7 h7 => by
                  dsimp only at h7 ⊢
                  by_cases hst : stT ≠ 7#32
                  · rw [ite_eq_left hst] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h'
                  · rw [ite_eq_right hst] at h7 ⊢
                    exact cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                      mAdoptExpr_g hext hg9 h9
                        (fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' => hQ _ m' hg' h')
                        fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                          mAdoptExpr_g hext hgC hC
                            (fun _ _ hgD hD => cCall_ext_g hext (by decide) hgD hD
                              fun _ _ hgE hE => cCall_ext_g hext (by decide) hgE hE
                              fun _ _ hgF hF => cCall_ext_g hext (by decide) hgF hF
                              fun _ m' hg' h' => hQ _ m' hg' h')
                            fun _ _ hgD hD => cCall_ext_g hext (by decide) hgD hD
                              fun ⟨_, ⟨⟩⟩ _ hgE hE => cCall_ext_g hext (by decide) hgE hE
                              fun _ _ hgF hF => cCall_ext_g hext (by decide) hgF hF
                              fun ⟨_, ⟨⟩⟩ _ hgG hG => cCall_ext_g hext (by decide) hgG hG
                              fun _ _ hgH hH => cCall_ext_g hext (by decide) hgH hH
                              fun ⟨_, ⟨⟩⟩ _ hgI hI => cCall_ext_g hext (by decide) hgI hI
                              fun ⟨_, ⟨⟩⟩ _ hgJ hJ => mAdoptExpr_g hext hgJ hJ
                                (fun _ _ hgK hK => cDec1N_g hext 2 hgK hK fun _ hgL hL =>
                                  cCall_ext_g hext (by decide) hgL hL fun _ _ hgM hM =>
                                  cCall_ext_g hext (by decide) hgM hM fun _ m' hg' h' =>
                                    hQ _ m' hg' h')
                                fun _ _ hgK hK => cCall_g hDeq hgK hK fun _ _ hgL hL =>
                                  cCall_ext_g hext (by decide) hgL hL fun _ _ hgM hM =>
                                  cDec1N_g hext 2 hgM hM fun _ hgN hN =>
                                  cCall_ext_g hext (by decide) hgN hN fun _ _ hgO hO =>
                                  cCall_ext_g hext (by decide) hgO hO fun _ m' hg' h' =>
                                    hQ _ m' hg' h'
    · rw [ite_eq_right htt] at h1 ⊢; exact hFb m1 hg1 h1

/-- Under `sfGuardExtOk` (`noEta`), `lean__tc_try_eta_struct_core` returns `false` immediately on
`mTcHasEta_false_g` with ZERO internal calls! -/
theorem leanTcTryEtaStructCoreSpec_g {tc rd maxRd rt t0 s0 : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcTryEtaStructCoreSpec Γ₁ (rt, tc, t0, s0, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcTryEtaStructCoreSpec Γ₂ (rt, tc, t0, s0, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨sft, ⟨⟩⟩ m2 hg2 h2 => by
    dsimp only at h2 ⊢
    by_cases hsft : sft ≠ 4#32
    · rw [ite_eq_left hsft] at h2 ⊢; exact hQ _ m2 hg2 h2
    · rw [ite_eq_right hsft] at h2 ⊢
      exact mRd64_g hg2 h2 fun _ _ hg3 h3 =>
        cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
        mTcFindCinfo_g hext hg4 h4 fun sfInfo m5 hg5 h5 => by
          by_cases hsf : sfInfo = 0#64
          · rw [ite_eq_left hsf] at h5 ⊢
            exact mTcFail_g hext hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h'
          · rw [ite_eq_right hsf] at h5 ⊢
            exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨isC, ⟨⟩⟩ m6 hg6 h6 => by
              dsimp only at h6 ⊢
              by_cases hisc : isC = 0#32
              · rw [ite_eq_left hisc] at h6 ⊢; exact hQ _ m6 hg6 h6
              · rw [ite_eq_right hisc] at h6 ⊢
                exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                  cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                  mTcHasEta_false_g hext hg8 h8 (fun _ m' hg' h' =>
                    hQ _ m' hg' h') fun m9 hg9 h9 => by
                    simp only [↓reduceIte] at h9 ⊢; exact hQ _ m9 hg9 h9

/-- Under `sfGuardExtOk` (`noEta`), `lean__tc_is_unit_like` peels Pi binders (`leanTcUnitPiLoop`)
via `lk_tc_whnf` and exits cleanly at `mTcHasEta_false_g` with ZERO self-recursion! -/
theorem leanTcIsUnitLikeSpec_g {tc rd maxRd rt t : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsUnitLikeSpec Γ₁ (rt, tc, t, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsUnitLikeSpec Γ₂ (rt, tc, t, ()) m Q2 X2 := by
  have hLoop : ∀ st pool sh sn n ind m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcUnitPiLoop Γ₁ rt tc st pool t sh sn Q1 n ind m0 →
      leanTcUnitPiLoop Γ₂ rt tc st pool t sh sn Q2 n ind m0 := by
    intro st pool sh sn n; induction n with
    | zero => intro _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro ind m0 hg0 h0
      have hCl0 : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
          cDec Γ₁ rt ind (mScopedLctxExit Γ₁ rt tc sh sn (fun m'' => Q1 res m'')) m' →
          cDec Γ₂ rt ind (mScopedLctxExit Γ₂ rt tc sh sn (fun m'' => Q2 res m'')) m' :=
        fun _ _ hg' hc => cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
          mScopedLctxExit_g hext hg1 h1 fun m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ m1 hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases ht7 : tag = 7#32
        · rw [ite_eq_left ht7] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
            cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
            cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
            mAdoptExpr_g hext hg5 h5 (fun _ m' hg' h' => hCl0 _ m' hg' h') fun _ _ hg6 h6 =>
              cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
              cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
              mAdoptExpr_g hext hg8 h8
                (fun _ _ hg9 h9 => cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                  hCl0 _ m' hg' h')
                fun _ _ hg9 h9 => cCall_g hW hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                  mAdoptTcRes_g hext hgA hA
                    (fun _ _ hgB hB => cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                      cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' => hCl0 _ m' hg' h')
                    fun nxt _ hgB hB => cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                      cCall_ext_g hext (by decide) hgC hC fun _ _ hgD hD =>
                      cCall_ext_g hext (by decide) hgD hD fun _ mE hgE hE => ih nxt mE hgE hE
        · rw [ite_eq_right ht7] at h1 ⊢
          refine collectAppArgsSpec_g hext hg1 h1 fun aData _ hd m2 hg2 h2 => ?_
          have hCl : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
              leanTcUnitClean Γ₁ rt tc sh sn ind aData Q1 res m' →
              leanTcUnitClean Γ₂ rt tc sh sn ind aData Q2 res m' := fun _ _ hg' hc =>
            cCall_ext_g hext (by decide) hg' hc fun _ _ hg3 h3 =>
            cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
            mScopedLctxExit_g hext hg4 h4 fun m'' hg'' h'' => hQ _ m'' hg'' h''
          by_cases hhd : hd = 0#64
          · rw [ite_eq_left hhd] at h2 ⊢
            exact mTcFail_g hext hg2 h2 fun _ m' hg' h' => hCl _ m' hg' h'
          · rw [ite_eq_right hhd] at h2 ⊢
            exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨ht, ⟨⟩⟩ m3 hg3 h3 => by
              dsimp only at h3 ⊢
              by_cases hht : ht ≠ 4#32
              · rw [ite_eq_left hht] at h3 ⊢; exact hCl _ m3 hg3 h3
              · rw [ite_eq_right hht] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
                  mTcHasEta_false_g hext hg4 h4 (fun _ m' hg' h' => hCl _ m' hg' h')
                    fun m5 hg5 h5 => by
                      simp only [↓reduceIte] at h5 ⊢; exact hCl _ m5 hg5 h5
  exact mTcStPool_g hg h fun st pool _ hg1 h1 =>
    mScopedLctxEnter_g hext hg1 h1 fun sh sn _ hg2 h2 =>
    cCall_g hW hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
    mAdoptTcRes_g hext hg3 h3
      (fun _ _ hg4 h4 => mScopedLctxExit_g hext hg4 h4 fun m' hg' h' => hQ _ m' hg' h')
      fun ind0 m4 hg4 ⟨n, hn⟩ => ⟨n, hLoop st pool sh sn n ind0 m4 hg4 hn⟩

end

#assert_std3 leanTcIsDefEqArgsSpec_g
#assert_std3 leanTcIsDefEqOffsetSpec_g
#assert_std3 leanTcIsDefEqSpec_g
#assert_std3 leanTcIsDefEqProofIrrelSpec_g
#assert_std3 leanTcIsDefEqUnitLikeSpec_g
#assert_std3 leanTcTryUnfoldProjAppSpec_g
#assert_std3 leanTcTryStrLitExpSpec_g
#assert_std3 leanTcQuickIsDefEqSpec_g
#assert_std3 leanTcIsDefEqAppSpec_g
#assert_std3 leanTcIsDefEqBindingSpec_g
#assert_std3 leanTcEtaExpandIotaReduceRecSpec_g
#assert_std3 leanTcTryEtaExpansionCoreSpec_g
#assert_std3 leanTcTryEtaStructCoreSpec_g
#assert_std3 leanTcIsUnitLikeSpec_g

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundDefEq1
