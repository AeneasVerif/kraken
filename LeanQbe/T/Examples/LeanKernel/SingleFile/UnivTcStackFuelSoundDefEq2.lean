/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq2
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpDefEq3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Fuel Guard-Lifting for `DefEq` Specs Part 2
  (`SingleFile/UnivTcStackFuelSoundDefEq2`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) guard-preserving lifting lemmas for `lazy_delta_reduction_step`,
`lazy_delta_reduction`, `lazy_delta_proj_reduction`, and Rank-0 `ScopedRecDepth` cut #3
`lean__tc_is_def_eq_core`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundDefEq2

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.EngineWpCore TypeChecker.EngineWpDefEq TypeChecker.EngineWpDefEq2
open TypeChecker.EngineWpDefEq3 TypeChecker.EngineWpFullRec
open SingleFile.UnivTcStackFuelSoundBase

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundDefEq2 leaked arch imports: {arch.toList}"

private theorem mTcPsetContains_g {tc rd maxRd rt ps a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcPsetContains Γ₁ rt tc ps a b onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → onO1 eq m' → onO2 eq m') :
    mTcPsetContains Γ₂ rt tc ps a b onE2 onO2 m :=
  mTcStPool_g hg h fun _ _ _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨r, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases hr : r = 2#32
      · rw [ite_eq_left hr] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
      · rw [ite_eq_right hr] at h2 ⊢; exact hO _ m2 hg2 h2

private theorem mTcPsetInsert_g {tc rd maxRd rt ps a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcPsetInsert Γ₁ rt tc ps a b onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onO1 m' → onO2 m') :
    mTcPsetInsert Γ₂ rt tc ps a b onE2 onO2 m :=
  mTcStPool_g hg h fun _ _ _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨r, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases hr : r = 2#32
      · rw [ite_eq_left hr] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
      · rw [ite_eq_right hr] at h2 ⊢; exact hO m2 hg2 h2

private theorem mTcLevelListEquiv_g {tc rd maxRd ls1 ls2 : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mTcLevelListEquiv Γ₁ tc ls1 ls2 onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → onO1 eq m' → onO2 eq m') :
    mTcLevelListEquiv Γ₂ tc ls1 ls2 onE2 onO2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨r, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hr : r = 2#32
    · rw [ite_eq_left hr] at h1 ⊢; exact mTcErrCode_g hext hg1 h1 hE
    · rw [ite_eq_right hr] at h1 ⊢; exact hO _ m1 hg1 h1

private theorem mTcUnfoldWhnfCore_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : mTcUnfoldWhnfCore Γ₁ rt tc e onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ w m', sfTcGuardMem tc rd maxRd nd m' → onO1 w m' → onO2 w m') :
    mTcUnfoldWhnfCore Γ₂ rt tc e onE2 onO2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
    mAdoptTcRes_g hext hg1 h1 hE fun _ _ hg2 h2 =>
      cCall_g hWc hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        mAdoptTcRes_g hext hg3 h3
          (fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hE _ m' hg' h')
          fun _ _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hO _ m' hg' h'

private theorem mNameEq_g {tc rd maxRd pool a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : mNameEq Γ₁ pool a b k1 m)
    (hk : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → k1 eq m' → k2 eq m') :
    mNameEq Γ₂ pool a b k2 m := by
  dsimp only [mNameEq] at h ⊢
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢; exact hk true m hg h
  · rw [ite_eq_right hab] at h ⊢
    exact cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ m' hg' h' => hk _ m' hg' h'

public section

theorem leanTcLazyDeltaReductionStepSpec_g {tc rd maxRd rt p0 p1 : BitVec 64} {nd : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tDeltaRes}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hQck : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_quick_is_def_eq" t4 tExpU)
    (hProj : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_try_unfold_proj_app" t3 tExpOE)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hArgs : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_args" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcLazyDeltaReductionStepSpec Γ₁ (rt, tc, p0, p1, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcLazyDeltaReductionStepSpec Γ₂ (rt, tc, p0, p1, ()) m Q2 X2 := by
  have hRetD : ∀ a b s e m', sfTcGuardMem tc rd maxRd nd m' →
      cDec1N Γ₁ rt 4 (fun m'' => Q1 (a, b, s, e, ()) m'') m' →
      cDec1N Γ₂ rt 4 (fun m'' => Q2 (a, b, s, e, ()) m'') m' := fun _ _ _ _ _ hg' hr =>
    cDec1N_g hext 4 hg' hr fun m'' hg'' h'' => hQ _ m'' hg'' h''
  have hQuick : ∀ a b m', sfTcGuardMem tc rd maxRd nd m' →
      leanTcDeltaStepQuick Γ₁ rt tc a b Q1 m' → leanTcDeltaStepQuick Γ₂ rt tc a b Q2 m' :=
    fun a b _ hg' hq => cCall_g hQck hg' hq fun ⟨ok, q, _, ⟨⟩⟩ m1 hg1 h1 => by
      dsimp only at h1 ⊢; cases ok
      · simp only [↓reduceIte] at h1 ⊢; exact hRetD a b _ _ m1 hg1 h1
      · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
        by_cases hq1 : q = 1#32
        · rw [ite_eq_left hq1] at h1 ⊢; exact hRetD a b _ _ m1 hg1 h1
        · rw [ite_eq_right hq1] at h1 ⊢
          by_cases hq0 : q = 0#32
          · rw [ite_eq_left hq0] at h1 ⊢; exact hRetD a b _ _ m1 hg1 h1
          · rw [ite_eq_right hq0] at h1 ⊢; exact hRetD a b _ _ m1 hg1 h1
  have hEqH : ∀ st pool dt ds m', sfTcGuardMem tc rd maxRd nd m' →
      leanTcDeltaStepEqHints Γ₁ rt tc st pool dt ds p0 p1 Q1 m' →
      leanTcDeltaStepEqHints Γ₂ rt tc st pool dt ds p0 p1 Q2 m' := fun st pool dt ds m' hg' he => by
    let ub1 (a b : BitVec 64) (m1 : Mem 64) : Prop :=
      mTcUnfoldWhnfCore Γ₁ rt tc a (fun ec => cDec1N Γ₁ rt 4 (fun m'' => Q1 (a, b, 4#32, ec,
        ()) m''))
        (fun wt => cDec Γ₁ rt a (cDec Γ₁ rt 1#64 (mTcUnfoldWhnfCore Γ₁ rt tc b
          (fun ec => cDec1N Γ₁ rt 4 (fun m'' => Q1 (wt, b, 4#32, ec, ()) m''))
          (fun ws => cDec Γ₁ rt b (cDec Γ₁ rt 1#64 (leanTcDeltaStepQuick Γ₁ rt tc wt ws Q1)))))) m1
    let ub2 (a b : BitVec 64) (m1 : Mem 64) : Prop :=
      mTcUnfoldWhnfCore Γ₂ rt tc a (fun ec => cDec1N Γ₂ rt 4 (fun m'' => Q2 (a, b, 4#32, ec,
        ()) m''))
        (fun wt => cDec Γ₂ rt a (cDec Γ₂ rt 1#64 (mTcUnfoldWhnfCore Γ₂ rt tc b
          (fun ec => cDec1N Γ₂ rt 4 (fun m'' => Q2 (wt, b, 4#32, ec, ()) m''))
          (fun ws => cDec Γ₂ rt b (cDec Γ₂ rt 1#64 (leanTcDeltaStepQuick Γ₂ rt tc wt ws Q2)))))) m1
    have hUB : ∀ a b m1, sfTcGuardMem tc rd maxRd nd m1 → ub1 a b m1 → ub2 a b m1 :=
      fun a b _ hg1 hu => mTcUnfoldWhnfCore_g hext hWc hg1 hu (fun _ m'' hg'' h'' =>
        hRetD a b _ _ m'' hg'' h'')
        fun wt _ hg2 h2 => cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
          cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
          mTcUnfoldWhnfCore_g hext hWc hg4 h4 (fun _ m'' hg'' h'' => hRetD wt b _ _ m'' hg'' h'')
            fun ws _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
              cCall_ext_g hext (by decide) hg6 h6 fun _ m7 hg7 h7 => hQuick wt ws m7 hg7 h7
    have hAfterS : ∀ sameDecl m1, sfTcGuardMem tc rd maxRd nd m1 →
        cTag Γ₁ p0 (fun tag0 m2 => if tag0 ≠ 5#32 then ub1 p0 p1 m2 else cTag Γ₁ p1 (fun tag1 m3 =>
          if tag1 ≠ 5#32 then ub1 p0 p1 m3 else if sameDecl = false then ub1 p0 p1 m3
          else cCall1 Γ₁ "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
            cCall1 Γ₁ "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
              if reg = 0#32 then ub1 p0 p1 m4 else mTcPsetContains Γ₁ rt tc (st + 184#64) p0 p1
                (fun ec => cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1, 4#32, ec, ()) m''))
                (fun inFail m5 => if inFail = true then ub1 p0 p1 m5 else
                  cCall1 Γ₁ "lk_expr_get_app_fn" t1 i64 (p0, ()) (fun ft =>
                  cCall1 Γ₁ "lk_expr_get_app_fn" t1 i64 (p1, ()) (fun fs =>
                  cGet Γ₁ ft 1#32 (fun lt => cGet Γ₁ fs 1#32 (fun ls =>
                  mTcLevelListEquiv Γ₁ tc lt ls
                    (fun ec => cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1, 4#32, ec, ()) m''))
                    (fun leq m6 =>
                      let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                        if okA = true then cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1, 2#32, 0#32,
                          ()) m'') m7
                        else mTcPsetInsert Γ₁ rt tc (st + 184#64) p0 p1
                          (fun ec => cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1, 4#32, ec, ()) m''))
                          (ub1 p0 p1) m7
                      if leq = true then cCall Γ₁ "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, p0,
                        p1, ())
                        (fun (ok, aeq, err, ()) m7 => if ok = false then
                          cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1, 4#32, err, ()) m'') m7
                          else afterArgs aeq m7) m6
                      else afterArgs false m6))))) m5) m4)) m3) m2) m1 →
        cTag Γ₂ p0 (fun tag0 m2 => if tag0 ≠ 5#32 then ub2 p0 p1 m2 else cTag Γ₂ p1 (fun tag1 m3 =>
          if tag1 ≠ 5#32 then ub2 p0 p1 m3 else if sameDecl = false then ub2 p0 p1 m3
          else cCall1 Γ₂ "lk_cinfo_hints" t1 i64 (dt, ()) (fun h2 =>
            cCall1 Γ₂ "lk_rh_is_regular" t1 i32 (h2, ()) (fun reg m4 =>
              if reg = 0#32 then ub2 p0 p1 m4 else mTcPsetContains Γ₂ rt tc (st + 184#64) p0 p1
                (fun ec => cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1, 4#32, ec, ()) m''))
                (fun inFail m5 => if inFail = true then ub2 p0 p1 m5 else
                  cCall1 Γ₂ "lk_expr_get_app_fn" t1 i64 (p0, ()) (fun ft =>
                  cCall1 Γ₂ "lk_expr_get_app_fn" t1 i64 (p1, ()) (fun fs =>
                  cGet Γ₂ ft 1#32 (fun lt => cGet Γ₂ fs 1#32 (fun ls =>
                  mTcLevelListEquiv Γ₂ tc lt ls
                    (fun ec => cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1, 4#32, ec, ()) m''))
                    (fun leq m6 =>
                      let afterArgs (okA : Bool) (m7 : Mem 64) : Prop :=
                        if okA = true then cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1, 2#32, 0#32,
                          ()) m'') m7
                        else mTcPsetInsert Γ₂ rt tc (st + 184#64) p0 p1
                          (fun ec => cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1, 4#32, ec, ()) m''))
                          (ub2 p0 p1) m7
                      if leq = true then cCall Γ₂ "lean__tc_is_def_eq_args" t4 tExpB (rt, tc, p0,
                        p1, ())
                        (fun (ok, aeq, err, ()) m7 => if ok = false then
                          cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1, 4#32, err, ()) m'') m7
                          else afterArgs aeq m7) m6
                      else afterArgs false m6))))) m5) m4)) m3) m2) m1 := fun sameDecl _ hg1 ha =>
      cCall_ext_g hext (by decide) hg1 ha fun ⟨t0, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases ht0 : t0 ≠ 5#32
        · rw [ite_eq_left ht0] at h2 ⊢; exact hUB p0 p1 m2 hg2 h2
        · rw [ite_eq_right ht0] at h2 ⊢
          exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨t1, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢
            by_cases ht1 : t1 ≠ 5#32
            · rw [ite_eq_left ht1] at h3 ⊢; exact hUB p0 p1 m3 hg3 h3
            · rw [ite_eq_right ht1] at h3 ⊢; cases sameDecl
              · simp only [↓reduceIte] at h3 ⊢; exact hUB p0 p1 m3 hg3 h3
              · simp only [Bool.true_eq_false, ↓reduceIte] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
                  cCall_ext_g hext (by decide) hg4 h4 fun ⟨reg, ⟨⟩⟩ m5 hg5 h5 => by
                    dsimp only at h5 ⊢
                    by_cases hreg : reg = 0#32
                    · rw [ite_eq_left hreg] at h5 ⊢; exact hUB p0 p1 m5 hg5 h5
                    · rw [ite_eq_right hreg] at h5 ⊢
                      exact mTcPsetContains_g hext hg5 h5
                        (fun _ m'' hg'' h'' => hRetD p0 p1 _ _ m'' hg'' h'') fun inF m6 hg6 h6 => by
                          cases inF
                          · simp only [Bool.false_eq_true, ↓reduceIte] at h6 ⊢
                            exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                              cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                              cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                              cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                              mTcLevelListEquiv_g hext hgA hA
                                (fun _ m'' hg'' h'' => hRetD p0 p1 _ _ m'' hg'' h'')
                                fun leq mB hgB hB => by
                                  have hAA : ∀ okA m7, sfTcGuardMem tc rd maxRd nd m7 →
                                      (if okA = true then cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1,
                                        2#32, 0#32, ()) m'') m7
                                        else mTcPsetInsert Γ₁ rt tc (st + 184#64) p0 p1
                                          (fun ec => cDec1N Γ₁ rt 4 (fun m'' => Q1 (p0, p1, 4#32,
                                            ec, ()) m''))
                                          (ub1 p0 p1) m7) →
                                      (if okA = true then cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1,
                                        2#32, 0#32, ()) m'') m7
                                        else mTcPsetInsert Γ₂ rt tc (st + 184#64) p0 p1
                                          (fun ec => cDec1N Γ₂ rt 4 (fun m'' => Q2 (p0, p1, 4#32,
                                            ec, ()) m''))
                                          (ub2 p0 p1) m7) := fun okA m7 hg7 ha7 => by
                                    cases okA
                                    · simp only [Bool.false_eq_true, ↓reduceIte] at ha7 ⊢
                                      exact mTcPsetInsert_g hext hg7 ha7
                                        (fun _ m'' hg'' h'' =>
                                          hRetD p0 p1 _ _ m'' hg'' h'') (hUB p0 p1)
                                    · simp only [↓reduceIte] at ha7 ⊢
                                      exact hRetD p0 p1 _ _ m7 hg7 ha7
                                  cases leq
                                  · simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
                                    exact hAA false mB hgB hB
                                  · simp only [↓reduceIte] at hB ⊢
                                    exact cCall_g hArgs hgB hB fun ⟨ok, aeq, _, ⟨⟩⟩ mC hgC hC => by
                                      dsimp only at hC ⊢; cases ok
                                      · simp only [↓reduceIte] at hC ⊢
                                        exact hRetD p0 p1 _ _ mC hgC hC
                                      · simp only [Bool.true_eq_false, ↓reduceIte] at hC ⊢
                                        exact hAA aeq mC hgC hC
                          · simp only [↓reduceIte] at h6 ⊢; exact hUB p0 p1 m6 hg6 h6
    dsimp only [leanTcDeltaStepEqHints] at he ⊢
    by_cases hdd : dt = ds
    · rw [ite_eq_left hdd] at he ⊢; exact hAfterS true m' hg' he
    · rw [ite_eq_right hdd] at he ⊢
      exact cCall_ext_g hext (by decide) hg' he fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
        cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 => mNameEq_g hext hg2 h2 hAfterS
  exact mTcStPool_g hg h fun st pool _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨dt, ⟨⟩⟩ _ hg2 h2 =>
    cCall_ext_g hext (by decide) hg2 h2 fun ⟨ds, ⟨⟩⟩ m3 hg3 h3 => by
      dsimp only at h3 ⊢
      by_cases h00 : dt = 0#64 ∧ ds = 0#64
      · rw [ite_eq_left h00] at h3 ⊢; exact hRetD p0 p1 _ _ m3 hg3 h3
      · rw [ite_eq_right h00] at h3 ⊢
        by_cases h10 : dt ≠ 0#64 ∧ ds = 0#64
        · rw [ite_eq_left h10] at h3 ⊢
          exact cCall_g hProj hg3 h3 fun ⟨ok, hv, sn, _, ⟨⟩⟩ m4 hg4 h4 => by
            dsimp only at h4 ⊢; cases ok
            · simp only [↓reduceIte] at h4 ⊢; exact hRetD p0 p1 _ _ m4 hg4 h4
            · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢; cases hv
              · simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
                exact mTcUnfoldWhnfCore_g hext hWc hg4 h4
                  (fun _ m'' hg'' h'' => hRetD p0 p1 _ _ m'' hg'' h'') fun wt _ hg5 h5 =>
                    cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun _ m7 hg7 h7 => hQuick wt p1 m7 hg7 h7
              · simp only [↓reduceIte] at h4 ⊢
                exact cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
                  cCall_ext_g hext (by decide) hg5 h5 fun _ m6 hg6 h6 => hQuick p0 sn m6 hg6 h6
        · rw [ite_eq_right h10] at h3 ⊢
          by_cases h01 : dt = 0#64 ∧ ds ≠ 0#64
          · rw [ite_eq_left h01] at h3 ⊢
            exact cCall_g hProj hg3 h3 fun ⟨ok, hv, tn, _, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢; cases ok
              · simp only [↓reduceIte] at h4 ⊢; exact hRetD p0 p1 _ _ m4 hg4 h4
              · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢; cases hv
                · simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢
                  exact mTcUnfoldWhnfCore_g hext hWc hg4 h4
                    (fun _ m'' hg'' h'' => hRetD p0 p1 _ _ m'' hg'' h'') fun ws _ hg5 h5 =>
                      cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                      cCall_ext_g hext (by decide) hg6 h6 fun _ m7 hg7 h7 => hQuick p0 ws m7 hg7 h7
                · simp only [↓reduceIte] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
                    cCall_ext_g hext (by decide) hg5 h5 fun _ m6 hg6 h6 => hQuick tn p1 m6 hg6 h6
          · rw [ite_eq_right h01] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
              cCall_ext_g hext (by decide) hg5 h5 fun ⟨cmp, ⟨⟩⟩ m6 hg6 h6 => by
                dsimp only at h6 ⊢
                by_cases hc0 : cmp = 0#32
                · rw [ite_eq_left hc0] at h6 ⊢
                  exact mTcUnfoldWhnfCore_g hext hWc hg6 h6
                    (fun _ m'' hg'' h'' => hRetD p0 p1 _ _ m'' hg'' h'') fun wt _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      cCall_ext_g hext (by decide) hg8 h8 fun _ m9 hg9 h9 => hQuick wt p1 m9 hg9 h9
                · rw [ite_eq_right hc0] at h6 ⊢
                  by_cases hc2 : cmp = 2#32
                  · rw [ite_eq_left hc2] at h6 ⊢
                    exact mTcUnfoldWhnfCore_g hext hWc hg6 h6
                      (fun _ m'' hg'' h'' => hRetD p0 p1 _ _ m'' hg'' h'') fun ws _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                        cCall_ext_g hext (by decide) hg8 h8 fun _ m9 hg9 h9 =>
                          hQuick p0 ws m9 hg9 h9
                  · rw [ite_eq_right hc2] at h6 ⊢; exact hEqH st pool dt ds m6 hg6 h6

theorem leanTcLazyDeltaReductionSpec_g {tc rd maxRd rt a0 b0 : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tDeltaRes} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hStep : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes)
    (hRn : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_reduce_nat" t2 t1)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hOff : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_offset" t4 tExpU)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcLazyDeltaReductionSpec Γ₁ (rt, tc, a0, b0, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcLazyDeltaReductionSpec Γ₂ (rt, tc, a0, b0, ()) m Q2 X2 := by
  obtain ⟨n, hn⟩ := h; refine ⟨n, ?_⟩
  induction n generalizing a0 b0 m with
  | zero => exact hn.elim
  | succ n ih =>
    have hRetD : ∀ x y s e m', sfTcGuardMem tc rd maxRd nd m' →
        cDec1N Γ₁ rt 4 (fun m'' => Q1 (x, y, s, e, ()) m'') m' →
        cDec1N Γ₂ rt 4 (fun m'' => Q2 (x, y, s, e, ()) m'') m' := fun _ _ _ _ _ hg' hr =>
      cDec1N_g hext 4 hg' hr fun m'' hg'' h'' => hQ _ m'' hg'' h''
    have hDoStep : ∀ x y m1, sfTcGuardMem tc rd maxRd nd m1 →
        cCall Γ₁ "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, x, y, ())
          (fun (a', b', st, err, ()) m2 => cDec1N Γ₁ rt 4 (fun m3 =>
            if err ≠ 0#32 then cDec1N Γ₁ rt 4 (cDec1N Γ₁ rt 2 (fun m' => Q1 (a', b', 3#32, err,
              ()) m')) m3
            else if st = 1#32 then cDec1N Γ₁ rt 4 (cDec1N Γ₁ rt 2 (fun m' => Q1 (a', b', 2#32,
              0#32, ()) m')) m3
            else if st = 2#32 then cDec1N Γ₁ rt 4 (cDec1N Γ₁ rt 2 (fun m' => Q1 (a', b', 1#32,
              0#32, ()) m')) m3
            else if st = 3#32 then cDec1N Γ₁ rt 4 (cDec1N Γ₁ rt 2 (fun m' => Q1 (a', b', 0#32,
              0#32, ()) m')) m3
            else cDec1N Γ₁ rt 2 (leanTcLazyDeltaLoop Γ₁ rt tc Q1 n a' b') m3) m2) m1 →
        cCall Γ₂ "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, x, y, ())
          (fun (a', b', st, err, ()) m2 => cDec1N Γ₂ rt 4 (fun m3 =>
            if err ≠ 0#32 then cDec1N Γ₂ rt 4 (cDec1N Γ₂ rt 2 (fun m' => Q2 (a', b', 3#32, err,
              ()) m')) m3
            else if st = 1#32 then cDec1N Γ₂ rt 4 (cDec1N Γ₂ rt 2 (fun m' => Q2 (a', b', 2#32,
              0#32, ()) m')) m3
            else if st = 2#32 then cDec1N Γ₂ rt 4 (cDec1N Γ₂ rt 2 (fun m' => Q2 (a', b', 1#32,
              0#32, ()) m')) m3
            else if st = 3#32 then cDec1N Γ₂ rt 4 (cDec1N Γ₂ rt 2 (fun m' => Q2 (a', b', 0#32,
              0#32, ()) m')) m3
            else cDec1N Γ₂ rt 2 (leanTcLazyDeltaLoop Γ₂ rt tc Q2 n a' b') m3) m2) m1 :=
      fun _ _ _ hg1 hs => cCall_g hStep hg1 hs fun ⟨a', b', st, err, ⟨⟩⟩ _ hg2 h2 =>
        cDec1N_g hext 4 hg2 h2 fun _ hg3 h3 => by
          by_cases herr : err ≠ 0#32
          · rw [ite_eq_left herr] at h3 ⊢
            exact cDec1N_g hext 4 hg3 h3 fun _ hg4 h4 => cDec1N_g hext 2 hg4 h4 fun m' hg' h' =>
              hQ _ m' hg' h'
          · rw [ite_eq_right herr] at h3 ⊢
            by_cases hs1 : st = 1#32
            · rw [ite_eq_left hs1] at h3 ⊢
              exact cDec1N_g hext 4 hg3 h3 fun _ hg4 h4 => cDec1N_g hext 2 hg4 h4 fun m' hg' h' =>
                hQ _ m' hg' h'
            · rw [ite_eq_right hs1] at h3 ⊢
              by_cases hs2 : st = 2#32
              · rw [ite_eq_left hs2] at h3 ⊢
                exact cDec1N_g hext 4 hg3 h3 fun _ hg4 h4 =>
                  cDec1N_g hext 2 hg4 h4 fun m' hg' h' => hQ _ m' hg' h'
              · rw [ite_eq_right hs2] at h3 ⊢
                by_cases hs3 : st = 3#32
                · rw [ite_eq_left hs3] at h3 ⊢
                  exact cDec1N_g hext 4 hg3 h3 fun _ hg4 h4 =>
                    cDec1N_g hext 2 hg4 h4 fun m' hg' h' => hQ _ m' hg' h'
                · rw [ite_eq_right hs3] at h3 ⊢
                  exact cDec1N_g hext 2 hg3 h3 fun m4 hg4 h4 => ih hg4 h4
    have hTryNat : ∀ m1, sfTcGuardMem tc rd maxRd nd m1 →
        cCall1 Γ₁ "lk_tc_reduce_nat" t2 i64 (tc, a0, ()) (fun tvRaw =>
          mAdoptTcOptRes Γ₁ rt tc tvRaw (fun ec => cDec1N Γ₁ rt 4 (fun m' => Q1 (a0, b0, 3#32, ec,
            ()) m'))
            (cCall1 Γ₁ "lk_tc_reduce_nat" t2 i64 (tc, b0, ()) (fun svRaw =>
              mAdoptTcOptRes Γ₁ rt tc svRaw (fun ec => cDec1N Γ₁ rt 4 (fun m' => Q1 (a0, b0, 3#32,
                ec, ()) m'))
                (cCall Γ₁ "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a0, b0, ()) _)
                (fun sv => cCall Γ₁ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a0, sv, ())
                  (fun (ok, eq, err, ()) m2 => if ok = false then
                    cDec1N Γ₁ rt 4 (cDec Γ₁ rt sv (fun m' => Q1 (a0, b0, 3#32, err, ()) m')) m2
                    else cDec1N Γ₁ rt 4 (cDec Γ₁ rt sv
                      (fun m' => Q1 (a0, b0, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))))
            (fun tv => cCall Γ₁ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b0, ())
              (fun (ok, eq, err, ()) m2 => if ok = false then
                cDec1N Γ₁ rt 4 (cDec Γ₁ rt tv (fun m' => Q1 (a0, b0, 3#32, err, ()) m')) m2
                else cDec1N Γ₁ rt 4 (cDec Γ₁ rt tv
                  (fun m' => Q1 (a0, b0, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))) m1 →
        cCall1 Γ₂ "lk_tc_reduce_nat" t2 i64 (tc, a0, ()) (fun tvRaw =>
          mAdoptTcOptRes Γ₂ rt tc tvRaw (fun ec => cDec1N Γ₂ rt 4 (fun m' => Q2 (a0, b0, 3#32, ec,
            ()) m'))
            (cCall1 Γ₂ "lk_tc_reduce_nat" t2 i64 (tc, b0, ()) (fun svRaw =>
              mAdoptTcOptRes Γ₂ rt tc svRaw (fun ec => cDec1N Γ₂ rt 4 (fun m' => Q2 (a0, b0, 3#32,
                ec, ()) m'))
                (cCall Γ₂ "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes (rt, tc, a0, b0, ()) _)
                (fun sv => cCall Γ₂ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a0, sv, ())
                  (fun (ok, eq, err, ()) m2 => if ok = false then
                    cDec1N Γ₂ rt 4 (cDec Γ₂ rt sv (fun m' => Q2 (a0, b0, 3#32, err, ()) m')) m2
                    else cDec1N Γ₂ rt 4 (cDec Γ₂ rt sv
                      (fun m' => Q2 (a0, b0, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))))
            (fun tv => cCall Γ₂ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, tv, b0, ())
              (fun (ok, eq, err, ()) m2 => if ok = false then
                cDec1N Γ₂ rt 4 (cDec Γ₂ rt tv (fun m' => Q2 (a0, b0, 3#32, err, ()) m')) m2
                else cDec1N Γ₂ rt 4 (cDec Γ₂ rt tv
                  (fun m' => Q2 (a0, b0, if eq then 1#32 else 0#32, 0#32, ()) m')) m2))) m1 :=
      fun _ hg1 ht => cCall_g hRn hg1 ht fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        mAdoptTcOptRes_g hext hg2 h2 (fun _ m' hg' h' => hRetD a0 b0 _ _ m' hg' h')
          (fun _ hg3 h3 => cCall_g hRn hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
            mAdoptTcOptRes_g hext hg4 h4 (fun _ m' hg' h' => hRetD a0 b0 _ _ m' hg' h')
              (hDoStep a0 b0) fun _ _ hg5 h5 => cCall_g hCore hg5 h5 fun ⟨ok, _, _, ⟨⟩⟩ _ hg6 h6 =>
                by
                dsimp only at h6 ⊢; cases ok
                · simp only [↓reduceIte] at h6 ⊢
                  exact cDec1N_g hext 4 hg6 h6 fun _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h'
                · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                  exact cDec1N_g hext 4 hg6 h6 fun _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h')
          fun _ _ hg3 h3 => cCall_g hCore hg3 h3 fun ⟨ok, _, _, ⟨⟩⟩ _ hg4 h4 => by
            dsimp only at h4 ⊢; cases ok
            · simp only [↓reduceIte] at h4 ⊢
              exact cDec1N_g hext 4 hg4 h4 fun _ hg5 h5 =>
                cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h'
            · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
              exact cDec1N_g hext 4 hg4 h4 fun _ hg5 h5 =>
                cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h'
    obtain ⟨flV, Rfl, hmfl, hbr⟩ := hn
    obtain ⟨Rfl', hmfl', hpost⟩ :=
      sfTcGuardMem_upd64_disj (v := flV - 1#64) (sfDisjGuard64_tc64 tc) hg hmfl
    refine ⟨flV, Rfl', hmfl', ?_⟩
    by_cases hfl0 : flV = 0#64
    · rw [ite_eq_left hfl0] at hbr ⊢
      exact mTcFail_g hext hg hbr fun _ m' hg' h' => hRetD a0 b0 _ _ m' hg' h'
    · rw [ite_eq_right hfl0] at hbr ⊢; intro m1 hm1
      obtain ⟨hR1, hg1⟩ := hpost m1 hm1
      exact cCall_g hOff hg1 (hbr m1 hR1) fun ⟨ok, rOff, _, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢; cases ok
        · simp only [↓reduceIte] at h2 ⊢; exact hRetD a0 b0 _ _ m2 hg2 h2
        · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
          by_cases hr2 : rOff ≠ 2#32
          · rw [ite_eq_left hr2] at h2 ⊢; exact hRetD a0 b0 _ _ m2 hg2 h2
          · rw [ite_eq_right hr2] at h2 ⊢
            exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨hfa, ⟨⟩⟩ m3 hg3 h3 => by
              have hChkE : ∀ m4, sfTcGuardMem tc rd maxRd nd m4 →
                  mRd32 (tc + 36#64) (fun er m5 => if er ≠ 0#32 then _ else _) m4 →
                  mRd32 (tc + 36#64) (fun er m5 => if er ≠ 0#32 then _ else
                    _) m4 := fun _ hg4 he4 =>
                mRd32_g hg4 he4 fun er m5 hg5 h5 => by
                  by_cases her : er ≠ 0#32
                  · rw [ite_eq_left her] at h5 ⊢; exact hTryNat m5 hg5 h5
                  · rw [ite_eq_right her] at h5 ⊢; exact hDoStep a0 b0 m5 hg5 h5
              dsimp only at h3 ⊢
              by_cases hfa0 : hfa ≠ 0#32
              · rw [ite_eq_left hfa0] at h3 ⊢; exact hChkE m3 hg3 h3
              · rw [ite_eq_right hfa0] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨hfb, ⟨⟩⟩ m4 hg4 h4 => by
                  dsimp only at h4 ⊢
                  by_cases hfb0 : hfb ≠ 0#32
                  · rw [ite_eq_left hfb0] at h4 ⊢; exact hChkE m4 hg4 h4
                  · rw [ite_eq_right hfb0] at h4 ⊢; exact hTryNat m4 hg4 h4

theorem leanTcLazyDeltaProjReductionSpec_g {tc rd maxRd rt tc0 sc0 sname idxNat : BitVec 64}
    {nd : BitVec 32} {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64}
    {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hStep : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_lazy_delta_reduction_step" t4 tDeltaRes)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hRpc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_reduce_proj_core" t4 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcLazyDeltaProjReductionSpec Γ₁ (rt, tc, tc0, sc0, sname, idxNat, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcLazyDeltaProjReductionSpec Γ₂ (rt, tc, tc0, sc0, sname, idxNat, ()) m Q2 X2 := by
  have hLoop : ∀ n a b m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcLazyDeltaProjLoop Γ₁ rt tc sname idxNat Q1 n a b m0 →
      leanTcLazyDeltaProjLoop Γ₂ rt tc sname idxNat Q2 n a b m0 := by
    intro n; induction n with
    | zero => intro _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro a b m0 hg0 h0
      obtain ⟨flV, Rfl, hmfl, hbr⟩ := h0
      obtain ⟨Rfl', hmfl', hpost⟩ :=
        sfTcGuardMem_upd64_disj (v := flV - 1#64) (sfDisjGuard64_tc64 tc) hg0 hmfl
      refine ⟨flV, Rfl', hmfl', ?_⟩
      by_cases hfl0 : flV = 0#64
      · rw [ite_eq_left hfl0] at hbr ⊢
        exact mTcFail_g hext hg0 hbr fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
          cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'
      · rw [ite_eq_right hfl0] at hbr ⊢; intro m1 hm1
        obtain ⟨hR1, hg1⟩ := hpost m1 hm1
        exact cCall_g hStep hg1 (hbr m1 hR1) fun ⟨a', b', st, err, ⟨⟩⟩ _ hg2 h2 =>
          cDec1N_g hext 4 hg2 h2 fun m3 hg3 h3 => by
            have hDP : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
                cDec1N Γ₁ rt 2 (cDec Γ₁ rt a' (cDec Γ₁ rt b' (fun m'' => Q1 res m''))) m' →
                cDec1N Γ₂ rt 2 (cDec Γ₂ rt a' (cDec Γ₂ rt b' (fun m'' => Q2 res m''))) m' :=
              fun _ _ hg' hd => cDec1N_g hext 2 hg' hd fun _ hg4 h4 =>
                cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
                cCall_ext_g hext (by decide) hg5 h5 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
            dsimp only at h3 ⊢
            by_cases herr : err ≠ 0#32
            · rw [ite_eq_left herr] at h3 ⊢; exact hDP _ m3 hg3 h3
            · rw [ite_eq_right herr] at h3 ⊢
              by_cases hs2 : st = 2#32
              · rw [ite_eq_left hs2] at h3 ⊢; exact hDP _ m3 hg3 h3
              · rw [ite_eq_right hs2] at h3 ⊢
                by_cases hs13 : st = 1#32 ∨ st = 3#32
                · rw [ite_eq_left hs13] at h3 ⊢
                  have hFb : ∀ m4, sfTcGuardMem tc rd maxRd nd m4 →
                      cCall Γ₁ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a', b', ()) _ m4 →
                      cCall Γ₂ "lean__tc_is_def_eq_core" t4 tExpB (rt, tc, a', b', ()) _ m4 :=
                    fun _ hg4 hf => cCall_g hCore hg4 hf hDP
                  exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨idx, ⟨⟩⟩ m4 hg4 h4 => by
                    dsimp only at h4 ⊢
                    by_cases hi : idx = 0xFFFFFFFFFFFFFFFF#64
                    · rw [ite_eq_left hi] at h4 ⊢; exact hFb m4 hg4 h4
                    · rw [ite_eq_right hi] at h4 ⊢
                      exact cCall_g hRpc hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                        mAdoptTcOptRes_g hext hg5 h5 (fun _ m' hg' h' => hDP _ m' hg' h') hFb
                          fun _ _ hg6 h6 => cCall_g hRpc hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                            mAdoptTcOptRes_g hext hg7 h7
                              (fun _ _ hg8 h8 => cCall_ext_g hext (by decide) hg8 h8
                                fun _ m' hg' h' => hDP _ m' hg' h')
                              (fun _ hg8 h8 => cCall_ext_g hext (by decide) hg8 h8
                                fun _ m' hg' h' => hFb m' hg' h')
                              fun _ _ hg8 h8 => cCall_g hCore hg8 h8 fun _ _ hg9 h9 =>
                                cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                                cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' =>
                                  hDP _ m' hg' h'
                · rw [ite_eq_right hs13] at h3 ⊢
                  exact cDec1N_g hext 2 hg3 h3 fun m4 hg4 h4 => ih a' b' m4 hg4 h4
  exact cCall_ext_g hext (by decide) hg h fun _ _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun _ m2 hg2 ⟨n, hn⟩ => ⟨n, hLoop n tc0 sc0 m2 hg2 hn⟩

/-- Guard-lifting for Rank-0 `ScopedRecDepth` cut #3 (`lean__tc_is_def_eq_core`):
strictly increments `rd ↦ rd + 1#64` inside `scopedRecDepthEnter_g` and restores `rd + 1#64 ↦ rd`
via `scopedRecDepthExit_g`! -/
theorem leanTcIsDefEqCoreSpec_g {tc rd maxRd rt t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpB} {X1 X2 : XPost}
    (hext0 : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hext1 : rd.toNat < maxRd.toNat → sfGuardExtOk tc (rd + 1#64) maxRd nd M mdOf Γ₁ Γ₂)
    (hQck : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_quick_is_def_eq" t4 tExpU)
    (hW : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hPi : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_proof_irrel" t4 tExpU)
    (hWc : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hLd : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_lazy_delta_reduction" t4 tDeltaRes)
    (hLdp : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_lazy_delta_proj_reduction" t6 tExpB)
    (hCore : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_core" t4 tExpB)
    (hApp : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_app" t4 tExpB)
    (hEtaE : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_try_eta_expansion_core" t4 tExpB)
    (hEtaS : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_try_eta_struct_core" t4 tExpB)
    (hStr : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_try_string_lit_expansion_core" t4 tExpU)
    (hUl : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_is_def_eq_unit_like" t4 tExpB)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcIsDefEqCoreSpec Γ₁ (rt, tc, t, s, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcIsDefEqCoreSpec Γ₂ (rt, tc, t, s, ()) m Q2 X2 := by
  refine scopedRecDepthEnter_g hext0 hg h
    (fun m' hg' hf => mTcErrCode_g hext0 hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h'')
    fun hlt m0 hg0 h0 => ?_
  have he1 := hext1 hlt
  have hExit : ∀ res m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      scopedRecDepthExit tc (fun m'' => Q1 res m'') m' →
      scopedRecDepthExit tc (fun m'' => Q2 res m'') m' :=
    fun _ _ hg' hex => scopedRecDepthExit_g hg' hex fun m'' hg'' h'' => hQ _ m'' hg'' h''
  have hClean : ∀ tN sN res m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      leanTcDefEqCoreClean Γ₁ rt tc tN sN Q1 res m' →
      leanTcDefEqCoreClean Γ₂ rt tc tN sN Q2 res m' := fun _ _ _ _ hg' hc =>
    cDec1N_g he1 2 hg' hc fun _ hg1 h1 =>
    cCall_ext_g he1 (by decide) hg1 h1 fun _ _ hg2 h2 =>
    cCall_ext_g he1 (by decide) hg2 h2 fun _ _ hg3 h3 =>
    cDec1N_g he1 2 hg3 h3 fun m4 hg4 h4 => hExit _ m4 hg4 h4
  have hFb : ∀ tN sN m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      leanTcDefEqCoreFallbacks Γ₁ rt tc tN sN Q1 m' →
      leanTcDefEqCoreFallbacks Γ₂ rt tc tN sN Q2 m' := fun tN sN _ hg' hf =>
    cCall_g (hWc hlt) hg' hf fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
    mAdoptTcRes_g he1 hg1 h1 (fun _ m'' hg'' h'' => hClean tN sN _ m'' hg'' h'') fun tNN _ hg2 h2 =>
      cCall_g (hWc hlt) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
      mAdoptTcRes_g he1 hg3 h3
        (fun _ _ hg4 h4 => cCall_ext_g he1 (by decide) hg4 h4 fun _ m'' hg'' h'' =>
          hClean tN sN _ m'' hg'' h'')
        fun sNN m4 hg4 h4 => by
          by_cases hch : tNN ≠ tN ∨ sNN ≠ sN
          · rw [ite_eq_left hch] at h4 ⊢
            exact cCall_g (hCore hlt) hg4 h4 fun _ _ hg5 h5 =>
              cCall_ext_g he1 (by decide) hg5 h5 fun _ _ hg6 h6 =>
              cCall_ext_g he1 (by decide) hg6 h6 fun _ m'' hg'' h'' => hClean tN sN _ m'' hg'' h''
          · rw [ite_eq_right hch] at h4 ⊢
            exact cCall_ext_g he1 (by decide) hg4 h4 fun _ _ hg5 h5 =>
              cCall_ext_g he1 (by decide) hg5 h5 fun _ _ hg6 h6 =>
              cCall_g (hApp hlt) hg6 h6 fun ⟨ok1, a, _, ⟨⟩⟩ m7 hg7 h7 => by
                dsimp only at h7 ⊢; cases ok1
                · simp only [↓reduceIte] at h7 ⊢; exact hClean tN sN _ m7 hg7 h7
                · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢; cases a
                  · simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢
                    exact cCall_g (hEtaE hlt) hg7 h7 fun ⟨ok2, e1, _, ⟨⟩⟩ m8 hg8 h8 => by
                      dsimp only at h8 ⊢; cases ok2
                      · simp only [↓reduceIte] at h8 ⊢; exact hClean tN sN _ m8 hg8 h8
                      · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢; cases e1
                        · simp only [Bool.false_eq_true, ↓reduceIte] at h8 ⊢
                          exact cCall_g (hEtaE hlt) hg8 h8 fun ⟨ok3, e2, _, ⟨⟩⟩ m9 hg9 h9 => by
                            dsimp only at h9 ⊢; cases ok3
                            · simp only [↓reduceIte] at h9 ⊢; exact hClean tN sN _ m9 hg9 h9
                            · simp only [Bool.true_eq_false, ↓reduceIte] at h9 ⊢; cases e2
                              · simp only [Bool.false_eq_true, ↓reduceIte] at h9 ⊢
                                exact cCall_g (hEtaS hlt) hg9 h9 fun ⟨ok4, es1, _, ⟨⟩⟩ mA hgA hA =>
                                  by
                                  dsimp only at hA ⊢; cases ok4
                                  · simp only [↓reduceIte] at hA ⊢; exact hClean tN sN _ mA hgA hA
                                  · simp only [Bool.true_eq_false, ↓reduceIte] at hA ⊢; cases es1
                                    · simp only [Bool.false_eq_true, ↓reduceIte] at hA ⊢
                                      exact cCall_g (hEtaS hlt) hgA hA fun ⟨ok5, es2, _,
                                        ⟨⟩⟩ mB hgB hB => by
                                        dsimp only at hB ⊢; cases ok5
                                        · simp only [↓reduceIte] at hB ⊢
                                          exact hClean tN sN _ mB hgB hB
                                        · simp only [Bool.true_eq_false, ↓reduceIte] at hB ⊢
                                          cases es2
                                          · simp only [Bool.false_eq_true, ↓reduceIte] at hB ⊢
                                            exact cCall_g (hStr hlt) hgB hB fun ⟨ok6, sl1, _,
                                              ⟨⟩⟩ mC hgC hC => by
                                              dsimp only at hC ⊢; cases ok6
                                              · simp only [↓reduceIte] at hC ⊢
                                                exact hClean tN sN _ mC hgC hC
                                              · simp only [Bool.true_eq_false, ↓reduceIte] at hC ⊢
                                                by_cases hsl1 : sl1 ≠ 2#32
                                                · rw [ite_eq_left hsl1] at hC ⊢
                                                  exact hClean tN sN _ mC hgC hC
                                                · rw [ite_eq_right hsl1] at hC ⊢
                                                  exact cCall_g (hStr hlt) hgC hC fun ⟨ok7, sl2, _,
                                                    ⟨⟩⟩ mD hgD hD => by
                                                    dsimp only at hD ⊢; cases ok7
                                                    · simp only [↓reduceIte] at hD ⊢
                                                      exact hClean tN sN _ mD hgD hD
                                                    · simp only [Bool.true_eq_false,
                                                      ↓reduceIte] at hD ⊢
                                                      by_cases hsl2 : sl2 ≠ 2#32
                                                      · rw [ite_eq_left hsl2] at hD ⊢
                                                        exact hClean tN sN _ mD hgD hD
                                                      · rw [ite_eq_right hsl2] at hD ⊢
                                                        exact cCall_g (hUl hlt) hgD hD
                                                          (hClean tN sN)
                                          · simp only [↓reduceIte] at hB ⊢
                                            exact hClean tN sN _ mB hgB hB
                                    · simp only [↓reduceIte] at hA ⊢; exact hClean tN sN _ mA hgA hA
                              · simp only [↓reduceIte] at h9 ⊢; exact hClean tN sN _ m9 hg9 h9
                        · simp only [↓reduceIte] at h8 ⊢; exact hClean tN sN _ m8 hg8 h8
                  · simp only [↓reduceIte] at h7 ⊢; exact hClean tN sN _ m7 hg7 h7
  have hAfterD : ∀ tN sN m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      leanTcDefEqCoreAfterDelta Γ₁ rt tc tN sN Q1 m' →
      leanTcDefEqCoreAfterDelta Γ₂ rt tc tN sN Q2 m' := fun tN sN _ hg' ha =>
    mTcStPool_g hg' ha fun _ pool _ hg1 h1 => by
      let proj1 (m2 : Mem 64) : Prop :=
        cTag Γ₁ tN (fun tt m3 => if tt ≠ 11#32 then leanTcDefEqCoreFallbacks Γ₁ rt tc tN sN Q1 m3
          else cTag Γ₁ sN (fun ts m4 => if ts ≠ 11#32 then
            leanTcDefEqCoreFallbacks Γ₁ rt tc tN sN Q1 m4
            else cGet Γ₁ tN 0#32 (fun tn => cGet Γ₁ sN 0#32 (fun sn =>
              mNameEq Γ₁ pool tn sn (fun neq m5 =>
              if neq = false then leanTcDefEqCoreFallbacks Γ₁ rt tc tN sN Q1 m5
              else cGet Γ₁ tN 1#32 (fun ti => cGet Γ₁ sN 1#32 (fun si =>
                cCall1 Γ₁ "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m6 =>
                  if ib = 0#64 then leanTcDefEqCoreFallbacks Γ₁ rt tc tN sN Q1 m6
                  else cGet Γ₁ tN 2#32 (fun te => cGet Γ₁ sN 2#32 (fun se =>
                    cGet Γ₁ tN 0#32 (fun sn2 => cGet Γ₁ tN 1#32 (fun ti2 =>
                    cCall Γ₁ "lean__tc_lazy_delta_proj_reduction" t6 tExpB (rt, tc, te, se, sn2,
                      ti2, ())
                      (fun (ok, pr, err, ()) m7 => if ok = false then
                        leanTcDefEqCoreClean Γ₁ rt tc tN sN Q1 (false, false, err, ()) m7
                        else if pr = true then leanTcDefEqCoreClean Γ₁ rt tc tN sN Q1 (true, true,
                          0#32, ()) m7
                        else leanTcDefEqCoreFallbacks Γ₁ rt tc tN sN Q1 m7))))) m6))) m5))) m4) m3)
                          m2
      let proj2 (m2 : Mem 64) : Prop :=
        cTag Γ₂ tN (fun tt m3 => if tt ≠ 11#32 then leanTcDefEqCoreFallbacks Γ₂ rt tc tN sN Q2 m3
          else cTag Γ₂ sN (fun ts m4 => if ts ≠ 11#32 then
            leanTcDefEqCoreFallbacks Γ₂ rt tc tN sN Q2 m4
            else cGet Γ₂ tN 0#32 (fun tn => cGet Γ₂ sN 0#32 (fun sn =>
              mNameEq Γ₂ pool tn sn (fun neq m5 =>
              if neq = false then leanTcDefEqCoreFallbacks Γ₂ rt tc tN sN Q2 m5
              else cGet Γ₂ tN 1#32 (fun ti => cGet Γ₂ sN 1#32 (fun si =>
                cCall1 Γ₂ "lk_nat_beq" t3 i64 (pool, ti, si, ()) (fun ib m6 =>
                  if ib = 0#64 then leanTcDefEqCoreFallbacks Γ₂ rt tc tN sN Q2 m6
                  else cGet Γ₂ tN 2#32 (fun te => cGet Γ₂ sN 2#32 (fun se =>
                    cGet Γ₂ tN 0#32 (fun sn2 => cGet Γ₂ tN 1#32 (fun ti2 =>
                    cCall Γ₂ "lean__tc_lazy_delta_proj_reduction" t6 tExpB (rt, tc, te, se, sn2,
                      ti2, ())
                      (fun (ok, pr, err, ()) m7 => if ok = false then
                        leanTcDefEqCoreClean Γ₂ rt tc tN sN Q2 (false, false, err, ()) m7
                        else if pr = true then leanTcDefEqCoreClean Γ₂ rt tc tN sN Q2 (true, true,
                          0#32, ()) m7
                        else leanTcDefEqCoreFallbacks Γ₂ rt tc tN sN Q2 m7))))) m6))) m5))) m4) m3)
                          m2
      have hProj : ∀ m2, sfTcGuardMem tc (rd + 1#64) maxRd nd m2 → proj1 m2 → proj2 m2 :=
        fun _ hg2 hp => cCall_ext_g he1 (by decide) hg2 hp fun ⟨tt, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases htt : tt ≠ 11#32
          · rw [ite_eq_left htt] at h3 ⊢; exact hFb tN sN m3 hg3 h3
          · rw [ite_eq_right htt] at h3 ⊢
            exact cCall_ext_g he1 (by decide) hg3 h3 fun ⟨ts, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢
              by_cases hts : ts ≠ 11#32
              · rw [ite_eq_left hts] at h4 ⊢; exact hFb tN sN m4 hg4 h4
              · rw [ite_eq_right hts] at h4 ⊢
                exact cCall_ext_g he1 (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                  cCall_ext_g he1 (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                  mNameEq_g he1 hg6 h6 fun neq m7 hg7 h7 => by
                    cases neq
                    · simp only [↓reduceIte] at h7 ⊢; exact hFb tN sN m7 hg7 h7
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢
                      exact cCall_ext_g he1 (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                        cCall_ext_g he1 (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                        cCall_ext_g he1 (by decide) hg9 h9 fun ⟨ib, ⟨⟩⟩ mA hgA hA => by
                          dsimp only at hA ⊢
                          by_cases hib : ib = 0#64
                          · rw [ite_eq_left hib] at hA ⊢; exact hFb tN sN mA hgA hA
                          · rw [ite_eq_right hib] at hA ⊢
                            exact cCall_ext_g he1 (by decide) hgA hA fun ⟨_, ⟨⟩⟩ _ hgB hB =>
                              cCall_ext_g he1 (by decide) hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                              cCall_ext_g he1 (by decide) hgC hC fun ⟨_, ⟨⟩⟩ _ hgD hD =>
                              cCall_ext_g he1 (by decide) hgD hD fun ⟨_, ⟨⟩⟩ _ hgE hE =>
                              cCall_g (hLdp hlt) hgE hE fun ⟨ok, pr, _, ⟨⟩⟩ mF hgF hF => by
                                dsimp only at hF ⊢; cases ok
                                · simp only [↓reduceIte] at hF ⊢; exact hClean tN sN _ mF hgF hF
                                · simp only [Bool.true_eq_false, ↓reduceIte] at hF ⊢; cases pr
                                  · simp only [Bool.false_eq_true, ↓reduceIte] at hF ⊢
                                    exact hFb tN sN mF hgF hF
                                  · simp only [↓reduceIte] at hF ⊢; exact hClean tN sN _ mF hgF hF
      have hFvar : ∀ m2, sfTcGuardMem tc (rd + 1#64) maxRd nd m2 →
          cTag Γ₁ tN (fun tt m3 => if tt ≠ 1#32 then proj1 m3 else cTag Γ₁ sN (fun ts m4 =>
            if ts ≠ 1#32 then proj1 m4 else cGet Γ₁ tN 0#32 (fun tn => cGet Γ₁ sN 0#32 (fun sn =>
              mNameEq Γ₁ pool tn sn (fun neq m5 =>
                if neq = true then leanTcDefEqCoreClean Γ₁ rt tc tN sN Q1 (true, true, 0#32, ()) m5
                else proj1 m5))) m4) m3) m2 →
          cTag Γ₂ tN (fun tt m3 => if tt ≠ 1#32 then proj2 m3 else cTag Γ₂ sN (fun ts m4 =>
            if ts ≠ 1#32 then proj2 m4 else cGet Γ₂ tN 0#32 (fun tn => cGet Γ₂ sN 0#32 (fun sn =>
              mNameEq Γ₂ pool tn sn (fun neq m5 =>
                if neq = true then leanTcDefEqCoreClean Γ₂ rt tc tN sN Q2 (true, true, 0#32, ()) m5
                else proj2 m5))) m4) m3) m2 := fun _ hg2 hf =>
        cCall_ext_g he1 (by decide) hg2 hf fun ⟨tt, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases htt : tt ≠ 1#32
          · rw [ite_eq_left htt] at h3 ⊢; exact hProj m3 hg3 h3
          · rw [ite_eq_right htt] at h3 ⊢
            exact cCall_ext_g he1 (by decide) hg3 h3 fun ⟨ts, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢
              by_cases hts : ts ≠ 1#32
              · rw [ite_eq_left hts] at h4 ⊢; exact hProj m4 hg4 h4
              · rw [ite_eq_right hts] at h4 ⊢
                exact cCall_ext_g he1 (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                  cCall_ext_g he1 (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                  mNameEq_g he1 hg6 h6 fun neq m7 hg7 h7 => by
                    cases neq
                    · simp only [Bool.false_eq_true, ↓reduceIte] at h7 ⊢; exact hProj m7 hg7 h7
                    · simp only [↓reduceIte] at h7 ⊢; exact hClean tN sN _ m7 hg7 h7
      exact cCall_ext_g he1 (by decide) hg1 h1 fun ⟨tt, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases htt : tt ≠ 4#32
        · rw [ite_eq_left htt] at h2 ⊢; exact hFvar m2 hg2 h2
        · rw [ite_eq_right htt] at h2 ⊢
          exact cCall_ext_g he1 (by decide) hg2 h2 fun ⟨ts, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢
            by_cases hts : ts ≠ 4#32
            · rw [ite_eq_left hts] at h3 ⊢; exact hFvar m3 hg3 h3
            · rw [ite_eq_right hts] at h3 ⊢
              exact cCall_ext_g he1 (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
                cCall_ext_g he1 (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                mNameEq_g he1 hg5 h5 fun neq m6 hg6 h6 => by
                  cases neq
                  · simp only [↓reduceIte] at h6 ⊢; exact hFvar m6 hg6 h6
                  · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                    exact cCall_ext_g he1 (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                      cCall_ext_g he1 (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                      mTcLevelListEquiv_g he1 hg8 h8
                        (fun _ m'' hg'' h'' => hClean tN sN _ m'' hg'' h'') fun leq m9 hg9 h9 => by
                          cases leq
                          · simp only [Bool.false_eq_true, ↓reduceIte] at h9 ⊢
                            exact hFb tN sN m9 hg9 h9
                          · simp only [↓reduceIte] at h9 ⊢; exact hClean tN sN _ m9 hg9 h9
  have hAfterB : ∀ m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
      leanTcDefEqCoreAfterBool Γ₁ rt tc t s Q1 m' →
      leanTcDefEqCoreAfterBool Γ₂ rt tc t s Q2 m' := fun _ hg' hb =>
    cCall_g (hPi hlt) hg' hb fun ⟨ok, piR, _, ⟨⟩⟩ m1 hg1 h1 => by
      dsimp only at h1 ⊢; cases ok
      · simp only [↓reduceIte] at h1 ⊢; exact hExit _ m1 hg1 h1
      · simp only [Bool.true_eq_false, ↓reduceIte] at h1 ⊢
        by_cases hpi : piR ≠ 2#32
        · rw [ite_eq_left hpi] at h1 ⊢; exact hExit _ m1 hg1 h1
        · rw [ite_eq_right hpi] at h1 ⊢
          exact cCall_g (hWc hlt) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            mAdoptTcRes_g he1 hg2 h2 (fun _ m'' hg'' h'' =>
              hExit _ m'' hg'' h'') fun tN0 _ hg3 h3 =>
              cCall_g (hWc hlt) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              mAdoptTcRes_g he1 hg4 h4
                (fun _ _ hg5 h5 => cCall_ext_g he1 (by decide) hg5 h5 fun _ m'' hg'' h'' =>
                  hExit _ m'' hg'' h'')
                fun sN0 m5 hg5 h5 => by
                  have hDoD : ∀ m6, sfTcGuardMem tc (rd + 1#64) maxRd nd m6 →
                      cCall Γ₁ "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0, sN0, ())
                        (fun (tN, sN, dSt, dErr, ()) m7 => cDec1N Γ₁ rt 4 (fun m8 =>
                          if dErr ≠ 0#32 then leanTcDefEqCoreClean Γ₁ rt tc tN sN Q1 (false, false,
                            dErr, ()) m8
                          else if dSt ≠ 2#32 then leanTcDefEqCoreClean Γ₁ rt tc tN sN Q1
                            (true, decide (dSt = 1#32), 0#32, ()) m8
                          else leanTcDefEqCoreAfterDelta Γ₁ rt tc tN sN Q1 m8) m7) m6 →
                      cCall Γ₂ "lean__tc_lazy_delta_reduction" t4 tDeltaRes (rt, tc, tN0, sN0, ())
                        (fun (tN, sN, dSt, dErr, ()) m7 => cDec1N Γ₂ rt 4 (fun m8 =>
                          if dErr ≠ 0#32 then leanTcDefEqCoreClean Γ₂ rt tc tN sN Q2 (false, false,
                            dErr, ()) m8
                          else if dSt ≠ 2#32 then leanTcDefEqCoreClean Γ₂ rt tc tN sN Q2
                            (true, decide (dSt = 1#32), 0#32, ()) m8
                          else leanTcDefEqCoreAfterDelta Γ₂ rt tc tN sN Q2 m8) m7) m6 :=
                    fun _ hg6 hd => cCall_g (hLd hlt) hg6 hd fun ⟨tN, sN, dSt, dErr, ⟨⟩⟩ _ hg7 h7 =>
                      cDec1N_g he1 4 hg7 h7 fun m8 hg8 h8 => by
                        by_cases herr : dErr ≠ 0#32
                        · rw [ite_eq_left herr] at h8 ⊢; exact hClean tN sN _ m8 hg8 h8
                        · rw [ite_eq_right herr] at h8 ⊢
                          by_cases hd2 : dSt ≠ 2#32
                          · rw [ite_eq_left hd2] at h8 ⊢; exact hClean tN sN _ m8 hg8 h8
                          · rw [ite_eq_right hd2] at h8 ⊢; exact hAfterD tN sN m8 hg8 h8
                  by_cases hch : tN0 ≠ t ∨ sN0 ≠ s
                  · rw [ite_eq_left hch] at h5 ⊢
                    exact cCall_g (hQck hlt) hg5 h5 fun ⟨okQ, qr, _, ⟨⟩⟩ m6 hg6 h6 => by
                      dsimp only at h6 ⊢; cases okQ
                      · simp only [↓reduceIte] at h6 ⊢
                        exact cCall_ext_g he1 (by decide) hg6 h6 fun _ _ hg7 h7 =>
                          cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                          cDec1N_g he1 2 hg8 h8 fun m'' hg'' h'' => hExit _ m'' hg'' h''
                      · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢
                        by_cases hqr : qr ≠ 2#32
                        · rw [ite_eq_left hqr] at h6 ⊢
                          exact cCall_ext_g he1 (by decide) hg6 h6 fun _ _ hg7 h7 =>
                            cCall_ext_g he1 (by decide) hg7 h7 fun _ _ hg8 h8 =>
                            cDec1N_g he1 2 hg8 h8 fun m'' hg'' h'' => hExit _ m'' hg'' h''
                        · rw [ite_eq_right hqr] at h6 ⊢; exact hDoD m6 hg6 h6
                  · rw [ite_eq_right hch] at h5 ⊢; exact hDoD m5 hg5 h5
  exact cCall_ext_g he1 (by decide) hg0 h0 fun _ _ hg1 h1 =>
    cCall_g (hQck hlt) hg1 h1 fun ⟨ok, r, _, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢; cases ok
      · simp only [↓reduceIte] at h2 ⊢; exact hExit _ m2 hg2 h2
      · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
        by_cases hr2 : r ≠ 2#32
        · rw [ite_eq_left hr2] at h2 ⊢; exact hExit _ m2 hg2 h2
        · rw [ite_eq_right hr2] at h2 ⊢
          have hChkB : ∀ m3, sfTcGuardMem tc (rd + 1#64) maxRd nd m3 →
              cCall1 Γ₁ "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m4 =>
                if bs = 0#32 then leanTcDefEqCoreAfterBool Γ₁ rt tc t s Q1 m4
                else cCall1 Γ₁ "lk_tc_whnf" t2 i64 (tc, t, ()) (fun wtRaw =>
                  mAdoptTcRes Γ₁ rt tc wtRaw (fun ec => scopedRecDepthExit tc (fun m' => Q1 (false,
                    false, ec, ()) m'))
                    (fun wt => cCall1 Γ₁ "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m5 =>
                      if bwt ≠ 0#32 then cDec Γ₁ rt wt (scopedRecDepthExit tc (fun m' => Q1 (true,
                        true, 0#32, ()) m')) m5
                      else cDec Γ₁ rt wt (leanTcDefEqCoreAfterBool Γ₁ rt tc t s Q1) m5))) m4) m3 →
              cCall1 Γ₂ "lk_tc_is_bool_true" t1 i32 (s, ()) (fun bs m4 =>
                if bs = 0#32 then leanTcDefEqCoreAfterBool Γ₂ rt tc t s Q2 m4
                else cCall1 Γ₂ "lk_tc_whnf" t2 i64 (tc, t, ()) (fun wtRaw =>
                  mAdoptTcRes Γ₂ rt tc wtRaw (fun ec => scopedRecDepthExit tc (fun m' => Q2 (false,
                    false, ec, ()) m'))
                    (fun wt => cCall1 Γ₂ "lk_tc_is_bool_true" t1 i32 (wt, ()) (fun bwt m5 =>
                      if bwt ≠ 0#32 then cDec Γ₂ rt wt (scopedRecDepthExit tc (fun m' => Q2 (true,
                        true, 0#32, ()) m')) m5
                      else cDec Γ₂ rt wt (leanTcDefEqCoreAfterBool Γ₂ rt tc t s Q2) m5))) m4) m3 :=
            fun _ hg3 hb => cCall_ext_g he1 (by decide) hg3 hb fun ⟨bs, ⟨⟩⟩ m4 hg4 h4 => by
              dsimp only at h4 ⊢
              by_cases hbs : bs = 0#32
              · rw [ite_eq_left hbs] at h4 ⊢; exact hAfterB m4 hg4 h4
              · rw [ite_eq_right hbs] at h4 ⊢
                exact cCall_g (hW hlt) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                  mAdoptTcRes_g he1 hg5 h5 (fun _ m'' hg'' h'' => hExit _ m'' hg'' h'')
                    fun _ _ hg6 h6 => cCall_ext_g he1 (by decide) hg6 h6 fun ⟨bwt, ⟨⟩⟩ _ hg7 h7 =>
                      by
                      dsimp only at h7 ⊢
                      by_cases hbwt : bwt ≠ 0#32
                      · rw [ite_eq_left hbwt] at h7 ⊢
                        exact cCall_ext_g he1 (by decide) hg7 h7 fun _ m'' hg'' h'' =>
                          hExit _ m'' hg'' h''
                      · rw [ite_eq_right hbwt] at h7 ⊢
                        exact cCall_ext_g he1 (by decide) hg7 h7 fun _ m'' hg'' h'' =>
                          hAfterB m'' hg'' h''
          exact cCall_ext_g he1 (by decide) hg2 h2 fun ⟨hfv, ⟨⟩⟩ m3 hg3 h3 => by
            dsimp only at h3 ⊢
            by_cases hfv0 : hfv ≠ 0#32
            · rw [ite_eq_left hfv0] at h3 ⊢
              exact mRd32_g hg3 h3 fun er m4 hg4 h4 => by
                by_cases her : er ≠ 0#32
                · rw [ite_eq_left her] at h4 ⊢; exact hChkB m4 hg4 h4
                · rw [ite_eq_right her] at h4 ⊢; exact hAfterB m4 hg4 h4
            · rw [ite_eq_right hfv0] at h3 ⊢; exact hChkB m3 hg3 h3

end

#assert_std3 leanTcLazyDeltaReductionStepSpec_g
#assert_std3 leanTcLazyDeltaReductionSpec_g
#assert_std3 leanTcLazyDeltaProjReductionSpec_g
#assert_std3 leanTcIsDefEqCoreSpec_g

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundDefEq2
