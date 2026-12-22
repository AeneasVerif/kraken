/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpRecursor
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Fuel Guard-Lifting for `Recursor` Specs (`SingleFile/UnivTcStackFuelSoundRec`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) guard-preserving lifting lemmas for ALL `7` reachable `Recursor`
`lean__tc_*` CPS specifications in `lkTcFullStepEnv`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundRec

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.EngineWpCore TypeChecker.EngineWpWhnf TypeChecker.EngineWpRecursor
open TypeChecker.EngineWpFullRec SingleFile.UnivTcStackFuelSoundBase

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundRec leaked arch imports: {arch.toList}"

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


private theorem recTcFindCinfo_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : recTcFindCinfo Γ₁ tc nm k1 m)
    (hk : ∀ ci m', sfTcGuardMem tc rd maxRd nd m' → k1 ci m' → k2 ci m') :
    recTcFindCinfo Γ₂ tc nm k2 m :=
  whnfTcFindCinfo_g hext hg h hk

private theorem recNameEq_g {tc rd maxRd pool a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : recNameEq Γ₁ pool a b k1 m)
    (hk : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → k1 eq m' → k2 eq m') :
    recNameEq Γ₂ pool a b k2 m :=
  whnfNameEq_g hext hg h hk

private theorem recInferExt_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : recInferExt Γ₁ rt tc e onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ ty m', sfTcGuardMem tc rd maxRd nd m' → onO1 ty m' → onO2 ty m') :
    recInferExt Γ₂ rt tc e onE2 onO2 m :=
  cCall_g hInf hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 => mAdoptTcRes_g hext hg1 h1 hE hO

private theorem recWhnfMajor_g {tc rd maxRd rt e : BitVec 64} {nd fl : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : recWhnfMajor Γ₁ rt tc e fl onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ w m', sfTcGuardMem tc rd maxRd nd m' → onO1 w m' → onO2 w m') :
    recWhnfMajor Γ₂ rt tc e fl onE2 onO2 m := by
  dsimp only [recWhnfMajor] at h ⊢
  by_cases hf : (fl &&& 1#32) ≠ 0#32
  · rw [ite_eq_left hf] at h ⊢
    exact cCall_g hWc hg h fun ⟨raw, ⟨⟩⟩ m1 hg1 h1 => mAdoptTcRes_g hext hg1 h1 hE hO
  · rw [ite_eq_right hf] at h ⊢
    exact cCall_g hW hg h fun ⟨raw, ⟨⟩⟩ m1 hg1 h1 => mAdoptTcRes_g hext hg1 h1 hE hO

private theorem recIsDefEqExt_g {tc rd maxRd t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_def_eq" t3 [i32])
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : recIsDefEqExt Γ₁ tc t s onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ b m', sfTcGuardMem tc rd maxRd nd m' → onO1 b m' → onO2 b m') :
    recIsDefEqExt Γ₂ tc t s onE2 onO2 m :=
  cCall_g hDeq hg h fun ⟨r, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hr : r = 2#32
    · rw [ite_eq_left hr] at h1 ⊢; exact mTcErrCode_g hext hg1 h1 hE
    · rw [ite_eq_right hr] at h1 ⊢; exact hO _ m1 hg1 h1

private theorem recIsPropExt_g {tc rd maxRd e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hIp : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_prop" t2 [i32])
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : recIsPropExt Γ₁ tc e onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ b m', sfTcGuardMem tc rd maxRd nd m' → onO1 b m' → onO2 b m') :
    recIsPropExt Γ₂ tc e onE2 onO2 m :=
  cCall_g hIp hg h fun ⟨r, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hr : r = 2#32
    · rw [ite_eq_left hr] at h1 ⊢; exact mTcErrCode_g hext hg1 h1 hE
    · rw [ite_eq_right hr] at h1 ⊢; exact hO _ m1 hg1 h1

private theorem recIsInductConst_g {tc rd maxRd iv fn : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onN1 onN2 onY1 onY2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : recIsInductConst Γ₁ tc iv fn onN1 onY1 m)
    (hN : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onN1 m' → onN2 m')
    (hY : ∀ m', sfTcGuardMem tc rd maxRd nd m' → onY1 m' → onY2 m') :
    recIsInductConst Γ₂ tc iv fn onN2 onY2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨ft, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft] at h1 ⊢; exact hN m1 hg1 h1
    · rw [ite_eq_right hft] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        mTcStPool_g hg2 h2 fun _ _ _ hg3 h3 =>
        cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
        cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
        recNameEq_g hext hg5 h5 fun eq m6 hg6 h6 => by
          cases eq
          · simp only [↓reduceIte] at h6 ⊢; exact hN m6 hg6 h6
          · simp only [Bool.true_eq_false, ↓reduceIte] at h6 ⊢; exact hY m6 hg6 h6

public section

/-! ## 3. `Recursor` Specs (`reduce_recursor`, `quot_reduce_rec`, `mk_nullary_cnstr`,
`to_cnstr_when_K`, `expand_eta_struct`, `to_cnstr_when_structure`, `inductive_reduce_rec`) -/

theorem leanTcReduceRecursorSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {cr cp : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hQr : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_quot_reduce_rec" t3 tExpOE)
    (hIr : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_inductive_reduce_rec" t3bb tExpOE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcReduceRecursorSpec Γ₁ (rt, tc, e, cr, cp, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcReduceRecursorSpec Γ₂ (rt, tc, e, cr, cp, ()) m Q2 X2 :=
  mRd64_g hg h fun _ _ hg1 h1 => mRd64_g hg1 h1 fun env _ hg2 h2 => by
    by_cases henv : env ≠ 0#64
    · rw [ite_eq_left henv] at h2 ⊢
      exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨qi, ⟨⟩⟩ _ hg3 h3 => by
        dsimp only at h3 ⊢
        by_cases hqi : qi ≠ 0#32
        · rw [ite_eq_left hqi] at h3 ⊢
          exact cCall_g hQr hg3 h3 fun ⟨ok, hv, _, _, ⟨⟩⟩ m4 hg4 h4 => by
            dsimp only at h4 ⊢; cases ok
            · simp only [↓reduceIte] at h4 ⊢; exact hQ _ m4 hg4 h4
            · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢; cases hv
              · simp only [Bool.false_eq_true, ↓reduceIte] at h4 ⊢; exact cCall_g hIr hg4 h4 hQ
              · simp only [↓reduceIte] at h4 ⊢; exact hQ _ m4 hg4 h4
        · rw [ite_eq_right hqi] at h3 ⊢; exact cCall_g hIr hg3 h3 hQ
    · rw [ite_eq_right henv] at h2 ⊢; exact cCall_g hIr hg2 h2 hQ

theorem leanTcQuotReduceRecSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcQuotReduceRecSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcQuotReduceRecSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
  cCall_ext_g hext (by decide) hg1 h1 fun ⟨ft, ⟨⟩⟩ m2 hg2 h2 => by
    dsimp only at h2 ⊢
    by_cases hft : ft ≠ 4#32
    · rw [ite_eq_left hft] at h2 ⊢; exact hQ _ m2 hg2 h2
    · rw [ite_eq_right hft] at h2 ⊢
      exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        cCall_ext_g hext (by decide) hg3 h3 fun ⟨qk, ⟨⟩⟩ m4 hg4 h4 => by
          dsimp only at h4 ⊢
          by_cases hqk : qk ≠ 2#32 ∧ qk ≠ 3#32
          · rw [ite_eq_left hqk] at h4 ⊢; exact hQ _ m4 hg4 h4
          · rw [ite_eq_right hqk] at h4 ⊢
            refine collectAppArgsSpec_g hext hg4 h4 fun data sz hd m5 hg5 h5 => ?_
            have hFree : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
                cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q1 res m'') m' →
                cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q2 res m'') m' :=
              fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ m'' hg'' h'' =>
                hQ _ m'' hg'' h''
            dsimp only at h5 ⊢
            by_cases hhd : hd = 0#64
            · rw [ite_eq_left hhd] at h5 ⊢
              exact mTcFail_g hext hg5 h5 fun _ m' hg' h' => hFree _ m' hg' h'
            · rw [ite_eq_right hhd] at h5 ⊢
              by_cases hmp : (if qk = 2#32 then 5#64 else 4#64).ult sz = false
              · rw [ite_eq_left hmp] at h5 ⊢; exact hFree _ m5 hg5 h5
              · rw [ite_eq_right hmp] at h5 ⊢
                exact mRd64_g hg5 h5 fun _ _ hg6 h6 =>
                  cCall_g hW hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                  mAdoptTcRes_g hext hg7 h7 (fun _ m' hg' h' => hFree _ m' hg' h')
                    fun mk _ hg8 h8 => by
                      have hDF : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
                          cDec Γ₁ rt mk (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ())
                            (fun m'' => Q1 res m'')) m' →
                          cDec Γ₂ rt mk (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ())
                            (fun m'' => Q2 res m'')) m' := fun _ _ hg' hd' =>
                        cCall_ext_g hext (by decide) hg' hd' fun _ m'' hg'' h'' =>
                          hFree _ m'' hg'' h''
                      exact cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                        cCall_ext_g hext (by decide) hg9 h9 fun ⟨mt, ⟨⟩⟩ mA hgA hA => by
                          dsimp only at hA ⊢
                          by_cases hmt : mt ≠ 4#32
                          · rw [ite_eq_left hmt] at hA ⊢; exact hDF _ mA hgA hA
                          · rw [ite_eq_right hmt] at hA ⊢
                            exact cCall_ext_g hext (by decide) hgA hA fun ⟨_, ⟨⟩⟩ _ hgB hB =>
                              cCall_ext_g hext (by decide) hgB hB fun ⟨mq, ⟨⟩⟩ mC hgC hC => by
                                dsimp only at hC ⊢
                                by_cases hmq : mq ≠ 1#32
                                · rw [ite_eq_left hmq] at hC ⊢; exact hDF _ mC hgC hC
                                · rw [ite_eq_right hmq] at hC ⊢
                                  exact cCall_ext_g hext (by decide) hgC hC fun ⟨ma,
                                    ⟨⟩⟩ mD hgD hD => by
                                    dsimp only at hD ⊢
                                    by_cases hma : ma ≠ 3#64
                                    · rw [ite_eq_left hma] at hD ⊢; exact hDF _ mD hgD hD
                                    · rw [ite_eq_right hma] at hD ⊢
                                      exact mRd64_g hgD hD fun _ _ hgE hE =>
                                        cCall_ext_g hext (by decide) hgE hE fun ⟨_, ⟨⟩⟩ _ hgF hF =>
                                        cCall_ext_g hext (by decide) hgF hF fun _ _ hgG hG =>
                                        cCall_ext_g hext (by decide) hgG hG fun _ _ hgH hH =>
                                        cCall_ext_g hext (by decide) hgH hH fun ⟨_, ⟨⟩⟩ _ hgI hI =>
                                        mAdoptExpr_g hext hgI hI (fun _ m' hg' h' =>
                                          hDF _ m' hg' h')
                                          fun _ mJ hgJ hJ => by
                                            by_cases hea :
                                                ((if qk = 2#32 then 5#64 else
                                                  4#64) + 1#64).ult sz = true
                                            · rw [ite_eq_left hea] at hJ ⊢
                                              exact cCall_ext_g hext (by decide) hgJ hJ
                                                fun ⟨r2, ⟨⟩⟩ mK hgK hK => by
                                                  dsimp only at hK ⊢
                                                  by_cases hr2 : r2 = 0#64
                                                  · rw [ite_eq_left hr2] at hK ⊢
                                                    exact mTcFail_g hext hgK hK fun _ _ hgL hL =>
                                                      cCall_ext_g hext (by decide) hgL hL
                                                        fun _ m' hg' h' => hDF _ m' hg' h'
                                                  · rw [ite_eq_right hr2] at hK ⊢
                                                    exact cCall_ext_g hext (by decide) hgK hK
                                                      fun _ m' hg' h' => hDF _ m' hg' h'
                                            · rw [ite_eq_right hea] at hJ ⊢; exact hDF _ mJ hgJ hJ

theorem leanTcMkNullaryCnstrSpec_g {tc rd maxRd rt iv ty np : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcMkNullaryCnstrSpec Γ₁ (rt, tc, iv, ty, np, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcMkNullaryCnstrSpec Γ₂ (rt, tc, iv, ty, np, ()) m Q2 X2 := by
  dsimp only [leanTcMkNullaryCnstrSpec] at h ⊢
  refine collectAppArgsSpec_g hext hg h fun data sz d m1 hg1 h1 => ?_
  have hFree : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
      cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q1 res m'') m' →
      cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q2 res m'') m' :=
    fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
  by_cases hd0 : d = 0#64
  · rw [ite_eq_left hd0] at h1 ⊢; exact mTcFail_g hext hg1 h1 fun _ m' hg' h' => hFree _ m' hg' h'
  · rw [ite_eq_right hd0] at h1 ⊢
    exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨dt, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases hdt : dt ≠ 4#32
      · rw [ite_eq_left hdt] at h2 ⊢; exact hFree _ m2 hg2 h2
      · rw [ite_eq_right hdt] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨ctors, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases hct : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hct] at h3 ⊢; exact hFree _ m3 hg3 h3
          · rw [ite_eq_right hct] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
              cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
              cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
              cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
              mAdoptExpr_g hext hg8 h8 (fun _ m' hg' h' => hFree _ m' hg' h') fun _ _ hg9 h9 =>
                cCall_ext_g hext (by decide) hg9 h9 fun ⟨r, ⟨⟩⟩ _ hgA hA => by
                  dsimp only at hA ⊢
                  by_cases hr : r = 0#64
                  · rw [ite_eq_left hr] at hA ⊢
                    exact mTcFail_g hext hgA hA fun _ _ hgB hB =>
                      cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' => hFree _ m' hg' h'
                  · rw [ite_eq_right hr] at hA ⊢
                    exact cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hFree _ m' hg' h'

theorem leanTcToCnstrWhenKSpec_g {tc rd maxRd rt iv np e : BitVec 64} {nd fl : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hNc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_mk_nullary_cnstr" t5 tExpOE)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_def_eq" t3 [i32])
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcToCnstrWhenKSpec Γ₁ (rt, tc, iv, np, e, fl, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcToCnstrWhenKSpec Γ₂ (rt, tc, iv, np, e, fl, ()) m Q2 X2 :=
  recInferExt_g hext hInf hg h (fun _ m' hg' h' => hQ _ m' hg' h') fun eTy _ hg1 h1 =>
  recWhnfMajor_g hext hWc hW hg1 h1
    (fun _ _ hg2 h2 => cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h')
    fun appType _ hg2 h2 => by
      have hRetOrig : ∀ m', sfTcGuardMem tc rd maxRd nd m' →
          cInc Γ₁ e (cDec Γ₁ rt appType (cDec Γ₁ rt eTy (fun m'' => Q1 (true, e, 0#32,
            ()) m''))) m' →
          cInc Γ₂ e (cDec Γ₂ rt appType (cDec Γ₂ rt eTy (fun m'' => Q2 (true, e, 0#32,
            ()) m''))) m' :=
        fun _ hg' hr => cCall_ext_g hext (by decide) hg' hr fun _ _ hg3 h3 =>
          cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
          cCall_ext_g hext (by decide) hg4 h4 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        recIsInductConst_g hext hg3 h3 hRetOrig fun _ hg4 h4 =>
        cCall_g hNc hg4 h4 fun ⟨ok, hasV, _, _, ⟨⟩⟩ _ hg5 h5 => by
          dsimp only at h5 ⊢; cases ok
          · simp only [↓reduceIte] at h5 ⊢
            exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
              cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
          · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢; cases hasV
            · simp only [↓reduceIte] at h5 ⊢; exact hRetOrig _ hg5 h5
            · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
              exact recInferExt_g hext hInf hg5 h5
                (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                  cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                  cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hQ _ m' hg' h')
                fun _ _ hg6 h6 => recIsDefEqExt_g hext hDeq hg6 h6
                  (fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                    cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                    cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                    cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h')
                  fun deq _ hg7 h7 => by
                    cases deq
                    · simp only [↓reduceIte] at h7 ⊢
                      exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                        cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                        cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                        cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                        cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' => hQ _ m' hg' h'
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢
                      exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                        cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                        cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcExpandEtaStructSpec_g {tc rd maxRd rt iv eType e : BitVec 64} {nd : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcExpandEtaStructSpec Γ₁ (rt, tc, iv, eType, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcExpandEtaStructSpec Γ₂ (rt, tc, iv, eType, e, ()) m Q2 X2 := by
  have hLoop : ∀ iName data rem i res m0, sfTcGuardMem tc rd maxRd nd m0 →
      recExpandEtaLoop Γ₁ rt tc iName e data Q1 rem i res m0 →
      recExpandEtaLoop Γ₂ rt tc iName e data Q2 rem i res m0 := by
    intro iName data rem; induction rem with
    | zero =>
      intro _ _ _ hg0 h0
      exact cCall_ext_g hext (by decide) hg0 h0 fun _ _ hg1 h1 =>
        cCall_ext_g hext (by decide) hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'
    | succ rem ih =>
      intro i res _ hg0 h0
      exact cCall_ext_g hext (by decide) hg0 h0 fun _ _ hg1 h1 =>
        cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
        cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
        mAdoptExpr_g hext hg4 h4
          (fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
            cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
            cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' => hQ _ m' hg' h')
          fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun ⟨nxt, ⟨⟩⟩ _ hg6 h6 => by
            dsimp only at h6 ⊢
            by_cases hn : nxt = 0#64
            · rw [ite_eq_left hn] at h6 ⊢
              exact mTcFail_g hext hg6 h6 fun _ _ hg7 h7 =>
                cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hQ _ m' hg' h'
            · rw [ite_eq_right hn] at h6 ⊢
              exact cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                cCall_ext_g hext (by decide) hg7 h7 fun _ m8 hg8 h8 => ih (i + 1#64) nxt m8 hg8 h8
  dsimp only [leanTcExpandEtaStructSpec] at h ⊢
  refine collectAppArgsSpec_g hext hg h fun data sz ind m1 hg1 h1 => ?_
  have hFree : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
      cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q1 res m'') m' →
      cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q2 res m'') m' :=
    fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
  have hRetO : ∀ m', sfTcGuardMem tc rd maxRd nd m' →
      cInc Γ₁ e (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q1 (true, e, 0#32, ()) m'')) m' →
      cInc Γ₂ e (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ())
        (fun m'' => Q2 (true, e, 0#32, ()) m'')) m' :=
    fun _ hg' hi => cCall_ext_g hext (by decide) hg' hi fun _ m'' hg'' h'' => hFree _ m'' hg'' h''
  dsimp only [recEtaAfterCollect] at h1 ⊢
  by_cases hind : ind = 0#64
  · rw [ite_eq_left hind] at h1 ⊢; exact mTcFail_g hext hg1 h1 fun _ m' hg' h' => hFree _ m' hg' h'
  · rw [ite_eq_right hind] at h1 ⊢
    exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨it, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases hit : it ≠ 4#32
      · rw [ite_eq_left hit] at h2 ⊢; exact hRetO m2 hg2 h2
      · rw [ite_eq_right hit] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨ctors, ⟨⟩⟩ m3 hg3 h3 => by
          dsimp only at h3 ⊢
          by_cases hct : ctors = 0#64 ∨ (ctors &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hct] at h3 ⊢; exact hRetO m3 hg3 h3
          · rw [ite_eq_right hct] at h3 ⊢
            exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
              recTcFindCinfo_g hext hg4 h4 fun ctorCi m5 hg5 h5 => by
                dsimp only [recEtaAfterCtorCi] at h5 ⊢
                by_cases hci : ctorCi = 0#64
                · rw [ite_eq_left hci] at h5 ⊢
                  exact mTcFail_g hext hg5 h5 fun _ m' hg' h' => hFree _ m' hg' h'
                · rw [ite_eq_right hci] at h5 ⊢
                  exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨isC, ⟨⟩⟩ m6 hg6 h6 => by
                    dsimp only at h6 ⊢
                    by_cases hisc : isC = 0#32
                    · rw [ite_eq_left hisc] at h6 ⊢; exact hRetO m6 hg6 h6
                    · rw [ite_eq_right hisc] at h6 ⊢
                      exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                        cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                        cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                        cCall_ext_g hext (by decide) hgA hA fun ⟨nf, ⟨⟩⟩ _ hgB hB =>
                        cCall_ext_g hext (by decide) hgB hB fun ⟨iName, ⟨⟩⟩ _ hgC hC =>
                        cCall_ext_g hext (by decide) hgC hC fun ⟨_, ⟨⟩⟩ _ hgD hD =>
                        cCall_ext_g hext (by decide) hgD hD fun _ _ hgE hE =>
                        cCall_ext_g hext (by decide) hgE hE fun _ _ hgF hF =>
                        cCall_ext_g hext (by decide) hgF hF fun ⟨_, ⟨⟩⟩ _ hgG hG =>
                        mAdoptExpr_g hext hgG hG (fun _ m' hg' h' => hFree _ m' hg' h')
                          fun _ _ hgH hH =>
                            cCall_ext_g hext (by decide) hgH hH fun ⟨_, ⟨⟩⟩ _ hgI hI =>
                            mAdoptExpr_g hext hgI hI
                              (fun _ _ hgJ hJ => cCall_ext_g hext (by decide) hgJ hJ
                                fun _ m' hg' h' => hFree _ m' hg' h')
                              fun res0 mJ hgJ hJ => hLoop iName data nf.toNat 0#64 res0 mJ hgJ hJ

/-- Under `sfGuardExtOk` (`noEta`: `lk_induct_val_has_eta = 0#32`),
`lean__tc_to_cnstr_when_structure`
returns `e` immediately without even invoking internal callees! -/
theorem leanTcToCnstrWhenStructureSpec_g {tc rd maxRd rt iv e : BitVec 64} {nd fl : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcToCnstrWhenStructureSpec Γ₁ (rt, tc, iv, e, fl, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcToCnstrWhenStructureSpec Γ₂ (rt, tc, iv, e, fl, ()) m Q2 X2 := by
  obtain ⟨P, hP, hcont⟩ := h
  refine ⟨fun r m1 => sfTcGuardMem tc rd maxRd nd m1 ∧ r.1 = 0#32 ∧ P r m1,
    hext.2.2.2.2.2.1 iv m P hg hP, fun ⟨heta, ⟨⟩⟩ m1 ⟨hg1, hzero, hp1⟩ => ?_⟩
  have h1 := hcont (heta, ()) m1 hp1; dsimp only at h1 ⊢
  rw [ite_eq_left hzero] at h1 ⊢
  exact cCall_ext_g hext (by decide) hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcInductiveReduceRecSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32}
    {cr cp : Bool} {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64}
    {Q1 Q2 : Post tExpOE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hK : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_to_cnstr_when_K" recT5i tExpE)
    (hSt : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_to_cnstr_when_structure" recT4i tExpE)
    (hInf : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_infer" t2 t1)
    (hIp : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_prop" t2 [i32])
    (hWc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf_core" t2ii t1)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInductiveReduceRecSpec Γ₁ (rt, tc, e, cr, cp, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInductiveReduceRecSpec Γ₂ (rt, tc, e, cr, cp, ()) m Q2 X2 := by
  have hAfterRhs : ∀ recVal recData recSz majorIdx major majData majSz ruleNf rhs0 m0,
      sfTcGuardMem tc rd maxRd nd m0 →
      recIndAfterRhs Γ₁ rt tc recVal recData recSz majorIdx major majData majSz ruleNf rhs0 Q1 m0 →
      recIndAfterRhs Γ₂ rt tc recVal recData recSz majorIdx major majData majSz ruleNf rhs0 Q2 m0 :=
    fun _ recData recSz majorIdx major majData _ _ _ _ hg0 h0 => by
      have hFreeAll : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
          cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, majData, ()) (cDec Γ₁ rt major
            (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, recData, ()) (fun m'' => Q1 res m''))) m' →
          cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, majData, ()) (cDec Γ₂ rt major
            (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, recData, ()) (fun m'' => Q2 res m''))) m' :=
        fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
          cCall_ext_g hext (by decide) hg2 h2 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
        cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
        cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
        cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
        cCall_ext_g hext (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
        cCall_ext_g hext (by decide) hg6 h6 fun ⟨r1, ⟨⟩⟩ _ hg7 h7 => by
          dsimp only at h7 ⊢
          by_cases hr1 : r1 = 0#64
          · rw [ite_eq_left hr1] at h7 ⊢
            exact mTcFail_g hext hg7 h7 fun _ _ hg8 h8 =>
              cCall_ext_g hext (by decide) hg8 h8 fun _ m' hg' h' => hFreeAll _ m' hg' h'
          · rw [ite_eq_right hr1] at h7 ⊢
            exact cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
              cCall_ext_g hext (by decide) hg8 h8 fun ⟨r2, ⟨⟩⟩ _ hg9 h9 => by
                dsimp only at h9 ⊢
                by_cases hr2 : r2 = 0#64
                · rw [ite_eq_left hr2] at h9 ⊢
                  exact mTcFail_g hext hg9 h9 fun _ _ hgA hA =>
                    cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' => hFreeAll _ m' hg' h'
                · rw [ite_eq_right hr2] at h9 ⊢
                  exact cCall_ext_g hext (by decide) hg9 h9 fun _ mA hgA hA => by
                    by_cases hlt : (majorIdx + 1#64).ult recSz = true
                    · rw [ite_eq_left hlt] at hA ⊢
                      exact cCall_ext_g hext (by decide) hgA hA fun ⟨r3, ⟨⟩⟩ _ hgB hB => by
                        dsimp only at hB ⊢
                        by_cases hr3 : r3 = 0#64
                        · rw [ite_eq_left hr3] at hB ⊢
                          exact mTcFail_g hext hgB hB fun _ _ hgC hC =>
                            cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                              hFreeAll _ m' hg' h'
                        · rw [ite_eq_right hr3] at hB ⊢
                          exact cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' =>
                            hFreeAll _ m' hg' h'
                    · rw [ite_eq_right hlt] at hA ⊢; exact hFreeAll _ mA hgA hA
  have hAfterNorm : ∀ recFn recInfo recVal recData recSz majorIdx major m0,
      sfTcGuardMem tc rd maxRd nd m0 →
      recIndAfterNorm Γ₁ rt tc recFn recInfo recVal recData recSz majorIdx major Q1 m0 →
      recIndAfterNorm Γ₂ rt tc recFn recInfo recVal recData recSz majorIdx major Q2 m0 :=
    fun recFn recInfo recVal recData recSz majorIdx major _ hg0 h0 =>
      cCall_ext_g hext (by decide) hg0 h0 fun ⟨rule, ⟨⟩⟩ _ hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases hr : rule = 0#64
        · rw [ite_eq_left hr] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'
        · rw [ite_eq_right hr] at h1 ⊢
          refine collectAppArgsSpec_g hext hg1 h1 fun majData majSz majHd m2 hg2 h2 => ?_
          have hFreeAll : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
              cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, majData, ()) (cDec Γ₁ rt major
                (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, recData, ()) (fun m'' => Q1 res m''))) m' →
              cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, majData, ()) (cDec Γ₂ rt major
                (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, recData, ()) (fun m'' => Q2 res m''))) m' :=
            fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ _ hg3 h3 =>
              cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
              cCall_ext_g hext (by decide) hg4 h4 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
          dsimp only [recIndAfterMajorArgs] at h2 ⊢
          by_cases hmh : majHd = 0#64
          · rw [ite_eq_left hmh] at h2 ⊢
            exact mTcFail_g hext hg2 h2 fun _ m' hg' h' => hFreeAll _ m' hg' h'
          · rw [ite_eq_right hmh] at h2 ⊢
            exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
              cCall_ext_g hext (by decide) hg3 h3 fun ⟨ruleNf, ⟨⟩⟩ m4 hg4 h4 => by
                dsimp only at h4 ⊢
                by_cases hlt : majSz.ult ruleNf = true
                · rw [ite_eq_left hlt] at h4 ⊢; exact hFreeAll _ m4 hg4 h4
                · rw [ite_eq_right hlt] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                    cCall_ext_g hext (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun ⟨usLen, ⟨⟩⟩ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun ⟨lpsLen, ⟨⟩⟩ m8 hg8 h8 => by
                      dsimp only at h8 ⊢
                      by_cases hlen : usLen ≠ lpsLen
                      · rw [ite_eq_left hlen] at h8 ⊢; exact hFreeAll _ m8 hg8 h8
                      · rw [ite_eq_right hlen] at h8 ⊢
                        exact mTcStPool_g hg8 h8 fun _ _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                          cCall_ext_g hext (by decide) hgA hA fun ⟨_, ⟨⟩⟩ _ hgB hB =>
                          mAdoptExpr_g hext hgB hB (fun _ m' hg' h' => hFreeAll _ m' hg' h')
                            fun rhs0 mC hgC hC =>
                              hAfterRhs recVal recData recSz majorIdx major majData majSz
                                ruleNf rhs0 mC hgC hC
  have hAfterWhnf : ∀ recFn recInfo recVal inductVal recData recSz majorIdx flags major m0,
      sfTcGuardMem tc rd maxRd nd m0 →
      recIndAfterWhnf Γ₁ rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags major Q1
        m0 →
      recIndAfterWhnf Γ₂ rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags major Q2
        m0 :=
    fun recFn recInfo recVal _ recData recSz majorIdx _ major _ hg0 h0 => by
      have hFM : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
          cDec Γ₁ rt major (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, recData, ())
            (fun m'' => Q1 res m'')) m' →
          cDec Γ₂ rt major (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, recData, ())
            (fun m'' => Q2 res m'')) m' := fun _ _ hg' hf =>
        cCall_ext_g hext (by decide) hg' hf fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨mt, ⟨⟩⟩ _ hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases hmt : mt = 9#32
        · rw [ite_eq_left hmt] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨lt, ⟨⟩⟩ _ hg3 h3 => by
              dsimp only at h3 ⊢
              by_cases hlt : lt = 0#32
              · rw [ite_eq_left hlt] at h3 ⊢
                exact mTcStPool_g hg3 h3 fun _ _ _ hg4 h4 =>
                  cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                  mAdoptExpr_g hext hg5 h5 (fun _ m' hg' h' => hFM _ m' hg' h') fun nc _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ m8 hg8 h8 =>
                      hAfterNorm recFn recInfo recVal recData recSz majorIdx nc m8 hg8 h8
              · rw [ite_eq_right hlt] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
                  mAdoptExpr_g hext hg4 h4 (fun _ m' hg' h' => hFM _ m' hg' h') fun _ _ hg5 h5 =>
                    recWhnfMajor_g hext hWc hW hg5 h5
                      (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' =>
                        hFM _ m' hg' h')
                      fun wsc _ hg6 h6 =>
                        cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                        cCall_ext_g hext (by decide) hg8 h8 fun _ m9 hg9 h9 =>
                          hAfterNorm recFn recInfo recVal recData recSz majorIdx wsc m9 hg9 h9
        · rw [ite_eq_right hmt] at h1 ⊢
          exact cCall_g hSt hg1 h1 fun ⟨ok, sm, _, ⟨⟩⟩ m2 hg2 h2 => by
            dsimp only at h2 ⊢; cases ok
            · simp only [↓reduceIte] at h2 ⊢; exact hFM _ m2 hg2 h2
            · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
              exact cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
                cCall_ext_g hext (by decide) hg3 h3 fun _ m4 hg4 h4 =>
                  hAfterNorm recFn recInfo recVal recData recSz majorIdx sm m4 hg4 h4
  have hAfterK : ∀ recFn recInfo recVal inductVal recData recSz majorIdx flags major m0,
      sfTcGuardMem tc rd maxRd nd m0 →
      recIndAfterK Γ₁ rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags major Q1 m0
        →
      recIndAfterK Γ₂ rt tc recFn recInfo recVal inductVal recData recSz majorIdx flags major Q2 m0
        :=
    fun recFn recInfo recVal inductVal recData recSz majorIdx flags major _ hg0 h0 => by
      have hFM : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
          cDec Γ₁ rt major (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, recData, ())
            (fun m'' => Q1 res m'')) m' →
          cDec Γ₂ rt major (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, recData, ())
            (fun m'' => Q2 res m'')) m' := fun _ _ hg' hf =>
        cCall_ext_g hext (by decide) hg' hf fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
      exact recInferExt_g hext hInf hg0 h0 (fun _ m' hg' h' => hFM _ m' hg' h') fun _ _ hg1 h1 =>
        recIsPropExt_g hext hIp hg1 h1
          (fun _ _ hg2 h2 => cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hFM _ m' hg' h')
          fun isP _ hg2 h2 => by
            cases isP
            · simp only [↓reduceIte] at h2 ⊢
              exact recWhnfMajor_g hext hWc hW hg2 h2
                (fun _ _ hg3 h3 => cCall_ext_g hext (by decide) hg3 h3 fun _ m' hg' h' =>
                  hFM _ m' hg' h')
                fun wm _ hg3 h3 =>
                  cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
                  cCall_ext_g hext (by decide) hg4 h4 fun _ _ hg5 h5 =>
                  cCall_ext_g hext (by decide) hg5 h5 fun _ m6 hg6 h6 =>
                    hAfterWhnf recFn recInfo recVal inductVal recData recSz majorIdx flags wm m6
                      hg6 h6
            · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
              exact cCall_ext_g hext (by decide) hg2 h2 fun _ m3 hg3 h3 =>
                hAfterWhnf recFn recInfo recVal inductVal recData recSz majorIdx flags major m3 hg3
                  h3
  exact cCall_ext_g hext (by decide) hg h fun ⟨recFn, ⟨⟩⟩ _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨ft, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases hft : ft ≠ 4#32
      · rw [ite_eq_left hft] at h2 ⊢; exact hQ _ m2 hg2 h2
      · rw [ite_eq_right hft] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          recTcFindCinfo_g hext hg3 h3 fun recInfo m4 hg4 h4 => by
            dsimp only [recIndAfterRecInfo] at h4 ⊢
            by_cases hri : recInfo = 0#64
            · rw [ite_eq_left hri] at h4 ⊢; exact hQ _ m4 hg4 h4
            · rw [ite_eq_right hri] at h4 ⊢
              exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨isRec, ⟨⟩⟩ m5 hg5 h5 => by
                dsimp only at h5 ⊢
                by_cases hir : isRec = 0#32
                · rw [ite_eq_left hir] at h5 ⊢; exact hQ _ m5 hg5 h5
                · rw [ite_eq_right hir] at h5 ⊢
                  exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨recVal, ⟨⟩⟩ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun ⟨rules, ⟨⟩⟩ m7 hg7 h7 => by
                      dsimp only at h7 ⊢
                      by_cases hru : rules = 0#64 ∨ (rules &&& 1#64) ≠ 0#64
                      · rw [ite_eq_left hru] at h7 ⊢; exact hQ _ m7 hg7 h7
                      · rw [ite_eq_right hru] at h7 ⊢
                        exact cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                          recTcFindCinfo_g hext hg8 h8 fun indCi m9 hg9 h9 => by
                            dsimp only [recIndAfterIndCi] at h9 ⊢
                            by_cases hic : indCi = 0#64
                            · rw [ite_eq_left hic] at h9 ⊢; exact hQ _ m9 hg9 h9
                            · rw [ite_eq_right hic] at h9 ⊢
                              exact cCall_ext_g hext (by decide) hg9 h9 fun ⟨isInd,
                                ⟨⟩⟩ mA hgA hA => by
                                dsimp only at hA ⊢
                                by_cases hii : isInd = 0#32
                                · rw [ite_eq_left hii] at hA ⊢; exact hQ _ mA hgA hA
                                · rw [ite_eq_right hii] at hA ⊢
                                  exact cCall_ext_g hext (by decide) hgA hA fun ⟨inductVal,
                                    ⟨⟩⟩ _ hgB hB =>
                                    cCall_ext_g hext (by decide) hgB hB fun ⟨hle, ⟨⟩⟩ mC hgC hC =>
                                      by
                                      dsimp only at hC ⊢
                                      by_cases hle0 : hle = 0#32
                                      · rw [ite_eq_left hle0] at hC ⊢; exact hQ _ mC hgC hC
                                      · rw [ite_eq_right hle0] at hC ⊢
                                        refine collectAppArgsSpec_g hext hgC hC
                                          fun recData recSz recHd mD hgD hD => ?_
                                        have hFR : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
                                            cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, recData, ())
                                              (fun m'' => Q1 res m'') m' →
                                            cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, recData, ())
                                              (fun m'' => Q2 res m'') m' :=
                                          fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf
                                            fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
                                        dsimp only [recIndAfterRecArgs] at hD ⊢
                                        by_cases hrh : recHd = 0#64
                                        · rw [ite_eq_left hrh] at hD ⊢
                                          exact mTcFail_g hext hgD hD fun _ m' hg' h' =>
                                            hFR _ m' hg' h'
                                        · rw [ite_eq_right hrh] at hD ⊢
                                          exact cCall_ext_g hext (by decide) hgD hD
                                            fun ⟨majorIdx, ⟨⟩⟩ mE hgE hE => by
                                              dsimp only at hE ⊢
                                              by_cases hmi : majorIdx.ult recSz = false
                                              · rw [ite_eq_left hmi] at hE ⊢; exact hFR _ mE hgE hE
                                              · rw [ite_eq_right hmi] at hE ⊢
                                                exact mRd64_g hgE hE fun maj0 _ hgF hF =>
                                                  cCall_ext_g hext (by decide) hgF hF
                                                    fun _ _ hgG hG =>
                                                  cCall_ext_g hext (by decide) hgG hG
                                                    fun ⟨isK, ⟨⟩⟩ mH hgH hH => by
                                                      dsimp only at hH ⊢
                                                      by_cases hk0 : isK ≠ 0#32
                                                      · rw [ite_eq_left hk0] at hH ⊢
                                                        exact cCall_ext_g hext (by decide) hgH hH
                                                          fun ⟨_, ⟨⟩⟩ _ hgI hI =>
                                                          cCall_ext_g hext (by decide) hgI hI
                                                          fun ⟨_, ⟨⟩⟩ _ hgJ hJ =>
                                                          cCall_g hK hgJ hJ fun ⟨ok, mkV, _,
                                                            ⟨⟩⟩ _ hgK hK' => by
                                                            dsimp only at hK' ⊢; cases ok
                                                            · simp only [↓reduceIte] at hK' ⊢
                                                              exact cCall_ext_g hext (by
                                                                decide) hgK hK'
                                                                fun _ m' hg' h' => hFR _ m' hg' h'
                                                            · simp only [Bool.true_eq_false,
                                                              ↓reduceIte] at hK' ⊢
                                                              exact cCall_ext_g hext (by
                                                                decide) hgK hK'
                                                                fun _ _ hgL hL =>
                                                                cCall_ext_g hext (by decide) hgL hL
                                                                fun _ mM hgM hM =>
                                                                  hAfterK recFn recInfo recVal
                                                                    inductVal
                                                                    recData recSz majorIdx
                                                                    (recPackCheap cr cp) mkV mM hgM
                                                                      hM
                                                      · rw [ite_eq_right hk0] at hH ⊢
                                                        exact hAfterK recFn recInfo recVal inductVal
                                                          recData recSz majorIdx
                                                          (recPackCheap cr cp) maj0 mH hgH hH

end

#assert_std3 leanTcReduceRecursorSpec_g
#assert_std3 leanTcQuotReduceRecSpec_g
#assert_std3 leanTcMkNullaryCnstrSpec_g
#assert_std3 leanTcToCnstrWhenKSpec_g
#assert_std3 leanTcExpandEtaStructSpec_g
#assert_std3 leanTcToCnstrWhenStructureSpec_g
#assert_std3 leanTcInductiveReduceRecSpec_g

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundRec
