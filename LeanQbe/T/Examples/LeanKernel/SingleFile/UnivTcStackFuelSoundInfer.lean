/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundBase
public import LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpInfer
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Stack-Fuel Guard-Lifting for `Infer` Specs
(`SingleFile/UnivTcStackFuelSoundInfer`)

Architecture-free (`0` ISA imports `#eval` guard, `0` `@[extern]`, `0` `unsafe`, `0`
`maxHeartbeats`, `<= std3`, `100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`,
`0` new open hypothesis structures) guard-preserving lifting lemmas for ALL `11` reachable `Infer`
`lean__tc_*` CPS specifications in `lkTcFullStepEnv`:
- Cut entry #2: `lean__tc_infer_type_core` (`ScopedRecDepth`: `rd ↦ rd + 1 ↦ rd`).
- `lean__tc_{infer_fvar,infer_lit,infer_constant,infer,check,infer_lambda,infer_pi,infer_app,
  infer_let,infer_proj}` (tracking `sfVecDisjGuard` across `inferObjVecPush` and disjoint TC field
  writes at `tc + 8, tc + 16, tc + 36, tc + 40`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundInfer

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Native LeanQbe.T.Examples.LeanKernel
open TypeChecker.EngineWpCore TypeChecker.EngineWpInfer TypeChecker.EngineWpFullRec
open SingleFile.UnivTcStackFuelSoundBase

#eval show Lean.CoreM Unit from do
  let arch := (← Lean.getEnv).allImportedModuleNames.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStackFuelSoundInfer leaked arch imports: {arch.toList}"

private theorem inferWr32_disj_g {tc rd maxRd a : BitVec 64} {nd v : BitVec 32}
    {k1 k2 : Mem 64 → Prop} {m : Mem 64} (hdisj : sfDisjGuard32 tc a)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferWr32 a v k1 m)
    (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    inferWr32 a v k2 m := by
  obtain ⟨old, R, hm, hupd⟩ := h
  obtain ⟨R', hm', hpost⟩ := sfTcGuardMem_upd32_disj (v := v) hdisj hg hm
  exact ⟨old, R', hm', fun m' h' => let ⟨hR, hg'⟩ := hpost m' h'; hk m' hg' (hupd m' hR)⟩

private theorem inferUpd32_disj_g {tc rd maxRd a : BitVec 64} {nd : BitVec 32}
    {f : BitVec 32 → BitVec 32} {k1 k2 : BitVec 32 → Mem 64 → Prop} {m : Mem 64}
    (hdisj : sfDisjGuard32 tc a) (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferUpd32 a f k1 m)
    (hk : ∀ old m', sfTcGuardMem tc rd maxRd nd m' → k1 old m' → k2 old m') :
    inferUpd32 a f k2 m := by
  obtain ⟨old, R, hm, hupd⟩ := h
  obtain ⟨R', hm', hpost⟩ := sfTcGuardMem_upd32_disj (v := f old) hdisj hg hm
  exact ⟨old, R', hm', fun m' h' => let ⟨hR, hg'⟩ := hpost m' h'; hk old m' hg' (hupd m' hR)⟩

private theorem inferLctxSave_g {tc rd maxRd : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 64 → BitVec 64 → Mem 64 → Prop}
    {m : Mem 64} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferLctxSave Γ₁ tc k1 m)
    (hk : ∀ sh sn m', sfTcGuardMem tc rd maxRd nd m' → k1 sh sn m' → k2 sh sn m') :
    inferLctxSave Γ₂ tc k2 m :=
  mRd64_g hg h fun sh _ hg1 h1 => mRd64_g hg1 h1 fun sn _ hg2 h2 =>
    cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hk sh sn m' hg' h'

private theorem inferLctxRestore_g {tc rd maxRd rt sh sn : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : inferLctxRestore Γ₁ rt tc sh sn k1 m)
    (hk : ∀ m', sfTcGuardMem tc rd maxRd nd m' → k1 m' → k2 m') :
    inferLctxRestore Γ₂ rt tc sh sn k2 m :=
  mScopedLctxExit_g hext hg h hk

private theorem inferObjVecPush_g {tc rd maxRd rt data sz cap o : BitVec 64} {nd : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env}
    {onF1 onF2 onO1 onO2 : BitVec 64 → BitVec 64 → BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (hvec : sfVecDisjGuard tc data sz cap) (h : inferObjVecPush Γ₁ rt data sz cap o onF1 onO1 m)
    (hF : ∀ d s c m', sfTcGuardMem tc rd maxRd nd m' → sfVecDisjGuard tc d s c →
      onF1 d s c m' → onF2 d s c m')
    (hO : ∀ d s c m', sfTcGuardMem tc rd maxRd nd m' → sfVecDisjGuard tc d s c →
      onO1 d s c m' → onO2 d s c m') :
    inferObjVecPush Γ₂ rt data sz cap o onF2 onO2 m := by
  dsimp only [inferObjVecPush] at h ⊢
  have hStore : ∀ d c m1, sfTcGuardMem tc rd maxRd nd m1 → sfVecDisjGuard tc d sz c →
      sz.ult c = true →
      mWr64 (d + sz * 8#64) o (onO1 d (sz + 1#64) c) m1 →
      mWr64 (d + sz * 8#64) o (onO2 d (sz + 1#64) c) m1 := fun d c m1 hg1 hv1 hlt hs => by
    have hltNat : sz.toNat < c.toNat := by simpa [BitVec.ult] using hlt
    have hs1 : (sz + 1#64).toNat = sz.toNat + 1 := by
      have := c.isLt; rw [BitVec.toNat_add]; simp; omega
    have hv' : sfVecDisjGuard tc d (sz + 1#64) c := ⟨by omega, hv1.2.1, hv1.2.2⟩
    exact mWr64_disj_g (hv1.2.2 sz hlt) hg1 hs fun m2 hg2 h2 => hO d (sz + 1#64) c m2 hg2 hv' h2
  by_cases hsc : sz = cap
  · rw [ite_eq_left hsc] at h ⊢
    have hcapMax : cap.toNat < 2 ^ 64 - 1 := by
      have hne := hvec.2.1; have hlt := cap.isLt
      have : cap.toNat ≠ 2 ^ 64 - 1 := fun heq => hne (BitVec.eq_of_toNat_eq heq)
      omega
    have hwant : (sz + 1#64).toNat = cap.toNat + 1 := by
      rw [hsc, BitVec.toNat_add]; simp; omega
    have hule : (sz + 1#64).ule cap = false := by
      simp only [BitVec.ule, decide_eq_false_iff_not]; omega
    rw [ite_eq_right (by simp [hule])] at h ⊢
    obtain ⟨P, hP, hcont⟩ := h
    refine ⟨fun r m1 => sfTcGuardMem tc rd maxRd nd m1 ∧
      (r.1 ≠ 0#64 → (sz + 1#64).toNat ≤ r.1.toNat ∧ r.1 ≠ 0xFFFFFFFFFFFFFFFF#64) ∧ P r m1,
      hext.2.2.2.1 cap (sz + 1#64) m P hg hP, fun ⟨ncap, ⟨⟩⟩ m1 ⟨hg1, hnc, hp1⟩ => ?_⟩
    have h1 := hcont (ncap, ()) m1 hp1; dsimp only at h1 ⊢
    by_cases hnc0 : ncap = 0#64
    · rw [ite_eq_left hnc0] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun _ m2 hg2 h2 => hF data sz cap m2 hg2 hvec h2
    · rw [ite_eq_right hnc0] at h1 ⊢
      obtain ⟨P2, hP2, hcont2⟩ := h1
      refine ⟨fun r m2 => sfTcGuardMem tc rd maxRd nd m2 ∧
        (r.1 ≠ 0#64 → ∀ i : BitVec 64, i.ult ncap = true → sfDisjGuard64 tc (r.1 + i * 8#64)) ∧
        P2 r m2, hext.2.2.2.2.1 rt data ncap m1 P2 hg1 hP2,
        fun ⟨raw, ⟨⟩⟩ m2 ⟨hg2, hraw, hp2⟩ => ?_⟩
      have h2 := hcont2 (raw, ()) m2 hp2; dsimp only at h2 ⊢
      by_cases hr0 : raw = 0#64
      · rw [ite_eq_left hr0] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun _ m3 hg3 h3 => hF data sz cap m3 hg3 hvec h3
      · rw [ite_eq_right hr0] at h2 ⊢
        obtain ⟨hle, hneMax⟩ := hnc hnc0; dsimp only at hle hneMax
        have hszEq : sz.toNat = cap.toNat := congrArg BitVec.toNat hsc
        have hszLt : sz.toNat < ncap.toNat := by omega
        exact hStore raw ncap m2 hg2 ⟨by omega, hneMax, hraw hr0⟩ (by simp [BitVec.ult, hszLt]) h2
  · rw [ite_eq_right hsc] at h ⊢
    have hszLt : sz.toNat < cap.toNat := by
      have hle := hvec.1
      have hne : sz.toNat ≠ cap.toNat := fun heq => hsc (BitVec.eq_of_toNat_eq heq)
      omega
    exact hStore data cap m hg hvec (by simp [BitVec.ult, hszLt]) h

private theorem inferTcFindCinfo_g {tc rd maxRd nm : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : inferTcFindCinfo Γ₁ tc nm k1 m)
    (hk : ∀ ci m', sfTcGuardMem tc rd maxRd nd m' → k1 ci m' → k2 ci m') :
    inferTcFindCinfo Γ₂ tc nm k2 m :=
  mRd64_g hg h fun _ _ hg1 h1 => mRd64_g hg1 h1 fun env m0 hg2 h2 => by
    by_cases he : env ≠ 0#64
    · rw [ite_eq_left he] at h2 ⊢
      exact mRd64_g hg2 h2 fun _ _ hg3 h3 => mRd64_g hg3 h3 fun _ _ hg4 h4 =>
        cCall_ext_g hext (by decide) hg4 h4 fun ⟨ci, ⟨⟩⟩ m' hg' h' => hk ci m' hg' h'
    · rw [ite_eq_right he] at h2 ⊢; exact hk 0#64 m0 hg2 h2

private theorem inferNameEq_g {tc rd maxRd pool a b : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {k1 k2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : inferNameEq Γ₁ pool a b k1 m)
    (hk : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' → k1 eq m' → k2 eq m') :
    inferNameEq Γ₂ pool a b k2 m := by
  dsimp only [inferNameEq] at h ⊢
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢; exact hk true m hg h
  · rw [ite_eq_right hab] at h ⊢
    exact cCall_ext_g hext (by decide) hg h fun ⟨r, ⟨⟩⟩ m' hg' h' => hk _ m' hg' h'

private theorem inferIsDefEqCall_g {tc rd maxRd t s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : Bool → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_def_eq" t3 [i32])
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferIsDefEqCall Γ₁ tc t s onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ b m', sfTcGuardMem tc rd maxRd nd m' → onO1 b m' → onO2 b m') :
    inferIsDefEqCall Γ₂ tc t s onE2 onO2 m :=
  cCall_g hDeq hg h fun ⟨r, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hr : r = 2#32
    · rw [ite_eq_left hr] at h1 ⊢; exact mTcErrCode_g hext hg1 h1 hE
    · rw [ite_eq_right hr] at h1 ⊢; exact hO _ m1 hg1 h1

private theorem inferLctxMkPi_g {tc rd maxRd rt num fvars body : BitVec 64} {nd remD : BitVec 32}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : inferLctxMkPi Γ₁ rt tc num fvars body remD onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ res m', sfTcGuardMem tc rd maxRd nd m' → onO1 res m' → onO2 res m') :
    inferLctxMkPi Γ₂ rt tc num fvars body remD onE2 onO2 m :=
  cCall_ext_g hext (by decide) hg h fun ⟨res, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hr : res = 0#64
    · rw [ite_eq_left hr] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨okV, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢
        by_cases hok : okV = 0#32
        · rw [ite_eq_left hok] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
        · rw [ite_eq_right hok] at h2 ⊢; exact mTcFail_g hext hg2 h2 hE
    · rw [ite_eq_right hr] at h1 ⊢; exact hO res m1 hg1 h1

private theorem inferWhnfCall_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferWhnfCall Γ₁ rt tc e onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ w m', sfTcGuardMem tc rd maxRd nd m' → onO1 w m' → onO2 w m') :
    inferWhnfCall Γ₂ rt tc e onE2 onO2 m :=
  cCall_g hW hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 => mAdoptTcRes_g hext hg1 h1 hE hO

private theorem inferEnsureSortCall_g {tc rd maxRd rt e s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hEs : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_ensure_sort_core" t3 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferEnsureSortCall Γ₁ rt tc e s onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ w m', sfTcGuardMem tc rd maxRd nd m' → onO1 w m' → onO2 w m') :
    inferEnsureSortCall Γ₂ rt tc e s onE2 onO2 m :=
  cCall_g hEs hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 => mAdoptTcRes_g hext hg1 h1 hE hO

private theorem inferEnsurePiCall_g {tc rd maxRd rt e s : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {onE1 onE2 : BitVec 32 → Mem 64 → Prop}
    {onO1 onO2 : BitVec 64 → Mem 64 → Prop} {m : Mem 64}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hEp : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_ensure_pi_core" t3 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m) (h : inferEnsurePiCall Γ₁ rt tc e s onE1 onO1 m)
    (hE : ∀ ec m', sfTcGuardMem tc rd maxRd nd m' → onE1 ec m' → onE2 ec m')
    (hO : ∀ w m', sfTcGuardMem tc rd maxRd nd m' → onO1 w m' → onO2 w m') :
    inferEnsurePiCall Γ₂ rt tc e s onE2 onO2 m :=
  cCall_g hEp hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 => mAdoptTcRes_g hext hg1 h1 hE hO

public section

/-! ## 1. `Infer` Core Specs (`infer_fvar`, `infer_lit`, `infer_constant`, `infer`, `check`,
`infer_type_core`) -/

theorem leanTcInferFvarSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferFvarSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferFvarSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_ext_g hext (by decide) hg h fun ⟨d, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hd : d = 0#64
    · rw [ite_eq_left hd] at h1 ⊢; exact mTcFail_g hext hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'
    · rw [ite_eq_right hd] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'

theorem leanTcInferLitSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂) (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferLitSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferLitSpec Γ₂ (rt, tc, e, ()) m Q2 X2 := by
  have hMkTy : ∀ lit m2, sfTcGuardMem tc rd maxRd nd m2 →
      cCall1 Γ₁ "lk_lit_type" t2 i64 (rt, lit, ()) (fun ty =>
        mAdoptExpr Γ₁ tc ty (fun ec m' => Q1 (false, 0#64, ec, ()) m')
          (fun v m' => Q1 (true, v, 0#32, ()) m')) m2 →
      cCall1 Γ₂ "lk_lit_type" t2 i64 (rt, lit, ()) (fun ty =>
        mAdoptExpr Γ₂ tc ty (fun ec m' => Q2 (false, 0#64, ec, ()) m')
          (fun v m' => Q2 (true, v, 0#32, ()) m')) m2 := fun _ _ hg2 ht =>
    cCall_ext_g hext (by decide) hg2 ht fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
      mAdoptExpr_g hext hg3 h3 (fun _ m' hg' h' => hQ _ m' hg' h') fun _ m' hg' h' => hQ _ m' hg' h'
  exact cCall_ext_g hext (by decide) hg h fun ⟨lit, ⟨⟩⟩ _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨t, ⟨⟩⟩ m2 hg2 h2 => by
      dsimp only at h2 ⊢
      by_cases ht : t = 0#32
      · rw [ite_eq_left ht] at h2 ⊢
        exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
          cCall_ext_g hext (by decide) hg4 h4 fun ⟨ok, ⟨⟩⟩ m5 hg5 h5 => by
            dsimp only at h5 ⊢
            by_cases hok : ok = 0#32
            · rw [ite_eq_left hok] at h5 ⊢
              exact mTcErrCode_g hext hg5 h5 fun _ m' hg' h' => hQ _ m' hg' h'
            · rw [ite_eq_right hok] at h5 ⊢; exact hMkTy lit m5 hg5 h5
      · rw [ite_eq_right ht] at h2 ⊢; exact hMkTy lit m2 hg2 h2

theorem leanTcInferConstantSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {io : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferConstantSpec Γ₁ (rt, tc, e, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferConstantSpec Γ₂ (rt, tc, e, io, ()) m Q2 X2 := by
  have hLvls : ∀ {ok1 ok2 : Mem 64 → Prop},
      (∀ m', sfTcGuardMem tc rd maxRd nd m' → ok1 m' → ok2 m') →
      ∀ n cur m0, sfTcGuardMem tc rd maxRd nd m0 →
        leanTcCheckLevelsLoop Γ₁ tc ok1 Q1 n cur m0 →
        leanTcCheckLevelsLoop Γ₂ tc ok2 Q2 n cur m0 := by
    intro ok1 ok2 hok n; induction n with
    | zero => intro _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro cur m0 hg0 h0
      dsimp only [leanTcCheckLevelsLoop] at h0 ⊢
      by_cases hc : cur ≠ 0#64 ∧ (cur &&& 1#64) = 0#64
      · rw [ite_eq_left hc] at h0 ⊢
        exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun ⟨ok, ⟨⟩⟩ m2 hg2 h2 => by
            dsimp only at h2 ⊢
            by_cases hok0 : ok = 0#32
            · rw [ite_eq_left hok0] at h2 ⊢
              exact mTcErrCode_g hext hg2 h2 fun _ m' hg' h' => hQ _ m' hg' h'
            · rw [ite_eq_right hok0] at h2 ⊢
              exact cCall_ext_g hext (by decide) hg2 h2 fun ⟨tl, ⟨⟩⟩ m3 hg3 h3 => ih tl m3 hg3 h3
      · rw [ite_eq_right hc] at h0 ⊢; exact hok m0 hg0 h0
  have hAfter : ∀ pool nm ls ci m1, sfTcGuardMem tc rd maxRd nd m1 →
      leanTcInferConstAfterCi Γ₁ rt tc pool e nm ls ci io Q1 m1 →
      leanTcInferConstAfterCi Γ₂ rt tc pool e nm ls ci io Q2 m1 := fun pool nm ls ci m1 hg1 h1 => by
    dsimp only [leanTcInferConstAfterCi] at h1 ⊢
    by_cases hci : ci = 0#64
    · rw [ite_eq_left hci] at h1 ⊢; exact mTcFail_g hext hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'
    · rw [ite_eq_right hci] at h1 ⊢
      exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨ps, ⟨⟩⟩ _ hg2 h2 =>
        cCall_ext_g hext (by decide) hg2 h2 fun ⟨np, ⟨⟩⟩ _ hg3 h3 =>
        cCall_ext_g hext (by decide) hg3 h3 fun ⟨nl, ⟨⟩⟩ m4 hg4 h4 => by
          dsimp only at h4 ⊢
          by_cases hne : np ≠ nl
          · rw [ite_eq_left hne] at h4 ⊢
            exact mTcFail_g hext hg4 h4 fun _ m' hg' h' => hQ _ m' hg' h'
          · rw [ite_eq_right hne] at h4 ⊢
            let instTy1 (m3 : Mem 64) : Prop :=
              cCall1 Γ₁ "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
              cCall1 Γ₁ "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, ps, ls, ()) (fun res =>
                mAdoptExpr Γ₁ tc res (fun ec m' => Q1 (false, 0#64, ec, ()) m')
                  (fun v m' => Q1 (true, v, 0#32, ()) m'))) m3
            let instTy2 (m3 : Mem 64) : Prop :=
              cCall1 Γ₂ "lk_cinfo_type" t1 i64 (ci, ()) (fun cty =>
              cCall1 Γ₂ "lk_expr_instantiate_lparams" t5 i64 (rt, pool, cty, ps, ls, ()) (fun res =>
                mAdoptExpr Γ₂ tc res (fun ec m' => Q2 (false, 0#64, ec, ()) m')
                  (fun v m' => Q2 (true, v, 0#32, ()) m'))) m3
            have hInst : ∀ m5, sfTcGuardMem tc rd maxRd nd m5 → instTy1 m5 → instTy2 m5 :=
              fun _ hg5 hi =>
                cCall_ext_g hext (by decide) hg5 hi fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                  cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                  mAdoptExpr_g hext hg7 h7 (fun _ m' hg' h' => hQ _ m' hg' h')
                    fun _ m' hg' h' => hQ _ m' hg' h'
            cases io
            · simp only [↓reduceIte] at h4 ⊢
              have hChkP : ∀ m5, sfTcGuardMem tc rd maxRd nd m5 →
                  cCall1 Γ₁ "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m6 =>
                    if isd ≠ 0#32 then cCall1 Γ₁ "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                      cCall1 Γ₁ "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m7 =>
                        if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m8 =>
                          if ds = 1#32 then mTcFail Γ₁ tc 13#32 e 0#64 nm
                            (fun ec m' => Q1 (false, 0#64, ec, ()) m') m8
                          else ∃ n, leanTcCheckLevelsLoop Γ₁ tc instTy1 Q1 n ls m8) m7
                        else ∃ n, leanTcCheckLevelsLoop Γ₁ tc instTy1 Q1 n ls m7)) m6
                    else ∃ n, leanTcCheckLevelsLoop Γ₁ tc instTy1 Q1 n ls m6) m5 →
                  cCall1 Γ₂ "lk_cinfo_is_defn" t1 i32 (ci, ()) (fun isd m6 =>
                    if isd ≠ 0#32 then cCall1 Γ₂ "lk_cinfo_val" t1 i64 (ci, ()) (fun dv =>
                      cCall1 Γ₂ "lk_defn_val_safety" t1 i32 (dv, ()) (fun dsf m7 =>
                        if dsf = 2#32 then mRd32 (tc + 32#64) (fun ds m8 =>
                          if ds = 1#32 then mTcFail Γ₂ tc 13#32 e 0#64 nm
                            (fun ec m' => Q2 (false, 0#64, ec, ()) m') m8
                          else ∃ n, leanTcCheckLevelsLoop Γ₂ tc instTy2 Q2 n ls m8) m7
                        else ∃ n, leanTcCheckLevelsLoop Γ₂ tc instTy2 Q2 n ls m7)) m6
                    else ∃ n, leanTcCheckLevelsLoop Γ₂ tc instTy2 Q2 n ls m6) m5 := fun _ hg5 hp =>
                cCall_ext_g hext (by decide) hg5 hp fun ⟨isd, ⟨⟩⟩ m6 hg6 h6 => by
                  dsimp only at h6 ⊢
                  by_cases hisd : isd ≠ 0#32
                  · rw [ite_eq_left hisd] at h6 ⊢
                    exact cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun ⟨dsf, ⟨⟩⟩ m8 hg8 h8 => by
                        dsimp only at h8 ⊢
                        by_cases hdsf : dsf = 2#32
                        · rw [ite_eq_left hdsf] at h8 ⊢
                          exact mRd32_g hg8 h8 fun ds m9 hg9 h9 => by
                            by_cases hds : ds = 1#32
                            · rw [ite_eq_left hds] at h9 ⊢
                              exact mTcFail_g hext hg9 h9 fun _ m' hg' h' => hQ _ m' hg' h'
                            · rw [ite_eq_right hds] at h9 ⊢
                              obtain ⟨n, hn⟩ := h9; exact ⟨n, hLvls hInst n ls m9 hg9 hn⟩
                        · rw [ite_eq_right hdsf] at h8 ⊢
                          obtain ⟨n, hn⟩ := h8; exact ⟨n, hLvls hInst n ls m8 hg8 hn⟩
                  · rw [ite_eq_right hisd] at h6 ⊢
                    obtain ⟨n, hn⟩ := h6; exact ⟨n, hLvls hInst n ls m6 hg6 hn⟩
              exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨isu, ⟨⟩⟩ m5 hg5 h5 => by
                dsimp only at h5 ⊢
                by_cases hisu : isu ≠ 0#32
                · rw [ite_eq_left hisu] at h5 ⊢
                  exact mRd32_g hg5 h5 fun ds m6 hg6 h6 => by
                    by_cases hds : ds ≠ 0#32
                    · rw [ite_eq_left hds] at h6 ⊢
                      exact mTcFail_g hext hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
                    · rw [ite_eq_right hds] at h6 ⊢; exact hChkP m6 hg6 h6
                · rw [ite_eq_right hisu] at h5 ⊢; exact hChkP m5 hg5 h5
            · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢; exact hInst m4 hg4 h4
  exact mTcStPool_g hg h fun _ pool _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨nm, ⟨⟩⟩ _ hg2 h2 =>
    cCall_ext_g hext (by decide) hg2 h2 fun ⟨ls, ⟨⟩⟩ _ hg3 h3 =>
    mRd64_g hg3 h3 fun _ _ hg4 h4 => mRd64_g hg4 h4 fun env m5 hg5 h5 => by
      by_cases henv : env ≠ 0#64
      · rw [ite_eq_left henv] at h5 ⊢
        exact mRd64_g hg5 h5 fun _ _ hg6 h6 => mRd64_g hg6 h6 fun _ _ hg7 h7 =>
          cCall_ext_g hext (by decide) hg7 h7 fun ⟨ci, ⟨⟩⟩ m8 hg8 h8 =>
            hAfter pool nm ls ci m8 hg8 h8
      · rw [ite_eq_right henv] at h5 ⊢; exact hAfter pool nm ls 0#64 m5 hg5 h5

theorem leanTcInferSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {Γ₁ Γ₂ : Env}
    {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hItc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferSpec Γ₁ (rt, tc, e, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferSpec Γ₂ (rt, tc, e, ()) m Q2 X2 :=
  cCall_g hItc hg h hQ

theorem leanTcCheckSpec_g {tc rd maxRd rt e lparams : BitVec 64} {nd : BitVec 32} {Γ₁ Γ₂ : Env}
    {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hItc : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcCheckSpec Γ₁ (rt, tc, e, lparams, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcCheckSpec Γ₂ (rt, tc, e, lparams, ()) m Q2 X2 :=
  mUpd64_disj_g (sfDisjGuard64_tc40 tc) hg h fun _ _ hg1 h1 =>
    cCall_g hItc hg1 h1 fun _ _ hg2 h2 =>
      mWr64_disj_g (sfDisjGuard64_tc40 tc) hg2 h2 fun m' hg' h' => hQ _ m' hg' h'

/-- Guard-lifting for Rank-0 `ScopedRecDepth` cut #2 (`lean__tc_infer_type_core`):
strictly increments `rd ↦ rd + 1#64` inside `scopedRecDepthEnter_g` and restores `rd + 1#64 ↦ rd`
via `scopedRecDepthExit_g`! -/
theorem leanTcInferTypeCoreSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {io : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE}
    {X1 X2 : XPost} (hext0 : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hext1 : rd.toNat < maxRd.toNat → sfGuardExtOk tc (rd + 1#64) maxRd nd M mdOf Γ₁ Γ₂)
    (hLit : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_lit" t3 tExpE)
    (hCore : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hProj : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_proj" t3b tExpE)
    (hFvar : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_fvar" t3 tExpE)
    (hConst : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_constant" t3b tExpE)
    (hLam : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_lambda" t3b tExpE)
    (hPi : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_pi" t3b tExpE)
    (hApp : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_app" t3b tExpE)
    (hLet : rd.toNat < maxRd.toNat →
      sfGuardCallOk tc (rd + 1#64) maxRd nd Γ₁ Γ₂ "lean__tc_infer_let" t3b tExpE)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferTypeCoreSpec Γ₁ (rt, tc, e, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferTypeCoreSpec Γ₂ (rt, tc, e, io, ()) m Q2 X2 :=
  cCall_ext_g hext0 (by decide) hg h fun ⟨hlb, ⟨⟩⟩ m1 hg1 h1 => by
    dsimp only at h1 ⊢
    by_cases hlb0 : hlb ≠ 0#32
    · rw [ite_eq_left hlb0] at h1 ⊢
      exact mTcFail_g hext0 hg1 h1 fun _ m' hg' h' => hQ _ m' hg' h'
    · rw [ite_eq_right hlb0] at h1 ⊢
      refine scopedRecDepthEnter_g hext0 hg1 h1
        (fun m' hg' hf => mTcErrCode_g hext0 hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h'')
        fun hlt m2 hg2 h2 => ?_
      have he1 := hext1 hlt
      have hExit : ∀ res m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
          scopedRecDepthExit tc (fun m'' => Q1 res m'') m' →
          scopedRecDepthExit tc (fun m'' => Q2 res m'') m' :=
        fun _ _ hg' hex => scopedRecDepthExit_g hg' hex fun m'' hg'' h'' => hQ _ m'' hg'' h''
      have hOnErrR : ∀ ec m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
          cDec Γ₁ rt 1#64 (scopedRecDepthExit tc (fun m'' => Q1 (false, 0#64, ec, ()) m'')) m' →
          cDec Γ₂ rt 1#64 (scopedRecDepthExit tc (fun m'' => Q2 (false, 0#64, ec, ()) m'')) m' :=
        fun _ _ hg' hr => cCall_ext_g he1 (by decide) hg' hr fun _ m'' hg'' h'' =>
          hExit _ m'' hg'' h''
      refine cCall_ext_g he1 (by decide) hg2 h2 fun _ _ hg3 h3 =>
        mTcStPool_g hg3 h3 fun st pool _ hg4 h4 => ?_
      let cache := if io = true then st + 64#64 else st + 40#64
      have hAfterR : ∀ r m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
          cCall1 Γ₁ "lk_expr_map_insert" t5 i32 (rt, pool, cache, e, r, ()) (fun ins m5 =>
            if ins = 2#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt r
              (scopedRecDepthExit tc (fun m'' => Q1 (false, 0#64, ec, ()) m''))) m5
            else scopedRecDepthExit tc (fun m'' => Q1 (true, r, 0#32, ()) m'') m5) m' →
          cCall1 Γ₂ "lk_expr_map_insert" t5 i32 (rt, pool, cache, e, r, ()) (fun ins m5 =>
            if ins = 2#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt r
              (scopedRecDepthExit tc (fun m'' => Q2 (false, 0#64, ec, ()) m''))) m5
            else scopedRecDepthExit tc (fun m'' => Q2 (true, r, 0#32, ()) m'') m5) m' :=
        fun _ _ hg' ha => cCall_ext_g he1 (by decide) hg' ha fun ⟨ins, ⟨⟩⟩ m5 hg5 h5 => by
          dsimp only at h5 ⊢
          by_cases hi : ins = 2#32
          · rw [ite_eq_left hi] at h5 ⊢
            exact mTcFail_g he1 hg5 h5 fun _ _ hg6 h6 =>
              cCall_ext_g he1 (by decide) hg6 h6 fun _ m7 hg7 h7 => hExit _ m7 hg7 h7
          · rw [ite_eq_right hi] at h5 ⊢; exact hExit _ m5 hg5 h5
      have hAfterT : ∀ (res : Tup Val tExpE) m', sfTcGuardMem tc (rd + 1#64) maxRd nd m' →
          (if res.1 = false then cDec Γ₁ rt 1#64 (scopedRecDepthExit tc (fun m'' =>
              Q1 (false, 0#64, res.2.2.1, ()) m'')) m'
            else cDec Γ₁ rt 1#64 (cCall1 Γ₁ "lk_expr_map_insert" t5 i32
              (rt, pool, cache, e, res.2.1, ()) (fun ins m5 =>
                if ins = 2#32 then mTcFailOom Γ₁ tc (fun ec => cDec Γ₁ rt res.2.1
                  (scopedRecDepthExit tc (fun m'' => Q1 (false, 0#64, ec, ()) m''))) m5
                else scopedRecDepthExit tc (fun m'' => Q1 (true, res.2.1, 0#32, ()) m'') m5)) m') →
          (if res.1 = false then cDec Γ₂ rt 1#64 (scopedRecDepthExit tc (fun m'' =>
              Q2 (false, 0#64, res.2.2.1, ()) m'')) m'
            else cDec Γ₂ rt 1#64 (cCall1 Γ₂ "lk_expr_map_insert" t5 i32
              (rt, pool, cache, e, res.2.1, ()) (fun ins m5 =>
                if ins = 2#32 then mTcFailOom Γ₂ tc (fun ec => cDec Γ₂ rt res.2.1
                  (scopedRecDepthExit tc (fun m'' => Q2 (false, 0#64, ec, ()) m''))) m5
                else scopedRecDepthExit tc (fun m'' => Q2 (true, res.2.1, 0#32, ()) m'') m5)) m') :=
        fun ⟨ok, t, err, ⟨⟩⟩ m' hg' ht => by
          dsimp only at ht ⊢; cases ok
          · simp only [↓reduceIte] at ht ⊢; exact hOnErrR err m' hg' ht
          · simp only [Bool.true_eq_false, ↓reduceIte] at ht ⊢
            exact cCall_ext_g he1 (by decide) hg' ht fun _ m'' hg'' h'' => hAfterR t m'' hg'' h''
      exact cCall_ext_g he1 (by decide) hg4 h4 fun ⟨hit, ⟨⟩⟩ m5 hg5 h5 => by
        dsimp only at h5 ⊢
        by_cases hh2 : hit = 2#64
        · rw [ite_eq_left hh2] at h5 ⊢
          exact mTcFail_g he1 hg5 h5 fun _ m6 hg6 h6 => hExit _ m6 hg6 h6
        · rw [ite_eq_right hh2] at h5 ⊢
          by_cases hh0 : hit ≠ 0#64
          · rw [ite_eq_left hh0] at h5 ⊢
            exact cCall_ext_g he1 (by decide) hg5 h5 fun _ m6 hg6 h6 => hExit _ m6 hg6 h6
          · rw [ite_eq_right hh0] at h5 ⊢
            exact cCall_ext_g he1 (by decide) hg5 h5 fun ⟨tag, ⟨⟩⟩ m6 hg6 h6 => by
              dsimp only at h6 ⊢
              by_cases ht9 : tag = 9#32
              · rw [ite_eq_left ht9] at h6 ⊢; exact cCall_g (hLit hlt) hg6 h6 hAfterT
              · rw [ite_eq_right ht9] at h6 ⊢
                by_cases ht10 : tag = 10#32
                · rw [ite_eq_left ht10] at h6 ⊢
                  exact cCall_ext_g he1 (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                    cCall_g (hCore hlt) hg7 h7 hAfterT
                · rw [ite_eq_right ht10] at h6 ⊢
                  by_cases ht11 : tag = 11#32
                  · rw [ite_eq_left ht11] at h6 ⊢; exact cCall_g (hProj hlt) hg6 h6 hAfterT
                  · rw [ite_eq_right ht11] at h6 ⊢
                    by_cases ht1 : tag = 1#32
                    · rw [ite_eq_left ht1] at h6 ⊢; exact cCall_g (hFvar hlt) hg6 h6 hAfterT
                    · rw [ite_eq_right ht1] at h6 ⊢
                      by_cases ht20 : tag = 2#32 ∨ tag = 0#32
                      · rw [ite_eq_left ht20] at h6 ⊢; exact mTcFail_g he1 hg6 h6 hOnErrR
                      · rw [ite_eq_right ht20] at h6 ⊢
                        by_cases ht3 : tag = 3#32
                        · rw [ite_eq_left ht3] at h6 ⊢
                          refine cCall_ext_g he1 (by decide) hg6 h6 fun ⟨u, ⟨⟩⟩ m7 hg7 h7 => ?_
                          have hMkS : ∀ m8, sfTcGuardMem tc (rd + 1#64) maxRd nd m8 →
                              cInc Γ₁ u (cCall1 Γ₁ "lk_level_mk_succ" t2 i64 (rt, u, ())
                                (fun su => mAdoptExpr Γ₁ tc su
                                  (fun ec => cDec Γ₁ rt 1#64 (scopedRecDepthExit tc (fun m'' =>
                                    Q1 (false, 0#64, ec, ()) m'')))
                                  (fun suOk => cCall1 Γ₁ "lk_expr_mk_sort" t2 i64 (rt, suOk, ())
                                    (fun tRaw => mAdoptExpr Γ₁ tc tRaw
                                      (fun ec => cDec Γ₁ rt 1#64 (cDec Γ₁ rt 1#64
                                        (scopedRecDepthExit tc (fun m'' =>
                                          Q1 (false, 0#64, ec, ()) m''))))
                                      (fun tOk => cDec Γ₁ rt 1#64 (cDec Γ₁ rt 1#64
                                        (cCall1 Γ₁ "lk_expr_map_insert" t5 i32
                                          (rt, pool, cache, e, tOk, ()) (fun ins m5 =>
                                            if ins = 2#32 then mTcFailOom Γ₁ tc (fun ec =>
                                              cDec Γ₁ rt tOk (scopedRecDepthExit tc (fun m'' =>
                                                Q1 (false, 0#64, ec, ()) m''))) m5
                                            else scopedRecDepthExit tc (fun m'' =>
                                              Q1 (true, tOk, 0#32, ()) m'') m5)))))))) m8 →
                              cInc Γ₂ u (cCall1 Γ₂ "lk_level_mk_succ" t2 i64 (rt, u, ())
                                (fun su => mAdoptExpr Γ₂ tc su
                                  (fun ec => cDec Γ₂ rt 1#64 (scopedRecDepthExit tc (fun m'' =>
                                    Q2 (false, 0#64, ec, ()) m'')))
                                  (fun suOk => cCall1 Γ₂ "lk_expr_mk_sort" t2 i64 (rt, suOk, ())
                                    (fun tRaw => mAdoptExpr Γ₂ tc tRaw
                                      (fun ec => cDec Γ₂ rt 1#64 (cDec Γ₂ rt 1#64
                                        (scopedRecDepthExit tc (fun m'' =>
                                          Q2 (false, 0#64, ec, ()) m''))))
                                      (fun tOk => cDec Γ₂ rt 1#64 (cDec Γ₂ rt 1#64
                                        (cCall1 Γ₂ "lk_expr_map_insert" t5 i32
                                          (rt, pool, cache, e, tOk, ()) (fun ins m5 =>
                                            if ins = 2#32 then mTcFailOom Γ₂ tc (fun ec =>
                                              cDec Γ₂ rt tOk (scopedRecDepthExit tc (fun m'' =>
                                                Q2 (false, 0#64, ec, ()) m''))) m5
                                            else scopedRecDepthExit tc (fun m'' =>
                                              Q2 (true, tOk, 0#32, ()) m'') m5)))))))) m8 :=
                            fun _ hg8 hm => cCall_ext_g he1 (by decide) hg8 hm fun _ _ hg9 h9 =>
                              cCall_ext_g he1 (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                              mAdoptExpr_g he1 hgA hA hOnErrR fun _ _ hgB hB =>
                              cCall_ext_g he1 (by decide) hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                              mAdoptExpr_g he1 hgC hC
                                (fun _ _ hgD hD => cCall_ext_g he1 (by decide) hgD hD
                                  fun _ mE hgE hE => hOnErrR _ mE hgE hE)
                                fun tOk _ hgD hD => cCall_ext_g he1 (by decide) hgD hD
                                  fun _ _ hgE hE => cCall_ext_g he1 (by decide) hgE hE
                                  fun _ mF hgF hF => hAfterR tOk mF hgF hF
                          dsimp only at h7 ⊢; cases io
                          · simp only [↓reduceIte] at h7 ⊢
                            exact cCall_ext_g he1 (by decide) hg7 h7 fun ⟨ok, ⟨⟩⟩ m8 hg8 h8 => by
                              dsimp only at h8 ⊢
                              by_cases hok : ok = 0#32
                              · rw [ite_eq_left hok] at h8 ⊢; exact mTcErrCode_g he1 hg8 h8 hOnErrR
                              · rw [ite_eq_right hok] at h8 ⊢; exact hMkS m8 hg8 h8
                          · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢; exact hMkS m7 hg7 h7
                        · rw [ite_eq_right ht3] at h6 ⊢
                          by_cases ht4 : tag = 4#32
                          · rw [ite_eq_left ht4] at h6 ⊢; exact cCall_g (hConst hlt) hg6 h6 hAfterT
                          · rw [ite_eq_right ht4] at h6 ⊢
                            by_cases ht6 : tag = 6#32
                            · rw [ite_eq_left ht6] at h6 ⊢; exact cCall_g (hLam hlt) hg6 h6 hAfterT
                            · rw [ite_eq_right ht6] at h6 ⊢
                              by_cases ht7 : tag = 7#32
                              · rw [ite_eq_left ht7] at h6 ⊢; exact cCall_g (hPi hlt) hg6 h6 hAfterT
                              · rw [ite_eq_right ht7] at h6 ⊢
                                by_cases ht5 : tag = 5#32
                                · rw [ite_eq_left ht5] at h6 ⊢
                                  exact cCall_g (hApp hlt) hg6 h6 hAfterT
                                · rw [ite_eq_right ht5] at h6 ⊢
                                  by_cases ht8 : tag = 8#32
                                  · rw [ite_eq_left ht8] at h6 ⊢
                                    exact cCall_g (hLet hlt) hg6 h6 hAfterT
                                  · rw [ite_eq_right ht8] at h6 ⊢
                                    exact mTcFail_g he1 hg6 h6 hOnErrR

/-! ## 2. `Infer` Loop Helpers (`infer_lambda`, `infer_pi`, `infer_app`, `infer_let`, `infer_proj`)
-/

theorem leanTcInferLambdaSpec_g {tc rd maxRd rt e0 : BitVec 64} {nd : BitVec 32} {io : Bool}
    {M : Nat} {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE}
    {X1 X2 : XPost} (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hEs : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_ensure_sort_core" t3 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferLambdaSpec Γ₁ (rt, tc, e0, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferLambdaSpec Γ₂ (rt, tc, e0, io, ()) m Q2 X2 := by
  have hLoop : ∀ st sh sn n e fd fs fc m0, sfTcGuardMem tc rd maxRd nd m0 →
      sfVecDisjGuard tc fd fs fc →
      leanTcInferLambdaLoop Γ₁ rt tc st sh sn io Q1 n e fd fs fc m0 →
      leanTcInferLambdaLoop Γ₂ rt tc st sh sn io Q2 n e fd fs fc m0 := by
    intro st sh sn n; induction n with
    | zero => intro _ _ _ _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro e fd fs fc m0 hg0 hv0 h0
      have hClean : ∀ d s res m', sfTcGuardMem tc rd maxRd nd m' →
          cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, d, s, ())
            (inferLctxRestore Γ₁ rt tc sh sn (fun m'' => Q1 res m'')) m' →
          cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, d, s, ())
            (inferLctxRestore Γ₂ rt tc sh sn (fun m'' => Q2 res m'')) m' := fun _ _ _ _ hg' hc =>
        cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
          inferLctxRestore_g hext hg1 h1 fun m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ _ hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases ht6 : tag = 6#32
        · rw [ite_eq_left ht6] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
            mAdoptExpr_g hext hg3 h3 (fun _ m' hg' h' => hClean fd fs _ m' hg' h')
              fun d m4 hg4 h4 => by
                have hAfterChk : ∀ m5, sfTcGuardMem tc rd maxRd nd m5 →
                    cGet Γ₁ e 0#32 (fun bn => cCall1 Γ₁ "lk_expr_binder_info" t1 i32 (e, ())
                      (fun bi => cCall1 Γ₁ "lk_lctx_mk_cdecl_fresh" inferT5i i64
                        (rt, tc + 8#64, st + 24#64, bn, d, bi, ()) (fun fvRaw =>
                          mAdoptExpr Γ₁ tc fvRaw (fun ec => cDec Γ₁ rt d
                            (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                              (inferLctxRestore Γ₁ rt tc sh sn
                                (fun m'' => Q1 (false, 0#64, ec, ()) m''))))
                            (fun fv => inferObjVecPush Γ₁ rt fd fs fc fv
                              (fun d' s' _ => cDec Γ₁ rt 1#64 (mTcFailOom Γ₁ tc (fun ec =>
                                cDec Γ₁ rt d (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                                  (inferLctxRestore Γ₁ rt tc sh sn
                                    (fun m'' => Q1 (false, 0#64, ec, ()) m''))))))
                              (fun d' s' c' => cDec Γ₁ rt 1#64 (cGet Γ₁ e 2#32 (fun eb =>
                                cDec Γ₁ rt d (leanTcInferLambdaLoop Γ₁ rt tc st sh sn io Q1 n
                                  eb d' s' c')))))))) m5 →
                    cGet Γ₂ e 0#32 (fun bn => cCall1 Γ₂ "lk_expr_binder_info" t1 i32 (e, ())
                      (fun bi => cCall1 Γ₂ "lk_lctx_mk_cdecl_fresh" inferT5i i64
                        (rt, tc + 8#64, st + 24#64, bn, d, bi, ()) (fun fvRaw =>
                          mAdoptExpr Γ₂ tc fvRaw (fun ec => cDec Γ₂ rt d
                            (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                              (inferLctxRestore Γ₂ rt tc sh sn
                                (fun m'' => Q2 (false, 0#64, ec, ()) m''))))
                            (fun fv => inferObjVecPush Γ₂ rt fd fs fc fv
                              (fun d' s' _ => cDec Γ₂ rt 1#64 (mTcFailOom Γ₂ tc (fun ec =>
                                cDec Γ₂ rt d (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                                  (inferLctxRestore Γ₂ rt tc sh sn
                                    (fun m'' => Q2 (false, 0#64, ec, ()) m''))))))
                              (fun d' s' c' => cDec Γ₂ rt 1#64 (cGet Γ₂ e 2#32 (fun eb =>
                                cDec Γ₂ rt d (leanTcInferLambdaLoop Γ₂ rt tc st sh sn io Q2 n
                                  eb d' s' c')))))))) m5 := fun _ hg5 ha =>
                  cCall_ext_g hext (by decide) hg5 ha fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun ⟨_, ⟨⟩⟩ _ hg8 h8 =>
                    mAdoptExpr_g hext hg8 h8
                      (fun _ _ hg9 h9 => cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                        hClean fd fs _ m' hg' h')
                      fun _ _ hg9 h9 => inferObjVecPush_g hext hg9 hv0 h9
                        (fun d' s' _ _ hgA _ hA => cCall_ext_g hext (by decide) hgA hA
                          fun _ _ hgB hB => mTcFail_g hext hgB hB fun _ _ hgC hC =>
                            cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                              hClean d' s' _ m' hg' h')
                        fun d' s' c' _ hgA hv' hA => cCall_ext_g hext (by decide) hgA hA
                          fun _ _ hgB hB => cCall_ext_g hext (by decide) hgB hB fun ⟨eb,
                            ⟨⟩⟩ _ hgC hC =>
                            cCall_ext_g hext (by decide) hgC hC fun _ mD hgD hD =>
                              ih eb d' s' c' mD hgD hv' hD
                cases io
                · simp only [↓reduceIte] at h4 ⊢
                  exact cCall_g hCore hg4 h4 fun ⟨okDt, _, _, ⟨⟩⟩ _ hg5 h5 => by
                    dsimp only at h5 ⊢; cases okDt
                    · simp only [↓reduceIte] at h5 ⊢
                      exact cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' =>
                        hClean fd fs _ m' hg' h'
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                      exact inferEnsureSortCall_g hext hEs hg5 h5
                        (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                          cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                            hClean fd fs _ m' hg' h')
                        fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                          cCall_ext_g hext (by decide) hg7 h7 fun _ m8 hg8 h8 => hAfterChk m8 hg8 h8
                · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢; exact hAfterChk m4 hg4 h4
        · rw [ite_eq_right ht6] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            mAdoptExpr_g hext hg2 h2 (fun _ m' hg' h' => hClean fd fs _ m' hg' h') fun _ _ hg3 h3 =>
              cCall_g hCore hg3 h3 fun ⟨okR0, _, _, ⟨⟩⟩ _ hg4 h4 => by
                dsimp only at h4 ⊢; cases okR0
                · simp only [↓reduceIte] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' =>
                    hClean fd fs _ m' hg' h'
                · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                    mAdoptExpr_g hext hg5 h5
                      (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                          hClean fd fs _ m' hg' h')
                      fun _ _ hg6 h6 => inferLctxMkPi_g hext hg6 h6
                        (fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                          cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                            hClean fd fs _ m' hg' h')
                        fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                          cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                            hClean fd fs _ m' hg' h'
  exact mRd64_g hg h fun st _ hg1 h1 => inferLctxSave_g hext hg1 h1 fun sh sn m2 hg2 ⟨n, hn⟩ =>
    ⟨n, hLoop st sh sn n e0 0#64 0#64 0#64 m2 hg2 (sfVecDisjGuard_empty tc) hn⟩

theorem leanTcInferPiSpec_g {tc rd maxRd rt e0 : BitVec 64} {nd : BitVec 32} {io : Bool} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hEs : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_ensure_sort_core" t3 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferPiSpec Γ₁ (rt, tc, e0, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferPiSpec Γ₂ (rt, tc, e0, io, ()) m Q2 X2 := by
  have hImax : ∀ st ud {d1 d2 : BitVec 64 → Mem 64 → Prop}
      {e1 e2 : BitVec 64 → BitVec 32 → Mem 64 → Prop},
      (∀ r m', sfTcGuardMem tc rd maxRd nd m' → d1 r m' → d2 r m') →
      (∀ r ec m', sfTcGuardMem tc rd maxRd nd m' → e1 r ec m' → e2 r ec m') →
      ∀ k i rl m0, sfTcGuardMem tc rd maxRd nd m0 →
        leanTcInferPiImaxLoop Γ₁ rt tc st ud d1 e1 k i rl m0 →
        leanTcInferPiImaxLoop Γ₂ rt tc st ud d2 e2 k i rl m0 := by
    intro st ud d1 d2 e1 e2 hd he k; induction k with
    | zero => intro _ _ _ _ h0; exact h0.elim
    | succ k ih =>
      intro i rl m0 hg0 h0
      dsimp only [leanTcInferPiImaxLoop] at h0 ⊢
      by_cases hi : (0#64 : BitVec 64).ult i = true
      · rw [ite_eq_left hi] at h0 ⊢
        exact mRd64_g hg0 h0 fun _ _ hg1 h1 => mRd64_g hg1 h1 fun _ _ hg2 h2 =>
          cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
          mAdoptExpr_g hext hg3 h3 (fun ec m' hg' h' => he rl ec m' hg' h') fun nxt _ hg4 h4 =>
            cCall_ext_g hext (by decide) hg4 h4 fun _ m5 hg5 h5 => ih (i - 1#64) nxt m5 hg5 h5
      · rw [ite_eq_right hi] at h0 ⊢; exact hd rl m0 hg0 h0
  have hLoop : ∀ st sh sn n e fd fs fc ud usz uc m0, sfTcGuardMem tc rd maxRd nd m0 →
      sfVecDisjGuard tc fd fs fc → sfVecDisjGuard tc ud usz uc →
      leanTcInferPiLoop Γ₁ rt tc st sh sn io Q1 n e fd fs fc ud usz uc m0 →
      leanTcInferPiLoop Γ₂ rt tc st sh sn io Q2 n e fd fs fc ud usz uc m0 := by
    intro st sh sn n; induction n with
    | zero => intro _ _ _ _ _ _ _ _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro e fd fs fc ud usz uc m0 hg0 hvF hvU h0
      have hClean : ∀ u1 s1 f1 sf1 res m', sfTcGuardMem tc rd maxRd nd m' →
          cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
            (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
              (inferLctxRestore Γ₁ rt tc sh sn (fun m'' => Q1 res m''))) m' →
          cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, u1, s1, ())
            (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, f1, sf1, ())
              (inferLctxRestore Γ₂ rt tc sh sn (fun m'' => Q2 res m''))) m' :=
        fun _ _ _ _ _ _ hg' hc => cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
          inferLctxRestore_g hext hg2 h2 fun m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ _ hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases ht7 : tag = 7#32
        · rw [ite_eq_left ht7] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
            mAdoptExpr_g hext hg3 h3 (fun _ m' hg' h' => hClean ud usz fd fs _ m' hg' h')
              fun _ _ hg4 h4 => cCall_g hCore hg4 h4 fun ⟨okDt, _, _, ⟨⟩⟩ _ hg5 h5 => by
                dsimp only at h5 ⊢; cases okDt
                · simp only [↓reduceIte] at h5 ⊢
                  exact cCall_ext_g hext (by decide) hg5 h5 fun _ m' hg' h' =>
                    hClean ud usz fd fs _ m' hg' h'
                · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                  exact inferEnsureSortCall_g hext hEs hg5 h5
                    (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                        hClean ud usz fd fs _ m' hg' h')
                    fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                      inferObjVecPush_g hext hg8 hvU h8
                        (fun ud' us' _ _ hg9 _ h9 => mTcFail_g hext hg9 h9 fun _ _ hgA hA =>
                          cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                          cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                            hClean ud' us' fd fs _ m' hg' h')
                        fun ud' us' uc' _ hg9 hvU' h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                          cCall_ext_g hext (by decide) hgA hA fun ⟨_, ⟨⟩⟩ _ hgB hB =>
                          cCall_ext_g hext (by decide) hgB hB fun ⟨_, ⟨⟩⟩ _ hgC hC =>
                          mAdoptExpr_g hext hgC hC
                            (fun _ _ hgD hD => cCall_ext_g hext (by decide) hgD hD fun _ _ hgE hE =>
                              cCall_ext_g hext (by decide) hgE hE fun _ _ hgF hF =>
                              cCall_ext_g hext (by decide) hgF hF fun _ m' hg' h' =>
                                hClean ud' us' fd fs _ m' hg' h')
                            fun _ _ hgD hD => inferObjVecPush_g hext hgD hvF hD
                              (fun fd' fs' _ _ hgE _ hE => cCall_ext_g hext (by decide) hgE hE
                                fun _ _ hgF hF => mTcFail_g hext hgF hF fun _ _ hgG hG =>
                                  cCall_ext_g hext (by decide) hgG hG fun _ _ hgH hH =>
                                  cCall_ext_g hext (by decide) hgH hH fun _ _ hgI hI =>
                                  cCall_ext_g hext (by decide) hgI hI fun _ m' hg' h' =>
                                    hClean ud' us' fd' fs' _ m' hg' h')
                              fun fd' fs' fc' _ hgE hvF' hE =>
                                cCall_ext_g hext (by decide) hgE hE fun _ _ hgF hF =>
                                cCall_ext_g hext (by decide) hgF hF fun ⟨eb, ⟨⟩⟩ _ hgG hG =>
                                cCall_ext_g hext (by decide) hgG hG fun _ _ hgH hH =>
                                cCall_ext_g hext (by decide) hgH hH fun _ _ hgI hI =>
                                cCall_ext_g hext (by decide) hgI hI fun _ mJ hgJ hJ =>
                                  ih eb fd' fs' fc' ud' us' uc' mJ hgJ hvF' hvU' hJ
        · rw [ite_eq_right ht7] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            mAdoptExpr_g hext hg2 h2 (fun _ m' hg' h' => hClean ud usz fd fs _ m' hg' h')
              fun body _ hg3 h3 => cCall_g hCore hg3 h3 fun ⟨okBt, bt, _, ⟨⟩⟩ _ hg4 h4 => by
                dsimp only at h4 ⊢; cases okBt
                · simp only [↓reduceIte] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' =>
                    hClean ud usz fd fs _ m' hg' h'
                · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
                  exact inferEnsureSortCall_g hext hEs hg4 h4
                    (fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                      cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' =>
                        hClean ud usz fd fs _ m' hg' h')
                    fun s _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun ⟨sl, ⟨⟩⟩ _ hg6 h6 =>
                      cCall_ext_g hext (by decide) hg6 h6 fun _ m7 hg7 ⟨k, hk⟩ => by
                        have hCT : ∀ rl res m', sfTcGuardMem tc rd maxRd nd m' →
                            cDec Γ₁ rt rl (cDec Γ₁ rt s (cDec Γ₁ rt bt (cDec Γ₁ rt body
                              (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                                (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                  (inferLctxRestore Γ₁ rt tc sh sn
                                    (fun m'' => Q1 res m''))))))) m' →
                            cDec Γ₂ rt rl (cDec Γ₂ rt s (cDec Γ₂ rt bt (cDec Γ₂ rt body
                              (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, ud, usz, ())
                                (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                  (inferLctxRestore Γ₂ rt tc sh sn
                                    (fun m'' => Q2 res m''))))))) m' := fun _ _ _ hg' hc =>
                          cCall_ext_g hext (by decide) hg' hc fun _ _ hg8 h8 =>
                            cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                            cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                            cCall_ext_g hext (by decide) hgA hA fun _ m' hg' h' =>
                              hClean ud usz fd fs _ m' hg' h'
                        exact ⟨k, hImax st ud
                          (fun _ _ hg' hd' => cCall_ext_g hext (by decide) hg' hd' fun ⟨_,
                            ⟨⟩⟩ _ hg8 h8 =>
                            mAdoptExpr_g hext hg8 h8 (fun _ m' hg' h' => hCT 1#64 _ m' hg' h')
                              fun _ m' hg' h' => hCT 1#64 _ m' hg' h')
                          (fun rl _ m' hg' he' => hCT rl _ m' hg' he') k fs sl m7 hg7 hk⟩
  exact mRd64_g hg h fun st _ hg1 h1 => inferLctxSave_g hext hg1 h1 fun sh sn m2 hg2 ⟨n, hn⟩ =>
    ⟨n, hLoop st sh sn n e0 0#64 0#64 0#64 0#64 0#64 0#64 m2 hg2
      (sfVecDisjGuard_empty tc) (sfVecDisjGuard_empty tc) hn⟩

theorem leanTcInferAppSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {io : Bool} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hEp : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_ensure_pi_core" t3 t1)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_def_eq" t3 [i32])
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferAppSpec Γ₁ (rt, tc, e, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferAppSpec Γ₂ (rt, tc, e, io, ()) m Q2 X2 := by
  have hLoop : ∀ data nargs n i j fType m0, sfTcGuardMem tc rd maxRd nd m0 →
      leanTcInferAppLoop Γ₁ rt tc e data nargs Q1 n i j fType m0 →
      leanTcInferAppLoop Γ₂ rt tc e data nargs Q2 n i j fType m0 := by
    intro data nargs n; induction n with
    | zero => intro _ _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro i j fType m0 hg0 h0
      have hCl : ∀ ft res m', sfTcGuardMem tc rd maxRd nd m' →
          cDec Γ₁ rt ft (cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m'' => Q1 res m'')) m' →
          cDec Γ₂ rt ft (cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ())
            (fun m'' => Q2 res m'')) m' := fun _ _ _ hg' hc =>
        cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
          cCall_ext_g hext (by decide) hg1 h1 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
      dsimp only [leanTcInferAppLoop] at h0 ⊢
      by_cases hi : i.ult nargs = true
      · rw [ite_eq_left hi] at h0 ⊢
        exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ _ hg1 h1 => by
          dsimp only at h1 ⊢
          by_cases ht7 : tag = 7#32
          · rw [ite_eq_left ht7] at h1 ⊢
            exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨b, ⟨⟩⟩ _ hg2 h2 =>
              cCall_ext_g hext (by decide) hg2 h2 fun _ _ hg3 h3 =>
              cCall_ext_g hext (by decide) hg3 h3 fun _ m4 hg4 h4 => ih (i + 1#64) j b m4 hg4 h4
          · rw [ite_eq_right ht7] at h1 ⊢
            exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
              mAdoptExpr_g hext hg2 h2 (fun _ m' hg' h' =>
                hCl fType _ m' hg' h') fun inst _ hg3 h3 =>
                cCall_ext_g hext (by decide) hg3 h3 fun _ _ hg4 h4 =>
                inferEnsurePiCall_g hext hEp hg4 h4 (fun _ m' hg' h' => hCl inst _ m' hg' h')
                  fun _ _ hg5 h5 => cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun ⟨b, ⟨⟩⟩ _ hg7 h7 =>
                    cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                    cCall_ext_g hext (by decide) hg8 h8 fun _ m9 hg9 h9 =>
                      ih (i + 1#64) i b m9 hg9 h9
      · rw [ite_eq_right hi] at h0 ⊢
        exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
          mAdoptExpr_g hext hg1 h1 (fun _ m' hg' h' => hCl fType _ m' hg' h')
            fun _ m' hg' h' => hCl fType _ m' hg' h'
  dsimp only [leanTcInferAppSpec] at h ⊢; cases io
  · simp only [↓reduceIte] at h ⊢
    exact cCall_ext_g hext (by decide) hg h fun ⟨_, ⟨⟩⟩ _ hg1 h1 =>
      cCall_g hCore hg1 h1 fun ⟨ok0, ft0, _, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢; cases ok0
        · simp only [↓reduceIte] at h2 ⊢; exact hQ _ m2 hg2 h2
        · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
          exact inferEnsurePiCall_g hext hEp hg2 h2
            (fun _ _ hg3 h3 => cCall_ext_g hext (by decide) hg3 h3 fun _ m' hg' h' =>
              hQ _ m' hg' h')
            fun fType _ hg3 h3 => cCall_ext_g hext (by decide) hg3 h3 fun ⟨arg, ⟨⟩⟩ _ hg4 h4 =>
              cCall_g hCore hg4 h4 fun ⟨okA, aType, _, ⟨⟩⟩ _ hg5 h5 => by
                dsimp only at h5 ⊢; cases okA
                · simp only [↓reduceIte] at h5 ⊢
                  exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h'
                · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
                  have hDec3 : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
                      cDec Γ₁ rt aType (cDec Γ₁ rt fType (cDec Γ₁ rt ft0 (fun m'' =>
                        Q1 res m''))) m' →
                      cDec Γ₂ rt aType (cDec Γ₂ rt fType (cDec Γ₂ rt ft0 (fun m'' =>
                        Q2 res m''))) m' :=
                    fun _ _ hg' hd => cCall_ext_g hext (by decide) hg' hd fun _ _ hg6 h6 =>
                      cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                      cCall_ext_g hext (by decide) hg7 h7 fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
                  have hAfterEq : ∀ eq m', sfTcGuardMem tc rd maxRd nd m' →
                      (if eq = false then mTcFail Γ₁ tc 10#32 e aType 0#64 (fun ec =>
                          cDec Γ₁ rt aType (cDec Γ₁ rt fType (cDec Γ₁ rt ft0
                            (fun m'' => Q1 (false, 0#64, ec, ()) m'')))) m'
                        else cGet Γ₁ fType 2#32 (fun fb =>
                          cCall1 Γ₁ "lk_expr_instantiate1" t3 i64 (rt, fb, arg, ()) (fun resRaw =>
                            mAdoptExpr Γ₁ tc resRaw
                              (fun ec => cDec Γ₁ rt aType (cDec Γ₁ rt fType (cDec Γ₁ rt ft0
                                (fun m'' => Q1 (false, 0#64, ec, ()) m''))))
                              (fun res => cDec Γ₁ rt aType (cDec Γ₁ rt fType (cDec Γ₁ rt ft0
                                (fun m'' => Q1 (true, res, 0#32, ()) m'')))))) m') →
                      (if eq = false then mTcFail Γ₂ tc 10#32 e aType 0#64 (fun ec =>
                          cDec Γ₂ rt aType (cDec Γ₂ rt fType (cDec Γ₂ rt ft0
                            (fun m'' => Q2 (false, 0#64, ec, ()) m'')))) m'
                        else cGet Γ₂ fType 2#32 (fun fb =>
                          cCall1 Γ₂ "lk_expr_instantiate1" t3 i64 (rt, fb, arg, ()) (fun resRaw =>
                            mAdoptExpr Γ₂ tc resRaw
                              (fun ec => cDec Γ₂ rt aType (cDec Γ₂ rt fType (cDec Γ₂ rt ft0
                                (fun m'' => Q2 (false, 0#64, ec, ()) m''))))
                              (fun res => cDec Γ₂ rt aType (cDec Γ₂ rt fType (cDec Γ₂ rt ft0
                                (fun m'' => Q2 (true, res, 0#32, ()) m'')))))) m') :=
                    fun eq m' hg' ha => by
                      cases eq
                      · simp only [↓reduceIte] at ha ⊢
                        exact mTcFail_g hext hg' ha fun _ m'' hg'' h'' => hDec3 _ m'' hg'' h''
                      · simp only [Bool.true_eq_false, ↓reduceIte] at ha ⊢
                        exact cCall_ext_g hext (by decide) hg' ha fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                          cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                          mAdoptExpr_g hext hg7 h7 (fun _ m'' hg'' h'' => hDec3 _ m'' hg'' h'')
                            fun _ m'' hg'' h'' => hDec3 _ m'' hg'' h''
                  exact cCall_ext_g hext (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                    cCall_ext_g hext (by decide) hg6 h6 fun ⟨er, ⟨⟩⟩ m7 hg7 h7 => by
                      dsimp only at h7 ⊢
                      by_cases her : er ≠ 0#32
                      · rw [ite_eq_left her] at h7 ⊢
                        exact inferUpd32_disj_g (sfDisjGuard32_tc36 tc) hg7 h7 fun _ _ hg8 h8 =>
                          inferIsDefEqCall_g hext hDeq hg8 h8
                            (fun _ _ hg9 h9 => inferWr32_disj_g (sfDisjGuard32_tc36 tc) hg9 h9
                              fun m' hg' h' => hDec3 _ m' hg' h')
                            fun eq _ hg9 h9 => inferWr32_disj_g (sfDisjGuard32_tc36 tc) hg9 h9
                              fun m' hg' h' => hAfterEq eq m' hg' h'
                      · rw [ite_eq_right her] at h7 ⊢
                        exact inferIsDefEqCall_g hext hDeq hg7 h7
                          (fun _ m' hg' h' => hDec3 _ m' hg' h') hAfterEq
  · simp only [Bool.true_eq_false, ↓reduceIte] at h ⊢
    refine collectAppArgsSpec_g hext hg h fun data nargs fRaw m1 hg1 h1 => ?_
    have hFR : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
        cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q1 res m'') m' →
        cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ()) (fun m'' => Q2 res m'') m' :=
      fun _ _ hg' hf => cCall_ext_g hext (by decide) hg' hf fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
    by_cases hfr : fRaw = 0#64
    · rw [ite_eq_left hfr] at h1 ⊢; exact mTcFail_g hext hg1 h1 fun _ m' hg' h' => hFR _ m' hg' h'
    · rw [ite_eq_right hfr] at h1 ⊢
      exact cCall_g hCore hg1 h1 fun ⟨okF, fType, _, ⟨⟩⟩ m2 hg2 h2 => by
        dsimp only at h2 ⊢; cases okF
        · simp only [↓reduceIte] at h2 ⊢; exact hFR _ m2 hg2 h2
        · simp only [Bool.true_eq_false, ↓reduceIte] at h2 ⊢
          obtain ⟨n, hn⟩ := h2; exact ⟨n, hLoop data nargs n 0#64 0#64 fType m2 hg2 hn⟩

theorem leanTcInferLetSpec_g {tc rd maxRd rt e0 : BitVec 64} {nd : BitVec 32} {io : Bool} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hEs : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_ensure_sort_core" t3 t1)
    (hDeq : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_is_def_eq" t3 [i32])
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferLetSpec Γ₁ (rt, tc, e0, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferLetSpec Γ₂ (rt, tc, e0, io, ()) m Q2 X2 := by
  have hLoop : ∀ st sh sn n e fd fs fc m0, sfTcGuardMem tc rd maxRd nd m0 →
      sfVecDisjGuard tc fd fs fc →
      leanTcInferLetLoop Γ₁ rt tc st sh sn io Q1 n e fd fs fc m0 →
      leanTcInferLetLoop Γ₂ rt tc st sh sn io Q2 n e fd fs fc m0 := by
    intro st sh sn n; induction n with
    | zero => intro _ _ _ _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro e fd fs fc m0 hg0 hv0 h0
      have hClean : ∀ d s res m', sfTcGuardMem tc rd maxRd nd m' →
          cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, d, s, ())
            (inferLctxRestore Γ₁ rt tc sh sn (fun m'' => Q1 res m'')) m' →
          cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, d, s, ())
            (inferLctxRestore Γ₂ rt tc sh sn (fun m'' => Q2 res m'')) m' := fun _ _ _ _ hg' hc =>
        cCall_ext_g hext (by decide) hg' hc fun _ _ hg1 h1 =>
          inferLctxRestore_g hext hg1 h1 fun m'' hg'' h'' => hQ _ m'' hg'' h''
      exact cCall_ext_g hext (by decide) hg0 h0 fun ⟨tag, ⟨⟩⟩ _ hg1 h1 => by
        dsimp only at h1 ⊢
        by_cases ht8 : tag = 8#32
        · rw [ite_eq_left ht8] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
            mAdoptExpr_g hext hg3 h3 (fun _ m' hg' h' => hClean fd fs _ m' hg' h')
              fun ty _ hg4 h4 => cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                cCall_ext_g hext (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                mAdoptExpr_g hext hg6 h6
                  (fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                    hClean fd fs _ m' hg' h')
                  fun val m7 hg7 h7 => by
                    have hAfterChk : ∀ m8, sfTcGuardMem tc rd maxRd nd m8 →
                        cGet Γ₁ e 0#32 (fun ln => cCall1 Γ₁ "lk_lctx_mk_ldecl_fresh" inferT6 i64
                          (rt, tc + 8#64, st + 24#64, ln, ty, val, ()) (fun fvRaw =>
                            mAdoptExpr Γ₁ tc fvRaw (fun ec => cDec Γ₁ rt val (cDec Γ₁ rt ty
                              (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                (inferLctxRestore Γ₁ rt tc sh sn
                                  (fun m'' => Q1 (false, 0#64, ec, ()) m'')))))
                              (fun fv => inferObjVecPush Γ₁ rt fd fs fc fv
                                (fun d' s' _ => cDec Γ₁ rt 1#64 (mTcFailOom Γ₁ tc (fun ec =>
                                  cDec Γ₁ rt val (cDec Γ₁ rt ty
                                    (cCall0 Γ₁ "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                                      (inferLctxRestore Γ₁ rt tc sh sn
                                        (fun m'' => Q1 (false, 0#64, ec, ()) m'')))))))
                                (fun d' s' c' => cDec Γ₁ rt 1#64 (cGet Γ₁ e 3#32 (fun eb =>
                                  cDec Γ₁ rt val (cDec Γ₁ rt ty
                                    (leanTcInferLetLoop Γ₁ rt tc st sh sn io Q1 n
                                      eb d' s' c')))))))) m8 →
                        cGet Γ₂ e 0#32 (fun ln => cCall1 Γ₂ "lk_lctx_mk_ldecl_fresh" inferT6 i64
                          (rt, tc + 8#64, st + 24#64, ln, ty, val, ()) (fun fvRaw =>
                            mAdoptExpr Γ₂ tc fvRaw (fun ec => cDec Γ₂ rt val (cDec Γ₂ rt ty
                              (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, fd, fs, ())
                                (inferLctxRestore Γ₂ rt tc sh sn
                                  (fun m'' => Q2 (false, 0#64, ec, ()) m'')))))
                              (fun fv => inferObjVecPush Γ₂ rt fd fs fc fv
                                (fun d' s' _ => cDec Γ₂ rt 1#64 (mTcFailOom Γ₂ tc (fun ec =>
                                  cDec Γ₂ rt val (cDec Γ₂ rt ty
                                    (cCall0 Γ₂ "lk_tc_obj_vec_free" t3 (rt, d', s', ())
                                      (inferLctxRestore Γ₂ rt tc sh sn
                                        (fun m'' => Q2 (false, 0#64, ec, ()) m'')))))))
                                (fun d' s' c' => cDec Γ₂ rt 1#64 (cGet Γ₂ e 3#32 (fun eb =>
                                  cDec Γ₂ rt val (cDec Γ₂ rt ty
                                    (leanTcInferLetLoop Γ₂ rt tc st sh sn io Q2 n
                                      eb d' s' c')))))))) m8 := fun _ hg8 ha =>
                      cCall_ext_g hext (by decide) hg8 ha fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                        cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                        mAdoptExpr_g hext hgA hA
                          (fun _ _ hgB hB => cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                            cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                              hClean fd fs _ m' hg' h')
                          fun _ _ hgB hB => inferObjVecPush_g hext hgB hv0 hB
                            (fun d' s' _ _ hgC _ hC => cCall_ext_g hext (by decide) hgC hC
                              fun _ _ hgD hD => mTcFail_g hext hgD hD fun _ _ hgE hE =>
                                cCall_ext_g hext (by decide) hgE hE fun _ _ hgF hF =>
                                cCall_ext_g hext (by decide) hgF hF fun _ m' hg' h' =>
                                  hClean d' s' _ m' hg' h')
                            fun d' s' c' _ hgC hv' hC => cCall_ext_g hext (by decide) hgC hC
                              fun _ _ hgD hD => cCall_ext_g hext (by decide) hgD hD
                              fun ⟨eb, ⟨⟩⟩ _ hgE hE => cCall_ext_g hext (by decide) hgE hE
                              fun _ _ hgF hF => cCall_ext_g hext (by decide) hgF hF
                              fun _ mG hgG hG => ih eb d' s' c' mG hgG hv' hG
                    cases io
                    · simp only [↓reduceIte] at h7 ⊢
                      exact cCall_g hCore hg7 h7 fun ⟨okTt, _, _, ⟨⟩⟩ _ hg8 h8 => by
                        dsimp only at h8 ⊢; cases okTt
                        · simp only [↓reduceIte] at h8 ⊢
                          exact cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                            cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                              hClean fd fs _ m' hg' h'
                        · simp only [Bool.true_eq_false, ↓reduceIte] at h8 ⊢
                          exact inferEnsureSortCall_g hext hEs hg8 h8
                            (fun _ _ hg9 h9 => cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                              cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                              cCall_ext_g hext (by decide) hgB hB fun _ m' hg' h' =>
                                hClean fd fs _ m' hg' h')
                            fun _ _ hg9 h9 => cCall_g hCore hg9 h9 fun ⟨okVt, _, _, ⟨⟩⟩ _ hgA hA =>
                              by
                              dsimp only at hA ⊢; cases okVt
                              · simp only [↓reduceIte] at hA ⊢
                                exact cCall_ext_g hext (by decide) hgA hA fun _ _ hgB hB =>
                                  cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                                  cCall_ext_g hext (by decide) hgC hC fun _ _ hgD hD =>
                                  cCall_ext_g hext (by decide) hgD hD fun _ m' hg' h' =>
                                    hClean fd fs _ m' hg' h'
                              · simp only [Bool.true_eq_false, ↓reduceIte] at hA ⊢
                                exact inferIsDefEqCall_g hext hDeq hgA hA
                                  (fun _ _ hgB hB => cCall_ext_g hext (by decide) hgB hB
                                    fun _ _ hgC hC => cCall_ext_g hext (by decide) hgC hC
                                    fun _ _ hgD hD => cCall_ext_g hext (by decide) hgD hD
                                    fun _ _ hgE hE => cCall_ext_g hext (by decide) hgE hE
                                    fun _ _ hgF hF => cCall_ext_g hext (by decide) hgF hF
                                    fun _ m' hg' h' => hClean fd fs _ m' hg' h')
                                  fun eq _ hgB hB => by
                                    cases eq
                                    · simp only [↓reduceIte] at hB ⊢
                                      exact cCall_ext_g hext (by decide) hgB hB fun ⟨_,
                                        ⟨⟩⟩ _ hgC hC =>
                                        mTcFail_g hext hgC hC fun _ _ hgD hD =>
                                        cCall_ext_g hext (by decide) hgD hD fun _ _ hgE hE =>
                                        cCall_ext_g hext (by decide) hgE hE fun _ _ hgF hF =>
                                        cCall_ext_g hext (by decide) hgF hF fun _ _ hgG hG =>
                                        cCall_ext_g hext (by decide) hgG hG fun _ _ hgH hH =>
                                        cCall_ext_g hext (by decide) hgH hH fun _ m' hg' h' =>
                                          hClean fd fs _ m' hg' h'
                                    · simp only [Bool.true_eq_false, ↓reduceIte] at hB ⊢
                                      exact cCall_ext_g hext (by decide) hgB hB fun _ _ hgC hC =>
                                        cCall_ext_g hext (by decide) hgC hC fun _ _ hgD hD =>
                                        cCall_ext_g hext (by decide) hgD hD fun _ mE hgE hE =>
                                          hAfterChk mE hgE hE
                    · simp only [Bool.true_eq_false, ↓reduceIte] at h7 ⊢; exact hAfterChk m7 hg7 h7
        · rw [ite_eq_right ht8] at h1 ⊢
          exact cCall_ext_g hext (by decide) hg1 h1 fun ⟨_, ⟨⟩⟩ _ hg2 h2 =>
            mAdoptExpr_g hext hg2 h2 (fun _ m' hg' h' => hClean fd fs _ m' hg' h') fun _ _ hg3 h3 =>
              cCall_g hCore hg3 h3 fun ⟨okR0, _, _, ⟨⟩⟩ _ hg4 h4 => by
                dsimp only at h4 ⊢; cases okR0
                · simp only [↓reduceIte] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' =>
                    hClean fd fs _ m' hg' h'
                · simp only [Bool.true_eq_false, ↓reduceIte] at h4 ⊢
                  exact cCall_ext_g hext (by decide) hg4 h4 fun ⟨_, ⟨⟩⟩ _ hg5 h5 =>
                    mAdoptExpr_g hext hg5 h5
                      (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun _ m' hg' h' =>
                          hClean fd fs _ m' hg' h')
                      fun _ _ hg6 h6 => inferLctxMkPi_g hext hg6 h6
                        (fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                          cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                            hClean fd fs _ m' hg' h')
                        fun _ _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                          cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                          cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' =>
                            hClean fd fs _ m' hg' h'
  exact mRd64_g hg h fun st _ hg1 h1 => inferLctxSave_g hext hg1 h1 fun sh sn m2 hg2 ⟨n, hn⟩ =>
    ⟨n, hLoop st sh sn n e0 0#64 0#64 0#64 m2 hg2 (sfVecDisjGuard_empty tc) hn⟩

theorem leanTcInferProjSpec_g {tc rd maxRd rt e : BitVec 64} {nd : BitVec 32} {io : Bool} {M : Nat}
    {mdOf : BitVec 64 → Nat} {Γ₁ Γ₂ : Env} {m : Mem 64} {Q1 Q2 : Post tExpE} {X1 X2 : XPost}
    (hext : sfGuardExtOk tc rd maxRd nd M mdOf Γ₁ Γ₂)
    (hCore : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lean__tc_infer_type_core" t3b tExpE)
    (hW : sfGuardCallOk tc rd maxRd nd Γ₁ Γ₂ "lk_tc_whnf" t2 t1)
    (hg : sfTcGuardMem tc rd maxRd nd m)
    (h : leanTcInferProjSpec Γ₁ (rt, tc, e, io, ()) m Q1 X1)
    (hQ : ∀ r m', sfTcGuardMem tc rd maxRd nd m' → Q1 r m' → Q2 r m') :
    leanTcInferProjSpec Γ₂ (rt, tc, e, io, ()) m Q2 X2 := by
  have hFields : ∀ sname pe idx {c1 c2 : BitVec 64 → Tup Val tExpE → Mem 64 → Prop},
      (∀ r res m', sfTcGuardMem tc rd maxRd nd m' → c1 r res m' → c2 r res m') →
      ∀ n i r m0, sfTcGuardMem tc rd maxRd nd m0 →
        leanTcInferProjFieldsLoop Γ₁ rt tc e sname pe idx c1 n i r m0 →
        leanTcInferProjFieldsLoop Γ₂ rt tc e sname pe idx c2 n i r m0 := by
    intro sname pe idx c1 c2 hc n; induction n with
    | zero => intro _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro i r m0 hg0 h0
      dsimp only [leanTcInferProjFieldsLoop] at h0 ⊢
      by_cases hi : i.ult idx = true
      · rw [ite_eq_left hi] at h0 ⊢
        exact inferWhnfCall_g hext hW hg0 h0 (fun _ m' hg' h' => hc r _ m' hg' h')
          fun wr _ hg1 h1 => cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨wt, ⟨⟩⟩ m3 hg3 h3 => by
              dsimp only at h3 ⊢
              by_cases hwt : wt ≠ 7#32
              · rw [ite_eq_left hwt] at h3 ⊢
                exact mTcFail_g hext hg3 h3 fun _ m' hg' h' => hc wr _ m' hg' h'
              · rw [ite_eq_right hwt] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨body, ⟨⟩⟩ _ hg4 h4 =>
                  cCall_ext_g hext (by decide) hg4 h4 fun ⟨hlb, ⟨⟩⟩ _ hg5 h5 => by
                    dsimp only at h5 ⊢
                    by_cases hlb0 : hlb ≠ 0#32
                    · rw [ite_eq_left hlb0] at h5 ⊢
                      exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                        cCall_ext_g hext (by decide) hg6 h6 fun ⟨_, ⟨⟩⟩ _ hg7 h7 =>
                        cCall_ext_g hext (by decide) hg7 h7 fun _ _ hg8 h8 =>
                        cCall_ext_g hext (by decide) hg8 h8 fun ⟨_, ⟨⟩⟩ _ hg9 h9 =>
                        mAdoptExpr_g hext hg9 h9 (fun _ m' hg' h' => hc wr _ m' hg' h')
                          fun _ _ hgA hA => cCall_ext_g hext (by decide) hgA hA fun ⟨_,
                            ⟨⟩⟩ _ hgB hB =>
                            mAdoptExpr_g hext hgB hB
                              (fun _ _ hgC hC =>
                                cCall_ext_g hext (by decide) hgC hC fun _ m' hg' h' =>
                                hc wr _ m' hg' h')
                              fun nxt _ hgC hC =>
                                cCall_ext_g hext (by decide) hgC hC fun _ _ hgD hD =>
                                cCall_ext_g hext (by decide) hgD hD fun _ mE hgE hE =>
                                  ih (i + 1#64) nxt mE hgE hE
                    · rw [ite_eq_right hlb0] at h5 ⊢
                      exact cCall_ext_g hext (by decide) hg5 h5 fun _ _ hg6 h6 =>
                        cCall_ext_g hext (by decide) hg6 h6 fun _ m7 hg7 h7 =>
                          ih (i + 1#64) body m7 hg7 h7
      · rw [ite_eq_right hi] at h0 ⊢
        exact inferWhnfCall_g hext hW hg0 h0 (fun _ m' hg' h' => hc r _ m' hg' h')
          fun wr _ hg1 h1 => cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨wt, ⟨⟩⟩ m3 hg3 h3 => by
              dsimp only at h3 ⊢
              by_cases hwt : wt ≠ 7#32
              · rw [ite_eq_left hwt] at h3 ⊢
                exact mTcFail_g hext hg3 h3 fun _ m' hg' h' => hc wr _ m' hg' h'
              · rw [ite_eq_right hwt] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
                  cCall_ext_g hext (by decide) hg4 h4 fun _ m' hg' h' => hc wr _ m' hg' h'
  have hParams : ∀ sname pe data np idx {c1 c2 : BitVec 64 → Tup Val tExpE → Mem 64 → Prop},
      (∀ r res m', sfTcGuardMem tc rd maxRd nd m' → c1 r res m' → c2 r res m') →
      ∀ n i r m0, sfTcGuardMem tc rd maxRd nd m0 →
        leanTcInferProjParamsLoop Γ₁ rt tc e sname pe data np idx c1 n i r m0 →
        leanTcInferProjParamsLoop Γ₂ rt tc e sname pe data np idx c2 n i r m0 := by
    intro sname pe data np idx c1 c2 hc n; induction n with
    | zero => intro _ _ _ _ h0; exact h0.elim
    | succ n ih =>
      intro i r m0 hg0 h0
      dsimp only [leanTcInferProjParamsLoop] at h0 ⊢
      by_cases hi : i.ult np = true
      · rw [ite_eq_left hi] at h0 ⊢
        exact inferWhnfCall_g hext hW hg0 h0 (fun _ m' hg' h' => hc r _ m' hg' h')
          fun wr _ hg1 h1 => cCall_ext_g hext (by decide) hg1 h1 fun _ _ hg2 h2 =>
            cCall_ext_g hext (by decide) hg2 h2 fun ⟨wt, ⟨⟩⟩ m3 hg3 h3 => by
              dsimp only at h3 ⊢
              by_cases hwt : wt ≠ 7#32
              · rw [ite_eq_left hwt] at h3 ⊢
                exact mTcFail_g hext hg3 h3 fun _ m' hg' h' => hc wr _ m' hg' h'
              · rw [ite_eq_right hwt] at h3 ⊢
                exact cCall_ext_g hext (by decide) hg3 h3 fun ⟨_, ⟨⟩⟩ _ hg4 h4 =>
                  mRd64_g hg4 h4 fun _ _ hg5 h5 =>
                  cCall_ext_g hext (by decide) hg5 h5 fun ⟨_, ⟨⟩⟩ _ hg6 h6 =>
                  mAdoptExpr_g hext hg6 h6 (fun _ m' hg' h' => hc wr _ m' hg' h')
                    fun nxt _ hg7 h7 => cCall_ext_g hext (by decide) hg7 h7 fun _ m8 hg8 h8 =>
                      ih (i + 1#64) nxt m8 hg8 h8
      · rw [ite_eq_right hi] at h0 ⊢
        obtain ⟨k, hk⟩ := h0; exact ⟨k, hFields sname pe idx hc k 0#64 r m0 hg0 hk⟩
  exact mTcStPool_g hg h fun _ pool _ hg1 h1 =>
    cCall_ext_g hext (by decide) hg1 h1 fun ⟨sname, ⟨⟩⟩ _ hg2 h2 =>
    cCall_ext_g hext (by decide) hg2 h2 fun ⟨_, ⟨⟩⟩ _ hg3 h3 =>
    cCall_ext_g hext (by decide) hg3 h3 fun ⟨pe, ⟨⟩⟩ _ hg4 h4 =>
    cCall_g hCore hg4 h4 fun ⟨ok0, ty0, _, ⟨⟩⟩ m5 hg5 h5 => by
      dsimp only at h5 ⊢; cases ok0
      · simp only [↓reduceIte] at h5 ⊢; exact hQ _ m5 hg5 h5
      · simp only [Bool.true_eq_false, ↓reduceIte] at h5 ⊢
        exact inferWhnfCall_g hext hW hg5 h5
          (fun _ _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun _ m' hg' h' => hQ _ m' hg' h')
          fun type _ hg6 h6 => cCall_ext_g hext (by decide) hg6 h6 fun ⟨idx, ⟨⟩⟩ m7 hg7 h7 => by
            dsimp only at h7 ⊢
            by_cases hi : idx = 0xFFFFFFFFFFFFFFFF#64
            · rw [ite_eq_left hi] at h7 ⊢
              exact mTcFail_g hext hg7 h7 fun _ _ hg8 h8 =>
                cCall_ext_g hext (by decide) hg8 h8 fun _ _ hg9 h9 =>
                cCall_ext_g hext (by decide) hg9 h9 fun _ m' hg' h' => hQ _ m' hg' h'
            · rw [ite_eq_right hi] at h7 ⊢
              refine collectAppArgsSpec_g hext hg7 h7 fun data sz ind m8 hg8 h8 => ?_
              have hClean : ∀ res m', sfTcGuardMem tc rd maxRd nd m' →
                  cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ())
                    (cDec Γ₁ rt type (cDec Γ₁ rt ty0 (fun m'' => Q1 res m''))) m' →
                  cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ())
                    (cDec Γ₂ rt type (cDec Γ₂ rt ty0 (fun m'' => Q2 res m''))) m' :=
                fun _ _ hg' hc => cCall_ext_g hext (by decide) hg' hc fun _ _ hg9 h9 =>
                  cCall_ext_g hext (by decide) hg9 h9 fun _ _ hgA hA =>
                  cCall_ext_g hext (by decide) hgA hA fun _ m'' hg'' h'' => hQ _ m'' hg'' h''
              have hInvP : ∀ m', sfTcGuardMem tc rd maxRd nd m' →
                  mTcFail Γ₁ tc 11#32 e 0#64 sname (fun ec =>
                    cCall0 Γ₁ "lk_tc_u64_vec_free" t2 (rt, data, ())
                      (cDec Γ₁ rt type (cDec Γ₁ rt ty0 (fun m'' => Q1 (false, 0#64, ec,
                        ()) m'')))) m' →
                  mTcFail Γ₂ tc 11#32 e 0#64 sname (fun ec =>
                    cCall0 Γ₂ "lk_tc_u64_vec_free" t2 (rt, data, ())
                      (cDec Γ₂ rt type (cDec Γ₂ rt ty0 (fun m'' => Q2 (false, 0#64, ec,
                        ()) m'')))) m' :=
                fun _ hg' hi' => mTcFail_g hext hg' hi' fun _ m'' hg'' h'' => hClean _ m'' hg'' h''
              dsimp only [leanTcInferProjAfterArgs] at h8 ⊢
              by_cases hind : ind = 0#64
              · rw [ite_eq_left hind] at h8 ⊢
                exact mTcFail_g hext hg8 h8 fun _ m' hg' h' => hClean _ m' hg' h'
              · rw [ite_eq_right hind] at h8 ⊢
                exact cCall_ext_g hext (by decide) hg8 h8 fun ⟨it, ⟨⟩⟩ m9 hg9 h9 => by
                  dsimp only at h9 ⊢
                  by_cases hit : it ≠ 4#32
                  · rw [ite_eq_left hit] at h9 ⊢; exact hInvP m9 hg9 h9
                  · rw [ite_eq_right hit] at h9 ⊢
                    exact cCall_ext_g hext (by decide) hg9 h9 fun ⟨_, ⟨⟩⟩ _ hgA hA =>
                      inferNameEq_g hext hgA hA fun eqN mB hgB hB => by
                        cases eqN
                        · simp only [↓reduceIte] at hB ⊢; exact hInvP mB hgB hB
                        · simp only [Bool.true_eq_false, ↓reduceIte] at hB ⊢
                          exact inferTcFindCinfo_g hext hgB hB fun iInfo mC hgC hC => by
                            by_cases hii : iInfo = 0#64
                            · rw [ite_eq_left hii] at hC ⊢
                              exact mTcFail_g hext hgC hC fun _ m' hg' h' => hClean _ m' hg' h'
                            · rw [ite_eq_right hii] at hC ⊢
                              exact cCall_ext_g hext (by decide) hgC hC fun ⟨isi, ⟨⟩⟩ mD hgD hD =>
                                by
                                dsimp only at hD ⊢
                                by_cases hisi : isi = 0#32
                                · rw [ite_eq_left hisi] at hD ⊢; exact hInvP mD hgD hD
                                · rw [ite_eq_right hisi] at hD ⊢
                                  exact cCall_ext_g hext (by decide) hgD hD fun ⟨_, ⟨⟩⟩ _ hgE hE =>
                                    cCall_ext_g hext (by decide) hgE hE fun ⟨hp, ⟨⟩⟩ mF hgF hF => by
                                      dsimp only at hF ⊢
                                      by_cases hhp : hp = 0#32
                                      · rw [ite_eq_left hhp] at hF ⊢; exact hInvP mF hgF hF
                                      · rw [ite_eq_right hhp] at hF ⊢
                                        exact cCall_ext_g hext (by decide) hgF hF
                                          fun ⟨npRaw, ⟨⟩⟩ mG hgG hG => by
                                            dsimp only at hG ⊢
                                            by_cases hnp0 : (npRaw &&& 1#64) = 0#64
                                            · rw [ite_eq_left hnp0] at hG ⊢; exact hInvP mG hgG hG
                                            · rw [ite_eq_right hnp0] at hG ⊢
                                              by_cases hsz : sz ≠ npRaw >>> 1#64
                                              · rw [ite_eq_left hsz] at hG ⊢; exact hInvP mG hgG hG
                                              · rw [ite_eq_right hsz] at hG ⊢
                                                exact cCall_ext_g hext (by decide) hgG hG
                                                  fun ⟨ctors, ⟨⟩⟩ mH hgH hH => by
                                                    dsimp only at hH ⊢
                                                    by_cases hct : ctors = 0#64 ∨
                                                        (ctors &&& 1#64) ≠ 0#64
                                                    · rw [ite_eq_left hct] at hH ⊢
                                                      exact hInvP mH hgH hH
                                                    · rw [ite_eq_right hct] at hH ⊢
                                                      exact cCall_ext_g hext (by decide) hgH hH
                                                        fun ⟨_, ⟨⟩⟩ _ hgI hI =>
                                                        inferTcFindCinfo_g hext hgI hI
                                                          fun cInfo mJ hgJ hJ => by
                                                            by_cases hci : cInfo = 0#64
                                                            · rw [ite_eq_left hci] at hJ ⊢
                                                              exact mTcFail_g hext hgJ hJ
                                                                fun _ m' hg' h' =>
                                                                  hClean _ m' hg' h'
                                                            · rw [ite_eq_right hci] at hJ ⊢
                                                              exact cCall_ext_g hext (by
                                                                decide) hgJ hJ
                                                                fun ⟨_, ⟨⟩⟩ _ hgK hK =>
                                                                cCall_ext_g hext (by decide) hgK hK
                                                                  fun ⟨nclp, ⟨⟩⟩ _ hgL hL =>
                                                                cCall_ext_g hext (by decide) hgL hL
                                                                  fun ⟨_, ⟨⟩⟩ _ hgM hM =>
                                                                cCall_ext_g hext (by decide) hgM hM
                                                                  fun ⟨nil, ⟨⟩⟩ mN hgN hN => by
                                                                    dsimp only at hN ⊢
                                                                    by_cases hnl : nclp ≠ nil
                                                                    · rw [ite_eq_left hnl] at hN ⊢
                                                                      exact hInvP mN hgN hN
                                                                    · rw [ite_eq_right hnl] at hN ⊢
                                                                      exact cCall_ext_g hext (by
                                                                        decide)
                                                                        hgN hN fun ⟨_,
                                                                          ⟨⟩⟩ _ hgO hO =>
                                                                        cCall_ext_g hext (by decide)
                                                                          hgO hO fun ⟨_,
                                                                            ⟨⟩⟩ _ hgP hP =>
                                                                        cCall_ext_g hext (by decide)
                                                                          hgP hP fun ⟨_,
                                                                            ⟨⟩⟩ _ hgQ hQ' =>
                                                                        cCall_ext_g hext (by decide)
                                                                          hgQ hQ' fun ⟨_,
                                                                            ⟨⟩⟩ _ hgR hR =>
                                                                        mAdoptExpr_g hext hgR hR
                                                                          (fun _ m' hg' h' =>
                                                                            hClean _ m' hg' h')
                                                                          fun r mS hgS ⟨n, hn⟩ =>
                                                                            ⟨n, hParams sname pe
                                                                              data
                                                                              (npRaw >>> 1#64) idx
                                                                              (fun _ _ _ hg' hc =>
                                                                                cCall_ext_g hext
                                                                                  (by decide) hg' hc
                                                                                  fun _ m'' hg''
                                                                                    h'' =>
                                                                                    hClean _ m''
                                                                                      hg'' h'')
                                                                              n 0#64 r mS hgS hn⟩

end

#assert_std3 leanTcInferFvarSpec_g
#assert_std3 leanTcInferLitSpec_g
#assert_std3 leanTcInferConstantSpec_g
#assert_std3 leanTcInferSpec_g
#assert_std3 leanTcCheckSpec_g
#assert_std3 leanTcInferTypeCoreSpec_g
#assert_std3 leanTcInferLambdaSpec_g
#assert_std3 leanTcInferPiSpec_g
#assert_std3 leanTcInferAppSpec_g
#assert_std3 leanTcInferLetSpec_g
#assert_std3 leanTcInferProjSpec_g

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStackFuelSoundInfer
