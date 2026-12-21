/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ `lk_level_is_equivalent` & `lk_tc_level_list_equiv`
(`SingleFile/UnivMpzBoundLeLvlEquiv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) real compiled C0 WP proofs of
`Core/Level.lean:lk_level_is_equivalent` and `TypeChecker/Engine.lean:lk_tc_level_list_equiv` on
`LkTwoZoneExtInv` + exact `LkTempStateLe` (inclusive `LkHeapMpzBoundLe` + `LkLevelNatsBound`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase (lkLevelIsGeqBool)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State (lk_tc_level_list_equiv)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
  (lkTcLevelListEquivSpec lk_tc_level_list_equiv_wp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LiveFootprint LkHeapNoDanglingH LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlGeq
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlEquiv leaked arch imports: {arch.toList}"

private theorem lkProtectedLe_step {H0 H1 H2 : LkHeapMap} {R0 T1 T2 : BitVec 64 → Nat}
    (hs1 : LkTempStateLe H0 R0 H1 T1) (hT : ∀ q, T1 q ≤ T2 q)
    (hle : LkHeapLeOn (LkProtected H0 H1 T1) H1 H2) :
    LkHeapLeOn (LkProtected H0 H1 T1) H1 H2 ∧
    (∀ p, LkProtected H0 H1 T1 p → LkProtected H0 H2 T2 p) ∧
    (∀ p u, LkProtected H0 H1 T1 p → LiveLevelIn H1 p u → LiveLevelIn H2 p u) :=
  ⟨hle,
   fun p hp => lkProtected_mono_T hT (hp.elim Or.inl fun hT1 =>
     Or.inr (heapReach_of_heapLeOn
       (liveFootprint_reach hs1.2.2.1 fun q hq => hs1.2.2.2.1 q hq)
       (LkHeapLeOn.anti (fun _ h => Or.inr h) hle)
       (fun _ hr => TwoZoneReach.root hr) p hT1)),
   fun _ _ hp hu => liveLevelIn_mono_protectedLe hs1 hle hp hu⟩

public section

/-! ## 1. Inclusive-MPZ `lk_level_is_equivalent` (`lkLevelIsEquivalentLeSpec`) -/

/-- Exact-RC inclusive-MPZ two-zone FrameCalc WP specification of Lean `4.38.0`
`Core/Level.lean:lk_level_is_equivalent`. -/
@[expose] def lkLevelIsEquivalentLeSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu lv : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempStateLe H0 R0 H T ∧ LkExtFramed ext F ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧
      LkLevelNatsBound lu ∧ LkLevelNatsBound lv ∧
      LkProtected H0 H T u ∧ LkProtected H0 H T v ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ res H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempStateLe H0 R0 H' T →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (res = (if (lu == lv) || (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) ||
                   (lkLevelIsGeqBool lu lv && lkLevelIsGeqBool lv lu)
                then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

/-- Monotonicity of `lkLevelIsEquivalentLeSpec`. -/
theorem lkLevelIsEquivalentLeSpec_mono : SpecMono lkLevelIsEquivalentLeSpec := by
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H0, H, R0, T, lu, lv, ext, F, hs, hFr, hu, hv, huNb, hvNb, huP, hvP, hm, hPost⟩ hQ
  exact ⟨H0, H, R0, T, lu, lv, ext, F, hs, hFr, hu, hv, huNb, hvNb, huP, hvP, hm,
    fun res H' m' hle hs' hm' hres => hQ _ _ (hPost res H' m' hle hs' hm' hres)⟩

/-- Exception-freedom of `lkLevelIsEquivalentLeSpec`. -/
theorem lkLevelIsEquivalentLeSpec_xfree : lkLevelIsEquivalentLeSpec.XFree := by xfree

/-- Exact-RC inclusive-MPZ FrameCalc WP soundness proof of Lean `4.38.0`
`Core/Level.lean:lk_level_is_equivalent`. -/
theorem lk_level_is_equivalent_le_wp (Γ : Env)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeLeSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGeq : Γ.Has "lk_level_is_geq" lkLevelIsGeqLeSpec) :
    ∀ xs m Q X, lkLevelIsEquivalentLeSpec xs m Q X →
      Func.wp Γ lk_level_is_equivalent.body xs m Q X := by
  dsimp [lk_level_is_equivalent]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨H0, H1, R0, T, lu, lv, ext, F, hs1, hExtFr, hu, hv, huNb, hvNb, huProt, hvProt, hm0, hQ0⟩
  unfold Func.wp lk_level_is_equivalent_body
  have hwf1 := hs1.2.1
  have hmpz1 := lkTempStateLe_mpzBoundLe hs1
  refine wpCall hEq <| lkTwoZoneExt_level_eq_le hwf1 hmpz1 hm0 hu hv huNb hvNb
    fun eq0 m1 hm1 heq0 => ?_
  rcases heq0 with rfl | rfl
  · cases huv : (lu == lv) with
    | true =>
      apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
      apply FC.Head.head_wp_ret rfl
      exact hQ0 1#32 H1 m1 (LkHeapLeOn.refl _ H1) hs1 hm1 (Or.inl (by simp [huv]))
    | false =>
      apply FC.Head.head_wp_cmp_ne rfl rfl
      refine jnz_f (by decide) <| wpCall hNorm ⟨H0, H1, R0, T, lu, ext, F, hs1, hExtFr, hu, huNb,
        huProt, hm1, fun nu H2 m2 hle12 hs2 hnuL hm2 => ?_⟩
      by_cases hnu0 : nu = 0#64
      · subst hnu0; rw [ite_eq_left rfl] at hs2
        apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_t (by decide) ?_
        apply FC.Head.head_wp_ret rfl
        exact hQ0 2#32 H2 m2 hle12 hs2 hm2 (Or.inr rfl)
      · rw [ite_eq_right hnu0] at hs2
        have hnuReal := hnuL hnu0
        have hstep12 := lkProtectedLe_step hs1 (fun _ => Nat.le_refl _) hle12
        have hv2 := hstep12.2.2 v lv hvProt hv
        have hvP2 : LkProtected H0 H2 (rcAdd1 T nu) v :=
          lkProtected_mono_T (rc_le_add1 T nu) (hstep12.2.1 v hvProt)
        apply FC.Head.head_wp_cmp_eq rfl rfl
        refine jnz_f (beq_false_of_ne hnu0) <| wpCall hNorm ⟨H0, H2, R0, rcAdd1 T nu, lv, ext, F,
          hs2, hExtFr, hv2, hvNb, hvP2, hm2, fun nv H3 m3 hle23 hs3 hnvL hm3 => ?_⟩
        have hle23T : LkHeapLeOn (LkProtected H0 H2 T) H2 H3 :=
          LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nu) hp) hle23
        have hle13 : LkHeapLeOn (LkProtected H0 H1 T) H1 H3 :=
          lkHeapLeOn_protectedLe_trans hs1 hle12 hle23T
        have hstep23 := lkProtectedLe_step hs2 (fun _ => Nat.le_refl _) hle23
        have hnuProt2 : LkProtected H0 H2 (rcAdd1 T nu) nu :=
          lkProtected_of_T (by unfold rcSupp rcAdd1; simp)
        have hnuReal3 := hstep23.2.2 nu (lkLevelNormalizeLex lu) hnuProt2 hnuReal
        by_cases hnv0 : nv = 0#64
        · subst hnv0; rw [ite_eq_left rfl] at hs3
          apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_t (by decide) ?_
          refine wpCall hDec <| lkTempStateLe_dec hs3 hExtFr hm3 fun _ H4 m4 hs4 hle34 hm4 => ?_
          apply FC.Head.head_wp_ret rfl
          exact hQ0 2#32 H4 m4 (lkHeapLeOn_protectedLe_trans hs1 hle13 hle34) hs4 hm4 (Or.inr rfl)
        · rw [ite_eq_right hnv0] at hs3
          have hnvReal3 := hnvL hnv0
          have hnuNb := lkLevelNatsBound_normalizeLex lu huNb
          have hnvNb := lkLevelNatsBound_normalizeLex lv hvNb
          apply FC.Head.head_wp_cmp_eq rfl rfl
          refine jnz_f (beq_false_of_ne hnv0) <| wpCall hEq <|
            lkTwoZoneExt_level_eq_le hs3.2.1 (lkTempStateLe_mpzBoundLe hs3)
              hm3 hnuReal3 hnvReal3 hnuNb hnvNb fun r m4 hm4 hr => ?_
          have hs3Swap : LkTempStateLe H0 R0 H3 (rcAdd1 (rcAdd1 T nv) nu) := by
            have hsw : rcAdd1 (rcAdd1 T nu) nv = rcAdd1 (rcAdd1 T nv) nu := by
              funext q; simp only [rcAdd1]; omega
            rwa [hsw] at hs3
          refine wpCall hDec <| lkTempStateLe_dec hs3Swap hExtFr hm4 fun _ H4 m5 hs4 hle34 hm5 =>
            wpCall hDec <| lkTempStateLe_dec hs4 hExtFr hm5 fun _ H5 m6 hs5 hle45 hm6 => ?_
          have hle34T : LkHeapLeOn (LkProtected H0 H3 T) H3 H4 :=
            LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nv) hp) hle34
          have hle14 : LkHeapLeOn (LkProtected H0 H1 T) H1 H4 :=
            lkHeapLeOn_protectedLe_trans hs1 hle13 hle34T
          have hle15 : LkHeapLeOn (LkProtected H0 H1 T) H1 H5 :=
            lkHeapLeOn_protectedLe_trans hs1 hle14 hle45
          rcases hr with rfl | rfl
          · cases hneq : (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) with
            | true =>
              apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
              apply FC.Head.head_wp_ret rfl
              exact hQ0 1#32 H5 m6 hle15 hs5 hm6 (Or.inl (by simp [huv, hneq]))
            | false =>
              apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_f (by decide) ?_
              have hstep15 := lkProtectedLe_step hs1 (fun _ => Nat.le_refl _) hle15
              have hu5 := hstep15.2.2 u lu huProt hu
              have hv5 := hstep15.2.2 v lv hvProt hv
              have huP5 := hstep15.2.1 u huProt
              have hvP5 := hstep15.2.1 v hvProt
              refine wpCall hGeq ⟨H0, H5, R0, T, lu, lv, ext, F, hs5, hExtFr, hu5, hv5, huNb, hvNb,
                huP5, hvP5, hm6, fun g1 H6 m7 hle56 hs6 hm7 hg1 => ?_⟩
              have hle16 := lkHeapLeOn_protectedLe_trans hs1 hle15 hle56
              rcases hg1 with rfl | rfl
              · cases hg1b : lkLevelIsGeqBool lu lv with
                | false =>
                  apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
                  apply FC.Head.head_wp_ret rfl
                  exact hQ0 0#32 H6 m7 hle16 hs6 hm7 (Or.inl (by simp [huv, hneq, hg1b]))
                | true =>
                  apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_f (by decide) ?_
                  have hstep16 := lkProtectedLe_step hs1 (fun _ => Nat.le_refl _) hle16
                  refine wpCall hGeq ⟨H0, H6, R0, T, lv, lu, ext, F, hs6, hExtFr,
                    hstep16.2.2 v lv hvProt hv, hstep16.2.2 u lu huProt hu, hvNb, huNb,
                    hstep16.2.1 v hvProt, hstep16.2.1 u huProt, hm7,
                    fun g2 H7 m8 hle67 hs7 hm8 hg2 => ?_⟩
                  apply FC.Head.head_wp_ret rfl
                  exact hQ0 g2 H7 m8 (lkHeapLeOn_protectedLe_trans hs1 hle16 hle67) hs7 hm8
                    (by simpa [huv, hneq, hg1b] using hg2)
              · apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
                apply FC.Head.head_wp_ret rfl
                exact hQ0 2#32 H6 m7 hle16 hs6 hm7 (Or.inr rfl)
          · apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
            apply FC.Head.head_wp_ret rfl
            exact hQ0 2#32 H5 m6 hle15 hs5 hm6 (Or.inr rfl)
  · apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
    apply FC.Head.head_wp_ret rfl
    exact hQ0 2#32 H1 m1 (LkHeapLeOn.refl _ H1) hs1 hm1 (Or.inr rfl)

/-- Inclusive-MPZ specification of `lk_tc_level_list_equiv` powered by
`lkLevelIsEquivalentLeSpec`. -/
abbrev lkTcLevelListEquivLeSpec : Spec [i64, i64, i64] [i32] :=
  lkTcLevelListEquivSpec lkLevelIsEquivalentLeSpec

/-- Real compiled C0 WP soundness of `lk_tc_level_list_equiv` under `lkLevelIsEquivalentLeSpec`. -/
theorem lk_tc_level_list_equiv_le_wp (Γ : Env)
    (hHead : Γ.Has "lk_list_head" lkListHeadSpec)
    (hEquiv : Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentLeSpec)
    (hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec)
    (hTail : Γ.Has "lk_list_tail" lkListTailSpec) :
    ∀ xs m Q X, lkTcLevelListEquivLeSpec xs m Q X →
      Func.wp Γ lk_tc_level_list_equiv.body xs m Q X :=
  lk_tc_level_list_equiv_wp Γ lkLevelIsEquivalentLeSpec lkLevelIsEquivalentLeSpec_mono
    hHead hEquiv hSetErr hTail

end

/-! ## 2. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkLevelIsEquivalentLeSpec
#assert_std3 lkLevelIsEquivalentLeSpec_mono
#assert_std3 lkLevelIsEquivalentLeSpec_xfree
#assert_std3 lk_level_is_equivalent_le_wp
#assert_std3 lkTcLevelListEquivLeSpec
#assert_std3 lk_tc_level_list_equiv_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlEquiv
