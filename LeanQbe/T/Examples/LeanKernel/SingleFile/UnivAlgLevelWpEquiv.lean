/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonLoop
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E3 Real-Compiled `lk_level_is_equivalent` & `lk_tc_level_list_equiv` on `LkTwoZoneExtInv`
(`SingleFile/UnivAlgLevelWpEquiv`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) top-level real compiled C0 WP proofs,
closed zero-mock compiled environment (`sfAlgLevelCompiledEnv Ψ`), and full `SfUnifiedTcInvAt` /
`SfAssemblyInvHExt` discharges eliminating the last `LkBaseWorld` obstruction in Single-File
TypeChecker soundness:

1. **Real Compiled `lk_level_is_equivalent` on `LkTwoZoneExtInv` + Exact `LkTempState`:**
   `lkLevelIsEquivalentTwoZoneSpec` and `lk_level_is_equivalent_twoZone_wp` with **ZERO
   `LkBaseWorld`**, **ZERO `lkLevelSize < 2^60`**, **ZERO `HeapReach H (rcSupp R)`** on borrowed
   inputs `u1`/`u2`, exact temporary-handle RC balance (`T' = T` on EVERY branch including OOM),
   and `LkHeapExt H H'` + `v1.Equiv v2` soundness (`lkLevelIsEquivalent_twoZone_sound`).
2. **Closed Zero-Mock Compiled Environment (`sfAlgLevelCompiledEnv Ψ`):**
   Extends `sfAssemblyCompiledEnv Ψ` via `envOr` (ZERO mocks, ZERO `Env.override` shadowing!) with
   `sfAlgLevelExtraFns` (`11` real compiled C0 `Fn`s, ALL verified `∈ lkSfFullMod.fns` via
   `t_kernel_rfl`), proves closed `Func.wpRoInd` soundness (`sfAlgLevelCompiledEnv_sound`), and
   unconditionally discharges `SfAssemblyDeltaAlgExt.levelListEquiv_alg_ok` (`1/2`) directly on
   `sfAssemblyExtEnv Ψ sfAlgLevelAlgEnv`.
3. **Unconditional `SfUnifiedTcInvAt` Discharges (`0` Extra Hypotheses!):**
   `sfu_levelEquiv_twoZone_ok` & `sfu_levelListEquiv_twoZone_ok` discharge real compiled
   `lk_level_is_equivalent` and `lk_tc_level_list_equiv` directly on `SfUnifiedTcInvAt` preserving
   exact `(R, A, F)` and `LkHeapExt H H'` (`BorrowStepH S H H'`).
4. **Full `15/15` `TcDeltaLowerOpsCastH` + `TcLowerDefEqDeltaPartCastH` + `levelEquiv_ok` on
   `SfAssemblyInvHExt` (ZERO mock `Γalg`!) + Candid Obstructions on Unmodified `SfAssemblyInvH`:**
   - On `SfAssemblyInvHExt` (`SfUnifiedTcBodyAt` + `LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem` +
     `SfAssemblyHeapWfCore` dropping ONLY obsolete `LkHeapLevelSizeWf`), discharges **100%
     (`15/15`) `TcDeltaLowerOpsCastH`**, **`TcLowerDefEqDeltaPartCastH`**, AND verbatim
     `levelEquiv_ok` directly from real compiled `sfAlgLevelCompiledEnv Ψ`!
   - Formally proves the two exact obstructions on unmodified `SfAssemblyInvH`:
     - `lkLevelNormalize_breaks_size_lt_2_60` (`lkLevelSize u < 2^60` is NOT preserved by
       `lkLevelNormalizeLex` when OOM sticky-freezes a normalized child),
     - `sfAssemblyInvH_unframed_delStack_aliasing` (unframed `Fr.tcFr.allocs` in unmodified
       `SfAssemblyInvH` can alias `rm.delStack` when `0 < rm.delCap`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.Cert
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.Cert
open LeanQbe.T.Examples.LeanKernel.Core.FullCert
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
  (lkLevelGetOffsetSpec lkLevelIsAlreadyNormCheap lkLevelIsAlreadyNormCheapSpec
   lkLevelIsNeverZeroSpec lkLevelSize)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalBase (lkLevelIsGeqBool)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsLevelCanonicalMain
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprAppNumArgs lkExprGetAppFnSpec)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
  (lkExprLevelsReduced lkExprLevelsDepthLt)
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap (lkExprPsetHdrMem lkExprPsetBufFoot)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs (lkEnvRuntimeSpecs lkEnvDeclFullSpecs)
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LiveAccelWp
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors (lkLevelMkSuccExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
  (sfGetPset sfRestPsetMem sfTcCaches_pset_focus sfTcCaches_pset_unfocus)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LiveFootprint LkHeapNoDanglingH LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic (TcLowerCicInvH)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc (LkMapHeapRcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWp
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNorm
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpGeqCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpCanonLoop
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivAlgLevelWpEquiv leaked arch imports: {arch.toList}"

/-! ## 1. `lk_level_is_equivalent` on `LkTwoZoneExtInv` + Exact `LkTempState` -/

public section

/-- Exact-RC two-zone FrameCalc WP specification of Lean `4.38.0`
`Core/Level.lean:lk_level_is_equivalent` (ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
@[expose] def lkLevelIsEquivalentTwoZoneSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, u, v, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu lv : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempState H0 R0 H T ∧ LkExtFramed ext F ∧
      LiveLevelIn H u lu ∧ LiveLevelIn H v lv ∧
      LkProtected H0 H T u ∧ LkProtected H0 H T v ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ res H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempState H0 R0 H' T →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (res = (if (lu == lv) || (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) ||
                   (lkLevelIsGeqBool lu lv && lkLevelIsGeqBool lv lu)
                then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

theorem lkLevelIsEquivalentTwoZoneSpec_mono : SpecMono lkLevelIsEquivalentTwoZoneSpec := by
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m Q1 Q2 _ _
    ⟨H0, H, R0, T, lu, lv, ext, F, hs, hFr, hu, hv, huP, hvP, hm, hPost⟩ hQ
  exact ⟨H0, H, R0, T, lu, lv, ext, F, hs, hFr, hu, hv, huP, hvP, hm,
    fun res H' m' hle hs' hm' hres => hQ _ _ (hPost res H' m' hle hs' hm' hres)⟩

theorem lkLevelIsEquivalentTwoZoneSpec_xfree : lkLevelIsEquivalentTwoZoneSpec.XFree := by xfree

/-- Exact-RC two-zone FrameCalc WP soundness proof of Lean `4.38.0`
`Core/Level.lean:lk_level_is_equivalent` (ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!). -/
theorem lk_level_is_equivalent_twoZone_wp (Γ : Env)
    (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeTwoZoneSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hGeq : Γ.Has "lk_level_is_geq" lkLevelIsGeqTwoZoneSpec) :
    ∀ xs m Q X, lkLevelIsEquivalentTwoZoneSpec xs m Q X →
      Func.wp Γ lk_level_is_equivalent.body xs m Q X := by
  dsimp [lk_level_is_equivalent]
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m0 Q X
    ⟨H0, H1, R0, T, lu, lv, ext, F, hs1, hExtFr, hu, hv, huProt, hvProt, hm0, hQ0⟩
  unfold Func.wp lk_level_is_equivalent_body
  refine wpCall hEq <| lkTwoZoneExt_level_eq (lkTempState_mpzBound hs1) hm0 hu hv
    fun eq0 m1 hm1 heq0 => ?_
  rcases heq0 with rfl | rfl
  · cases huv : (lu == lv) with
    | true =>
      apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
      apply FC.Head.head_wp_ret rfl
      exact hQ0 1#32 H1 m1 (LkHeapLeOn.refl _ H1) hs1 hm1 (Or.inl (by simp [huv]))
    | false =>
      apply FC.Head.head_wp_cmp_ne rfl rfl
      refine jnz_f (by decide) <| wpCall hNorm ⟨H0, H1, R0, T, lu, ext, F, hs1, hExtFr, hu, huProt,
        hm1, fun nu H2 m2 hle12 hs2 hnuL hm2 => ?_⟩
      by_cases hnu0 : nu = 0#64
      · subst hnu0; rw [ite_eq_left rfl] at hs2
        apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_t (by decide) ?_
        apply FC.Head.head_wp_ret rfl
        exact hQ0 2#32 H2 m2 hle12 hs2 hm2 (Or.inr rfl)
      · rw [ite_eq_right hnu0] at hs2
        have hnuReal := hnuL hnu0
        have hstep12 := lkProtected_step hs1 (fun _ => Nat.le_refl _) hle12
        have hv2 := hstep12.2.2 v lv hvProt hv
        have hvP2 : LkProtected H0 H2 (rcAdd1 T nu) v :=
          lkProtected_mono_T (rc_le_add1 T nu) (hstep12.2.1 v hvProt)
        have hu2 := hstep12.2.2 u lu huProt hu
        have huP2 : LkProtected H0 H2 (rcAdd1 T nu) u :=
          lkProtected_mono_T (rc_le_add1 T nu) (hstep12.2.1 u huProt)
        apply FC.Head.head_wp_cmp_eq rfl rfl
        refine jnz_f (beq_false_of_ne hnu0) <| wpCall hNorm ⟨H0, H2, R0, rcAdd1 T nu, lv, ext, F,
          hs2, hExtFr, hv2, hvP2, hm2, fun nv H3 m3 hle23 hs3 hnvL hm3 => ?_⟩
        have hle23T : LkHeapLeOn (LkProtected H0 H2 T) H2 H3 :=
          LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nu) hp) hle23
        have hle13 : LkHeapLeOn (LkProtected H0 H1 T) H1 H3 :=
          lkHeapLeOn_protected_trans hs1 hle12 hle23T
        have hstep23 := lkProtected_step hs2 (fun _ => Nat.le_refl _) hle23
        have hnuProt2 : LkProtected H0 H2 (rcAdd1 T nu) nu :=
          lkProtected_of_T (by unfold rcSupp rcAdd1; simp)
        have hnuReal3 := hstep23.2.2 nu (lkLevelNormalizeLex lu) hnuProt2 hnuReal
        by_cases hnv0 : nv = 0#64
        · subst hnv0; rw [ite_eq_left rfl] at hs3
          apply FC.Head.head_wp_cmp_eq rfl rfl; refine jnz_t (by decide) ?_
          refine wpCall hDec <| lkTempState_dec hs3 hExtFr hm3 fun _ H4 m4 hs4 hle34 hm4 => ?_
          apply FC.Head.head_wp_ret rfl
          exact hQ0 2#32 H4 m4 (lkHeapLeOn_protected_trans hs1 hle13 hle34) hs4 hm4 (Or.inr rfl)
        · rw [ite_eq_right hnv0] at hs3
          have hnvReal3 := hnvL hnv0
          apply FC.Head.head_wp_cmp_eq rfl rfl
          refine jnz_f (beq_false_of_ne hnv0) <| wpCall hEq <|
            lkTwoZoneExt_level_eq (lkTempState_mpzBound hs3) hm3 hnuReal3 hnvReal3
              fun r m4 hm4 hr => ?_
          have hs3Swap : LkTempState H0 R0 H3 (rcAdd1 (rcAdd1 T nv) nu) := by
            have hsw : rcAdd1 (rcAdd1 T nu) nv = rcAdd1 (rcAdd1 T nv) nu := by
              funext q; simp only [rcAdd1]; omega
            rwa [hsw] at hs3
          refine wpCall hDec <| lkTempState_dec hs3Swap hExtFr hm4 fun _ H4 m5 hs4 hle34 hm5 =>
            wpCall hDec <| lkTempState_dec hs4 hExtFr hm5 fun _ H5 m6 hs5 hle45 hm6 => ?_
          have hle34T : LkHeapLeOn (LkProtected H0 H3 T) H3 H4 :=
            LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T nv) hp) hle34
          have hle14 : LkHeapLeOn (LkProtected H0 H1 T) H1 H4 :=
            lkHeapLeOn_protected_trans hs1 hle13 hle34T
          have hle15 : LkHeapLeOn (LkProtected H0 H1 T) H1 H5 :=
            lkHeapLeOn_protected_trans hs1 hle14 hle45
          rcases hr with rfl | rfl
          · cases hneq : (lkLevelNormalizeLex lu == lkLevelNormalizeLex lv) with
            | true =>
              apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
              apply FC.Head.head_wp_ret rfl
              exact hQ0 1#32 H5 m6 hle15 hs5 hm6 (Or.inl (by simp [huv, hneq]))
            | false =>
              apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_f (by decide) ?_
              have hstep15 := lkProtected_step hs1 (fun _ => Nat.le_refl _) hle15
              have hu5 := hstep15.2.2 u lu huProt hu
              have hv5 := hstep15.2.2 v lv hvProt hv
              have huP5 := hstep15.2.1 u huProt
              have hvP5 := hstep15.2.1 v hvProt
              refine wpCall hGeq ⟨H0, H5, R0, T, lu, lv, ext, F, hs5, hExtFr, hu5, hv5, huP5, hvP5,
                hm6, fun g1 H6 m7 hle56 hs6 hm7 hg1 => ?_⟩
              have hle16 := lkHeapLeOn_protected_trans hs1 hle15 hle56
              rcases hg1 with rfl | rfl
              · cases hg1b : lkLevelIsGeqBool lu lv with
                | false =>
                  apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_t (by decide) ?_
                  apply FC.Head.head_wp_ret rfl
                  exact hQ0 0#32 H6 m7 hle16 hs6 hm7 (Or.inl (by simp [huv, hneq, hg1b]))
                | true =>
                  apply FC.Head.head_wp_cmp_ne rfl rfl; refine jnz_f (by decide) ?_
                  have hstep16 := lkProtected_step hs1 (fun _ => Nat.le_refl _) hle16
                  refine wpCall hGeq ⟨H0, H6, R0, T, lv, lu, ext, F, hs6, hExtFr,
                    hstep16.2.2 v lv hvProt hv, hstep16.2.2 u lu huProt hu,
                    hstep16.2.1 v hvProt, hstep16.2.1 u huProt, hm7,
                    fun g2 H7 m8 hle67 hs7 hm8 hg2 => ?_⟩
                  apply FC.Head.head_wp_ret rfl
                  exact hQ0 g2 H7 m8 (lkHeapLeOn_protected_trans hs1 hle16 hle67) hs7 hm8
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

/-- High-level exact-RC two-zone soundness wrapper for `lkLevelIsEquivalentTwoZoneSpec`:
takes plain `LkAlgLevelHeapInv H R` + `LkExtFramed ext F` + borrowed `LiveLevelIn H u1 lu1` /
`LiveLevelIn H u2 lu2` (NO `LkBaseWorld`, NO `lkLevelSize < 2^60`, NO `HeapReach` on `u1`/`u2`!)
and returns exact `LkAlgLevelHeapInv H' R`, `LkHeapExt H H'`, `LkTempState H R H' (fun _ => 0)`,
exact boolean equivalence, AND `VLevel.Equiv` soundness! -/
theorem lkLevelIsEquivalent_twoZone_sound {rt pool u1 u2 : BitVec 64}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {lu1 lu2 : LkLevel} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hInv : LkAlgLevelHeapInv H R) (hExtFr : LkExtFramed ext F)
    (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ res H' m',
      LkHeapExt H H' → LkAlgLevelHeapInv H' R → LkTempState H R H' (fun _ => 0) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (res = (if (lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
                 (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)
              then 1#32 else 0#32) ∨ res = 2#32) →
      (res ≠ 2#32 → res ≠ 0#32 → ∀ lps l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (res, ()) m') :
    lkLevelIsEquivalentTwoZoneSpec (rt, pool, u1, u2, ()) m Q X := by
  refine ⟨H, H, R, fun _ => 0, lu1, lu2, ext, F, lkTempState_init hInv, hExtFr, hu1, hu2,
    lkProtected_of_H0 (liveLevelIn_liveObjAt hu1), lkProtected_of_H0 (liveLevelIn_liveObjAt hu2),
    hm, fun res H' m' _ hs' hm' hres => ?_⟩
  obtain ⟨hInv', hext'⟩ := lkTempState_to_algInv hs'
  refine hQ res H' m' hext' hInv' hs' hm' hres fun hne2 hne0 lps l1 l2 hl1 hl2 => ?_
  rcases hres with rfl | rfl
  · cases hb : ((lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
        (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)) with
    | true => exact lkLevelEquivBool_sound hb hl1 hl2
    | false => rw [hb] at hne0; exact absurd rfl hne0
  · exact absurd rfl hne2

/-! ## 2. Closed Zero-Mock Compiled Environment (`sfAlgLevelCompiledEnv Ψ`) -/

/-- Exact disjunction spec matching `sfAssemblyLevEqvSpec sfAlgLevelAlgEnv`: accepts EITHER legacy
`lkLevelIsEquivalentSpec` OR exact-RC two-zone `lkLevelIsEquivalentTwoZoneSpec`! -/
@[expose] def sfAlgLevelLevEqvSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun xs m Q X =>
    lkLevelIsEquivalentSpec xs m Q X ∨ lkLevelIsEquivalentTwoZoneSpec xs m Q X

theorem sfAlgLevelLevEqvSpec_mono : SpecMono sfAlgLevelLevEqvSpec := by
  rintro ⟨rt, pool, u, v, ⟨⟩⟩ m Q1 Q2 X1 X2 h hQ
  rcases h with h1 | h2
  · left
    rcases h1 with ⟨σ, W, ops, hNlt, cops, s0, ext, lu, lv, F, hDet, hsu, hsv, hm0, hu, hv, hPost⟩
    exact ⟨σ, W, ops, hNlt, cops, s0, ext, lu, lv, F, hDet, hsu, hsv, hm0, hu, hv,
      fun r s' m' hst hm' hr => hQ _ _ (hPost r s' m' hst hm' hr)⟩
  · exact Or.inr (lkLevelIsEquivalentTwoZoneSpec_mono _ m Q1 Q2 X1 X2 h2 hQ)

/-- The `11` real compiled C0 level-normalization / equivalence + list-equiv functions added on top
of `sfAssemblyCompiledEnv Ψ` (together with `lk_level_mk_succ` already in `sfUnifiedCompiledEnv Ψ`,
covering ALL `12/12` level-algebraic targets in `lkSfFullMod.fns`!). -/
@[expose] def sfAlgLevelExtraFns : List Fn :=
  [ lk_level_mk_max_raw, lk_level_mk_imax_raw, lk_level_get_level_offset, lk_level_add_offset
  , lk_level_mk_imax_aux, lk_level_finish_max, lk_level_normalize, lk_level_is_geq_core
  , lk_level_is_geq, lk_level_is_equivalent, lk_tc_level_list_equiv ]

/-- Exact `LkTwoZoneExtInv` + exact-`LkRcInv` spec table matching `sfAlgLevelExtraFns` 1-to-1! -/
@[expose] def sfAlgLevelExtraSpecs : List SpecEntry :=
  [ ⟨"lk_level_mk_max_raw", [i64, i64, i64], [i64], lkLevelMkMaxRawExtSpec, false⟩
  , ⟨"lk_level_mk_imax_raw", [i64, i64, i64], [i64], lkLevelMkIMaxRawExtSpec, false⟩
  , ⟨"lk_level_get_level_offset", [i64], [i64], lkLevelGetLevelOffsetLiveSpec, false⟩
  , ⟨"lk_level_add_offset", [i64, i64, i64], [i64], lkLevelAddOffsetTwoZoneSpec, false⟩
  , ⟨"lk_level_mk_imax_aux", [i64, i64, i64, i64], [i64], lkLevelMkIMaxAuxTwoZoneSpec, false⟩
  , ⟨"lk_level_finish_max", [i64, i64, i64, i64, i64], [i64], lkLevelFinishMaxTwoZoneSpec, false⟩
  , ⟨"lk_level_normalize", [i64, i64, i64], [i64], lkLevelNormalizeTwoZoneSpec, false⟩
  , ⟨"lk_level_is_geq_core", [i64, i64, i64, i64], [i32], lkLevelIsGeqCoreTwoZoneSpec, false⟩
  , ⟨"lk_level_is_geq", [i64, i64, i64, i64], [i32], lkLevelIsGeqTwoZoneSpec, false⟩
  , ⟨"lk_level_is_equivalent", [i64, i64, i64, i64], [i32], lkLevelIsEquivalentTwoZoneSpec, false⟩
  , ⟨"lk_tc_level_list_equiv", [i64, i64, i64], [i32],
      lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec, false⟩ ]

/-- Real compiled C0 algebraic level table environment (`Γalg`, ZERO mocks!). -/
abbrev sfAlgLevelAlgEnv : Env :=
  Env.ofTable sfAlgLevelExtraSpecs

/-- Closed zero-shadowing compiled environment joining `sfAssemblyCompiledEnv Ψ` (`804` core +
`336` LIVE `LiveAccelWp`) with real compiled `sfAlgLevelAlgEnv` (`11` exact-RC level WPs) via
`envOr` (ZERO mocks, ZERO `Env.override` shadowing!). -/
abbrev sfAlgLevelCompiledEnv (Ψ : CodeSpecEnv) : Env :=
  sfAssemblyExtEnv Ψ sfAlgLevelAlgEnv

theorem sfAlgLevelExtraFns_sub_lkSfFullMod :
    ∀ f ∈ sfAlgLevelExtraFns, f ∈ lkSfFullMod.fns := by
  intro f hf
  have hall := lk_alg_level_all_mem_lkSfFullMod
  simp only [sfAlgLevelExtraFns, List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hall.2.1
  · exact hall.2.2.1
  · exact hall.2.2.2.1
  · exact hall.2.2.2.2.1
  · exact hall.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.2.2.1
  · exact hall.2.2.2.2.2.2.2.2.2.2.2

end

local macro "mem_spec_l" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]; repeat first | exact List.mem_cons_self | apply
    List.mem_cons_of_mem))

private theorem sat_append_split_l {Γ : Env} {s1 s2 : List SpecEntry}
    (h : Γ.Sat (s1 ++ s2)) : Γ.Sat s1 ∧ Γ.Sat s2 :=
  ⟨fun e he => h e (List.mem_append_left s2 he), fun e he => h e (List.mem_append_right s1 he)⟩

private theorem has_of_sat_mem_l {Γ : Env} {specs : List SpecEntry}
    {nm : Sym} {as bs : List Ty} {S : Spec as bs}
    (hSat : Γ.Sat specs) (hmem : ⟨nm, as, bs, S, false⟩ ∈ specs) : Γ.Has nm S :=
  Env.Sat.has_of_noExit_false hSat hmem rfl

private theorem func_wp_to_wpRoInd_l {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as rs : List Ty} {f : Func as rs} {xs : Tup Val as} {m : Mem 64} {Q : Post rs} {X : XPost}
    (h : Func.wp Γ f xs m Q X) : Func.wpRoInd ro Γ Ψ f xs m Q X :=
  wpRoInd_conseq
    ⟨⟨fun _ _ h0 => by simp [RoState.empty] at h0,
      fun _ _ h0 => by simp [RoState.empty] at h0⟩,
     fun _ _ h0 => by simp [RoState.empty] at h0⟩
    (fun _ _ _ _ _ _ _ hg => hg) (fun _ _ _ _ _ _ _ hp => False.elim hp)
    (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m ((wp_iff_wpRoInd_empty _ m).mp h)

private theorem envOfTable_impl_sound_l {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {fs : List Fn} {tbl : List SpecEntry} (hok : TableImplRoInd ro Γ Ψ fs tbl) :
    ∀ nm as bs xs m Q X, Env.ofTable tbl nm as bs xs m Q X →
      ∃ f ∈ fs, f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
        Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  induction tbl generalizing fs with
  | nil => intro _ _ _ _ _ _ _ h; exact False.elim h
  | cons e es ih =>
    cases fs with
    | nil => exact False.elim hok
    | cons f fs' =>
      obtain ⟨⟨hnm, has0, hrs0, hwp⟩, hrest⟩ := hok
      intro nm as bs xs m Q X h
      rcases h with ⟨⟨rfl, rfl, rfl⟩, heff⟩ | ⟨_, htail⟩
      · exact ⟨f, List.mem_cons_self, hnm, has0, hrs0, hwp xs m Q X heff⟩
      · obtain ⟨f', hf', hfn, has', hrs', hwp'⟩ := ih hrest nm as bs xs m Q X htail
        exact ⟨f', List.mem_cons_of_mem _ hf', hfn, has', hrs', hwp'⟩

private theorem sfAlgLevelExtraSpecs_nodup :
    (sfAlgLevelExtraSpecs.map SpecEntry.name).Nodup := by
  have hEq : sfAlgLevelExtraSpecs.map SpecEntry.name =
      [ "lk_level_mk_max_raw", "lk_level_mk_imax_raw", "lk_level_get_level_offset"
      , "lk_level_add_offset", "lk_level_mk_imax_aux", "lk_level_finish_max"
      , "lk_level_normalize", "lk_level_is_geq_core", "lk_level_is_geq"
      , "lk_level_is_equivalent", "lk_tc_level_list_equiv" ] := rfl
  rw [hEq]; decide

private theorem lkUnivRtCoreSpecs_nodup_l : (lkUnivRtCoreSpecsTable.map SpecEntry.name).Nodup := by
  have h2 : (lkUnivRtCoreExtraSpecs.map SpecEntry.name).Nodup := by decide
  have hdisj : ∀ nm ∈ lkUnivRtCoreExtraSpecs.map SpecEntry.name,
      nm ∉ lkCoreFullCertSpecs.map SpecEntry.name := by
    have hEq : lkCoreFullCertSpecs.map SpecEntry.name = lkCoreFullCertMod.fns.map Fn.name := by
      have h := congrArg (List.map Prod.fst) lkCoreFullCertSpecs_sigs
      simpa only [List.map_map, Function.comp_def, SpecEntry.sig, Fn.sig] using h
    rw [hEq]; intro nm hnm hmem
    have hchk : (lkCoreFullCertMod.fns.any fun f =>
        f.name == "lk_nat_size_in_bytes" || f.name == "lk_nat_to_u64_sat") = false := by
      t_kernel_rfl
    have hnot := List.any_eq_false.mp hchk
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hmem
    simp only [lkUnivRtCoreExtraSpecs, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hnm
    have hf0 := hnot f hf
    rcases hnm with hEq | hEq <;> simp [hEq] at hf0
  rw [lkUnivRtCoreSpecsTable, List.map_append]
  exact List.nodup_append.mpr
    ⟨lkCoreFullCertSpecs_nodup, h2, fun a ha b hb hab => hdisj b hb (hab ▸ ha)⟩

private theorem sfAlgLevelExtraSpecs_tableImplRoInd (ro : RoState) (Ψ : CodeSpecEnv) :
    TableImplRoInd ro (sfAlgLevelCompiledEnv Ψ) Ψ sfAlgLevelExtraFns sfAlgLevelExtraSpecs := by
  let Γ := sfAlgLevelCompiledEnv Ψ
  have hLA : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfAssemblyCoreCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inl (Or.inl (h xs m Q X hs))
  have hLU : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfUnifiedCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLA (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLLow : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      (sfLowerCompiledEnv Ψ).Has nm S → Γ.Has nm S :=
    fun h => hLU (fun xs m Q X hs => Or.inl (h xs m Q X hs))
  have hLCore : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      lkUnivRtCoreEnv.Has nm S → Γ.Has nm S :=
    fun h => hLLow (fun xs m Q X hs => Or.inl (Or.inl (Or.inl (h xs m Q X hs))))
  have hLEx : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      sfAlgLevelAlgEnv.Has nm S → Γ.Has nm S :=
    fun h xs m Q X hs => Or.inr (h xs m Q X hs)
  have hSatCoreAll : lkUnivRtCoreEnv.Sat lkUnivRtCoreSpecsTable :=
    Env.Sat.ofTable_self lkUnivRtCoreSpecs_nodup_l
  obtain ⟨hsatFull, _⟩ := sat_append_split_l hSatCoreAll
  obtain ⟨hF0, _⟩ := sat_append_split_l hsatFull
  obtain ⟨hF1, _⟩ := sat_append_split_l hF0
  obtain ⟨hF2, hsatAlgB⟩ := sat_append_split_l hF1
  obtain ⟨hsatCore, _⟩ := sat_append_split_l hF2
  obtain ⟨hC0, hsatStrUp⟩ := sat_append_split_l hsatCore
  obtain ⟨hC1, _⟩ := sat_append_split_l hC0
  obtain ⟨hC2, hsatNL⟩ := sat_append_split_l hC1
  obtain ⟨hsatMh, hsatObj⟩ := sat_append_split_l hC2
  have hSatEx : sfAlgLevelAlgEnv.Sat sfAlgLevelExtraSpecs :=
    Env.Sat.ofTable_self sfAlgLevelExtraSpecs_nodup
  have hU := sfUnifiedCompiledCalleeEnv_compiled Ψ
  have hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec := hLCore (has_of_sat_mem_l hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_l mheapSpecs))
  have hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec := hLCore (has_of_sat_mem_l hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_l mheapSpecs))
  have hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec := hLCore (has_of_sat_mem_l hsatMh (by
    dsimp only [multiHeapSpecs]; apply List.mem_append_right; mem_spec_l mheapSpecs))
  have hAlloc : Γ.Has "lk_alloc_ctor" lkAllocCtorRegionSpec :=
    hLCore (has_of_sat_mem_l hsatObj (by mem_spec_l lkCoreLeanObjSpecs))
  have hSet : Γ.Has "lk_ctor_set" lkCtorSetSpec :=
    hLCore (has_of_sat_mem_l hsatObj (by mem_spec_l lkCoreLeanObjSpecs))
  have hSetU64 : Γ.Has "lk_ctor_set_uint64" lkCtorSetU64Spec :=
    hLCore (has_of_sat_mem_l hsatObj (by mem_spec_l lkCoreLeanObjSpecs))
  have hMix : Γ.Has "lk_mix_hash" lkMixHashSpec :=
    hLCore (has_of_sat_mem_l hsatNL (by mem_spec_l lkCoreNameLevelSpecs))
  have hLD : Γ.Has "lk_level_data" lkLevelDataSpec :=
    hLCore (has_of_sat_mem_l hsatNL (by mem_spec_l lkCoreNameLevelSpecs))
  have hMkData : Γ.Has "lk_level_mk_data" lkLevelMkDataSpec :=
    hLCore (has_of_sat_mem_l hsatNL (by mem_spec_l lkCoreNameLevelSpecs))
  have hGOff : Γ.Has "lk_level_get_offset" lkLevelGetOffsetSpec :=
    hLCore (has_of_sat_mem_l hsatStrUp (by mem_spec_l lkCoreStrUpdatersSpecs))
  have hCheap : Γ.Has "lk_level_is_already_norm_cheap" lkLevelIsAlreadyNormCheapSpec :=
    hLCore (has_of_sat_mem_l hsatStrUp (by mem_spec_l lkCoreStrUpdatersSpecs))
  have hNZ : Γ.Has "lk_level_is_never_zero" lkLevelIsNeverZeroSpec :=
    hLCore (has_of_sat_mem_l hsatStrUp (by mem_spec_l lkCoreStrUpdatersSpecs))
  have hNormLt : Γ.Has "lk_level_norm_lt" lkLevelNormLtSpec :=
    hLCore (has_of_sat_mem_l hsatAlgB (by mem_spec_l lkCoreAlgBaseSpecs))
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec := hLU hU.hRtCore.tag_has
  have hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec := hLU hU.hRtCore.ctorGet_has
  have hInc : Γ.Has "lk_inc" lkIncSpec := hLU hU.hRtCore.inc_has
  have hDec : Γ.Has "lk_dec" lkDecExtCoreSpec := hLU hU.hDecExt
  have hNEq : Γ.Has "lk_name_eq" Core.ProofsCoreAlgName.lkNameEqSpec := hLU hU.hRtCore.nameEq_has
  have hEq : Γ.Has "lk_level_eq" lkLevelEqSpec := hLU hU.hRtCore.levelEq_has
  have hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec := hLU hU.hLvlMkSuccExt
  have hHead : Γ.Has "lk_list_head" lkListHeadSpec := hLU hU.hRtCore.listHead_has
  have hTail : Γ.Has "lk_list_tail" lkListTailSpec := hLU hU.hRtCore.listTail_has
  have hSetErr : Γ.Has "lk_tc_set_err" lkTcSetErrSpec := hLU hU.hLower.hSetErr
  have hMkMaxRaw : Γ.Has "lk_level_mk_max_raw" lkLevelMkMaxRawExtSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hMkIMaxRaw : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawExtSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hGLOff : Γ.Has "lk_level_get_level_offset" lkLevelGetLevelOffsetLiveSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hAddOff : Γ.Has "lk_level_add_offset" lkLevelAddOffsetTwoZoneSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hMkIMaxAux : Γ.Has "lk_level_mk_imax_aux" lkLevelMkIMaxAuxTwoZoneSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hFinish : Γ.Has "lk_level_finish_max" lkLevelFinishMaxTwoZoneSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hNorm : Γ.Has "lk_level_normalize" lkLevelNormalizeTwoZoneSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hGeqCore : Γ.Has "lk_level_is_geq_core" lkLevelIsGeqCoreTwoZoneSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hGeq : Γ.Has "lk_level_is_geq" lkLevelIsGeqTwoZoneSpec :=
    hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs))
  have hLevEqvBoth : Γ.Has "lk_level_is_equivalent" sfAlgLevelLevEqvSpec :=
    fun xs m Q X h => h.elim (fun h1 => hLU hU.hRtCore.levelEquiv_has xs m Q X h1)
      (fun h2 => hLEx (has_of_sat_mem_l hSatEx (by mem_spec_l sfAlgLevelExtraSpecs)) xs m Q X h2)
  have wpRow : ∀ {f : Fn} {S : Spec f.as f.rs},
      (∀ xs m Q X, S xs m Q X → Func.wp Γ f.body xs m Q X) →
      (f.name = f.name ∧ ∃ (has : f.as = f.as) (hrs : f.rs = f.rs),
        ∀ xs m Q X, S xs m Q X → Func.wpRoInd ro Γ Ψ f.body (has ▸ xs) m
          (fun r m' => Q (hrs ▸ r) m') X) :=
    fun h => ⟨rfl, rfl, rfl, fun xs m Q X hs => func_wp_to_wpRoInd_l (h xs m Q X hs)⟩
  dsimp only [TableImplRoInd, sfAlgLevelExtraFns, sfAlgLevelExtraSpecs, SpecEntry.eff]
  refine ⟨wpRow (lk_level_mk_max_raw_ext_wp Γ hLD hDec hMix hMkData hAlloc hSet hSetU64),
    wpRow (lk_level_mk_imax_raw_ext_wp Γ hLD hDec hMix hMkData hAlloc hSet hSetU64),
    wpRow (lk_level_get_level_offset_live_wp Γ hTag hGet),
    wpRow (lk_level_add_offset_twoZone_wp Γ hInc hMkSucc),
    wpRow (lk_level_mk_imax_aux_twoZone_wp Γ hTag hGet hInc hEq hMkIMaxRaw),
    wpRow (lk_level_finish_max_twoZone_wp Γ hDec hAddOff hEq hGLOff hGOff hMkMaxRaw hNormLt),
    wpRow (lk_level_normalize_twoZone_wp Γ hMalloc hRealloc hFree hInc hDec hTag hGet hCheap
      hGOff hGLOff hNZ hAddOff hMkIMaxAux hFinish),
    wpRow (lk_level_is_geq_core_twoZone_wp Γ hMalloc hFree hRealloc hTag hGet hGOff hGLOff hEq),
    wpRow (lk_level_is_geq_twoZone_wp Γ hMalloc hFree hRealloc hTag hDec hGet hNEq hEq hNorm
      hGeqCore),
    wpRow (lk_level_is_equivalent_twoZone_wp Γ hEq hNorm hDec hGeq),
    wpRow (lk_tc_level_list_equiv_wp Γ sfAlgLevelLevEqvSpec sfAlgLevelLevEqvSpec_mono
      hHead hLevEqvBoth hSetErr hTail),
    trivial⟩

private theorem lkTcLevelListEquivLoop_of_spec_imp {S1 S2 : Spec [i64, i64, i64, i64] [i32]}
    (hS2 : SpecMono S2) (hsub : ∀ xs m Q X, S1 xs m Q X → S2 xs m Q X) {tc rt pool : BitVec 64} :
    ∀ {n a b Q m},
      lkTcLevelListEquivLoop S1 tc rt pool n a b Q m →
      lkTcLevelListEquivLoop S2 tc rt pool n a b Q m
  | 0, _, _, _, _, h => h
  | _ + 1, _, _, _, _, ⟨ha, hb, h1, R1, hm1, h2, R2, hm2, hs⟩ =>
    ⟨ha, hb, h1, R1, hm1, h2, R2, hm2, hS2 _ _ _ _ _ _ (hsub _ _ _ _ hs) fun ⟨eq, ⟨⟩⟩ m3 hr => by
      dsimp only at hr ⊢
      by_cases he2 : eq = 2#32
      · simp only [he2, ↓reduceIte] at hr ⊢; exact hr
      · simp only [he2, ↓reduceIte] at hr ⊢
        by_cases he0 : eq = 0#32
        · simp only [he0, ↓reduceIte] at hr ⊢; exact hr
        · simp only [he0, ↓reduceIte] at hr ⊢
          rcases hr with ⟨t1, Rt1, hmt1, t2, Rt2, hmt2, hrec⟩
          exact ⟨t1, Rt1, hmt1, t2, Rt2, hmt2, lkTcLevelListEquivLoop_of_spec_imp hS2 hsub hrec⟩⟩

private theorem sfAlgLevelAlgEnv_levEqv_iff (xs m Q X) :
    sfAlgLevelAlgEnv "lk_level_is_equivalent" [i64, i64, i64, i64] [i32] xs m Q X ↔
      lkLevelIsEquivalentTwoZoneSpec xs m Q X := by
  constructor
  · intro h
    unfold sfAlgLevelAlgEnv Env.ofTable sfAlgLevelExtraSpecs at h
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩; · cases heq
    rcases h with ⟨⟨_, _, _⟩, hSpec⟩ | ⟨_, h⟩
    · dsimp only [SpecEntry.cast, SpecEntry.eff] at hSpec
      exact lkLevelIsEquivalentTwoZoneSpec_xfree xs m Q X _ hSpec
    · rcases h with ⟨⟨heq, _, _⟩, _⟩ | ⟨_, h⟩
      · cases heq
      · exact False.elim h
  · intro h
    have hSat : sfAlgLevelAlgEnv.Sat sfAlgLevelExtraSpecs :=
      Env.Sat.ofTable_self sfAlgLevelExtraSpecs_nodup
    exact has_of_sat_mem_l hSat (by mem_spec_l sfAlgLevelExtraSpecs) xs m Q X h

public section

/-- **Closed Zero-Mock Compiled Soundness (`sfAlgLevelCompiledEnv_sound`)**:
EVERY call accepted by `sfAlgLevelCompiledEnv Ψ` (`sfAssemblyExtEnv Ψ sfAlgLevelAlgEnv`) is
implemented by a real compiled C0 function `f` (in `sfAssemblyCoreMod.fns ++
lkTcStateLiveCertMod.fns` OR `sfAlgLevelExtraFns ⊆ lkSfFullMod.fns`) satisfying `Func.wpRoInd`
(`0` mocks, `0` externs, `0` exits, `0` `Env.override` shadowing!). -/
theorem sfAlgLevelCompiledEnv_sound (ro : RoState) (Ψ : CodeSpecEnv)
    (hΨM : ∀ p as bs, SpecMono (Ψ p as bs)) :
    ∀ nm as bs xs m Q X,
      sfAlgLevelCompiledEnv Ψ nm as bs xs m Q X →
      ∃ f, (f ∈ sfAssemblyCoreMod.fns ++ lkTcStateLiveCertMod.fns ∨ f ∈ sfAlgLevelExtraFns) ∧
        f.name = nm ∧ ∃ (has : f.as = as) (hrs : f.rs = bs),
          Func.wpRoInd ro (sfAlgLevelCompiledEnv Ψ) Ψ f.body
            (has ▸ xs) m (fun r m' => Q (hrs ▸ r) m') X := by
  intro nm as bs xs m Q X h
  rcases h with hAsm | hEx
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      sfAssemblyCompiledEnv_sound ro Ψ hΨM nm as bs xs m Q X hAsm
    exact ⟨f, Or.inl hf, hfn, has, hrs,
      wpRoInd_conseq ⟨⟨fun _ _ h => h, fun _ _ h => h⟩, fun _ _ h => h⟩
        (fun _ _ _ _ _ _ _ hg => Or.inl hg) (fun _ _ _ _ _ _ _ hp => hp)
        (fun _ _ hq => hq) (fun _ _ _ _ hx => hx) _ m hwp⟩
  · obtain ⟨f, hf, hfn, has, hrs, hwp⟩ :=
      envOfTable_impl_sound_l (sfAlgLevelExtraSpecs_tableImplRoInd ro Ψ) nm as bs xs m Q X hEx
    exact ⟨f, Or.inr hf, hfn, has, hrs, hwp⟩

theorem sfAlgLevelCompiledEnv_has_levelEquiv (Ψ : CodeSpecEnv) :
    (sfAlgLevelCompiledEnv Ψ).Has "lk_level_is_equivalent" lkLevelIsEquivalentTwoZoneSpec :=
  fun xs m Q X h => Or.inr ((sfAlgLevelAlgEnv_levEqv_iff xs m Q X).mpr h)

theorem sfAlgLevelCompiledEnv_has_levelListEquiv (Ψ : CodeSpecEnv) :
    (sfAlgLevelCompiledEnv Ψ).Has "lk_tc_level_list_equiv"
      (lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec) := by
  have hSat : sfAlgLevelAlgEnv.Sat sfAlgLevelExtraSpecs :=
    Env.Sat.ofTable_self sfAlgLevelExtraSpecs_nodup
  exact fun xs m Q X h =>
    Or.inr (has_of_sat_mem_l hSat (by mem_spec_l sfAlgLevelExtraSpecs) xs m Q X h)

/-- **Unconditional Discharge of `SfAssemblyDeltaAlgExt.levelListEquiv_alg_ok` (`1/2`)** directly
from real compiled C0 `lk_tc_level_list_equiv` on `sfAssemblyExtEnv Ψ sfAlgLevelAlgEnv`! -/
theorem sfAssembly_levelListEquiv_alg_ok (Ψ : CodeSpecEnv) :
    (sfAssemblyExtEnv Ψ sfAlgLevelAlgEnv).Has "lk_tc_level_list_equiv"
      (lkTcLevelListEquivSpec (sfAssemblyLevEqvSpec sfAlgLevelAlgEnv)) := by
  intro ⟨tc, ls1, ls2, ⟨⟩⟩ m Q X ⟨st, rt, pool, n, R, hptrs, hloop⟩
  refine sfAlgLevelCompiledEnv_has_levelListEquiv Ψ (tc, ls1, ls2, ()) m Q X
    ⟨st, rt, pool, n, R, hptrs, ?_⟩
  exact lkTcLevelListEquivLoop_of_spec_imp sfAlgLevelLevEqvSpec_mono
    (fun xs m0 Q0 X0 h => h.elim Or.inl fun h2 => Or.inr
      ((sfAlgLevelAlgEnv_levEqv_iff xs m0 Q0 X0).mp h2))
    hloop

end

/-! ## 3. Unconditional `SfUnifiedTcInvAt` Discharges (`0` Extra Hypotheses!) -/

private theorem liveLevelsIn_lkTcLevelListEquivLoop_noSize {rt tc st pool : BitVec 64}
    {lps : List LkName} {invM : LkHeapMap → Mem 64 → Prop}
    {SLevEqv : Spec [i64, i64, i64, i64] [i32]} {Q : Post [i32]}
    (hLive : ∀ H m, invM H m → LkLiveHeapInv rt H m)
    (hPtrs : ∀ H m, invM H m →
      ∃ R, (cell64 tc st ⋆ cell64 st rt ⋆ cell64 (st + 8#64) pool ⋆ R) m)
    (hlev : ∀ p1 p2 u1 u2 H m (Q' : Post [i32]),
      invM H m → LiveLevelIn H p1 u1 → LiveLevelIn H p2 u2 →
      (∀ r H' m', LkHeapExt H H' → invM H' m' →
        (r ≠ 2#32 → r ≠ 0#32 → ∀ v1 v2,
          lkLevelToVLevel lps u1 = some v1 → lkLevelToVLevel lps u2 = some v2 → v1.Equiv v2) →
        Q' (r, ()) m') →
      lkCps SLevEqv (rt, pool, p1, p2, ()) Q' m)
    (hsetErr : ∀ H m (Q' : Post []), invM H m →
      (∀ H' m', LkHeapExt H H' → invM H' m' → Q' () m') →
      lkCps lkTcSetErrSpec (tc, 15#32, 0#64, 0#64, 0#64, ()) Q' m) :
    ∀ {ls1 ls2 : List LkLevel} {p1 p2 : BitVec 64} {H : LkHeapMap} {m : Mem 64},
      invM H m → LiveLevelsIn H p1 ls1 → LiveLevelsIn H p2 ls2 →
      (∀ r H' m', LkHeapExt H H' → invM H' m' →
        (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps ls1 = some us1 →
          lkLevelsToVLevels lps ls2 = some us2 → VLevel.ListEquiv us1 us2) →
        Q (r, ()) m') →
      lkTcLevelListEquivLoop SLevEqv tc rt pool (Nat.min ls1.length ls2.length) p1 p2 Q m
  | [], [], p1, p2, H, m, hm, hp1, hp2, hQ => by
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact Or.inl (by decide)
    · rw [hp1, hp2]
      exact hQ 1#32 H m (LkHeapExt.refl H) hm
        fun _ us1 us2 h1 h2 => by cases h1; cases h2; exact .nil
  | [], _ :: _, p1, p2, H, m, hm, hp1, hp2, hQ => by
    have hlive := hLive H m hm
    rcases hp2 with ⟨_, _, hc2, _, _⟩
    obtain ⟨_, hns2, _, _, _⟩ := liveCtor_upHdrAt hlive hc2
    have hbit2 : (p2 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns2; simpa using hns2
    refine ⟨?_, ?_⟩
    · rw [hp1]; exact Or.inl (by decide)
    · rw [ite_eq_right (fun hc => hc.2 hbit2)]
      exact hQ 0#32 H m (LkHeapExt.refl H) hm fun hc => absurd hc (by decide)
  | _ :: _, [], p1, p2, H, m, hm, hp1, hp2, hQ => by
    have hlive := hLive H m hm
    rcases hp1 with ⟨_, _, hc1, _, _⟩
    obtain ⟨_, hns1, _, _, _⟩ := liveCtor_upHdrAt hlive hc1
    have hbit1 : (p1 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns1; simpa using hns1
    refine ⟨?_, ?_⟩
    · rw [hp2]; exact Or.inr (by decide)
    · rw [ite_eq_right (fun hc => hc.1 hbit1)]
      exact hQ 0#32 H m (LkHeapExt.refl H) hm fun hc => absurd hc (by decide)
  | u1 :: t1, u2 :: t2, p1, p2, H, m, hm, hp1, hp2, hQ => by
    have hlive := hLive H m hm
    rcases hp1 with ⟨h1p, t1p, hc1, hu1, ht1⟩
    rcases hp2 with ⟨h2p, t2p, hc2, hu2, ht2⟩
    obtain ⟨_, hns1, _, _, _⟩ := liveCtor_upHdrAt hlive hc1
    obtain ⟨_, hns2, _, _, _⟩ := liveCtor_upHdrAt hlive hc2
    have hbit1 : (p1 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns1; simpa using hns1
    have hbit2 : (p2 &&& 1#64) = 0#64 := by unfold isTaggedScalar at hns2; simpa using hns2
    obtain ⟨R1h, h1h⟩ := liveCtor_upField hlive hc1 (i := 0) (by simp)
    obtain ⟨R2h, h2h⟩ := liveCtor_upField hlive hc2 (i := 0) (by simp)
    rw [show Nat.min (u1 :: t1).length (u2 :: t2).length = Nat.min t1.length t2.length + 1 by
      simp [Nat.succ_min_succ]]
    refine ⟨hbit1, hbit2, ⟨h1p, R1h, h1h, ⟨h2p, R2h, h2h, ?_⟩⟩⟩
    refine hlev h1p h2p u1 u2 H m _ hm hu1 hu2 fun eq H3 m3 hext3 hm3 heqv => ?_
    dsimp only
    by_cases he2 : eq = 2#32
    · rw [ite_eq_left he2]
      exact hsetErr H3 m3 _ hm3 fun H4 m4 hext4 hm4 =>
        hQ 2#32 H4 m4 (LkHeapExt.trans hext3 hext4) hm4 fun hc => absurd hc (by decide)
    · rw [ite_eq_right he2]
      by_cases he0 : eq = 0#32
      · rw [ite_eq_left he0]
        exact hQ 0#32 H3 m3 hext3 hm3 fun hc => absurd hc (by decide)
      · rw [ite_eq_right he0]
        have hlive3 := hLive H3 m3 hm3
        have hc1' := lkTwoZoneCtor_monoOn hext3.1.to_lkHeapMonoOn trivial hc1
        have hc2' := lkTwoZoneCtor_monoOn hext3.1.to_lkHeapMonoOn trivial hc2
        obtain ⟨R1t, h1t⟩ := liveCtor_upField hlive3 hc1' (i := 1) (by simp)
        obtain ⟨R2t, h2t⟩ := liveCtor_upField hlive3 hc2' (i := 1) (by simp)
        refine ⟨t1p, R1t, h1t, ⟨t2p, R2t, h2t, ?_⟩⟩
        exact liveLevelsIn_lkTcLevelListEquivLoop_noSize (SLevEqv :=
          SLevEqv) hLive hPtrs hlev hsetErr hm3
          (liveLevelsIn_mono hext3.1 ht1) (liveLevelsIn_mono hext3.1 ht2)
          fun r H' m' hext' hm' htlEq =>
            hQ r H' m' (LkHeapExt.trans hext3 hext') hm' fun hr1 us1 us2 hl1 hl2 => by
              simp only [lkLevelsToVLevels] at hl1 hl2
              cases hlu1 : lkLevelToVLevel lps u1 with
              | none => rw [hlu1] at hl1; cases hl1
              | some v1 =>
                cases hlt1 : lkLevelsToVLevels lps t1 with
                | none => rw [hlu1, hlt1] at hl1; cases hl1
                | some vs1 =>
                  rw [hlu1, hlt1] at hl1; cases hl1
                  cases hlu2 : lkLevelToVLevel lps u2 with
                  | none => rw [hlu2] at hl2; cases hl2
                  | some v2 =>
                    cases hlt2 : lkLevelsToVLevels lps t2 with
                    | none => rw [hlu2, hlt2] at hl2; cases hl2
                    | some vs2 =>
                      rw [hlu2, hlt2] at hl2; cases hl2
                      exact .cons (heqv he2 he0 v1 v2 hlu1 hlu2) (htlEq hr1 vs1 vs2 hlt1 hlt2)

private theorem sfu_setErr_zero_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k c m}
    {Q : Post []}
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hQ : ∀ m', SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m' → Q () m') :
    lkTcSetErrSpec (cfg.base.tc, c, 0#64, 0#64, 0#64, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, hmem⟩
  refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
    by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
  by_cases herr : dyn.err ≠ 0#32
  · rw [ite_eq_left herr]
    exact hQ m ⟨hFr, dyn, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, hmem⟩
  · rw [ite_eq_right herr]; intro m1 hm1
    rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
    exact hQ m1 ⟨hFr, { dyn with err := c }, cs, R_pin, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
      h11, h12, h13, h14, h15, h16, by unfold lkTypeCheckerMem; fperm hm1⟩

private theorem borrowStepH_of_heapExt_l {S : BitVec 64 → Prop} {H H' : LkHeapMap}
    (he : LkHeapExt H H') : BorrowStepH S H H' :=
  borrowStepH_of_heapExt he

public section

/-- **Unconditional Real-Compiled `lk_level_is_equivalent` Spec on `SfUnifiedTcInvAt`**
(`0` extra hyps!): produces `lkLevelIsEquivalentTwoZoneSpec` directly on `SfUnifiedTcInvAt` with
ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`, ZERO `HeapReach` on borrowed `u1`/`u2`, preserving
exact `(R, A, F)` and `LkHeapExt H H'`! -/
theorem sfu_levelEquiv_twoZone_spec {InBound bud env oc lkenv v okV cfg Ψ}
    {fvSt H R A F Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]} {X : XPost}
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' →
      (r = (if (lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
               (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)
            then 1#32 else 0#32) ∨ r = 2#32) →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    lkLevelIsEquivalentTwoZoneSpec (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q X := by
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hlpR, hmem⟩
  let R_tot : BitVec 64 → Nat :=
    fun p => (rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p) + rcFull cfg.R_env R p
  let P_tc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ
  let Frest : Mem 64 → Prop := P_tc ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hAlg0 : LkAlgLevelHeapInv H R_tot := ⟨hwfH, hndH, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  refine lkLevelIsEquivalent_twoZone_sound hAlg0 hExtFr hu1 hu2
    (by dsimp only [Frest, P_tc]; fperm hmem)
    fun r H' m' hext' hAlg' hs' hm' hres hEqv => ?_
  obtain ⟨hwf', hnd', hmpz', hmpzB', hcs0', hrc', hRlive'⟩ := hAlg'
  have hleAll : H ⊆_heap H' := hext'.1
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun p hp => hRlive p (by unfold rcSupp at *; dsimp only at *; omega))
    (LkHeapLeOn.anti (fun _ _ => trivial) hleAll) hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hleAll (fun _ _ _ _ => trivial) trivial hch
  have hlp' := liveLpsIn_mono hleAll hlp
  have hlpR' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin q + cfg.R_env q)) dyn.lpP :=
    hlpR.imp id fun hR => heapReach_of_heapLeOn
      (liveFootprint_reach hndH fun q hq => hRlive q
        (by unfold rcSupp rcFull at *; dsimp only at *; omega))
      (LkHeapLeOn.anti (fun _ _ => trivial) hleAll) (fun _ h => TwoZoneReach.root h) _ hR
  have hmEnv' : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hE => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by unfold rcSupp rcFull at *; dsimp only at *; omega))
      (LkHeapLeOn.anti (fun _ _ => trivial) hleAll) hE)
      (by dsimp only [Frest, P_tc] at hm'; fperm hm')
  exact hQ r H' m' hext' ⟨hFr, dyn, cs, R_pin, hdisjA, hwf', hnd',
    lkTempState_to_heapTcWf htc hs', hmpz', hmpzB', hcs0', hrc', hRlive',
    hcs', hfl, hcompat, hndV, hch', hlp', hlpR', by fperm hmEnv'⟩ hres (fun h2 h0 => hEqv h2 h0 lps)

/-- **Unconditional Real-Compiled `lk_level_is_equivalent` on `SfUnifiedTcInvAt` (`0` extra
hyps!)**:
Executes real compiled `lk_level_is_equivalent` (`lkLevelIsEquivalentTwoZoneSpec`) directly on
`SfUnifiedTcInvAt` with **ZERO `LkBaseWorld`**, **ZERO `lkLevelSize < 2^60`**, **ZERO `HeapReach`**
on borrowed `u1`/`u2`, preserving exact `(R, A, F)` and `LkHeapExt H H'` (`BorrowStepH S H H'`),
returning BOTH the exact Lean 4.38.0 equivalence boolean AND `VLevel.Equiv` soundness! -/
theorem sfu_levelEquiv_twoZone_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]}
    (hSpec : Γ.Has "lk_level_is_equivalent" lkLevelIsEquivalentTwoZoneSpec)
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' →
      (r = (if (lu1 == lu2) || (lkLevelNormalizeLex lu1 == lkLevelNormalizeLex lu2) ||
               (lkLevelIsGeqBool lu1 lu2 && lkLevelIsGeqBool lu2 lu1)
            then 1#32 else 0#32) ∨ r = 2#32) →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    Γ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) :=
  hSpec _ _ _ _ (sfu_levelEquiv_twoZone_spec hm hu1 hu2 hQ)

/-- **Unconditional Real-Compiled `lk_tc_level_list_equiv` on `SfUnifiedTcInvAt` (`0` extra
hyps!)**:
Executes real compiled `lk_tc_level_list_equiv` (`lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec`)
directly on `SfUnifiedTcInvAt` with **ZERO `LkBaseWorld`** and **ZERO `lkLevelSize < 2^60`**,
preserving exact `(R, A, F)` and `LkHeapExt H H'` and proving `r = 1#32 →
  VLevel.ListEquiv us1 us2`! -/
theorem sfu_levelListEquiv_twoZone_ok {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k p1 p2 ls1 ls2 m} {Q : Post [i32]}
    (hSpec : Γ.Has "lk_tc_level_list_equiv" (lkTcLevelListEquivSpec sfAlgLevelLevEqvSpec))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (hp1 : LiveLevelsIn H p1 ls1) (hp2 : LiveLevelsIn H p2 ls2)
    (hQ : ∀ r H' m', LkHeapExt H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (R, A, F) Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps ls1 = some us1 →
        lkLevelsToVLevels lps ls2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') :
    Γ "lk_tc_level_list_equiv" [i64, i64, i64] [i32] (cfg.base.tc, p1, p2, ()) m Q
      (fun _ _ _ _ => False) := by
  have hPtrs : ∀ H0 m0, SfUnifiedTcInvAt cfg Ψ fvSt H0 (R, A, F) Δ lps k m0 →
      ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
        cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m0 := by
    intro H0 m0 hm0
    rcases hm0 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem0⟩
    unfold lkTypeCheckerMem at hmem0; exact ⟨_, by fperm hmem0⟩
  obtain ⟨R0, hptrs0⟩ := hPtrs H m hm
  apply hSpec
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, Nat.min ls1.length ls2.length, R0, hptrs0, ?_⟩
  exact liveLevelsIn_lkTcLevelListEquivLoop_noSize (SLevEqv := sfAlgLevelLevEqvSpec)
    (fun H0 m0 hm0 => hm0.to_liveHeapInv) hPtrs
    (fun q1 q2 u1 u2 H0 m0 Q' hm0 hu1 hu2 hQ' => Or.inr <|
      sfu_levelEquiv_twoZone_spec hm0 hu1 hu2
        (fun r H' m' he' hm' _ heqv => hQ' r H' m' he' hm' heqv))
    (fun H0 m0 Q' hm0 hQ' => sfu_setErr_zero_ok hm0 fun m' hm' => hQ' H0 m' (LkHeapExt.refl H0) hm')
    hm hp1 hp2 hQ

end

/-! ## 4. `SfAssemblyInvHExt`, `15/15` `TcDeltaLowerOpsCastH`, & Candid Obstructions -/

private theorem liveVLCtxChainWfCastB_back_l {InBound bud env oc lkenv lps v}
    {H0 H : LkHeapMap} {R0 T : BitVec 64 → Nat}
    (hs : LkTempState H0 R0 H T) :
    ∀ {p es}, LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H p es →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H0 p es
  | _, [], h => h
  | p, (_, .vlam _) :: _, h => by
    obtain ⟨hRev, hCl⟩ := lkTempState_rev_H0 hs
    rcases h with ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u, hc, hdc, hi, hf, hu, ht,
      hfv, hlc, hcoh, htr, hBu, htyS, hr⟩
    have hH0 : ∃ o0, H0 p = some o0 := by
      rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
      · cases h0 : H0 p with
        | some o0 => exact ⟨o0, rfl⟩
        | none =>
          rcases (hs.2.2.2.2.1 p o h0 ho).2 with ⟨ht1, _⟩ | ⟨ht2 | ht3, _⟩
          · rw [ht1] at htag; cases htag
          · rw [ht2] at htag; cases htag
          · rw [ht3] at htag; cases htag
      · cases hp
    exact liveVLCtxChainWfCastB_mono_on hRev hCl (Or.inr (Or.inr hH0))
      ⟨dp, np, idxp, fidp, unp, typ, idx, fid, un, tyE, bi, u, hc, hdc, hi, hf, hu, ht, hfv, hlc,
        hcoh, htr, hBu, htyS, hr⟩
  | p, (_, .vlet _ _) :: _, h => by
    obtain ⟨hRev, hCl⟩ := lkTempState_rev_H0 hs
    rcases h with ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u, hc, hdc, hi, hf,
      hu, ht, hv, hfv, hlc1, hlc2, hcoh1, hcoh2, htrt, htrv, hBu, htyS, hvalT, hr⟩
    have hH0 : ∃ o0, H0 p = some o0 := by
      rcases hc with ⟨_, _, ⟨o, ho, htag, _, _⟩ | ⟨_, hp, _⟩⟩
      · cases h0 : H0 p with
        | some o0 => exact ⟨o0, rfl⟩
        | none =>
          rcases (hs.2.2.2.2.1 p o h0 ho).2 with ⟨ht1, _⟩ | ⟨ht2 | ht3, _⟩
          · rw [ht1] at htag; cases htag
          · rw [ht2] at htag; cases htag
          · rw [ht3] at htag; cases htag
      · cases hp
    exact liveVLCtxChainWfCastB_mono_on hRev hCl (Or.inr (Or.inr hH0))
      ⟨dp, np, idxp, fidp, unp, typ, valp, idx, fid, un, tyE, valE, u, hc, hdc, hi, hf, hu, ht,
        hv, hfv, hlc1, hlc2, hcoh1, hcoh2, htrt, htrv, hBu, htyS, hvalT, hr⟩

public section

/-- The `3` genuine read-only AST/level-offset invariants of `SfAssemblyHeapWf` (dropping ONLY
the now-obsolete `LkHeapLevelSizeWf`, which is NOT needed by `lk_level_is_equivalent_twoZone_wp`
and NOT preserved across OOM sticky-freeze of normalized levels!). -/
@[expose] def SfAssemblyHeapWfCore (H : LkHeapMap) : Prop :=
  (∀ p e, LiveExprIn H p e → lkExprAppNumArgs e < 2 ^ 61) ∧
  (∀ ci cinfo, LiveCInfoIn H ci cinfo →
    lkExprLevelsReduced cinfo.toConstantVal.type ∧
    lkExprLevelsDepthLt cinfo.toConstantVal.type (2 ^ 63)) ∧
  (∀ lsP lvls, LiveLevelsIn H lsP lvls → ∀ u ∈ lvls, u.getOffset < 2 ^ 63)

theorem sfAssemblyHeapWf_to_core {H : LkHeapMap} (h : SfAssemblyHeapWf H) :
    SfAssemblyHeapWfCore H := ⟨h.2.1, h.2.2.1, h.2.2.2⟩

theorem sfAssemblyHeapWfCore_of_tempState {H0 H : LkHeapMap} {R0 T : BitVec 64 → Nat}
    (hs : LkTempState H0 R0 H T) (hw0 : SfAssemblyHeapWfCore H0) :
    SfAssemblyHeapWfCore H :=
  ⟨fun p e he => (lkTempState_liveExpr_back hs he).elim (hw0.1 p e)
     fun ⟨_, hfv⟩ => by rw [hfv]; simp [lkExprAppNumArgs],
   fun ci cinfo hci => hw0.2.1 ci cinfo (lkTempState_liveCInfo_back hs hci),
   fun lsP lvls hls => hw0.2.2 lsP lvls (lkTempState_liveLevels_back hs hls)⟩

/-- **Exact-RC Framed Assembly Invariant (`SfAssemblyInvHExt`)**:
identical to `SfAssemblyInvH` except carrying `LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem` (fixing
unframed `delStack` aliasing, holds for EVERY real frame including top-level `AllocMap.empty` and
all `TcFrame.pushAlloc` buffers!) and `SfAssemblyHeapWfCore` (dropping ONLY obsolete
`LkHeapLevelSizeWf`). -/
@[expose] def SfAssemblyInvHExt {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (H : LkHeapMap) (Fr : SfAssemblyFrame) (Δ : VLCtx) (lps : List LkName)
    (k : Nat) (m : Mem 64) : Prop :=
  LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem ∧
  ∃ fvSt R,
    SfUnifiedTcBodyAt cfg Ψ fvSt H R Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m ∧
    SfAssemblyHeapWfCore H ∧
    (∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)

theorem sfAssemblyInvH_to_ext {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m) :
    SfAssemblyInvHExt cfg Ψ H Fr Δ lps k m :=
  let ⟨fvSt, R, hb, hw, hp⟩ := hm; ⟨hFr, fvSt, R, hb, sfAssemblyHeapWf_to_core hw, hp⟩

/-- Real compiled `lk_level_is_equivalent` on `SfUnifiedTcBodyAt` (any `LkExtFramed A F` state!),
preserving exact `R`, `SfUnifiedTcBodyAt` (including `hLc`, `hLu`, and live `lkNameGenMem`),
`SfAssemblyHeapWfCore`, `LkHeapExt H H'`, and `cell64 (tc + 8#64) h`! -/
theorem sfb_levelEquiv_twoZone_ok {InBound bud env oc lkenv v okV cfg Ψ}
    {fvSt H R A F Δ lps k u1 u2 lu1 lu2 m} {Q : Post [i32]}
    (hFr : LkExtFramed A F)
    (hb : SfUnifiedTcBodyAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H R A F Δ lps k m)
    (hw : SfAssemblyHeapWfCore H) (hu1 : LiveLevelIn H u1 lu1) (hu2 : LiveLevelIn H u2 lu2)
    (hQ : ∀ r H' m', LkHeapExt H H' → SfAssemblyHeapWfCore H' →
      SfUnifiedTcBodyAt cfg Ψ fvSt H' R A F Δ lps k m' →
      (∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
        ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m') →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps lu1 = some l1 → lkLevelToVLevel lps lu2 = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    lkLevelIsEquivalentTwoZoneSpec (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hb with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0,
    hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
  let R_tot : BitVec 64 → Nat :=
    fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p) + rcFull cfg.R_env R p
  let P_tc : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ
  let Frest : Mem 64 → Prop := P_tc ⋆ cs.mem cfg.base.st ⋆ F
  have hExtFr : LkExtFramed (allocMapUnion cs.bufLive A) Frest := sfu_extFramed hFr hcs
  have hAlg0 : LkAlgLevelHeapInv H R_tot := ⟨hwfH, hndH, hmpz, hmpzB, hcs0, hrc, hRlive⟩
  refine lkLevelIsEquivalent_twoZone_sound hAlg0 hExtFr hu1 hu2
    (by dsimp only [Frest, P_tc]; fperm hmem)
    fun r H' m' hext' hAlg' hs' hm' _ hEqv => ?_
  obtain ⟨hwf', hnd', hmpz', hmpzB', hcs0', hrc', hRlive'⟩ := hAlg'
  have hleAll : H ⊆_heap H' := hext'.1
  have hcs' := sfUnifiedCachesWf_mono_on hndH
    (fun p hp => hRlive p (by unfold rcSupp at *; dsimp only at *; omega))
    (LkHeapLeOn.anti (fun _ _ => trivial) hleAll) hcs
  have hch' := liveVLCtxChainWfCastB_mono_on hleAll (fun _ _ _ _ => trivial) trivial hch
  have hLc' : ∀ (Δ0 : VLCtx) p,
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p Δ0.entries →
      SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ0 :=
    fun Δ0 p hp' => hLc Δ0 p (liveVLCtxChainWfCastB_back_l hs' hp')
  have hLu' : ∀ (Δ0 : VLCtx) p1 p2,
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p1 Δ0.entries →
      LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H' p2 Δ0.entries → p1 = p2 :=
    fun Δ0 p1 p2 h1 h2 =>
      hLu Δ0 p1 p2 (liveVLCtxChainWfCastB_back_l hs' h1) (liveVLCtxChainWfCastB_back_l hs' h2)
  have hlp' := liveLpsIn_mono hleAll hlp
  have hng' := liveNameIn_mono hleAll hng
  have hmEnv' : (lkEnvLiveMemVerCov H' cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
       lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
         cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
         dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
       cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
       cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
       lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
       cs.mem cfg.base.st ⋆
       cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
       SfUnifiedHooksMem cfg Ψ ⋆ F)) m' :=
    sep_mono (fun _ hE => lkEnvLiveMemVerCov_mono_on hndH
      (fun p hp => hRlive p (by unfold rcSupp rcFull at *; dsimp only at *; omega))
      (LkHeapLeOn.anti (fun _ _ => trivial) hleAll) hE)
      (by dsimp only [Frest, P_tc] at hm'; fperm hm')
  have hhd' : ∀ h, (∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m) →
      ∃ R0', (cell64 (cfg.base.tc + 8#64) h ⋆ R0') m' := fun h ⟨R0, hh⟩ => by
    have hEq : h = dyn.head :=
      Option.some.inj ((loadVal_cell64 hh).symm.trans
        (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
    rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv'; exact ⟨_, by fperm hmEnv'⟩
  exact hQ r H' m' hext' (sfAssemblyHeapWfCore_of_tempState hs' hw)
    ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwf', hnd', lkTempState_to_heapTcWf htc hs',
      hmpz', hmpzB', hcs0', hrc', hRlive', hcs', hfl, hcompat, hndV, hch', hLc', hLu', hlp', hng',
      by fperm hmEnv'⟩ hhd' (fun h2 h0 => hEqv h2 h0 lps)

/-- **Real-Compiled `levelEquiv_ok` on `SfAssemblyInvHExt` (verbatim `SfAssemblyCicRcBoundary`
signature, ZERO mock `Γalg`, ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!)**. -/
theorem sfAssemblyExt_levelEquiv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k u1 u2 u1E u2E m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvHExt cfg Ψ H Fr Δ lps k m)
    (_hfp : LiveFootprint H S) (hu1 : LiveLevelIn H u1 u1E) (hu2 : LiveLevelIn H u2 u2E)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfAssemblyInvHExt cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    sfAlgLevelCompiledEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) := by
  obtain ⟨hFr, fvSt, R, hb, hw, hp⟩ := hm
  apply sfAlgLevelCompiledEnv_has_levelEquiv Ψ
  exact sfb_levelEquiv_twoZone_ok hFr hb hw hu1 hu2 fun r H' m' he' hw' hb' hhd' heqv =>
    hQ r H' m' (borrowStepH_of_heapExt_l he')
      ⟨hFr, fvSt, R, hb', hw', fun h hh => hhd' h (hp h hh)⟩ heqv

/-- Direct bridge from unmodified `SfAssemblyInvH` + `LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem` to
real compiled `lk_level_is_equivalent` (producing `SfAssemblyInvHExt` and `BorrowStepH S H H'`). -/
theorem sfAssembly_levelEquiv_of_extFramed {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H S Fr Δ lps k u1 u2 u1E u2E m}
    {Q : Post [i32]} (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hm : SfAssemblyInvH cfg Ψ H Fr Δ lps k m)
    (hfp : LiveFootprint H S) (hu1 : LiveLevelIn H u1 u1E) (hu2 : LiveLevelIn H u2 u2E)
    (hQ : ∀ r H' m', BorrowStepH S H H' → SfAssemblyInvHExt cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') :
    sfAlgLevelCompiledEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False) :=
  sfAssemblyExt_levelEquiv_ok (sfAssemblyInvH_to_ext hFr hm) hfp hu1 hu2 hQ

/-- **Real-Compiled `lk_tc_level_list_equiv` on `SfAssemblyInvHExt`** (ZERO `lkLevelSize < 2^60`,
ZERO mock `Γalg`!). -/
theorem sfAssemblyExt_levelListEquiv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k tl sl l1 l2 m}
    {Q : Post [i32]}
    (hm : SfAssemblyInvHExt cfg Ψ H Fr Δ lps k m)
    (h1 : LiveLevelsIn H tl l1) (h2 : LiveLevelsIn H sl l2)
    (hQ : ∀ r H' m', LkHeapExt H H' → SfAssemblyInvHExt cfg Ψ H' Fr Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') :
    sfAlgLevelCompiledEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.base.tc, tl, sl, ()) m Q (fun _ _ _ _ => False) := by
  have hLive : ∀ H0 m0, SfAssemblyInvHExt cfg Ψ H0 Fr Δ lps k m0 →
      LkLiveHeapInv cfg.base.rt H0 m0 := fun _ _ ⟨_, _, _, hb, _, _⟩ => hb.to_liveHeapInv
  have hPtrs : ∀ H0 m0, SfAssemblyInvHExt cfg Ψ H0 Fr Δ lps k m0 →
      ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
        cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m0 := by
    intro _ _ ⟨_, _, _, hb, _, _⟩
    rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs0⟩ := hPtrs H m hm
  apply sfAlgLevelCompiledEnv_has_levelListEquiv Ψ
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, Nat.min l1.length l2.length, R0, hptrs0, ?_⟩
  exact liveLevelsIn_lkTcLevelListEquivLoop_noSize (SLevEqv := sfAlgLevelLevEqvSpec) hLive hPtrs
    (fun q1 q2 u1 u2 H0 m0 Q' ⟨hFr0, fvSt, R, hb0, hw0, hp0⟩ hu1 hu2 hQ' => Or.inr <|
      sfb_levelEquiv_twoZone_ok hFr0 hb0 hw0 hu1 hu2 fun r H' m' he' hw' hb' hhd' heqv =>
        hQ' r H' m' he' ⟨hFr0, fvSt, R, hb', hw', fun h hh => hhd' h (hp0 h hh)⟩ heqv)
    (fun H0 m0 Q' ⟨hFr0, fvSt, R, hb0, hw0, hp0⟩ hQ' => by
      -- `lk_tc_set_err(tc, 15, 0, 0, 0)` does NOT modify `H` at all (`H' = H0`)!
      rcases hb0 with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1a, h2a, h3a, h4a, h5a, h6a, h7a, h8a,
        h9a, h10a, hfl, h11a, h12a, h13a, h14a, h15a, h16a, h17a, hmem⟩
      refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
        by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
      by_cases herr : dyn.err ≠ 0#32
      · rw [ite_eq_left herr]
        exact hQ' H0 m0 (LkHeapExt.refl H0)
          ⟨hFr0, fvSt, R, ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1a, h2a, h3a, h4a, h5a, h6a, h7a,
            h8a, h9a, h10a, hfl, h11a, h12a, h13a, h14a, h15a, h16a, h17a, hmem⟩, hw0, hp0⟩
      · rw [ite_eq_right herr]; intro m1 hm1
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        refine hQ' H0 m1 (LkHeapExt.refl H0)
          ⟨hFr0, fvSt, R, ⟨{ dyn with err := 15#32 }, cs, R_pin, ngPfx, ngIdx, pfxNm, h1a, h2a,
            h3a, h4a, h5a, h6a, h7a, h8a, h9a, h10a, hfl, h11a, h12a, h13a, h14a, h15a, h16a, h17a,
            by unfold lkTypeCheckerMem; fperm hm1⟩, hw0, fun h hh => ?_⟩
        obtain ⟨Rh, hRh⟩ := hp0 h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hRh).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩)
    hm h1 h2 hQ

end

private theorem sfAssemblyExt_liveCore_l {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfAssemblyInvHExt cfg Ψ H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m ∧ UnivTcDefEqDeltaWpBase.LkHeapMpzWf H ∧
    LkHeapNoDanglingH H ∧
    ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
      (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
        cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) envP ⋆ R) m := by
  obtain ⟨_, _, _, hb, _, _⟩ := hm
  have hlive := hb.to_liveHeapInv
  rcases hb with ⟨_, _, _, _, _, _, _, _, hnd, _, _, hmpzB, _, _, _, _, _, _, _, _, _, _, _, _,
    hmem⟩
  unfold lkTypeCheckerMem at hmem
  exact ⟨hlive, fun p o a s d ls c hp hpay =>
    Nat.lt_trans (hmpzB p o a s d ls c hp hpay) (by decide), hnd, cfg.base.envP, _, by fperm hmem⟩

public section

/-- **Complete `15/15` Real-Compiled `TcDeltaLowerOpsCastH` on `SfAssemblyInvHExt` +
`sfAlgLevelCompiledEnv Ψ` (ZERO mock `Γalg`, ZERO `LkBaseWorld`, ZERO `lkLevelSize < 2^60`!)**:
discharges ALL `15` delta lower-layer externs — including `levelListEquiv_ok` backed by real
compiled `lk_tc_level_list_equiv` + `lk_level_is_equivalent`! -/
theorem sfAssemblyExt_tcDeltaLowerOpsCastH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfAssemblyInvHExt cfg Ψ) (sfAlgLevelCompiledEnv Ψ) := by
  let Γ := sfAlgLevelCompiledEnv Ψ
  have hEx := sfAssemblyCore_extraCompiledSpecs Ψ
  have hL : ∀ {e : SpecEntry} {s1 s2 : List SpecEntry}, e ∈ s1 → e ∈ s1 ++ s2 :=
    fun h => List.mem_append_left _ h
  have hR : ∀ {e : SpecEntry} {s1 s2 : List SpecEntry}, e ∈ s2 → e ∈ s1 ++ s2 :=
    fun h => List.mem_append_right _ h
  have hasEnvRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S := fun h =>
    lkTcStateFullCert_lift_ext (hL (hL (hL (hL (hL (hL (hL (hL (hR h)))))))))
  have hasDecl : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs → Γ.Has nm S := fun h =>
    lkTcStateFullCert_lift_ext (hL (hL (hL (hL (hL (hL (hL (hR h))))))))
  have hCtorGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hasEnvRt (by mem_spec_l lkEnvRuntimeSpecs)
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hasEnvRt (by mem_spec_l lkEnvRuntimeSpecs)
  have hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    hasEnvRt (by mem_spec_l lkEnvRuntimeSpecs)
  have hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec :=
    hasEnvRt (by mem_spec_l lkEnvRuntimeSpecs)
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    sfAssemblyCore_lift_ext (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.getAppFn_has
  have hCinfoNm : Γ.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0) :=
    hasDecl (by mem_spec_l lkEnvDeclFullSpecs)
  have hCinfoH : Γ.Has "lk_cinfo_hints" lkCinfoHintsSpec :=
    hasDecl (by mem_spec_l lkEnvDeclFullSpecs)
  have hRhCmp : Γ.Has "lk_rh_compare" lkRhCompareSpec :=
    hasDecl (by mem_spec_l lkEnvDeclFullSpecs)
  have hRhReg : Γ.Has "lk_rh_is_regular" (lkRhIsTagSpec 2#32) :=
    hasDecl (by mem_spec_l lkEnvDeclFullSpecs)
  have hIsDelta : Γ.Has "lk_tc_is_delta" (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    sfAssemblyCore_lift_ext hEx.has_isDelta
  exact
    { inv_wf := fun hm => let ⟨_, _, _, hb, _, _⟩ := hm; hb.to_heapWf
      inv_noDangling := fun hm => (sfAssemblyExt_liveCore_l hm).2.2.1
      inv_ptrs := fun hm => (sfAssemblyExt_liveCore_l hm).2.2.2
      ctorGet_const0 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_const_ctorGet0 (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      ctorGet_const1 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_const_ctorGet1 (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      ctorGet_fvar0 := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_fvar_ctorGet0 (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      ctorGet_proj0 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_proj_ctorGet0_closed (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      ctorGet_proj1 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_proj_ctorGet1_closed (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      ctorGet_proj2 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_proj_ctorGet2_closed (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hTag _ _ _ _ (liveExprIn_lkObjTagSpec (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      nameEq_ok := fun _ _ _ _ _ _ _ _ n1 n2 _ _ hm h1 h2 hQ => by
        obtain ⟨hlive, hmpz, _⟩ := sfAssemblyExt_liveCore_l hm
        apply hNameEq
        exact liveNameIn_lkNameEqSpec hlive hmpz h1 h2 (hQ _ fun hr => by
          by_cases heq : n1 = n2
          · exact heq
          · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
      natBeq_ok := fun _ _ _ _ _ _ _ _ i1 i2 _ _ hm h1 h2 hQ => by
        obtain ⟨hlive, hmpz, _⟩ := sfAssemblyExt_liveCore_l hm
        apply hNatBeq
        exact liveNatIn_lkNatBeqRoSpec hlive hmpz h1 h2 (hQ _ fun hr => by
          by_cases heq : i1 = i2
          · exact heq
          · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
      levelListEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
        sfAssemblyExt_levelListEquiv_ok hm h1 h2 hQ
      getAppFn_ok := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hGetAppFn _ _ _ _ (liveExprIn_lkExprGetAppFnSpec (sfAssemblyExt_liveCore_l hm).1 hd hQ)
      isDelta_ok := fun H Fr Δ lps k e eE m Q hm hd hQ => by
        obtain ⟨hlive, _, _, envP, R0, hptrs⟩ := sfAssemblyExt_liveCore_l hm
        have hEnvEq : envP = cfg.base.envP := by
          obtain ⟨_, _, _, hb, _, _⟩ := hm
          rcases hb with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            hmem⟩
          exact Option.some.inj ((loadVal_cell64 (by fperm hptrs)).symm.trans
            (loadVal_cell64 (by fperm hmem)))
        subst hEnvEq
        refine hIsDelta _ _ _ _ (liveExprIn_lkTcIsDeltaSpec
          (rt := cfg.base.rt) (tc := cfg.base.tc) (st := cfg.base.st) (pool := cfg.base.pool)
          (envP := cfg.base.envP) (invM := fun H0 m0 => SfAssemblyInvHExt cfg Ψ H0 Fr Δ lps k m0)
          (R := R0) hm (fun _ _ hm0 => (sfAssemblyExt_liveCore_l hm0).1) hptrs hd
          (fun nmP nm H0 m0 Q' hm0 _ _ _ hnm hQ' => by
            -- Pure read-only `lk_env_find_rt` lookup directly from `lkEnvLiveMemVerCov`!
            obtain ⟨hFr0, fvSt, R1, hb0, hw0, hp0⟩ := hm0
            have hLH := hb0.to_liveHeapInv
            have hwf := hb0.to_heapWf
            rcases hb0 with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1b, h2b, h3b, htc, h5b, h6b,
              h7b, h8b, h9b, h10b, hfl, h11b, h12b, h13b, h14b, h15b, h16b, h17b, hmem0⟩
            let RenvRest : Mem 64 → Prop :=
              LkTwoZoneExtInv cfg.base.rt H0 LkPersistMap.empty
                (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
              lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
                cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
                dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
              cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
              cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
              lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
              cs.mem cfg.base.st ⋆
              cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
              SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
            have hFenvVer : (lkEnvLiveMemVer H0 cfg.base.envP cfg.base.envVer lkenv ⋆ RenvRest) m0
                := by
              have h0 : (lkEnvLiveMemVerCov H0 cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
                  RenvRest) m0 := by dsimp only [RenvRest]; fperm hmem0
              obtain ⟨m1, m2, hu, hd0, hev, hr⟩ := sep_iff.mp h0
              exact sep_iff.mpr ⟨m1, m2, hu, hd0, lkEnvLiveMemVerCov_to_ver hev, hr⟩
            have hFenv : (lkEnvLiveMem H0 cfg.base.envP lkenv ⋆ RenvRest) m0 := by
              obtain ⟨m1, m2, hu, hd0, hev, hr⟩ := sep_iff.mp hFenvVer
              exact sep_iff.mpr ⟨m1, m2, hu, hd0, hev.1, hr⟩
            have hEnvPow : ∀ cap Rc, (cell64 (cfg.base.envP + 8#64) cap ⋆ Rc) m0 → cap ≠ 0#64 →
                (cap &&& (cap - 1#64)) = 0#64 ∧ cap.toNat < 2 ^ 59 := by
              intro cap Rc hcap hne0
              obtain ⟨mE, mF, huE, hdE, ⟨hE0, _, hPowE⟩, _⟩ := sep_iff.mp hFenvVer
              obtain ⟨_, _, cE, _, _, _, _, _, _, _, _, _, _, _, _, _, hmE⟩ := hE0
              have hcapEq : cap = cE := by
                unfold lkEnvStructMem at hmE
                obtain ⟨Fe1, hE1⟩ : ∃ Fe1, (cell64 (cfg.base.envP + 8#64) cE ⋆ Fe1) mE :=
                  ⟨_, by fperm hmE⟩
                have h1 : (cell64 (cfg.base.envP + 8#64) cE ⋆ (Fe1 ⋆ Eq mF)) m0 := by
                  have := sep_iff.mpr ⟨mE, mF, huE, hdE, hE1, rfl⟩; fperm this
                exact Option.some.inj ((loadVal_cell64 hcap).symm.trans (loadVal_cell64 h1))
              subst hcapEq; exact hPowE cap _ (by unfold lkEnvStructMem at hmE; fperm hmE) hne0
            have hKeyEq : ∀ ciV, lkenv.find? nm = some ciV → ciV.name = nm := by
              intro ciV hfind
              obtain ⟨mE, _, _, _, hE0, _⟩ := sep_iff.mp hFenv
              obtain ⟨_, _, _, _, _, _, _, _, _, slots, _, _, _, _, hsnd, hcomp, _⟩ := hE0
              obtain ⟨ent, hmemE, hst, hnmE, _, _⟩ := hcomp nm ciV hfind
              obtain ⟨nm', ci', hnm', _, _, hciNm, hfind'⟩ := hsnd ent hmemE hst
              have hEqNm : nm' = nm := liveNameIn_func hwf hnm' hnmE
              rw [hEqNm, hfind] at hfind'; cases hfind'; exact hciNm.trans hEqNm
            exact lkEnvLiveMem_to_sfEnvFindLocal (pool := cfg.base.pool)
              (X := fun _ _ _ _ => False) hLH htc.1 hnm hFenv hEnvPow fun ci hci =>
              hQ' ci H0 m0 (LkHeapExt.refl H0) ⟨hFr0, fvSt, R1,
                ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, h1b, h2b, h3b, htc, h5b, h6b, h7b, h8b, h9b,
                  h10b, hfl, h11b, h12b, h13b, h14b, h15b, h16b, h17b, hmem0⟩, hw0, hp0⟩ fun hne =>
                let ⟨ciV, hL, hfind⟩ := hci hne; ⟨ciV, hL, hKeyEq ciV hfind⟩)
          hQ)
      cinfoName_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
        hCinfoNm _ _ _ _ (liveCInfoIn_lkCinfoNameSpec (sfAssemblyExt_liveCore_l hm).1 hc hQ)
      cinfoHints_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
        hCinfoH _ _ _ _
          (liveCInfoIn_lkCinfoHintsSpec (sfAssemblyExt_liveCore_l hm).1 hc fun hp rh hrh _ =>
            hQ hp ⟨rh, hrh⟩)
      rhCompare_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
        hRhCmp _ _ _ _
          (lkRhValAt_lkRhCompareSpec (liveRh_lkRhValAt (sfAssemblyExt_liveCore_l hm).1 h1)
            (liveRh_lkRhValAt (sfAssemblyExt_liveCore_l hm).1 h2) (hQ _))
      rhIsRegular_ok := fun _ _ _ _ _ _ _ _ _ hm hr hQ =>
        hRhReg _ _ _ _
          (lkRhValAt_lkRhIsRegularSpec (liveRh_lkRhValAt (sfAssemblyExt_liveCore_l hm).1 hr) hQ)
      psetContains_fail_ok := fun H Fr Δ lps k a b aE bE m Q hm _ ha hb hQ => by
        obtain ⟨hFr0, fvSt, R1, hb0, hw0, hp0⟩ := hm
        have hPset := sfAssemblyCore_lift_ext (Γalg := sfAlgLevelAlgEnv)
          (sfAssemblyCore_compiledCalleeEnv Ψ).hPsetContRc
        rcases hb0 with ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB,
          hcs0, hrc, hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, hmem⟩
        have hpsW := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        have hpsS := hcs.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        let ps := cs.pFail
        let TcTail : Mem 64 → Prop :=
          lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
            cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad
            dyn.d1 dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
          cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
          cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
          lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
          sfRestPsetMem cs .fail cfg.base.st ⋆
          cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
          lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
          SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
        have hmExt : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
            (ps.mem (cfg.base.st + 184#64) ⋆ TcTail)) m := by
          have hfoc := sfTcCaches_pset_focus .fail (by fperm hmem : (cs.mem cfg.base.st ⋆ _) m)
          dsimp only [TcTail, ps, SfPsetSlot.addr, sfGetPset] at hfoc ⊢; fperm hfoc
        rcases sep_pure_l.mp hmExt with ⟨_, hmCore⟩
        obtain ⟨w0, hmW0⟩ := lkZoneCore_unpack
          (by fperm hmCore : (LkZoneCoreInv cfg.base.rt H [] LkHeapMap.empty 0
            (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 ⋆
            (LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 184#64) ⋆ TcTail)) m)
        let Ftail : Mem 64 → Prop :=
          lkDelStackMem w0.rm [] w0.dsRest w0.dsCapBytes ⋆
          lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ TcTail
        obtain ⟨mMH, mR, huM, hdM, hmMH, hmR⟩ := sep_iff.mp (by
          dsimp only [LkZoneCoreData.mem] at hmW0; unfold SfPsetState.mem at hmW0
          dsimp only [Ftail]
          fperm hmW0 :
          (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆
           (lkRtMetaMem cfg.base.rt w0.rm ⋆ lkHeapObjsMem H w0.addrs ⋆
            lkExprPsetHdrMem (cfg.base.st + 184#64) ps.entries ps.cap ps.len ⋆
            lkExprPsetBufFoot ps.entries ps.cap ps.es ps.allocCap ⋆ Ftail)) m)
        have hLift : (MultiHeapInv cfg.base.rt w0.regs w0.live ⋆ Eq mR) m :=
          sep_iff.mpr ⟨mMH, mR, huM, hdM, hmMH, rfl⟩
        have hwf0 : LkMapHeapRcWf cfg.base.M w0.live H w0.addrs :=
          ⟨w0.nd, w0.domH, htc, fun p o hp' =>
            let hw0' := w0.objWf p o (Or.inl hp')
            ⟨hw0'.1, hw0'.2.1, hw0'.2.2.1, hw0'.2.2.2.1, hw0'.2.2.2.2.1, hw0'.2.2.2.2.2.1,
             hcs0 p o hp', hw0'.2.2.2.2.2.2⟩⟩
        let exprOf : BitVec 64 → LkExpr := open Classical in fun p =>
          if h : ∃ ee, LiveExprIn H p ee then Classical.choose h else .bvar 0
        apply hPset
        refine ⟨cfg.base.M, H, exprOf, aE, bE, w0.regs, w0.live, w0.rm, w0.addrs, ps.entries,
          ps.cap, ps.len, ps.es, ps.allocCap, Ftail, mR, hwf0, hLift, hmR, ha, hb,
          fun _ hne => ⟨(hpsW.2.2.2 hne).1, (hpsW.2.2.2 hne).2.1, fun ent hmE hsE _ _ => by
            obtain ⟨⟨eA, hA⟩, ⟨eB, hB⟩⟩ := hpsS ent hmE hsE
            dsimp only [exprOf]
            have hxA : ∃ ee, LiveExprIn H ent.a ee := ⟨eA, hA⟩
            have hxB : ∃ ee, LiveExprIn H ent.b ee := ⟨eB, hB⟩
            rw [dite_eq_left hxA, dite_eq_left hxB]
            exact ⟨Classical.choose_spec hxA, Classical.choose_spec hxB⟩⟩,
          fun ret regs' m' _ hm' _ => ?_⟩
        have h1 := sep_mono_r (fun _ hx => by subst hx; exact hmR) hm'
        let w' : LkZoneCoreData cfg.base.rt H [] LkHeapMap.empty 0
            (allocMapUnion cs.bufLive Fr.tcFr.allocs) 0 := { w0 with regs := regs' }
        have hcore' := lkZoneCore_pack w'
          (F := LkPersistMem LkPersistMap.empty ⋆ ps.mem (cfg.base.st + 184#64) ⋆ TcTail)
          (by dsimp only [LkZoneCoreData.mem, w', Ftail] at h1 ⊢; unfold SfPsetState.mem; fperm h1)
        have hmExt' : (LkTwoZoneExtInv cfg.base.rt H LkPersistMap.empty
            (allocMapUnion cs.bufLive Fr.tcFr.allocs) ⋆
            (ps.mem (cfg.base.st + 184#64) ⋆ TcTail)) m' :=
          sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩
        have h3 := sfTcCaches_pset_unfocus .fail
          (by dsimp only [SfPsetSlot.addr, TcTail] at hmExt' ⊢; fperm hmExt')
        have hmInv' : SfUnifiedTcBodyAt cfg Ψ fvSt H R1 Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m' :=
          ⟨dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc,
            hRlive, hcs, hfl, hcompat, hndV, hch, hLc, hLu, hlp, hng, by fperm h3⟩
        refine hQ ret H m' (LkHeapExt.refl H) ⟨hFr0, fvSt, R1, hmInv', hw0, fun h hh => ?_⟩
        obtain ⟨R0, hR0⟩ := hp0 h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hR0).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at h3; exact ⟨_, by fperm h3⟩ }

/-- **Direct `SF-D5b` `TcLowerDefEqDeltaPartCastH` (`5/5` second-half `DefEq` +
`try_unfold_proj_app{,_sort}`, unconditional across `Sort 0..8`!)** on `SfAssemblyInvHExt` +
`sfAlgLevelCompiledEnv Ψ` with **ZERO mock `Γalg`**! -/
theorem sfAssemblyExt_tcLowerDefEqDeltaPart_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfAssemblyInvHExt cfg Ψ) cfg.base.M
      (sfAlgLevelCompiledEnv Ψ)) :
    TcLowerDefEqDeltaPartCastH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.tc (SfAssemblyInvHExt cfg Ψ) (sfAlgLevelCompiledEnv Ψ) :=
  tcLowerDefEqDeltaPartCastH_of_lower hdm (tcLowerCicDeltaCastOpsH_of_cicInvH hcic)
    (sfAssemblyExt_tcDeltaLowerOpsCastH_of_compiled cfg Ψ)

/-! ### Candid Mathematical Obstruction Theorems on Unmodified `SfAssemblyInvH` -/

/-- **Candid Obstruction #1 (`lkLevelNormalize_breaks_size_lt_2_60`)**:
Proves formally that `lkLevelSize u < 2^60` (required by unmodified `SfAssemblyHeapWf.1 =
LkHeapLevelSizeWf`) is NOT preserved by `lkLevelNormalizeLex` — the explicit level
`u = succ (succ (max (param "a") (succ^(2^60 - 6) (param "b"))))` has `lkLevelSize u < 2^60`,
yet normalizing distributes BOTH `succ`s across BOTH branches of `max`, pushing
`lkLevelSize (lkLevelNormalizeLex u) ≥ 2^60`! (Our `lk_level_is_equivalent_twoZone_wp` NEVER
needs `lkLevelSize < 2^60`!) -/
theorem lkLevelNormalize_breaks_size_lt_2_60 :
    ∃ u : LkLevel,
      lkLevelSize u < 2 ^ 60 ∧ 2 ^ 60 ≤ lkLevelSize (lkLevelNormalizeLex u) := by
  let a : LkLevel := .param (.str .anonymous [97])
  let b : LkLevel := .param (.str .anonymous [98])
  let k : Nat := 2 ^ 60 - 6
  let bk : LkLevel := b.addOffset k
  let u : LkLevel := .succ (.succ (.max a bk))
  have hszAdd : ∀ m (x : LkLevel), lkLevelSize (x.addOffset m) = m + lkLevelSize x := by
    intro m x; induction m with
    | zero => simp [LkLevel.addOffset]
    | succ m ih => simp only [LkLevel.addOffset, lkLevelSize, ih]; omega
  have hgetOff : ∀ m (x : LkLevel), (x.addOffset m).getOffset = m + x.getOffset := by
    intro m x; induction m with
    | zero => simp [LkLevel.addOffset]
    | succ m ih => simp only [LkLevel.addOffset, LkLevel.getOffset, ih]; omega
  have hgetLvl : ∀ m (x : LkLevel), (x.addOffset m).getLevelOffset = x.getLevelOffset := by
    intro m x; induction m with
    | zero => rfl
    | succ m ih => simp only [LkLevel.addOffset, LkLevel.getLevelOffset, ih]
  have hcheapB : ∀ m, lkLevelIsAlreadyNormCheap (b.addOffset m) = true := fun m =>
    (lkLevelIsAlreadyNormCheap_iff_base _).mpr (Or.inr (Or.inl ⟨_, by rw [hgetLvl]; rfl⟩))
  have hszU : lkLevelSize u < 2 ^ 60 := by
    dsimp only [u, bk, lkLevelSize]; rw [hszAdd]; dsimp only [a, b, k, lkLevelSize]; omega
  have hne : (a == b) = false := beq_eq_false_iff_ne.mpr fun h => by
    dsimp only [a, b] at h; cases h
  have hnorm_add : ∀ (m : Nat),
      lkLevelNormalizeLex (.succ (.succ (.max a (b.addOffset (m + 1))))) =
        .max (.succ (.succ a)) (.succ (.succ (b.addOffset (m + 1)))) := by
    intro m
    let bm := b.addOffset (m + 1)
    have hltM : lkLevelNormLtLex a bm = true := by
      unfold lkLevelNormLtLex lkLevelNormLtLexCore
      rw [show a.getLevelOffset = a from rfl, show bm.getLevelOffset = b by rw [hgetLvl]; rfl]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      dsimp only [a, b]; decide
    have hflA : lkFlattenMax a = [a] := rfl
    have hflM : lkFlattenMax bm = [bm] := rfl
    rw [lkLevelNormalizeLex_of_base_max (u := .succ (.succ (.max a bm))) (l1 := a) (l2 := bm) rfl]
    rw [lkLevelNormalizeLex_of_cheap (u := a) (by decide),
      lkLevelNormalizeLex_of_cheap (u := bm) (hcheapB (m + 1)), hflA, hflM]
    have hsort : lkSortLevelsLex [a, bm] = [a, bm] := by
      simp only [lkSortLevelsLex, lkInsertSortedLex, hltM, ↓reduceIte]
    have hdedup : lkDedupMaxArgs [a, bm] = [a, bm] := by
      unfold lkDedupMaxArgs
      rw [show a.getLevelOffset = a from rfl, show bm.getLevelOffset = b by rw [hgetLvl]; rfl]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]; rfl
    have hdrop : lkDropSubsumedExplicit [a, bm] = [a, bm] := by
      unfold lkDropSubsumedExplicit
      have hne0 : (a.getLevelOffset == LkLevel.zero) = false :=
        beq_eq_false_iff_ne.mpr fun h => by dsimp only [a, LkLevel.getLevelOffset] at h; cases h
      simp only [hne0, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    rw [show (LkLevel.succ (.succ (.max a bm))).getOffset = 2 from rfl]
    unfold lkFinishMaxLex
    rw [List.cons_append, List.nil_append, hsort, hdedup, hdrop]
    rfl
  refine ⟨.succ (.succ (.max a (b.addOffset (2 ^ 60 - 7 + 1)))), ?_, ?_⟩
  · simp only [lkLevelSize, hszAdd]; dsimp only [a, b, lkLevelSize]; omega
  · rw [hnorm_add (2 ^ 60 - 7)]; simp only [lkLevelSize, hszAdd]; dsimp only [a, b, lkLevelSize]
    omega

/-- **Candid Obstruction #2 (`sfAssemblyInvH_unframed_delStack_aliasing`)**:
Proves formally that because unmodified `SfAssemblyInvH` (`SfUnifiedTcBodyAt`) drops
`LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem`, ANY state with `0 < w.rm.delCap` and `Fr = ⟨⟨empty, emp⟩,
head?⟩` ALSO satisfies `LkTwoZoneExtInv` at the alias map
`allocMapUnion ext0 (AllocMap.insert AllocMap.empty w.rm.delStack w.dsCapBytes)` on the EXACT
SAME memory `m0`! Growing `w.rm.delStack` during `lk_dec` frees `w.rm.delStack` from `live`, making
preservation of arbitrary unframed `Fr.tcFr.allocs` impossible without `LkExtFramed` (exactly why
`sfAssembly_checkLevel_of_extFramed`, `sfAssembly_dec_drop_owned_ok`, and `SfAssemblyInvHExt`
require `LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem`). -/
theorem sfAssemblyInvH_unframed_delStack_aliasing {rt : BitVec 64} {H : LkHeapMap}
    {ext0 : AllocMap} {F0 : Mem 64 → Prop} {m0 : Mem 64}
    (w : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext0 0)
    (hcapPos : 0 < w.rm.delCap)
    (hmW : (w.mem ⋆ LkPersistMem LkPersistMap.empty ⋆ F0) m0) :
    (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMapUnion ext0 (AllocMap.insert AllocMap.empty w.rm.delStack w.dsCapBytes)) ⋆
      F0) m0 := by
  obtain ⟨_, hdsLive, _⟩ := w.capPos hcapPos
  let ext' := allocMapUnion ext0 (AllocMap.insert AllocMap.empty w.rm.delStack w.dsCapBytes)
  have hextra' : ∀ p c, ext' p = some c → w.live p = some c := by
    intro p c hpc; unfold ext' allocMapUnion at hpc
    cases h1 : ext0 p with
    | some c1 => rw [h1] at hpc; cases hpc; exact w.extra p c h1
    | none =>
      rw [h1] at hpc; by_cases hpd : p = w.rm.delStack
      · subst hpd; rw [AllocMap.insert_self] at hpc; cases hpc; exact hdsLive
      · rw [AllocMap.insert_ne _ hpd] at hpc; simp [AllocMap.empty] at hpc
  have hliveDom' : ∀ p, (∃ c, w.live p = some c) ↔
      (p ∈ w.addrs ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < w.rm.delCap ∧ p = w.rm.delStack) ∨
       (∃ c, ext' p = some c) ∨
       ∃ q o lcap, (H q = some o ∨ LkHeapMap.empty q = some o) ∧
         o.pay.mpzBuf? = some (p, lcap)) := by
    intro p; constructor
    · intro hl
      rcases (w.liveDom p).mp hl with a | b | c | ⟨c, hc⟩ | d
      · exact Or.inl a
      · exact Or.inr (Or.inl b)
      · exact Or.inr (Or.inr (Or.inl c))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨c, by unfold ext' allocMapUnion; rw [hc]⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr d)))
    · rintro (a | b | c | ⟨c, hc⟩ | d)
      · exact (w.liveDom p).mpr (Or.inl a)
      · exact (w.liveDom p).mpr (Or.inr (Or.inl b))
      · exact (w.liveDom p).mpr (Or.inr (Or.inr (Or.inl c)))
      · exact ⟨c, hextra' p c hc⟩
      · exact (w.liveDom p).mpr (Or.inr (Or.inr (Or.inr (Or.inr d))))
  let w' : LkZoneCoreData rt H [] LkHeapMap.empty 0 ext' 0 :=
    { w with extra := hextra', liveDom := hliveDom' }
  have hcore' := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆ F0)
    (by dsimp only [LkZoneCoreData.mem, w']; fperm hmW)
  exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by fperm hcore'⟩

end

/-! ## 5. Direct `#assert_std3` Audit Guards (100% of Public Declarations) -/

#assert_std3 lkLevelIsEquivalentTwoZoneSpec
#assert_std3 lkLevelIsEquivalentTwoZoneSpec_mono
#assert_std3 lkLevelIsEquivalentTwoZoneSpec_xfree
#assert_std3 lk_level_is_equivalent_twoZone_wp
#assert_std3 lkLevelIsEquivalent_twoZone_sound
#assert_std3 sfAlgLevelLevEqvSpec
#assert_std3 sfAlgLevelLevEqvSpec_mono
#assert_std3 sfAlgLevelExtraFns
#assert_std3 sfAlgLevelExtraSpecs
#assert_std3 sfAlgLevelAlgEnv
#assert_std3 sfAlgLevelCompiledEnv
#assert_std3 sfAlgLevelExtraFns_sub_lkSfFullMod
#assert_std3 sfAlgLevelCompiledEnv_sound
#assert_std3 sfAlgLevelCompiledEnv_has_levelEquiv
#assert_std3 sfAlgLevelCompiledEnv_has_levelListEquiv
#assert_std3 sfAssembly_levelListEquiv_alg_ok
#assert_std3 sfu_levelEquiv_twoZone_spec
#assert_std3 sfu_levelEquiv_twoZone_ok
#assert_std3 sfu_levelListEquiv_twoZone_ok
#assert_std3 SfAssemblyHeapWfCore
#assert_std3 sfAssemblyHeapWf_to_core
#assert_std3 sfAssemblyHeapWfCore_of_tempState
#assert_std3 SfAssemblyInvHExt
#assert_std3 sfAssemblyInvH_to_ext
#assert_std3 sfb_levelEquiv_twoZone_ok
#assert_std3 sfAssemblyExt_levelEquiv_ok
#assert_std3 sfAssembly_levelEquiv_of_extFramed
#assert_std3 sfAssemblyExt_levelListEquiv_ok
#assert_std3 sfAssemblyExt_tcDeltaLowerOpsCastH_of_compiled
#assert_std3 sfAssemblyExt_tcLowerDefEqDeltaPart_of_compiled
#assert_std3 lkLevelNormalize_breaks_size_lt_2_60
#assert_std3 sfAssemblyInvH_unframed_delStack_aliasing

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
