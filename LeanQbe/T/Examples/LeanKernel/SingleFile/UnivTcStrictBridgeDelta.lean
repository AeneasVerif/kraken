/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic3
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
import LeanQbe.T.LeanLCNF.Runtime.Ref.BigNumMath
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Strict Bridge: `2/2` `DeltaAlgExt` + `15/15` `DeltaLowerOps` + `4` Obstructions
(`SingleFile/UnivTcStrictBridgeDelta`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) direct **`0`-`Γrem`**
discharge of:

1. **ALL `2/2` `SfAssemblyDeltaAlgExt` functions directly on `SfStrictTcInvH` +
   `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `SfAssemblyHeapWfCore`, `0` `lkLevelSize < 2^60`!):**
   - `sfStrict_levelEquiv_ok` (`lk_level_is_equivalent`, from `UnivTcStrictBridgeCic`),
   - `sfStrict_levelListEquiv_ok` (`lk_tc_level_list_equiv`, direct `LkTempState` + `LkExtFramed`
     proof with ZERO `lkLevelSize < 2^60` and ZERO `SfAssemblyHeapWfCore`!),
   - `SfStrictDeltaAlgDischarged` + `sfStrict_deltaAlgDischarged_of_fullCompiled`.
2. **ALL `15/15` `TcDeltaLowerOpsCastH` + `5/5` `TcLowerDefEqDeltaPartCastH` directly on
   `SfStrictTcInvH` + `sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `hcic` for the `15/15` lower ops!):**
   - `sfStrict_tcDeltaLowerOpsCastH_of_compiled`,
   - `sfStrict_tcLowerDefEqDeltaPart_of_compiled`.
3. **4 Candid `0`-Hypothesis (`isForall = false` on existential witnesses, compile-time
   `#eval`-checked!) Sharpness Obstructions:**
   - `obstruct_isBoolTrue_nonempty_levels`,
   - `obstruct_litType_empty_env`,
   - `obstruct_mapFind_infer_alpha_exact`,
   - `obstruct_mpzBound_strict_vs_le`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.LinkRec LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Ref (limbLenNat)
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
  (lkZoneCore_unpack lkZoneCore_pack LkZoneCoreData)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
  (limbLenNat_eq_of_nonzero_last limbLenNat_le_of_lt_pow)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprMap
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace (lkExprGetAppFnSpec)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.Cert
open LeanQbe.T.Examples.LeanKernel.Env.CertSegs
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDeclExtra
open LeanQbe.T.Examples.LeanKernel.Env.ProofsEnv
open LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastInv (isDefEqCastB_const_inv)
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
  hiding LkNoNonMissingSyntaxMData lkExprMemDet_of_no_nonmissing_syntax
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
  (SfTcDyn SfTcCaches SfPsetSlot SfPsetState lkEnvLiveMemVer)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
  (sfGetPset sfRestPsetMem sfTcCaches_pset_focus sfTcCaches_pset_unfocus)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpMapRc (LkMapHeapRcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase (rcFull)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase (allocMapUnion)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaCastBWpAll
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDeepWhnf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpDefEq
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
  (LkAlgLevelHeapInv lkTempState_to_heapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpEquiv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcStrictBridgeDelta leaked arch imports: {arch.toList}"

local macro "mem_spec_d" id:ident : tactic =>
  `(tactic| (dsimp only [$id:ident]; repeat first | exact List.mem_cons_self | apply
    List.mem_cons_of_mem))

private theorem liveLevelsIn_lkTcLevelListEquivLoop_sb {rt tc st pool : BitVec 64}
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
        exact liveLevelsIn_lkTcLevelListEquivLoop_sb (SLevEqv := SLevEqv)
          hLive hPtrs hlev hsetErr hm3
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

private theorem sfStrict_liveCore_d {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k m}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m) :
    LkLiveHeapInv cfg.base.rt H m ∧ UnivTcDefEqDeltaWpBase.LkHeapMpzWf H ∧
    LkHeapNoDanglingH H ∧
    ∃ (envP : BitVec 64) (R : Mem 64 → Prop),
      (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
        cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ cell64 (cfg.base.st + 16#64) envP ⋆ R) m := by
  have hlive := hm.to_liveHeapInv
  obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, hSt, _, _, _, _, _, _, _, _, hmem⟩, _⟩ := hm
  unfold lkTypeCheckerMem at hmem
  exact ⟨hlive, fun p o a s d ls c hp hpay =>
    Nat.lt_trans (hSt.2.2.2.2.1 p o a s d ls c hp hpay) (by decide),
    hSt.2.1, cfg.base.envP, _, by fperm hmem⟩

public section

/-! ## 1. Direct `0`-`Γrem` Discharge of `SfAssemblyDeltaAlgExt` (`2/2`) on `SfStrictTcInvH` -/

/-- **Delta Alg 2/2 (`lk_tc_level_list_equiv`, 100% verbatim on `SfStrictTcInvH`):**
real compiled `lk_tc_level_list_equiv` directly inside `sfFullCompiledTcEnv Ψ` (`0` `Γrem`,
`0` `SfAssemblyHeapWfCore`, `0` `lkLevelSize < 2^60`!)! -/
theorem sfStrict_levelListEquiv_ok {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ H Fr Δ lps k tl sl l1 l2 m}
    {Q : Post [i32]}
    (hm : SfStrictTcInvH cfg Ψ H Fr Δ lps k m)
    (h1 : LiveLevelsIn H tl l1) (h2 : LiveLevelsIn H sl l2)
    (hQ : ∀ r H' m', LkHeapExt H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.base.tc, tl, sl, ()) m Q (fun _ _ _ _ => False) := by
  have hLive : ∀ H0 m0, SfStrictTcInvH cfg Ψ H0 Fr Δ lps k m0 →
      LkLiveHeapInv cfg.base.rt H0 m0 := fun _ _ hm0 => hm0.to_liveHeapInv
  have hPtrs : ∀ H0 m0, SfStrictTcInvH cfg Ψ H0 Fr Δ lps k m0 →
      ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
        cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m0 := by
    intro _ _ ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hptrs0⟩ := hPtrs H m hm
  apply (sfFullCompiledTcEnv_algLevel Ψ).2
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, Nat.min l1.length l2.length, R0, hptrs0, ?_⟩
  exact liveLevelsIn_lkTcLevelListEquivLoop_sb (SLevEqv := sfAlgLevelLevEqvSpec) hLive hPtrs
    (fun q1 q2 u1 u2 H0 m0 Q' ⟨fvSt, R, hb0, hp0⟩ hu1 hu2 hQ' => by
      obtain ⟨dyn, cs, R_pin, ngPfx, Frest, hExtFr, hSt, hmTZ, hRepack⟩ :=
        sfStrictBodyAt_unpack hb0
      let R_loc : BitVec 64 → Nat :=
        fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p
      let R_tot : BitVec 64 → Nat := fun p => R_loc p + rcFull cfg.R_env R p
      have hAlgL : LkAlgLevelHeapInv H0 R_tot :=
        ⟨hSt.1, hSt.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, hSt.2.2.2.2.2.2.1,
         hSt.2.2.2.2.2.2.2⟩
      exact Or.inr <|
        lkLevelIsEquivalent_twoZone_sound hAlgL hExtFr hu1 hu2 hmTZ
          fun r H' m' he' hAlg' hs' hm' _ heqv => by
            have hSt' : LkAlgRcState cfg.base.M H' R_tot :=
              ⟨hAlg'.1, hAlg'.2.1, lkTempState_to_heapTcWf hSt.2.2.1 hs', hAlg'.2.2.1,
               hAlg'.2.2.2.1, hAlg'.2.2.2.2.1, hAlg'.2.2.2.2.2.1, hAlg'.2.2.2.2.2.2⟩
            obtain ⟨hb', hPres⟩ := hRepack R H' m' he'.1.to_on hSt' hm'
            exact hQ' r H' m' he' ⟨fvSt, R, hb', fun h hh => hPres h (hp0 h hh)⟩
              (fun h2 h0 => heqv h2 h0 lps))
    (fun H0 m0 Q' ⟨fvSt, R, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl,
        hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩, hp0⟩ hQ' => by
      refine ⟨dyn.err, dyn.pad, dyn.d1, dyn.d2, dyn.dn, _,
        by unfold lkTypeCheckerMem at hmem; fperm hmem, ?_⟩
      by_cases herr : dyn.err ≠ 0#32
      · rw [ite_eq_left herr]
        exact hQ' H0 m0 (LkHeapExt.refl H0)
          ⟨fvSt, R, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat,
            hndV, hch, hlp, hrlp, hng, hmem⟩, hp0⟩
      · rw [ite_eq_right herr]; intro m1 hm1
        rw [ite_eq_right (by decide), ite_eq_right (by decide), ite_eq_right (by decide)]
        refine hQ' H0 m1 (LkHeapExt.refl H0)
          ⟨fvSt, R, ⟨hFr0, { dyn with err := 15#32 }, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt,
            hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hng,
            by unfold lkTypeCheckerMem; fperm hm1⟩, fun h hh => ?_⟩
        obtain ⟨Rh, hRh⟩ := hp0 h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hRh).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkLocalCtxMem at hm1; exact ⟨_, by fperm hm1⟩)
    hm h1 h2 hQ

/-- **Bundled `2/2` Zero-`Γrem` Discharge of `SfAssemblyDeltaAlgExt`** directly on `SfStrictTcInvH`
inside `sfFullCompiledTcEnv Ψ` (`0` mocks, `0` `SfAssemblyHeapWfCore`, `0` `lkLevelSize < 2^60`!)!
-/
structure SfStrictDeltaAlgDischarged {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) : Prop where
  levelEquiv_ok : ∀ H S Fr Δ lps k u1 u2 u1E u2E m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m → LiveFootprint H S →
    LiveLevelIn H u1 u1E → LiveLevelIn H u2 u2E →
    (∀ r H' m', LkHeapExt H H' → BorrowStepH S H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r ≠ 2#32 → r ≠ 0#32 → ∀ l1 l2,
        lkLevelToVLevel lps u1E = some l1 → lkLevelToVLevel lps u2E = some l2 → l1.Equiv l2) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_level_is_equivalent" [i64, i64, i64, i64] [i32]
      (cfg.base.rt, cfg.base.pool, u1, u2, ()) m Q (fun _ _ _ _ => False)
  levelListEquiv_ok : ∀ H Fr Δ lps k tl sl l1 l2 m (Q : Post [i32]),
    SfStrictTcInvH cfg Ψ H Fr Δ lps k m →
    LiveLevelsIn H tl l1 → LiveLevelsIn H sl l2 →
    (∀ r H' m', LkHeapExt H H' → SfStrictTcInvH cfg Ψ H' Fr Δ lps k m' →
      (r = 1#32 → ∀ us1 us2, lkLevelsToVLevels lps l1 = some us1 →
        lkLevelsToVLevels lps l2 = some us2 → VLevel.ListEquiv us1 us2) →
      Q (r, ()) m') →
    sfFullCompiledTcEnv Ψ "lk_tc_level_list_equiv" [i64, i64, i64] [i32]
      (cfg.base.tc, tl, sl, ()) m Q (fun _ _ _ _ => False)

/-- Direct `0`-`Γrem` assembly of ALL `2/2` `SfAssemblyDeltaAlgExt` functions on `SfStrictTcInvH` +
`sfFullCompiledTcEnv Ψ`! -/
theorem sfStrict_deltaAlgDischarged_of_fullCompiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    SfStrictDeltaAlgDischarged cfg Ψ where
  levelEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ _ => sfStrict_levelEquiv_ok
  levelListEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ => sfStrict_levelListEquiv_ok

/-! ## 2. `15/15` `TcDeltaLowerOpsCastH` + `5/5` `TcLowerDefEqDeltaPartCastH` (`0` `Γrem`) -/

/-- **Complete `15/15` Zero-Mock `TcDeltaLowerOpsCastH`** directly on `SfStrictTcInvH` +
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` `hcic`, `0` `SfAssemblyHeapWfCore`, `0` `lkLevelSize`)! -/
theorem sfStrict_tcDeltaLowerOpsCastH_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv) :
    TcDeltaLowerOpsCastH SfAssemblyFrame cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc
      (SfStrictTcInvH cfg Ψ) (sfFullCompiledTcEnv Ψ) := by
  let Γ := sfFullCompiledTcEnv Ψ
  have hEx := sfAssemblyCore_extraCompiledSpecs Ψ
  have hL : ∀ {e : SpecEntry} {s1 s2 : List SpecEntry}, e ∈ s1 → e ∈ s1 ++ s2 :=
    fun h => List.mem_append_left _ h
  have hR : ∀ {e : SpecEntry} {s1 s2 : List SpecEntry}, e ∈ s2 → e ∈ s1 ++ s2 :=
    fun h => List.mem_append_right _ h
  have hasEnvRt : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvRuntimeSpecs → Γ.Has nm S := fun h =>
    sfAlgLevel_lift_full
      (lkTcStateFullCert_lift_ext (hL (hL (hL (hL (hL (hL (hL (hL (hR h))))))))))
  have hasDecl : ∀ {nm : Sym} {as bs : List Ty} {S : Spec as bs},
      ⟨nm, as, bs, S, false⟩ ∈ lkEnvDeclFullSpecs → Γ.Has nm S := fun h =>
    sfAlgLevel_lift_full
      (lkTcStateFullCert_lift_ext (hL (hL (hL (hL (hL (hL (hL (hR h)))))))))
  have hCtorGet : Γ.Has "lk_ctor_get" lkCtorGetSpec :=
    hasEnvRt (by mem_spec_d lkEnvRuntimeSpecs)
  have hTag : Γ.Has "lk_obj_tag" lkObjTagSpec :=
    hasEnvRt (by mem_spec_d lkEnvRuntimeSpecs)
  have hNameEq : Γ.Has "lk_name_eq" Env.ProofsUpstreamBase.lkNameEqSpec :=
    hasEnvRt (by mem_spec_d lkEnvRuntimeSpecs)
  have hNatBeq : Γ.Has "lk_nat_beq" Env.ProofsUpstreamBase.lkNatBeqRoSpec :=
    hasEnvRt (by mem_spec_d lkEnvRuntimeSpecs)
  have hGetAppFn : Γ.Has "lk_expr_get_app_fn" lkExprGetAppFnSpec :=
    sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hRtCore.getAppFn_has
  have hCinfoNm : Γ.Has "lk_cinfo_name" (lkCinfoCValFieldSpec 0) :=
    hasDecl (by mem_spec_d lkEnvDeclFullSpecs)
  have hCinfoH : Γ.Has "lk_cinfo_hints" lkCinfoHintsSpec :=
    hasDecl (by mem_spec_d lkEnvDeclFullSpecs)
  have hRhCmp : Γ.Has "lk_rh_compare" lkRhCompareSpec :=
    hasDecl (by mem_spec_d lkEnvDeclFullSpecs)
  have hRhReg : Γ.Has "lk_rh_is_regular" (lkRhIsTagSpec 2#32) :=
    hasDecl (by mem_spec_d lkEnvDeclFullSpecs)
  have hIsDelta : Γ.Has "lk_tc_is_delta" (lkTcIsDeltaSpec lkSfEnvFindRtLocalSpec) :=
    sfAssemblyCore_lift_full hEx.has_isDelta
  exact
    { inv_wf := fun hm => hm.to_heapWf
      inv_noDangling := fun hm => (sfStrict_liveCore_d hm).2.2.1
      inv_ptrs := fun hm => (sfStrict_liveCore_d hm).2.2.2
      ctorGet_const0 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_const_ctorGet0 (sfStrict_liveCore_d hm).1 hd hQ)
      ctorGet_const1 := fun _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_const_ctorGet1 (sfStrict_liveCore_d hm).1 hd hQ)
      ctorGet_fvar0 := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_fvar_ctorGet0 (sfStrict_liveCore_d hm).1 hd hQ)
      ctorGet_proj0 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_proj_ctorGet0_closed (sfStrict_liveCore_d hm).1 hd hQ)
      ctorGet_proj1 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_proj_ctorGet1_closed (sfStrict_liveCore_d hm).1 hd hQ)
      ctorGet_proj2 := fun _ _ _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hCtorGet _ _ _ _ (liveExprIn_proj_ctorGet2_closed (sfStrict_liveCore_d hm).1 hd hQ)
      tag_expr_ok := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hTag _ _ _ _ (liveExprIn_lkObjTagSpec (sfStrict_liveCore_d hm).1 hd hQ)
      nameEq_ok := fun _ _ _ _ _ _ _ _ n1 n2 _ _ hm h1 h2 hQ => by
        obtain ⟨hlive, hmpz, _⟩ := sfStrict_liveCore_d hm
        apply hNameEq
        exact liveNameIn_lkNameEqSpec hlive hmpz h1 h2 (hQ _ fun hr => by
          by_cases heq : n1 = n2
          · exact heq
          · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
      natBeq_ok := fun _ _ _ _ _ _ _ _ i1 i2 _ _ hm h1 h2 hQ => by
        obtain ⟨hlive, hmpz, _⟩ := sfStrict_liveCore_d hm
        apply hNatBeq
        exact liveNatIn_lkNatBeqRoSpec hlive hmpz h1 h2 (hQ _ fun hr => by
          by_cases heq : i1 = i2
          · exact heq
          · rw [ite_eq_right heq] at hr; exact (hr rfl).elim)
      levelListEquiv_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
        sfStrict_levelListEquiv_ok hm h1 h2 hQ
      getAppFn_ok := fun _ _ _ _ _ _ _ _ _ hm hd hQ =>
        hGetAppFn _ _ _ _ (liveExprIn_lkExprGetAppFnSpec (sfStrict_liveCore_d hm).1 hd hQ)
      isDelta_ok := fun H Fr Δ lps k e eE m Q hm hd hQ => by
        obtain ⟨_, _, _, envP, R0, hptrs⟩ := sfStrict_liveCore_d hm
        have hEnvEq : envP = cfg.base.envP := by
          obtain ⟨_, _, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩ := hm
          exact Option.some.inj ((loadVal_cell64 (by fperm hptrs)).symm.trans
            (loadVal_cell64 (by fperm hmem)))
        subst hEnvEq
        refine hIsDelta _ _ _ _ (liveExprIn_lkTcIsDeltaSpec
          (rt := cfg.base.rt) (tc := cfg.base.tc) (st := cfg.base.st) (pool := cfg.base.pool)
          (envP := cfg.base.envP) (invM := fun H0 m0 => SfStrictTcInvH cfg Ψ H0 Fr Δ lps k m0)
          (R := R0) hm (fun _ _ hm0 => (sfStrict_liveCore_d hm0).1) hptrs hd
          (fun nmP nm H0 m0 Q' hm0 _ _ _ hnm hQ' => by
            have hLH := hm0.to_liveHeapInv
            have hwf := hm0.to_heapWf
            obtain ⟨fvSt, R1, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl,
              hcompat, hndV, hch, hlp, hrlp, hng, hmem0⟩, hp0⟩ := hm0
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
            have hFenvVer :
                (lkEnvLiveMemVer H0 cfg.base.envP cfg.base.envVer lkenv ⋆ RenvRest) m0 := by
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
              (X := fun _ _ _ _ => False) hLH hSt.2.2.1.1 hnm hFenv hEnvPow fun ci hci =>
              hQ' ci H0 m0 (LkHeapExt.refl H0)
                ⟨fvSt, R1, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl,
                  hcompat, hndV, hch, hlp, hrlp, hng, hmem0⟩, hp0⟩ fun hne =>
                let ⟨ciV, hL, hfind⟩ := hci hne; ⟨ciV, hL, hKeyEq ciV hfind⟩)
          hQ)
      cinfoName_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
        hCinfoNm _ _ _ _ (liveCInfoIn_lkCinfoNameSpec (sfStrict_liveCore_d hm).1 hc hQ)
      cinfoHints_ok := fun _ _ _ _ _ _ _ _ _ hm hc hQ =>
        hCinfoH _ _ _ _
          (liveCInfoIn_lkCinfoHintsSpec (sfStrict_liveCore_d hm).1 hc fun hp rh hrh _ =>
            hQ hp ⟨rh, hrh⟩)
      rhCompare_ok := fun _ _ _ _ _ _ _ _ _ _ _ hm h1 h2 hQ =>
        hRhCmp _ _ _ _
          (lkRhValAt_lkRhCompareSpec (liveRh_lkRhValAt (sfStrict_liveCore_d hm).1 h1)
            (liveRh_lkRhValAt (sfStrict_liveCore_d hm).1 h2) (hQ _))
      rhIsRegular_ok := fun _ _ _ _ _ _ _ _ _ hm hr hQ =>
        hRhReg _ _ _ _
          (lkRhValAt_lkRhIsRegularSpec (liveRh_lkRhValAt (sfStrict_liveCore_d hm).1 hr) hQ)
      psetContains_fail_ok := fun H Fr Δ lps k a b aE bE m Q hm _ ha hb hQ => by
        have hPset := sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hPsetContRc
        obtain ⟨fvSt, R1, ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl,
          hcompat, hndV, hch, hlp, hrlp, hng, hmem⟩, hp0⟩ := hm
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
          ⟨w0.nd, w0.domH, hSt.2.2.1, fun p o hp' =>
            let hw0' := w0.objWf p o (Or.inl hp')
            ⟨hw0'.1, hw0'.2.1, hw0'.2.2.1, hw0'.2.2.2.1, hw0'.2.2.2.2.1, hw0'.2.2.2.2.2.1,
             hSt.2.2.2.2.2.1 p o hp', hw0'.2.2.2.2.2.2⟩⟩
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
        have hmInv' : SfStrictTcBodyAt cfg Ψ fvSt H R1 Fr.tcFr.allocs Fr.tcFr.mem Δ lps k m' :=
          ⟨hFr0, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV, hch,
            hlp, hrlp, hng, by fperm h3⟩
        refine hQ ret H m' (LkHeapExt.refl H) ⟨fvSt, R1, hmInv', fun h hh => ?_⟩
        obtain ⟨R0, hR0⟩ := hp0 h hh
        have hEq : h = dyn.head :=
          Option.some.inj ((loadVal_cell64 hR0).symm.trans
            (loadVal_cell64 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmem; fperm hmem)))
        rw [hEq]; unfold lkTypeCheckerMem lkLocalCtxMem at h3; exact ⟨_, by fperm h3⟩ }

/-- **Direct `SF-D5b` `TcLowerDefEqDeltaPartCastH` (`5/5` second-half `DefEq` +
`try_unfold_proj_app{,_sort}`, unconditional across `Sort 0..8`)** directly on `SfStrictTcInvH` +
`sfFullCompiledTcEnv Ψ` (`0` `Γrem`, `0` mocks)! -/
theorem sfStrict_tcLowerDefEqDeltaPart_of_compiled {InBound bud env oc lkenv v okV}
    (cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV) (Ψ : CodeSpecEnv)
    (hdm : TcDeltaCastMeta InBound bud env oc lkenv)
    (hcic : TcLowerCicInvH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.pool cfg.base.st cfg.base.tc (SfStrictTcInvH cfg Ψ) cfg.base.M
      (sfFullCompiledTcEnv Ψ)) :
    TcLowerDefEqDeltaPartCastH SfAssemblyFrame InBound bud env oc lkenv v okV
      cfg.base.rt cfg.base.tc (SfStrictTcInvH cfg Ψ) (sfFullCompiledTcEnv Ψ) :=
  tcLowerDefEqDeltaPartCastH_of_lower hdm (tcLowerCicDeltaCastOpsH_of_cicInvH hcic)
    (sfStrict_tcDeltaLowerOpsCastH_of_compiled cfg Ψ)

/-! ## 3. Candid `0`-Hypothesis Sharpness Obstructions -/

/-- **Candid `0`-Hypothesis Sharpness Obstruction (`obstruct_isBoolTrue_nonempty_levels`):**
`lk_tc_is_bool_true` checks only constructor tag `4` and constant name `Bool.true` (NOT the level
argument list `us`). Without `(∃ A, HasTypeCastB ... e' A)`, `Expr.const Bool.true [Level.zero]`
has `TrExprS` translation `.const vNameBoolTrue [.zero] ≠ vBoolCtor true`! -/
theorem obstruct_isBoolTrue_nonempty_levels :
    ∃ (eE : LkExpr) (e' : VExpr),
      eE = .const (lkStrName2 "Bool" "true") [.zero] ∧
      TrExprS Spec.VEnv.empty ({} : LkEnv) [] .empty eE e' ∧
      e' ≠ vBoolCtor true := by
  refine ⟨.const (lkStrName2 "Bool" "true") [.zero], .const vNameBoolTrue [.zero], rfl, ?_, ?_⟩
  · exact .const (by simp [lkLevelsToVLevels, lkLevelToVLevel])
  · intro h; cases h

/-- **Candid `0`-Hypothesis Sharpness Obstruction (`obstruct_litType_empty_env`):**
In `VEnv.empty`, `lk_lit_type` on `.natVal 0` produces `.const (lkStrName1 "Nat") []`, yet
`TcInferPostCastB` for `.lit (.natVal 0)` is uninhabitable when `VEnv.empty.constants vNameNat =
none` — proving the `env.constants vNameNat ≠ none` guard in `sfStrict_litType_ok` is sharp! -/
theorem obstruct_litType_empty_env :
    ∀ (H : LkHeapMap) (r : BitVec 64),
      ¬ TcInferPostCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
          (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] (fun _ => 0) H
          .empty (.lit (.natVal 0)) r := by
  intro H r ⟨rE, e', r', u, _, _, _, _, htrE, _, hht, _, _⟩
  cases htrE
  obtain ⟨ci, hci, _⟩ := isDefEqCastB_const_inv
    (fun _ _ hd => False.elim hd) hht
  cases hci

/-- **Candid `0`-Hypothesis Sharpness Obstruction (`obstruct_mapFind_infer_alpha_exact`):**
`lk_expr_map_find` matches keys up to `LkExpr.eqv` (ignoring binder names): `lam x0 (Sort 0)
(bvar 0)` and `lam x1 (Sort 0) (bvar 0)` satisfy `e0.eqv e1 = true` and `TcCheckRuleCastB ... e0
rE`, yet `¬ TcCheckRuleCastB ... e1 rE`, proving alpha-equiv-invariant `SfTcInferPostCastB` is
mathematically sharp! -/
theorem obstruct_mapFind_infer_alpha_exact :
    ∃ (e0 e1 rE : LkExpr),
      e0.eqv e1 = true ∧
      TcCheckRuleCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] (fun _ => 0)
        .empty e0 rE ∧
      ¬ TcCheckRuleCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
        (fun _ _ _ _ _ _ => False) ({} : LkEnv) [] (fun _ => 0)
        .empty e1 rE := by
  let x0 : LkName := .num .anonymous 0
  let x1 : LkName := .num .anonymous 1
  let e0 : LkExpr := .lam x0 (.sort .zero) (.bvar 0) .default
  let e1 : LkExpr := .lam x1 (.sort .zero) (.bvar 0) .default
  let rE : LkExpr := .forallE x0 (.sort .zero) (.sort .zero) .default
  have hne : x0 ≠ x1 := fun h => by injection h with _ h01; cases h01
  refine ⟨e0, e1, rE, by simp [e0, e1, LkExpr.eqv, LkExpr.eqWith], ?_,
    tcCheckRuleCastB_lam_alpha_obstruction hne⟩
  have hA : HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [] (.sort .zero) (.sort (.succ .zero)) :=
    IsDefEqCastB.sortDF trivial trivial (fun _ => rfl) (by decide)
  have hB : HasTypeCastB (fun k => k ≤ 8) VBudget.empty Spec.VEnv.empty
      (fun _ _ _ _ _ _ => False) 0 (fun _ => 0) [.sort .zero] (.bvar 0) (.sort .zero) :=
    IsDefEqCastB.bvar
      (by change VLookup [.sort .zero] 0 (VExpr.liftN 1 (.sort .zero)); exact .zero)
  exact .lam (.sort rfl) (.bvar rfl) (.sort rfl) (by decide) hA hB

/-- **Candid `0`-Hypothesis Sharpness Obstruction (`obstruct_mpzBound_strict_vs_le`):**
At `n := 2 ^ (64 * (lkMaxMpzLimbs - 1)) - 1`, `limbLenNat n < lkMaxMpzLimbs`, yet
`limbLenNat (n + 1) = lkMaxMpzLimbs` — strictly violating `< lkMaxMpzLimbs` while preserving
inclusive `≤ lkMaxMpzLimbs` (`SfStrictTcInvHLe`)! -/
theorem obstruct_mpzBound_strict_vs_le :
    ∃ n : Nat,
      limbLenNat n < lkMaxMpzLimbs ∧
      limbLenNat (n + 1) = lkMaxMpzLimbs ∧
      ¬ (limbLenNat (n + 1) < lkMaxMpzLimbs) ∧
      limbLenNat (n + 1) ≤ lkMaxMpzLimbs := by
  let k := lkMaxMpzLimbs - 1
  have hkPos : 1 ≤ lkMaxMpzLimbs := by decide
  have hpowPos : 1 ≤ 2 ^ (64 * k) := Nat.one_le_pow _ _ (by decide)
  let n := 2 ^ (64 * k) - 1
  have hn1 : n + 1 = 2 ^ (64 * k) := by omega
  have hlt : limbLenNat n < lkMaxMpzLimbs := by
    have hle := limbLenNat_le_of_lt_pow (n := n) (k := k) (by omega)
    omega
  have heq : limbLenNat (n + 1) = lkMaxMpzLimbs := by
    have hvalAll : ∀ m : Nat, limbsVal (List.replicate m 0#64 ++ [1#64]) = 2 ^ (64 * m) := by
      intro m; induction m with
      | zero => simp [limbsVal]
      | succ j ih =>
        rw [List.replicate_succ, List.cons_append, limbsVal, ih]
        have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
        rw [h0, Nat.zero_add, Nat.mul_succ, Nat.pow_add, Nat.mul_comm]
    have hpow : ∀ m : Nat, limbLenNat (2 ^ (64 * m)) = m + 1 := fun m => by
      let xs : List (BitVec 64) := List.replicate m 0#64 ++ [1#64]
      have hlen : xs.length = m + 1 := by simp [xs]
      have htop : xs[xs.length - 1]! ≠ 0#64 := by
        have hm : xs.length - 1 = m := by omega
        have hlt : m < xs.length := by omega
        rw [hm, getElem!_pos xs m hlt]
        have hget : xs[m]'hlt = 1#64 := by simp [xs]
        rw [hget]; decide
      have hl := limbLenNat_eq_of_nonzero_last (xs := xs) (by omega) htop
      rw [hlen, hvalAll m] at hl; exact hl.symm
    rw [hn1, hpow k]; omega
  exact ⟨n, hlt, heq, by omega, by omega⟩

end

-- Compile-time `isForall = false` check on the 3 existential 0-hypothesis sharpness obstructions!
#eval show Lean.CoreM Unit from do
  let env ← Lean.getEnv
  for nm in [``obstruct_isBoolTrue_nonempty_levels, ``obstruct_mapFind_infer_alpha_exact,
      ``obstruct_mpzBound_strict_vs_le] do
    let some info := env.find? nm | throwError "missing {nm}"
    if info.type.isForall then
      throwError "{nm} must be 0-hypothesis (`isForall = false`), got: {info.type}"

/-! ## 4. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfStrict_levelListEquiv_ok
#assert_std3 SfStrictDeltaAlgDischarged
#assert_std3 sfStrict_deltaAlgDischarged_of_fullCompiled
#assert_std3 sfStrict_tcDeltaLowerOpsCastH_of_compiled
#assert_std3 sfStrict_tcLowerDefEqDeltaPart_of_compiled
#assert_std3 obstruct_isBoolTrue_nonempty_levels
#assert_std3 obstruct_litType_empty_env
#assert_std3 obstruct_mapFind_infer_alpha_exact
#assert_std3 obstruct_mpzBound_strict_vs_le

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeDelta
