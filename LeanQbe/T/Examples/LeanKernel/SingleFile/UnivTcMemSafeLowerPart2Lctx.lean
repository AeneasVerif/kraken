/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Total Memory-Safety Part 2 Fresh-Decl LocalCtx Ops
(`SingleFile/UnivTcMemSafeLowerPart2Lctx`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) exact-RC discharge of
`lk_lctx_mk_cdecl_fresh` and `lk_lctx_mk_ldecl_fresh` directly inside `sfTcTotalTermCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Lctx

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Expr
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.State
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore (LkHeapTcWf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase (lkExprNumObjFields)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
    liveExprIn_ne_zero liveExprIn_liveObjAtH liveFootprint_reach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
  hiding rcAddList rcAddList_nil rcAddList_cons
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
open scoped LeanQbe.T.FC

#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcMemSafeLowerPart2Lctx leaked arch imports: {arch.toList}"

private theorem ctor_atPtr_2_u64_l (p a b v : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b] (scalarToBytes i64 v)) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ emp)) ⋆
        cell64 (p + 24#64) v ⋆ region (p + 32#64) (cap - 32)) := by
  dsimp only [LkObjPayload.atPtr, array64]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    scalarToBytes_length, show i64.bytes = 8 from rfl]
  rfl

/-! ## 3. `lk_ngen_next` & `lk_lctx_mk_{cdecl,ldecl}_fresh` Discharges -/

private abbrev msLocRcNoNg (dyn : SfTcDyn) (cs : SfTcCaches) (R_pin : BitVec 64 → Nat) :
    BitVec 64 → Nat :=
  fun p => rcUnit dyn.head p + sfTcCachesMapRc cs p + R_pin p + diagRc dyn p

private theorem ms_repack_lctx_ng {cfg : SfTcMemSafeCfg} {Ψ H H' R R' A F d' k m'}
    {dyn dyn' : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    {ngPfx' ngIdx' : BitVec 64} {pfxNm' : LkName} {nodes' : List (BitVec 64)}
    (hFr : LkExtFramed A F) (hdisj : ∀ p, cs.bufLive p = none ∨ A p = none)
    (hnd0 : LkHeapNoDanglingH H)
    (hLive0 : ∀ p, rcSupp (fun q => msLocRcNoNg dyn cs R_pin q + rcFull cfg.R_env R q) p →
      LkLiveObjAtH H p)
    (hcs0 : SfMemSafeCachesWf H R_pin cs) (hfl : dyn'.fl.toNat ≤ k)
    (herr0 : dyn'.err = 0#32 → dyn'.d1 = 0#64 ∧ dyn'.d2 = 0#64 ∧ dyn'.dn = 0#64)
    (hlen' : nodes'.length = d') (hch' : LiveLctxChainMemSafe H' nodes' dyn'.head)
    (hlp0 : dyn'.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H dyn'.lpP lps ∧
      (dyn'.lpP = 1#64 ∨ HeapReach H (rcSupp cfg.R_env) dyn'.lpP)))
    (hng' : LiveNameIn H' ngPfx' pfxNm') (hngIdx' : ngIdx'.toNat ≤ 0xFFFFFFFF)
    (hle : LkHeapLeOn
      (HeapReach H (rcSupp (fun q => msLocRcNoNg dyn cs R_pin q + rcFull cfg.R_env R q))) H H')
    (hSt' : LkAlgRcState cfg.M H'
      (fun p => msLocRc dyn' cs R_pin ngPfx' p + rcFull cfg.R_env R' p))
    (hm' : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn' cs ngPfx' ngIdx' F) m') :
    SfTcMemSafeInvAt cfg Ψ H' R' A F d' k m' := by
  have hleCS : LkHeapLeOn (HeapReach H (rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p))) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [msLocRcNoNg] at hq ⊢; omega)
  have hLiveCS : ∀ q, rcSupp (fun p => sfTcCachesMapRc cs p + R_pin p) q → LkLiveObjAtH H q :=
    fun q hq => hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [msLocRcNoNg] at hq ⊢; omega)
  have hcs' : SfMemSafeCachesWf H' R_pin cs := sfMemSafeCachesWf_mono_on hnd0 hLiveCS hleCS hcs0
  have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
    hle.anti (heapReach_mono_root fun q hq => by
      unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
  have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H q := fun q hq =>
    hLive0 q (by unfold rcSupp at hq ⊢; dsimp only [rcFull] at hq ⊢; omega)
  have hfpEnv : LiveFootprint H (HeapReach H (rcSupp cfg.R_env)) :=
    liveFootprint_reach hnd0 hLiveEnv
  have hlp' : dyn'.lpP = 0#64 ∨ (∃ lps, LiveLpsIn H' dyn'.lpP lps ∧
      (dyn'.lpP = 1#64 ∨ HeapReach H' (rcSupp cfg.R_env) dyn'.lpP)) := by
    rcases hlp0 with h0 | ⟨lps, hlps, h1 | hR⟩
    · exact Or.inl h0
    · refine Or.inr ⟨lps, ?_, Or.inl h1⟩
      cases lps with
      | nil => exact hlps
      | cons _ _ =>
        rcases hlps with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
    · exact Or.inr ⟨lps, liveLpsIn_mono_on hleEnv hfpEnv.1 hR hlps,
        Or.inr (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
          (fun _ h => TwoZoneReach.root h) _ hR)⟩
  have hdLive : ∀ x, (∀ q, rcUnitOpt x q ≤ diagRc dyn' q) → LkLiveObjAtH H' x := fun x hleX => by
    by_cases hx0 : x = 0#64
    · exact Or.inl hx0
    · exact hSt'.2.2.2.2.2.2.2 x (by
        unfold rcSupp; dsimp only [msLocRc]; have hx1 := hleX x
        unfold rcUnitOpt rcUnit at hx1; rw [ite_eq_right hx0, ite_eq_left rfl] at hx1; omega)
  have hmem' : (LkTwoZoneExtInv cfg.rt H' LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H' dyn' cs ngPfx' ngIdx' F) m' := by
    unfold msRestMem at hm' ⊢
    have hEnv' := sep_mono (P := lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv)
      (fun _ he => lkEnvLiveMemVerCov_mono_on hnd0 hLiveEnv hleEnv he) (by fperm hm')
    fperm hEnv'
  exact ⟨hFr, dyn', cs, R_pin, ngPfx', ngIdx', pfxNm', nodes', hdisj,
    hSt'.1, hSt'.2.1, hSt'.2.2.1.2.2, hSt'.2.2.2.1, hSt'.2.2.2.2.1, hSt'.2.2.2.2.2.1,
    hSt'.2.2.2.2.2.2.1, hSt'.2.2.2.2.2.2.2, hcs', hfl, herr0,
    hdLive dyn'.d1 (fun q => by unfold diagRc; omega),
    hdLive dyn'.d2 (fun q => by unfold diagRc; omega),
    hdLive dyn'.dn (fun q => by unfold diagRc; omega),
    hlen', hch', hlp', hng', hngIdx', by unfold msRestMem at hmem'; fperm hmem'⟩

private theorem msMem_ngenNext_spec {cfg Ψ H R A F d k m} {Q : Post [i64]} {X : XPost}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hQ : ∀ fidp H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if fidp = 0#64 then R else rcAdd1 R fidp) A F d k m' →
      (fidp ≠ 0#64 → ∃ fid, LiveNameIn H' fidp fid) → Q (fidp, ()) m') :
    lkNgenNextExtSpec (cfg.rt, cfg.st + 24#64, ()) m Q X := by
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt0 := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  have hngLive : LkLiveObjAtH H ngPfx := hLive ngPfx (by
    unfold rcSupp; dsimp only; unfold rcUnit; rw [ite_eq_left rfl]; omega)
  dsimp only [lkNgenNextExtSpec]
  refine ⟨ngPfx, ngIdx, _, by fperm hmem, ?_⟩
  by_cases hmax : ngIdx = 0xFFFFFFFF#64
  · rw [ite_eq_left hmax]
    refine lkAlgRc_inc hSt0 hngLive hmU fun m1 hle1 hSt1 hm1 => ?_
    have hng1 : LiveNameIn (H.incAtN ngPfx 1) ngPfx pfxNm :=
      liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hng
    refine lkAlgRc_name_mk_num_box hExtFr hSt1 hng1 (by decide) hm1
      fun np H2 m2 hle2 hSt2 hm2 hnp => ?_
    by_cases hnp0 : np = 0#64
    · rw [ite_eq_left hnp0]; rw [ite_eq_left hnp0] at hSt2
      have hle02 := hle1.to_on.trans (hle2.anti (fun _ h => heapReach_of_heapLe_l hle1 h))
      exact hQ 0#64 H2 m2 (ms_msStep_of_totLeOn hle02)
        ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng
          hngIdx hle02 hSt2 hm2⟩ (fun h => absurd rfl h)
    · rw [ite_eq_right hnp0]; rw [ite_eq_right hnp0] at hSt2
      obtain ⟨_, hNpNm⟩ := hnp hnp0
      have hnpLive : LkLiveObjAtH H2 np := hSt2.2.2.2.2.2.2.2 np (rcAdd1_self_pos _ np)
      refine lkAlgRc_inc hSt2 hnpLive hm2 fun m3 hle3 hSt3 hm3 => ?_
      have hNp3 : LiveNameIn (H2.incAtN np 1) np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
        liveNameIn_mono_on hle3.to_on (fun _ _ _ _ => trivial) trivial hNpNm
      refine lkAlgRc_name_mk_num_box hExtFr hSt3 hNp3 (by decide) hm3
        fun r H4 m4 hle4 hSt4 hm4 hr => ?_
      have hle02 := hle1.to_on.trans (hle2.anti (fun _ h => heapReach_of_heapLe_l hle1 h))
      have hfp0 : LiveFootprint H
          (HeapReach H (rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q))) :=
        liveFootprint_reach hnd hLive
      have hle04 : LkHeapLeOn
          (HeapReach H (rcSupp (fun q => msLocRc dyn cs R_pin ngPfx q + rcFull cfg.R_env R q)))
          H H4 :=
        hle02.trans ((hle3.to_on.trans (hle4.anti (fun q hq =>
          heapReach_mono_root (fun x hx => by
            unfold rcSupp at hx ⊢; unfold rcAdd1; omega) q
            (heapReach_of_heapLe_l hle3 hq)))).anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hle02
            (fun _ h => TwoZoneReach.root h)))
      by_cases hr0 : r = 0#64
      · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hSt4
        refine lkAlgRc_dec hExtFr hSt4 hm4 fun _ H5 m5 hle5 hSt5 hm5 => ?_
        have hle05 := hle04.trans (hle5.anti (heapReach_of_heapLeOn ⟨hfp0.2, hfp0.1⟩ hle04
          (fun _ h => TwoZoneReach.root h)))
        exact hQ 0#64 H5 m5 (ms_msStep_of_totLeOn hle05)
          ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng
            hngIdx hle05 hSt5 hm5⟩ (fun h => absurd rfl h)
      · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hSt4
        obtain ⟨hle34, hrNm⟩ := hr hr0
        have hEqSwap :
            rcAdd1 (rcAdd1 (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) np) r =
            rcAdd1
              (fun p => msLocRc dyn cs R_pin np p + rcFull cfg.R_env (rcAdd1 R r) p) ngPfx := by
          funext p
          by_cases h1 : p = np <;> by_cases h2 : p = r <;> by_cases h3 : p = ngPfx <;>
            simp [msLocRc, rcAdd1, rcFull, rcUnit, h1, h2, h3] <;> omega
        refine lkAlgRc_dec hExtFr (hEqSwap ▸ hSt4) hm4 fun _ H5 m5 hle5 hSt5 hm5 => ?_
        have hLiveNoNg :
            ∀ q, rcSupp (fun p => msLocRcNoNg dyn cs R_pin p + rcFull cfg.R_env R p) q →
            LkLiveObjAtH H q := fun q hq =>
          hLive q (by simp only [rcSupp, msLocRcNoNg] at hq ⊢; omega)
        have hle04NoNg : LkHeapLeOn
            (HeapReach H (rcSupp (fun p => msLocRcNoNg dyn cs R_pin p + rcFull cfg.R_env R p)))
            H H4 :=
          hle04.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, msLocRc, msLocRcNoNg] at hq ⊢; omega)
        have hfpNoNg := liveFootprint_reach hnd hLiveNoNg
        have hle05NoNg : LkHeapLeOn
            (HeapReach H (rcSupp (fun p => msLocRcNoNg dyn cs R_pin p + rcFull cfg.R_env R p)))
            H H5 :=
          hle04NoNg.trans (hle5.anti (fun q hq => heapReach_mono_root (fun x hx => by
            simp only [rcSupp, msLocRc, msLocRcNoNg, rcFull, rcAdd1] at hx ⊢; omega) q
            (heapReach_of_heapLeOn ⟨hfpNoNg.2, hfpNoNg.1⟩ hle04NoNg
              (fun _ h => TwoZoneReach.root h) q hq)))
        have hms05 : MsStep cfg.R_env R H H5 :=
          hle05NoNg.anti (heapReach_mono_root fun q hq => by
            simp only [rcSupp, msLocRcNoNg] at hq ⊢; omega)
        have hch5 : LiveLctxChainMemSafe H5 nodes dyn.head :=
          liveLctxChainMemSafe_mono_on hle05NoNg (heapClosed_reach H _)
            (TwoZoneReach.root (by simp only [rcSupp, msLocRcNoNg, rcUnit, ↓reduceIte]; omega)) hch
        have hnp4 : LiveNameIn H4 np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
          liveNameIn_mono_on hle34.to_on (fun _ _ _ _ => trivial) trivial hNp3
        have hnp5 : LiveNameIn H5 np (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) :=
          liveNameIn_mono_on hle5 (heapClosed_reach H4 _)
            (TwoZoneReach.root (by simp only [rcSupp, msLocRc, rcUnit, ↓reduceIte]; omega)) hnp4
        have hr5 : LiveNameIn H5 r (.num (.num pfxNm (0xFFFFFFFF#64 : BitVec 64).toNat) 0) :=
          liveNameIn_mono_on hle5 (heapClosed_reach H4 _)
            (TwoZoneReach.root (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hrNm
        refine ⟨ngPfx, ngIdx, _, by unfold msRestMem at hm5; fperm hm5, fun m6 hm6 => ?_⟩
        have hm6' : (LkTwoZoneExtInv cfg.rt H5 LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
            msRestMem cfg Ψ H dyn cs np 1#64 (Eq mF)) m6 := by unfold msRestMem; fperm hm6
        exact hQ r H5 m6 hms05
          ⟨mF, hmF, hAF, by
            rw [ite_eq_right hr0]
            exact ms_repack_lctx_ng hFr hdisj hnd hLiveNoNg hcsWf hfl herr0 hlen hch5 hlp
              hnp5 (by decide) hle05NoNg hSt5 hm6'⟩ (fun _ => ⟨_, hr5⟩)
  · rw [ite_eq_right hmax]
    refine lkAlgRc_inc hSt0 hngLive hmU fun m1 hle1 hSt1 hm1 => ?_
    have hng1 : LiveNameIn (H.incAtN ngPfx 1) ngPfx pfxNm :=
      liveNameIn_mono_on hle1.to_on (fun _ _ _ _ => trivial) trivial hng
    refine lkAlgRc_name_mk_num_box hExtFr hSt1 hng1 (by omega) hm1
      fun r H2 m2 hle2 hSt2 hm2 hr => ?_
    have hle02 := hle1.to_on.trans (hle2.anti (fun _ h => heapReach_of_heapLe_l hle1 h))
    by_cases hr0 : r = 0#64
    · rw [ite_eq_left hr0]; rw [ite_eq_left hr0] at hSt2
      exact hQ 0#64 H2 m2 (ms_msStep_of_totLeOn hle02)
        ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLive hcsWf hfl herr0 hlen hch hlp hng
          hngIdx hle02 hSt2 hm2⟩ (fun h => absurd rfl h)
    · rw [ite_eq_right hr0]; rw [ite_eq_right hr0] at hSt2
      obtain ⟨_, hrNm⟩ := hr hr0
      refine ⟨ngPfx, ngIdx, _, by unfold msRestMem at hm2; fperm hm2, fun m3 hm3 => ?_⟩
      have hidxLt : (ngIdx + 1#64).toNat ≤ 0xFFFFFFFF := by
        have hne : ngIdx.toNat ≠ 0xFFFFFFFF := fun h => hmax (BitVec.eq_of_toNat_eq h)
        have : (ngIdx + 1#64).toNat = (ngIdx.toNat + 1) % 2 ^ 64 := by
          rw [BitVec.toNat_add]; rfl
        rw [this, Nat.mod_eq_of_lt (by omega)]; omega
      have hch2 := liveLctxChainMemSafe_mono_on hle02 (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, rcUnit, ↓reduceIte]; omega)) hch
      have hng2 := liveNameIn_mono_on hle02 (heapClosed_reach H _)
        (TwoZoneReach.root (by simp only [rcSupp, rcUnit, ↓reduceIte]; omega)) hng
      have hm3' : (LkTwoZoneExtInv cfg.rt H2 LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
          msRestMem cfg Ψ H dyn cs ngPfx (ngIdx + 1#64) (Eq mF)) m3 := by
        unfold msRestMem; fperm hm3
      have hLiveNoNg : ∀ q, rcSupp (fun p => msLocRcNoNg dyn cs R_pin p + rcFull cfg.R_env R p) q →
          LkLiveObjAtH H q := fun q hq =>
        hLive q (by simp only [rcSupp, msLocRcNoNg] at hq ⊢; omega)
      have hle02NoNg : LkHeapLeOn
          (HeapReach H (rcSupp (fun p => msLocRcNoNg dyn cs R_pin p + rcFull cfg.R_env R p)))
          H H2 :=
        hle02.anti (heapReach_mono_root fun q hq => by
          simp only [rcSupp, msLocRcNoNg] at hq ⊢; omega)
      exact hQ r H2 m3 (ms_msStep_of_totLeOn hle02)
        ⟨mF, hmF, hAF, by
          rw [ite_eq_right hr0]
          exact ms_repack_lctx_ng hFr hdisj hnd hLiveNoNg hcsWf hfl herr0 hlen hch2 hlp hng2
            hidxLt hle02NoNg (ms_rcAdd1_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R r ▸ hSt2) hm3'⟩
        (fun _ => ⟨_, hrNm⟩)

private theorem msMem_lctxPushNode_step {cfg Ψ H R A F d k} {idxNum fidp decl : BitVec 64}
    {fid : LkName} {m : Mem 64} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R decl) A F d k m)
    (hfid : LiveNameIn H fidp fid) (hent : LiveLctxEntryMemSafe H decl fid)
    (hQ : ∀ res H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if res = 0#64 then R else rcAdd1 R res) A F
        (if res = 0#64 then d else d + 1) k m' → Q (res, ()) m') :
    lkAllocCtorRegionSpec (cfg.rt, 0#32, 2#32, 8#32, ()) m
      (fun (node, ()) m1 =>
        if node = 0#64 then
          lkDecExtCoreSpec (cfg.rt, decl, ()) m1 (fun _ m2 => Q (0#64, ()) m2)
            (fun _ _ _ _ => False)
        else
          lkNameHashSpec (fidp, ()) m1
            (fun (h, ()) m2 =>
              lkIncSpec (decl, ()) m2
                (fun () m3 =>
                  lkCtorSetSpec (node, 0#32, decl, ()) m3
                    (fun () m4 =>
                      ∃ (head4 : BitVec 64) (R4 : Mem 64 → Prop),
                        (cell64 (cfg.tc + 8#64) head4 ⋆ R4) m4 ∧
                        lkCtorSetSpec (node, 1#32, head4, ()) m4
                          (fun () m5 =>
                            lkCtorSetU64Spec (node, 16#32, h, ()) m5
                              (fun () m6 =>
                                ∃ (h6 i6 p6 : BitVec 64) (R6 : Mem 64 → Prop),
                                  (lkLocalCtxMem (cfg.tc + 8#64) h6 i6 p6 ⋆ R6) m6 ∧
                                  ∀ m7, (lkLocalCtxMem (cfg.tc + 8#64) node
                                      (idxNum + 1#64) p6 ⋆ R6) m7 → Q (decl, ()) m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  have hinv := msMem_to_liveHeapInv hm
  rcases hm with ⟨mF, hmF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
  have hSt0 := ms_to_algRc (cfg := cfg) hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hExtFr := ms_extFramed (cfg := cfg) (Ψ := Ψ) (H := H) (dyn := dyn) (ngPfx := ngPfx)
    (ngIdx := ngIdx) hFr hcsWf
  have hmU : (LkTwoZoneExtInv cfg.rt H LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
      msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)) m := by unfold msRestMem; fperm hmem
  dsimp only [lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmMH, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmU
  refine ⟨regs, live, rm, R0, hmMH, fun node m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hn0, hal, hns, h32, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    have hLiveSub : ∀ q, rcSupp (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env R p) q →
        LkLiveObjAtH H q := fun q hq =>
      hLive q (by simp only [rcSupp, msLocRc, rcFull, rcAdd1] at hq ⊢; omega)
    refine lkAlgRc_dec hExtFr (ms_rcAdd1_eq (msLocRc dyn cs R_pin ngPfx) cfg.R_env R decl ▸ hSt0)
      hm1' fun _ H2 m2 hle2 hSt2 hm2 =>
      hQ 0#64 H2 m2 (ms_msStep_of_totLeOn hle2)
        ⟨mF, hmF, hAF, ms_repack_algRc hFr hdisj hnd hLiveSub hcsWf hfl herr0 hlen hch hlp hng
          hngIdx hle2 hSt2 hm2⟩
  · rw [ite_eq_right hn0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h32' : 32 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl, show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil, sep_emp,
      show node + 8#64 + 8 = node + 16#64 by rw [BitVec.add_assoc]; rfl,
      show 8 + 2 * 8 = 24 from rfl] at hm1
    have hregSp : region (node + 24#64) (cap - 24) =
        (region (node + 24#64) 8 ⋆ region (node + 32#64) (cap - 32)) := by
      have hsp := region_split_at (p := node + 24#64) (a := 8) (b := cap - 24)
        (by omega) (by omega)
      rw [show node + 24#64 + BitVec.ofNat 64 8 = node + 32#64 by rw [BitVec.add_assoc]; rfl] at hsp
      exact hsp
    rw [show node + BitVec.ofNat 64 24 = node + 24#64 from rfl, hregSp] at hm1
    obtain ⟨mW, mRestW, huW, hdW, hmW, hmRestW⟩ := sep_iff.mp
      (by fperm hm1 : (region (node + 24#64) 8 ⋆ _) m1)
    obtain ⟨ws, hwsLen, hws⟩ := region_to_array64 1 (by decide) hmW
    rcases ws with _ | ⟨w2, _ | _⟩ <;> simp at hwsLen
    simp only [array64, sep_emp] at hws
    have hm1W : (MultiHeapInv cfg.rt regs' (live.insert node cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node (lkMkCtorHdr 0 2 8) ⋆
        cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ region (node + 32#64) (cap - 32) ⋆ R0) m1 := by
      have h0 := sep_iff.mpr ⟨mW, mRestW, huW, hdW, hws, hmRestW⟩; fperm h0
    let eoTmp : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 w2).length) cap
        (.ctor [1#64, 1#64] (scalarToBytes i64 w2))
    have hszLe : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCap : lkCtorAlignedSize [1#64, 1#64].length (scalarToBytes i64 w2).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoTmpWf, heoTmpCs, heoTmpRc, heoTmpTag, heoTmpOth⟩ :=
      lkCtorObj_wf_cs_lctx 0 [1#64, 1#64]
      (scalarToBytes i64 w2) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcapLt hcsCap
    have hmTmpPay : (MultiHeapInv cfg.rt regs' (live.insert node cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m1 := by
      dsimp only [eoTmp]; rw [ctor_atPtr_2_u64_l,
        show [1#64, 1#64].length = 2 from rfl,
        show (scalarToBytes i64 w2).length = 8 by rw [scalarToBytes_length]; rfl]
      fperm hm1W
    obtain ⟨hfr, hm1Ext⟩ := hIns node cap regs' m1 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hmTmpPay
    let H1 : LkHeapMap := H.insert node eoTmp
    have hch1 : ∀ c ∈ [1#64, 1#64], LkLiveObjAtH H c := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    have htc1 : LkHeapTcWf cfg.M H1 :=
      lkHeapTcWf_insert_nonExpr_lctx hSt0.2.2.1 hfr hn0 hns (by simp [eoTmp]) hch1
        (not_liveExprIn_of_other_ne (H := H1) (eo := eoTmp) (by simp [H1, LkHeapMap.insert])
          fun e ht => by
            dsimp only [eoTmp] at ht ⊢; rw [heoTmpTag] at ht; rw [heoTmpOth]
            cases e <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
    have hSt0Sc : LkAlgRcState cfg.M H
        (rcAddList (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R decl) p)
          [1#64, 1#64]) := by
      have hEq : rcAddList (fun p => msLocRc dyn cs R_pin ngPfx p +
          rcFull cfg.R_env (rcAdd1 R decl) p) [1#64, 1#64] =
          rcAdd1 (rcAdd1 (fun p => msLocRc dyn cs R_pin ngPfx p +
            rcFull cfg.R_env (rcAdd1 R decl) p) 1#64) 1#64 := rfl
      rw [hEq]; exact lkAlgRc_add1_scalar (lkAlgRc_add1_scalar hSt0 (by decide)) (by decide)
    have hSt1 : LkAlgRcState cfg.M H1
        (rcAdd1
          (fun p => msLocRc dyn cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R decl) p) node) :=
      lkAlgRc_insert_fresh_steal (p := node) (tag := 0) (objs := [1#64, 1#64])
        (sc := scalarToBytes i64 w2) (cap := cap) hSt0Sc hn0 hns hfr hcapLt (by decide)
        (by simp [lkMaxCtorNumObjs])
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcsCap hch1 htc1
    have hle01 := lkHeapLe_of_alloc (obj := eoTmp) hfr
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1Ext hSt1.2.2.2.2.2.1
    have hfid1 : LiveNameIn H1 fidp fid := liveNameIn_mono_on hle01 (fun _ _ _ _ => trivial)
      trivial hfid
    have hHash1 := liveNameIn_hashAt_l hinv1 hfid1
    have hHashWrap : ∀ {K : Post [i64]}, K (fid.hash, ()) m1 →
        lkNameHashSpec (fidp, ()) m1 K (fun _ _ _ _ => False) := by
      intro K hK; dsimp only [lkNameHashSpec]; dsimp only [lkNameHashAt] at hHash1
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hHash1 ⊢; exact hHash1 ▸ hK
      · rw [ite_eq_right hsc] at hHash1 ⊢
        obtain ⟨Rf, hRf⟩ := hHash1; exact ⟨fid.hash, Rf, hRf, hK⟩
    refine hHashWrap ?_
    have hdeclLive1 : LkLiveObjAtH H1 decl := hSt1.2.2.2.2.2.2.2 decl (by
      simp only [rcSupp, rcAdd1, rcFull, ↓reduceIte]; omega)
    refine lkAlgRc_inc hSt1 hdeclLive1 hm1Ext fun m3 hle13 hSt3 hm3 => ?_
    -- Now mutate `node`'s fields `[1, 1]` + `w2` -> `[decl, dyn.head]` + `fid.hash` in-place!
    let H2 : LkHeapMap := H1.incAtN decl 1
    have hdeclLive0 : LkLiveObjAtH H decl := hLive decl (by
      simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
    have hndN : node ≠ decl := fun heq => by
      subst heq
      rcases hdeclLive0 with rfl | hscD | ⟨od, hod⟩
      · exact hn0 rfl
      · exact absurd hscD (by rw [hns]; decide)
      · rw [hfr] at hod; cases hod
    have hH2node : H2 node = some eoTmp := by
      dsimp only [H2, LkHeapMap.incAtN]
      cases hdd : H1 decl with
      | none => simp [H1, LkHeapMap.insert]
      | some od => simp [LkHeapMap.insert, hndN, H1]
    have hheadLive0 : LkLiveObjAtH H dyn.head := hLive dyn.head (by
      simp only [rcSupp, rcUnit, ↓reduceIte]; omega)
    -- Unpack H2 to expose `node` fields + `lkLocalCtxMem`!
    rcases sep_pure_l.mp hm3 with ⟨_, hm3'⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3' :
      (LkZoneCoreInv cfg.rt H2 [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 ⋆
       (LkPersistMem LkPersistMap.empty ⋆ msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF))) m3)
    have hnodeMem : node ∈ w.addrs := (w.domH node).mp ⟨eoTmp, hH2node⟩
    obtain ⟨hObjsSp⟩ : Nonempty (lkHeapObjsMem H2 w.addrs =
        (eoTmp.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node))) :=
      ⟨lkHeapObjsMem_split_mem H2 w.nd hnodeMem hH2node⟩
    let RwBase : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ region (node + 32#64) (cap - 32) ⋆
      MultiHeapInv cfg.rt w.regs w.live ⋆ lkRtMetaMem cfg.rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆ msRestMem cfg Ψ H dyn cs ngPfx ngIdx (Eq mF)
    have hm3Node : (cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ RwBase) m3 := by
      dsimp only [LkZoneCoreData.mem] at hmW; rw [hObjsSp] at hmW
      dsimp only [LkHeapObj.atPtr, eoTmp] at hmW; rw [ctor_atPtr_2_u64_l] at hmW
      dsimp only [RwBase, eoTmp]; fperm hmW
    have hnO0 : node + 8#64 + ((0#32).setWidth 64 <<< 3) = node + 8#64 := by simp
    have hnO1 : node + 8#64 + ((1#32).setWidth 64 <<< 3) = node + 16#64 := by
      rw [BitVec.add_assoc]; rfl
    have hnO2 : node + 8#64 + (16#32).setWidth 64 = node + 24#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO0]; fperm hm3Node, fun m4 hm4 => ?_⟩
    rw [hnO0] at hm4
    obtain ⟨R4, hm4Ctx⟩ : ∃ R4, (cell64 (cfg.tc + 8#64) dyn.head ⋆ R4) m4 := by
      dsimp only [RwBase] at hm4; unfold msRestMem lkTypeCheckerMem lkLocalCtxMem at hm4
      exact ⟨_, by fperm hm4⟩
    refine ⟨dyn.head, R4, hm4Ctx, 1#64,
      cell64 (node + 8#64) decl ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO1]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [hnO1] at hm5
    refine ⟨w2, cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆ RwBase,
      by rw [hnO2]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [hnO2] at hm6
    let Rlctx : Mem 64 → Prop :=
      cell64 (node + 8#64) decl ⋆ cell64 (node + 16#64) dyn.head ⋆
      cell64 (node + 24#64) fid.hash ⋆ LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆
      region (node + 32#64) (cap - 32) ⋆ MultiHeapInv cfg.rt w.regs w.live ⋆
      lkRtMetaMem cfg.rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      cell64 cfg.tc cfg.st ⋆ cell (t := i32) (cfg.tc + 32#64) cfg.defSafety ⋆
      cell (t := i32) (cfg.tc + 36#64) dyn.er ⋆ cell64 (cfg.tc + 40#64) dyn.lpP ⋆
      cell64 (cfg.tc + 48#64) dyn.recD ⋆ cell64 (cfg.tc + 56#64) dyn.maxRecD ⋆
      cell64 (cfg.tc + 64#64) dyn.fl ⋆
      lkKernelDiagMem (cfg.tc + 72#64) dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn ⋆
      cell64 (cfg.tc + 104#64) cfg.hooks ⋆ cell64 (cfg.tc + 112#64) cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      SfMemSafeHooksMem cfg Ψ ⋆ Eq mF
    have hm6Lctx : (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rlctx) m6 := by
      dsimp only [RwBase, Rlctx] at hm6 ⊢; unfold msRestMem lkTypeCheckerMem at hm6; fperm hm6
    refine ⟨dyn.head, dyn.numIdx, cfg.pool, Rlctx, hm6Lctx, fun m7 hm7 => ?_⟩
    let eoFin : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [decl, dyn.head].length (scalarToBytes i64 fid.hash).length) cap
        (.ctor [decl, dyn.head] (scalarToBytes i64 fid.hash))
    let H3 : LkHeapMap := H2.insert node eoFin
    have hszFin : lkCtorAlignedSize [decl, dyn.head].length
        (scalarToBytes i64 fid.hash).length ≤ cap := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32'
    have hcsCapFin : lkCtorAlignedSize [decl, dyn.head].length
        (scalarToBytes i64 fid.hash).length < 65536 := by
      rw [scalarToBytes_length, show i64.bytes = 8 from rfl]
      change lkCtorAlignedSize 2 8 < 65536; decide
    obtain ⟨heoFinWf, heoFinCs, heoFinRc, heoFinTag, heoFinOth⟩ := lkCtorObj_wf_cs_lctx 0
      [decl, dyn.head] (scalarToBytes i64 fid.hash) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcapLt hcsCapFin
    have hH3eq : H3 = (H.incAtN decl 1).insert node eoFin := by
      funext q; dsimp only [H3, H2, H1, LkHeapMap.incAtN]
      by_cases hqn : q = node
      · subst hqn; simp [LkHeapMap.insert]
      · cases hdd : H decl with
        | none =>
          have h1d : (H.insert node eoTmp) decl = none := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; simp [LkHeapMap.insert, hqn]
        | some od =>
          have h1d : (H.insert node eoTmp) decl = some od := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; by_cases hqd : q = decl
          · subst hqd; simp [LkHeapMap.insert, hqn]
          · simp [LkHeapMap.insert, hqn, hqd]
    have hfrInc : (H.incAtN decl 1) node = none := by
      dsimp only [LkHeapMap.incAtN]; cases hdd : H decl with
      | none => exact hfr
      | some od => simp [LkHeapMap.insert, hndN, hfr]
    have hleInc := lkHeapLe_of_incAtN H decl 1
    have hleFin := hleInc.trans (lkHeapLe_of_alloc (obj := eoFin) hfrInc)
    have hle03 : H ⊆_heap H3 := hH3eq.symm ▸ hleFin
    let dyn' : SfTcDyn := { dyn with head := node, numIdx := idxNum + 1#64 }
    have hObjsFin : lkHeapObjsMem H3 w.addrs =
        (eoFin.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) := by
      rw [lkHeapObjsMem_split_mem H3 w.nd hnodeMem
        (by simp only [H3, LkHeapMap.insert, ↓reduceIte]; rfl)]
      congr 1; exact lkHeapObjsMem_congr (w.addrs.erase node) (fun q hq => by
        have hqn : q ≠ node := fun h => by subst h; exact List.Nodup.not_mem_erase w.nd hq
        simp [H3, LkHeapMap.insert, hqn])
    have hwObjWf' : ∀ p o, (H3 p = some o ∨ LkHeapMap.empty p = some o) →
        p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧
        w.live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
        (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
          mpD ≠ 0#64 ∧ mpD ≠ p ∧ w.live mpD = some lcap) := by
      intro p o hp; rcases hp with hp | hp
      · by_cases hpn : p = node
        · subst hpn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hp; subst hp
          have hprev := w.objWf p eoTmp (Or.inl hH2node)
          exact ⟨hn0, hns, hal, heoFinRc, hprev.2.2.2.2.1, heoFinWf, fun _ _ h => by cases h⟩
        · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte] at hp
          exact w.objWf p o (Or.inl hp)
      · cases hp
    have hwDom' : ∀ p, (∃ o, H3 p = some o) ↔ p ∈ w.addrs := fun p => by
      by_cases hpn : p = node
      · subst hpn
        exact ⟨fun _ => hnodeMem, fun _ => ⟨eoFin, by simp only [H3, LkHeapMap.insert, ↓reduceIte]⟩⟩
      · simp only [H3, LkHeapMap.insert, hpn, ↓reduceIte]; exact w.domH p
    have hwLiveDom' : ∀ p, (∃ c, w.live p = some c) ↔
        (p ∈ w.addrs ∨ p ∈ ([] : List (BitVec 64)) ∨ (0 < w.rm.delCap ∧ p = w.rm.delStack) ∨
         (∃ c, allocMapUnion cs.bufLive A p = some c) ∨
         ∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
           o.pay.mpzBuf? = some (p, lcap)) := fun p => by
      rw [w.liveDom p]
      have hmpzEq : (∃ q o lcap, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
            o.pay.mpzBuf? = some (p, lcap)) ↔
          (∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
            o.pay.mpzBuf? = some (p, lcap)) := by
        constructor <;> rintro ⟨q, o, lcap, hq | hq, hmp⟩
        · by_cases hqn : q = node
          · subst hqn; rw [hH2node] at hq; cases hq; cases hmp
          · exact ⟨q, o, lcap, Or.inl (by simp [H3, LkHeapMap.insert, hqn, hq]), hmp⟩
        · cases hq
        · by_cases hqn : q = node
          · subst hqn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; cases hmp
          · simp only [H3, LkHeapMap.insert, hqn, ↓reduceIte] at hq
            exact ⟨q, o, lcap, Or.inl hq, hmp⟩
        · cases hq
      simp only [hmpzEq]
    let w' : LkZoneCoreData cfg.rt H3 [] LkHeapMap.empty 0 (allocMapUnion cs.bufLive A) 0 :=
      { regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
        dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
        disjHQ := fun _ => Or.inr rfl, domH := hwDom', domQ := w.domQ,
        delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
        liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos,
        extra := w.extra, objWf := hwObjWf', liveDom := hwLiveDom' }
    have hhdrEq : eoTmp.hdr = eoFin.hdr := by
      dsimp only [eoTmp, eoFin]
      rw [show [1#64, 1#64].length = 2 from rfl, show [decl, dyn.head].length = 2 from rfl,
        scalarToBytes_length, scalarToBytes_length]
    have hm7Node : (LkZoneCoreData.mem w' ⋆
        (LkPersistMem LkPersistMap.empty ⋆ msRestMem cfg Ψ H dyn' cs ngPfx ngIdx (Eq mF))) m7 := by
      dsimp only [LkZoneCoreData.mem, w']; rw [hObjsFin]
      dsimp only [LkHeapObj.atPtr, eoFin]; rw [ctor_atPtr_2_u64_l]
      dsimp only [Rlctx] at hm7; rw [hhdrEq] at hm7; dsimp only [eoFin] at hm7
      unfold msRestMem lkTypeCheckerMem; fperm hm7
    have hm7TZ : (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty (allocMapUnion cs.bufLive A) ⋆
        msRestMem cfg Ψ H dyn' cs ngPfx ngIdx (Eq mF)) m7 :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by
        have hcore := lkZoneCore_pack w' (F := LkPersistMem LkPersistMap.empty ⋆
          msRestMem cfg Ψ H dyn' cs ngPfx ngIdx (Eq mF)) hm7Node
        fperm hcore⟩
    -- Build `LkAlgRcState` on `H3 = (H.incAtN decl 1).insert node eoFin`!
    have hStInc : LkAlgRcState cfg.M (H.incAtN decl 1)
        (rcAddList (fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn p +
          rcFull cfg.R_env (rcAdd1 R decl) p) [decl, dyn.head]) := by
      have hEq : rcAddList (fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p +
          diagRc dyn p + rcFull cfg.R_env (rcAdd1 R decl) p) [decl, dyn.head] =
          rcAdd1 (fun p => msLocRc dyn cs R_pin ngPfx p +
            rcFull cfg.R_env (rcAdd1 R decl) p) decl := by
        funext p; by_cases h1 : p = decl <;> by_cases h2 : p = dyn.head <;>
          simp [rcAddList, rcAdd1, msLocRc, rcUnit, h1, h2] <;> omega
      rw [hEq]
      rcases hSt0 with ⟨hwf0, hnd0, htc0, hmpz0, hmpzB0, hcs0, ⟨addrs0, hacc0⟩, hLive0⟩
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hincF : ∀ ox : LkHeapObj,
          (lkIncRcN ox.hdr 1).tag = ox.hdr.tag ∧ (lkIncRcN ox.hdr 1).other = ox.hdr.other ∧
          (lkIncRcN ox.hdr 1).csSz = ox.hdr.csSz := fun ox => by
        refine ⟨?_, ?_, ?_⟩ <;>
          (unfold lkIncRcN; split; rfl; split; (split <;> rfl); split; rfl; split <;> rfl)
      have hleBack : H.incAtN decl 1 ⊆_heap H := fun q o' _ hq => by
        unfold LkHeapMap.incAtN at hq; cases hd0 : H decl with
        | none => rw [hd0] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
        | some od =>
          rw [hd0] at hq; by_cases hqd : q = decl
          · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; obtain ⟨ht, ho1, hc⟩ := hincF od
            exact ⟨od, hd0, rfl, ht.symm, ho1.symm, hc.symm⟩
          · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact ⟨o', hq, rfl, rfl, rfl, rfl⟩
      have hwfI : LkHeapWf (H.incAtN decl 1) := fun q o' hq =>
        let ⟨o0, ho0, _⟩ := hleBack q o' trivial hq; hwf0 q o0 ho0
      have hndI : LkHeapNoDanglingH (H.incAtN decl 1) := fun q o' hq c hc =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hup c (hnd0 q o0 ho0 c (hpe ▸ hc))
      have hmpzI : LkHeapMpzWf (H.incAtN decl 1) := fun q o' a s d ls c hq hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpz0 q o0 a s d ls c ho0 (hpe ▸ hpay)
      have hmpzBI : LkHeapMpzBoundWf (H.incAtN decl 1) := fun q o' a s d ls c hq hpay =>
        let ⟨o0, ho0, hpe, _⟩ := hleBack q o' trivial hq; hmpzB0 q o0 a s d ls c ho0 (hpe ▸ hpay)
      have htcI : LkHeapTcWf cfg.M (H.incAtN decl 1) :=
        ⟨hmpzBI, hndI, fun q e he =>
          htc0.2.2 q e (liveExprIn_mono_on hleBack (fun _ _ _ _ => trivial) trivial he)⟩
      have hcsI : ∀ q o', (H.incAtN decl 1) q = some o' → LkObjCsSzWf o' := fun q o' hq => by
        unfold LkHeapMap.incAtN at hq; cases hd0 : H decl with
        | none => rw [hd0] at hq; exact hcs0 q o' hq
        | some od =>
          rw [hd0] at hq; by_cases hqd : q = decl
          · subst hqd; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
            subst hq; intro objs sc hpay
            rw [(hincF od).2.2]; exact hcs0 q od hd0 objs sc hpay
          · simp only [LkHeapMap.insert, hqd, ↓reduceIte] at hq; exact hcs0 q o' hq
      exact ⟨hwfI, hndI, htcI, hmpzI, hmpzBI, hcsI, ⟨addrs0, lkRcAcc_inc hacc0 decl⟩,
        fun q hq => by
          by_cases hqd : q = decl
          · subst hqd; exact hup q hdeclLive0
          · exact hup q (hLive0 q (by
              simp only [rcSupp, rcAdd1, msLocRc] at hq ⊢; rw [ite_eq_right hqd] at hq; omega))⟩
    have hchFin : ∀ c ∈ [decl, dyn.head], LkLiveObjAtH (H.incAtN decl 1) c := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      rcases hc with h1 | h2
      · rw [h1]; exact hup decl hdeclLive0
      · rw [h2]; exact hup dyn.head hheadLive0
    have htc3 : LkHeapTcWf cfg.M ((H.incAtN decl 1).insert node eoFin) :=
      lkHeapTcWf_insert_nonExpr_lctx hStInc.2.2.1 hfrInc hn0 hns (by simp [eoFin]) hchFin
        (not_liveExprIn_of_other_ne (H := (H.incAtN decl 1).insert node eoFin) (eo := eoFin)
          (by simp [LkHeapMap.insert]) fun e ht => by
            dsimp only [eoFin] at ht ⊢; rw [heoFinTag] at ht; rw [heoFinOth]
            cases e <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht ⊢)
    have hSt3' : LkAlgRcState cfg.M ((H.incAtN decl 1).insert node eoFin)
        (rcAdd1 (fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn p +
          rcFull cfg.R_env (rcAdd1 R decl) p) node) :=
      lkAlgRc_insert_fresh_steal (p := node) (tag := 0) (objs := [decl, dyn.head])
        (sc := scalarToBytes i64 fid.hash) (cap := cap) hStInc hn0 hns hfrInc hcapLt (by decide)
        (by simp [lkMaxCtorNumObjs])
        (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcsCapFin
        hchFin htc3
    have hEqR3 : rcAdd1 (fun p => sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn p +
        rcFull cfg.R_env (rcAdd1 R decl) p) node =
        fun p => msLocRc dyn' cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R decl) p := by
      funext p; by_cases h1 : p = node <;>
        simp [rcAdd1, msLocRc, dyn', diagRc, rcUnit, h1] <;> omega
    have hStFin : LkAlgRcState cfg.M H3
        (fun p => msLocRc dyn' cs R_pin ngPfx p + rcFull cfg.R_env (rcAdd1 R decl) p) :=
      hH3eq.symm ▸ (hEqR3 ▸ hSt3')
    have hnotMem : node ∉ nodes := fun hm => by
      obtain ⟨o, ho⟩ := liveLctxChainMemSafe_mem_heap hch node hm
      rw [hfr] at ho; cases ho
    have hch3 : LiveLctxChainMemSafe H3 (node :: nodes) node :=
      LiveLctxChainMemSafe.cons hnotMem
        ⟨hn0, hns, Or.inl ⟨eoFin, by simp [H3, LkHeapMap.insert], heoFinTag, heoFinOth, rfl⟩⟩
        (liveLctxEntryMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hent)
        (liveLctxChainMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hch)
    have hng3 : LiveNameIn H3 ngPfx pfxNm :=
      liveNameIn_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hng
    have hLiveNoNg : ∀ q, rcSupp (fun p => msLocRcNoNg dyn cs R_pin p + rcFull cfg.R_env R p) q →
        LkLiveObjAtH H q := fun q hq =>
      hLive q (by simp only [rcSupp, msLocRcNoNg, rcFull, rcAdd1] at hq ⊢; omega)
    have hdecl0 : decl ≠ 0#64 := by
      rcases hent with ⟨_, _, _, _, _, _, _, _, hc, _⟩ | ⟨_, _, _, _, _, _, _, _, _, hc, _⟩ <;>
        exact hc.1
    exact hQ decl H3 m7 hle03.to_on
      ⟨mF, hmF, hAF, by
        rw [ite_eq_right hdecl0, ite_eq_right hdecl0]
        exact ms_repack_lctx_ng (dyn := dyn) (dyn' := dyn') hFr hdisj hnd hLiveNoNg hcsWf hfl
          herr0 (by simp [List.length_cons, hlen]) hch3 hlp hng3 hngIdx hle03.to_on hStFin hm7TZ⟩

private theorem ms_inc_msMem {cfg Ψ H R A F d k o m} {Q : Post []} {X : XPost}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) (ho : LkLiveObjAtH H o)
    (hQ : ∀ m', LkHeapExt H (H.incAtN o 1) →
      SfTcMemSafeInvAtMem cfg Ψ (H.incAtN o 1) (rcAdd1 R o) A F d k m' → Q () m') :
    lkIncSpec (o, ()) m Q X := by
  obtain ⟨mF, hmF, hAF, hm0⟩ := hm
  exact ms_lk_inc_spec hm0 ho fun m' hext hm' => hQ m' hext ⟨mF, hmF, hAF, hm'⟩

private theorem ms_dec_msMem {cfg Ψ H R A F d k o m} {Q : Post [i32]} {X : XPost}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H (rcAdd1 R o) A F d k m)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' R A F d k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, o, ()) m Q X := by
  obtain ⟨mF, hmF, hAF, hm0⟩ := hm
  exact ms_lk_dec_spec hm0 fun r H' m' hst hm' => hQ r H' m' hst ⟨mF, hmF, hAF, hm'⟩

private theorem msStep_trans_l {R_env R H1 H2 H3}
    (hnd1 : LkHeapNoDanglingH H1)
    (hLive1 : ∀ q, rcSupp (rcFull R_env R) q → LkLiveObjAtH H1 q)
    (h12 : MsStep R_env R H1 H2) (h23 : MsStep R_env R H2 H3) :
    MsStep R_env R H1 H3 := by
  have hfp := liveFootprint_reach hnd1 hLive1
  exact h12.trans (h23.anti (heapReach_of_heapLeOn ⟨hfp.2, hfp.1⟩ h12
    (fun _ h => TwoZoneReach.root h)))

private theorem msMem_live_full {cfg Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq => by
  rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩
  exact hLive q (by simp only [rcSupp] at hq ⊢; omega)

public section

/-- Part 2 (`lctxMkCdeclFresh_ok`): real compiled `lk_lctx_mk_cdecl_fresh` directly in
`sfTcTotalTermCompiledEnv Ψ`! -/
theorem msMem_lctxMkCdeclFresh_ok {cfg Ψ H R A F d k unP un tyP tyE bi m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hun : LiveNameIn H unP un) (hRun : RcReachMs cfg.R_env R H unP)
    (hty : LiveExprIn H tyP tyE) (hRty : RcReachMs cfg.R_env R H tyP)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F
        (if r = 0#64 then d else d + 1) k m' →
      (r ≠ 0#64 → ∃ fid, LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, unP, tyP, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algLctx Ψ).1
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  by_cases hng0 : cfg.st + 24#64 = 0#64
  · rw [ite_eq_left (Or.inr hng0)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl, ite_eq_left rfl]; exact hm)
      (fun h => absurd rfl h)
  · rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hng0)]
    have hnd0 := msMem_to_noDangling hm; have hL0 := msMem_live_full hm
    have hun0 : unP ≠ 0#64 := by
      cases un with
      | anonymous => rw [hun]; decide
      | str _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
    have hty0 : tyP ≠ 0#64 := liveExprIn_ne_zero hty
    refine msMem_ngenNext_spec hm fun fidp H1 m1 hst01 hm1 hfid1 => ?_
    by_cases hf0 : fidp = 0#64
    · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm1
      exact hQ 0#64 H1 m1 hst01 hm1 (fun h => absurd rfl h)
    · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm1
      obtain ⟨fid, hfid⟩ := hfid1 hf0
      have hfidLive : LkLiveObjAtH H1 fidp :=
        msMem_live_full hm1 fidp (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      refine ms_inc_msMem hm1 hfidLive fun m2 hext12 hm2 => ?_
      have hst02 := msStep_trans_l hnd0 hL0 hst01 (msStep_of_heapExt hext12)
      have hfid2 : LiveNameIn (H1.incAtN fidp 1) fidp fid :=
        liveNameIn_mono_on hext12.1.to_on (fun _ _ _ _ => trivial) trivial hfid
      refine msMem_algRc_consume (R := rcAdd1 R fidp) (fun p => rc_le_add1 _ fidp p) hm2
        fun ext R_loc F_rest hFr hSt2 _ hm2TZ hRep2 => ?_
      refine lkAlgRc_expr_mk_fvar hFr (ms_rcAdd1_eq R_loc cfg.R_env (rcAdd1 R fidp) fidp ▸ hSt2)
        hfid2 hm2TZ fun fv H3 m3 hle23 hSt3 hm3 hfv3 => ?_
      obtain ⟨hst23, hm3Mem⟩ := hRep2 fv H3 m3 hle23 hSt3 hm3
      have hst03 := msStep_trans_l hnd0 hL0 hst02 (hst23.anti (heapReach_mono_root
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
      by_cases hfv0 : fv = 0#64
      · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hm3Mem
        refine ms_dec_msMem hm3Mem fun _ H4 m4 hst34 hm4 => ?_
        exact hQ 0#64 H4 m4 (msStep_trans_l hnd0 hL0 hst03 hst34) hm4 (fun h => absurd rfl h)
      · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hm3Mem
        obtain ⟨hle23', hFv3⟩ := hfv3 hfv0
        dsimp only [lkLctxMkCdeclExtSpec]
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h
                             · exact cfg.tc8Ne h
                             · exact hf0 h
                             · exact hun0 h
                             · exact hty0 h)]
        have hIdxM : ∃ idxNum R0, (cell64 (cfg.tc + 8#64 + 8#64) idxNum ⋆ R0) m3 := by
          rcases hm3Mem with ⟨_, _, _, _, dyn3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, hmem3⟩
          unfold lkTypeCheckerMem lkLocalCtxMem at hmem3; exact ⟨dyn3.numIdx, _, by fperm hmem3⟩
        obtain ⟨idxNum, R0, hIdx3⟩ := hIdxM
        refine ⟨idxNum, R0, hIdx3, ?_⟩
        by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
        · rw [ite_eq_left hovf]
          refine ms_dec_msMem hm3Mem fun _ H4 m4 hst34 hm4 => ?_
          refine ms_dec_msMem hm4 fun _ H5 m5 hst45 hm5 => ?_
          have hst04 := msStep_trans_l hnd0 hL0 hst03 (hst34.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
          exact hQ 0#64 H5 m5 (msStep_trans_l hnd0 hL0 hst04 hst45) hm5 (fun h => absurd rfl h)
        · rw [ite_eq_right hovf]
          have hidxLt : idxNum.toNat < 2 ^ 63 := by
            have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
            change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < idxNum.toNat) at h
            have h1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
            omega
          have hcl0 : HeapClosed H (HeapReach H (rcSupp (rcFull cfg.R_env R))) :=
            heapClosed_reach H _
          have hun3 : LiveNameIn H3 unP un := liveNameIn_mono_on hst03 hcl0 hRun hun
          have hty3 : LiveExprIn H3 tyP tyE := liveExprIn_mono_on hst03 hcl0 hRty hty
          have hfid3 : LiveNameIn H3 fidp fid :=
            liveNameIn_mono_on hle23'.to_on (fun _ _ _ _ => trivial) trivial hfid2
          have hfid3L : LkLiveObjAtH H3 fidp :=
            msMem_live_full hm3Mem fidp (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          have hun3L : LkLiveObjAtH H3 unP := liveNameIn_liveObjAt_f hun3
          have hty3L : LkLiveObjAtH H3 tyP := liveExprIn_liveObjAtH hty3
          refine ms_inc_msMem hm3Mem hfid3L fun m4 hext34 hm4 => ?_
          have hun4L : LkLiveObjAtH _ unP :=
            liveNameIn_liveObjAt_f
              (liveNameIn_mono_on hext34.1.to_on (fun _ _ _ _ => trivial) trivial hun3)
          refine ms_inc_msMem hm4 hun4L fun m5 hext45 hm5 => ?_
          have hext35 := LkHeapExt.trans hext34 hext45
          have hty5L : LkLiveObjAtH _ tyP :=
            liveExprIn_liveObjAtH
              (liveExprIn_mono_on hext35.1.to_on (fun _ _ _ _ => trivial) trivial hty3)
          refine ms_inc_msMem hm5 hty5L fun m6 hext56 hm6 => ?_
          have hext36 := LkHeapExt.trans hext35 hext56
          have hst06 := msStep_trans_l hnd0 hL0 hst03 (msStep_of_heapExt hext36)
          have hfid6 := liveNameIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hfid3
          have hun6 := liveNameIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hun3
          have hty6 := liveExprIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hty3
          let R_base := rcAdd1 (rcAdd1 R fidp) fv
          refine msMem_algRc_consume (R := R_base)
            (fun p => by unfold R_base rcAdd1; omega) hm6
            fun ext6 R_loc6 F_rest6 hFr6 hSt6 _ hm6TZ hRep6 => ?_
          have hEq6 : rcAddList (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
              [lkBox idxNum, fidp, unP, tyP] =
              rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env
                (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) p) (lkBox idxNum) := by
            funext p; simp only [rcAddList, rcAdd1, rcFull]; omega
          have hSt6List := hEq6 ▸ lkAlgRc_add1_scalar hSt6 (lkBox_isTaggedScalar_l idxNum)
          refine lkAlgRc_ldecl_mk_cdecl hFr6 hSt6List hidxLt hfid6 hun6 hty6 hm6TZ
            fun decl H7 m7 hle67 hSt7 hm7 hdecl7 => ?_
          obtain ⟨hst67, hm7Mem⟩ := hRep6 decl H7 m7 hle67 hSt7 hm7
          have hst07 := msStep_trans_l hnd0 hL0 hst06 (hst67.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
          by_cases hd0 : decl = 0#64
          · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm7Mem
            refine ms_dec_msMem hm7Mem fun _ H8 m8 hst78 hm8 => ?_
            refine ms_dec_msMem hm8 fun _ H9 m9 hst89 hm9 => ?_
            have hst08 := msStep_trans_l hnd0 hL0 hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
            exact hQ 0#64 H9 m9 (msStep_trans_l hnd0 hL0 hst08 hst89) hm9 (fun h => absurd rfl h)
          · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm7Mem
            obtain ⟨hle67', hent7⟩ := hdecl7 hd0
            have hfid7 := liveNameIn_mono_on hle67'.to_on (fun _ _ _ _ => trivial) trivial hfid6
            have hFv7 : LiveExprIn H7 fv (.fvar fid) :=
              liveExprIn_mono_on (hext36.1.trans hle67').to_on (fun _ _ _ _ => trivial) trivial hFv3
            refine msMem_lctxPushNode_step (idxNum := idxNum)
              (Q := fun (res, ()) m8 =>
                if res = 0#64 then
                  lkDecExtCoreSpec (cfg.rt, fv, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (0#64, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                else
                  lkDecExtCoreSpec (cfg.rt, res, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (fv, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
              hm7Mem hfid7 hent7 fun res H8 m8 hst78 hm8 => ?_
            dsimp only
            have hst08 := msStep_trans_l hnd0 hL0 hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; rw [ite_eq_left hres0, ite_eq_left hres0] at hm8
              refine ms_dec_msMem hm8 fun _ H9 m9 hst89 hm9 => ?_
              refine ms_dec_msMem hm9 fun _ H10 m10 hst910 hm10 => ?_
              have hst09 := msStep_trans_l hnd0 hL0 hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ 0#64 H10 m10 (msStep_trans_l hnd0 hL0 hst09 hst910) hm10
                (fun h => absurd rfl h)
            · rw [ite_eq_right hres0]; rw [ite_eq_right hres0, ite_eq_right hres0] at hm8
              have hFv8 : LiveExprIn H8 fv (.fvar fid) :=
                liveExprIn_mono_on hst78 (heapClosed_reach H7 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv7
              refine ms_dec_msMem hm8 fun _ H9 m9 hst89 hm9 => ?_
              have hFv9 : LiveExprIn H9 fv (.fvar fid) :=
                liveExprIn_mono_on hst89 (heapClosed_reach H8 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv8
              -- Swap `rcAdd1 (rcAdd1 R fidp) fv` -> `rcAdd1 (rcAdd1 R fv) fidp` to drop `fidp`!
              have hSwap : R_base = rcAdd1 (rcAdd1 R fv) fidp := by
                funext p; unfold R_base rcAdd1; split <;> split <;> omega
              refine ms_dec_msMem (hSwap ▸ hm9) fun _ H10 m10 hst910 hm10 => ?_
              have hFv10 : LiveExprIn H10 fv (.fvar fid) :=
                liveExprIn_mono_on hst910 (heapClosed_reach H9 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hFv9
              have hst09 := msStep_trans_l hnd0 hL0 hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
              have hst010 := msStep_trans_l hnd0 hL0 hst09 (hst910.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ fv H10 m10 hst010
                (by rw [ite_eq_right hfv0, ite_eq_right hfv0]; exact hm10)
                (fun _ => ⟨fid, hFv10⟩)

/-- Part 2 (`lctxMkLdeclFresh_ok`): real compiled `lk_lctx_mk_ldecl_fresh` directly in
`sfTcTotalTermCompiledEnv Ψ`! -/
theorem msMem_lctxMkLdeclFresh_ok {cfg Ψ H R A F d k unP un tyP tyE valP valE m} {Q : Post [i64]}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hun : LiveNameIn H unP un) (hRun : RcReachMs cfg.R_env R H unP)
    (hty : LiveExprIn H tyP tyE) (hRty : RcReachMs cfg.R_env R H tyP)
    (hval : LiveExprIn H valP valE) (hRval : RcReachMs cfg.R_env R H valP)
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      SfTcMemSafeInvAtMem cfg Ψ H' (if r = 0#64 then R else rcAdd1 R r) A F
        (if r = 0#64 then d else d + 1) k m' →
      (r ≠ 0#64 → ∃ fid, LiveExprIn H' r (.fvar fid)) → Q (r, ()) m') :
    sfTcTotalTermCompiledEnv Ψ "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, unP, tyP, valP, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMs_lift_full (sfFullCompiledTcEnv_algLctx Ψ).2.1
  dsimp only [lkLctxMkLdeclFreshExtSpec]
  by_cases hng0 : cfg.st + 24#64 = 0#64
  · rw [ite_eq_left (Or.inr hng0)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (by rw [ite_eq_left rfl, ite_eq_left rfl]; exact hm)
      (fun h => absurd rfl h)
  · rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hng0)]
    have hnd0 := msMem_to_noDangling hm; have hL0 := msMem_live_full hm
    have hun0 : unP ≠ 0#64 := by
      cases un with
      | anonymous => rw [hun]; decide
      | str _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
      | num _ _ => rcases hun with ⟨_, _, hc, _⟩; exact hc.1
    have hty0 : tyP ≠ 0#64 := liveExprIn_ne_zero hty
    have hval0 : valP ≠ 0#64 := liveExprIn_ne_zero hval
    refine msMem_ngenNext_spec hm fun fidp H1 m1 hst01 hm1 hfid1 => ?_
    by_cases hf0 : fidp = 0#64
    · rw [ite_eq_left hf0]; rw [ite_eq_left hf0] at hm1
      exact hQ 0#64 H1 m1 hst01 hm1 (fun h => absurd rfl h)
    · rw [ite_eq_right hf0]; rw [ite_eq_right hf0] at hm1
      obtain ⟨fid, hfid⟩ := hfid1 hf0
      have hfidLive : LkLiveObjAtH H1 fidp :=
        msMem_live_full hm1 fidp (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
      refine ms_inc_msMem hm1 hfidLive fun m2 hext12 hm2 => ?_
      have hst02 := msStep_trans_l hnd0 hL0 hst01 (msStep_of_heapExt hext12)
      have hfid2 : LiveNameIn (H1.incAtN fidp 1) fidp fid :=
        liveNameIn_mono_on hext12.1.to_on (fun _ _ _ _ => trivial) trivial hfid
      refine msMem_algRc_consume (R := rcAdd1 R fidp) (fun p => rc_le_add1 _ fidp p) hm2
        fun ext R_loc F_rest hFr hSt2 _ hm2TZ hRep2 => ?_
      refine lkAlgRc_expr_mk_fvar hFr (ms_rcAdd1_eq R_loc cfg.R_env (rcAdd1 R fidp) fidp ▸ hSt2)
        hfid2 hm2TZ fun fv H3 m3 hle23 hSt3 hm3 hfv3 => ?_
      obtain ⟨hst23, hm3Mem⟩ := hRep2 fv H3 m3 hle23 hSt3 hm3
      have hst03 := msStep_trans_l hnd0 hL0 hst02 (hst23.anti (heapReach_mono_root
        (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
      by_cases hfv0 : fv = 0#64
      · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hm3Mem
        refine ms_dec_msMem hm3Mem fun _ H4 m4 hst34 hm4 => ?_
        exact hQ 0#64 H4 m4 (msStep_trans_l hnd0 hL0 hst03 hst34) hm4 (fun h => absurd rfl h)
      · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hm3Mem
        obtain ⟨hle23', hFv3⟩ := hfv3 hfv0
        dsimp only [lkLctxMkLdeclExtSpec]
        rw [ite_eq_right (by intro h; rcases h with h | h | h | h | h
                             · exact cfg.tc8Ne h
                             · exact hf0 h
                             · exact hun0 h
                             · exact hty0 h
                             · exact hval0 h)]
        have hIdxM : ∃ idxNum R0, (cell64 (cfg.tc + 8#64 + 8#64) idxNum ⋆ R0) m3 := by
          rcases hm3Mem with ⟨_, _, _, _, dyn3, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, hmem3⟩
          unfold lkTypeCheckerMem lkLocalCtxMem at hmem3; exact ⟨dyn3.numIdx, _, by fperm hmem3⟩
        obtain ⟨idxNum, R0, hIdx3⟩ := hIdxM
        refine ⟨idxNum, R0, hIdx3, ?_⟩
        by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult idxNum = true
        · rw [ite_eq_left hovf]
          refine ms_dec_msMem hm3Mem fun _ H4 m4 hst34 hm4 => ?_
          refine ms_dec_msMem hm4 fun _ H5 m5 hst45 hm5 => ?_
          have hst04 := msStep_trans_l hnd0 hL0 hst03 (hst34.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
          exact hQ 0#64 H5 m5 (msStep_trans_l hnd0 hL0 hst04 hst45) hm5 (fun h => absurd rfl h)
        · rw [ite_eq_right hovf]
          have hidxLt : idxNum.toNat < 2 ^ 63 := by
            have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
            change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < idxNum.toNat) at h
            have h1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
            omega
          have hcl0 : HeapClosed H (HeapReach H (rcSupp (rcFull cfg.R_env R))) :=
            heapClosed_reach H _
          have hun3 : LiveNameIn H3 unP un := liveNameIn_mono_on hst03 hcl0 hRun hun
          have hty3 : LiveExprIn H3 tyP tyE := liveExprIn_mono_on hst03 hcl0 hRty hty
          have hval3 : LiveExprIn H3 valP valE := liveExprIn_mono_on hst03 hcl0 hRval hval
          have hfid3 : LiveNameIn H3 fidp fid :=
            liveNameIn_mono_on hle23'.to_on (fun _ _ _ _ => trivial) trivial hfid2
          have hfid3L : LkLiveObjAtH H3 fidp :=
            msMem_live_full hm3Mem fidp (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)
          refine ms_inc_msMem hm3Mem hfid3L fun m4 hext34 hm4 => ?_
          have hun4L : LkLiveObjAtH _ unP :=
            liveNameIn_liveObjAt_f
              (liveNameIn_mono_on hext34.1.to_on (fun _ _ _ _ => trivial) trivial hun3)
          refine ms_inc_msMem hm4 hun4L fun m5 hext45 hm5 => ?_
          have hext35 := LkHeapExt.trans hext34 hext45
          have hty5L : LkLiveObjAtH _ tyP :=
            liveExprIn_liveObjAtH
              (liveExprIn_mono_on hext35.1.to_on (fun _ _ _ _ => trivial) trivial hty3)
          refine ms_inc_msMem hm5 hty5L fun m6 hext56 hm6 => ?_
          have hext36 := LkHeapExt.trans hext35 hext56
          have hval6L : LkLiveObjAtH _ valP :=
            liveExprIn_liveObjAtH
              (liveExprIn_mono_on hext36.1.to_on (fun _ _ _ _ => trivial) trivial hval3)
          refine ms_inc_msMem hm6 hval6L fun m6b hext66b hm6b => ?_
          have hext36b := LkHeapExt.trans hext36 hext66b
          have hst06b := msStep_trans_l hnd0 hL0 hst03 (msStep_of_heapExt hext36b)
          have hfid6 := liveNameIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hfid3
          have hun6 := liveNameIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hun3
          have hty6 := liveExprIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hty3
          have hval6 := liveExprIn_mono_on hext36b.1.to_on (fun _ _ _ _ => trivial) trivial hval3
          let R_base := rcAdd1 (rcAdd1 R fidp) fv
          refine msMem_algRc_consume (R := R_base)
            (fun p => by unfold R_base rcAdd1; omega) hm6b
            fun ext6 R_loc6 F_rest6 hFr6 hSt6 _ hm6TZ hRep6 => ?_
          have hEq6 : rcAddList (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
              [lkBox idxNum, fidp, unP, tyP, valP] =
              rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env
                (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) valP) p) (lkBox idxNum) := by
            funext p; simp only [rcAddList, rcAdd1, rcFull]; omega
          have hSt6List := hEq6 ▸ lkAlgRc_add1_scalar hSt6 (lkBox_isTaggedScalar_l idxNum)
          refine lkAlgRc_ldecl_mk_ldecl hFr6 hSt6List hidxLt hfid6 hun6 hty6 hval6 hm6TZ
            fun decl H7 m7 hle67 hSt7 hm7 hdecl7 => ?_
          obtain ⟨hst67, hm7Mem⟩ := hRep6 decl H7 m7 hle67 hSt7 hm7
          have hst07 := msStep_trans_l hnd0 hL0 hst06b (hst67.anti (heapReach_mono_root
            (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
          by_cases hd0 : decl = 0#64
          · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm7Mem
            refine ms_dec_msMem hm7Mem fun _ H8 m8 hst78 hm8 => ?_
            refine ms_dec_msMem hm8 fun _ H9 m9 hst89 hm9 => ?_
            have hst08 := msStep_trans_l hnd0 hL0 hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
            exact hQ 0#64 H9 m9 (msStep_trans_l hnd0 hL0 hst08 hst89) hm9 (fun h => absurd rfl h)
          · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm7Mem
            obtain ⟨hle67', hent7⟩ := hdecl7 hd0
            have hfid7 := liveNameIn_mono_on hle67'.to_on (fun _ _ _ _ => trivial) trivial hfid6
            have hFv7 : LiveExprIn H7 fv (.fvar fid) :=
              liveExprIn_mono_on (hext36b.1.trans hle67').to_on
                (fun _ _ _ _ => trivial) trivial hFv3
            refine msMem_lctxPushNode_step (idxNum := idxNum)
              (Q := fun (res, ()) m8 =>
                if res = 0#64 then
                  lkDecExtCoreSpec (cfg.rt, fv, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (0#64, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False)
                else
                  lkDecExtCoreSpec (cfg.rt, res, ()) m8
                    (fun _ m9 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m9
                      (fun _ m10 => Q (fv, ()) m10) (fun _ _ _ _ => False)) (fun _ _ _ _ => False))
              hm7Mem hfid7 hent7 fun res H8 m8 hst78 hm8 => ?_
            dsimp only
            have hst08 := msStep_trans_l hnd0 hL0 hst07 (hst78.anti (heapReach_mono_root
              (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
            by_cases hres0 : res = 0#64
            · rw [ite_eq_left hres0]; rw [ite_eq_left hres0, ite_eq_left hres0] at hm8
              refine ms_dec_msMem hm8 fun _ H9 m9 hst89 hm9 => ?_
              refine ms_dec_msMem hm9 fun _ H10 m10 hst910 hm10 => ?_
              have hst09 := msStep_trans_l hnd0 hL0 hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ 0#64 H10 m10 (msStep_trans_l hnd0 hL0 hst09 hst910) hm10
                (fun h => absurd rfl h)
            · rw [ite_eq_right hres0]; rw [ite_eq_right hres0, ite_eq_right hres0] at hm8
              have hFv8 : LiveExprIn H8 fv (.fvar fid) :=
                liveExprIn_mono_on hst78 (heapClosed_reach H7 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv7
              refine ms_dec_msMem hm8 fun _ H9 m9 hst89 hm9 => ?_
              have hFv9 : LiveExprIn H9 fv (.fvar fid) :=
                liveExprIn_mono_on hst89 (heapClosed_reach H8 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, R_base, ↓reduceIte]; omega)) hFv8
              have hSwap : R_base = rcAdd1 (rcAdd1 R fv) fidp := by
                funext p; unfold R_base rcAdd1; split <;> split <;> omega
              refine ms_dec_msMem (hSwap ▸ hm9) fun _ H10 m10 hst910 hm10 => ?_
              have hFv10 : LiveExprIn H10 fv (.fvar fid) :=
                liveExprIn_mono_on hst910 (heapClosed_reach H9 _)
                  (TwoZoneReach.root
                    (by simp only [rcSupp, rcFull, rcAdd1, ↓reduceIte]; omega)) hFv9
              have hst09 := msStep_trans_l hnd0 hL0 hst08 (hst89.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1, R_base] at hq ⊢; omega)))
              have hst010 := msStep_trans_l hnd0 hL0 hst09 (hst910.anti (heapReach_mono_root
                (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
              exact hQ fv H10 m10 hst010
                (by rw [ite_eq_right hfv0, ite_eq_right hfv0]; exact hm10)
                (fun _ => ⟨fid, hFv10⟩)

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 msMem_lctxMkCdeclFresh_ok
#assert_std3 msMem_lctxMkLdeclFresh_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Lctx
