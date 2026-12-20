/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalcExt.OomFrame
import LeanQbe.T.Logic.FrameCalcExt.GrindPacks
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc.WnfTactics
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 `CtxWfCastB` Strict Bridge: `lk_tc_is_nat_succ` from `SfUnifiedCicMetaWf`
(`SingleFile/UnivTcCtxWfStrictNat`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) `CtxWfCastB`-guarded discharge
of real compiled `lk_tc_is_nat_succ` directly on `SfStrictCtxWfInvHAt` inside
`sfFullCompiledTcEnv Ψ` from **`SfUnifiedCicMetaWf`** (**ZERO** unguarded `nat_succ_arg_ty` —
uses `hMeta.nat_succ_arg_ty_wf hm.2 heT` directly!), plus shared `SfStrictCtxWfInvHAt` repacking
combinators for `UnivTcCtxWfStrictUnfold`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictNat

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.Rep LeanQbe.T.LinkRec
open LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2 (sameRegionsGeom_refl)
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters (lkExprLitData)
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtx
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs (lkLocalCtxMem lkNameGenMem)
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
  (LkHeapTcWf lkLiveObjAt_ne_of_fresh lkHeapTcWf_of_fresh_insert)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv (SfTcDyn SfTcCaches)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
  (lkTwoZoneExt_unpack_mh lkTwoZoneExt_to_liveHeapInv)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
  (lkLitMkExtSpec lkExprMkLitExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
  (lkTwoZoneExt_liveLit_to_hashAt lkExprLitData_eq_data)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (isTaggedScalar_false_and1 liveCtor_objTag liveCtor_ctorGet liveExpr_objTag_ctor
   liveExpr_ptr_props)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub
  (lkNatSubRcTwoZoneExtSpec)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  (LkRcInv rcAdd1 rcFull rcSupp rcSupp_sub_add1)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
  (allocMapUnion LkHeapMpzBoundWf lkRcAcc_alloc_leaf)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (lkAlg_liveName_isNatOp)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase (LkAlgRcState)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcStrictBridgeCic2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfBase
open scoped LeanQbe.T.FC LeanQbe.T.BvHom LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCtxWfStrictNat leaked arch imports: {arch.toList}"

local notation "t1" => ([i64] : List Ty)
local notation "t2" => ([i64, i64] : List Ty)

public section

/-! ## 1. Shared `SfStrictTcInvHAt` / `SfStrictCtxWfInvHAt` Repacking Combinators -/

theorem sfCtxWf_headPin_of_headEq {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Fr : SfAssemblyFrame}
    {dyn : SfTcDyn} {m m' : Mem 64}
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hM1 : ∃ R2, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R2) m') :
    ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m' := by
  intro h hh
  obtain ⟨R0, hR0⟩ := hp h hh
  obtain ⟨R1, hR1⟩ := hM0
  have hEq : h = dyn.head := Option.some.inj ((loadVal_cell64 hR0).symm.trans (loadVal_cell64 hR1))
  rw [hEq]; exact hM1

theorem sfCtxWf_repack_mono_cs {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H H' R Fr Δ lps k m m'}
    {dyn : SfTcDyn} {cs' : SfTcCaches} {R_pin' : BitVec 64 → Nat}
    {ngPfx ngIdx : BitVec 64} {pfxNm : LkName}
    (hFr : LkExtFramed Fr.tcFr.allocs Fr.tcFr.mem)
    (hdisjA : ∀ p, cs'.bufLive p = none ∨ Fr.tcFr.allocs p = none)
    (hle : H ⊆_heap H') (hndH : LkHeapNoDanglingH H)
    (hSt' : LkAlgRcState cfg.base.M H'
      (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs' q + R_pin' q + rcUnit ngPfx q) +
        rcFull cfg.R_env R q))
    (hRpinEnv : ∀ p, rcSupp (fun q => R_pin' q + cfg.R_env q) p → LkLiveObjAtH H p)
    (hcs' : SfUnifiedCachesWf InBound bud env oc lkenv lps v fvSt H' R_pin' cs')
    (hfl : dyn.fl.toNat ≤ k) (hcompat : SfCtxCompatCastB InBound bud env oc lkenv lps v fvSt Δ)
    (hndV : VLCtx.FVarsNodup Δ.entries)
    (hch : LiveVLCtxChainWfCastB InBound bud env oc lkenv lps v H dyn.head Δ.entries)
    (hlp : LiveLpsIn H dyn.lpP lps)
    (hrlp : dyn.lpP = 1#64 ∨ HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP)
    (hng : LiveNameIn H ngPfx pfxNm)
    (hp : ∀ h, Fr.headPin = some h → ∃ R0, (cell64 (cfg.base.tc + 8#64) h ⋆ R0) m)
    (hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m)
    (hm' : (LkTwoZoneExtInv cfg.base.rt H' LkPersistMap.empty
        (allocMapUnion cs'.bufLive Fr.tcFr.allocs) ⋆
      lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool
        cfg.base.defSafety dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1
        dyn.d2 dyn.dn cfg.base.hooks cfg.base.natMax ⋆
      cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
      cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
      lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
      cs'.mem cfg.base.st ⋆
      cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
      SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem) m') :
    SfStrictTcInvHAt cfg Ψ fvSt H' R Fr Δ lps k m' := by
  have hfpPinEnv : UnivTcWhnfDeepWpBase.LiveFootprint H
      (HeapReach H (rcSupp (fun q => R_pin' q + cfg.R_env q))) :=
    let h := liveFootprint_reach hndH hRpinEnv; ⟨h.2, h.1⟩
  have hch' := liveVLCtxChainWfCastB_mono_on hle.to_on (heapClosed_true H) trivial hch
  have hlp' := liveLpsIn_mono hle hlp
  have hng' := liveNameIn_mono hle hng
  have hrlp' : dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp (fun q => R_pin' q + cfg.R_env q)) dyn.lpP :=
    hrlp.imp id fun hhr =>
      UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpPinEnv hle.to_on
        (fun _ hp0 => TwoZoneReach.root hp0) dyn.lpP hhr
  have hmEnv := sep_mono (fun _ hx => lkEnvLiveMemVerCov_mono_on hndH
    (fun q hq => hRpinEnv q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)) hle.to_on hx)
    (by fperm hm' : (lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆ _) m')
  refine ⟨⟨hFr, dyn, cs', R_pin', ngPfx, ngIdx, pfxNm, hdisjA, hSt', hcs', hfl, hcompat, hndV,
    hch', hlp', hrlp', hng', by fperm hmEnv⟩,
    sfCtxWf_headPin_of_headEq hp hM0 (by unfold lkTypeCheckerMem lkLocalCtxMem at hmEnv
                                         exact ⟨_, by fperm hmEnv⟩)⟩

end

private theorem sfcw_isNatSucc_steal_ctor {M : Nat} {H : LkHeapMap} {p ch : BitVec 64}
    {eo : LkHeapObj} (hfresh : H p = none) (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : UnivTcWhnfDeepWpBase.LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hchLive : LkLiveObjAtH H ch) (hchPay : eo.pay.children = [ch])
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (heoTag : eo.hdr.tag.toNat = 0 ∨ eo.hdr.tag.toNat = 9) (heoCs : LkObjCsSzWf eo) :
    H ⊆_heap H.insert p eo ∧ LkHeapWf (H.insert p eo) ∧ LkHeapNoDanglingH (H.insert p eo) ∧
    LkHeapTcWf M (H.insert p eo) ∧ UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.insert p eo) ∧
    LkHeapMpzBoundWf (H.insert p eo) ∧ (∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  refine ⟨hle, fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq,
    fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; rw [hchPay, List.mem_singleton] at hc
        exact lkLiveObjAtH_mono_on hle trivial (hc ▸ hchLive)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
        exact lkLiveObjAtH_mono_on hle trivial (hnd q o hq c hc),
    ?_,
    fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact absurd hpay (hnm a s d ls c)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay,
    fun q o a s d ls c hq hpay => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact absurd hpay (hnm a s d ls c)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpzB q o a s d ls c hq hpay,
    fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact heoCs
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs q o hq⟩
  refine lkHeapTcWf_of_fresh_insert htc hfresh hp0 hpNs hnm
    (fun c hc => by rw [hchPay, List.mem_singleton] at hc; subst hc; exact hchLive)
    fun ex hex => ?_
  have htag09 : ∀ t objs sc, LkTwoZoneCtor (H.insert p eo) LkPersistMap.empty p t objs sc →
      t = 0 ∨ t = 9 := fun _ _ _ ⟨_, _, h⟩ => by
    rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp, _⟩
    · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
      rw [← htg]; exact heoTag
    · cases hp
  cases ex with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ => exact ⟨Nat.zero_le _, trivial⟩
  | app _ _ | mdata _ _ =>
    rcases hex with ⟨_, _, hc', _⟩; rcases htag09 _ _ _ hc' with h | h <;> cases h
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases hex with ⟨_, _, _, hc', _⟩; rcases htag09 _ _ _ hc' with h | h <;> cases h
  | letE _ _ _ _ _ =>
    rcases hex with ⟨_, _, _, _, hc', _⟩; rcases htag09 _ _ _ hc' with h | h <;> cases h

private theorem sfcw_isNatSucc_lit_step {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R Fr Δ lps k e np n m}
    {Q : Post t1}
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m)
    (heOrig : LiveExprIn H e (.lit (.natVal n))) (hn : LiveNatIn H np n) (hnPos : 0 < n)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, LkExpr.lit (.natVal n) ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') :
    lkCps lkNatSubRcTwoZoneExtSpec (cfg.base.rt, cfg.base.pool, np, 3#64, ())
      (fun (pred, ()) m1 =>
        if pred = 0#64 then
          lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
            (fun () m2 => Q (0#64, ()) m2) m1
        else
          lkCps (lkLitMkExtSpec 0) (cfg.base.rt, pred, ())
            (fun (plit, ()) m2 =>
              if plit = 0#64 then
                lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
                  (fun () m3 => Q (0#64, ()) m3) m2
              else
                lkCps lkExprMkLitExtSpec (cfg.base.rt, plit, ())
                  (fun (pe, ()) m3 =>
                    if pe = 0#64 then
                      lkCps lkTcSetErrSpec (cfg.base.tc, 15#32, 0#64, 0#64, 0#64, ())
                        (fun () m4 => Q (0#64, ()) m4) m3
                    else Q (pe, ()) m3) m2) m1) m := by
  have hcl := hMeta.castMeta.metaCast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    hMeta.castMeta.curIdx_lt
  rcases hm.1 with ⟨⟨hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, hdisj, hSt, hcs, hfl, hcompat, hndV,
    hch, hlp, hrlp, hng, hmem⟩, hp⟩
  have hM0 : ∃ R1, (cell64 (cfg.base.tc + 8#64) dyn.head ⋆ R1) m := by
    unfold lkTypeCheckerMem lkLocalCtxMem at hmem; exact ⟨_, by fperm hmem⟩
  let R_loc : BitVec 64 → Nat :=
    fun q => rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q + rcUnit ngPfx q
  let R_tot : BitVec 64 → Nat := fun q => R_loc q + rcFull cfg.R_env R q
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆
    lkNameGenMem (cfg.base.st + 24#64) ngPfx ngIdx ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ Fr.tcFr.mem
  have hfpRc : UnivTcWhnfDeepWpBase.LiveFootprint H (sfRcReach cfg H R) :=
    let h := liveFootprint_reach hSt.2.1 fun q hq =>
      hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega)
    ⟨h.2, h.1⟩
  have hRpinEnv : ∀ q, rcSupp (fun r => R_pin r + cfg.R_env r) q → LkLiveObjAtH H q := fun q hq =>
    hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
  have h1Live : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
  refine ⟨H, n, 1, allocMapUnion cs.bufLive Fr.tcFr.allocs, Frest, by decide, hSt.2.2.1.1, hn,
    h1Live, by dsimp only [Frest]; fperm hmem, fun pred H1 m1 hEq1 hmpz1 hm1 hpred => ?_⟩
  have hStep1 : H ⊆_heap H1 ∧ LkAlgRcState cfg.base.M H1
      (fun q => R_loc q + rcFull cfg.R_env (if pred = 0#64 then R else rcAdd1 R pred) q) := by
    rcases hEq1 with hEqH | ⟨hp0, hpNs, eoP, hHnone, rfl, hhdrP, hchP, hcsP⟩
    · rw [hEqH] at hpred ⊢
      refine ⟨LkHeapLe.refl H, ?_⟩
      by_cases hpz : pred = 0#64
      · rw [ite_eq_left hpz]; exact hSt
      · rw [ite_eq_right hpz]
        obtain ⟨hpredL, hNoneOrSc⟩ := hpred hpz
        have hsc : isTaggedScalar pred = true := by
          rcases hNoneOrSc with hnone | hsc
          · rcases hpredL with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
            · exact UnivAlgLctxWpFreshCore.lkBox_isTaggedScalar_f _
            · rw [hnone] at ho; cases ho
            · cases hp'
          · exact hsc
        have hEqR :
            (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R pred) q) = rcAdd1 R_tot pred := by
          funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
        rw [hEqR]
        have hrc' : LkRcInv H (rcAdd1 R_tot pred) := by
          obtain ⟨addrs, hndA, hdomA, hmA⟩ := hSt.2.2.2.2.2.2.1
          refine ⟨addrs, hndA, hdomA, fun q o hqo => ?_⟩
          have hqp : q ≠ pred := fun h => by subst h; rw [(hSt.1 q o hqo).2] at hsc; cases hsc
          have h1 := hmA q o hqo
          unfold rcAdd1; rw [ite_eq_right hqp, Nat.add_zero]; exact h1
        have hRl' : ∀ q, rcSupp (rcAdd1 R_tot pred) q → LkLiveObjAtH H q := fun q hq => by
          by_cases hqp : q = pred
          · subst hqp; exact Or.inr (Or.inl hsc)
          · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
            exact hSt.2.2.2.2.2.2.2 q hq
        exact ⟨hSt.1, hSt.2.1, hSt.2.2.1, hSt.2.2.2.1, hSt.2.2.2.2.1, hSt.2.2.2.2.2.1, hrc', hRl'⟩
    · rw [ite_eq_right hp0]
      have hle1 := lkHeapLe_of_alloc (obj := eoP) hHnone
      have hpredL := (hpred hp0).1
      have hwf1 : LkHeapWf (H.insert pred eoP) := fun q o hq => by
        by_cases hqp : q = pred
        · subst hqp; exact ⟨hp0, hpNs⟩
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.1 q o hq
      have hnd1 : LkHeapNoDanglingH (H.insert pred eoP) := fun q o hq c hc => by
        by_cases hqp : q = pred
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; rw [hchP] at hc; cases hc
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
          exact lkLiveObjAtH_mono_on hle1 trivial (hSt.2.1 q o hq c hc)
      have htc1 : LkHeapTcWf cfg.base.M (H.insert pred eoP) := by
        refine ⟨hmpz1, hnd1, fun q ex hex => ?_⟩
        have hleBack : LkHeapLeOn (LkLiveObjAtH H) (H.insert pred eoP) H := fun r o hr h1 => by
          have hrp : r ≠ pred := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hr
          simp only [LkHeapMap.insert, hrp, ↓reduceIte] at h1; exact ⟨o, h1, rfl, rfl, rfl, rfl⟩
        have hclDom : HeapClosed (H.insert pred eoP) (LkLiveObjAtH H) := by
          intro r c hr hedge
          have hrp : r ≠ pred := lkLiveObjAt_ne_of_fresh hHnone hp0 hpNs hr
          rcases hr with rfl | hsc | ⟨or0, hor0⟩
          · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
            · exact absurd rfl hc'.1
            · exact absurd rfl ha'.1
          · rcases hedge with ⟨_, _, _, hc', _⟩ | ⟨_, ha', _⟩
            · rw [hc'.2.1] at hsc; cases hsc
            · rw [ha'.2.1] at hsc; cases hsc
          · have hcMem : c ∈ or0.pay.children := by
              rcases hedge with ⟨_, objs, sc, hc', hcm⟩ | ⟨elems, ha', hcm⟩
              · rcases hc' with ⟨_, _, ⟨o', ho', _, _, hpay'⟩ | ⟨_, hp', _⟩⟩
                · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                  rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
                · cases hp'
              · rcases ha' with ⟨_, _, ⟨o', _, ho', _, hpay'⟩ | ⟨_, _, _, hp', _⟩⟩
                · simp only [LkHeapMap.insert, hrp, ↓reduceIte] at ho'
                  rw [hor0] at ho'; injection ho' with hEq; subst hEq; rw [hpay']; exact hcm
                · cases hp'
            exact hSt.2.1 r or0 hor0 c hcMem
        by_cases hqp : q = pred
        · subst hqp
          have htagMpz : eoP.hdr.tag.toNat = lkTagMpz := by rw [hhdrP]; decide
          have hnotE : ∀ t os sc, t < 12 →
              LkTwoZoneCtor (H.insert q eoP) LkPersistMap.empty q t os sc → False := by
            intro t _ _ ht ⟨_, _, h⟩
            rcases h with ⟨o, ho, htg, _, _⟩ | ⟨_, hp', _⟩
            · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho; subst ho
              rw [htagMpz] at htg; unfold lkTagMpz at htg; omega
            · cases hp'
          cases ex <;>
            first
            | (rcases hex with ⟨_, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
            | (rcases hex with ⟨_, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
            | (rcases hex with ⟨_, _, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
            | (rcases hex with ⟨_, _, _, _, hc', _⟩; exact False.elim (hnotE _ _ _ (by decide) hc'))
        · obtain ⟨o1, ho1⟩ := (UnivTcCicRuntimeWpBase.liveExprIn_heap_some hex).2.2
          simp only [LkHeapMap.insert, hqp, ↓reduceIte] at ho1
          exact hSt.2.2.1.2.2 q ex
            (liveExprIn_mono_on hleBack hclDom (Or.inr (Or.inr ⟨o1, ho1⟩)) hex)
      have hmpzW1 : UnivTcWhnfDeepWpBase.LkHeapMpzWf (H.insert pred eoP) :=
        fun q o a s d ls c hq hpay => by
        by_cases hqp : q = pred
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
          rcases hpredL with (⟨_, hbox⟩ | ⟨_, eo', ma', ms', md', ls', lc', ho', _, hpay', hmd',
              hms', hpos', htop', _⟩) | ⟨_, _, _, _, hp', _⟩
          · rw [hbox] at hpNs
            rw [UnivAlgLctxWpFreshCore.lkBox_isTaggedScalar_f] at hpNs; cases hpNs
          · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
            rw [hpay] at hpay'; injection hpay' with _ hs' hd' hls' _
            subst hs'; subst hd'; subst hls'; exact ⟨hmd', hms', hpos', htop'⟩
          · cases hp'
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq
          exact hSt.2.2.2.1 q o a s d ls c hq hpay
      have hcs1 : ∀ q o, (H.insert pred eoP) q = some o → LkObjCsSzWf o := fun q o hq => by
        by_cases hqp : q = pred
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact hcsP
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hSt.2.2.2.2.2.1 q o hq
      have hsumP : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R pred) q) = rcAdd1 R_tot pred := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs, hacc⟩ := hSt.2.2.2.2.2.2.1
      have hRtot0 : R_tot pred = 0 := by
        by_cases hz : R_tot pred = 0
        · exact hz
        · exfalso
          rcases hSt.2.2.2.2.2.2.2 pred (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, ho⟩
          · exact hp0 h0
          · rw [hpNs] at hsc; cases hsc
          · rw [hHnone] at ho; cases ho
      have hrc1 : LkRcInv (H.insert pred eoP) (rcAdd1 R_tot pred) :=
        ⟨pred :: addrs, lkRcAcc_alloc_leaf hacc hSt.2.1 hp0 hpNs hHnone
          (by rw [hhdrP]; rfl) hRtot0 (by rw [hchP]; intro _ h; cases h)⟩
      have hRl1 : ∀ q, rcSupp (rcAdd1 R_tot pred) q → LkLiveObjAtH (H.insert pred eoP) q :=
        fun q hq => by
          by_cases hqp : q = pred
          · subst hqp; exact Or.inr (Or.inr ⟨eoP, by simp [LkHeapMap.insert]⟩)
          · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
            exact lkLiveObjAtH_mono_on hle1 trivial (hSt.2.2.2.2.2.2.2 q hq)
      exact ⟨hle1, hwf1, hnd1, htc1, hmpzW1, hmpz1, hcs1, hsumP.symm ▸ hrc1, hsumP.symm ▸ hRl1⟩
  obtain ⟨hle1, hSt1⟩ := hStep1
  have hcs1 := sfUnifiedCachesWf_mono_on hSt.2.1
    (fun q hq => hSt.2.2.2.2.2.2.2 q (by unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
    hle1.to_on hcs
  have hInv1 : SfStrictTcInvHAt cfg Ψ fvSt H1 (if pred = 0#64 then R else rcAdd1 R pred)
      Fr Δ lps k m1 :=
    sfCtxWf_repack_mono_cs hFr hdisj hle1 hSt.2.1 hSt1 hRpinEnv hcs1 hfl hcompat hndV hch hlp hrlp
      hng hp hM0 (by dsimp only [Frest] at hm1; fperm hm1)
  dsimp only; by_cases hp0 : pred = 0#64
  · rw [ite_eq_left hp0]; rw [ite_eq_left hp0] at hInv1
    exact sfStrict_setErr_ext_spec hInv1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl)
      fun H2 m2 he2 hm2 =>
        hQ 0#64 H2 m2 (hle1.trans he2.1).to_on (by rw [ite_eq_left rfl]; exact .of_strict hm2)
          fun h => absurd rfl h
  · rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hInv1 hSt1
    obtain ⟨hpredLive, _⟩ := hpred hp0
    obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ := lkTwoZoneExt_unpack_mh hm1
    refine ⟨regs1, live1, rm1, R1, hmU1, fun m1' _ hm1' => ?_,
      fun plit m2 ⟨regs2, cap2, hgeom2, hpl0, hplAl, hplNs, h16le, hcapAc2, hnone2, hm2⟩ => ?_⟩
    · have hm1'Inv : SfStrictTcInvHAt cfg Ψ fvSt H1 (rcAdd1 R pred) Fr Δ lps k m1' :=
        sfCtxWf_repack_mono_cs hFr hdisj hle1 hSt.2.1 hSt1 hRpinEnv hcs1 hfl hcompat hndV hch hlp
          hrlp hng hp hM0 (by have h := hKeep1 regs1 m1' (sameRegionsGeom_refl regs1) hm1'
                              dsimp only [Frest] at h; fperm h)
      refine sfStrict_dec_core_spec hm1'Inv fun _ H2 m2 hle12 hm2 => ?_
      have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
        hle1.to_on.trans (hle12.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc hle1.to_on
          fun _ hp => TwoZoneReach.root hp))
      exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm2
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 he23 hm3 =>
          hQ 0#64 H3 m3 (hle02.trans (he23.1.to_on.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn
            hfpRc hle02 fun _ hp => TwoZoneReach.root hp)))
            (by rw [ite_eq_left rfl]; exact .of_strict hm3) fun h => absurd rfl h
    · dsimp only; rw [ite_eq_right hpl0]
      let eoL : LkHeapObj := { hdr := lkMkCtorHdr 0 1 0, cap := cap2, pay := .ctor [pred] [] }
      have hcapLe2 : cap2 ≤ 2 ^ 64 := by rw [hcapAc2]; decide
      have hwfPL : eoL.pay.Wf eoL.hdr cap2 := by
        dsimp only [eoL, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
        exact ⟨by decide, by simp, by simp, h16le, hcapLe2⟩
      have hm2' : (MultiHeapInv cfg.base.rt regs2 (live1.insert plit cap2) ⋆
          lkRtMetaMem cfg.base.rt
            { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr plit eoL.hdr ⋆ eoL.pay.atPtr plit cap2 ⋆ R1) m2 := by
        dsimp only [eoL, LkObjPayload.atPtr, array64]; simp only [List.length_cons, List.length_nil]
        rw [show (8 + 1 * 8 + 0 : Nat) = 16 from rfl,
          show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bytes_nil, sep_emp, sep_emp]
        fperm hm2
      obtain ⟨hH1plNone, hm2Ext⟩ := hIns1 plit cap2 regs2 m2 eoL.hdr eoL.pay hgeom2 hpl0
        hplAl hplNs (by dsimp only [eoL, lkMkCtorHdr]; decide) hnone2 hwfPL rfl hm2'
      let H2 := H1.insert plit eoL
      have hpredLive1 : LkLiveObjAtH H1 pred := by
        rcases hpredLive with (⟨_, rfl⟩ | ⟨_, o, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp', _⟩
        · exact Or.inr (Or.inl (UnivAlgLctxWpFreshCore.lkBox_isTaggedScalar_f _))
        · exact Or.inr (Or.inr ⟨o, ho⟩)
        · cases hp'
      obtain ⟨hle12, hwf2, hnd2, htc2, hmpzW2, hmpzB2, hcs2⟩ :=
        sfcw_isNatSucc_steal_ctor (eo := eoL) hH1plNone hpl0 hplNs hSt1.1 hSt1.2.1 hSt1.2.2.1
          hSt1.2.2.2.1 hSt1.2.2.2.2.1 hSt1.2.2.2.2.2.1 hpredLive1 rfl
          (fun _ _ _ _ _ h => by cases h) (Or.inl (by dsimp only [eoL, lkMkCtorHdr]; rfl))
          (fun objs sc hpay => by
            cases hpay; dsimp only [eoL, lkMkCtorHdr]
            simp only [List.length_cons, List.length_nil]
            exact ⟨by decide, by rw [hcapAc2]; decide⟩)
      have hle02 : H ⊆_heap H2 := hle1.trans hle12
      have hsumPr :
          (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R pred) q) = rcAdd1 R_tot pred := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      have hsumPl :
          (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R plit) q) = rcAdd1 R_tot plit := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs1, hacc1⟩ := hSt1.2.2.2.2.2.2.1
      have hRtotLive1 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H1 q := fun q hq =>
        hSt1.2.2.2.2.2.2.2 q (hsumPr.symm ▸ rcSupp_sub_add1 R_tot pred q hq)
      have hprNePl : pred ≠ plit := lkLiveObjAt_ne_of_fresh hH1plNone hpl0 hplNs hpredLive1
      have hrc2 : LkRcInv H2 (rcAdd1 R_tot plit) :=
        ⟨plit :: addrs1, lkRcAcc_alloc_steal1 (hsumPr ▸ hacc1) hSt1.2.1 hRtotLive1 hpl0 hplNs
          hH1plNone rfl rfl hprNePl⟩
      have hRlive2 : ∀ q, rcSupp (rcAdd1 R_tot plit) q → LkLiveObjAtH H2 q := fun q hq => by
        by_cases hqp : q = plit
        · subst hqp; exact Or.inr (Or.inr ⟨eoL, by simp [H2, LkHeapMap.insert]⟩)
        · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
          exact lkLiveObjAtH_mono_on hle12 trivial (hRtotLive1 q hq)
      have hSt2 :
          LkAlgRcState cfg.base.M H2 (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R plit) q) :=
        ⟨hwf2, hnd2, htc2, hmpzW2, hmpzB2, hcs2, hsumPl.symm ▸ hrc2, hsumPl.symm ▸ hRlive2⟩
      have hcs2Wf := sfUnifiedCachesWf_mono_on hSt.2.1
        (fun q hq => hSt.2.2.2.2.2.2.2 q (by
          unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
        hle02.to_on hcs
      have hCtorL : LkTwoZoneCtor H2 LkPersistMap.empty plit 0 [pred] [] :=
        ⟨hpl0, hplNs, Or.inl ⟨eoL, by simp [H2, LkHeapMap.insert],
          by dsimp only [eoL, lkMkCtorHdr]; decide, by dsimp only [eoL, lkMkCtorHdr]; simp, rfl⟩⟩
      have hlit2 : LiveLitIn H2 plit (.natVal (n - 1)) :=
        ⟨pred, hCtorL, liveNatIn_mono hle12 hpredLive⟩
      have hLAt := lkTwoZoneExt_liveLit_to_hashAt hm2Ext htc2.1 hlit2
      obtain ⟨regs2', live2', rm2', R2', hmU2, _, hKeep2, hIns2⟩ := lkTwoZoneExt_unpack_mh hm2Ext
      refine ⟨(LkLiteral.natVal (n - 1)).hash, regs2', live2', rm2', R2', hLAt, hmU2,
        fun m2' _ hm2' => ?_,
        fun pe m3 ⟨regs3, cap3, hgeom3, hpe0, hpeAl, hpeNs, h24le, hcapAc3, hnone3, hm3⟩ => ?_⟩
      · have hm2'Inv : SfStrictTcInvHAt cfg Ψ fvSt H2 (rcAdd1 R plit) Fr Δ lps k m2' :=
          sfCtxWf_repack_mono_cs hFr hdisj hle02 hSt.2.1 hSt2 hRpinEnv hcs2Wf hfl hcompat hndV hch
            hlp hrlp hng hp hM0 (by have h := hKeep2 regs2' m2' (sameRegionsGeom_refl regs2') hm2'
                                    dsimp only [Frest] at h; fperm h)
        refine sfStrict_dec_core_spec hm2'Inv fun _ H3 m3 hle23 hm3 => ?_
        have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
          hle02.to_on.trans (hle23.anti (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc
            hle02.to_on fun _ hp => TwoZoneReach.root hp))
        exact sfStrict_setErr_ext_spec (Q := fun () m => Q (0#64, ()) m) hm3
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H4 m4 he34 hm4 =>
            hQ 0#64 H4 m4 (hle03.trans (he34.1.to_on.anti
              (UnivTcWhnfDeepWpBase.heapReach_of_heapLeOn hfpRc hle03
                fun _ hp => TwoZoneReach.root hp)))
              (by rw [ite_eq_left rfl]; exact .of_strict hm4) fun h => absurd rfl h
      · dsimp only; rw [ite_eq_right hpe0]
        let eoE : LkHeapObj :=
          { hdr := lkMkCtorHdr 9 1 8, cap := cap3
            pay := .ctor [plit] (scalarToBytes i64 (LkExpr.lit (.natVal (n - 1))).data) }
        have hcapLe3 : cap3 ≤ 2 ^ 64 := by rw [hcapAc3]; decide
        have hwfPE : eoE.pay.Wf eoE.hdr cap3 := by
          dsimp only [eoE, LkObjPayload.Wf, lkMkCtorHdr, lkMaxCtorTag, lkMaxCtorNumObjs]
          exact ⟨by decide, by simp, by simp,
            by simp only [List.length_cons, List.length_nil, scalarToBytes_length]; omega, hcapLe3⟩
        have hm3' : (MultiHeapInv cfg.base.rt regs3 (live2'.insert pe cap3) ⋆
            lkRtMetaMem cfg.base.rt
              { rm2' with liveObjs := (BitVec.ofNat 64 rm2'.liveObjs + 1#64).toNat } ⋆
            LeanObjHdr.bytesRep.atPtr pe eoE.hdr ⋆ eoE.pay.atPtr pe cap3 ⋆ R2') m3 := by
          dsimp only [eoE, LkObjPayload.atPtr]; rw [array64_cons, array64_nil, sep_emp]
          simp only [List.length_cons, List.length_nil, scalarToBytes_length]
          rw [← lkExprLitData_eq_data (.natVal (n - 1))]
          change (MultiHeapInv cfg.base.rt regs3 (live2'.insert pe cap3) ⋆
            lkRtMetaMem cfg.base.rt
              { rm2' with liveObjs := (BitVec.ofNat 64 rm2'.liveObjs + 1#64).toNat } ⋆
            LeanObjHdr.bytesRep.atPtr pe (lkMkCtorHdr 9 1 8) ⋆
            (cell64 (pe + 8#64) plit ⋆
             cell64 (pe + 16#64) (lkExprLitData (LkLiteral.natVal (n - 1)).hash) ⋆
             region (pe + 24#64) (cap3 - 24)) ⋆ R2') m3
          fperm hm3
        obtain ⟨hH2peNone, hm3Ext⟩ := hIns2 pe cap3 regs3 m3 eoE.hdr eoE.pay hgeom3 hpe0
          hpeAl hpeNs (by dsimp only [eoE, lkMkCtorHdr]; decide) hnone3 hwfPE rfl hm3'
        let H3 := H2.insert pe eoE
        have hplLive2 : LkLiveObjAtH H2 plit :=
          Or.inr (Or.inr ⟨eoL, by simp [H2, LkHeapMap.insert]⟩)
        obtain ⟨hle23, hwf3, hnd3, htc3, hmpzW3, hmpzB3, hcs3⟩ :=
          sfcw_isNatSucc_steal_ctor (eo := eoE) hH2peNone hpe0 hpeNs hwf2 hnd2 htc2 hmpzW2 hmpzB2
            hcs2 hplLive2 rfl (fun _ _ _ _ _ h => by cases h)
            (Or.inr (by dsimp only [eoE, lkMkCtorHdr]; rfl))
            (fun objs sc hpay => by
              cases hpay; dsimp only [eoE, lkMkCtorHdr]
              simp only [List.length_cons, List.length_nil, scalarToBytes_length]
              exact ⟨by decide, by rw [hcapAc3]; decide⟩)
        have hle03 : H ⊆_heap H3 := hle02.trans hle23
        have hsumPe : (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R pe) q) = rcAdd1 R_tot pe := by
          funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
        obtain ⟨addrs2, hacc2⟩ := hrc2
        have hRtotLive2 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H2 q := fun q hq =>
          hRlive2 q (rcSupp_sub_add1 R_tot plit q hq)
        have hplNePe : plit ≠ pe := lkLiveObjAt_ne_of_fresh hH2peNone hpe0 hpeNs hplLive2
        have hrc3 : LkRcInv H3 (rcAdd1 R_tot pe) :=
          ⟨pe :: addrs2, lkRcAcc_alloc_steal1 hacc2 hnd2 hRtotLive2 hpe0 hpeNs hH2peNone
            rfl rfl hplNePe⟩
        have hRlive3 : ∀ q, rcSupp (rcAdd1 R_tot pe) q → LkLiveObjAtH H3 q := fun q hq => by
          by_cases hqp : q = pe
          · subst hqp; exact Or.inr (Or.inr ⟨eoE, by simp [H3, LkHeapMap.insert]⟩)
          · unfold rcSupp rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq
            exact lkLiveObjAtH_mono_on hle23 trivial (hRtotLive2 q hq)
        have hSt3 :
            LkAlgRcState cfg.base.M H3 (fun q => R_loc q + rcFull cfg.R_env (rcAdd1 R pe) q) :=
          ⟨hwf3, hnd3, htc3, hmpzW3, hmpzB3, hcs3, hsumPe.symm ▸ hrc3, hsumPe.symm ▸ hRlive3⟩
        have hcs3Wf := sfUnifiedCachesWf_mono_on hSt.2.1
          (fun q hq => hSt.2.2.2.2.2.2.2 q (by
            unfold rcSupp at hq ⊢; dsimp only [R_loc] at hq ⊢; omega))
          hle03.to_on hcs
        have hm3Inv : SfStrictTcInvHAt cfg Ψ fvSt H3 (rcAdd1 R pe) Fr Δ lps k m3 :=
          sfCtxWf_repack_mono_cs hFr hdisj hle03 hSt.2.1 hSt3 hRpinEnv hcs3Wf hfl hcompat hndV hch
            hlp hrlp hng hp hM0 (by dsimp only [Frest] at hm3Ext; fperm hm3Ext)
        have hCtorE : LkTwoZoneCtor H3 LkPersistMap.empty pe 9 [plit]
            (scalarToBytes i64 (LkExpr.lit (.natVal (n - 1))).data) :=
          ⟨hpe0, hpeNs, Or.inl ⟨eoE, by simp [H3, LkHeapMap.insert],
            by dsimp only [eoE, lkMkCtorHdr]; decide, by dsimp only [eoE, lkMkCtorHdr]; simp, rfl⟩⟩
        have hpeLive : LiveExprIn H3 pe (.lit (.natVal (n - 1))) :=
          ⟨plit, hCtorE, liveLitIn_mono hle23 hlit2⟩
        refine hQ pe H3 m3 hle03.to_on (by rw [ite_eq_right hpe0]; exact .of_strict hm3Inv)
          fun _ => ⟨(fun _ hc => by cases hc), fun e' Aty ⟨eE', he', _, _, htr⟩ heT => ?_⟩
        have heq := liveExprIn_func hSt.1 he' heOrig; subst heq; cases htr
        have hHasNat := hMeta.nat_const_of_lit heT
        have hSuccTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
            (.forallE (.const vNameNat []) (.const vNameNat [])) :=
          hasTypeCastB_lift_closed0 hcl hcur (hMeta.nat_succ_ty hHasNat v) (by simp [VExpr.ClosedN])
        have hpT : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx
            (trNatLit (n - 1)) (.const vNameNat []) :=
          hasTypeCastB_lift_closed0 hcl hcur (hMeta.nat_lit_ty hHasNat (n - 1) v)
            (by simp [VExpr.ClosedN])
        have heqN : trNatLit n = .app vNatSucc (trNatLit (n - 1)) := by
          cases n with | zero => omega | succ k => rfl
        exact ⟨trNatLit (n - 1),
          ⟨.lit (.natVal (n - 1)), hpeLive, rfl, trExprCohSub_of_noProj trivial, .lit⟩, hpT,
          by dsimp only [trLit]; rw [heqN]; exact .appDF hSuccTy hpT, hSuccTy⟩

public section

/-! ## 2. Self-Closed `sfCtxWf_isNatSucc_sound` from `SfUnifiedCicMetaWf` (`0` unguarded `Γ`!) -/

/-- **Boundary 15/16 (`sfCtxWf_isNatSucc_sound`, SELF-CLOSED `SfStrictCtxWfInvHAt`!):**
Real compiled `lk_tc_is_nat_succ` directly in `sfFullCompiledTcEnv Ψ` from **`SfUnifiedCicMetaWf`**
using `hMeta.nat_succ_arg_ty_wf hm.2 heT` (**ZERO** unguarded `nat_succ_arg_ty` — works natively on
`budNat7` and `envW5` from `SfMetaIndWfMetaBundle`!). -/
theorem sfCtxWf_isNatSucc_sound {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV}
    {Ψ fvSt H R Fr Δ lps k e eE m} {Q : Post t1}
    (hMeta : SfUnifiedCicMetaWf InBound bud env oc lkenv)
    (hm : SfStrictCtxWfInvHAt cfg Ψ fvSt H R Fr Δ lps k m) (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfStrictCtxWfInvHAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r) Fr Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) → Q (r, ()) m') :
    sfFullCompiledTcEnv Ψ "lk_tc_is_nat_succ" t2 t1 (cfg.base.tc, e, ()) m Q
      (fun _ _ _ _ => False) := by
  have hinv := hm.1.to_liveHeapInv; have hwfH := hm.1.to_invH.to_heapWf
  have hcl := hMeta.castMeta.metaCast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    hMeta.castMeta.curIdx_lt
  have hHdr : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m := by
    rcases hm.1 with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hHdr
  apply sfAssemblyCore_lift_full (sfAssemblyCore_compiledCalleeEnv Ψ).hNatSuccRc
  refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, R0, hR0, ?_⟩
  refine liveExpr_objTag_ctor hinv he fun t _ _ _ h5 h9 => ?_; dsimp only
  by_cases ht9 : t = 9#32
  · rw [ite_eq_left ht9]; obtain ⟨l, rfl⟩ := h9 ht9; rcases he with ⟨lp, hc, hl⟩
    refine liveCtor_ctorGet hinv hc (i := 0) (v := lp) (by simp) (by decide) rfl ?_
    cases l with
    | strVal _ =>
      rcases hl with ⟨_, hlc, _⟩
      exact liveCtor_objTag hinv hlc (by decide) (by
        dsimp only; rw [ite_eq_right (by decide)]
        exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h)
    | natVal n =>
      rcases hl with ⟨np, hlc, hn⟩
      refine liveCtor_objTag hinv hlc (by decide) (by
        dsimp only; rw [ite_eq_left rfl]
        refine liveCtor_ctorGet hinv hlc (i := 0) (v := np) (by simp) (by decide) rfl ?_; dsimp only
        by_cases hv1 : np = 1#64
        · rw [ite_eq_left hv1]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
            fun h => absurd rfl h
        · rw [ite_eq_right hv1]
          have hnPos : 0 < n := Classical.byContradiction fun h0 => by
            have hn0 : n = 0 := by omega
            subst hn0
            rcases hn with (hsc | ⟨_, _, _, _, _, _, _, _, hgt, _⟩) | ⟨_, _, _, _, hp', _⟩
            · exact hv1 hsc.2
            · omega
            · cases hp'
          exact sfcw_isNatSucc_lit_step hMeta hm ⟨lp, hc, np, hlc, hn⟩ hn hnPos hQ)
  · rw [ite_eq_right ht9]
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]; obtain ⟨f, a, rfl⟩ := h5 ht5; rcases he with ⟨fp, ap, hc, hf, ha⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := fp) (by simp) (by decide) rfl ?_
      refine liveExpr_objTag_ctor hinv hf fun ft _ _ hf4 _ _ => ?_; dsimp only
      by_cases hft : ft = 4#32
      · rw [ite_eq_left hft]; obtain ⟨nm, us, rfl⟩ := hf4 hft
        rcases hf with ⟨nmp, usp, hfc, hnm, hus, hdb⟩
        refine liveCtor_ctorGet hinv hfc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
        refine lkAlg_liveName_isNatOp hinv hnm fun op _ h1 => ?_; dsimp only
        by_cases hop : op = 1#32
        · rw [ite_eq_left hop]; have hnmEq := h1 hop
          refine liveCtor_ctorGet hinv hfc (i := 1) (v := usp) (by simp) (by decide) rfl ?_
          dsimp only
          by_cases hsc : (usp &&& 1#64) ≠ 0#64
          · rw [ite_eq_left hsc]
            have husNil : us = [] := by
              cases us with
              | nil => rfl
              | cons _ _ =>
                rcases hus with ⟨_, _, huc, _, _⟩
                exact absurd (isTaggedScalar_false_and1 huc.2.1) hsc
            refine liveCtor_ctorGet hinv hc (i := 1) (v := ap) (by simp) (by decide) rfl ?_
            dsimp only
            have hapNe : ap ≠ 0#64 := (liveExpr_ptr_props ha).1
            refine sfStrict_lk_inc_spec hm.1 (liveExprIn_liveObjAtH ha) fun m1 hext1 hm1Inv => ?_
            refine hQ ap (H.incAtN ap 1) m1 hext1.1.to_on
              (by rw [ite_eq_right hapNe]; exact .of_strict hm1Inv)
              fun _ => ⟨(fun _ h => by cases h),
                fun e' Aty ⟨eE', he', hlcE, hcohE, htr⟩ heT => ?_⟩
            have heOrig : LiveExprIn H e (.app (.const nm us) a) :=
              ⟨fp, ap, hc, ⟨nmp, usp, hfc, hnm, hus, hdb⟩, ha⟩
            have heEq := liveExprIn_func hwfH he' heOrig; subst heEq; subst husNil; subst hnmEq
            cases htr with
            | app htrFn htrA =>
              cases htrFn with
              | const hls =>
                simp only [lkLevelsToVLevels, Option.some.injEq] at hls; subst hls
                have hHasNat := hMeta.nat_const_of_succ heT
                have hSuccTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
                    (.forallE (.const vNameNat []) (.const vNameNat [])) :=
                  hasTypeCastB_lift_closed0 hcl hcur (hMeta.nat_succ_ty hHasNat v)
                    (by simp [VExpr.ClosedN])
                have hATNat : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx _
                    (.const vNameNat []) := hMeta.nat_succ_arg_ty_wf hm.2 heT
                have hlcA : UnivTcFullCicBase.lkExprLC a := (lkExprLC_app_iff _ _).mp hlcE |>.2
                have hcohA : TrExprCohSub InBound bud env oc lkenv lps v Δ a := hcohE.2.2
                exact ⟨_, ⟨a, liveExprIn_mono hext1.1 ha, hlcA, hcohA, htrA⟩, hATNat,
                  .appDF hSuccTy hATNat, hSuccTy⟩
          · rw [ite_eq_right hsc]
            exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
              fun h => absurd rfl h
        · rw [ite_eq_right hop]
          exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
            fun h => absurd rfl h
      · rw [ite_eq_right hft]
        exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
          fun h => absurd rfl h
    · rw [ite_eq_right ht5]
      exact hQ 0#64 H m (LkHeapLeOn.refl _ H) (by rw [ite_eq_left rfl]; exact hm)
        fun h => absurd rfl h

end

/-! ## 3. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 sfCtxWf_headPin_of_headEq
#assert_std3 sfCtxWf_repack_mono_cs
#assert_std3 sfCtxWf_isNatSucc_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCtxWfStrictNat
