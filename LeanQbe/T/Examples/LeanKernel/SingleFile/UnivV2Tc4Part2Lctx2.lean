/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx1
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2a
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgExprWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpBase
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLctxWpFreshCore
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcMemSafeLowerPart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeCoreOps
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePin
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart2Fresh
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcZeroAlgBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 TC4 Entry Discharge Part 2 — Shard 15: Fresh-Decl LocalCtx Push & Restore on `v2TcSemInvB`
(`SingleFile/UnivV2Tc4Part2Lctx2`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new public/open `structure`/`inductive`/
`class`/`abbrev .*Hyp`**):

1. **`v2Sem_lctxMkCdeclFresh_ok`**: exact-RC + full 19-rule semantic `lk_lctx_mk_cdecl_fresh`
   directly on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`), advancing `fvSt → fvSt.insert fid
   (.cdecl tyE)`, `Δ → Δ.pushLam (some fid) ty'`, `LiveVLCtxChainWfCastB`, `SfCtxCompatCastB`,
   `v2LiveVLCtxMatchesStore`, `v2TcFVarStoreWf`, and `v2TcSemCachesValidB`!
2. **`v2Sem_lctxMkLdeclFresh_ok`**: exact-RC + full 19-rule semantic `lk_lctx_mk_ldecl_fresh`
   directly on `v2TcSemInvB` (`sfMpzBoundLeCompiledEnv Ψ`), advancing `fvSt → fvSt.insert fid
   (.ldecl tyE valE)` and `Δ → Δ.pushLet (some fid) ty' val'`!
3. **`v2Sem_lctxRestore_ok`**: pops `Δ` back to a saved prefix `Δ0` when restoring `(savedHead,
   savedNumIdx)` and calling `lk_dec(oldHead)`!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObjDec
open Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec
open TypeChecker.Spec TypeChecker.LocalCtxProofs TypeChecker.EngineProofs
open TypeChecker.EngineWpState TypeChecker.EngineWpState2
open Spec Spec.Model Spec.ModelCastBase Spec.TcEnvMetaCastCore
open UnivHeapDen hiding LkHeapDen
open UnivTcFullCicBase (lkExprLC TrExprCohSub lkExprNumObjFields)
open UnivTcCicEnvWpBase (SfFVarStore)
open UnivTcCicEnvWpInv (SfTcDyn)
open UnivTcCicEnvWpZoneEx (lkTwoZoneExt_to_liveHeapInv lkTwoZoneExt_unpack_mh lkDecExtCoreSpec)
open UnivTcCicUnifiedWpBase (rcUnit sfTcCachesMapRc LiveVLCtxChainWfCastB
  liveVLCtxChainWfCastB_mono_on SfCtxCompatCastB)
open UnivTcWhnfDeepWpBase (rcAdd1 rcFull rcSupp rc_le_add1 rcAdd1_self_pos heapReach_mono_root)
open UnivTcWhnfDeepWpInstBase (allocMapUnion)
open UnivTcDefEqDeltaWpBase (LkHeapExt LkLiveObjAtH liveExprIn_liveObjAtH)
open UnivTcTotalTermBase (MsStep msStep_refl msStep_trans msStep_of_heapExt RcReachMs
  liveExprIn_ne_zero diagRc SfMemSafeCachesWf sfMemSafeCachesWf_mono_on LiveLctxChainMemSafe
  LiveLctxEntryMemSafe liveLctxChainMemSafe_mono_on liveLctxEntryMemSafe_mono_on
  liveLctxChainMemSafe_mem_heap)
open UnivTcTotalTermEnv (msLocRc)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivAlgLctxWpBase (sfCtxCompatCastB_pushLam_fresh sfCtxCompatCastB_pushLet_fresh)
open UnivAlgLctxWpFreshCore (lkLctxMkCdeclFreshExtSpec lkLctxMkLdeclFreshExtSpec
  lkLctxMkCdeclExtSpec lkLctxMkLdeclExtSpec lkLdeclMkCdeclExtSpec lkLdeclMkLdeclExtSpec)
open UnivTcMemSafeLowerPart2Fresh (liveNameIn_hashAt_l lkBox_isTaggedScalar_l liveNatIn_box_l)
open UnivMpzBoundLeCoreOps (lkAlgLe_inc lkAlgLe_add_scalar lkAlgLe_insert_fresh_steal)
open UnivMpzBoundLePin (lkAlgLe_dec)
open UnivMpzBoundLePart2Fresh (lkAlgLe_dec_chain lkAlgLe_expr_mk_fvar)
open UnivTcZeroAlgBase (sfFullCompiledTcEnv_algLctx)
open UnivMpzBoundLeBase (lkHeapStrictSub_le lkHeapUnionReach lkHeapUnionReach_strictSub
  lkHeapUnionReach_ext msTcFixedMem LkHeapMpzBoundWfOnReach)
open UnivMpzBoundLeReach (lkHeapMaskTwoZone lkHeapExt_mask liveExprIn_mask_iff liveNameIn_mask_iff
  liveNatIn_mask_iff lkTwoZoneCtor_mask_iff lkHeapMpzBoundWfOnReach_of_subPay)
open UnivMpzBoundLeEnv (sfMpzBoundLeCompiledEnv sfMpzBoundLe_lift_full)
open UnivMetaIndPreserveCrWf (CtxWfCastB)
open UnivV2TcTriadCloseInv (v2TcLkEnvNonIndBound8)
open UnivV2Tc4DischargeInv (v2TcFVarStoreWf)
open UnivV2Tc4Part2Meta
open UnivV2Tc4Part2Lower1
open UnivV2Tc4Part2Lower3
open UnivV2Tc4Part2Lctx2a
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2Tc4Part2Lctx2 leaked arch imports: {arch.toList}"

/-! ## 0. Private Helpers: Store/Freshness, Cache/Chain Transfer, `ngenNext`, & `lctxPushNode` -/

private theorem l2x_zoneCore_update_ctor {rt : BitVec 64} {H2 : LkHeapMap}
    {A_union : AllocMap} {node : BitVec 64} {eoTmp eoFin : LkHeapObj}
    (w : LkZoneCoreData rt H2 [] LkHeapMap.empty 0 A_union 0)
    (hnodeMem : node ∈ w.addrs) (hH2node : H2 node = some eoTmp)
    (hn0 : node ≠ 0#64) (hns : isTaggedScalar node = false) (hal : node.toNat % 16 = 0)
    (heoFinRc : eoFin.hdr.rc ≠ 0#32) (heoFinWf : eoFin.pay.Wf eoFin.hdr eoFin.cap)
    (hCapEq : eoFin.cap = eoTmp.cap)
    (hNoMpzTmp : ∀ mpD lcap, eoTmp.pay.mpzBuf? = some (mpD, lcap) → False)
    (hNoMpzFin : ∀ mpD lcap, eoFin.pay.mpzBuf? = some (mpD, lcap) → False) :
    ∃ (w' : LkZoneCoreData rt (H2.insert node eoFin) [] LkHeapMap.empty 0 A_union 0),
      w'.regs = w.regs ∧ w'.live = w.live ∧ w'.rm = w.rm ∧ w'.addrs = w.addrs ∧
      w'.dsRest = w.dsRest ∧ w'.dsCapBytes = w.dsCapBytes ∧
      lkHeapObjsMem (H2.insert node eoFin) w.addrs =
        (eoFin.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node)) := by
  let H3 : LkHeapMap := H2.insert node eoFin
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
        exact ⟨hn0, hns, hal, heoFinRc, hCapEq ▸ hprev.2.2.2.2.1, heoFinWf,
          fun mpD lcap h => False.elim (hNoMpzFin mpD lcap h)⟩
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
       (∃ c, A_union p = some c) ∨
       ∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
         o.pay.mpzBuf? = some (p, lcap)) := fun p => by
    rw [w.liveDom p]
    have hmpzEq : (∃ q o lcap, (H2 q = some o ∨ LkHeapMap.empty q = some o) ∧
          o.pay.mpzBuf? = some (p, lcap)) ↔
        (∃ q o lcap, (H3 q = some o ∨ LkHeapMap.empty q = some o) ∧
          o.pay.mpzBuf? = some (p, lcap)) := by
      constructor <;> rintro ⟨q, o, lcap, hq | hq, hmp⟩
      · by_cases hqn : q = node
        · subst hqn; rw [hH2node] at hq; injection hq with hEq; subst hEq
          exact False.elim (hNoMpzTmp p lcap hmp)
        · exact ⟨q, o, lcap, Or.inl (by simp [H3, LkHeapMap.insert, hqn, hq]), hmp⟩
      · cases hq
      · by_cases hqn : q = node
        · subst hqn; simp only [H3, LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
          subst hq; exact False.elim (hNoMpzFin p lcap hmp)
        · simp only [H3, LkHeapMap.insert, hqn, ↓reduceIte] at hq
          exact ⟨q, o, lcap, Or.inl hq, hmp⟩
      · cases hq
    simp only [hmpzEq]
  exact ⟨{
      regs := w.regs, live := w.live, rm := w.rm, addrs := w.addrs,
      dsRest := w.dsRest, dsCapBytes := w.dsCapBytes, nd := w.nd, qnd := w.qnd,
      disjHQ := fun _ => Or.inr rfl, domH := hwDom', domQ := w.domQ,
      delLen := w.delLen, delLe := w.delLe, hMinCap := w.hMinCap,
      liveObjs := w.liveObjs, cap0 := w.cap0, capPos := w.capPos,
      extra := w.extra, objWf := hwObjWf', liveDom := hwLiveDom' },
    rfl, rfl, rfl, rfl, rfl, rfl, hObjsFin⟩

/-- Push a newly allocated local decl (`cdecl` or `ldecl`) onto `dyn.head` in `v2TcSemInvB`,
advancing `Δ`, `fvSt`, `LiveVLCtxChainWfCastB`, `SfCtxCompatCastB`, `v2LiveVLCtxMatchesStore`,
and `v2TcSemCachesValidB`! -/
private theorem l2x_lctxPushNode_step {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0
    fvSt dyn ngPfx ngIdx pfxNm H R A F Δ k decl fidp fid idxNum m} {Q : Post [i64]}
    (hm : L2xInvAtNg { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      ngPfx ngIdx pfxNm H (rcAdd1 R decl) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (hfid : LiveNameIn H fidp fid) (hent : LiveLctxEntryMemSafe H decl fid)
    (hPush : ∀ (H' : LkHeapMap) (node : BitVec 64),
      (H ⊆_heap H') →
      LkTwoZoneCtor H' LkPersistMap.empty node 0 [decl, dyn.head] (scalarToBytes i64 fid.hash) →
      v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt →
      ∃ (fvSt' : SfFVarStore) (Δ' : VLCtx),
        SfFVarStore.Le fvSt fvSt' ∧
        Δ'.entries.length = Δ.entries.length + 1 ∧
        v2TcFVarStoreWf pfx0 pfxNm ng0 ngIdx.toNat fvSt' ∧
        UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ'.entries ∧
        CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v Δ'.toVCtx ∧
        LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          cfg.lkenv lps v H' node Δ'.entries ∧
        SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
          cfg.lkenv lps v fvSt' Δ' ∧
        v2LiveVLCtxMatchesStore fvSt' H' node Δ'.entries.length ∧
        ∀ (H_post : LkHeapMap) (m_post : Mem 64),
          MsStep cfg.R_env (rcAdd1 R decl) H H_post →
          v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt'
            { dyn with head := node, numIdx := idxNum + 1#64 } H_post (rcAdd1 R decl) A F Δ' k
            m_post →
          Q (decl, ()) m_post)
    (hOom : ∀ m',
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H (rcAdd1 R decl) A F Δ k m' →
      lkDecExtCoreSpec (cfg.rt, decl, ()) m' (fun _ m'' => Q (0#64, ()) m'')
        (fun _ _ _ _ => False)) :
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
                      ∃ oldHd R0, (cell64 (cfg.tc + 8#64) oldHd ⋆ R0) m4 ∧
                        lkCtorSetSpec (node, 1#32, oldHd, ()) m4
                          (fun () m5 =>
                            lkCtorSetU64Spec (node, 16#32, h, ()) m5
                              (fun () m6 =>
                                ∃ oldH oldN oldP R1,
                                  (lkLocalCtxMem (cfg.tc + 8#64) oldH oldN oldP ⋆ R1) m6 ∧
                                  ∀ m7,
                                    (lkLocalCtxMem (cfg.tc + 8#64) node (idxNum + 1#64) oldP ⋆
                                      R1) m7 →
                                    Q (decl, ()) m7)
                              (fun _ _ _ _ => False))
                          (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
                (fun _ _ _ _ => False))
            (fun _ _ _ _ => False))
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, nodes, hH,
    _, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngIdx, hmem,
    hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  let A_base := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  let R_tot := fun p => (msLocRc dyn cs R_pin ngPfx p + R_ext p) +
    rcFull cfg.R_env (rcAdd1 R decl) p
  have hSt0 : LkAlgHeapInvLe cfg.M H_real R_tot :=
    v2AlgLe_of_parts hwf hnd hmd hmpz hmpzB hcsSz hrc hLive
  have hpayWf0 := v2Sem_twoZoneExt_payWf hmem
  have hfidR : LiveNameIn H_real fidp fid :=
    liveNameIn_mono (lkHeapStrictSub_le hSub) (liveNameIn_mask_iff.mp (hH ▸ hfid))
  have hentR : LiveLctxEntryMemSafe H_real decl fid :=
    liveLctxEntryMemSafe_mono_on (lkHeapStrictSub_le hSub).to_on (fun _ _ _ _ => trivial) trivial
      (by
        rcases hent with ⟨a, b, c, d, e, f, g, i, hc, h1, h2, h3, h4⟩ |
          ⟨a, b, c, d, e, f, g, i, j, hc, h1, h2, h3, h4, h5⟩
        · exact Or.inl ⟨a, b, c, d, e, f, g, i, lkTwoZoneCtor_mask_iff.mp (hH ▸ hc),
            liveNatIn_mask_iff.mp (hH ▸ h1), liveNameIn_mask_iff.mp (hH ▸ h2),
            liveNameIn_mask_iff.mp (hH ▸ h3), liveExprIn_mask_iff.mp (hH ▸ h4)⟩
        · exact Or.inr ⟨a, b, c, d, e, f, g, i, j, lkTwoZoneCtor_mask_iff.mp (hH ▸ hc),
            liveNatIn_mask_iff.mp (hH ▸ h1), liveNameIn_mask_iff.mp (hH ▸ h2),
            liveNameIn_mask_iff.mp (hH ▸ h3), liveExprIn_mask_iff.mp (hH ▸ h4),
            liveExprIn_mask_iff.mp (hH ▸ h5)⟩)
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hmem
  dsimp only [lkAllocCtorRegionSpec]; rw [ite_eq_right (by decide)]
  refine ⟨regs, live, rm, R0, hmU, fun node m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hn0, hal, hns, h32, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    exact hOom m1 ⟨H_sub, mF, mExt, mEnv, H_real, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
      nodes, hH, by ext k; simp, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
      hlen, hch, hlp, hng, hngIdx, hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1,
      hsem1, hsem2, hsem3, hsem4, hsem5, hsem6, hsem7, hsem8, hsem9⟩
  · rw [ite_eq_right hn0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h32' : 32 ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h32
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (2#32 : BitVec 32).toNat = 2 from rfl, show (8#32 : BitVec 32).toNat = 8 from rfl,
      List.replicate, array64_cons, array64_nil, sep_emp,
      show node + 8#64 + 8 = node + 16#64 by rw [BitVec.add_assoc]; rfl,
      show 8 + 2 * 8 = 24 from rfl] at hm1
    have hregSp : region (node + 24#64) (cap - 24) =
        (region (node + 24#64) 8 ⋆ region (node + 32#64) (cap - 32)) := by
      have hsp := region_split (a := node + 24#64) (n1 := 8) (n2 := cap - 32) (by omega)
      rw [show 8 + (cap - 32) = cap - 24 by omega,
        show node + 24#64 + BitVec.ofNat 64 8 = node + 32#64 by rw [BitVec.add_assoc]; rfl] at hsp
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
    obtain ⟨heoTmpWf, heoTmpCs, heoTmpRc, heoTmpTag, heoTmpOth⟩ := l2x_ctorObj_wf_cs 0
      [1#64, 1#64] (scalarToBytes i64 w2) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszLe hcapLt hcsCap
    have hmTmpPay : (MultiHeapInv cfg.rt regs' (live.insert node cap) ⋆
        lkRtMetaMem cfg.rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ eoTmp.pay.atPtr node cap ⋆ R0) m1 := by
      dsimp only [eoTmp]; rw [l2x_ctor_atPtr_2_u64,
        show [1#64, 1#64].length = 2 from rfl,
        show (scalarToBytes i64 w2).length = 8 by rw [scalarToBytes_length]; rfl]
      fperm hm1W
    obtain ⟨hfr, hm1Ext⟩ := hIns node cap regs' m1 eoTmp.hdr eoTmp.pay hgeom hn0 hal hns heoTmpRc
      hliveNone heoTmpWf rfl hmTmpPay
    let H1 : LkHeapMap := H_real.insert node eoTmp
    have hch1 : ∀ c ∈ [1#64, 1#64], LkLiveObjAtH H_real c := fun c hc => by
      simp at hc; rcases hc with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
    have hmd1 : ∀ e, LiveExprIn H1 node e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ cfg.M ∧
          UnivTcCicRuntimeWpBase.LkExprEmptyMData e :=
      l2x_mdAtP_of_noExpr (l2x_not_liveExpr_of_other (eo := eoTmp) (by simp [LkHeapMap.insert])
        fun e ht => by
          have ht' : (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 w2).length).tag.toNat =
              (Core.ProofsCoreAlgCommon.lkExprTag e).toNat := ht
          rw [heoTmpTag] at ht'
          change (lkMkCtorHdr 0 [1#64, 1#64].length (scalarToBytes i64 w2).length).other.toNat ≠
              lkExprNumObjFields e
          rw [heoTmpOth]
          cases e <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht' ⊢)
    have hSt0Sc : LkAlgHeapInvLe cfg.M H_real (UnivAlgExprWpBase.rcAddList R_tot [1#64, 1#64]) := by
      exact lkAlgLe_add_scalar (Or.inr (by decide)) (lkAlgLe_add_scalar (Or.inr (by decide)) hSt0)
    have hSt1 : LkAlgHeapInvLe cfg.M H1 (rcAdd1 R_tot node) :=
      (lkAlgLe_insert_fresh_steal (p := node) (eo := eoTmp) hSt0Sc hn0 hns hfr rfl rfl
        (fun _ _ _ _ _ h => by cases h) heoTmpCs hch1 hmd1).2
    have hle01 := lkHeapLe_of_alloc (obj := eoTmp) hfr
    have hinv1 := lkTwoZoneExt_to_liveHeapInv hm1Ext hSt1.2.2.2.2.2.1
    have hfid1 : LiveNameIn H1 fidp fid := liveNameIn_mono_on hle01 (fun _ _ _ _ => trivial)
      trivial hfidR
    have hHash1 := liveNameIn_hashAt_l hinv1 hfid1
    have hHashWrap : ∀ {K : Post [i64]}, K (fid.hash, ()) m1 →
        lkNameHashSpec (fidp, ()) m1 K (fun _ _ _ _ => False) := by
      intro K hK; dsimp only [lkNameHashSpec]
      change (if isTaggedScalar fidp = true then fid.hash = 1723#64
        else ∃ Rf, (cell64 (fidp + 24#64) fid.hash ⋆ Rf) m1) at hHash1
      by_cases hsc : isTaggedScalar fidp = true
      · rw [ite_eq_left hsc] at hHash1 ⊢; exact hHash1 ▸ hK
      · rw [ite_eq_right hsc] at hHash1 ⊢
        obtain ⟨Rf, hRf⟩ := hHash1; exact ⟨fid.hash, Rf, hRf, hK⟩
    refine hHashWrap ?_
    have hdeclLive1 : LkLiveObjAtH H1 decl := hSt1.2.2.2.2.2.2.2 decl (by
      unfold rcSupp rcAdd1; dsimp only [R_tot]; unfold rcFull rcAdd1; simp; omega)
    refine lkAlgLe_inc hSt1 hdeclLive1 hm1Ext fun m3 hle13 hSt3 hm3 => ?_
    let H2 : LkHeapMap := H1.incAtN decl 1
    have hdeclLive0 : LkLiveObjAtH H_real decl := hLive decl (by
      unfold rcSupp; unfold rcFull rcAdd1; simp; omega)
    have hndN : node ≠ decl := fun heq => by
      subst heq
      rcases hdeclLive0 with rfl | hscD | ⟨_, hod⟩
      · exact hn0 rfl
      · exact absurd hscD (by rw [hns]; decide)
      · rw [hfr] at hod; cases hod
    have hH2node : H2 node = some eoTmp := by
      dsimp only [H2, LkHeapMap.incAtN]; cases hdd : H1 decl with
      | none => simp [H1, LkHeapMap.insert] | some _ => simp [LkHeapMap.insert, hndN, H1]
    have hheadLive0 : LkLiveObjAtH H_real dyn.head := hLive dyn.head (by
      unfold rcSupp msLocRc rcUnit; simp; omega)
    rcases sep_pure_l.mp hm3 with ⟨_, hm3'⟩
    obtain ⟨w, hmW⟩ := lkZoneCore_unpack (by fperm hm3' :
      (LkZoneCoreInv cfg.rt H2 [] LkHeapMap.empty 0 (allocMapUnion A_base A) 0 ⋆
       (LkPersistMem LkPersistMap.empty ⋆
        (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF))) m3)
    have hnodeMem : node ∈ w.addrs := (w.domH node).mp ⟨eoTmp, hH2node⟩
    obtain ⟨hObjsSp⟩ : Nonempty (lkHeapObjsMem H2 w.addrs =
        (eoTmp.atPtr node ⋆ lkHeapObjsMem H2 (w.addrs.erase node))) :=
      ⟨lkHeapObjsMem_split_mem H2 w.nd hnodeMem hH2node⟩
    let RwBase : Mem 64 → Prop :=
      LeanObjHdr.bytesRep.atPtr node eoTmp.hdr ⋆ region (node + 32#64) (cap - 32) ⋆
      MultiHeapInv cfg.rt w.regs w.live ⋆ lkRtMetaMem cfg.rt w.rm ⋆
      lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
      lkHeapObjsMem H2 (w.addrs.erase node) ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
      LkPersistMem LkPersistMap.empty ⋆
      (msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)
    have hm3Node : (cell64 (node + 8#64) 1#64 ⋆ cell64 (node + 16#64) 1#64 ⋆
        cell64 (node + 24#64) w2 ⋆ RwBase) m3 := by
      dsimp only [LkZoneCoreData.mem] at hmW; rw [hObjsSp] at hmW
      dsimp only [LkHeapObj.atPtr, eoTmp] at hmW; rw [l2x_ctor_atPtr_2_u64] at hmW
      dsimp only [RwBase, eoTmp]; fperm hmW
    have hnO0 : node + 8#64 + ((0#32).setWidth 64 <<< 3) = node + 8#64 := by simp
    have hnO1 : node + 8#64 + ((1#32).setWidth 64 <<< 3) = node + 16#64 := by bv_omega
    have hnO2 : node + 8#64 + (16#32).setWidth 64 = node + 24#64 := by bv_omega
    refine ⟨1#64, cell64 (node + 16#64) 1#64 ⋆ cell64 (node + 24#64) w2 ⋆ RwBase,
      by rw [hnO0]; fperm hm3Node, fun m4 hm4 => ?_⟩
    rw [hnO0] at hm4
    obtain ⟨R4, hm4Ctx⟩ : ∃ R4, (cell64 (cfg.tc + 8#64) dyn.head ⋆ R4) m4 := by
      dsimp only [RwBase] at hm4; unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hm4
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
      Eq mEnv ⋆ Eq mExt ⋆ Eq mF
    have hm6Lctx : (lkLocalCtxMem (cfg.tc + 8#64) dyn.head dyn.numIdx cfg.pool ⋆ Rlctx) m6 := by
      dsimp only [RwBase, Rlctx] at hm6 ⊢; unfold msTcFixedMem lkTypeCheckerMem at hm6; fperm hm6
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
    obtain ⟨heoFinWf, heoFinCs, heoFinRc, heoFinTag, heoFinOth⟩ := l2x_ctorObj_wf_cs 0
      [decl, dyn.head] (scalarToBytes i64 fid.hash) cap (by decide) (by simp [lkMaxCtorNumObjs])
      (by rw [scalarToBytes_length, show i64.bytes = 8 from rfl]; decide) hszFin hcapLt hcsCapFin
    have hH3eq : H3 = (H_real.incAtN decl 1).insert node eoFin := by
      funext q; dsimp only [H3, H2, H1, LkHeapMap.incAtN]
      by_cases hqn : q = node
      · subst hqn; simp [LkHeapMap.insert]
      · cases hdd : H_real decl with
        | none =>
          have h1d : (H_real.insert node eoTmp) decl = none := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; simp [LkHeapMap.insert, hqn]
        | some od =>
          have h1d : (H_real.insert node eoTmp) decl = some od := by
            simp [LkHeapMap.insert, Ne.symm hndN, hdd]
          rw [h1d]; by_cases hqd : q = decl
          · subst hqd; simp [LkHeapMap.insert, hqn]
          · simp [LkHeapMap.insert, hqn, hqd]
    have hfrInc : (H_real.incAtN decl 1) node = none := by
      dsimp only [LkHeapMap.incAtN]; cases hdd : H_real decl with
      | none => exact hfr | some _ => simp [LkHeapMap.insert, hndN, hfr]
    have hleInc := lkHeapLe_of_incAtN H_real decl 1
    have hle03 : H_real ⊆_heap H3 := hH3eq.symm ▸ hleInc.trans (lkHeapLe_of_alloc hfrInc)
    let dyn' : SfTcDyn := { dyn with head := node, numIdx := idxNum + 1#64 }
    obtain ⟨w', hwRegs, hwLive, hwRm, hwAddrs, hwDsR, hwDsC, hObjsFin⟩ :=
      l2x_zoneCore_update_ctor w hnodeMem hH2node hn0 hns hal heoFinRc heoFinWf rfl
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
    have hhdrEq : eoTmp.hdr = eoFin.hdr := by
      dsimp only [eoTmp, eoFin]
      rw [show [1#64, 1#64].length = 2 from rfl, show [decl, dyn.head].length = 2 from rfl,
        scalarToBytes_length, scalarToBytes_length]
    have hm7TZ : (LkTwoZoneExtInv cfg.rt H3 LkPersistMap.empty (allocMapUnion A_base A) ⋆
        (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆ Eq mF)) m7 :=
      sep_pure_l.mpr ⟨fun _ => Or.inr rfl, by
        have hnode : (LkZoneCoreData.mem w' ⋆ (LkPersistMem LkPersistMap.empty ⋆
            (msTcFixedMem cfg dyn' ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt ⋆
              Eq mF))) m7 := by
          dsimp only [LkZoneCoreData.mem]; rw [hwRegs, hwLive, hwRm, hwAddrs, hwDsR, hwDsC,
            hObjsFin]
          dsimp only [LkHeapObj.atPtr, eoFin]; rw [l2x_ctor_atPtr_2_u64]
          dsimp only [Rlctx] at hm7; rw [hhdrEq] at hm7; dsimp only [eoFin] at hm7
          unfold msTcFixedMem lkTypeCheckerMem; dsimp only [dyn']; fperm hm7
        have hcore := lkZoneCore_pack w' hnode; fperm hcore⟩
    let R_noHd := fun p => (sfTcCachesMapRc cs p + R_pin p + rcUnit ngPfx p + diagRc dyn p +
      R_ext p) + rcFull cfg.R_env (rcAdd1 R decl) p
    have hStInc : LkAlgHeapInvLe cfg.M (H_real.incAtN decl 1)
        (UnivAlgExprWpBase.rcAddList R_noHd [decl, dyn.head]) := by
      have hEq : UnivAlgExprWpBase.rcAddList R_noHd [decl, dyn.head] = rcAdd1 R_tot decl := by
        funext p; dsimp only [R_noHd, R_tot]
        by_cases h1 : p = decl <;> by_cases h2 : p = dyn.head <;>
          simp [UnivAlgExprWpBase.rcAddList, rcAdd1, msLocRc, rcUnit, h1, h2] <;> omega
      rw [hEq]; exact l2x_algLe_inc_raw hSt0 hdeclLive0
    have hchFin : ∀ c ∈ [decl, dyn.head], LkLiveObjAtH (H_real.incAtN decl 1) c := fun c hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
      have hup : ∀ q, LkLiveObjAtH H_real q → LkLiveObjAtH (H_real.incAtN decl 1) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hleInc q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      rcases hc with hEq | hEq
      · rw [hEq]; exact hup decl hdeclLive0
      · rw [hEq]; exact hup dyn.head hheadLive0
    have hmd3 : ∀ e, LiveExprIn ((H_real.incAtN decl 1).insert node eoFin) node e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ cfg.M ∧
          UnivTcCicRuntimeWpBase.LkExprEmptyMData e :=
      l2x_mdAtP_of_noExpr (l2x_not_liveExpr_of_other (eo := eoFin) (by simp [LkHeapMap.insert])
        fun e ht => by
          have ht' : (lkMkCtorHdr 0 [decl, dyn.head].length
              (scalarToBytes i64 fid.hash).length).tag.toNat =
              (Core.ProofsCoreAlgCommon.lkExprTag e).toNat := ht
          rw [heoFinTag] at ht'
          change (lkMkCtorHdr 0 [decl, dyn.head].length
              (scalarToBytes i64 fid.hash).length).other.toNat ≠ lkExprNumObjFields e
          rw [heoFinOth]
          cases e <;> simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht' ⊢)
    have hSt3' : LkAlgHeapInvLe cfg.M ((H_real.incAtN decl 1).insert node eoFin)
        (rcAdd1 R_noHd node) :=
      (lkAlgLe_insert_fresh_steal (p := node) (eo := eoFin) hStInc hn0 hns hfrInc rfl rfl
        (fun _ _ _ _ _ h => by cases h) heoFinCs hchFin hmd3).2
    let R_tot3 := fun p => (msLocRc dyn' cs R_pin ngPfx p + R_ext p) +
      rcFull cfg.R_env (rcAdd1 R decl) p
    have hEqR3 : rcAdd1 R_noHd node = R_tot3 := by
      funext p; dsimp only [R_noHd, R_tot3]
      by_cases h1 : p = node <;> simp [rcAdd1, msLocRc, dyn', diagRc, rcUnit, h1] <;> omega
    have hStFin : LkAlgHeapInvLe cfg.M H3 R_tot3 := hH3eq.symm ▸ (hEqR3 ▸ hSt3')
    have hdeclSubLive : LkLiveObjAtH H_sub decl := by
      rcases hdeclLive0 with h0 | hsc | ⟨o, ho⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl hsc)
      · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 decl o (TwoZoneReach.root (by
          unfold rcSupp; dsimp only [R_tot]; unfold rcFull rcAdd1; simp; omega)) ho⟩)
    have hBInc : LkHeapMpzBoundWfOnReach (H_real.incAtN decl 1) (rcSupp (rcAdd1 R_tot decl)) :=
      v2Sem_mpzOnReach_incAtN hSub hwf hpayWf0 hmpzB hdeclSubLive
    have hB3 : LkHeapMpzBoundWfOnReach H3 (rcSupp R_tot3) := by
      rw [hH3eq]
      refine l2x_mpzOnReach_insert_nonMpz hBInc hfrInc hn0 hns hStInc.2.1
        (fun q hq => hStInc.2.2.2.2.2.2.2 q (by
          unfold rcSupp at hq ⊢
          have hEq : UnivAlgExprWpBase.rcAddList R_noHd [decl, dyn.head] = rcAdd1 R_tot decl := by
            funext p; dsimp only [R_noHd, R_tot]
            by_cases h1 : p = decl <;> by_cases h2 : p = dyn.head <;>
              simp [UnivAlgExprWpBase.rcAddList, rcAdd1, msLocRc, rcUnit, h1, h2] <;> omega
          rw [hEq]; exact hq))
        (fun _ _ _ _ _ h => by cases h)
        (fun c hc => by
          simp only [LkObjPayload.children] at hc
          rcases List.mem_cons.mp hc with rfl | hc1
          · exact TwoZoneReach.root (rcAdd1_self_pos _ c)
          · rcases List.mem_singleton.mp hc1 with rfl
            exact TwoZoneReach.root (by
              unfold rcSupp rcAdd1; dsimp only [R_tot]; unfold msLocRc rcUnit; simp; omega))
        (fun q hq => by
          by_cases hqn : q = node
          · exact Or.inl hqn
          · right; rw [← hEqR3] at hq
            unfold rcSupp rcAdd1 at hq ⊢; simp only [hqn, ↓reduceIte] at hq
            dsimp only [R_noHd, R_tot] at hq ⊢; unfold msLocRc; omega)
    let H3_sub := lkHeapUnionReach H_sub H3 (rcSupp R_tot3)
    have hSub3 := lkHeapUnionReach_strictSub hSub hnd hStFin.1 hle03 hB3
    have hExt3Sub : LkHeapExt H_sub H3_sub :=
      lkHeapUnionReach_ext hSub ⟨hle03, fun p o0 o n hp0 hp hrc => by
        rw [hH3eq] at hp
        have hpn : p ≠ node := fun h => by subst h; rw [hfr] at hp0; cases hp0
        simp only [LkHeapMap.insert, hpn, ↓reduceIte] at hp
        exact (UnivTcDefEqDeltaWpRc.lkHeapExt_of_incAtN H_real decl).2 p o0 o n hp0 hp hrc⟩
    have hLeM : H ⊆_heap lkHeapMaskTwoZone H3_sub := by
      rw [hH]; exact (lkHeapExt_mask hExt3Sub).1
    have hNodeCtor : LkTwoZoneCtor (lkHeapMaskTwoZone H3_sub) LkPersistMap.empty node 0
        [decl, dyn.head] (scalarToBytes i64 fid.hash) := by
      apply lkTwoZoneCtor_mask_iff.mpr
      refine ⟨hn0, hns, Or.inl ⟨eoFin, hSub3.2.2.2 node eoFin
        (TwoZoneReach.root (by
          dsimp only [R_tot3]; simp only [rcSupp, msLocRc, dyn', rcUnit, ↓reduceIte]; omega))
        (by simp [H3, LkHeapMap.insert]), heoFinTag, heoFinOth, rfl⟩⟩
    obtain ⟨fvSt', Δ', hFvLe, hLenΔ', hsem2', hsem3', hsem4', hsem5', hsem6', hsem9', hDone⟩ :=
      hPush (lkHeapMaskTwoZone H3_sub) node hLeM hNodeCtor hsem2
    have hnotMem : node ∉ nodes := fun hm0 => by
      obtain ⟨o, ho⟩ := liveLctxChainMemSafe_mem_heap hch node hm0
      rw [hfr] at ho; cases ho
    have hch3 : LiveLctxChainMemSafe H3 (node :: nodes) node :=
      LiveLctxChainMemSafe.cons hnotMem
        ⟨hn0, hns, Or.inl ⟨eoFin, by simp [H3, LkHeapMap.insert], heoFinTag, heoFinOth, rfl⟩⟩
        (liveLctxEntryMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hentR)
        (liveLctxChainMemSafe_mono_on hle03.to_on (fun _ _ _ _ => trivial) trivial hch)
    have hng3 : LiveNameIn H3 ngPfx pfxNm := liveNameIn_mono hle03 hng
    have hLiveEnv : ∀ q, rcSupp cfg.R_env q → LkLiveObjAtH H_real q := fun q hq =>
      hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hcs3 : SfMemSafeCachesWf H3 R_pin cs :=
      sfMemSafeCachesWf_mono_on hnd (fun q hq => hLive q (by
        simp only [rcSupp, msLocRc] at hq ⊢; omega)) hle03.to_on hcsWf
    have hlp3 : dyn.lpP = 0#64 ∨ (∃ lps', LiveLpsIn H3 dyn.lpP lps' ∧
        (dyn.lpP = 1#64 ∨ HeapReach H3 (rcSupp cfg.R_env) dyn.lpP)) :=
      hlp.imp id fun ⟨lps', hlps', h1r⟩ =>
        ⟨lps', liveLpsIn_mono hle03 hlps', h1r.imp id (l2x_heapReach_of_le hle03)⟩
    have hLpM3 : dyn.lpP = 0#64 ∨ LiveLpsIn (lkHeapMaskTwoZone H3_sub) dyn.lpP lps :=
      hsem7.imp id (liveLpsIn_mono (hH ▸ hLeM))
    have hCs3 : v2TcSemCachesValidB bud env cfg.lkenv lps v pfx0 pfxNm ng0 ngIdx.toNat fvSt'
        (lkHeapMaskTwoZone H3_sub) cs :=
      l2x_caches_step hSub hSub3 hStFin.1 hle03.to_on hcsWf
        (fun q hq => by simp only [rcSupp, msLocRc]; omega)
        (fun q hq => by dsimp only [R_tot3]; simp only [rcSupp, msLocRc]; omega)
        (fun _ h => h) hFvLe hsem8
    have hdLive : ∀ p, (p = dyn.d1 ∨ p = dyn.d2 ∨ p = dyn.dn) → LkLiveObjAtH H3 p := fun p hp => by
      by_cases h0 : p = 0#64
      · exact Or.inl h0
      · exact hStFin.2.2.2.2.2.2.2 p (by
          unfold rcSupp; dsimp only [R_tot3]; unfold msLocRc dyn' diagRc
            UnivTcTotalTermBase.rcUnitOpt rcUnit
          rcases hp with rfl | rfl | rfl <;> simp [h0] <;> omega)
    exact hDone (lkHeapMaskTwoZone H3_sub) m7 (msStep_of_heapExt (hH ▸ lkHeapExt_mask hExt3Sub))
      ⟨H3_sub, mF, mExt, mEnv, H3, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, node :: nodes,
       rfl, by ext k; simp, hmF, hAF, hFr, extMono hle03.to_on hmExt,
       UnivMpzBoundLeBase.sfEnvCovPinned_mono_on hnd hLiveEnv hle03.to_on hmEnv, hRaw, hSub3,
       hdisjRE, hdisjRC, hdisjEC, hdisjBA,
       hStFin.1, hStFin.2.1, hStFin.2.2.1, hStFin.2.2.2.1, hStFin.2.2.2.2.1,
       hStFin.2.2.2.2.2.1, hStFin.2.2.2.2.2.2.1, hStFin.2.2.2.2.2.2.2,
       hcs3, hfl, herr0,
       hdLive _ (Or.inl rfl), hdLive _ (Or.inr (Or.inl rfl)), hdLive _ (Or.inr (Or.inr rfl)),
       by simp [List.length_cons, hlen, hLenΔ'], hch3, hlp3, hng3, hngIdx, hm7TZ,
       hsem1, hsem2', hsem3', hsem4', hsem5', hsem6', hLpM3, hCs3, hsem9'⟩
private theorem l2x_rcAddList_mem_pos (R : BitVec 64 → Nat) :
    ∀ {xs : List (BitVec 64)} {c : BitVec 64}, c ∈ xs →
      rcSupp (UnivAlgExprWpBase.rcAddList R xs) c
  | [], _, h => nomatch h
  | x :: xs, c, h => by
    rcases List.mem_cons.mp h with rfl | htl
    · simp only [rcSupp, UnivAlgExprWpBase.rcAddList, rcAdd1, ↓reduceIte]; omega
    · have ih := l2x_rcAddList_mem_pos R htl
      simp only [rcSupp, UnivAlgExprWpBase.rcAddList, rcAdd1] at ih ⊢; omega

private theorem l2x_ctor_atPtr_4_u8 (p a b c d : BitVec 64) (u : BitVec 8) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b, c, d] [u.toNat.toUInt8]) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ (cell64 (p + 24#64) c ⋆
        (cell64 (p + 32#64) d ⋆ emp)))) ⋆
        cell (t := i8) (p + 40#64) u ⋆ region (p + 41#64) (cap - 41)) := by
  have hi8 : bytes (p + 40#64) [u.toNat.toUInt8] = cell (t := i8) (p + 40#64) u := by
    have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
    rw [← hall u]; rfl
  simp only [LkObjPayload.atPtr, array64_cons, array64_nil, List.length_cons, List.length_nil]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + 4 * 8) = p + 40#64 from rfl,
    show p + BitVec.ofNat 64 (8 + 4 * 8 + 1) = p + 41#64 from rfl, hi8]

private theorem l2x_ctor_atPtr_5_0 (p a b c d e : BitVec 64) (cap : Nat) :
    LkObjPayload.atPtr p cap (.ctor [a, b, c, d, e] []) =
      ((cell64 (p + 8#64) a ⋆ (cell64 (p + 16#64) b ⋆ (cell64 (p + 24#64) c ⋆
        (cell64 (p + 32#64) d ⋆ (cell64 (p + 40#64) e ⋆ emp))))) ⋆
        emp ⋆ region (p + 48#64) (cap - 48)) := by
  simp only [LkObjPayload.atPtr, array64_cons, array64_nil, List.length_cons, List.length_nil,
    bytes_nil]
  rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
    show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
    show p + 32#64 + 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + 5 * 8 + 0) = p + 48#64 from rfl]

private theorem l2x_ldecl_mk_cdecl_exact {M : Nat} {rt idxNum fidp unp typ : BitVec 64}
    {bi : BitVec 32} {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (UnivAlgExprWpBase.rcAddList R [lkBox idxNum, fidp, unp, typ]))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (UnivAlgExprWpBase.rcAddList R [lkBox idxNum, fidp, unp,
      typ])))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧ ∃ biVal : LkBinderInfo,
        LkTwoZoneCtor H' LkPersistMap.empty r 0 [lkBox idxNum, fidp, unp, typ]
          [biVal.toU8.toNat.toUInt8]) → Q (r, ()) m') :
    lkLdeclMkCdeclExtSpec (rt, lkBox idxNum, fidp, unp, typ, bi, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkLdeclMkCdeclExtSpec, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hp0, hal, hns, h48, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec_chain hFr [lkBox idxNum, fidp, unp, typ] hSt hB hm1'
      fun H' m' hle hSt' hB' hm' => hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt')
        (by rw [ite_eq_left rfl]; exact hB') hm' (fun h => absurd rfl h)
  · rw [ite_eq_right hp0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have h48' : 48 ≤ cap := by simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    simp only [show (0#32 : BitVec 32).toNat = 0 from rfl,
      show (4#32 : BitVec 32).toNat = 4 from rfl,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + 4 * 8) = p + 40#64 from rfl,
      show cap - (8 + 4 * 8) = cap - 40 from rfl] at hm1
    have hregSp : region (p + 40#64) (cap - 40) =
        (region (p + 40#64) 1 ⋆ region (p + 41#64) (cap - 41)) := by
      have hsp := region_split (a := p + 40#64) (n1 := 1) (n2 := cap - 41) (by omega)
      rw [show 1 + (cap - 41) = cap - 40 by omega,
        show p + 40#64 + BitVec.ofNat 64 1 = p + 41#64 by rw [BitVec.add_assoc]; rfl] at hsp
      exact hsp
    rw [hregSp] at hm1
    let Rbase : Mem 64 → Prop :=
      MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 4 1) ⋆ region (p + 41#64) (cap - 41) ⋆ R0
    have hm1B : (region (p + 40#64) 1 ⋆ (cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) 1#64 ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase)) m1 := by
      dsimp only [Rbase]; fperm hm1
    obtain ⟨mB, mRest, huB, hdB, ⟨bs1, hbs1Len, rfl⟩, hmRest⟩ := sep_iff.mp hm1B
    rcases bs1 with _ | ⟨b0, _ | _⟩ <;> simp at hbs1Len
    let b0v : BitVec 8 := BitVec.ofNat 8 b0.toNat
    have hc1 : cell (t := i8) (p + 40#64) b0v ([b0].At (p + 40#64)) := by
      have hall : ∀ b : BitVec 8, scalarToBytes i8 b = [b.toNat.toUInt8] := by decide
      have hsc : scalarToBytes i8 b0v = [b0] := by
        rw [hall b0v]; congr 1
        dsimp only [b0v]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt b0.toNat_lt]; simp
      change (scalarToBytes i8 b0v).At (p + 40#64) = [b0].At (p + 40#64); rw [hsc]
    have hm1' : (cell (t := i8) (p + 40#64) b0v ⋆ (cell64 (p + 8#64) 1#64 ⋆
        cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ Rbase)) m1 := sep_iff.mpr ⟨_, mRest, huB, hdB, hc1, hmRest⟩
    have ho0 : p + 8#64 + ((0#32).setWidth 64 <<< 3) = p + 8#64 := by simp
    have ho1 : p + 8#64 + ((1#32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ho2 : p + 8#64 + ((2#32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ho3 : p + 8#64 + ((3#32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ho4 : p + 8#64 + (32#32).setWidth 64 = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell (t := i8) (p + 40#64) b0v ⋆ cell64 (p + 16#64) 1#64 ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho0]; fperm hm1', fun m2 hm2 => ?_⟩
    rw [ho0] at hm2
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell (t := i8) (p + 40#64) b0v ⋆
        cell64 (p + 24#64) 1#64 ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho1]; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ho1] at hm3
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell (t := i8) (p + 40#64) b0v ⋆ cell64 (p + 32#64) 1#64 ⋆ Rbase,
      by rw [ho2]; fperm hm3, fun m4 hm4 => ?_⟩
    rw [ho2] at hm4
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell (t := i8) (p + 40#64) b0v ⋆ Rbase,
      by rw [ho3]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [ho3] at hm5
    refine ⟨b0v, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 32#64) typ ⋆ Rbase,
      by rw [ho4]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [ho4] at hm6
    let bi8 : BitVec 8 := (bi &&& 3#32).setWidth 8
    let biVal : LkBinderInfo := match (bi &&& 3#32).toNat with
      | 0 => .default | 1 => .implicit | 2 => .strictImplicit | _ => .instImplicit
    have hbiEq : biVal.toU8 = bi8 := by
      have hlt4 : (bi &&& 3#32).toNat < 4 := by
        rw [BitVec.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
      have h8 : bi8.toNat = (bi &&& 3#32).toNat := by
        dsimp only [bi8]; rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
      apply BitVec.eq_of_toNat_eq; rw [h8]; dsimp only [biVal]
      match h : (bi &&& 3#32).toNat with
      | 0 | 1 | 2 | 3 => rfl
      | n + 4 => omega
    let eo : LkHeapObj :=
      LkHeapObj.mk (lkMkCtorHdr 0 [lkBox idxNum, fidp, unp, typ].length [bi8.toNat.toUInt8].length)
        cap (.ctor [lkBox idxNum, fidp, unp, typ] [bi8.toNat.toUInt8])
    have hszLe : lkCtorAlignedSize [lkBox idxNum, fidp, unp, typ].length
        [bi8.toNat.toUInt8].length ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ := l2x_ctorObj_wf_cs 0
      [lkBox idxNum, fidp, unp, typ] [bi8.toNat.toUInt8] cap (by decide)
      (by simp [lkMaxCtorNumObjs]) (by simp) hszLe hcapLt
      (by change lkCtorAlignedSize 4 1 < 65536; decide)
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m6 := by
      dsimp only [eo]; rw [l2x_ctor_atPtr_4_u8]; dsimp only [Rbase, bi8] at hm6 ⊢; fperm hm6
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m6 eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hchLive : ∀ c ∈ [lkBox idxNum, fidp, unp, typ], LkLiveObjAtH H c := fun c hc =>
      hSt.2.2.2.2.2.2.2 c (l2x_rcAddList_mem_pos R hc)
    have hmd' : ∀ e, LiveExprIn (H.insert p eo) p e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ M ∧
          UnivTcCicRuntimeWpBase.LkExprEmptyMData e :=
      l2x_mdAtP_of_noExpr (l2x_not_liveExpr_of_other (eo := eo) (by simp [LkHeapMap.insert])
        fun e ht => by
          have ht' : (lkMkCtorHdr 0 [lkBox idxNum, fidp, unp, typ].length
              [bi8.toNat.toUInt8].length).tag.toNat =
              (Core.ProofsCoreAlgCommon.lkExprTag e).toNat := ht
          rw [heoTag] at ht'
          change (lkMkCtorHdr 0 [lkBox idxNum, fidp, unp, typ].length
              [bi8.toNat.toUInt8].length).other.toNat ≠ lkExprNumObjFields e
          rw [heoOth]; cases e <;>
            simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht' ⊢)
    have hSt' : LkAlgHeapInvLe M (H.insert p eo) (rcAdd1 R p) :=
      (lkAlgLe_insert_fresh_steal (p := p) (eo := eo) hSt hp0 hns hfr rfl rfl
        (fun _ _ _ _ _ h => by cases h) heoCs hchLive hmd').2
    have hB' : LkHeapMpzBoundWfOnReach (H.insert p eo) (rcSupp (rcAdd1 R p)) :=
      l2x_mpzOnReach_insert_nonMpz hB hfr hp0 hns hSt.2.1 hSt.2.2.2.2.2.2.2
        (fun _ _ _ _ _ h => by cases h)
        (fun c hc => TwoZoneReach.root (l2x_rcAddList_mem_pos R hc))
        (fun q hq => by
          by_cases hqp : q = p
          · exact Or.inl hqp
          · right; unfold rcSupp rcAdd1 at hq; simp only [hqp, ↓reduceIte] at hq
            simp only [rcSupp, UnivAlgExprWpBase.rcAddList, rcAdd1]; omega)
    have hle := lkHeapLe_of_alloc (obj := eo) hfr
    exact hQ p (H.insert p eo) m6 hle.to_on (by rw [ite_eq_right hp0]; exact hSt')
      (by rw [ite_eq_right hp0]; exact hB') hmExt
      fun _ => ⟨hle, biVal, hp0, hns,
        Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, by rw [hbiEq]⟩⟩

private theorem l2x_ldecl_mk_ldecl_exact {M : Nat} {rt idxNum fidp unp typ valp : BitVec 64}
    {H : LkHeapMap} {R : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hFr : LkExtFramed ext F)
    (hSt : LkAlgHeapInvLe M H (UnivAlgExprWpBase.rcAddList R [lkBox idxNum, fidp, unp, typ, valp]))
    (hB : LkHeapMpzBoundWfOnReach H (rcSupp (UnivAlgExprWpBase.rcAddList R [lkBox idxNum, fidp, unp,
      typ, valp])))
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (if r = 0#64 then R else rcAdd1 R r) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (if r = 0#64 then R else rcAdd1 R r)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        LkTwoZoneCtor H' LkPersistMap.empty r 1 [lkBox idxNum, fidp, unp, typ, valp] []) →
      Q (r, ()) m') :
    lkLdeclMkLdeclExtSpec (rt, lkBox idxNum, fidp, unp, typ, valp, ()) m Q
      (fun _ _ _ _ => False) := by
  dsimp only [lkLdeclMkLdeclExtSpec, lkAllocCtorRegionSpec]
  rw [ite_eq_right (by decide)]
  obtain ⟨regs, live, rm, R0, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
  refine ⟨regs, live, rm, R0, hmU, fun p m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ | ⟨regs', cap, hgeom, hp0, hal, hns, h48, hcapEq, _, _, _,
      hliveNone, hm1⟩
  · rw [ite_eq_left rfl]
    have hm1' := hKeep regs m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ hm1
    exact lkAlgLe_dec_chain hFr [lkBox idxNum, fidp, unp, typ, valp] hSt hB hm1'
      fun H' m' hle hSt' hB' hm' => hQ 0#64 H' m' hle (by rw [ite_eq_left rfl]; exact hSt')
        (by rw [ite_eq_left rfl]; exact hB') hm' (fun h => absurd rfl h)
  · rw [ite_eq_right hp0]
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    simp only [show (1#32 : BitVec 32).toNat = 1 from rfl,
      show (5#32 : BitVec 32).toNat = 5 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl,
      List.replicate, array64_cons, array64_nil] at hm1
    rw [show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8 = p + 40#64 by rw [BitVec.add_assoc]; rfl,
      show p + BitVec.ofNat 64 (8 + 5 * 8) = p + 48#64 from rfl,
      show cap - (8 + 5 * 8) = cap - 48 from rfl] at hm1
    let Rbase : Mem 64 → Prop :=
      MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 5 0) ⋆ region (p + 48#64) (cap - 48) ⋆ R0
    have ho0 : p + 8#64 + ((0#32).setWidth 64 <<< 3) = p + 8#64 := by simp
    have ho1 : p + 8#64 + ((1#32).setWidth 64 <<< 3) = p + 16#64 := by rw [BitVec.add_assoc]; rfl
    have ho2 : p + 8#64 + ((2#32).setWidth 64 <<< 3) = p + 24#64 := by rw [BitVec.add_assoc]; rfl
    have ho3 : p + 8#64 + ((3#32).setWidth 64 <<< 3) = p + 32#64 := by rw [BitVec.add_assoc]; rfl
    have ho4 : p + 8#64 + ((4#32).setWidth 64 <<< 3) = p + 40#64 := by rw [BitVec.add_assoc]; rfl
    refine ⟨1#64, cell64 (p + 16#64) 1#64 ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho0]; dsimp only [Rbase]; fperm hm1, fun m2 hm2 => ?_⟩
    rw [ho0] at hm2
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 24#64) 1#64 ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho1]; fperm hm2, fun m3 hm3 => ?_⟩
    rw [ho1] at hm3
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 32#64) 1#64 ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho2]; fperm hm3, fun m4 hm4 => ?_⟩
    rw [ho2] at hm4
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 40#64) 1#64 ⋆ Rbase,
      by rw [ho3]; fperm hm4, fun m5 hm5 => ?_⟩
    rw [ho3] at hm5
    refine ⟨1#64, cell64 (p + 8#64) (lkBox idxNum) ⋆ cell64 (p + 16#64) fidp ⋆
        cell64 (p + 24#64) unp ⋆ cell64 (p + 32#64) typ ⋆ Rbase,
      by rw [ho4]; fperm hm5, fun m6 hm6 => ?_⟩
    rw [ho4] at hm6
    let eo : LkHeapObj :=
      LkHeapObj.mk
        (lkMkCtorHdr 1 [lkBox idxNum, fidp, unp, typ, valp].length ([] : List UInt8).length)
        cap (.ctor [lkBox idxNum, fidp, unp, typ, valp] [])
    have hszLe : lkCtorAlignedSize [lkBox idxNum, fidp, unp, typ, valp].length 0 ≤ cap := by
      simpa [lkCtorAlignedSize, lkCtorRawSize, lkAlign8] using h48
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ := l2x_ctorObj_wf_cs 1
      [lkBox idxNum, fidp, unp, typ, valp] [] cap (by decide)
      (by simp [lkMaxCtorNumObjs]) (by decide) hszLe hcapLt
      (by change lkCtorAlignedSize 5 0 < 65536; decide)
    have hmPay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0) m6 := by
      dsimp only [eo]; rw [l2x_ctor_atPtr_5_0]; dsimp only [Rbase] at hm6; fperm hm6
    obtain ⟨hfr, hmExt⟩ := hIns p cap regs' m6 eo.hdr eo.pay hgeom hp0 hal hns heoRc
      hliveNone heoWf rfl hmPay
    have hchLive : ∀ c ∈ [lkBox idxNum, fidp, unp, typ, valp], LkLiveObjAtH H c := fun c hc =>
      hSt.2.2.2.2.2.2.2 c (l2x_rcAddList_mem_pos R hc)
    have hmd' : ∀ e, LiveExprIn (H.insert p eo) p e →
        TypeChecker.EngineWpFullCic.lkMDataDepth e ≤ M ∧
          UnivTcCicRuntimeWpBase.LkExprEmptyMData e :=
      l2x_mdAtP_of_noExpr (l2x_not_liveExpr_of_other (eo := eo) (by simp [LkHeapMap.insert])
        fun e ht => by
          have ht' : (lkMkCtorHdr 1 [lkBox idxNum, fidp, unp, typ, valp].length
              ([] : List UInt8).length).tag.toNat =
              (Core.ProofsCoreAlgCommon.lkExprTag e).toNat := ht
          rw [heoTag] at ht'
          change (lkMkCtorHdr 1 [lkBox idxNum, fidp, unp, typ, valp].length
              ([] : List UInt8).length).other.toNat ≠ lkExprNumObjFields e
          rw [heoOth]; cases e <;>
            simp [Core.ProofsCoreAlgCommon.lkExprTag, lkExprNumObjFields] at ht' ⊢)
    have hSt' : LkAlgHeapInvLe M (H.insert p eo) (rcAdd1 R p) :=
      (lkAlgLe_insert_fresh_steal (p := p) (eo := eo) hSt hp0 hns hfr rfl rfl
        (fun _ _ _ _ _ h => by cases h) heoCs hchLive hmd').2
    have hB' : LkHeapMpzBoundWfOnReach (H.insert p eo) (rcSupp (rcAdd1 R p)) :=
      l2x_mpzOnReach_insert_nonMpz hB hfr hp0 hns hSt.2.1 hSt.2.2.2.2.2.2.2
        (fun _ _ _ _ _ h => by cases h)
        (fun c hc => TwoZoneReach.root (l2x_rcAddList_mem_pos R hc))
        (fun q hq => by
          by_cases hqp : q = p
          · exact Or.inl hqp
          · right; unfold rcSupp rcAdd1 at hq; simp only [hqp, ↓reduceIte] at hq
            simp only [rcSupp, UnivAlgExprWpBase.rcAddList, rcAdd1]; omega)
    have hle := lkHeapLe_of_alloc (obj := eo) hfr
    exact hQ p (H.insert p eo) m6 hle.to_on (by rw [ite_eq_right hp0]; exact hSt')
      (by rw [ite_eq_right hp0]; exact hB') hmExt
      fun _ => ⟨hle, hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩

private theorem l2x_dec_spec {ro : RoState} {cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    H R A F Δ k x m} {Q : Post [i32]}
    (hm : v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
      H (rcAdd1 R x) A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      v2TcSemInvB { ro with mem := ∅ } cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
        H' R A F Δ k m' → Q (r, ()) m') :
    lkDecExtCoreSpec (cfg.rt, x, ()) m Q (fun _ _ _ _ => False) := by
  refine v2Sem_algLe_consume (R_out := R) (rc_le_add1 R x) hm
    (fun hle h => extMono hle h) (fun h => extFramed h)
    fun H_sub H_real _ R_loc _ _ hSub hFr hRc0 hmTZ hRep => ?_
  have hpayWf := v2Sem_twoZoneExt_payWf hmTZ
  have hB0 : LkHeapMpzBoundWfOnReach H_real
      (rcSupp (rcAdd1 (fun q => R_loc q + rcFull cfg.R_env R q) x)) :=
    ⟨hRc0.2.2.2.2.1, fun p o a s d ls c hr hp hpay =>
      hSub.2.1 p o a s d ls c (hSub.2.2.2 p o (by
        rw [l2x_rcAdd1_eq R_loc cfg.R_env R x]; exact hr) hp) hpay⟩
  refine lkAlgLe_dec hFr (l2x_rcAdd1_eq R_loc cfg.R_env R x ▸ hRc0) hmTZ
    fun r H_real' m' hle hsub hRc' hm' => ?_
  have hB' : LkHeapMpzBoundWfOnReach H_real' (rcSupp (fun q => R_loc q + rcFull cfg.R_env R q)) :=
    lkHeapMpzBoundWfOnReach_of_subPay hRc0.1 hpayWf hB0 hRc'.2.2.2.2.1 hsub fun q hq => by
      unfold rcSupp at hq ⊢; unfold rcAdd1; omega
  obtain ⟨H_sub', hst', _, hRep'⟩ := hRep 0#64 H_real' m' hle
    (by rw [ite_eq_left rfl]; exact hRc') (by rw [ite_eq_left rfl]; exact hB') hm'
  exact hQ r (lkHeapMaskTwoZone H_sub') m' hst' (by
    have h1 := hRep' (by ext k; simp); rw [ite_eq_left rfl] at h1; exact h1)

private theorem l2x_live_full {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m}
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m) :
    ∀ q, rcSupp (rcFull cfg.R_env R) q → LkLiveObjAtH H q := fun q hq => by
  rcases hm with ⟨H_sub, _, _, _, H_real, cs, R_pin, R_ext, _, ngPfx, _, _, _, hH, _, _, _, _,
    _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  have hqR := hLive q (by unfold rcSupp at hq ⊢; dsimp only; omega)
  rw [hH]; apply UnivMpzBoundLeReach.lkLiveObjAtH_mask_iff.mpr
  rcases hqR with rfl | hsc | ⟨o, ho⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl hsc)
  · exact Or.inr (Or.inr ⟨o, hSub.2.2.2 q o (TwoZoneReach.root (by
      unfold rcSupp at hq ⊢; dsimp only; omega)) ho⟩)

public section

/-- Under `v2TcLkEnvNonIndBound8 lkenv`, `TrExprS` is 100% deterministic (`0` `.proj`!) so
`TrExprCohSub` holds UNCONDITIONALLY for EVERY `Δ` and EVERY `e : LkExpr`! -/
theorem v2Tc4_trExprCohSub_of_nonInd {bud : VBudget} {env : Spec.VEnv} {lkenv : LkEnv}
    {lps : List LkName} {v : Nat → Nat} (hLkNi : v2TcLkEnvNonIndBound8 lkenv) :
    ∀ (Δ : VLCtx) (e : LkExpr),
      TrExprCohSub (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lkenv lps v Δ e := by
  have hDet : ∀ {Δ : VLCtx} {e : LkExpr} {e1 e2 : VExpr},
      TrExprS env lkenv lps Δ e e1 → TrExprS env lkenv lps Δ e e2 → e1 = e2 := by
    intro Δ e e1 e2 h1; induction h1 generalizing e2 with
    | bvar hl1 => intro h2; cases h2 with | bvar hl2 => rw [hl1] at hl2; exact Option.some.inj hl2
    | fvar hl1 => intro h2; cases h2 with | fvar hl2 => rw [hl1] at hl2; exact Option.some.inj hl2
    | sort hl1 =>
      intro h2; cases h2 with | sort hl2 =>
        rw [hl1] at hl2; exact congrArg VExpr.sort (Option.some.inj hl2)
    | const hl1 =>
      intro h2; cases h2 with | const hl2 =>
        rw [hl1] at hl2; exact congrArg (VExpr.const _) (Option.some.inj hl2)
    | app _ _ ihf iha => intro h2; cases h2 with | app hf2 ha2 => rw [ihf hf2, iha ha2]
    | lam _ _ iht ihb =>
      intro h2; cases h2 with | lam ht2 hb2 =>
        have ht := iht ht2; subst ht; rw [ihb hb2]
    | forallE _ _ iht ihb =>
      intro h2; cases h2 with | forallE ht2 hb2 =>
        have ht := iht ht2; subst ht; rw [ihb hb2]
    | letE _ _ _ _ _ iht ihv ihb =>
      intro h2; cases h2 with | letE ht2 hv2 _ _ hb2 =>
        have ht := iht ht2; have hv := ihv hv2; subst ht; subst hv; exact ihb hb2
    | lit => intro h2; cases h2; rfl
    | mdata _ ih => intro h2; cases h2 with | mdata h2' => exact ih h2'
    | proj _ _ hPr =>
      intro _; obtain ⟨_, _, _, _, _, _, _, _, _, hInd, _⟩ := hPr
      exact False.elim (hLkNi _ _ hInd)
  intro Δ e; induction e generalizing Δ with
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lit _ =>
    exact ⟨fun _ _ h1 h2 => hDet h1 h2 ▸ .same, trivial⟩
  | app f a ihf iha =>
    exact ⟨fun _ _ h1 h2 => hDet h1 h2 ▸ .same, ihf Δ, iha Δ⟩
  | lam _ t _ _ iht _ | forallE _ t _ _ iht _ =>
    exact ⟨fun _ _ h1 h2 => hDet h1 h2 ▸ .same, iht Δ⟩
  | letE _ t val _ _ iht ihv _ =>
    exact ⟨fun _ _ h1 h2 => hDet h1 h2 ▸ .same, iht Δ, ihv Δ⟩
  | mdata _ ch ih | proj _ _ ch ih =>
    exact ⟨fun _ _ h1 h2 => hDet h1 h2 ▸ .same, ih Δ⟩

/-- Exact-RC + full 19-rule semantic `lk_lctx_mk_cdecl_fresh` directly on `v2TcSemInvB`! -/
theorem v2Sem_lctxMkCdeclFresh_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k unP un tyP tyE ty' u bi m} {Q : Post [i64]}
    (hcl : env.Closed) (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hun : LiveNameIn H unP un) (hRun : RcReachMs cfg.R_env R H unP)
    (hty : LiveExprIn H tyP tyE) (hRty : RcReachMs cfg.R_env R H tyP)
    (hlc : lkExprLC tyE) (htyTr : TrExprS env cfg.lkenv lps Δ tyE ty')
    (hBu : u.eval v ≤ 8)
    (htySort : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx ty' (.sort u))
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m')) ∨
       (∃ fid dyn', r ≠ 0#64 ∧ fvSt fid = none ∧ (∀ d, (some fid, d) ∉ Δ.entries) ∧
         LiveExprIn H' r (.fvar fid) ∧
         dyn'.er = dyn.er ∧ dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧
         dyn'.maxRecD = dyn.maxRecD ∧ dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
         (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0
             (fun id => if id = fid then some (.cdecl tyE) else fvSt id) dyn'
             H' (rcAdd1 R r) A F (Δ.pushLam (some fid) ty') k m'))) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_mk_cdecl_fresh" [i64, i64, i64, i64, i64, i32] [i64]
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, unP, tyP, bi, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algLctx Ψ).1
  dsimp only [lkLctxMkCdeclFreshExtSpec]
  by_cases hng0 : cfg.st + 24#64 = 0#64
  · rw [ite_eq_left (Or.inr hng0)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (Or.inl ⟨rfl, fun _ => hm⟩)
  · rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hng0)]
    have hmNR := v2Sem_drop_ro hm
    have hnd0 := v2Sem_to_noDangling hmNR; have hL0 := l2x_live_full hmNR
    have hun0 : unP ≠ 0#64 := l2x_liveNameIn_ne_zero hun
    have hty0 : tyP ≠ 0#64 := liveExprIn_ne_zero hty
    refine l2x_ngenNext_spec hmNR (fun hle h => extMono hle h) (fun h => extFramed h)
      fun fidp H1 m1 hst01 hres1 => ?_
    rcases hres1 with ⟨rfl, hm1⟩ | ⟨fid, ngPfx1, ngIdx1, pfxNm1, hf0, hfid, hfvNone, hNotΔ,
        hNotFresh0, hFresh1, hm1Ng⟩
    · rw [ite_eq_left rfl]
      exact hQ 0#64 H1 m1 hst01 (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm1 hD⟩)
    · rw [ite_eq_right hf0]
      have hfidLive : LkLiveObjAtH H1 fidp :=
        l2x_live_full (l2x_atNg_to_inv hm1Ng) fidp (by unfold rcSupp rcFull rcAdd1; simp; omega)
      refine l2x_inc_ng hm1Ng (fun hle h => extMono hle h) hfidLive
        fun H2 m2 hext12 hm2Ng => ?_
      have hst02 := msStep_trans hnd0 hL0 hst01 (msStep_of_heapExt hext12)
      have hfid2 : LiveNameIn H2 fidp fid := liveNameIn_mono hext12.1 hfid
      refine l2x_consume_ng (R_out := rcAdd1 R fidp) (fun p => rc_le_add1 _ fidp p) hm2Ng
        (fun hle h => extMono hle h) (fun h => extFramed h)
        fun H2_sub H2_real ext2 R_loc2 F_rest2 hH2 hSub2 hFr2 hSt2 hB2 hm2TZ hRep2 => ?_
      have hfid2R := liveNameIn_mono (lkHeapStrictSub_le hSub2)
        (liveNameIn_mask_iff.mp (hH2 ▸ hfid2))
      refine lkAlgLe_expr_mk_fvar hFr2 (l2x_rcAdd1_eq R_loc2 cfg.R_env (rcAdd1 R fidp) fidp ▸ hSt2)
        (l2x_rcAdd1_eq R_loc2 cfg.R_env (rcAdd1 R fidp) fidp ▸ hB2)
        hfid2R hm2TZ fun fv H3_real m3 hle23 hSt3 hB3 hm3 hfv3 => ?_
      obtain ⟨H3_sub, hst23, hSub3, hm3Ng⟩ := hRep2 fv H3_real m3 hle23 hSt3 hB3 hm3
      have hst03 := msStep_trans hnd0 hL0 hst02 (hst23.anti (heapReach_mono_root
        (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
      by_cases hfv0 : fv = 0#64
      · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hm3Ng
        refine l2x_dec_spec (l2x_atNg_to_inv hm3Ng) (fun hle h => extMono hle h)
          (fun h => extFramed h) fun _ H4 m4 hst34 hm4 =>
            hQ 0#64 H4 m4 (msStep_trans hnd0 hL0 hst03 hst34)
              (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm4 hD⟩)
      · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hm3Ng
        obtain ⟨_, hFv3R⟩ := hfv3 hfv0
        have hFv3 : LiveExprIn (lkHeapMaskTwoZone H3_sub) fv (.fvar fid) :=
          liveExprIn_mask_iff.mpr (liveExprIn_mono_on
            (fun p o hr hp => ⟨o, hSub3.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach H3_real _)
            (TwoZoneReach.root (by
              rw [ite_eq_right hfv0]; unfold rcSupp rcAdd1; simp)) hFv3R)
        dsimp only [lkLctxMkCdeclExtSpec]
        rw [ite_eq_right (fun h => h.elim cfg.tc8Ne (fun h => h.elim hf0 (fun h =>
          h.elim hun0 hty0)))]
        have hIdxM : ∃ R0, (cell64 (cfg.tc + 8#64 + 8#64) dyn.numIdx ⋆ R0) m3 := by
          rcases hm3Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem3, _⟩
          unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem3; exact ⟨_, by fperm hmem3⟩
        obtain ⟨R0, hIdx3⟩ := hIdxM
        refine ⟨dyn.numIdx, R0, hIdx3, ?_⟩
        by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult dyn.numIdx = true
        · rw [ite_eq_left hovf]
          refine l2x_dec_spec (l2x_atNg_to_inv hm3Ng) (fun hle h => extMono hle h)
            (fun h => extFramed h) fun _ H4 m4 hst34 hm4 =>
            l2x_dec_spec hm4 (fun hle h => extMono hle h) (fun h => extFramed h)
              fun _ H5 m5 hst45 hm5 => by
                have hst04 := msStep_trans hnd0 hL0 hst03 (hst34.anti (heapReach_mono_root
                  (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
                exact hQ 0#64 H5 m5 (msStep_trans hnd0 hL0 hst04 hst45)
                  (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm5 hD⟩)
        · rw [ite_eq_right hovf]
          have hidxLt : dyn.numIdx.toNat < 2 ^ 63 := by
            have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
            change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < dyn.numIdx.toNat) at h
            have h1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
            omega
          have hcl0 := heapClosed_reach H (rcSupp (rcFull cfg.R_env R))
          have hun3 : LiveNameIn (lkHeapMaskTwoZone H3_sub) unP un :=
            liveNameIn_mono_on hst03 hcl0 hRun hun
          have hty3 : LiveExprIn (lkHeapMaskTwoZone H3_sub) tyP tyE :=
            liveExprIn_mono_on hst03 hcl0 hRty hty
          have hfid3 : LiveNameIn (lkHeapMaskTwoZone H3_sub) fidp fid :=
            liveNameIn_mono_on hst23 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hfid2
          have hfid3L : LkLiveObjAtH (lkHeapMaskTwoZone H3_sub) fidp :=
            l2x_live_full (l2x_atNg_to_inv hm3Ng) fidp (by unfold rcSupp rcFull rcAdd1; simp; omega)
          refine l2x_inc_ng hm3Ng (fun hle h => extMono hle h) hfid3L
            fun H4 m4 hext34 hm4Ng => ?_
          have hun4 := liveNameIn_mono hext34.1 hun3
          refine l2x_inc_ng hm4Ng (fun hle h => extMono hle h) (l2x_liveNameIn_liveObjAt hun4)
            fun H5 m5 hext45 hm5Ng => ?_
          have hext35 := LkHeapExt.trans hext34 hext45
          have hty5 := liveExprIn_mono hext35.1 hty3
          refine l2x_inc_ng hm5Ng (fun hle h => extMono hle h) (liveExprIn_liveObjAtH hty5)
            fun H6 m6 hext56 hm6Ng => ?_
          have hext36 := LkHeapExt.trans hext35 hext56
          have hst06 := msStep_trans hnd0 hL0 hst03 (msStep_of_heapExt hext36)
          have hfid6 := liveNameIn_mono hext36.1 hfid3
          have hun6 := liveNameIn_mono hext36.1 hun3
          have hty6 := liveExprIn_mono hext36.1 hty3
          have hFv6 := liveExprIn_mono hext36.1 hFv3
          let R_base := rcAdd1 (rcAdd1 R fidp) fv
          refine l2x_consume_ng (R_out := R_base) (fun p => by unfold R_base rcAdd1; omega)
            hm6Ng (fun hle h => extMono hle h) (fun h => extFramed h)
            fun H6_sub H6_real ext6 R_loc6 F_rest6 hH6 hSub6 hFr6 hSt6 hB6 hm6TZ hRep6 => ?_
          have hEq6 : UnivAlgExprWpBase.rcAddList
              (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
              [lkBox dyn.numIdx, fidp, unP, tyP] =
              rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env
                (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) p) (lkBox dyn.numIdx) := by
            funext p; simp only [UnivAlgExprWpBase.rcAddList, rcAdd1, rcFull]; omega
          have hSt6List := hEq6 ▸ lkAlgLe_add_scalar (Or.inr (lkBox_isTaggedScalar_l dyn.numIdx))
            hSt6
          have hB6List : LkHeapMpzBoundWfOnReach H6_real
              (rcSupp (UnivAlgExprWpBase.rcAddList
                (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
                [lkBox dyn.numIdx, fidp, unP, tyP])) := by
            refine ⟨hB6.1, fun p o a s d ls c hr hp hpay => hB6.2 p o a s d ls c ?_ hp hpay⟩
            have hSc : isTaggedScalar (lkBox dyn.numIdx) = true := lkBox_isTaggedScalar_l dyn.numIdx
            have hBack : ∀ q, HeapReach H6_real
                (rcSupp (UnivAlgExprWpBase.rcAddList
                  (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
                  [lkBox dyn.numIdx, fidp, unP, tyP])) q →
                q = lkBox dyn.numIdx ∨ HeapReach H6_real
                  (rcSupp (fun p => R_loc6 p + rcFull cfg.R_env
                    (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) p)) q := by
              intro q hq; induction hq with
              | @root p0 hrt =>
                rw [hEq6] at hrt; by_cases hqb : p0 = lkBox dyn.numIdx
                · exact Or.inl hqb
                · right; exact TwoZoneReach.root (by
                    unfold rcSupp rcAdd1 at hrt; simp only [hqb, ↓reduceIte] at hrt; exact hrt)
              | step _ hedge ih =>
                rcases ih with rfl | hprev
                · rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
                    (rw [hSc] at hns; cases hns)
                · exact Or.inr (TwoZoneReach.step hprev hedge)
            exact (hBack p hr).resolve_left fun hEq => by
              subst hEq; have := (hSt6.1 _ _ hp).2; rw [hSc] at this; cases this
          refine l2x_ldecl_mk_cdecl_exact hFr6 hSt6List hB6List hm6TZ
            fun decl H7_real m7 hle67 hSt7 hB7 hm7 hdecl7 => ?_
          obtain ⟨H7_sub, hst67, hSub7, hm7Ng⟩ := hRep6 decl H7_real m7 hle67 hSt7 hB7 hm7
          have hst07 := msStep_trans hnd0 hL0 hst06 (hst67.anti (heapReach_mono_root
            (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
          by_cases hd0 : decl = 0#64
          · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm7Ng
            refine l2x_dec_spec (l2x_atNg_to_inv hm7Ng) (fun hle h => extMono hle h)
              (fun h => extFramed h) fun _ H8 m8 hst78 hm8 =>
              l2x_dec_spec hm8 (fun hle h => extMono hle h)
                (fun h => extFramed h) fun _ H9 m9 hst89 hm9 => by
                  have hst08 := msStep_trans hnd0 hL0 hst07 (hst78.anti (heapReach_mono_root
                    (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
                  exact hQ 0#64 H9 m9 (msStep_trans hnd0 hL0 hst08 hst89)
                    (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm9 hD⟩)
          · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm7Ng
            obtain ⟨_, biVal, hcDeclR⟩ := hdecl7 hd0
            have hSub7R := hSub7; rw [ite_eq_right hd0] at hSub7R
            have hDeclReach7 : HeapReach H7_real
                (rcSupp (rcAdd1 (fun q => R_loc6 q + rcFull cfg.R_env R_base q) decl)) decl :=
              TwoZoneReach.root (rcAdd1_self_pos _ decl)
            have hLeTo7 : LkHeapLeOn
                (HeapReach H7_real (rcSupp (rcAdd1 (fun q => R_loc6 q + rcFull cfg.R_env R_base q)
                  decl))) H7_real H7_sub :=
              fun p o hr hp => ⟨o, hSub7R.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
            have hcDecl7 : LkTwoZoneCtor (lkHeapMaskTwoZone H7_sub) LkPersistMap.empty decl 0
                [lkBox dyn.numIdx, fidp, unP, tyP] [biVal.toU8.toNat.toUInt8] :=
              lkTwoZoneCtor_mask_iff.mpr
                (lkTwoZoneCtor_monoOn hLeTo7.to_lkHeapMonoOn hDeclReach7 hcDeclR)
            have hfid7 : LiveNameIn (lkHeapMaskTwoZone H7_sub) fidp fid :=
              liveNameIn_mono_on hst67 (heapClosed_reach H6 _)
                (TwoZoneReach.root (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hfid6
            have hFv7 : LiveExprIn (lkHeapMaskTwoZone H7_sub) fv (.fvar fid) :=
              liveExprIn_mono_on hst67 (heapClosed_reach H6 _)
                (TwoZoneReach.root (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hFv6
            have hun7 : LiveNameIn (lkHeapMaskTwoZone H7_sub) unP un :=
              liveNameIn_mono_on hst07 hcl0 hRun hun
            have hty7 : LiveExprIn (lkHeapMaskTwoZone H7_sub) tyP tyE :=
              liveExprIn_mono_on hst07 hcl0 hRty hty
            have hent7 : LiveLctxEntryMemSafe (lkHeapMaskTwoZone H7_sub) decl fid :=
              Or.inl ⟨lkBox dyn.numIdx, fidp, unP, tyP, dyn.numIdx.toNat, un, tyE, biVal,
                hcDecl7, liveNatIn_box_l _ dyn.numIdx hidxLt, hfid7, hun7, hty7⟩
            have hchPrev : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env
                (fun _ _ _ _ _ _ => False) cfg.lkenv lps v (lkHeapMaskTwoZone H7_sub) dyn.head
                Δ.entries := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, hH7, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, h5, _, _, _, _⟩
              exact hH7 ▸ h5
            have hstPrev : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H7_sub) dyn.head
                Δ.entries.length := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, hH7, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, h9⟩
              exact hH7 ▸ h9
            have hndPrev : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, h3, _, _, _, _, _, _⟩; exact h3
            have hwfPrev : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, h4, _, _, _, _, _⟩; exact h4
            have hcpPrev : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v fvSt Δ := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, h6, _, _, _⟩; exact h6
            refine l2x_lctxPushNode_step (idxNum := dyn.numIdx)
              (Q := fun (d, ()) m =>
                if d = 0#64 then
                  lkDecExtCoreSpec (cfg.rt, fv, ()) m
                    (fun _ m5 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m5
                      (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)
                else
                  lkDecExtCoreSpec (cfg.rt, d, ()) m
                    (fun _ m5 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m5
                      (fun _ m6 => Q (fv, ()) m6) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              hm7Ng (fun hle h => extMono hle h) hfid7 hent7
              (fun H8 node hLe78 hNode8 hWf8 => by
                let fvSt' : SfFVarStore := fun id => if id = fid then some (.cdecl tyE) else fvSt id
                let Δ' : VLCtx := Δ.pushLam (some fid) ty'
                have hFvLe : SfFVarStore.Le fvSt fvSt' := fun id e he => by
                  dsimp only [fvSt']
                  rw [ite_eq_right (fun h => by subst h; rw [hfvNone] at he; cases he)]
                  exact he
                have hnd' : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ'.entries := by
                  refine ⟨?_, hndPrev⟩
                  intro ⟨_, d⟩ hdM hdEq; dsimp only at hdEq; cases hdEq; exact hNotΔ d hdM
                have hcohAll := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps)
                  (v := v) hLkNi
                have hCh' : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env
                    (fun _ _ _ _ _ _ => False) cfg.lkenv lps v H8 node Δ'.entries :=
                  ⟨decl, dyn.head, lkBox dyn.numIdx, fidp, unP, tyP, dyn.numIdx.toNat, fid, un,
                   tyE, biVal, u, hNode8,
                   lkTwoZoneCtor_monoOn (hLe78.to_on (S := fun _ => True)).to_lkHeapMonoOn
                     trivial hcDecl7,
                   liveNatIn_box_l _ dyn.numIdx hidxLt, liveNameIn_mono hLe78 hfid7,
                   liveNameIn_mono hLe78 hun7, liveExprIn_mono hLe78 hty7, rfl, hlc,
                   fun pref _ => hcohAll ⟨pref ++ Δ.entries⟩ tyE,
                   htyTr, hBu, htySort,
                   liveVLCtxChainWfCastB_mono_on (S := fun _ => True) (hLe78.to_on (S := fun _ =>
                     True))
                     (fun _ _ _ _ => trivial) trivial hchPrev⟩
                have hSt' : v2LiveVLCtxMatchesStore fvSt' H8 node Δ'.entries.length :=
                  ⟨decl, dyn.head, fidp, fid, tyP, tyE, hNode8, liveNameIn_mono hLe78 hfid7,
                   liveExprIn_mono hLe78 hty7,
                   Or.inl ⟨lkBox dyn.numIdx, unP, biVal,
                     lkTwoZoneCtor_monoOn (hLe78.to_on (S := fun _ => True)).to_lkHeapMonoOn
                       trivial hcDecl7,
                     by simp [fvSt']⟩,
                   v2LiveVLCtxMatchesStore_mono_store hFvLe
                     (v2LiveVLCtxMatchesStore_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial)
                       (hLe78.to_on (S := fun _ => True)) trivial hstPrev)⟩
                have hCp' : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                    cfg.lkenv lps v fvSt' Δ' :=
                  sfCtxCompatCastB_pushLam_fresh hcl (fun h => False.elim h) hcpPrev hnd' hfvNone
                    (fun _ d _ _ => by
                      cases d with
                      | cdecl _ => exact hcohAll _ _
                      | ldecl _ _ => exact ⟨hcohAll _ _, hcohAll _ _⟩)
                    hlc (hcohAll _ _) htyTr hBu htySort
                have hWf' : v2TcFVarStoreWf pfx0 pfxNm1 ng0 ngIdx1.toNat fvSt' := fun id e he => by
                  dsimp only [fvSt'] at he; by_cases hid : id = fid
                  · subst hid; exact ⟨hNotFresh0, hFresh1⟩
                  · rw [ite_eq_right hid] at he; exact hWf8 id e he
                exact ⟨fvSt', Δ', hFvLe, rfl, hWf', hnd', .cons hwfPrev hBu htySort, hCh', hCp',
                  hSt', fun H9 m9 hst79 hm9 => by
                    dsimp only; rw [ite_eq_right hd0]
                    have hFv9 : LiveExprIn H9 fv (.fvar fid) :=
                      liveExprIn_mono_on hst79 (heapClosed_reach _ _)
                        (TwoZoneReach.root
                          (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hFv7
                    refine l2x_dec_spec hm9 (fun hle h => extMono hle h) (fun h => extFramed h)
                      fun _ H10 m10 hst910 hm10 => ?_
                    have hFv10 : LiveExprIn H10 fv (.fvar fid) :=
                      liveExprIn_mono_on hst910 (heapClosed_reach _ _)
                        (TwoZoneReach.root
                          (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hFv9
                    have hSwap : R_base = rcAdd1 (rcAdd1 R fv) fidp := by
                      funext p; unfold R_base rcAdd1; split <;> split <;> omega
                    refine l2x_dec_spec (ro := ro) (extInv := extInv) (hSwap ▸ hm10)
                      (fun hle h => extMono hle h)
                      (fun h => extFramed h) fun _ H11 m11 hst1011 hm11 => ?_
                    have hFv11 : LiveExprIn H11 fv (.fvar fid) :=
                      liveExprIn_mono_on hst1011 (heapClosed_reach _ _)
                        (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hFv10
                    have hst09 := msStep_trans hnd0 hL0 hst07 (hst79.anti (heapReach_mono_root
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
                    have hst010 := msStep_trans hnd0 hL0 hst09 (hst910.anti (heapReach_mono_root
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
                    have hst011 := msStep_trans hnd0 hL0 hst010 (hst1011.anti (heapReach_mono_root
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
                    exact hQ fv H11 m11 hst011 (Or.inr ⟨fid,
                      { dyn with head := node, numIdx := dyn.numIdx + 1#64 }, hfv0, hfvNone, hNotΔ,
                      hFv11, rfl, rfl, rfl, rfl, rfl, rfl, fun hD => v2Sem_add_ro hm11 hD⟩)⟩)
              (fun m8 hm8 => by
                dsimp only; simp only [↓reduceIte]
                refine l2x_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
                  fun _ H9 m9 hst79 hm9 =>
                  l2x_dec_spec hm9 (fun hle h => extMono hle h)
                    (fun h => extFramed h) fun _ H10 m10 hst910 hm10 =>
                    l2x_dec_spec hm10 (fun hle h => extMono hle h)
                      (fun h => extFramed h) fun _ H11 m11 hst1011 hm11 => by
                        have hst09 := msStep_trans hnd0 hL0 hst07 (hst79.anti (heapReach_mono_root
                          (fun q hq => by
                            unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
                        have hst010 := msStep_trans hnd0 hL0 hst09 (hst910.anti (heapReach_mono_root
                          (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
                        exact hQ 0#64 H11 m11 (msStep_trans hnd0 hL0 hst010 hst1011)
                          (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm11 hD⟩))

/-- Exact-RC + full 19-rule semantic `lk_lctx_mk_ldecl_fresh` directly on `v2TcSemInvB`! -/
theorem v2Sem_lctxMkLdeclFresh_ok {ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn
    Ψ H R A F Δ k unP un tyP tyE ty' valP valE val' u m} {Q : Post [i64]}
    (hLkNi : v2TcLkEnvNonIndBound8 cfg.lkenv)
    (hm : v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H R A F Δ k m)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (hun : LiveNameIn H unP un) (hRun : RcReachMs cfg.R_env R H unP)
    (hty : LiveExprIn H tyP tyE) (hRty : RcReachMs cfg.R_env R H tyP)
    (hval : LiveExprIn H valP valE) (hRval : RcReachMs cfg.R_env R H valP)
    (hlcT : lkExprLC tyE) (hlcV : lkExprLC valE)
    (htyTr : TrExprS env cfg.lkenv lps Δ tyE ty')
    (hvalTr : TrExprS env cfg.lkenv lps Δ valE val')
    (hBu : u.eval v ≤ 8)
    (htySort : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx ty' (.sort u))
    (hvalT : HasTypeCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False) lps.length v
      Δ.toVCtx val' ty')
    (hQ : ∀ r H' m', MsStep cfg.R_env R H H' →
      ((r = 0#64 ∧ (m'.inter ro.mem = ∅ →
          v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0 fvSt dyn H' R A F Δ k m')) ∨
       (∃ fid dyn', r ≠ 0#64 ∧ fvSt fid = none ∧ (∀ d, (some fid, d) ∉ Δ.entries) ∧
         LiveExprIn H' r (.fvar fid) ∧
         dyn'.er = dyn.er ∧ dyn'.lpP = dyn.lpP ∧ dyn'.recD = dyn.recD ∧
         dyn'.maxRecD = dyn.maxRecD ∧ dyn'.fl = dyn.fl ∧ dyn'.pad = dyn.pad ∧
         (m'.inter ro.mem = ∅ →
           v2TcSemInvB ro cfg rawBase extInv bud env lps v pfx0 ng0
             (fun id => if id = fid then some (.ldecl tyE valE) else fvSt id) dyn'
             H' (rcAdd1 R r) A F (Δ.pushLet (some fid) ty' val') k m'))) →
      Q (r, ()) m') :
    sfMpzBoundLeCompiledEnv Ψ "lk_lctx_mk_ldecl_fresh" [i64, i64, i64, i64, i64, i64] [i64]
      (cfg.rt, cfg.tc + 8#64, cfg.st + 24#64, unP, tyP, valP, ()) m Q (fun _ _ _ _ => False) := by
  apply sfMpzBoundLe_lift_full (sfFullCompiledTcEnv_algLctx Ψ).2.1
  dsimp only [lkLctxMkLdeclFreshExtSpec]
  by_cases hng0 : cfg.st + 24#64 = 0#64
  · rw [ite_eq_left (Or.inr hng0)]
    exact hQ 0#64 H m (msStep_refl _ _ _) (Or.inl ⟨rfl, fun _ => hm⟩)
  · rw [ite_eq_right (fun h => h.elim cfg.tc8Ne hng0)]
    have hmNR := v2Sem_drop_ro hm
    have hnd0 := v2Sem_to_noDangling hmNR; have hL0 := l2x_live_full hmNR
    have hun0 : unP ≠ 0#64 := l2x_liveNameIn_ne_zero hun
    have hty0 : tyP ≠ 0#64 := liveExprIn_ne_zero hty
    have hval0 : valP ≠ 0#64 := liveExprIn_ne_zero hval
    refine l2x_ngenNext_spec hmNR (fun hle h => extMono hle h) (fun h => extFramed h)
      fun fidp H1 m1 hst01 hres1 => ?_
    rcases hres1 with ⟨rfl, hm1⟩ | ⟨fid, ngPfx1, ngIdx1, pfxNm1, hf0, hfid, hfvNone, hNotΔ,
        hNotFresh0, hFresh1, hm1Ng⟩
    · rw [ite_eq_left rfl]
      exact hQ 0#64 H1 m1 hst01 (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm1 hD⟩)
    · rw [ite_eq_right hf0]
      have hfidLive : LkLiveObjAtH H1 fidp :=
        l2x_live_full (l2x_atNg_to_inv hm1Ng) fidp (by unfold rcSupp rcFull rcAdd1; simp; omega)
      refine l2x_inc_ng hm1Ng (fun hle h => extMono hle h) hfidLive
        fun H2 m2 hext12 hm2Ng => ?_
      have hst02 := msStep_trans hnd0 hL0 hst01 (msStep_of_heapExt hext12)
      have hfid2 : LiveNameIn H2 fidp fid := liveNameIn_mono hext12.1 hfid
      refine l2x_consume_ng (R_out := rcAdd1 R fidp) (fun p => rc_le_add1 _ fidp p) hm2Ng
        (fun hle h => extMono hle h) (fun h => extFramed h)
        fun H2_sub H2_real ext2 R_loc2 F_rest2 hH2 hSub2 hFr2 hSt2 hB2 hm2TZ hRep2 => ?_
      have hfid2R := liveNameIn_mono (lkHeapStrictSub_le hSub2)
        (liveNameIn_mask_iff.mp (hH2 ▸ hfid2))
      refine lkAlgLe_expr_mk_fvar hFr2 (l2x_rcAdd1_eq R_loc2 cfg.R_env (rcAdd1 R fidp) fidp ▸ hSt2)
        (l2x_rcAdd1_eq R_loc2 cfg.R_env (rcAdd1 R fidp) fidp ▸ hB2)
        hfid2R hm2TZ fun fv H3_real m3 hle23 hSt3 hB3 hm3 hfv3 => ?_
      obtain ⟨H3_sub, hst23, hSub3, hm3Ng⟩ := hRep2 fv H3_real m3 hle23 hSt3 hB3 hm3
      have hst03 := msStep_trans hnd0 hL0 hst02 (hst23.anti (heapReach_mono_root
        (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
      by_cases hfv0 : fv = 0#64
      · rw [ite_eq_left hfv0]; rw [ite_eq_left hfv0] at hm3Ng
        refine l2x_dec_spec (l2x_atNg_to_inv hm3Ng) (fun hle h => extMono hle h)
          (fun h => extFramed h) fun _ H4 m4 hst34 hm4 =>
            hQ 0#64 H4 m4 (msStep_trans hnd0 hL0 hst03 hst34)
              (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm4 hD⟩)
      · rw [ite_eq_right hfv0]; rw [ite_eq_right hfv0] at hm3Ng
        obtain ⟨_, hFv3R⟩ := hfv3 hfv0
        have hFv3 : LiveExprIn (lkHeapMaskTwoZone H3_sub) fv (.fvar fid) :=
          liveExprIn_mask_iff.mpr (liveExprIn_mono_on
            (fun p o hr hp => ⟨o, hSub3.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩)
            (heapClosed_reach H3_real _)
            (TwoZoneReach.root (by rw [ite_eq_right hfv0]; unfold rcSupp rcAdd1; simp)) hFv3R)
        dsimp only [lkLctxMkLdeclExtSpec]
        rw [ite_eq_right (fun h => h.elim cfg.tc8Ne (fun h => h.elim hf0
          (fun h => h.elim hun0 (fun h => h.elim hty0 hval0))))]
        have hIdxM : ∃ R0, (cell64 (cfg.tc + 8#64 + 8#64) dyn.numIdx ⋆ R0) m3 := by
          rcases hm3Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
            _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem3, _⟩
          unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem3; exact ⟨_, by fperm hmem3⟩
        obtain ⟨R0, hIdx3⟩ := hIdxM
        refine ⟨dyn.numIdx, R0, hIdx3, ?_⟩
        by_cases hovf : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).ult dyn.numIdx = true
        · rw [ite_eq_left hovf]
          refine l2x_dec_spec (l2x_atNg_to_inv hm3Ng) (fun hle h => extMono hle h)
            (fun h => extFramed h) fun _ H4 m4 hst34 hm4 =>
            l2x_dec_spec hm4 (fun hle h => extMono hle h) (fun h => extFramed h)
              fun _ H5 m5 hst45 hm5 => by
                have hst04 := msStep_trans hnd0 hL0 hst03 (hst34.anti (heapReach_mono_root
                  (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
                exact hQ 0#64 H5 m5 (msStep_trans hnd0 hL0 hst04 hst45)
                  (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm5 hD⟩)
        · rw [ite_eq_right hovf]
          have hidxLt : dyn.numIdx.toNat < 2 ^ 63 := by
            have h := mt BitVec.ult_iff_toNat_lt.mpr hovf
            change ¬ ((0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat < dyn.numIdx.toNat) at h
            have h1 : (0x7FFFFFFFFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 63 - 1 := by decide
            omega
          have hcl0 := heapClosed_reach H (rcSupp (rcFull cfg.R_env R))
          have hun3 : LiveNameIn (lkHeapMaskTwoZone H3_sub) unP un :=
            liveNameIn_mono_on hst03 hcl0 hRun hun
          have hty3 : LiveExprIn (lkHeapMaskTwoZone H3_sub) tyP tyE :=
            liveExprIn_mono_on hst03 hcl0 hRty hty
          have hval3 : LiveExprIn (lkHeapMaskTwoZone H3_sub) valP valE :=
            liveExprIn_mono_on hst03 hcl0 hRval hval
          have hfid3 : LiveNameIn (lkHeapMaskTwoZone H3_sub) fidp fid :=
            liveNameIn_mono_on hst23 (heapClosed_reach H2 _)
              (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hfid2
          have hfid3L : LkLiveObjAtH (lkHeapMaskTwoZone H3_sub) fidp :=
            l2x_live_full (l2x_atNg_to_inv hm3Ng) fidp (by unfold rcSupp rcFull rcAdd1; simp; omega)
          refine l2x_inc_ng hm3Ng (fun hle h => extMono hle h) hfid3L
            fun H4 m4 hext34 hm4Ng => ?_
          have hun4 := liveNameIn_mono hext34.1 hun3
          refine l2x_inc_ng hm4Ng (fun hle h => extMono hle h) (l2x_liveNameIn_liveObjAt hun4)
            fun H5 m5 hext45 hm5Ng => ?_
          have hext35 := LkHeapExt.trans hext34 hext45
          have hty5 := liveExprIn_mono hext35.1 hty3
          refine l2x_inc_ng hm5Ng (fun hle h => extMono hle h) (liveExprIn_liveObjAtH hty5)
            fun H6 m6 hext56 hm6Ng => ?_
          have hext36 := LkHeapExt.trans hext35 hext56
          have hval6 := liveExprIn_mono hext36.1 hval3
          refine l2x_inc_ng hm6Ng (fun hle h => extMono hle h) (liveExprIn_liveObjAtH hval6)
            fun H6b m6b hext66b hm6bNg => ?_
          have hext36b := LkHeapExt.trans hext36 hext66b
          have hst06b := msStep_trans hnd0 hL0 hst03 (msStep_of_heapExt hext36b)
          have hfid6b := liveNameIn_mono hext36b.1 hfid3
          have hun6b := liveNameIn_mono hext36b.1 hun3
          have hty6b := liveExprIn_mono hext36b.1 hty3
          have hval6b := liveExprIn_mono hext36b.1 hval3
          have hFv6b := liveExprIn_mono hext36b.1 hFv3
          let R_base := rcAdd1 (rcAdd1 R fidp) fv
          refine l2x_consume_ng (R_out := R_base) (fun p => by unfold R_base rcAdd1; omega)
            hm6bNg (fun hle h => extMono hle h) (fun h => extFramed h)
            fun H6_sub H6_real ext6 R_loc6 F_rest6 hH6 hSub6 hFr6 hSt6 hB6 hm6TZ hRep6 => ?_
          have hEq6 : UnivAlgExprWpBase.rcAddList
              (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
              [lkBox dyn.numIdx, fidp, unP, tyP, valP] =
              rcAdd1 (fun p => R_loc6 p + rcFull cfg.R_env
                (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) valP) p)
                (lkBox dyn.numIdx) := by
            funext p; simp only [UnivAlgExprWpBase.rcAddList, rcAdd1, rcFull]; omega
          have hSt6List := hEq6 ▸ lkAlgLe_add_scalar (Or.inr (lkBox_isTaggedScalar_l dyn.numIdx))
            hSt6
          have hB6List : LkHeapMpzBoundWfOnReach H6_real
              (rcSupp (UnivAlgExprWpBase.rcAddList
                (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
                [lkBox dyn.numIdx, fidp, unP, tyP, valP])) := by
            refine ⟨hB6.1, fun p o a s d ls c hr hp hpay => hB6.2 p o a s d ls c ?_ hp hpay⟩
            have hSc : isTaggedScalar (lkBox dyn.numIdx) = true := lkBox_isTaggedScalar_l dyn.numIdx
            have hBack : ∀ q, HeapReach H6_real
                (rcSupp (UnivAlgExprWpBase.rcAddList
                  (fun p => R_loc6 p + rcFull cfg.R_env R_base p)
                  [lkBox dyn.numIdx, fidp, unP, tyP, valP])) q →
                q = lkBox dyn.numIdx ∨ HeapReach H6_real
                  (rcSupp (fun p => R_loc6 p + rcFull cfg.R_env
                    (rcAdd1 (rcAdd1 (rcAdd1 (rcAdd1 R_base fidp) unP) tyP) valP) p)) q := by
              intro q hq; induction hq with
              | @root p0 hrt =>
                rw [hEq6] at hrt; by_cases hqb : p0 = lkBox dyn.numIdx
                · exact Or.inl hqb
                · right; exact TwoZoneReach.root (by
                    unfold rcSupp rcAdd1 at hrt; simp only [hqb, ↓reduceIte] at hrt; exact hrt)
              | step _ hedge ih =>
                rcases ih with rfl | hprev
                · rcases hedge with ⟨_, _, _, ⟨_, hns, _⟩, _⟩ | ⟨_, ⟨_, hns, _⟩, _⟩ <;>
                    (rw [hSc] at hns; cases hns)
                · exact Or.inr (TwoZoneReach.step hprev hedge)
            exact (hBack p hr).resolve_left fun hEq => by
              subst hEq; have := (hSt6.1 _ _ hp).2; rw [hSc] at this; cases this
          refine l2x_ldecl_mk_ldecl_exact hFr6 hSt6List hB6List hm6TZ
            fun decl H7_real m7 hle67 hSt7 hB7 hm7 hdecl7 => ?_
          obtain ⟨H7_sub, hst67, hSub7, hm7Ng⟩ := hRep6 decl H7_real m7 hle67 hSt7 hB7 hm7
          have hst07 := msStep_trans hnd0 hL0 hst06b (hst67.anti (heapReach_mono_root
            (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
          by_cases hd0 : decl = 0#64
          · rw [ite_eq_left hd0]; rw [ite_eq_left hd0] at hm7Ng
            refine l2x_dec_spec (l2x_atNg_to_inv hm7Ng) (fun hle h => extMono hle h)
              (fun h => extFramed h) fun _ H8 m8 hst78 hm8 =>
              l2x_dec_spec hm8 (fun hle h => extMono hle h)
                (fun h => extFramed h) fun _ H9 m9 hst89 hm9 => by
                  have hst08 := msStep_trans hnd0 hL0 hst07 (hst78.anti (heapReach_mono_root
                    (fun q hq => by simp only [rcSupp, rcFull, rcAdd1] at hq ⊢; omega)))
                  exact hQ 0#64 H9 m9 (msStep_trans hnd0 hL0 hst08 hst89)
                    (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm9 hD⟩)
          · rw [ite_eq_right hd0]; rw [ite_eq_right hd0] at hm7Ng
            obtain ⟨_, hcDeclR⟩ := hdecl7 hd0
            have hSub7R := hSub7; rw [ite_eq_right hd0] at hSub7R
            have hDeclReach7 : HeapReach H7_real
                (rcSupp (rcAdd1 (fun q => R_loc6 q + rcFull cfg.R_env R_base q) decl)) decl :=
              TwoZoneReach.root (rcAdd1_self_pos _ decl)
            have hLeTo7 : LkHeapLeOn
                (HeapReach H7_real (rcSupp (rcAdd1 (fun q => R_loc6 q + rcFull cfg.R_env R_base q)
                  decl))) H7_real H7_sub :=
              fun p o hr hp => ⟨o, hSub7R.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
            have hcDecl7 : LkTwoZoneCtor (lkHeapMaskTwoZone H7_sub) LkPersistMap.empty decl 1
                [lkBox dyn.numIdx, fidp, unP, tyP, valP] [] :=
              lkTwoZoneCtor_mask_iff.mpr
                (lkTwoZoneCtor_monoOn hLeTo7.to_lkHeapMonoOn hDeclReach7 hcDeclR)
            have hfid7 : LiveNameIn (lkHeapMaskTwoZone H7_sub) fidp fid :=
              liveNameIn_mono_on hst67 (heapClosed_reach H6b _)
                (TwoZoneReach.root (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hfid6b
            have hFv7 : LiveExprIn (lkHeapMaskTwoZone H7_sub) fv (.fvar fid) :=
              liveExprIn_mono_on hst67 (heapClosed_reach H6b _)
                (TwoZoneReach.root (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hFv6b
            have hun7 : LiveNameIn (lkHeapMaskTwoZone H7_sub) unP un :=
              liveNameIn_mono_on hst07 hcl0 hRun hun
            have hty7 : LiveExprIn (lkHeapMaskTwoZone H7_sub) tyP tyE :=
              liveExprIn_mono_on hst07 hcl0 hRty hty
            have hval7 : LiveExprIn (lkHeapMaskTwoZone H7_sub) valP valE :=
              liveExprIn_mono_on hst07 hcl0 hRval hval
            have hent7 : LiveLctxEntryMemSafe (lkHeapMaskTwoZone H7_sub) decl fid :=
              Or.inr ⟨lkBox dyn.numIdx, fidp, unP, tyP, valP, dyn.numIdx.toNat, un, tyE, valE,
                hcDecl7, liveNatIn_box_l _ dyn.numIdx hidxLt, hfid7, hun7, hty7, hval7⟩
            have hchPrev : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env
                (fun _ _ _ _ _ _ => False) cfg.lkenv lps v (lkHeapMaskTwoZone H7_sub) dyn.head
                Δ.entries := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, hH7, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, h5, _, _, _, _⟩
              exact hH7 ▸ h5
            have hstPrev : v2LiveVLCtxMatchesStore fvSt (lkHeapMaskTwoZone H7_sub) dyn.head
                Δ.entries.length := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, hH7, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, h9⟩
              exact hH7 ▸ h9
            have hndPrev : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ.entries := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, h3, _, _, _, _, _, _⟩; exact h3
            have hwfPrev : CtxWfCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                lps.length v Δ.toVCtx := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, h4, _, _, _, _, _⟩; exact h4
            have hcpPrev : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                cfg.lkenv lps v fvSt Δ := by
              rcases hm7Ng with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
                _, _, _, _, _, h6, _, _, _⟩; exact h6
            refine l2x_lctxPushNode_step (idxNum := dyn.numIdx)
              (Q := fun (d, ()) m =>
                if d = 0#64 then
                  lkDecExtCoreSpec (cfg.rt, fv, ()) m
                    (fun _ m5 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m5
                      (fun _ m6 => Q (0#64, ()) m6) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False)
                else
                  lkDecExtCoreSpec (cfg.rt, d, ()) m
                    (fun _ m5 => lkDecExtCoreSpec (cfg.rt, fidp, ()) m5
                      (fun _ m6 => Q (fv, ()) m6) (fun _ _ _ _ => False))
                    (fun _ _ _ _ => False))
              hm7Ng (fun hle h => extMono hle h) hfid7 hent7
              (fun H8 node hLe78 hNode8 hWf8 => by
                let fvSt' : SfFVarStore :=
                  fun id => if id = fid then some (.ldecl tyE valE) else fvSt id
                let Δ' : VLCtx := Δ.pushLet (some fid) ty' val'
                have hFvLe : SfFVarStore.Le fvSt fvSt' := fun id e he => by
                  dsimp only [fvSt']
                  rw [ite_eq_right (fun h => by subst h; rw [hfvNone] at he; cases he)]
                  exact he
                have hnd' : UnivTcCicEnvWpBase.VLCtx.FVarsNodup Δ'.entries := by
                  refine ⟨?_, hndPrev⟩
                  intro ⟨_, d⟩ hdM hdEq; dsimp only at hdEq; cases hdEq; exact hNotΔ d hdM
                have hcohAll := v2Tc4_trExprCohSub_of_nonInd (bud := bud) (env := env) (lps := lps)
                  (v := v) hLkNi
                have hCh' : LiveVLCtxChainWfCastB (fun k => k ≤ 8) bud env
                    (fun _ _ _ _ _ _ => False) cfg.lkenv lps v H8 node Δ'.entries :=
                  ⟨decl, dyn.head, lkBox dyn.numIdx, fidp, unP, tyP, valP, dyn.numIdx.toNat, fid,
                   un, tyE, valE, u, hNode8,
                   lkTwoZoneCtor_monoOn (hLe78.to_on (S := fun _ => True)).to_lkHeapMonoOn
                     trivial hcDecl7,
                   liveNatIn_box_l _ dyn.numIdx hidxLt, liveNameIn_mono hLe78 hfid7,
                   liveNameIn_mono hLe78 hun7, liveExprIn_mono hLe78 hty7,
                   liveExprIn_mono hLe78 hval7, rfl, hlcT, hlcV,
                   fun pref _ => hcohAll ⟨pref ++ Δ.entries⟩ tyE,
                   fun pref _ => hcohAll ⟨pref ++ Δ.entries⟩ valE,
                   htyTr, hvalTr, hBu, htySort, hvalT,
                   liveVLCtxChainWfCastB_mono_on (S := fun _ => True) (hLe78.to_on (S := fun _ =>
                     True))
                     (fun _ _ _ _ => trivial) trivial hchPrev⟩
                have hSt' : v2LiveVLCtxMatchesStore fvSt' H8 node Δ'.entries.length :=
                  ⟨decl, dyn.head, fidp, fid, tyP, tyE, hNode8, liveNameIn_mono hLe78 hfid7,
                   liveExprIn_mono hLe78 hty7,
                   Or.inr ⟨lkBox dyn.numIdx, unP, valP, valE,
                     lkTwoZoneCtor_monoOn (hLe78.to_on (S := fun _ => True)).to_lkHeapMonoOn
                       trivial hcDecl7,
                     liveExprIn_mono hLe78 hval7, by simp [fvSt']⟩,
                   v2LiveVLCtxMatchesStore_mono_store hFvLe
                     (v2LiveVLCtxMatchesStore_mono_on (S := fun _ => True) (fun _ _ _ _ => trivial)
                       (hLe78.to_on (S := fun _ => True)) trivial hstPrev)⟩
                have hCp' : SfCtxCompatCastB (fun k => k ≤ 8) bud env (fun _ _ _ _ _ _ => False)
                    cfg.lkenv lps v fvSt' Δ' :=
                  sfCtxCompatCastB_pushLet_fresh hcpPrev hnd' hfvNone
                    (fun _ d _ _ => by
                      cases d with
                      | cdecl _ => exact hcohAll _ _
                      | ldecl _ _ => exact ⟨hcohAll _ _, hcohAll _ _⟩)
                    hlcT hlcV (hcohAll _ _) (hcohAll _ _) htyTr hvalTr hBu htySort hvalT
                have hWf' : v2TcFVarStoreWf pfx0 pfxNm1 ng0 ngIdx1.toNat fvSt' := fun id e he => by
                  dsimp only [fvSt'] at he; by_cases hid : id = fid
                  · subst hid; exact ⟨hNotFresh0, hFresh1⟩
                  · rw [ite_eq_right hid] at he; exact hWf8 id e he
                exact ⟨fvSt', Δ', hFvLe, rfl, hWf', hnd', hwfPrev, hCh', hCp',
                  hSt', fun H9 m9 hst79 hm9 => by
                    dsimp only; rw [ite_eq_right hd0]
                    have hFv9 : LiveExprIn H9 fv (.fvar fid) :=
                      liveExprIn_mono_on hst79 (heapClosed_reach _ _)
                        (TwoZoneReach.root
                          (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hFv7
                    refine l2x_dec_spec hm9 (fun hle h => extMono hle h) (fun h => extFramed h)
                      fun _ H10 m10 hst910 hm10 => ?_
                    have hFv10 : LiveExprIn H10 fv (.fvar fid) :=
                      liveExprIn_mono_on hst910 (heapClosed_reach _ _)
                        (TwoZoneReach.root
                          (by unfold rcSupp rcFull R_base rcAdd1; simp; omega)) hFv9
                    have hSwap : R_base = rcAdd1 (rcAdd1 R fv) fidp := by
                      funext p; unfold R_base rcAdd1; split <;> split <;> omega
                    refine l2x_dec_spec (ro := ro) (extInv := extInv) (hSwap ▸ hm10)
                      (fun hle h => extMono hle h)
                      (fun h => extFramed h) fun _ H11 m11 hst1011 hm11 => ?_
                    have hFv11 : LiveExprIn H11 fv (.fvar fid) :=
                      liveExprIn_mono_on hst1011 (heapClosed_reach _ _)
                        (TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp; omega)) hFv10
                    have hst09 := msStep_trans hnd0 hL0 hst07 (hst79.anti (heapReach_mono_root
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
                    have hst010 := msStep_trans hnd0 hL0 hst09 (hst910.anti (heapReach_mono_root
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
                    have hst011 := msStep_trans hnd0 hL0 hst010 (hst1011.anti (heapReach_mono_root
                      (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
                    exact hQ fv H11 m11 hst011 (Or.inr ⟨fid,
                      { dyn with head := node, numIdx := dyn.numIdx + 1#64 }, hfv0, hfvNone, hNotΔ,
                      hFv11, rfl, rfl, rfl, rfl, rfl, rfl, fun hD => v2Sem_add_ro hm11 hD⟩)⟩)
              (fun m8 hm8 => by
                dsimp only; simp only [↓reduceIte]
                refine l2x_dec_spec hm8 (fun hle h => extMono hle h) (fun h => extFramed h)
                  fun _ H9 m9 hst79 hm9 =>
                  l2x_dec_spec hm9 (fun hle h => extMono hle h)
                    (fun h => extFramed h) fun _ H10 m10 hst910 hm10 =>
                    l2x_dec_spec hm10 (fun hle h => extMono hle h)
                      (fun h => extFramed h) fun _ H11 m11 hst1011 hm11 => by
                        have hst09 := msStep_trans hnd0 hL0 hst07 (hst79.anti (heapReach_mono_root
                          (fun q hq => by
                            unfold rcSupp rcFull at hq ⊢; unfold R_base rcAdd1; omega)))
                        have hst010 := msStep_trans hnd0 hL0 hst09 (hst910.anti (heapReach_mono_root
                          (fun q hq => by unfold rcSupp rcFull at hq ⊢; unfold rcAdd1; omega)))
                        exact hQ 0#64 H11 m11 (msStep_trans hnd0 hL0 hst010 hst1011)
                          (Or.inl ⟨rfl, fun hD => v2Sem_add_ro hm11 hD⟩))

end

#assert_std3 v2Tc4_trExprCohSub_of_nonInd
#assert_std3 v2Sem_lctxMkCdeclFresh_ok
#assert_std3 v2Sem_lctxMkLdeclFresh_ok

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2Tc4Part2Lctx2
