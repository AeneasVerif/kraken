/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Reachable-MPZ Part 1/4 `TcMsInvOps` (`SingleFile/UnivMpzBoundLePart1`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) complete discharge of ALL
`41/41` fields of Part 1/4 (`TcMsInvOps`) over `SfTcMemSafeInvAtMemReachClean cfg Ψ` inside closed
zero-mock `sfMpzBoundLeCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1

open Std.ExtHashMap LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T hiding VEnv
open LeanQbe.T.Std.Alloc.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.TypeChecker.LocalCtxProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpFullCic (lkMDataDepth)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCacheBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCompiled
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_liveObjAtH
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeMapRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeReach
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1Cache
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLePart1 leaked arch imports: {arch.toList}"

private theorem bv8_sw32_eq_ms (b : BitVec 8) {n : Nat} (hn : n < 256) :
    b.setWidth 32 = BitVec.ofNat 32 n ↔ b.toNat = n := by
  have hb := b.isLt; constructor
  · intro h; have htn := congrArg BitVec.toNat h
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at htn; exact htn
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (by omega)]

private theorem bv8_sw32_disj11_ms {b : BitVec 8}
    (h : b.toNat = 0 ∨ b.toNat = 3 ∨ b.toNat = 2 ∨ b.toNat = 7 ∨ b.toNat = 4 ∨ b.toNat = 6 ∨
      b.toNat = 9 ∨ b.toNat = 10 ∨ b.toNat = 1 ∨ b.toNat = 11 ∨ b.toNat = 5) :
    b.setWidth 32 = 0#32 ∨ b.setWidth 32 = 3#32 ∨ b.setWidth 32 = 2#32 ∨ b.setWidth 32 = 7#32 ∨
    b.setWidth 32 = 4#32 ∨ b.setWidth 32 = 6#32 ∨ b.setWidth 32 = 9#32 ∨ b.setWidth 32 = 10#32 ∨
    b.setWidth 32 = 1#32 ∨ b.setWidth 32 = 11#32 ∨ b.setWidth 32 = 5#32 := by
  have mk : ∀ {n : Nat}, n < 256 → b.toNat = n → b.setWidth 32 = BitVec.ofNat 32 n :=
    fun hn heq => (bv8_sw32_eq_ms b hn).mpr heq
  rcases h with h | h | h | h | h | h | h | h | h | h | h
  · exact Or.inl (mk (by decide) h)
  · exact Or.inr (Or.inl (mk (by decide) h))
  · exact Or.inr (Or.inr (Or.inl (mk (by decide) h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mk (by decide) h))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h)))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inl (mk (by decide) h))))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
      (Or.inr (mk (by decide) h))))))))))

private theorem sep_region8_to_cell64 {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 a v ⋆ R) m := by
  obtain ⟨m1, m2, rfl, hd, hm1, hm2⟩ := sep_iff.mp hm
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64 1 (by decide) hm1
  rcases xs with _ | ⟨v, _ | _⟩ <;> simp at hlen
  simp only [array64, sep_emp] at hxs
  exact ⟨v, sep_iff.mpr ⟨m1, m2, rfl, hd, hxs, hm2⟩⟩

private theorem lkLiveHeapInv_ctor_hdr_field {rt p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {H : LkHeapMap} {m : Mem 64}
    (hinv : LkLiveHeapInv rt H m) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    ∃ (hdr : LeanObjHdr), hdr.tag.toNat = tag ∧ isTaggedScalar p = false ∧
      ∀ (i : Nat) (hi : i < objs.length),
        ∃ R0, (cell64 (p + 8#64 + BitVec.ofNat 64 (8 * i)) (objs[i]'hi) ⋆ R0) m := by
  rcases hc with ⟨_, hns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩
  · obtain ⟨F, hm⟩ := lkLiveHeapInv_obj_sep hinv ho
    dsimp only [LkHeapObj.atPtr] at hm; rw [hpay] at hm; dsimp only [LkObjPayload.atPtr] at hm
    refine ⟨o.hdr, ht, hns, fun i hi => ?_⟩
    obtain ⟨R0, hR0⟩ := array64_frame_rd64 (by fperm hm : (array64 (p + 8#64) objs ⋆ _) m) i hi
    rw [Nat.mul_comm] at hR0
    exact ⟨R0, hR0⟩
  · cases hp

private theorem liveExprIn_hdr_tag_ms {H : LkHeapMap} {p : BitVec 64} {e : LkExpr}
    (he : LiveExprIn H p e) :
    ∃ o, H p = some o ∧ isTaggedScalar p = false ∧ o.hdr.tag.toNat = lkExprTag e := by
  have fromC : ∀ {tag objs sc}, LkTwoZoneCtor H LkPersistMap.empty p tag objs sc →
      tag = lkExprTag e →
      ∃ o, H p = some o ∧ isTaggedScalar p = false ∧ o.hdr.tag.toNat = lkExprTag e := by
    intro tag objs sc hc htag
    rcases hc with ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩
    · exact ⟨o, ho, hns, by rw [ht, htag]⟩
    · cases hp
  cases e with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ => rcases he with ⟨_, hc, _⟩; exact fromC hc rfl
  | const _ _ | app _ _ | mdata _ _ => rcases he with ⟨_, _, hc, _⟩; exact fromC hc rfl
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact fromC hc rfl
  | letE _ _ _ _ _ => rcases he with ⟨_, _, _, _, hc, _⟩; exact fromC hc rfl

private theorem ms_bufA_comm {A : AllocMap} {d1 d2 : BitVec 64} {c1 c2 : Nat}
    {p1 p2 : List (BitVec 64)}
    (ht1 : BufTok A d1 c1 p1) (ht2 : BufTok (bufA A d1 c1) d2 c2 p2) :
    bufA (bufA A d1 c1) d2 c2 = bufA (bufA A d2 c2) d1 c1 := by
  unfold bufA
  by_cases h1 : d1 = 0#64
  · rw [ite_eq_left h1, ite_eq_left h1]
  · by_cases h2 : d2 = 0#64
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h2, ite_eq_right h1]
      have hne : d2 ≠ d1 := fun heq => by
        have h2a := (ht2 h2).1; rw [bufA, ite_eq_right h1, heq, AllocMap.insert_self] at h2a
        cases h2a
      funext q; by_cases q1 : q = d1 <;> by_cases q2 : q = d2
      · subst q1; exact absurd q2.symm hne
      · subst q1; simp [AllocMap.insert, q2]
      · subst q2; simp [AllocMap.insert, q1]
      · simp [AllocMap.insert, q1, q2]

private theorem msReachClean_inv_lparams {cfg : SfTcMemSafeCfg}
    {rawBase extInv H R A F d k lp lps m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp cfg.R_env) lp) :
    ∃ prevLp R1, (cell64 (cfg.tc + 40#64) prevLp ⋆ R1) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R1) m1 →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m1) ∧
      (∀ H' R' k' m2, MsStep cfg.R_env R H H' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H' R' A F d k' m2 →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 →
            SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H' R' A F d k' m3) := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp0, hng, hngIdx, hmem⟩, rfl⟩
  have hlp0Raw : LiveLpsIn H0 lp lps := liveLpsIn_mask_iff.mp hlp
  have hRlp0 : HeapReach H0 (rcSupp cfg.R_env) lp := heapReach_mask_iff.mp hRlp
  have hlpR : LiveLpsIn H_real lp lps := liveLpsIn_mono (lkHeapStrictSub_le hSub) hlp0Raw
  have hRlpR : HeapReach H_real (rcSupp cfg.R_env) lp :=
    heapReach_mono_le_sub (lkHeapStrictSub_le hSub) lp hRlp0
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨dyn.lpP, _, by fperm hmem, fun m1 hm1 => ?_, ?_⟩
  · exact ⟨H0, ⟨mF, mExt, mEnv, H_real, { dyn with lpP := lp }, cs, R_pin, R_ext, A_ext, ngPfx,
      ngIdx, pfxNm, nodes, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC,
      hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
      hd1, hd2, hd3, hlen, hch, Or.inr ⟨lps, hlpR, Or.inr hRlpR⟩, hng, hngIdx,
      by unfold msTcFixedMem lkTypeCheckerMem; fperm hm1⟩, rfl⟩
  · intro H' R' k' m2 hst hm2
    rcases hm2 with ⟨H0', ⟨mF2, mExt2, mEnv2, H_real2, dyn2, cs2, Rp2, Re2, Ae2, ngP2, ngI2, pfx2,
      nds2, hmF2, hAF2, hFr2, hmExt2, hmEnv2, hRaw2, hSub2, hdjRE2, hdjRC2, hdjEC2, hdjBA2,
      hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2, hrc2, hLive2, hcsWf2, hfl2, herr2,
      hd12, hd22, hd32, hlen2, hch2, _, hng2, hngI2, hmem2⟩, rfl⟩
    have hleEnv : LkHeapLeOn (HeapReach (lkHeapMaskTwoZone H0) (rcSupp cfg.R_env))
        (lkHeapMaskTwoZone H0) (lkHeapMaskTwoZone H0') :=
      hst.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hlpPrev' : dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H_real2 dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H_real2 (rcSupp cfg.R_env) dyn.lpP)) := by
      rcases hlp0 with h0 | ⟨lps0, hlps0, h1 | hR0⟩
      · exact Or.inl h0
      · refine Or.inr ⟨lps0, ?_, Or.inl h1⟩
        cases lps0 with
        | nil => exact hlps0
        | cons _ _ =>
          rcases hlps0 with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
      · have hEnvSubTot : ∀ q, rcSupp cfg.R_env q →
            rcSupp (fun x => (msLocRc dyn cs R_pin ngPfx x + R_ext x) + rcFull cfg.R_env R x) q :=
          fun q hq => by unfold rcSupp at hq ⊢; unfold rcFull; dsimp only; omega
        have hLeRev : LkHeapLeOn (HeapReach H_real (rcSupp cfg.R_env)) H_real H0 :=
          fun p o hr hp => ⟨o, hSub.2.2.2 p o (heapReach_mono_root hEnvSubTot p hr) hp,
            rfl, rfl, rfl, rfl⟩
        have hR0_sub : HeapReach H0 (rcSupp cfg.R_env) dyn.lpP :=
          heapReach_mono_leOn_sub (heapClosed_reach H_real _) hLeRev
            (fun _ h => TwoZoneReach.root h) _ hR0
        have hlps0_sub : LiveLpsIn H0 dyn.lpP lps0 :=
          liveLpsIn_mono_on hLeRev (heapClosed_reach H_real _) hR0 hlps0
        have hR0_m : HeapReach (lkHeapMaskTwoZone H0) (rcSupp cfg.R_env) dyn.lpP :=
          heapReach_mask_iff.mpr hR0_sub
        have hlps0_m : LiveLpsIn (lkHeapMaskTwoZone H0) dyn.lpP lps0 :=
          liveLpsIn_mask_iff.mpr hlps0_sub
        have hR0'_m : HeapReach (lkHeapMaskTwoZone H0') (rcSupp cfg.R_env) dyn.lpP :=
          heapReach_mono_leOn_sub (heapClosed_reach _ _) hleEnv (fun _ h => TwoZoneReach.root h)
            _ hR0_m
        have hlps0'_m : LiveLpsIn (lkHeapMaskTwoZone H0') dyn.lpP lps0 :=
          liveLpsIn_mono_on hleEnv (heapClosed_reach _ _) hR0_m hlps0_m
        exact Or.inr ⟨lps0,
          liveLpsIn_mono (lkHeapStrictSub_le hSub2) (liveLpsIn_mask_iff.mp hlps0'_m),
          Or.inr (heapReach_mono_le_sub (lkHeapStrictSub_le hSub2) _
            (heapReach_mask_iff.mp hR0'_m))⟩
    unfold msTcFixedMem lkTypeCheckerMem at hmem2
    refine ⟨dyn2.lpP, _, by fperm hmem2, fun m3 hm3 =>
      ⟨H0', ⟨mF2, mExt2, mEnv2, H_real2, { dyn2 with lpP := dyn.lpP }, cs2, Rp2, Re2, Ae2, ngP2,
        ngI2, pfx2, nds2, hmF2, hAF2, hFr2, hmExt2, hmEnv2, hRaw2, hSub2, hdjRE2, hdjRC2, hdjEC2,
        hdjBA2, hwf2, hnd2, hmd2, hmpz2, hmpzLe2, hcsSz2, hrc2, hLive2, hcsWf2,
        hfl2, herr2, hd12, hd22, hd32, hlen2, hch2, hlpPrev', hng2, hngI2,
        by unfold msTcFixedMem lkTypeCheckerMem; fperm hm3⟩, rfl⟩⟩

private theorem msReachClean_inv_lctx_save {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ sh sn R1, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R1) m ∧
      LiveLctxMemSafe H sh ∧
      (∀ H' R' d' k' m', MsStep cfg.R_env (rcAdd1 (fun _ => 0) sh) H H' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H' (rcAdd1 R' sh) A F d' k' m' →
        ∃ cur oldN R2, (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R2) m'' →
            SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H' (rcAdd1 R' cur) A F d k'
              m'') := by
  rcases hm with ⟨H0, ⟨_, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, _, _, nodes, _, _, _, _, _,
    _, hSub, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hlen, hch, _, _, _, hmem⟩, rfl⟩
  have hLeRev : LkHeapLeOn (HeapReach H_real (rcSupp (fun x => (msLocRc dyn cs R_pin ngPfx x +
      R_ext x) + rcFull cfg.R_env R x))) H_real H0 :=
    fun p o hr hp => ⟨o, hSub.2.2.2 p o hr hp, rfl, rfl, rfl, rfl⟩
  have hchH0 : LiveLctxChainMemSafe H0 nodes dyn.head := by
    have hrHead : HeapReach H_real (rcSupp (fun x => (msLocRc dyn cs R_pin ngPfx x + R_ext x) +
        rcFull cfg.R_env R x)) dyn.head :=
      TwoZoneReach.root (by unfold rcSupp msLocRc rcUnit; simp; omega)
    exact liveLctxChainMemSafe_mono_on hLeRev (heapClosed_reach H_real _) hrHead hch
  have hchMask : LiveLctxChainMemSafe (lkHeapMaskTwoZone H0) nodes dyn.head :=
    liveLctxChainMemSafe_mask_iff.mpr hchH0
  unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmem
  refine ⟨dyn.head, dyn.numIdx, _, by fperm hmem, ⟨nodes, hchMask⟩, ?_⟩
  intro H' R' d' k' m' hst hm'
  rcases hm' with ⟨H0', ⟨mF', mExt', mEnv', H_real', dyn', cs', R_pin', R_ext', A_ext', ngPfx',
    ngIdx', pfxNm', _, hmF', hAF', hFr', hmExt', hmEnv', hRaw', hSub', hdjRE', hdjRC', hdjEC',
    hdjBA', hwf', hnd', hmd', hmpz', hmpzLe', hcsSz', hrc', hLive', hcsWf', hfl',
    herr0', hd1', hd2', hd3', _, _, hlp', hng', hngIdx', hmem'⟩, rfl⟩
  unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem at hmem'
  rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmem'
  refine ⟨dyn'.head, dyn'.numIdx, _, by fperm hmem', fun m'' hm'' => ?_⟩
  have hSsh : HeapReach (lkHeapMaskTwoZone H0)
      (rcSupp (rcFull cfg.R_env (rcAdd1 (fun _ => 0) dyn.head))) dyn.head :=
    TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp)
  have hchMask' : LiveLctxChainMemSafe (lkHeapMaskTwoZone H0') nodes dyn.head :=
    liveLctxChainMemSafe_mono_on hst (heapClosed_reach _ _) hSsh hchMask
  have hch' : LiveLctxChainMemSafe H_real' nodes dyn.head :=
    liveLctxChainMemSafe_mono_on (lkHeapStrictSub_le hSub').to_on (fun _ _ _ _ => trivial) trivial
      (liveLctxChainMemSafe_mask_iff.mp hchMask')
  let dyn'' : SfTcDyn := { dyn' with head := dyn.head, numIdx := dyn.numIdx }
  have hRcEq : (fun p => (msLocRc dyn'' cs' R_pin' ngPfx' p + R_ext' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn'.head) p) =
      fun p => (msLocRc dyn' cs' R_pin' ngPfx' p + R_ext' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn.head) p := by
    funext p; dsimp only [msLocRc, dyn'', diagRc]
    by_cases h1 : p = dyn.head <;> by_cases h2 : p = dyn'.head <;>
      simp only [rcUnit, rcFull, rcAdd1, h1, h2, ↓reduceIte] <;> omega
  exact ⟨H0', ⟨mF', mExt', mEnv', H_real', dyn'', cs', R_pin', R_ext', A_ext', ngPfx', ngIdx',
    pfxNm', nodes, hmF', hAF', hFr', hmExt', hmEnv', hRaw', by rw [hRcEq]; exact hSub',
    hdjRE', hdjRC', hdjEC', hdjBA', hwf', hnd', hmd', hmpz', hmpzLe', hcsSz',
    by rw [hRcEq]; exact hrc', by rw [hRcEq]; exact hLive', hcsWf', hfl', herr0', hd1', hd2', hd3',
    hlen, hch', hlp', hng', hngIdx',
    by unfold msTcFixedMem lkTypeCheckerMem lkLocalCtxMem; dsimp only [dyn'']
       rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]; fperm hm''⟩, rfl⟩

private theorem msReachClean_inv_objVec_wr64 {cfg : SfTcMemSafeCfg} {rawBase extInv H R A_base
    F_base A F data sz cap capB ptrs d k m} (o : BitVec 64)
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F) (hlt : sz.toNat < cap.toNat)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ old R1, (cell64 (data + sz * 8#64) old ⋆ R1) m ∧
      ∀ m', (cell64 (data + sz * 8#64) o ⋆ R1) m' →
        ∃ A' F', ObjVecTok A_base F_base data (sz + 1#64) cap capB (ptrs ++ [o]) A' F' ∧
          SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A' F' d k m' := by
  rcases htok with ⟨hsz, hleCap, hcapMax, h0, hne⟩
  have hdata0 : data ≠ 0#64 := fun h => by
    have ⟨_, hcap0, _⟩ := h0 h; rw [hcap0] at hlt; simp at hlt
  obtain ⟨hcap0, hNone, hcapB, hcapB64, hcap16, rfl, rfl⟩ := hne hdata0
  rcases hm with ⟨H0, ⟨mVF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm,
    nodes, hVF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, hmem⟩, rfl⟩
  let A_b := allocMapUnion rawBase (allocMapUnion A_ext cs.bufLive)
  have hmulEq : data + sz * 8#64 = data + BitVec.ofNat 64 (8 * ptrs.length) := by
    congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hmulNext : data + BitVec.ofNat 64 (8 * ptrs.length) + 8#64 =
      data + BitVec.ofNat 64 (8 * (ptrs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
    omega
  let CoreP : Mem 64 → Prop :=
    LkTwoZoneExtInv cfg.rt H_real LkPersistMap.empty (allocMapUnion A_b (A_base.insert data capB)) ⋆
      msTcFixedMem cfg dyn ngPfx ngIdx ⋆ cs.mem cfg.st ⋆ Eq mEnv ⋆ Eq mExt
  obtain ⟨mCore, mVF', hmEq0, hdCV, hmCore, rfl⟩ := sep_iff.mp (by
    dsimp only [CoreP, A_b]; fperm hmem : (CoreP ⋆ Eq mVF) m)
  have hVFsp : (region (data + BitVec.ofNat 64 (8 * ptrs.length)) 8 ⋆
      (region (data + BitVec.ofNat 64 (8 * ptrs.length) + 8#64) (capB - 8 * ptrs.length - 8) ⋆
       array64 data ptrs ⋆ F_base)) mVF := by
    unfold u64VecMem at hVF
    have h1 := sep_mono (P := region (data + BitVec.ofNat 64 (8 * ptrs.length))
        (capB - 8 * ptrs.length))
      (fun _ hr => by
        have hsp := region_split (a := data + BitVec.ofNat 64 (8 * ptrs.length))
          (n1 := 8) (n2 := capB - 8 * ptrs.length - 8) (by omega)
        rw [show 8 + (capB - 8 * ptrs.length - 8) = capB - 8 * ptrs.length by omega] at hsp
        rw [hsp] at hr; exact hr) (by fperm hVF)
    fperm h1
  obtain ⟨old, hmCellVF⟩ := sep_region8_to_cell64 hVFsp
  obtain ⟨mOld, mRestVF, hEqVF, hdOR, hmOld, hmRestVF⟩ := sep_iff.mp hmCellVF
  have hmCellAll : (cell64 (data + sz * 8#64) old ⋆ (Eq mCore ⋆ Eq mRestVF)) m := by
    rw [hmulEq]
    have h1 : (Eq mCore ⋆ (Eq mOld ⋆ Eq mRestVF)) m :=
      sep_iff.mpr ⟨mCore, mVF, hmEq0, hdCV, rfl, sep_iff.mpr ⟨mOld, mRestVF, hEqVF, hdOR, rfl, rfl⟩⟩
    exact sep_mono (P := Eq mOld) (fun _ h => h ▸ hmOld) (by fperm h1)
  refine ⟨old, Eq mCore ⋆ Eq mRestVF, hmCellAll, fun m' hm' => ?_⟩
  obtain ⟨mCore', mVFNew, hmEq', hdC', rfl, hmVFNew⟩ := sep_iff.mp (by
    fperm hm' : (Eq mCore ⋆ (cell64 (data + sz * 8#64) o ⋆ Eq mRestVF)) m')
  obtain ⟨mNew, mRestVF', hVFNewEq, hdNR, hmNew, rfl⟩ := sep_iff.mp hmVFNew
  have hdomCell : ∀ q, q ∈ mOld ↔ q ∈ mNew := fun q => by
    rw [hmulEq] at hmNew
    have h1 : mOld =
        (scalarToBytes i64 old).At (data + BitVec.ofNat 64 (8 * ptrs.length)) := hmOld.symm
    have h2 : mNew =
        (scalarToBytes i64 o).At (data + BitVec.ofNat 64 (8 * ptrs.length)) := hmNew.symm
    rw [h1, h2, mem_At_iff, mem_At_iff, scalarToBytes_length, scalarToBytes_length]
  have hdomVF : ∀ q, q ∈ mVF ↔ q ∈ mVFNew := fun q => by
    rw [← hEqVF, ← hVFNewEq]
    change q ∈ mOld ∪ mRestVF ↔ q ∈ mNew ∪ mRestVF
    simp only [Std.ExtHashMap.mem_union_iff, hdomCell q]
  have hVFNew : (u64VecMem data capB (ptrs ++ [o]) ⋆ F_base) mVFNew := by
    have hmNew' : cell64 (data + BitVec.ofNat 64 (8 * ptrs.length)) o mNew := hmulEq ▸ hmNew
    have h0 := sep_iff.mpr ⟨mNew, mRestVF, hVFNewEq, hdNR, hmNew', hmRestVF⟩
    unfold u64VecMem; simp only [List.length_append, List.length_singleton,
      array64_append, array64, sep_emp, ← hmulNext]
    rw [show capB - 8 * (ptrs.length + 1) = capB - 8 * ptrs.length - 8 by omega]; fperm h0
  have hAFNew : AllocFramedIn (A_base.insert data capB) mVFNew := allocFramedIn_dom_eq hdomVF hAF
  have hsz1 : (sz + 1#64).toNat = ptrs.length + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨A_base.insert data capB, u64VecMem data capB (ptrs ++ [o]) ⋆ F_base,
    ⟨by simp [hsz1], by omega, hcapMax, fun h => absurd h hdata0,
     fun _ => ⟨hcap0, hNone, hcapB, hcapB64, hcap16, rfl, rfl⟩⟩,
    H0, ⟨mVFNew, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
     hVFNew, hAFNew, allocFramedIn_to_extFramed hAFNew, hmExt, hmEnv, hRaw, hSub,
     hdisjRE, hdisjRC, hdisjEC, hdisjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc,
     hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngIdx, ?_⟩, rfl⟩
  have hFull : (CoreP ⋆ Eq mVFNew) m' := sep_iff.mpr ⟨mCore, mVFNew, hmEq', hdC', hmCore, rfl⟩
  dsimp only [CoreP, A_b] at hFull; fperm hFull

private theorem msReachClean_inv_objVec_swap {cfg : SfTcMemSafeCfg} {rawBase extInv H R A0 F0 A1 F1
    A2 F2 d1 s1 c1 b1 p1 d2 s2 c2 b2 p2 d k m}
    (ht1 : ObjVecTok A0 F0 d1 s1 c1 b1 p1 A1 F1)
    (ht2 : ObjVecTok A1 F1 d2 s2 c2 b2 p2 A2 F2)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A2 F2 d k m) :
    ∃ A1' F1' A2' F2',
      ObjVecTok A0 F0 d2 s2 c2 b2 p2 A1' F1' ∧
      ObjVecTok A1' F1' d1 s1 c1 b1 p1 A2' F2' ∧
      SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A2' F2' d k m := by
  by_cases h1 : d1 = 0#64
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht1.2.2.2.1 h1
    exact ⟨A2, F2, A2, F2, ht2,
      ⟨ht1.1, ht1.2.1, ht1.2.2.1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
       fun h => absurd h1 h⟩, hm⟩
  · by_cases h2 : d2 = 0#64
    · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := ht2.2.2.2.1 h2
      exact ⟨A0, F0, A2, F2,
        ⟨ht2.1, ht2.2.1, ht2.2.2.1, fun _ => ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩,
         fun h => absurd h2 h⟩, ht1, hm⟩
    · obtain ⟨hc1, hN1, hb1, hb1_64, hb1_16, rfl, rfl⟩ := ht1.2.2.2.2 h1
      obtain ⟨hc2, hN2, hb2, hb2_64, hb2_16, rfl, rfl⟩ := ht2.2.2.2.2 h2
      have hne : d2 ≠ d1 := fun heq => by subst heq; simp [AllocMap.insert] at hN2
      have hN20 : A0 d2 = none := by rwa [AllocMap.insert_ne _ hne] at hN2
      have hN12 : (A0.insert d2 b2) d1 = none := by rw [AllocMap.insert_ne _ hne.symm]; exact hN1
      have hAeq : (A0.insert d1 b1).insert d2 b2 = (A0.insert d2 b2).insert d1 b1 := by
        funext q; by_cases q1 : q = d1 <;> by_cases q2 : q = d2
        · subst q1; exact absurd q2.symm hne
        · subst q1; simp [AllocMap.insert, q2]
        · subst q2; simp [AllocMap.insert, q1]
        · simp [AllocMap.insert, q1, q2]
      refine ⟨A0.insert d2 b2, u64VecMem d2 b2 p2 ⋆ F0, (A0.insert d2 b2).insert d1 b1,
        u64VecMem d1 b1 p1 ⋆ (u64VecMem d2 b2 p2 ⋆ F0),
        ⟨ht2.1, ht2.2.1, ht2.2.2.1, fun h => absurd h h2,
         fun _ => ⟨hc2, hN20, hb2, hb2_64, hb2_16, rfl, rfl⟩⟩,
        ⟨ht1.1, ht1.2.1, ht1.2.2.1, fun h => absurd h h1,
         fun _ => ⟨hc1, hN12, hb1, hb1_64, hb1_16, rfl, rfl⟩⟩, ?_⟩
      rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx,
        pfxNm, nodes, hF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
        hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩, rfl⟩
      rw [hAeq] at hAF hFr hdisjBA hmem
      exact ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, R_pin, R_ext, A_ext, ngPfx, ngIdx, pfxNm, nodes,
        by fperm hF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdisjRE, hdisjRC, hdisjEC, hdisjBA,
        hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
        hd3, hlen, hch, hlp, hng, hngIdx, hmem⟩, rfl⟩

private theorem msReachClean_ctorGet_expr_ok {cfg : SfTcMemSafeCfg} {rawBase extInv Ψ H R A F d k
    e eE i m} {Q : Post [i64]}
    (hSpec : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_ctor_get" lkCtorGetSpec)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m)
    (he : LiveExprIn H e eE) (_hRe : RcReachMs cfg.R_env R H e)
    (hi : (i = 0#32 ∧ (∃ uE, eE = .sort uE)) ∨ (i = 0#32 ∧ (∃ l, eE = .lit l)) ∨
      (i = 0#32 ∧ (∃ f a, eE = .app f a)) ∨ (i = 1#32 ∧ (∃ f a, eE = .app f a)) ∨
      (i = 0#32 ∧ (∃ nm us, eE = .const nm us)) ∨ (i = 1#32 ∧ (∃ nm us, eE = .const nm us)) ∨
      (i = 0#32 ∧ (∃ nm d b bi, eE = .lam nm d b bi)) ∨
      (i = 1#32 ∧ (∃ nm d b bi, eE = .lam nm d b bi)) ∨
      (i = 2#32 ∧ (∃ nm d b bi, eE = .lam nm d b bi)) ∨
      (i = 0#32 ∧ (∃ nm d b bi, eE = .forallE nm d b bi)) ∨
      (i = 1#32 ∧ (∃ nm d b bi, eE = .forallE nm d b bi)) ∨
      (i = 2#32 ∧ (∃ nm d b bi, eE = .forallE nm d b bi)) ∨
      (i = 0#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
      (i = 1#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
      (i = 2#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
      (i = 3#32 ∧ (∃ nm t v b nd, eE = .letE nm t v b nd)) ∨
      (i = 1#32 ∧ (∃ md ch, eE = .mdata md ch)) ∨
      (i = 0#32 ∧ (∃ sn idx pe, eE = .proj sn idx pe)) ∨
      (i = 1#32 ∧ (∃ sn idx pe, eE = .proj sn idx pe)) ∨
      (i = 2#32 ∧ (∃ sn idx pe, eE = .proj sn idx pe)))
    (hQ : ∀ r, (∀ R', RcReachMs cfg.R_env R' H e → RcReachMs cfg.R_env R' H r) →
      (∀ uE, i = 0#32 → eE = .sort uE → LiveLevelIn H r uE) →
      (∀ l, i = 0#32 → eE = .lit l → LiveLitIn H r l) →
      (∀ f a, i = 0#32 → eE = .app f a → LiveExprIn H r f) →
      (∀ f a, i = 1#32 → eE = .app f a → LiveExprIn H r a) →
      (∀ nm us, i = 0#32 → eE = .const nm us → LiveNameIn H r nm) →
      (∀ nm us, i = 1#32 → eE = .const nm us → LiveLevelsIn H r us) →
      (∀ nm d b bi, i = 0#32 → eE = .lam nm d b bi → LiveNameIn H r nm) →
      (∀ nm d b bi, i = 1#32 → eE = .lam nm d b bi → LiveExprIn H r d) →
      (∀ nm d b bi, i = 2#32 → eE = .lam nm d b bi → LiveExprIn H r b) →
      (∀ nm d b bi, i = 0#32 → eE = .forallE nm d b bi → LiveNameIn H r nm) →
      (∀ nm d b bi, i = 1#32 → eE = .forallE nm d b bi → LiveExprIn H r d) →
      (∀ nm d b bi, i = 2#32 → eE = .forallE nm d b bi → LiveExprIn H r b) →
      (∀ nm t v b nd, i = 0#32 → eE = .letE nm t v b nd → LiveNameIn H r nm) →
      (∀ nm t v b nd, i = 1#32 → eE = .letE nm t v b nd → LiveExprIn H r t) →
      (∀ nm t v b nd, i = 2#32 → eE = .letE nm t v b nd → LiveExprIn H r v) →
      (∀ nm t v b nd, i = 3#32 → eE = .letE nm t v b nd → LiveExprIn H r b) →
      (∀ md ch, i = 1#32 → eE = .mdata md ch → LiveExprIn H r ch) →
      (∀ sn idx pe, i = 0#32 → eE = .proj sn idx pe → LiveNameIn H r sn) →
      (∀ sn idx pe, i = 1#32 → eE = .proj sn idx pe → LiveNatIn H r idx) →
      (∀ sn idx pe, i = 2#32 → eE = .proj sn idx pe → LiveExprIn H r pe) → Q (r, ()) m) :
    sfMpzBoundLeCompiledEnv Ψ "lk_ctor_get" [i64, i32] [i64] (e, i, ()) m Q
      (fun _ _ _ _ => False) := by
  rcases hm with ⟨H0, hm0, rfl⟩
  have he0 : LiveExprIn H0 e eE := liveExprIn_mask_iff.mp he
  apply hSpec; dsimp only [lkCtorGetSpec]
  have go : ∀ {tag objs sc} (hc : LkTwoZoneCtor H0 LkPersistMap.empty e tag objs sc)
      (hlt : i.toNat < objs.length) (hOff : i.setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * i.toNat)),
      Q (objs[i.toNat]'hlt, ()) m →
      ∃ v R0, (cell64 (e + 8#64 + (i.setWidth 64 <<< 3)) v ⋆ R0) m ∧ Q (v, ()) m := by
    intro tag objs sc hc hlt hOff hq
    obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
    obtain ⟨R0, hR0⟩ := hf i.toNat hlt
    exact ⟨objs[i.toNat]'hlt, R0, hOff ▸ hR0, hq⟩
  have hChild : ∀ {tag objs sc} (hc : LkTwoZoneCtor H0 LkPersistMap.empty e tag objs sc)
      {r} (hmem : r ∈ objs) (R' : BitVec 64 → Nat),
      RcReachMs cfg.R_env R' (lkHeapMaskTwoZone H0) e →
      RcReachMs cfg.R_env R' (lkHeapMaskTwoZone H0) r :=
    fun {tag objs sc} hc {r} hmem R' hr => rcReachMs_mask_iff.mpr
      (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hr) hc hmem)
  rcases hi with ⟨rfl, _, rfl⟩ | ⟨rfl, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, _, rfl⟩ |
    ⟨rfl, _, _, _, _, _, rfl⟩ | ⟨rfl, _, _, _, _, _, rfl⟩ | ⟨rfl, _, _, rfl⟩ |
    ⟨rfl, _, _, _, rfl⟩ | ⟨rfl, _, _, _, rfl⟩ | ⟨rfl, _, _, _, rfl⟩
  all_goals first
    | (rcases he0 with ⟨p0, hc, h0, _⟩
       exact go hc (by simp) (by decide) (hQ p0 (hChild hc (by simp))
         (by rintro _ _ he; cases he; exact liveLevelIn_mask_iff.mpr h0)
         (by rintro _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)
         (by rintro _ _ _ _ he; cases he)))
    | (rcases he0 with ⟨p0, hc, h0⟩
       exact go hc (by simp) (by decide) (hQ p0 (hChild hc (by simp))
         (by rintro _ _ he; cases he)
         (by rintro _ _ he; cases he; exact liveLitIn_mask_iff.mpr h0)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)
         (by rintro _ _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)))
    | (rcases he0 with ⟨p0, p1, hc, h0, h1, _⟩
       exact go hc (by simp) (by decide) (hQ _ (hChild hc (by simp))
         (by rintro _ _ he; cases he) (by rintro _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact liveNameIn_mask_iff.mpr h0)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact liveLvlsIn_mask_iff.mpr h1)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)
         (by rintro _ _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)))
    | (rcases he0 with ⟨p0, p1, hc, h0, h1⟩
       exact go hc (by simp) (by decide) (hQ _ (hChild hc (by simp))
         (by rintro _ _ he; cases he) (by rintro _ _ he; cases he)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h0)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h1)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h1)
         (by rintro _ _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)
         (by rintro _ _ _ _ he; cases he)))
    | (rcases he0 with ⟨p0, p1, p2, hc, h0, h1, h2⟩
       exact go hc (by simp) (by decide) (hQ _ (hChild hc (by simp))
         (by rintro _ _ he; cases he) (by rintro _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact liveNameIn_mask_iff.mpr h0)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h1)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h2)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact liveNameIn_mask_iff.mpr h0)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h1)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h2)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ hi he; cases hi <;> cases he <;> exact liveNameIn_mask_iff.mpr h0)
         (by rintro _ _ _ hi he; cases hi <;> cases he <;> exact liveNatIn_mask_iff.mpr h1)
         (by rintro _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h2)))
    | (rcases he0 with ⟨p0, p1, p2, p3, hc, h0, h1, h2, h3⟩
       exact go hc (by simp) (by decide) (hQ _ (hChild hc (by simp))
         (by rintro _ _ he; cases he) (by rintro _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ he; cases he) (by rintro _ _ _ _ _ he; cases he)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact liveNameIn_mask_iff.mpr h0)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h1)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h2)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact liveExprIn_mask_iff.mpr h3)
         (by rintro _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)
         (by rintro _ _ _ _ he; cases he) (by rintro _ _ _ _ he; cases he)))

private theorem msReachClean_inv_ptrs {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    (∃ R1, (cell64 cfg.tc cfg.st ⋆ R1) m) ∧ (∃ R2, (cell64 cfg.st cfg.rt ⋆ R2) m) ∧
    (∃ R3, (cell64 (cfg.st + 8#64) cfg.pool ⋆ R3) m) ∧
    (∃ envP R4, (cell64 (cfg.st + 16#64) envP ⋆ R4) m ∧ envP ≠ 0#64) := by
  rcases hm with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩,
    ⟨cfg.envP, _, by fperm hmem, cfg.envPNe⟩⟩

private theorem msReachClean_inv_natDepth {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ nd R1, (cell (t := i32) (cfg.tc + 76#64) nd ⋆ R1) m ∧
      ∀ nd' m', (cell (t := i32) (cfg.tc + 76#64) nd' ⋆ R1) m' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m' := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF, hAF,
    hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngI, hmem⟩, rfl⟩
  have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
  unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem; rw [h76] at hmem
  refine ⟨dyn.pad, _, by fperm hmem, fun nd' m' hm' =>
    ⟨H0, ⟨mF, mExt, mEnv, H_real, { dyn with pad := nd' }, cs, Rp, Re, Ae, ngP, ngI, pfx, nds,
     hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
     hd3, hlen, hch, hlp, hng, hngI, ?_⟩, rfl⟩⟩
  unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem; rw [h76]; fperm hm'

private theorem msReachClean_inv_eager {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ v R1, (cell (t := i32) (cfg.tc + 36#64) v ⋆ R1) m ∧
      ∀ v' m', (cell (t := i32) (cfg.tc + 36#64) v' ⋆ R1) m' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m' := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF, hAF,
    hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngI, hmem⟩, rfl⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨dyn.er, _, by fperm hmem, fun v m' hm' =>
    ⟨H0, ⟨mF, mExt, mEnv, H_real, { dyn with er := v }, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF,
     hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
     hlen, hch, hlp, hng, hngI, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩, rfl⟩⟩

private theorem msReachClean_inv_fuel {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ fl R1, (cell64 (cfg.tc + 64#64) fl ⋆ R1) m ∧ fl.toNat ≤ k ∧
      (fl ≠ 0#64 → ∀ m', (cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R1) m' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d (fl.toNat - 1) m') := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF, hAF,
    hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngI, hmem⟩, rfl⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨dyn.fl, _, by fperm hmem, hfl, fun hne m' hm' => ?_⟩
  have hflPos : 1 ≤ dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have hflSub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hflPos)]; rfl
  exact ⟨H0, ⟨mF, mExt, mEnv, H_real, { dyn with fl := dyn.fl - 1#64 }, cs, Rp, Re, Ae, ngP, ngI,
    pfx, nds, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    by rw [hflSub]; exact Nat.le_refl _, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngI,
    by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩, rfl⟩

private theorem msReachClean_inv_rec {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ recD maxRecD fl R1,
      (cell64 (cfg.tc + 48#64) recD ⋆ cell64 (cfg.tc + 56#64) maxRecD ⋆
       cell64 (cfg.tc + 64#64) fl ⋆ R1) m ∧ fl.toNat ≤ k ∧
      (recD.ult maxRecD = true → fl ≠ 0#64 → ∀ m',
        (cell64 (cfg.tc + 48#64) (recD + 1#64) ⋆ cell64 (cfg.tc + 56#64) maxRecD ⋆
         cell64 (cfg.tc + 64#64) (fl - 1#64) ⋆ R1) m' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d (fl.toNat - 1) m') := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF, hAF,
    hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngI, hmem⟩, rfl⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by fperm hmem, hfl, fun _ hne m' hm' => ?_⟩
  have hflPos : 1 ≤ dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
  have hflSub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hflPos)]; rfl
  exact ⟨H0, ⟨mF, mExt, mEnv, H_real, { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 },
    cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC,
    hdjEC, hdjBA, hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf,
    by rw [hflSub]; exact Nat.le_refl _, herr0, hd1, hd2, hd3, hlen, hch, hlp,
    hng, hngI, by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩, rfl⟩

private theorem msReachClean_inv_rec_exit {cfg : SfTcMemSafeCfg} {rawBase extInv H R A F d k m}
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) :
    ∃ recD R1, (cell64 (cfg.tc + 48#64) recD ⋆ R1) m ∧
      ∀ m', (cell64 (cfg.tc + 48#64) (recD - 1#64) ⋆ R1) m' →
        SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m' := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hmF, hAF,
    hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngI, hmem⟩, rfl⟩
  unfold msTcFixedMem lkTypeCheckerMem at hmem
  exact ⟨dyn.recD, _, by fperm hmem, fun m' hm' =>
    ⟨H0, ⟨mF, mExt, mEnv, H_real, { dyn with recD := dyn.recD - 1#64 }, cs, Rp, Re, Ae, ngP, ngI,
     pfx, nds, hmF, hAF, hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
     hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0,
     hd1, hd2, hd3, hlen, hch, hlp, hng, hngI,
     by unfold msTcFixedMem lkTypeCheckerMem; fperm hm'⟩, rfl⟩⟩

private theorem msReachClean_tag_expr_ok {cfg : SfTcMemSafeCfg} {rawBase extInv Ψ H R A F d k e eE
    m} {Q : Post [i32]} (hTag : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_obj_tag" lkObjTagSpec)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) (he : LiveExprIn H e eE)
    (hQ : ∀ t : BitVec 32,
      (t = 0#32 → ∃ idx, eE = .bvar idx) → (t = 1#32 → ∃ nm, eE = .fvar nm) →
      (t = 2#32 → ∃ nm, eE = .mvar nm) → (t = 3#32 → ∃ u, eE = .sort u) →
      (t = 4#32 → ∃ nm us, eE = .const nm us) → (t = 5#32 → ∃ f a, eE = .app f a) →
      (t = 6#32 → ∃ nm ty b bi, eE = .lam nm ty b bi) →
      (t = 7#32 → ∃ nm ty b bi, eE = .forallE nm ty b bi) →
      (t = 8#32 → ∃ nm ty val b nd, eE = .letE nm ty val b nd) →
      (t = 9#32 → ∃ l, eE = .lit l) → (t = 10#32 → ∃ md b, eE = .mdata md b) →
      (t = 11#32 → ∃ s i st, eE = .proj s i st) →
      ((t = 0#32 ∨ t = 3#32 ∨ t = 2#32 ∨ t = 7#32 ∨ t = 4#32 ∨ t = 6#32 ∨ t = 9#32 ∨
        t = 10#32 ∨ t = 1#32 ∨ t = 11#32 ∨ t = 5#32) ∨
       (∃ nm ty val b nd, eE = .letE nm ty val b nd)) →
      Q (t, ()) m) :
    (sfMpzBoundLeCompiledEnv Ψ) "lk_obj_tag" [i64] [i32] (e, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H0, hm0, rfl⟩
  exact hTag _ _ _ _ (by
    dsimp only [lkObjTagSpec]
    obtain ⟨o, ho, hns, ht⟩ := liveExprIn_hdr_tag_ms (liveExprIn_mask_iff.mp he)
    rw [ite_eq_right (by simp [hns])]
    obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr (msReach_to_liveHeapInv hm0) ho
    have toN : ∀ {n : Nat}, n < 256 → o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n →
        lkExprTag eE = n := fun hn heq => ht ▸ (bv8_sw32_eq_ms o.hdr.tag hn).mp heq
    refine ⟨o.hdr, R0, hR0, hQ (o.hdr.tag.setWidth 32)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'
        exact ⟨_, _, _, _, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'
        exact ⟨_, _, _, _, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'
        exact ⟨_, _, _, _, _, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'; exact ⟨_, _, rfl⟩)
      (fun h => by
        have h' := toN (by decide) h; cases eE <;> simp [lkExprTag] at h'
        exact ⟨_, _, _, rfl⟩)
      (by cases eE with
        | letE nm ty val b nd => exact Or.inr ⟨nm, ty, val, b, nd, rfl⟩
        | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _
        | forallE _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
          exact Or.inl (bv8_sw32_disj11_ms (by simp [ht, lkExprTag])))⟩)

private theorem msReachClean_tag_lit_ok {cfg : SfTcMemSafeCfg} {rawBase extInv Ψ H R A F d k l lit
    m} {Q : Post [i32]} (hTag : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_obj_tag" lkObjTagSpec)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R A F d k m) (hl : LiveLitIn H l lit)
    (hQ : ∀ t : BitVec 32,
      (t = 0#32 → ∃ n, lit = .natVal n) → (t = 1#32 → ∃ s, lit = .strVal s) → Q (t, ()) m) :
    (sfMpzBoundLeCompiledEnv Ψ) "lk_obj_tag" [i64] [i32] (l, ()) m Q (fun _ _ _ _ => False) := by
  rcases hm with ⟨H0, hm0, rfl⟩
  exact hTag _ _ _ _ (by
    dsimp only [lkObjTagSpec]
    have hl0 := liveLitIn_mask_iff.mp hl
    cases lit with
    | natVal n =>
      rcases hl0 with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rw [ite_eq_right (by simp [hns])]
        obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr (msReach_to_liveHeapInv hm0) ho
        have h0 : o.hdr.tag.setWidth 32 = 0#32 :=
          (bv8_sw32_eq_ms o.hdr.tag (by decide)).mpr ht
        exact ⟨o.hdr, R0, hR0, hQ _ (fun _ => ⟨n, rfl⟩) (fun h => by rw [h0] at h; cases h)⟩
      · cases hp
    | strVal s =>
      rcases hl0 with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
      · rw [ite_eq_right (by simp [hns])]
        obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr (msReach_to_liveHeapInv hm0) ho
        have h1 : o.hdr.tag.setWidth 32 = 1#32 :=
          (bv8_sw32_eq_ms o.hdr.tag (by decide)).mpr ht
        exact ⟨o.hdr, R0, hR0, hQ _ (fun h => by rw [h1] at h; cases h) (fun _ => ⟨s, rfl⟩)⟩
      · cases hp)

private theorem msReachClean_inv_buf_swap {cfg : SfTcMemSafeCfg}
    {rawBase extInv H R A F d1 c1 p1 d2 c2 p2 d k m}
    (ht1 : BufTok A d1 c1 p1) (ht2 : BufTok (bufA A d1 c1) d2 c2 p2)
    (hm : SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R (bufA (bufA A d1 c1) d2 c2)
      (bufF d2 c2 p2 (bufF d1 c1 p1 F)) d k m) :
    SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv H R (bufA (bufA A d2 c2) d1 c1)
      (bufF d1 c1 p1 (bufF d2 c2 p2 F)) d k m := by
  rcases hm with ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hF, hAF,
    hFr, hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA,
    hwf, hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
    hch, hlp, hng, hngI, hmem⟩, rfl⟩
  have hAeq := ms_bufA_comm ht1 ht2
  have hF' : bufF d1 c1 p1 (bufF d2 c2 p2 F) mF := by
    unfold bufF at hF ⊢
    by_cases h1 : d1 = 0#64 <;> by_cases h2 : d2 = 0#64 <;>
      simp only [h1, h2, ↓reduceIte] at hF ⊢
    · exact hF
    · exact hF
    · exact hF
    · fperm hF
  rw [hAeq] at hAF hFr hdjBA hmem
  exact ⟨H0, ⟨mF, mExt, mEnv, H_real, dyn, cs, Rp, Re, Ae, ngP, ngI, pfx, nds, hF', hAF, hFr,
    hmExt, hmEnv, hRaw, hSub, hdjRE, hdjRC, hdjEC, hdjBA, hwf,
    hnd, hmd, hmpz, hmpzLe, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
    hlp, hng, hngI, hmem⟩, rfl⟩

local macro "mem_extra_idx" n:num : tactic =>
  `(tactic| (unfold sfMpzBoundLeExtraSpecs
             iterate $n apply List.mem_cons_of_mem
             exact List.mem_cons_self))

public section

/-- **Parametric Part 1/4 (`TcMsInvOps`, ALL `41/41` Fields)** on closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ` over `SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv`! -/
theorem sfMpzBoundLe_invOps_compiled_rawExt (cfg : SfTcMemSafeCfg) (rawBase : AllocMap)
    (extInv : LkHeapMap → (BitVec 64 → Nat) → AllocMap → Mem 64 → Prop)
    (extMono : ∀ {H0 H1 R0 A0 m0}, LkHeapLeOn (HeapReach H0 (rcSupp R0)) H0 H1 →
      extInv H0 R0 A0 m0 → extInv H1 R0 A0 m0)
    (extFramed : ∀ {H0 R0 A0 m0}, extInv H0 R0 A0 m0 → LkExtFramed A0 (Eq m0))
    (Ψ : CodeSpecEnv) :
    TcMsInvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachCleanEx cfg rawBase extInv) (sfMpzBoundLeCompiledEnv Ψ) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
  have hMapFind : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_expr_map_find" lkExprMapFindRcLeSpec :=
    sfMpzBoundLe_lift_extra (by mem_extra_idx 32)
  have hMapIns : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_expr_map_insert"
      (lkExprMapInsertRcLeSpec lkDecExtCoreSpec) :=
    sfMpzBoundLe_lift_extra (by mem_extra_idx 33)
  have hPsetCont : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_expr_pset_contains"
      lkExprPsetContainsRcLeSpec :=
    sfMpzBoundLe_lift_extra (by mem_extra_idx 35)
  have hPsetIns : (sfMpzBoundLeCompiledEnv Ψ).Has "lk_expr_pset_insert"
      lkExprPsetInsertRcLeSpec :=
    sfMpzBoundLe_lift_extra (by mem_extra_idx 36)
  have hMapSlot : ∀ {mp : BitVec 64},
      (mp = cfg.st + 40#64 ∨ mp = cfg.st + 64#64 ∨ mp = cfg.st + 88#64 ∨
       mp = cfg.st + 112#64 ∨ mp = cfg.st + 136#64) →
      ∃ slot : SfCacheSlot, slot.addr cfg.st = mp := by
    intro mp h; rcases h with rfl | rfl | rfl | rfl | rfl
    · exact ⟨.infer, rfl⟩
    · exact ⟨.inferOnly, rfl⟩
    · exact ⟨.whnf, rfl⟩
    · exact ⟨.whnfCore, rfl⟩
    · exact ⟨.unfold, rfl⟩
  have hPsetSlot : ∀ {ps : BitVec 64},
      (ps = cfg.st + 160#64 ∨ ps = cfg.st + 184#64) →
      ∃ slot : SfPsetSlot, slot.addr cfg.st = ps := by
    intro ps h; rcases h with rfl | rfl
    · exact ⟨.defEq, rfl⟩
    · exact ⟨.fail, rfl⟩
  exact
    { inv_mono := fun hle hm => by
        rcases hm with ⟨H0, hm0, rfl⟩; exact ⟨H0, msReach_fuel_le hle hm0, rfl⟩
      inv_wf := fun hm => by
        rcases hm with ⟨H0, hm0, rfl⟩; exact lkHeapMaskTwoZone_wf (msReach_to_heapWf hm0)
      inv_noDangling := fun hm => msReachClean_to_noDangling hm
      inv_live_R := fun {H R A F d k m q} hm hq => by
        rcases hm with ⟨H0, ⟨_, _, _, H_real, dyn, cs, R_pin, R_ext, _, ngPfx, _, _, _, _, _, _,
          _, _, _, hSub, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩, rfl⟩
        have hLiveR : LkLiveObjAtH H_real q := hLive q (by
          unfold rcSupp at hq ⊢; dsimp only; omega)
        rcases hLiveR with h0 | hsc | ⟨o, ho⟩
        · exact Or.inl h0
        · exact Or.inr (Or.inl hsc)
        · have ho0 := hSub.2.2.2 q o (TwoZoneReach.root (by
            unfold rcSupp at hq ⊢; dsimp only; omega)) ho
          exact lkLiveObjAtH_mask_iff.mpr (Or.inr (Or.inr ⟨o, ho0⟩))
      inv_mdata_le := fun hm he => by
        rcases hm with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hSub,
          _, _, _, _, _, _, hmd, _⟩, rfl⟩
        exact (hmd _ _ (liveExprIn_mono (lkHeapStrictSub_le hSub) (liveExprIn_mask_iff.mp he))).1
      inv_ptrs := fun hm => msReachClean_inv_ptrs hm
      inv_err := fun hm => by
        rcases hm with ⟨_, ⟨_, _, _, _, dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
        unfold msTcFixedMem lkTypeCheckerMem lkKernelDiagMem at hmem
        exact ⟨dyn.err, _, by fperm hmem⟩
      inv_natDepth := fun hm => msReachClean_inv_natDepth hm
      inv_defSafety := fun hm => by
        rcases hm with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
        unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨cfg.defSafety, _, by fperm hmem⟩
      inv_natMax := fun hm => by
        rcases hm with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
        unfold msTcFixedMem lkTypeCheckerMem at hmem
        exact ⟨cfg.natMax, _, by fperm hmem, cfg.natMaxLt⟩
      inv_hooks := fun hm => by
        rcases hm with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
        unfold msTcFixedMem lkTypeCheckerMem at hmem; exact ⟨cfg.hooks, _, by fperm hmem⟩
      inv_eager := fun hm => msReachClean_inv_eager hm
      inv_lparams := fun hm hlp hRlp => msReachClean_inv_lparams hm hlp hRlp
      inv_fuel := fun hm => msReachClean_inv_fuel hm
      inv_rec := fun hm => msReachClean_inv_rec hm
      inv_rec_exit := fun hm => msReachClean_inv_rec_exit hm
      inv_lctx_le := fun hm => by
        rcases hm with ⟨_, ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hch, _, _, _, _⟩, _⟩
        exact liveLctxChainMemSafe_len_le hch
      inv_lctx_save := fun hm => msReachClean_inv_lctx_save hm
      inv_bufF_rd64 := fun hm hd0 i hi => by
        rcases hm with ⟨_, ⟨mVF, _, _, _, _, _, _, _, _, _, _, _, _, hVF, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
        rw [bufF, ite_eq_right hd0] at hVF
        have h1 := sep_mono (P := Eq mVF) (fun _ h => h ▸ hVF) (by fperm hmem)
        unfold u64VecMem at h1; exact array64_frame_rd64 (by fperm h1) i hi
      inv_objVec_rd64 := fun {H R A_base F_base A F data sz cap capB ptrs d k m} htok hm i hi => by
        rcases hm with ⟨_, ⟨mVF, _, _, _, _, _, _, _, _, _, _, _, _, hVF, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩, _⟩
        by_cases hd0 : data = 0#64
        · have ⟨_, _, _, hp0, _⟩ := htok.2.2.2.1 hd0; rw [hp0] at hi; cases hi
        · obtain ⟨_, _, _, _, _, _, rfl⟩ := htok.2.2.2.2 hd0
          have h1 := sep_mono (P := Eq mVF) (fun _ h => h ▸ hVF) (by fperm hmem)
          unfold u64VecMem at h1; exact array64_frame_rd64 (by fperm h1) i hi
      inv_objVec_wr64 := fun o htok hlt hm => msReachClean_inv_objVec_wr64 o htok hlt hm
      inv_buf_swap := fun ht1 ht2 hm => msReachClean_inv_buf_swap ht1 ht2 hm
      inv_objVec_swap := fun ht1 ht2 hm => msReachClean_inv_objVec_swap ht1 ht2 hm
      inv_R_eq := fun hEq hm => by
        rcases hm with ⟨H0, hm0, rfl⟩; exact ⟨H0, hEq ▸ hm0, rfl⟩
      inv_rcAdd1_scalar := fun hsc hm => by
        rcases hm with ⟨H0, hm0, rfl⟩; exact ⟨H0, msReach_rcAdd1_scalar (Or.inr hsc) hm0, rfl⟩
      inc_ok := fun hm ho hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hRtCore.inc_has _ _ _ _
          (msReach_lk_inc_spec hm0 (fun hle h => extMono hle h) (lkLiveObjAtH_mask_iff.mp ho)
            fun H0' m' hext hm0' =>
              hQ (lkHeapMaskTwoZone H0') m' (lkHeapExt_mask hext) ⟨H0', hm0', rfl⟩)
      dec_scalar_ok := fun hm hQ =>
        sfMpzBoundLe_lift_asm hC.hDecExt _ _ _ _
          (Or.inl (Or.inr (by
            dsimp only [lkDecNonFreeSpec]
            rw [ite_eq_left (Or.inr (by decide))]
            exact hQ (0#32, ()) _ hm)))
      dec_ok := fun hm hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hDecExt _ _ _ _
          (msReach_lk_dec_spec hm0 (fun hle h => extMono hle h) (fun h => extFramed h)
            fun r H0' m' hst hm0' =>
              hQ (r, ()) (lkHeapMaskTwoZone H0') m' (msStep_mask hst) ⟨H0', hm0', rfl⟩)
      setErr_ok := fun hm hc he1 he2 hnm hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hLower.hSetErr _ _ _ _
          (msReach_setErr_spec hm0 (fun hle h => extMono hle h) hc (lkLiveObjAtH_mask_iff.mp he1)
            (lkLiveObjAtH_mask_iff.mp he2) (lkLiveObjAtH_mask_iff.mp hnm) fun H0' m' hext hm0' =>
              hQ (lkHeapMaskTwoZone H0') m' (lkHeapExt_mask hext) ⟨H0', hm0', rfl⟩)
      syncEnv_ok := fun hm hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hLower.hSyncEnv _ _ _ _
          (msReach_syncEnv_spec hm0 (hQ _ ⟨H0, hm0, rfl⟩))
      box_ok := fun {H R A F d k n m Q} _ hQ =>
        sfMpzBoundLe_lift_asm hC.hRtCore.box_has _ _ _ _ (by
          dsimp only [lkBoxSpec]
          have hle : n.toNat % 2 ^ 63 ≤ lkMaxSmallNat := by unfold lkMaxSmallNat; omega
          have hEq : lkBox (BitVec.ofNat 64 (n.toNat % 2 ^ 63)) = lkBox n := by
            unfold lkBox; apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat,
              Nat.shiftLeft_eq, Nat.pow_one]
            have hlt := n.isLt
            have h1 : n.toNat % 2 ^ 63 % 2 ^ 64 * 2 % 2 ^ 64 = n.toNat * 2 % 2 ^ 64 := by omega
            rw [h1]
          have hsc : isTaggedScalar (lkBox n) = true := by
            unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
            intro h; have h0 := congrArg (fun x => x.getLsbD 0) h; simp at h0
          exact hQ (lkBox n) (Or.inl (Or.inl ⟨hle, hEq.symm⟩)) hsc)
      tag_expr_ok := fun hm he hQ =>
        msReachClean_tag_expr_ok (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has) hm he hQ
      tag_lit_ok := fun hm hl hQ =>
        msReachClean_tag_lit_ok (sfMpzBoundLe_lift_asm hC.hRtCore.tag_has) hm hl hQ
      ctorGet_expr_ok := fun hm he hRe hi hQ =>
        msReachClean_ctorGet_expr_ok (sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has) hm he hRe hi hQ
      ctorGet_litNat_ok := fun hm hl hRl hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _ (by
          dsimp only [lkCtorGetSpec]; rcases liveLitIn_mask_iff.mp hl with ⟨np, hc, hnp⟩
          obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
          obtain ⟨R0, hR0⟩ := hf 0 (by simp)
          exact ⟨np, R0, by
            rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) by decide]
            exact hR0, hQ np (rcReachMs_mask_iff.mpr
              (rcReachMs_child_ctor (rcReachMs_mask_iff.mp hRl) hc (by simp)))
              (liveNatIn_mask_iff.mpr hnp)⟩)
      ctorGet_fvar_ok := fun hm he _ hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _ (by
          dsimp only [lkCtorGetSpec]; rcases liveExprIn_mask_iff.mp he with ⟨np, hc, hnp⟩
          obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
          obtain ⟨R0, hR0⟩ := hf 0 (by simp)
          exact ⟨np, R0, by
            rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) by decide]
            exact hR0, hQ np (liveNameIn_mask_iff.mpr hnp)⟩)
      ctorGet_lctxType_ok := fun hm hdecl hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        exact sfMpzBoundLe_lift_asm hC.hRtCore.ctorGet_has _ _ _ _ (by
          dsimp only [lkCtorGetSpec]
          rcases liveLctxEntryMemSafe_mask_iff.mp hdecl with
              ⟨_, _, _, typ, _, _, tyE, _, hc, _, _, _, hty⟩ |
              ⟨_, _, _, typ, _, _, _, tyE, _, hc, _, _, _, hty, _⟩
          · obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
            obtain ⟨R0, hR0⟩ := hf 3 (by simp)
            exact ⟨typ, R0, by
              rw [show (3#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide]
              exact hR0, hQ typ tyE (liveExprIn_mask_iff.mpr hty)⟩
          · obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (msReach_to_liveHeapInv hm0) hc
            obtain ⟨R0, hR0⟩ := hf 3 (by simp)
            exact ⟨typ, R0, by
              rw [show (3#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide]
              exact hR0, hQ typ tyE (liveExprIn_mask_iff.mpr hty)⟩)
      mapFind_ok := fun hm hmp he _ hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        obtain ⟨slot, rfl⟩ := hMapSlot hmp
        exact hMapFind _ _ _ _ (msReach_mapFind_spec hm0 (liveExprIn_mask_iff.mp he)
          fun hit m' hm0' hres => hQ hit m' ⟨H0, hm0', rfl⟩ fun h0 h2 =>
            let ⟨rE, hrE⟩ := hres h0 h2; ⟨rE, liveExprIn_mask_iff.mpr hrE⟩)
      mapInsert_ok := fun hm hmp hk _ hv _ hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        obtain ⟨slot, rfl⟩ := hMapSlot hmp
        exact hMapIns _ _ _ _ (msReach_mapInsert_spec hm0 (fun hle h => extMono hle h)
          (fun h => extFramed h) (liveExprIn_mask_iff.mp hk) (liveExprIn_mask_iff.mp hv)
          fun r H0' m' hst hm0' =>
            hQ r (lkHeapMaskTwoZone H0') m' (msStep_mask hst) ⟨H0', hm0', rfl⟩)
      psetContains_ok := fun hm hps ha hb hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        obtain ⟨slot, rfl⟩ := hPsetSlot hps
        exact hPsetCont _ _ _ _ (msReach_psetContains_spec hm0 (liveExprIn_mask_iff.mp ha)
          (liveExprIn_mask_iff.mp hb) fun r m' hm0' => hQ r m' ⟨H0, hm0', rfl⟩)
      psetInsert_ok := fun hm hps ha _ hb _ hQ => by
        rcases hm with ⟨H0, hm0, rfl⟩
        obtain ⟨slot, rfl⟩ := hPsetSlot hps
        exact hPsetIns _ _ _ _ (msReach_psetInsert_spec hm0 (fun hle h => extMono hle h)
          (liveExprIn_mask_iff.mp ha) (liveExprIn_mask_iff.mp hb) fun r H0' m' hst hm0' =>
            hQ r (lkHeapMaskTwoZone H0') m' (msStep_mask hst) ⟨H0', hm0', rfl⟩) }

/-- **Complete Part 1/4 (`TcMsInvOps`, ALL `41/41` Fields)** on closed zero-mock
`sfMpzBoundLeCompiledEnv Ψ` over `SfTcMemSafeInvAtMemReachClean cfg Ψ`! -/
theorem sfMpzBoundLe_invOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    TcMsInvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMemReachClean cfg Ψ) (sfMpzBoundLeCompiledEnv Ψ) :=
  sfMpzBoundLe_invOps_compiled_rawExt cfg AllocMap.empty (sfDefaultHooksExtInv cfg Ψ)
    (fun hle h => sfDefaultHooksExtInv_mono hle h) (fun h => sfDefaultHooksExtInv_framed h) Ψ

end

-- Direct `#assert_std3` on 100% of public declarations!
#assert_std3 sfMpzBoundLe_invOps_compiled_rawExt
#assert_std3 sfMpzBoundLe_invOps_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLePart1
