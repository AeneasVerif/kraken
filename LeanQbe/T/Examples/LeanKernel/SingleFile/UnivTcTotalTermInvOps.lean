/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCache
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E5 Total Memory-Safety `TcMsInvOps` Discharge (`SingleFile/UnivTcTotalTermInvOps`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) complete discharge of
Part 1/4 of `TcMemSafeLower` (`TcMsInvOps`, all `42` fields!) over `SfTcMemSafeInvAtMem cfg Ψ`
inside closed zero-mock `sfTcTotalTermCompiledEnv Ψ`!
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps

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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
  hiding LkHeapNoDanglingH LkLiveObjAtH LiveFootprint liveExprIn_heap_some
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcDefEqDeltaWpBase hiding LkHeapMpzWf
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullAssemblyWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermEnv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermCache
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcTotalTermInvOps leaked arch imports: {arch.toList}"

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

private theorem ms_inv_lparams {cfg : SfTcMemSafeCfg} {Ψ H R A F d k lp lps m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
    (hlp : LiveLpsIn H lp lps) (hRlp : HeapReach H (rcSupp cfg.R_env) lp) :
    ∃ prevLp R1, (cell64 (cfg.tc + 40#64) prevLp ⋆ R1) m ∧
      (∀ m1, (cell64 (cfg.tc + 40#64) lp ⋆ R1) m1 → SfTcMemSafeInvAtMem cfg Ψ H R A F d k m1) ∧
      (∀ H' R' k' m2, MsStep cfg.R_env R H H' → SfTcMemSafeInvAtMem cfg Ψ H' R' A F d k' m2 →
        ∃ curLp R2, (cell64 (cfg.tc + 40#64) curLp ⋆ R2) m2 ∧
          ∀ m3, (cell64 (cfg.tc + 40#64) prevLp ⋆ R2) m3 →
            SfTcMemSafeInvAtMem cfg Ψ H' R' A F d k' m3) := by
  rcases hm with ⟨mF, hF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp0, hng,
    hngIdx, hmem⟩
  refine ⟨dyn.lpP, _, by unfold lkTypeCheckerMem at hmem; fperm hmem, fun m1 hm1 => ?_, ?_⟩
  · refine ⟨mF, hF, hAF, hFr, { dyn with lpP := lp }, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj,
      hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch,
      Or.inr ⟨lps, hlp, Or.inr hRlp⟩, hng, hngIdx, by unfold lkTypeCheckerMem; fperm hm1⟩
  · intro H' R' k' m2 hst hm2
    rcases hm2 with ⟨mF2, hF2, hAF2, hFr2, dyn2, cs2, Rp2, ngP2, ngI2, pfx2, nds2, hdj2, hwf2,
      hnd2, hmd2, hmpz2, hmpzB2, hcsSz2, hrc2, hLive2, hcsWf2, hfl2, herr2, hd12, hd22, hd32,
      hlen2, hch2, _, hng2, hngI2, hmem2⟩
    have hleEnv : LkHeapLeOn (HeapReach H (rcSupp cfg.R_env)) H H' :=
      hst.anti (heapReach_mono_root fun q hq => by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hfpEnv : LiveFootprint H (HeapReach H (rcSupp cfg.R_env)) :=
      liveFootprint_reach hnd fun q hq => hLive q (by simp only [rcSupp, rcFull] at hq ⊢; omega)
    have hlpPrev' : dyn.lpP = 0#64 ∨ (∃ lps0, LiveLpsIn H' dyn.lpP lps0 ∧
        (dyn.lpP = 1#64 ∨ HeapReach H' (rcSupp cfg.R_env) dyn.lpP)) := by
      rcases hlp0 with h0 | ⟨lps0, hlps0, h1 | hR0⟩
      · exact Or.inl h0
      · refine Or.inr ⟨lps0, ?_, Or.inl h1⟩
        cases lps0 with
        | nil => exact hlps0
        | cons _ _ =>
          rcases hlps0 with ⟨_, _, hc, _, _⟩; rw [h1] at hc; exact absurd hc.2.1 (by decide)
      · exact Or.inr ⟨lps0, liveLpsIn_mono_on hleEnv hfpEnv.1 hR0 hlps0,
          Or.inr (heapReach_of_heapLeOn ⟨hfpEnv.2, hfpEnv.1⟩ hleEnv
            (fun _ h => TwoZoneReach.root h) _ hR0)⟩
    refine ⟨dyn2.lpP, _, by unfold lkTypeCheckerMem at hmem2; fperm hmem2, fun m3 hm3 =>
      ⟨mF2, hF2, hAF2, hFr2, { dyn2 with lpP := dyn.lpP }, cs2, Rp2, ngP2, ngI2, pfx2, nds2, hdj2,
       hwf2, hnd2, hmd2, hmpz2, hmpzB2, hcsSz2, hrc2, hLive2, hcsWf2, hfl2, herr2, hd12, hd22,
       hd32, hlen2, hch2, hlpPrev', hng2, hngI2, by unfold lkTypeCheckerMem; fperm hm3⟩⟩

private theorem ms_inv_lctx_save_mem {cfg : SfTcMemSafeCfg} {Ψ H R A F d k m}
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) :
    ∃ sh sn R1, (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R1) m ∧
      LiveLctxMemSafe H sh ∧
      (∀ H' R' d' k' m', MsStep cfg.R_env (rcAdd1 (fun _ => 0) sh) H H' →
        SfTcMemSafeInvAtMem cfg Ψ H' (rcAdd1 R' sh) A F d' k' m' →
        ∃ cur oldN R2, (cell64 (cfg.tc + 8#64) cur ⋆ cell64 (cfg.tc + 16#64) oldN ⋆ R2) m' ∧
          ∀ m'', (cell64 (cfg.tc + 8#64) sh ⋆ cell64 (cfg.tc + 16#64) sn ⋆ R2) m'' →
            SfTcMemSafeInvAtMem cfg Ψ H' (rcAdd1 R' cur) A F d k' m'') := by
  rcases hm with ⟨_, _, _, _, dyn, _, _, _, _, _, nodes, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, hlen, hch, _, _, _, hmem⟩
  refine ⟨dyn.head, dyn.numIdx, _,
    by unfold lkTypeCheckerMem lkLocalCtxMem at hmem
       rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmem
       fperm hmem, ⟨nodes, hch⟩, ?_⟩
  intro H' R' d' k' m' hst hm'
  rcases hm' with ⟨mF', hF', hAF', hFr', dyn', cs', R_pin', ngPfx', ngIdx', pfxNm', _, hdisj',
    hwf', hnd', hmd', hmpz', hmpzB', hcsSz', hrc', hLive', hcsWf', hfl', herr0', hd1', hd2', hd3',
    _, _, hlp', hng', hngIdx', hmem'⟩
  refine ⟨dyn'.head, dyn'.numIdx, _,
    by unfold lkTypeCheckerMem lkLocalCtxMem at hmem'
       rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide] at hmem'
       fperm hmem', fun m'' hm'' => ?_⟩
  have hSsh : HeapReach H (rcSupp (rcFull cfg.R_env (rcAdd1 (fun _ => 0) dyn.head))) dyn.head :=
    TwoZoneReach.root (by unfold rcSupp rcFull rcAdd1; simp)
  have hch' : LiveLctxChainMemSafe H' nodes dyn.head :=
    liveLctxChainMemSafe_mono_on hst (heapClosed_reach H _) hSsh hch
  let dyn'' : SfTcDyn := { dyn' with head := dyn.head, numIdx := dyn.numIdx }
  have hRcEq : (fun p =>
        (rcUnit dyn''.head p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p +
          diagRc dyn'' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn'.head) p) =
      fun p =>
        (rcUnit dyn'.head p + sfTcCachesMapRc cs' p + R_pin' p + rcUnit ngPfx' p + diagRc dyn' p) +
        rcFull cfg.R_env (rcAdd1 R' dyn.head) p := by
    funext p; dsimp only [dyn'', diagRc]
    by_cases h1 : p = dyn.head <;> by_cases h2 : p = dyn'.head <;>
      simp only [rcUnit, rcFull, rcAdd1, h1, h2, ↓reduceIte] <;> omega
  exact ⟨mF', hF', hAF', hFr', dyn'', cs', R_pin', ngPfx', ngIdx', pfxNm', nodes, hdisj', hwf',
    hnd', hmd', hmpz', hmpzB', hcsSz', by rw [hRcEq]; exact hrc', by rw [hRcEq]; exact hLive',
    hcsWf', hfl', herr0', hd1', hd2', hd3', hlen, hch', hlp', hng', hngIdx',
    by unfold lkTypeCheckerMem lkLocalCtxMem; dsimp only [dyn'']
       rw [BitVec.add_assoc, show (8#64 : BitVec 64) + 8#64 = 16#64 by decide]; fperm hm''⟩

private theorem ms_inv_objVec_wr64_mem {cfg : SfTcMemSafeCfg} {Ψ H R A_base F_base A F data sz cap
    capB ptrs d k m} (o : BitVec 64)
    (htok : ObjVecTok A_base F_base data sz cap capB ptrs A F) (hlt : sz.toNat < cap.toNat)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m) :
    ∃ old R1, (cell64 (data + sz * 8#64) old ⋆ R1) m ∧
      ∀ m', (cell64 (data + sz * 8#64) o ⋆ R1) m' →
        ∃ A' F', ObjVecTok A_base F_base data (sz + 1#64) cap capB (ptrs ++ [o]) A' F' ∧
          SfTcMemSafeInvAtMem cfg Ψ H R A' F' d k m' := by
  rcases htok with ⟨hsz, hleCap, hcapMax, h0, hne⟩
  have hdata0 : data ≠ 0#64 := fun h => by
    have ⟨_, hcap0, _⟩ := h0 h; rw [hcap0] at hlt; simp at hlt
  obtain ⟨hcap0, hNone, hcapB, hcapB64, hcap16, rfl, rfl⟩ := hne hdata0
  rcases hm with ⟨mVF, hVF, hAF, hFr, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm, nodes, hdisj, hwf, hnd,
    hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
    hngIdx, hmem⟩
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
    LkTwoZoneExtInv cfg.rt H LkPersistMap.empty
        (allocMapUnion cs.bufLive (A_base.insert data capB)) ⋆
      lkTypeCheckerMem cfg.tc cfg.st dyn.head dyn.numIdx cfg.pool cfg.defSafety
        dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
        cfg.hooks cfg.natMax ⋆
      cell64 cfg.st cfg.rt ⋆ cell64 (cfg.st + 8#64) cfg.pool ⋆
      cell64 (cfg.st + 16#64) cfg.envP ⋆ lkNameGenMem (cfg.st + 24#64) ngPfx ngIdx ⋆
      cs.mem cfg.st ⋆ cell64 (cfg.st + 208#64) (lkTcEnvVerTag cfg.envP cfg.envVer) ⋆
      lkEnvLiveMemVerCov H cfg.R_env cfg.envP cfg.envVer cfg.lkenv ⋆
      SfMemSafeHooksMem cfg Ψ
  obtain ⟨mCore, mVF', hmEq0, hdCV, hmCore, rfl⟩ := sep_iff.mp (by
    dsimp only [CoreP]; fperm hmem : (CoreP ⋆ Eq mVF) m)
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
    mVFNew, hVFNew, hAFNew, allocFramedIn_to_extFramed hAFNew, dyn, cs, R_pin, ngPfx, ngIdx, pfxNm,
    nodes, hdisj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3,
    hlen, hch, hlp, hng, hngIdx, ?_⟩
  have hFull : (CoreP ⋆ Eq mVFNew) m' := sep_iff.mpr ⟨mCore, mVFNew, hmEq', hdC', hmCore, rfl⟩
  dsimp only [CoreP] at hFull; fperm hFull

private theorem ms_inv_objVec_swap_mem {cfg : SfTcMemSafeCfg} {Ψ H R A0 F0 A1 F1 A2 F2 d1 s1 c1 b1
    p1 d2 s2 c2 b2 p2 d k m}
    (ht1 : ObjVecTok A0 F0 d1 s1 c1 b1 p1 A1 F1)
    (ht2 : ObjVecTok A1 F1 d2 s2 c2 b2 p2 A2 F2)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A2 F2 d k m) :
    ∃ A1' F1' A2' F2',
      ObjVecTok A0 F0 d2 s2 c2 b2 p2 A1' F1' ∧
      ObjVecTok A1' F1' d1 s1 c1 b1 p1 A2' F2' ∧
      SfTcMemSafeInvAtMem cfg Ψ H R A2' F2' d k m := by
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
      rcases hm with ⟨mF, hF, hAF, hmAt⟩
      rw [hAeq] at hAF hmAt
      exact ⟨mF, by fperm hF, hAF, hmAt⟩

private theorem ms_ctorGet_expr_ok {cfg : SfTcMemSafeCfg} {Ψ H R A F d k e eE i m} {Q : Post [i64]}
    (hSpec : (sfTcTotalTermCompiledEnv Ψ).Has "lk_ctor_get" lkCtorGetSpec)
    (hm : SfTcMemSafeInvAtMem cfg Ψ H R A F d k m)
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
    sfTcTotalTermCompiledEnv Ψ "lk_ctor_get" [i64, i32] [i64] (e, i, ()) m Q
      (fun _ _ _ _ => False) := by
  obtain ⟨_, _, _, hmAt⟩ := hm
  have hLH := ms_to_liveHeapInv hmAt
  apply hSpec; dsimp only [lkCtorGetSpec]
  have go : ∀ {tag objs sc} (hc : LkTwoZoneCtor H LkPersistMap.empty e tag objs sc)
      (hlt : i.toNat < objs.length)
      (hpost : Q (objs[i.toNat]'hlt, ()) m),
      ∃ val R0, (cell64 (e + 8#64 + (i.setWidth 64 <<< 3)) val ⋆ R0) m ∧ Q (val, ()) m := by
    intro tag objs sc hc hlt hpost
    obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field hLH hc
    obtain ⟨R0, hR0⟩ := hf i.toNat hlt
    have hOff : e + 8#64 + (i.setWidth 64 <<< 3) = e + 8#64 + BitVec.ofNat 64 (8 * i.toNat) := by
      congr 1; apply BitVec.eq_of_toNat_eq
      have hiLt := i.isLt
      simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_ofNat,
        Nat.shiftLeft_eq]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    exact ⟨objs[i.toNat]'hlt, R0, by rw [hOff]; exact hR0, hpost⟩
  rcases hi with ⟨rfl, uE, rfl⟩ | ⟨rfl, l, rfl⟩ | ⟨rfl, f, a, rfl⟩ | ⟨rfl, f, a, rfl⟩ |
      ⟨rfl, nm, us, rfl⟩ | ⟨rfl, nm, us, rfl⟩ | ⟨rfl, nm, dom, b, bi, rfl⟩ |
      ⟨rfl, nm, dom, b, bi, rfl⟩ | ⟨rfl, nm, dom, b, bi, rfl⟩ | ⟨rfl, nm, dom, b, bi, rfl⟩ |
      ⟨rfl, nm, dom, b, bi, rfl⟩ | ⟨rfl, nm, dom, b, bi, rfl⟩ | ⟨rfl, nm, ty, val, b, nd, rfl⟩ |
      ⟨rfl, nm, ty, val, b, nd, rfl⟩ | ⟨rfl, nm, ty, val, b, nd, rfl⟩ |
      ⟨rfl, nm, ty, val, b, nd, rfl⟩ | ⟨rfl, md, ch, rfl⟩ | ⟨rfl, sn, idx, pe, rfl⟩ |
      ⟨rfl, sn, idx, pe, rfl⟩ | ⟨rfl, sn, idx, pe, rfl⟩
  all_goals first
    | (rcases he with ⟨p0, hc, h0, _⟩
       exact go hc (by simp) (hQ p0 (fun _ hr => rcReachMs_child_ctor hr hc (by simp))
         (by rintro _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)
         (by rintro _ _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)))
    | (rcases he with ⟨p0, hc, h0⟩
       exact go hc (by simp) (hQ p0 (fun _ hr => rcReachMs_child_ctor hr hc (by simp))
         (by rintro _ hi he; cases he)
         (by rintro _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)
         (by rintro _ _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)))
    | (rcases he with ⟨p0, p1, hc, h0, h1, _⟩
       exact go hc (by simp) (hQ _ (fun _ hr => rcReachMs_child_ctor hr hc (by simp))
         (by rintro _ hi he; cases he) (by rintro _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)
         (by rintro _ _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)))
    | (rcases he with ⟨p0, p1, hc, h0, h1⟩
       exact go hc (by simp) (hQ _ (fun _ hr => rcReachMs_child_ctor hr hc (by simp))
         (by rintro _ hi he; cases he) (by rintro _ hi he; cases he)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)
         (by rintro _ _ _ hi he; cases he)))
    | (rcases he with ⟨p0, p1, p2, hc, h0, h1, h2⟩
       exact go hc (by simp) (hQ _ (fun _ hr => rcReachMs_child_ctor hr hc (by simp))
         (by rintro _ hi he; cases he) (by rintro _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact h2)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ _ _ hi he; cases hi <;> cases he <;> exact h2)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases he) (by rintro _ _ _ _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he)
         (by rintro _ _ _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ _ hi he; cases hi <;> cases he <;> exact h2)))
    | (rcases he with ⟨p0, p1, p2, p3, hc, h0, h1, h2, h3⟩
       exact go hc (by simp) (hQ _ (fun _ hr => rcReachMs_child_ctor hr hc (by simp))
         (by rintro _ hi he; cases he) (by rintro _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ hi he; cases he) (by rintro _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ hi he; cases he) (by rintro _ _ _ _ hi he; cases he)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact h0)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact h1)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact h2)
         (by rintro _ _ _ _ _ hi he; cases hi <;> cases he <;> exact h3)
         (by rintro _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)
         (by rintro _ _ _ hi he; cases he) (by rintro _ _ _ hi he; cases he)))

public section

/-- **Complete Part 1/4 (`TcMsInvOps`) Discharge on Closed Zero-Mock `sfTcTotalTermCompiledEnv Ψ`!**
Discharges ALL `42` invariant projections, runtime RC/diag/state/tag/ctor ops, and exact-RC cache
ops over `SfTcMemSafeInvAtMem cfg Ψ`! -/
theorem sfMsInvOps_compiled (cfg : SfTcMemSafeCfg) (Ψ : CodeSpecEnv) :
    TcMsInvOps cfg.R_env cfg.rt cfg.pool cfg.st cfg.tc cfg.M
      (SfTcMemSafeInvAtMem cfg Ψ) (sfTcTotalTermCompiledEnv Ψ) := by
  have hC := sfAssemblyCore_compiledCalleeEnv Ψ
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
    { inv_mono := fun hle ⟨mF, hF, hAF, hm⟩ => ⟨mF, hF, hAF, sfTcMemSafeInvAt_mono hle hm⟩
      inv_wf := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwf, _⟩ => hwf
      inv_noDangling := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hnd, _⟩ => hnd
      inv_live_R := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hLive, _⟩ hq =>
        hLive _ (by simp only [rcSupp, rcFull] at hq ⊢; omega)
      inv_mdata_le := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hmd, _⟩ he => (hmd _ _ he).1
      inv_ptrs := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        exact ⟨⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩, ⟨_, by fperm hmem⟩,
          ⟨cfg.envP, _, by fperm hmem, cfg.envPNe⟩⟩
      inv_err := fun ⟨_, _, _, _, dyn, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem lkKernelDiagMem at hmem; exact ⟨dyn.err, _, by fperm hmem⟩
      inv_natDepth := fun ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd,
          hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
          hngI, hmem⟩ => by
        have h76 : cfg.tc + 72#64 + 4#64 = cfg.tc + 76#64 := by rw [BitVec.add_assoc]; rfl
        unfold lkTypeCheckerMem lkKernelDiagMem at hmem; rw [h76] at hmem
        refine ⟨dyn.pad, _, by fperm hmem, fun nd' m' hm' =>
          ⟨mF, hF, hAF, hFr, { dyn with pad := nd' }, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd,
           hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp,
           hng, hngI, ?_⟩⟩
        unfold lkTypeCheckerMem lkKernelDiagMem; rw [h76]; fperm hm'
      inv_defSafety := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem; exact ⟨cfg.defSafety, _, by fperm hmem⟩
      inv_natMax := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem; exact ⟨cfg.natMax, _, by fperm hmem, cfg.natMaxLt⟩
      inv_hooks := fun ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem; exact ⟨cfg.hooks, _, by fperm hmem⟩
      inv_eager := fun ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd,
          hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
          hngI, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        refine ⟨dyn.er, _, by fperm hmem, fun v m' hm' =>
          ⟨mF, hF, hAF, hFr, { dyn with er := v }, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd,
           hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
           hngI, by unfold lkTypeCheckerMem; fperm hm'⟩⟩
      inv_lparams := fun hm hlp hRlp => ms_inv_lparams hm hlp hRlp
      inv_fuel := fun ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd,
          hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
          hngI, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        refine ⟨dyn.fl, _, by fperm hmem, hfl, fun hne m' hm' => ?_⟩
        have hflPos : 1 ≤ dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
        have hflSub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hflPos)]; rfl
        exact ⟨mF, hF, hAF, hFr, { dyn with fl := dyn.fl - 1#64 }, cs, Rp, ngP, ngI, pfx, nds, hdj,
          hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, by rw [hflSub]; exact Nat.le_refl _,
          herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngI, by unfold lkTypeCheckerMem; fperm hm'⟩
      inv_rec := fun ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd, hmpz,
          hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngI,
          hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        refine ⟨dyn.recD, dyn.maxRecD, dyn.fl, _, by fperm hmem, hfl, fun _ hne m' hm' => ?_⟩
        have hflPos : 1 ≤ dyn.fl.toNat := Nat.pos_of_ne_zero fun h => hne (BitVec.eq_of_toNat_eq h)
        have hflSub : (dyn.fl - 1#64).toNat = dyn.fl.toNat - 1 := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; exact hflPos)]; rfl
        exact ⟨mF, hF, hAF, hFr, { dyn with recD := dyn.recD + 1#64, fl := dyn.fl - 1#64 }, cs,
          Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf,
          by rw [hflSub]; exact Nat.le_refl _, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngI,
          by unfold lkTypeCheckerMem; fperm hm'⟩
      inv_rec_exit := fun ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd,
          hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng,
          hngI, hmem⟩ => by
        unfold lkTypeCheckerMem at hmem
        exact ⟨dyn.recD, _, by fperm hmem, fun m' hm' =>
          ⟨mF, hF, hAF, hFr, { dyn with recD := dyn.recD - 1#64 }, cs, Rp, ngP, ngI, pfx, nds, hdj,
           hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen,
           hch, hlp, hng, hngI, by unfold lkTypeCheckerMem; fperm hm'⟩⟩
      inv_lctx_le := fun ⟨_, _, _, hmAt⟩ => sfTcMemSafeInvAt_depth_le hmAt
      inv_lctx_save := fun hm => ms_inv_lctx_save_mem hm
      inv_bufF_rd64 := fun ⟨mVF, hVF, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
          _, _, _, _, _, _, _, _, _, hmem⟩ hd0 i hi => by
        rw [bufF, ite_eq_right hd0] at hVF
        have h1 := sep_mono (P := Eq mVF) (fun _ h => h ▸ hVF) (by fperm hmem)
        unfold u64VecMem at h1; exact array64_frame_rd64 (by fperm h1) i hi
      inv_objVec_rd64 := fun {H R A_base F_base A F data sz cap capB ptrs d k m} htok
          ⟨mVF, hVF, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
           _, _, _, _, _, _, _, _, _, _, _, hmem⟩ i hi => by
        by_cases hd0 : data = 0#64
        · have ⟨_, _, _, hp0, _⟩ := htok.2.2.2.1 hd0; rw [hp0] at hi; cases hi
        · obtain ⟨_, _, _, _, _, _, rfl⟩ := htok.2.2.2.2 hd0
          have h1 := sep_mono (P := Eq mVF) (fun _ h => h ▸ hVF) (by fperm hmem)
          unfold u64VecMem at h1; exact array64_frame_rd64 (by fperm h1) i hi
      inv_objVec_wr64 := fun o htok hlt hm => ms_inv_objVec_wr64_mem o htok hlt hm
      inv_buf_swap := fun {H R A F d1 c1 p1 d2 c2 p2 d k m} ht1 ht2 ⟨mF, hF, hAF, hmAt⟩ => by
        have hAeq := ms_bufA_comm ht1 ht2
        have hF' : bufF d1 c1 p1 (bufF d2 c2 p2 F) mF := by
          unfold bufF at hF ⊢
          by_cases h1 : d1 = 0#64 <;> by_cases h2 : d2 = 0#64 <;>
            simp only [h1, h2, ↓reduceIte] at hF ⊢
          · exact hF
          · exact hF
          · exact hF
          · fperm hF
        rw [hAeq] at hAF hmAt; exact ⟨mF, hF', hAF, hmAt⟩
      inv_objVec_swap := fun ht1 ht2 hm => ms_inv_objVec_swap_mem ht1 ht2 hm
      inv_R_eq := fun hEq hm => hEq ▸ hm
      inv_rcAdd1_scalar := fun {H R A F d k x m} hsc ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx,
          nds, hdj, hwf, hnd, hmd, hmpz, hmpzB, hcsSz, hrc, hLive, hcsWf, hfl, herr0, hd1, hd2,
          hd3, hlen, hch, hlp, hng, hngI, hmem⟩ => by
        have hRcSc : LkRcInv H (fun p =>
            (rcUnit dyn.head p + sfTcCachesMapRc cs p + Rp p + rcUnit ngP p + diagRc dyn p) +
            rcFull cfg.R_env (rcAdd1 R x) p) := by
          have hEq : (fun p =>
              (rcUnit dyn.head p + sfTcCachesMapRc cs p + Rp p + rcUnit ngP p + diagRc dyn p) +
              rcFull cfg.R_env (rcAdd1 R x) p) =
              rcAdd1 (fun p =>
                (rcUnit dyn.head p + sfTcCachesMapRc cs p + Rp p + rcUnit ngP p + diagRc dyn p) +
                rcFull cfg.R_env R p) x := by
            funext p; by_cases h : p = x <;> simp only [rcFull, rcAdd1, h, ↓reduceIte] <;> omega
          rw [hEq]
          have hxNone : H x = none := by
            cases h : H x with
            | none => rfl
            | some ox => exact absurd hsc (by simp [(hwf x ox h).2])
          have hincEq : H.incAtN x 1 = H := by unfold LkHeapMap.incAtN; rw [hxNone]
          exact hincEq ▸ lkRcInv_inc hrc x
        have hLiveSc : ∀ p, rcSupp (fun q =>
            (rcUnit dyn.head q + sfTcCachesMapRc cs q + Rp q + rcUnit ngP q + diagRc dyn q) +
            rcFull cfg.R_env (rcAdd1 R x) q) p → LkLiveObjAtH H p := fun p hp => by
          by_cases h : p = x
          · subst h; exact Or.inr (Or.inl hsc)
          · exact hLive p (by simp only [rcSupp, rcFull, rcAdd1, h, ↓reduceIte] at hp ⊢; omega)
        exact ⟨mF, hF, hAF, hFr, dyn, cs, Rp, ngP, ngI, pfx, nds, hdj, hwf, hnd, hmd, hmpz, hmpzB,
          hcsSz, hRcSc, hLiveSc, hcsWf, hfl, herr0, hd1, hd2, hd3, hlen, hch, hlp, hng, hngI, hmem⟩
      inc_ok := fun ⟨mF, hF, hAF, hmAt⟩ ho hQ =>
        sfMs_lift_asm hC.hRtCore.inc_has _ _ _ _
          (ms_lk_inc_spec hmAt ho fun m' hext hm' => hQ _ m' hext ⟨mF, hF, hAF, hm'⟩)
      dec_scalar_ok := fun hm hQ =>
        sfMs_lift_asm hC.hDecExt _ _ _ _
          (Or.inl (Or.inr (by
            dsimp only [lkDecNonFreeSpec]
            rw [ite_eq_left (Or.inr (by decide))]
            exact hQ (0#32, ()) _ hm)))
      dec_ok := fun ⟨mF, hF, hAF, hmAt⟩ hQ =>
        sfMs_lift_asm hC.hDecExt _ _ _ _
          (ms_lk_dec_spec hmAt fun r H' m' hst hm' => hQ (r, ()) H' m' hst ⟨mF, hF, hAF, hm'⟩)
      setErr_ok := fun ⟨mF, hF, hAF, hmAt⟩ hc he1 he2 hnm hQ =>
        sfMs_lift_asm hC.hLower.hSetErr _ _ _ _
          (ms_setErr_spec hmAt hc he1 he2 hnm fun H' m' hext hm' =>
            hQ H' m' hext ⟨mF, hF, hAF, hm'⟩)
      syncEnv_ok := fun ⟨mF, hF, hAF, hmAt⟩ hQ =>
        sfMs_lift_asm hC.hLower.hSyncEnv _ _ _ _
          (ms_syncEnv_spec hmAt (hQ _ ⟨mF, hF, hAF, hmAt⟩))
      box_ok := fun {H R A F d k n m Q} _ hQ =>
        sfMs_lift_asm hC.hRtCore.box_has _ _ _ _ (by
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
      tag_expr_ok := fun {H R A F d k e eE m Q} ⟨_, _, _, hmAt⟩ he hQ =>
        sfMs_lift_asm hC.hRtCore.tag_has _ _ _ _ (by
          dsimp only [lkObjTagSpec]
          obtain ⟨o, ho, hns, ht⟩ := liveExprIn_hdr_tag_ms he
          rw [ite_eq_right (by simp [hns])]
          obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr (ms_to_liveHeapInv hmAt) ho
          have toN : ∀ {n : Nat}, n < 256 → o.hdr.tag.setWidth 32 = BitVec.ofNat 32 n →
              lkExprTag eE = n := fun hn heq =>
            ht ▸ (bv8_sw32_eq_ms o.hdr.tag hn).mp heq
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
      tag_lit_ok := fun {H R A F d k l lit m Q} ⟨_, _, _, hmAt⟩ hl hQ =>
        sfMs_lift_asm hC.hRtCore.tag_has _ _ _ _ (by
          dsimp only [lkObjTagSpec]; cases lit with
          | natVal n =>
            rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
            · rw [ite_eq_right (by simp [hns])]
              obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr (ms_to_liveHeapInv hmAt) ho
              have h0 : o.hdr.tag.setWidth 32 = 0#32 :=
                (bv8_sw32_eq_ms o.hdr.tag (by decide)).mpr ht
              exact ⟨o.hdr, R0, hR0, hQ _ (fun _ => ⟨n, rfl⟩) (fun h => by rw [h0] at h; cases h)⟩
            · cases hp
          | strVal s =>
            rcases hl with ⟨_, ⟨_, hns, ⟨o, ho, ht, _, _⟩ | ⟨_, hp, _⟩⟩, _⟩
            · rw [ite_eq_right (by simp [hns])]
              obtain ⟨R0, hR0⟩ := lkLiveHeapInv_extract_hdr (ms_to_liveHeapInv hmAt) ho
              have h1 : o.hdr.tag.setWidth 32 = 1#32 :=
                (bv8_sw32_eq_ms o.hdr.tag (by decide)).mpr ht
              exact ⟨o.hdr, R0, hR0, hQ _ (fun h => by rw [h1] at h; cases h) (fun _ => ⟨s, rfl⟩)⟩
            · cases hp)
      ctorGet_expr_ok := fun hm he hRe hi hQ =>
        ms_ctorGet_expr_ok (sfMs_lift_asm hC.hRtCore.ctorGet_has) hm he hRe hi hQ
      ctorGet_litNat_ok := fun ⟨_, _, _, hmAt⟩ hl hRl hQ =>
        sfMs_lift_asm hC.hRtCore.ctorGet_has _ _ _ _ (by
          dsimp only [lkCtorGetSpec]; rcases hl with ⟨np, hc, hnp⟩
          obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (ms_to_liveHeapInv hmAt) hc
          obtain ⟨R0, hR0⟩ := hf 0 (by simp)
          exact ⟨np, R0, by
            rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) by decide]
            exact hR0, hQ np (rcReachMs_child_ctor hRl hc (by simp)) hnp⟩)
      ctorGet_fvar_ok := fun ⟨_, _, _, hmAt⟩ he _ hQ =>
        sfMs_lift_asm hC.hRtCore.ctorGet_has _ _ _ _ (by
          dsimp only [lkCtorGetSpec]; rcases he with ⟨np, hc, hnp⟩
          obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (ms_to_liveHeapInv hmAt) hc
          obtain ⟨R0, hR0⟩ := hf 0 (by simp)
          exact ⟨np, R0, by
            rw [show (0#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 0) by decide]
            exact hR0, hQ np hnp⟩)
      ctorGet_lctxType_ok := fun ⟨_, _, _, hmAt⟩ hdecl hQ =>
        sfMs_lift_asm hC.hRtCore.ctorGet_has _ _ _ _ (by
          dsimp only [lkCtorGetSpec]
          rcases hdecl with ⟨_, _, _, typ, _, _, tyE, _, hc, _, _, _, hty⟩ |
              ⟨_, _, _, typ, _, _, _, tyE, _, hc, _, _, _, hty, _⟩
          · obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (ms_to_liveHeapInv hmAt) hc
            obtain ⟨R0, hR0⟩ := hf 3 (by simp)
            exact ⟨typ, R0, by
              rw [show (3#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide]
              exact hR0, hQ typ tyE hty⟩
          · obtain ⟨_, _, _, hf⟩ := lkLiveHeapInv_ctor_hdr_field (ms_to_liveHeapInv hmAt) hc
            obtain ⟨R0, hR0⟩ := hf 3 (by simp)
            exact ⟨typ, R0, by
              rw [show (3#32 : BitVec 32).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * 3) by decide]
              exact hR0, hQ typ tyE hty⟩)
      mapFind_ok := fun ⟨mF, hF, hAF, hmAt⟩ hmp he _ hQ => by
        obtain ⟨slot, rfl⟩ := hMapSlot hmp
        exact sfMs_lift_asm hC.hMapFindRc _ _ _ _
          (ms_mapFind_spec hmAt he fun hit m' hm' hres => hQ hit m' ⟨mF, hF, hAF, hm'⟩ hres)
      mapInsert_ok := fun ⟨mF, hF, hAF, hmAt⟩ hmp hk _ hv _ hQ => by
        obtain ⟨slot, rfl⟩ := hMapSlot hmp
        exact sfMs_lift_asm hC.hMapInsRc _ _ _ _
          (ms_mapInsert_spec hmAt hk hv fun r H' m' hst hm' => hQ r H' m' hst ⟨mF, hF, hAF, hm'⟩)
      psetContains_ok := fun ⟨mF, hF, hAF, hmAt⟩ hps ha hb hQ => by
        obtain ⟨slot, rfl⟩ := hPsetSlot hps
        exact sfMs_lift_asm hC.hPsetContRc _ _ _ _
          (ms_psetContains_spec hmAt ha hb fun r m' hm' => hQ r m' ⟨mF, hF, hAF, hm'⟩)
      psetInsert_ok := fun ⟨mF, hF, hAF, hmAt⟩ hps ha _ hb _ hQ => by
        obtain ⟨slot, rfl⟩ := hPsetSlot hps
        exact sfMs_lift_asm hC.hPsetInsRc _ _ _ _
          (ms_psetInsert_spec hmAt ha hb fun r H' m' hst hm' => hQ r H' m' hst ⟨mF, hF, hAF, hm'⟩) }

end

#assert_std3 sfMsInvOps_compiled

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcTotalTermInvOps
