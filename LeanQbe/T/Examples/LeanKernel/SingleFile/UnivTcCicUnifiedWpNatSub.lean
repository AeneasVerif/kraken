/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
import LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeapLib
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-D Exact-`LkRcAcc` `lk_nat_sub` & `lk_tc_is_nat_succ` Discharge
(`SingleFile/UnivTcCicUnifiedWpNatSub`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`#assert_std3` on 100% of public declarations, `0` `sorry`) shard completing `lk_tc_is_nat_succ`
under exact `LkRcAcc` ST refcount accounting and 19-rule `IsDefEqCastB`:

1. **`lkNatSubRcTwoZoneExtSpec` & `lk_nat_sub_rc_wp`**: real compiled FrameCalc WP for
   `lk_nat_sub.body` guaranteeing `H' = H` (OOM or small scalar) OR single-object fresh `LkMpz`
   insertion `H' = H.insert p eo` with `eo.hdr = lkMkMpzHdr` (`rc = 1#32`) and
   `eo.pay.children = []`.
2. **`sfu_isNatSucc_sound`**: real compiled `lk_tc_is_nat_succ` over `SfUnifiedTcInvAt` using
   `lkRcAcc_alloc_leaf` + `lkRcAcc_alloc_steal1` + `sfu_lk_dec_spec` (ZERO `LkDecDropSafe`, ZERO
   `SfMapEvictSafe`!), returning `(if r = 0 then R else rcAdd1 R r, A, F)` with
   `∀ uE, eE ≠ .sort uE` and 19-rule `HasTypeCastB` / `IsDefEqCastB`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Std.BigNum LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum
open LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprHelpers
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Spec
open LeanQbe.T.Examples.LeanKernel.Spec.Model
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaCastCore
open LeanQbe.T.Examples.LeanKernel.Spec.TcEnvMetaSound
open LeanQbe.T.Examples.LeanKernel.TypeChecker.Spec
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpFreshRc
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpInv
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpMaps
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpInstBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcFullCicBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpState
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicUnifiedWpNatSub leaked arch imports: {arch.toList}"

private theorem slabStride_le_2048_ns (sc : Nat) : slabStride sc ≤ 2048 := by
  unfold slabStride; repeat (split <;> try omega)

private theorem heapState_liveAt_cap_le_ns {st : HeapState} {p : BitVec 64} {c : Nat}
    (hlive : st.liveAt p = some c) : c ≤ 2 ^ 64 := by
  unfold HeapState.liveAt at hlive; split at hlive
  · cases hpm : st.pages[(p.toNat - st.dataBase.toNat) >>> pageShift]? with
    | none => simp [hpm] at hlive
    | some pm =>
      simp only [hpm] at hlive; split at hlive
      · simp only [Option.some.injEq] at hlive; subst hlive
        have := pm.run_pages.isLt; unfold pageSize; omega
      · split at hlive
        · split at hlive
          · simp only [Option.some.injEq] at hlive; subst hlive
            have := slabStride_le_2048_ns pm.sc_or_ord.toNat; omega
          · simp at hlive
        · simp at hlive
  · simp at hlive

private theorem multiHeapInv_live_cap_le_ns {mh : BitVec 64} {regs : List RegionEntry}
    {live : AllocMap} {m : Mem 64} {p : BitVec 64} {c : Nat}
    (hm : MultiHeapInv mh regs live m) (hlive : live p = some c) : c ≤ 2 ^ 64 := by
  obtain ⟨st, _, rfl, hliveEq, hmM⟩ := hm; rw [← hliveEq] at hlive; unfold mheapMem at hmM
  rcases sep_iff.mp hmM with ⟨_, mr, _, _, _, hmr⟩
  have hgo : ∀ rs mr, multiLive rs p = some c → regionsMem rs mr → c ≤ 2 ^ 64 := by
    intro rs; induction rs with
    | nil => intro _ h _; simp [multiLive, AllocMap.empty] at h
    | cons r rs ih =>
      intro mr h hrm; simp only [multiLive] at h
      rcases sep_iff.mp hrm with ⟨_, m2, _, _, hAlloc, hRest⟩
      cases hrl : r.live p with
      | some c' =>
        rw [hrl, Option.some.injEq] at h; subst h
        obtain ⟨_, _, hliveAt, _⟩ := hAlloc
        exact heapState_liveAt_cap_le_ns (hliveAt.symm ▸ hrl)
      | none => rw [hrl] at h; exact ih m2 h hRest
  exact hgo st.regs mr hlive hmr

private theorem lkHeapObjsMem_extract_one_ns {H : LkHeapMap} {p : BitVec 64} {o : LkHeapObj}
    (ho : H p = some o) :
    ∀ {addrs : List (BitVec 64)} {F : Mem 64 → Prop} {m : Mem 64},
      addrs.Nodup → p ∈ addrs → (lkHeapObjsMem H addrs ⋆ F) m →
      ∃ R, (o.atPtr p ⋆ R) m ∧ ∀ m', (o.atPtr p ⋆ R) m' → (lkHeapObjsMem H addrs ⋆ F) m'
  | [], _, _, _, hm, _ => by cases hm
  | a :: tl, F, m, hnd, hmem, hm => by
    rcases List.nodup_cons.mp hnd with ⟨_, hndTl⟩
    unfold lkHeapObjsMem at hm ⊢
    rcases List.mem_cons.mp hmem with rfl | htl
    · rw [ho] at hm ⊢
      exact ⟨lkHeapObjsMem H tl ⋆ F, by fperm hm, fun m' hm' => by fperm hm'⟩
    · cases ha : H a with
      | none =>
        rw [ha] at hm; obtain ⟨_, _, _, _, h1, _⟩ := sep_iff.mp hm
        obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp h1; exact False.elim hf
      | some oa =>
        rw [ha] at hm
        obtain ⟨R, hR, hBack⟩ :=
          lkHeapObjsMem_extract_one_ns ho (F := oa.atPtr a ⋆ F) hndTl htl (by fperm hm)
        exact ⟨R, hR, fun m' hm' => by dsimp only; have h1 := hBack m' hm'; fperm h1⟩

private theorem lkTwoZoneExt_liveNatPair_readOnly_ns {rt a b : BitVec 64} {aVal bVal : Nat}
    {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    (hmpz : LkHeapMpzBounded H) (hbSmall : bVal ≤ lkMaxSmallNat)
    (ha : LiveNatIn H a aVal) (hb : LiveNatIn H b bVal)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m) :
    ∃ R, (LkNatPairMem a b aVal bVal ⋆ R) m := by
  have hbEq : b = lkBox (BitVec.ofNat 64 bVal) := by
    rcases hb with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
    · rfl
    · omega
    · omega
  have hbEmp : LkNatMem b bVal = emp := by
    funext mx; exact propext (by unfold LkNatMem; rw [ite_eq_left hbSmall, hbEq]; simp)
  have hPair : ∀ R0, (LkNatMem a aVal ⋆ R0) m → (LkNatPairMem a b aVal bVal ⋆ R0) m := fun R0 h =>
    sep_mono (fun mx hx => Or.inr (by rw [hbEmp, sep_emp]; exact hx)) h
  rcases ha with (⟨hleA, rfl⟩ | ⟨hgtA, eA, ma, ms, md, ls, lc, hoA, _, hpayA, hmd0, hms, hpos,
      htop, hval⟩) | ⟨_, _, _, _, hp, _⟩
  · have haEmp : LkNatMem (lkBox (BitVec.ofNat 64 aVal)) aVal = emp := by
      funext mx; exact propext (by unfold LkNatMem; rw [ite_eq_left hleA]; simp)
    exact ⟨Eq m, hPair _ (by rw [haEmp, emp_sep])⟩
  · obtain ⟨addrs, F0, hnd, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
    obtain ⟨Ro, hRo, _⟩ := lkHeapObjsMem_extract_one_ns hoA hnd ((hdom a).mp ⟨eA, hoA⟩) hObjs
    have hwfH := lkTwoZoneExt_heapWf hm
    have hlimB := hmpz a eA ma ms md ls lc hoA hpayA
    refine ⟨Ro, hPair Ro (sep_mono (fun mx hx => ?_) hRo)⟩
    unfold LkNatMem; rw [ite_eq_right (by omega)]
    exact ⟨eA, ma, ms, md, ls, lc, (hwfH a eA hoA).2, hpayA, hwfO a eA hoA, hmd0, hms, hlimB,
      hpos, htop, hval, hx⟩
  · cases hp

private theorem lkNatOut_pack_twoZoneExt_rc {rt p : BitVec 64} {H : LkHeapMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {addrs dsRest : List (BitVec 64)}
    {dsCapBytes resVal : Nat} {ext : AllocMap} {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hextra : ∀ q c, ext q = some c → live q = some c)
    (hobjWf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧
      q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap)
    (hliveDom : ∀ q, (∃ c, live q = some c) ↔
      (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨ (∃ c, ext q = some c) ∨
       ∃ r o lcap, H r = some o ∧ o.pay.mpzBuf? = some (q, lcap)))
    (hmpz : LkHeapMpzBounded H) (hResLimbs : limbLenNat resVal < lkMaxMpzLimbs)
    (hout : LkNatOut rt regs live rm resVal p
      (lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m') :
    ∃ H' : LkHeapMap,
      (H' = H ∨ (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
        ∃ eo, H p = none ∧ H' = H.insert p eo ∧ eo.hdr = lkMkMpzHdr ∧
          eo.pay.children = [] ∧ LkObjCsSzWf eo)) ∧
      LkHeapMpzBounded H' ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' ∧
      (p ≠ 0#64 → LiveNatIn H' p resVal ∧ (H p = none ∨ isTaggedScalar p = true)) := by
  have hPackSame : ∀ (regs' : List RegionEntry) (m1 : Mem 64),
      (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
       LkPersistMem LkPersistMap.empty ⋆ F) m1 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 := by
    intro regs' m1 hm1
    have hcore : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m1 := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hm1 :
        ((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆
         (LkPersistMem LkPersistMap.empty ⋆ F)) m1)
      refine sep_iff.mpr ⟨mA, mB, hu, hd, ?_, hB⟩
      exact ⟨regs', live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil,
        (fun _ => Or.inr rfl), hdom, (fun _ => by simp [LkHeapMap.empty]),
        hdelLen, hdelLe, Nat.zero_le _, (by simpa using hliveObjs), hcap0,
        (fun hp => by simpa using hcapPos hp), hextra,
        (fun q o hqo => by rcases hqo with h1 | h2; exact hobjWf q o h1; cases h2),
        (fun q => by
          rw [hliveDom q]; simp only [List.not_mem_nil, false_or]
          constructor
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hr, hm⟩))
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
            · cases hr), hA⟩
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  unfold LkNatOut at hout
  by_cases hsm : resVal ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at hout; rcases hout with ⟨rfl, regs', _, hm1⟩
    have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 resVal)) = true := by
      unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 resVal <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
        omega
      rw [BitVec.and_or_distrib_right, h0]; decide
    exact ⟨H, Or.inl rfl, hmpz, hPackSame regs' m' (by fperm hm1),
      fun _ => ⟨Or.inl (Or.inl ⟨hsm, rfl⟩), Or.inr hsc⟩⟩
  · rw [ite_eq_right hsm] at hout
    rcases hout with ⟨rfl, regs', _, hm1⟩ |
        ⟨regs', lp, limbs, lcap, zcap, _, hp0, hpNs, hpAl, hlp0, hlpNeP, hlpAl,
         hlimLen, hlimPos, hlimTop, hlimVal, hlcapGe, hzcapGe, hlpNone, hpNone, hm1⟩
    · exact ⟨H, Or.inl rfl, hmpz, hPackSame regs' m' (by fperm hm1), fun h => absurd rfl h⟩
    · have hpNotA : p ∉ addrs := fun hmem => by
        have ⟨c, hc⟩ := (hliveDom p).mpr (Or.inl hmem); rw [hpNone] at hc; cases hc
      have hHpNone : H p = none := by
        cases hq : H p with
        | none => rfl
        | some o => exact absurd ((hdom p).mp ⟨o, hq⟩) hpNotA
      let eo : LkHeapObj :=
        { hdr := lkMkMpzHdr, cap := zcap
          pay := .mpz (BitVec.ofNat 32 limbs.length) (BitVec.ofNat 32 limbs.length) lp limbs lcap }
      have hlenBound : limbs.length < lkMaxMpzLimbs := hlimLen ▸ hResLimbs
      have hwfP : eo.pay.Wf eo.hdr zcap := by
        dsimp only [eo, LkObjPayload.Wf, lkMkMpzHdr, lkTagMpz]
        have hzcapLe : zcap ≤ 2 ^ 64 := by
          obtain ⟨_, _, _, _, hM, _⟩ := sep_iff.mp (by fperm hm1 :
            (MultiHeapInv rt regs'
              (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆ _) m')
          exact multiHeapInv_live_cap_le_ns hM (AllocMap.insert_self _ _ _)
        have hlcapLe : lcap ≤ 2 ^ 64 := by
          obtain ⟨_, _, _, _, hM, _⟩ := sep_iff.mp (by fperm hm1 :
            (MultiHeapInv rt regs'
              (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆ _) m')
          have hl : (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) lp = some lcap := by
            rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]
          exact multiHeapInv_live_cap_le_ns hM hl
        refine ⟨rfl, hzcapGe, hzcapLe, (fun h => absurd h hlp0),
          fun _ => ⟨?_, ?_, hlcapGe, hlcapLe⟩⟩
        · have hlt31 : limbs.length < 2 ^ 31 := by unfold lkMaxMpzLimbs at hlenBound; omega
          rw [BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          rw [ite_eq_left (by omega)]; exact Int.natAbs_natCast _
        · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenBound; omega)]
          exact Nat.le_refl _
      have haddrsLt : addrs.length + 1 < 2 ^ 64 := by
        have hndA : (p :: lp :: addrs).Nodup := by
          refine List.nodup_cons.mpr ⟨fun hm => ?_, List.nodup_cons.mpr ⟨fun hm => ?_, hnd⟩⟩
          · rcases List.mem_cons.mp hm with h | h
            · exact hlpNeP h.symm
            · exact hpNotA h
          · have ⟨c, hc⟩ := (hliveDom lp).mpr (Or.inl hm); rw [hlpNone] at hc; cases hc
        have hlt2 := nodup_bv64_nonzero_len_lt hndA fun x hx => by
          rcases List.mem_cons.mp hx with rfl | hx1
          · exact hp0
          · rcases List.mem_cons.mp hx1 with rfl | hx2
            · exact hlp0
            · obtain ⟨ox, hox⟩ := (hdom x).mpr hx2; exact (hobjWf x ox hox).1
        simp only [List.length_cons] at hlt2; omega
      let rm' : LkRtMeta :=
        { rm with
            liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
            liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat }
      have hrmObjs : rm'.liveObjs = (p :: addrs).length := by
        dsimp only [rm']; rw [hliveObjs, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), List.length_cons]
      have hmpz' : LkHeapMpzBounded (H.insert p eo) := fun q o ma ms md ls lc hqo hpay => by
        by_cases hqp : q = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqo; subst hqo
          dsimp only [eo] at hpay; cases hpay; exact hlenBound
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hqo
          exact hmpz q o ma ms md ls lc hqo hpay
      have hcongr := lkHeapObjsMem_congr addrs fun q hq => by
        have hne : q ≠ p := fun h => hpNotA (h ▸ hq)
        exact (lkHeapMap_insert_ne H hne eo).symm
      have hcore : (LkZoneCoreInv rt (H.insert p eo) [] LkHeapMap.empty 0 ext 0 ⋆
          (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
        have hdsEq : lkDelStackMem rm' [] dsRest dsCapBytes =
            lkDelStackMem rm [] dsRest dsCapBytes := rfl
        obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by
          dsimp only [rm', eo]; rw [hdsEq]; fperm hm1 :
          ((MultiHeapInv rt regs' (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆
            lkRtMetaMem rt rm' ⋆ lkDelStackMem rm' [] dsRest dsCapBytes ⋆
            (eo.atPtr p ⋆ lkHeapObjsMem H addrs) ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
           (LkPersistMem LkPersistMap.empty ⋆ F)) m')
        refine sep_iff.mpr ⟨mA, mB, hu, hd, ?_, hB⟩
        refine ⟨regs', AllocMap.insert (AllocMap.insert live lp lcap) p zcap, rm',
          p :: addrs, dsRest, dsCapBytes,
          List.nodup_cons.mpr ⟨hpNotA, hnd⟩, List.Pairwise.nil, (fun _ => Or.inr rfl),
          (fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [LkHeapMap.insert]
            · simp [LkHeapMap.insert, hqp, hdom q]),
          (fun _ => by simp [LkHeapMap.empty]),
          hdelLen, hdelLe, Nat.zero_le _, (by simpa using hrmObjs), hcap0,
          (fun hpos => by
            obtain ⟨h1, h2, h3, h4, h5⟩ := hcapPos hpos
            have hneP : rm.delStack ≠ p := fun h => by rw [h, hpNone] at h2; cases h2
            have hneL : rm.delStack ≠ lp := fun h => by rw [h, hlpNone] at h2; cases h2
            exact ⟨h1, by rw [AllocMap.insert_ne _ hneP, AllocMap.insert_ne _ hneL]; exact h2,
              h3, h4, by simpa using h5⟩),
          (fun q c hqc => by
            have hl := hextra q c hqc
            have hneP : q ≠ p := fun h => by rw [h, hpNone] at hl; cases hl
            have hneL : q ≠ lp := fun h => by rw [h, hlpNone] at hl; cases hl
            rw [AllocMap.insert_ne _ hneP, AllocMap.insert_ne _ hneL]; exact hl),
          (fun q o hqo => by
            rcases hqo with h1 | h2
            · by_cases hqp : q = p
              · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at h1
                subst h1
                refine ⟨hp0, hpNs, hpAl, by dsimp only [eo, lkMkMpzHdr]; decide,
                  AllocMap.insert_self _ _ _, hwfP, fun d l hdl => ?_⟩
                dsimp only [eo, LkObjPayload.mpzBuf?] at hdl
                rw [ite_eq_right hlp0] at hdl
                injection hdl with hdl'; injection hdl' with hdEq hlEq
                subst hdEq; subst hlEq
                exact ⟨hlp0, hlpNeP, by rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]⟩
              · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at h1
                have hw := hobjWf q o h1
                have hneL : q ≠ lp := fun h => by rw [h, hlpNone] at hw; cases hw.2.2.2.2.1
                refine ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1,
                  by rw [AllocMap.insert_ne _ hqp, AllocMap.insert_ne _ hneL]; exact hw.2.2.2.2.1,
                  hw.2.2.2.2.2.1, fun d l hdl => ?_⟩
                have ⟨a, b, hl⟩ := hw.2.2.2.2.2.2 d l hdl
                have hdP : d ≠ p := fun h => by rw [h, hpNone] at hl; cases hl
                have hdL : d ≠ lp := fun h => by rw [h, hlpNone] at hl; cases hl
                exact ⟨a, b, by rw [AllocMap.insert_ne _ hdP, AllocMap.insert_ne _ hdL]; exact hl⟩
            · cases h2),
          (fun q => by
            by_cases hqp : q = p
            · subst hqp; simp [AllocMap.insert_self]
            · rw [AllocMap.insert_ne _ hqp]
              by_cases hql : q = lp
              · subst hql
                simp only [AllocMap.insert_self, Option.some.injEq, exists_eq', true_iff]
                right; right; right; right
                exact ⟨p, eo, lcap, Or.inl (by simp [LkHeapMap.insert]),
                  by dsimp only [eo, LkObjPayload.mpzBuf?]; rw [ite_eq_right hlp0]⟩
              · rw [AllocMap.insert_ne _ hql, hliveDom q]
                simp only [List.mem_cons, hqp, false_or, List.not_mem_nil]
                constructor
                · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (Or.inl h3))
                  · have hrne : r ≠ p := fun h => by rw [h, hHpNone] at hr; cases hr
                    exact Or.inr (Or.inr (Or.inr
                      ⟨r, o, lc, Or.inl (by rw [lkHeapMap_insert_ne _ hrne]; exact hr), hm⟩))
                · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
                  · exact Or.inl h1
                  · exact Or.inr (Or.inl h2)
                  · exact Or.inr (Or.inr (Or.inl h3))
                  · by_cases hrp : r = p
                    · subst hrp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hr
                      subst hr; dsimp only [eo, LkObjPayload.mpzBuf?] at hm
                      rw [ite_eq_right hlp0] at hm
                      injection hm with hm'; injection hm' with hqEq _
                      exact absurd hqEq.symm hql
                    · rw [lkHeapMap_insert_ne _ hrp] at hr
                      exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
                  · cases hr),
          by
            have hcons : lkHeapObjsMem (H.insert p eo) (p :: addrs) =
                (eo.atPtr p ⋆ lkHeapObjsMem H addrs) := by
              simp only [lkHeapObjsMem, lkHeapMap_insert_self, ← hcongr]
            rw [hcons]; exact hA⟩
      have hNat' : LiveNatIn (H.insert p eo) p resVal :=
        Or.inl (Or.inr ⟨Nat.lt_of_not_ge hsm, eo,
          BitVec.ofNat 32 limbs.length, BitVec.ofNat 32 limbs.length, lp, limbs, lcap,
          by simp [LkHeapMap.insert], by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide,
          rfl, hlp0,
          (by rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenBound; omega)]),
          hlimPos, hlimTop, hlimVal⟩)
      exact ⟨H.insert p eo,
        Or.inr ⟨hp0, hpNs, eo, hHpNone, rfl, rfl, rfl, fun _ _ h => by cases h⟩,
        hmpz', sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩,
        fun _ => ⟨hNat', Or.inl hHpNone⟩⟩

public section

/-- `LkRcAcc`-exact `LkTwoZoneExtInv`-native specification for `lk_nat_sub(rt, pool, a, b)` when
`b ≤ lkMaxSmallNat`: guarantees `H' = H` (OOM or small scalar) OR single-object fresh `LkMpz`
insertion `H' = H.insert p eo` with `eo.hdr = lkMkMpzHdr` (`rc = 1#32`) and `eo.pay.children = []`!
-/
@[expose] def lkNatSubRcTwoZoneExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (aVal bVal : Nat) (ext : AllocMap) (F : Mem 64 → Prop),
      bVal ≤ lkMaxSmallNat ∧ LkHeapMpzBounded H ∧
      LiveNatIn H a aVal ∧ LiveNatIn H b bVal ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (p : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        (H' = H ∨ (p ≠ 0#64 ∧ isTaggedScalar p = false ∧
          ∃ eo, H p = none ∧ H' = H.insert p eo ∧ eo.hdr = lkMkMpzHdr ∧
            eo.pay.children = [] ∧ LkObjCsSzWf eo)) →
        LkHeapMpzBounded H' →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (p ≠ 0#64 → LiveNatIn H' p (aVal - bVal) ∧ (H p = none ∨ isTaggedScalar p = true)) →
        Q (p, ()) m'

theorem lkNatSubRcTwoZoneExtSpec_mono : SpecMono lkNatSubRcTwoZoneExtSpec := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q1 Q2 _ _ ⟨H, aV, bV, ext, F, h1, h2, h3, h4, hm, hQ⟩ himp
  exact ⟨H, aV, bV, ext, F, h1, h2, h3, h4, hm,
    fun p H' m' hEq hmpz hm' hp => himp _ _ (hQ p H' m' hEq hmpz hm' hp)⟩

/-- Real compiled FrameCalc WP for `lk_nat_sub.body` against `lkNatSubRcTwoZoneExtSpec`! -/
theorem lk_nat_sub_rc_wp (Γ : Env)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatSubRcTwoZoneExtSpec xs m Q X → Func.wp Γ lk_nat_sub.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m Q X ⟨H, aVal, bVal, ext, F, hbSmall, hmpz, haLive, hbLive, hm, hQ⟩
  dsimp only [Func.wp, lk_nat_sub, lk_nat_sub_body]
  obtain ⟨Rble, hmBle⟩ := lkTwoZoneExt_liveNatPair_readOnly_ns hmpz hbSmall haLive hbLive hm
  refine wp_call_spec hBle ⟨aVal, bVal, Rble, hmBle, ?_⟩
  by_cases hle : aVal ≤ bVal
  · rw [ite_eq_left hle]
    have hsub0 : aVal - bVal = 0 := by omega
    sym => fsteps; ftactic =>
      refine hQ 1#64 H m (Or.inl rfl) hmpz hm fun _ => ?_
      rw [hsub0]
      exact ⟨Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; omega, rfl⟩), Or.inr (by decide)⟩
  · rw [ite_eq_right hle]
    have hbEq : b = lkBox (BitVec.ofNat 64 bVal) := by
      rcases hbLive with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
      · rfl
      · omega
      · omega
    have hbSc : isTaggedScalar b = true := by
      rw [hbEq]; unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 bVal <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]; omega
      rw [BitVec.and_or_distrib_right, h0]; decide
    have hboxShr : ∀ n : Nat, n ≤ lkMaxSmallNat →
        (lkBox (BitVec.ofNat 64 n) >>> (1 : BitVec 64)).toNat = n := fun n hn => by
      have hlt : n < 2 ^ 63 := by unfold lkMaxSmallNat at hn; omega
      have heq : (lkBox (BitVec.ofNat 64 n) >>> (1 : BitVec 64)) = BitVec.ofNat 64 n := by
        unfold lkBox; apply BitVec.eq_of_getLsbD_eq; intro i hi
        rw [BitVec.ushiftRight_eq', BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or,
          BitVec.getLsbD_shiftLeft, show (1 : BitVec 64).toNat = 1 from rfl,
          BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat]
        by_cases h63 : i < 63
        · have hlt64 : 1 + i < 64 := by omega
          have hge1 : ¬ (1 + i < 1) := by omega
          have h1b : Nat.testBit 1 (1 + i) = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
            have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 1 + i by omega)
            rw [Nat.div_eq_of_lt (by omega)]; rfl
          have hsub : 1 + i - 1 = i := by omega
          simp only [hlt64, hge1, hsub, h1b, decide_true, decide_false, Bool.not_false,
            Bool.true_and, Bool.and_false, Bool.or_false, hi]
        · have hi63 : i = 63 := by omega
          subst hi63
          have hbit63 : Nat.testBit n 63 = false := by
            rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hlt]; rfl
          simp [hbit63]
      rw [heq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := by rw [hbEq]; exact hboxShr bVal hbSmall
    by_cases haS : aVal ≤ lkMaxSmallNat
    · have haEq : a = lkBox (BitVec.ofNat 64 aVal) := by
        rcases haLive with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
        · rfl
        · omega
        · omega
      have haOdd : (a &&& 1#64) ≠ 0#64 := by
        rw [haEq]; unfold lkBox
        have h0 : ((BitVec.ofNat 64 aVal <<< (1 : Nat)) &&& 1#64) = 0#64 := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
            show (1#64 : BitVec 64).toNat = 1 from rfl,
            show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]; omega
        rw [BitVec.and_or_distrib_right, h0]; decide
      have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := by rw [haEq]; exact hboxShr aVal haS
      have hsubBv : (a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64)) =
          BitVec.ofNat 64 (aVal - bVal) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega), hshA, hshB,
          BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at haS; omega)]
      sym => fsteps; ftactic =>
        have hboxEq : (((a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64))) <<<
            (1 : BitVec 64)) ||| (1 : BitVec 64) = lkBox (BitVec.ofNat 64 (aVal - bVal)) := by
          rw [hsubBv]; rfl
        have hscR : isTaggedScalar (lkBox (BitVec.ofNat 64 (aVal - bVal))) = true := by
          unfold isTaggedScalar lkBox
          have h0 : ((BitVec.ofNat 64 (aVal - bVal) <<< (1 : Nat)) &&& 1#64) = 0#64 := by
            apply BitVec.eq_of_toNat_eq
            simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
              show (1#64 : BitVec 64).toNat = 1 from rfl,
              show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
            omega
          rw [BitVec.and_or_distrib_right, h0]; decide
        change Q ((((a >>> (1 : BitVec 64)) - (b >>> (1 : BitVec 64))) <<<
          (1 : BitVec 64)) ||| (1 : BitVec 64), ()) m
        rw [hboxEq]
        exact hQ _ H m (Or.inl rfl) hmpz hm fun _ => ⟨Or.inl (Or.inl ⟨by omega, rfl⟩), Or.inr hscR⟩
    · rcases haLive with (⟨hleA, _⟩ | ⟨_, eA, maA, msA, mdA, lsA, lcA, hoA, _, hpayA,
          hmdA, hszA, hposA, htopA, hvalA⟩) | ⟨_, _, _, po, hp, _⟩
      · exact absurd hleA haS
      · have hwfH0 := lkTwoZoneExt_heapWf hm
        have haNs : isTaggedScalar a = false := (hwfH0 a eA hoA).2
        rcases sep_pure_l.mp hm with ⟨_, hm1⟩
        obtain ⟨mCore, mRest0, hu0, hd0, hCore, hRest0⟩ := sep_iff.mp (by fperm hm1 :
          (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
           (LkPersistMem LkPersistMap.empty ⋆ F)) m)
        rcases hCore with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _,
          hdelLen, hdelLe, _, hliveObjs, hcap0, hcapPos, hextra, hobjWf, hliveDom, hmCore⟩
        have hliveObjs0 : rm.liveObjs = addrs.length := by simpa using hliveObjs
        have hcapPos0 : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
            rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap :=
          fun hp => by simpa using hcapPos hp
        have hobjWf0 : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧
            q.toNat % 16 = 0 ∧ o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
            ∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
              mpD ≠ 0#64 ∧ mpD ≠ q ∧ live mpD = some lcap :=
          fun q o hq => hobjWf q o (Or.inl hq)
        have hliveDom0 : ∀ q, (∃ c, live q = some c) ↔
            (q ∈ addrs ∨ (0 < rm.delCap ∧ q = rm.delStack) ∨ (∃ c, ext q = some c) ∨
             ∃ r o lcap, H r = some o ∧ o.pay.mpzBuf? = some (q, lcap)) := fun q => by
          rw [hliveDom q]; simp only [List.not_mem_nil, false_or]
          constructor
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr | hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, hr, hm⟩))
            · cases hr
          · rintro (h1 | h2 | h3 | ⟨r, o, lc, hr, hm⟩)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h2)
            · exact Or.inr (Or.inr (Or.inl h3))
            · exact Or.inr (Or.inr (Or.inr ⟨r, o, lc, Or.inl hr, hm⟩))
        have hmFull : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
            lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m := by
          have h0 := sep_iff.mpr ⟨mCore, mRest0, hu0, hd0, hmCore, hRest0⟩; fperm h0
        obtain ⟨mObjs, mOuter, huO, hdO, hObjsM, hOuterM⟩ := sep_iff.mp (by fperm hmFull :
          (lkHeapObjsMem H addrs ⋆
           (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
            LkPersistMem LkPersistMap.empty ⋆ F)) m)
        obtain ⟨Ro, hRo, hRoBack⟩ := lkHeapObjsMem_extract_one_ns hoA hnd ((hdom a).mp ⟨eA, hoA⟩)
          (by rw [sep_emp]; exact hObjsM)
        have hmA : (eA.atPtr a ⋆ Ro ⋆ MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
            lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
            LkPersistMem LkPersistMap.empty ⋆ F) m := by
          have h0 := sep_iff.mpr ⟨mObjs, mOuter, huO, hdO, hRo, hOuterM⟩; fperm h0
        have hlenMaxA : lsA.length < lkMaxMpzLimbs := hmpz a eA maA msA mdA lsA lcA hoA hpayA
        have haEv : (a &&& 1#64) = 0#64 := (isTaggedScalar_false_iff_and1_eq a).mp haNs
        have hbOdd : (b &&& 1#64) ≠ 0#64 := bne_iff_ne.mp hbSc
        have hna64 : (msA.setWidth 64).toNat = lsA.length := by
          rw [BitVec.toNat_setWidth, hszA,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have hnaNe0 : msA.setWidth 64 ≠ 0#64 := fun hz => by
          have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this; omega
        have hnaLtMax : (msA.setWidth 64).toNat < 0x0FFFFFFF := by
          rw [hna64]; unfold lkMaxMpzLimbs at hlenMaxA; exact hlenMaxA
        have hna1ToNat : (msA.setWidth 64 + 1#64).toNat = lsA.length + 1 := by
          rw [BitVec.toNat_add, hna64, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have hshl3 : ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat =
            (lsA.length + 1) * 8 := by
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna1ToNat,
            show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        have hnaShl3 : (msA.setWidth 64 <<< (3 : BitVec 64)) =
            BitVec.ofNat 64 (lsA.length * 8) := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, hna64, BitVec.toNat_ofNat,
            show (3 : BitVec 64).toNat = 3 from rfl, Nat.shiftLeft_eq,
            Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega)]
        let Ra : Mem 64 → Prop :=
          LeanObjHdr.bytesRep.atPtr a eA.hdr ⋆ cell (t := i32) (a + 8#64) maA ⋆
          cell (t := i32) (a + 12#64) msA ⋆ cell64 (a + 16#64) mdA ⋆
          region (a + 24#64) (eA.cap - 24) ⋆
          region (mdA + BitVec.ofNat 64 (lsA.length * 8)) (lcA - lsA.length * 8)
        let Rtail : Mem 64 → Prop :=
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
          LkPersistMem LkPersistMap.empty ⋆ F
        have hCloseObjs : ∀ {G : Mem 64 → Prop} {m' : Mem 64},
            (Ra ⋆ array64 mdA lsA ⋆ Ro ⋆ G) m' → (lkHeapObjsMem H addrs ⋆ G) m' :=
          fun {G m'} hm' => by
            have hA : ((eA.atPtr a ⋆ Ro) ⋆ G) m' := by
              have h1 : (eA.atPtr a ⋆ (Ro ⋆ G)) m' := by
                unfold LkHeapObj.atPtr; rw [hpayA]; dsimp only [LkObjPayload.atPtr]
                rw [ite_eq_right hmdA]; dsimp only [Ra] at hm'; fperm hm'
              fperm h1
            exact sep_mono (fun _ h => by have := hRoBack _ h; rw [sep_emp] at this; exact this) hA
        unfold LkHeapObj.atPtr at hmA; rw [hpayA] at hmA
        dsimp only [LkObjPayload.atPtr] at hmA; rw [ite_eq_right hmdA] at hmA
        sym => fsteps_nogrp; ftactic =>
          refine wp_join_group (fun p m' => p.1 = msA.setWidth 64 + 1#64 ∧ m' = m)
            (fun _ ⟨words, ⟨⟩⟩ m' ⟨hwEq, hm'Eq⟩ => ?_)
            (fun Jw hJw => by sym => fsteps; tactic => exact ⟨rfl, rfl⟩)
          dsimp only at hwEq; subst hwEq; subst hm'Eq
          sym => fsteps_nogrp; ftactic =>
            refine wp_call_spec hMalloc ?_; dsimp only [vals, Arg.val]
            refine ⟨regs, live, lkRtMetaMem rt rm ⋆ Ra ⋆ array64 mdA lsA ⋆ Ro ⋆ Rtail,
              by dsimp only [Ra, Rtail]; fperm hmA, ?_⟩
            rintro lp m1 (⟨rfl, _, hm1⟩ |
              ⟨regs1, lcap, hgeom1, hlpNe, hlpMod, hlcapGe, _, _, _, hlcapFit, hlpNone, hm1⟩)
            · sym => fsteps; ftactic =>
                have hm1c := hCloseObjs
                  (G := MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Rtail) (by fperm hm1)
                have hcore1 : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
                    (LkPersistMem LkPersistMap.empty ⋆ F)) m1 := by
                  obtain ⟨mA1, mB1, hu1, hd1, hA1, hB1⟩ := sep_iff.mp (by
                    dsimp only [Rtail] at hm1c; fperm hm1c :
                    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
                      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
                      lkHeapObjsMem LkHeapMap.empty []) ⋆
                     (LkPersistMem LkPersistMap.empty ⋆ F)) m1)
                  refine sep_iff.mpr ⟨mA1, mB1, hu1, hd1, ?_, hB1⟩
                  exact ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil,
                    fun _ => Or.inr rfl, hdom, (fun _ => by simp [LkHeapMap.empty]),
                    hdelLen, hdelLe, Nat.zero_le _, hliveObjs, hcap0, hcapPos, hextra, hobjWf,
                    hliveDom, hA1⟩
                exact hQ 0#64 H m1 (Or.inl rfl) hmpz
                  (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore1)⟩)
                  (fun h => absurd rfl h)
            · change ((msA.setWidth 64 + 1#64) <<< (3 : BitVec 64)).toNat ≤ lcap at hlcapGe
              rw [hshl3] at hlcapGe
              have hlcapLe : lcap ≤ 2 ^ 64 := by omega
              let Rsc := MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                lkRtMetaMem rt rm ⋆ Ra ⋆ array64 mdA lsA ⋆ Ro ⋆ Rtail
              obtain ⟨dstXs, hdstLen, hm1a⟩ := region_split_array64 (p := lp)
                (n := lsA.length + 1) (cap := lcap) (R := Rsc)
                hlcapGe hlcapLe (by dsimp only [Rsc]; fperm hm1)
              clear hm1 hmA
              let ub := b >>> (1 : BitVec 64)
              let nbBv : BitVec 64 := if ub = 0#64 then 0#64 else 1#64
              have hnaMul8 : (msA.setWidth 64 * 8#64).toNat / 8 = lsA.length := by
                rw [BitVec.toNat_mul, hna64, show (8#64 : BitVec 64).toNat = 8 from rfl,
                  Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hlenMaxA; omega),
                  Nat.mul_div_left _ (by decide)]
              have hnaLtDst : (msA.setWidth 64 * 8#64).toNat / 8 < dstXs.length := by omega
              sym => fsteps_nogrp; ftactic =>
                refine wp_join_group
                  (fun p m2 => p.1 = lp + BitVec.ofNat 64 (lsA.length * 8) ∧ p.2.1 = nbBv ∧
                    (array64 lp (dstXs.take lsA.length) ⋆
                     array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                     region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                       (lcap - (lsA.length + 1) * 8) ⋆ Rsc) m2)
                  (fun _ ⟨bPtr, nb', ⟨⟩⟩ m2 ⟨hbPtr, hnb', hm2⟩ => ?_) (fun Jb hJb => ?_)
                · dsimp only at hbPtr hnb'; subst hbPtr; subst hnb'
                  dsimp only [Rsc, Ra] at hm2
                  sym => fsteps_nogrp; ftactic =>
                    refine wp_call_spec hSub ?_; dsimp only [vals, Arg.val]
                    have htakeA : limbsVal (lsA.take (msA.setWidth 64).toNat) = aVal := by
                      rw [hna64, List.take_length, hvalA]
                    have htakeB : limbsVal ([ub].take nbBv.toNat) = bVal := by
                      dsimp only [nbBv]; by_cases hub0 : ub = 0#64
                      · rw [ite_eq_left hub0]
                        have : bVal = 0 := by rw [← hshB]; change ub.toNat = 0; rw [hub0]; rfl
                        simp [this]
                      · rw [ite_eq_right hub0]; change limbsVal ([ub].take 1) = bVal
                        rw [show [ub].take 1 = [ub] from rfl]
                        dsimp only [limbsVal, ub]; rw [Nat.mul_zero, Nat.add_zero]; exact hshB
                    refine ⟨lsA, [ub], dstXs.take lsA.length,
                      region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                        (lcap - (lsA.length + 1) * 8) ⋆
                      MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                      lkRtMetaMem rt rm ⋆ Ra ⋆ Ro ⋆ Rtail,
                      by rw [hna64]; exact Nat.le_refl _,
                      by dsimp only [nbBv]; split <;> simp,
                      by rw [hna64, List.length_take_of_le (by omega)]; exact Nat.le_refl _,
                      by rw [htakeA, htakeB]; omega, by dsimp only [Ra]; fperm hm2, ?_⟩
                    intro outXs' m3 houtLen htnLeOut hvalOut hm3
                    rw [htakeA, htakeB] at htnLeOut hvalOut ⊢
                    have houtLenEq : outXs'.length = lsA.length := by
                      rw [houtLen, List.length_take_of_le (by omega)]
                    have htnLeA : limbLenNat (aVal - bVal) ≤ lsA.length := by
                      rwa [List.length_take_of_le (by omega)] at htnLeOut
                    have hResLimbs : limbLenNat (aVal - bVal) < lkMaxMpzLimbs := by omega
                    have hjoin : (array64 lp (outXs' ++ [ub]) ⋆
                        region (lp + BitVec.ofNat 64 ((outXs' ++ [ub]).length * 8))
                          (lcap - (outXs' ++ [ub]).length * 8) ⋆
                        (MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                         lkRtMetaMem rt rm ⋆ (lkDelStackMem rm [] dsRest dsCapBytes ⋆
                          lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆
                          LkPersistMem LkPersistMap.empty ⋆ F))) m3 := by
                      have hm3c := hCloseObjs (G :=
                        MultiHeapInv rt regs1 (AllocMap.insert live lp lcap) ⋆
                        lkRtMetaMem rt rm ⋆ array64 lp outXs' ⋆
                        array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                        region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                          (lcap - (lsA.length + 1) * 8) ⋆ Rtail) (by fperm hm3)
                      rw [array64_append, houtLenEq,
                        show BitVec.ofNat 64 (8 * lsA.length) =
                          BitVec.ofNat 64 (lsA.length * 8) by rw [Nat.mul_comm],
                        List.length_append, List.length_singleton, houtLenEq]
                      dsimp only [Rtail] at hm3c; fperm hm3c
                    have hkLe : limbLenNat (aVal - bVal) ≤ (outXs' ++ [ub]).length := by
                      simp [houtLenEq]; omega
                    have hshr := array64_shrink_prefix hkLe (by simp [houtLenEq]; exact hlcapGe)
                      hlcapLe hjoin
                    have htkL : ((outXs' ++ [ub]).take (limbLenNat (aVal - bVal))).length =
                        limbLenNat (aVal - bVal) := List.length_take_of_le hkLe
                    have hkTo : (BitVec.ofNat 64 (limbLenNat (aVal - bVal))).toNat =
                        limbLenNat (aVal - bVal) := by
                      rw [BitVec.toNat_ofNat,
                        Nat.mod_eq_of_lt (by unfold lkMaxMpzLimbs at hResLimbs; omega)]
                    refine wp_call_spec hFinish ?_; dsimp only [vals, Arg.val]
                    refine ⟨regs, regs1, live, rm,
                      (outXs' ++ [ub]).take (limbLenNat (aVal - bVal)), lcap, aVal - bVal,
                      lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
                      lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F,
                      hgeom1, hlpNe, hlpMod, hlpNone, by rw [hkTo, htkL],
                      by rw [htkL]; omega, by rw [htkL]; omega,
                      hlcapLe, by rw [List.take_append_of_le_length (by omega)]; exact hvalOut,
                      by rw [htkL]; fperm hshr, fun p m' hout => by
                        dsimp only [wp]
                        obtain ⟨H', hEq', hmpz', hm', hp'⟩ :=
                          lkNatOut_pack_twoZoneExt_rc hnd hdom hdelLen hdelLe hliveObjs0 hcap0
                            hcapPos0 hextra hobjWf0 hliveDom0 hmpz hResLimbs hout
                        exact hQ p H' m' hEq' hmpz' hm' hp'⟩
                · sym => fsteps_nogrp; ftactic =>
                    rename_i m2 pk hpk hpkLen hm2
                    have hpkSplit : pk = dstXs.take lsA.length ++ [ub] := by
                      rw [hpk, hszA]
                      have hset : ∀ (l : List (BitVec 64)) (k : Nat) (v : BitVec 64),
                          k < l.length → l.set k v = l.take k ++ v :: l.drop (k + 1) := by
                        intro l; induction l with
                        | nil => intro _ _ h; simp at h
                        | cons y ys ihy =>
                          intro k v hk; cases k with
                          | zero => rfl
                          | succ j =>
                            simp only [List.set_cons_succ, List.take_succ_cons,
                              List.drop_succ_cons, List.cons_append]
                            exact congrArg (y :: ·) (ihy j v (by simp at hk; omega))
                      have hdNil : dstXs.drop (lsA.length + 1) = [] :=
                        List.drop_eq_nil_of_le (by omega)
                      change dstXs.set lsA.length ub = _
                      rw [hset dstXs lsA.length ub (by omega), hdNil]
                    have hm2s : (array64 lp (dstXs.take lsA.length) ⋆
                        array64 (lp + BitVec.ofNat 64 (lsA.length * 8)) [ub] ⋆
                        region (lp + BitVec.ofNat 64 ((lsA.length + 1) * 8))
                          (lcap - (lsA.length + 1) * 8) ⋆ Rsc) m2 := by
                      rw [hpkSplit, array64_append, List.length_take_of_le (by omega),
                        show BitVec.ofNat 64 (8 * lsA.length) =
                          BitVec.ofNat 64 (lsA.length * 8) by rw [Nat.mul_comm]] at hm2
                      fperm hm2
                    refine wp_join_group (fun p m' => p.1 = nbBv ∧ m' = m2)
                      (fun _ ⟨nb0, ⟨⟩⟩ m' ⟨hnb0, hm'⟩ => by
                        dsimp only [Blocks.get, wp, vals, Arg.val] at hnb0 ⊢
                        subst hnb0; subst hm'
                        exact hJb (lp + (msA.setWidth 64 <<< (3 : BitVec 64)), nbBv, ()) m2
                          ⟨by rw [hnaShl3], rfl, hm2s⟩) (fun Jn hJn => ?_)
                    by_cases hub0 : ub = 0#64
                    · sym => fsteps; tactic => simp [nbBv, hub0]
                    · sym => fsteps; tactic => simp [nbBv, hub0]
      · unfold LkPersistMap.empty at hp; cases hp

end

/-! ## 2. Exact `LkRcAcc` `isNatSucc` Helper (`.lit (.natVal n)` Branch) & Main Extern -/

private theorem sfu_isNatSucc_step1_state {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {H H1 R pred n}
    {dyn : SfTcDyn} {cs : SfTcCaches} {R_pin : BitVec 64 → Nat}
    (hwfH : LkHeapWf H) (hndH : LkHeapNoDanglingH H) (htc : LkHeapTcWf cfg.base.M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs0 : ∀ p o, H p = some o → LkObjCsSzWf o)
    (hrc : LkRcInv H (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q))
    (hRlive : ∀ p, rcSupp (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env R q) p → LkLiveObjAtH H p)
    (hEq1 : H1 = H ∨ (pred ≠ 0#64 ∧ isTaggedScalar pred = false ∧
      ∃ eo, H pred = none ∧ H1 = H.insert pred eo ∧ eo.hdr = lkMkMpzHdr ∧
        eo.pay.children = [] ∧ LkObjCsSzWf eo))
    (hmpz1 : LkHeapMpzBounded H1)
    (hpred : pred ≠ 0#64 →
      LiveNatIn H1 pred (n - 1) ∧ (H pred = none ∨ isTaggedScalar pred = true)) :
    H ⊆_heap H1 ∧ LkHeapWf H1 ∧ LkHeapNoDanglingH H1 ∧ LkHeapTcWf cfg.base.M H1 ∧
    LkHeapMpzWf H1 ∧ LkHeapMpzBoundWf H1 ∧ (∀ q o, H1 q = some o → LkObjCsSzWf o) ∧
    LkRcInv H1 (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
      rcFull cfg.R_env (if pred = 0#64 then R else rcAdd1 R pred) q) ∧
    (∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc cs r + R_pin r) +
      rcFull cfg.R_env (if pred = 0#64 then R else rcAdd1 R pred) r) q →
      LkLiveObjAtH H1 q) := by
  rcases hEq1 with rfl | ⟨hp0, hpNs, eoP, hHnone, rfl, hhdrP, hchP, hcsP⟩
  · refine ⟨LkHeapLe.refl _, hwfH, hndH, htc, hmpz, hmpzB, hcs0, ?_, ?_⟩
    · by_cases h0 : pred = 0#64
      · rw [ite_eq_left h0]; exact hrc
      · rw [ite_eq_right h0]
        obtain ⟨hpredLive, hFrSc⟩ := hpred h0
        have hsc : isTaggedScalar pred = true := by
          rcases hFrSc with hnone | hsc
          · rcases hpredLive with (⟨_, rfl⟩ | ⟨_, _, _, _, _, _, _, ho, _⟩) | ⟨_, _, _, _, hp, _⟩
            · unfold isTaggedScalar lkBox
              have h0' : ((BitVec.ofNat 64 (n - 1) <<< (1 : Nat)) &&& 1#64) = 0#64 := by
                apply BitVec.eq_of_toNat_eq
                simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
                  show (1#64 : BitVec 64).toNat = 1 from rfl,
                  show (0#64 : BitVec 64).toNat = 0 from rfl,
                  Nat.and_one_is_mod, Nat.shiftLeft_eq]; omega
              rw [BitVec.and_or_distrib_right, h0']; decide
            · rw [hnone] at ho; cases ho
            · cases hp
          · exact hsc
        obtain ⟨addrs, hacc⟩ := hrc
        refine ⟨addrs, hacc.1, hacc.2.1, fun q o hqo => ?_⟩
        have hqp : q ≠ pred := fun h => by subst h; rw [(hwfH q o hqo).2] at hsc; cases hsc
        have hEqQ : rcFull cfg.R_env (rcAdd1 R pred) q = rcFull cfg.R_env R q := by
          unfold rcFull rcAdd1; rw [ite_eq_right hqp, Nat.add_zero]
        dsimp only; rw [hEqQ]; exact hacc.2.2 q o hqo
    · intro q hq; by_cases h0 : pred = 0#64
      · rw [ite_eq_left h0] at hq; exact hRlive q hq
      · rw [ite_eq_right h0] at hq
        by_cases hqp : q = pred
        · subst hqp; exact liveNatIn_liveObjAt (hpred h0).1
        · exact hRlive q (by
            unfold rcSupp rcFull at hq ⊢; dsimp only at hq ⊢
            unfold rcAdd1 at hq; rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hq)
  · rw [ite_eq_right hp0]
    have hle1 := lkHeapLe_of_alloc (obj := eoP) hHnone
    obtain ⟨hpredLive, _⟩ := hpred hp0
    have hwf1 : LkHeapWf (H.insert pred eoP) := fun q o hq => by
      by_cases hqp : q = pred
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwfH q o hq
    have hnd1 : LkHeapNoDanglingH (H.insert pred eoP) := by
      have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert pred eoP) q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle1 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      intro q o hq c hc; by_cases hqp : q = pred
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; rw [hchP] at hc; cases hc
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hndH q o hq c hc)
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
          exact hndH r or0 hor0 c hcMem
      by_cases hqp : q = pred
      · subst hqp
        have htagMpz : eoP.hdr.tag.toNat = lkTagMpz := by rw [hhdrP]; decide
        have hnotE : ∀ t objs sc, t < 12 →
            LkTwoZoneCtor (H.insert q eoP) LkPersistMap.empty q t objs sc → False := by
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
        exact htc.2.2 q ex (liveExprIn_mono_on hleBack hclDom (Or.inr (Or.inr ⟨o1, ho1⟩)) hex)
    have hmpzW1 : LkHeapMpzWf (H.insert pred eoP) := fun q o a s d ls c hq hpay => by
      by_cases hqp : q = pred
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq; subst hq
        rcases hpredLive with (⟨_, hbox⟩ | ⟨_, eo', ma', ms', md', ls', lc', ho', _, hpay',
            hmd', hms', hpos', htop', _⟩) | ⟨_, _, _, _, hp', _⟩
        · rw [hbox] at hpNs
          have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 (n - 1))) = true := by
            unfold isTaggedScalar lkBox
            have h0' : ((BitVec.ofNat 64 (n - 1) <<< (1 : Nat)) &&& 1#64) = 0#64 := by
              apply BitVec.eq_of_toNat_eq
              simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
                show (1#64 : BitVec 64).toNat = 1 from rfl,
                show (0#64 : BitVec 64).toNat = 0 from rfl,
                Nat.and_one_is_mod, Nat.shiftLeft_eq]; omega
            rw [BitVec.and_or_distrib_right, h0']; decide
          rw [hsc] at hpNs; cases hpNs
        · simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at ho'; subst ho'
          rw [hpay] at hpay'; injection hpay' with _ hs' hd' hls' _
          subst hs'; subst hd'; subst hls'; exact ⟨hmd', hms', hpos', htop'⟩
        · cases hp'
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hmpz q o a s d ls c hq hpay
    have hcs1 : ∀ q o, (H.insert pred eoP) q = some o → LkObjCsSzWf o := fun q o hq => by
      by_cases hqp : q = pred
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; exact hcsP
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hcs0 q o hq
    let R_tot : BitVec 64 → Nat :=
      fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
    have hsumP :
        (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
          rcFull cfg.R_env (rcAdd1 R pred) q) = rcAdd1 R_tot pred := by
      funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
    obtain ⟨addrs, hacc⟩ := hrc
    have hRtotP0 : R_tot pred = 0 := by
      by_cases hz : R_tot pred = 0
      · exact hz
      · exfalso
        rcases hRlive pred (Nat.pos_of_ne_zero hz) with h0 | hsc | ⟨_, ho⟩
        · exact hp0 h0
        · rw [hpNs] at hsc; cases hsc
        · rw [hHnone] at ho; cases ho
    have hrc1 : LkRcInv (H.insert pred eoP) (rcAdd1 R_tot pred) :=
      ⟨pred :: addrs, lkRcAcc_alloc_leaf hacc hndH hp0 hpNs hHnone
        (by rw [hhdrP]; rfl) hRtotP0 (by rw [hchP]; intro _ h; cases h)⟩
    have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert pred eoP) q := fun q hq =>
      hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
        let ⟨oq', hoq', _⟩ := hle1 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
    have hRlive1 : ∀ q, rcSupp (rcAdd1 R_tot pred) q → LkLiveObjAtH (H.insert pred eoP) q :=
      fun q hq => by
        unfold rcSupp rcAdd1 at hq
        by_cases hqp : q = pred
        · subst hqp; exact Or.inr (Or.inr ⟨eoP, by simp [LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup q (hRlive q hq)
    exact ⟨hle1, hwf1, hnd1, htc1, hmpzW1, hmpz1, hcs1, hsumP.symm ▸ hrc1, hsumP.symm ▸ hRlive1⟩

private theorem sfu_isNatSucc_steal_ctor {M : Nat} {H : LkHeapMap} {p ch : BitVec 64}
    {eo : LkHeapObj} (hfresh : H p = none) (hp0 : p ≠ 0#64) (hpNs : isTaggedScalar p = false)
    (hwf : LkHeapWf H) (hnd : LkHeapNoDanglingH H) (htc : LkHeapTcWf M H)
    (hmpz : LkHeapMpzWf H) (hmpzB : LkHeapMpzBoundWf H)
    (hcs : ∀ q o, H q = some o → LkObjCsSzWf o)
    (hchLive : LkLiveObjAtH H ch) (hchPay : eo.pay.children = [ch])
    (hnm : ∀ a s d ls c, eo.pay ≠ .mpz a s d ls c)
    (heoTag : eo.hdr.tag.toNat = 0 ∨ eo.hdr.tag.toNat = 9) (heoCs : LkObjCsSzWf eo) :
    H ⊆_heap H.insert p eo ∧ LkHeapWf (H.insert p eo) ∧ LkHeapNoDanglingH (H.insert p eo) ∧
    LkHeapTcWf M (H.insert p eo) ∧ LkHeapMpzWf (H.insert p eo) ∧
    LkHeapMpzBoundWf (H.insert p eo) ∧ (∀ q o, (H.insert p eo) q = some o → LkObjCsSzWf o) := by
  have hle := lkHeapLe_of_alloc (obj := eo) hfresh
  have hup : ∀ q, LkLiveObjAtH H q → LkLiveObjAtH (H.insert p eo) q := fun q hq =>
    hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
      let ⟨oq', hoq', _⟩ := hle q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
  refine ⟨hle, fun q o hq => by
      by_cases hqp : q = p
      · subst hqp; exact ⟨hp0, hpNs⟩
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hwf q o hq,
    fun q o hq c hc => by
      by_cases hqp : q = p
      · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hq
        subst hq; rw [hchPay, List.mem_singleton] at hc; exact hup c (hc ▸ hchLive)
      · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hq; exact hup c (hnd q o hq c hc),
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

private theorem sfu_isNatSucc_lit_step {InBound bud env oc lkenv v okV}
    {cfg : SfUnifiedTcCfg InBound bud env oc lkenv v okV} {Ψ fvSt H R A F Δ lps k e np n m}
    {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hm : SfUnifiedTcInvAt cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (heOrig : LiveExprIn H e (.lit (.natVal n))) (hn : LiveNatIn H np n) (hnPos : 0 < n)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, LkExpr.lit (.natVal n) ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) →
      Q (r, ()) m') :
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
  rcases hm with ⟨hFr, dyn, cs, R_pin, hdisjA, hwfH, hndH, htc, hmpz, hmpzB, hcs0, hrc, hRlive,
    hcs, hfl, hcompat, hndV, hch, hlp, hrlp, hmem⟩
  let Frest : Mem 64 → Prop :=
    lkTypeCheckerMem cfg.base.tc cfg.base.st dyn.head dyn.numIdx cfg.base.pool cfg.base.defSafety
      dyn.er dyn.lpP dyn.recD dyn.maxRecD dyn.fl dyn.err dyn.pad dyn.d1 dyn.d2 dyn.dn
      cfg.base.hooks cfg.base.natMax ⋆
    cell64 cfg.base.st cfg.base.rt ⋆ cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆
    cell64 (cfg.base.st + 16#64) cfg.base.envP ⋆ region (cfg.base.st + 24#64) 16 ⋆
    cs.mem cfg.base.st ⋆
    cell64 (cfg.base.st + 208#64) (lkTcEnvVerTag cfg.base.envP cfg.base.envVer) ⋆
    lkEnvLiveMemVerCov H cfg.R_env cfg.base.envP cfg.base.envVer lkenv ⋆
    SfUnifiedHooksMem cfg Ψ ⋆ F
  have hfpRc : LiveFootprint H (sfRcReach cfg H R) :=
    liveFootprint_reach hndH fun q hq =>
      hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; omega)
  have h1Live : LiveNatIn H 3#64 1 := Or.inl (Or.inl ⟨by decide, rfl⟩)
  refine ⟨H, n, 1, allocMapUnion cs.bufLive A, Frest, by decide, htc.1, hn, h1Live,
    by dsimp only [Frest]; fperm hmem, fun pred H1 m1 hEq1 hmpz1 hm1 hpred => ?_⟩
  obtain ⟨hle1, hwf1, hnd1, htc1, hmpzW1, hmpzB1, hcs1, hrc1, hRlive1⟩ :=
    sfu_isNatSucc_step1_state hwfH hndH htc hmpz hmpzB hcs0 hrc hRlive hEq1 hmpz1 hpred
  have hR0 : ∀ q, rcSupp (fun r => (rcUnit dyn.head r + sfTcCachesMapRc cs r + R_pin r) +
      cfg.R_env r) q → LkLiveObjAtH H q :=
    fun q hq => hRlive q (by unfold rcSupp at hq ⊢; dsimp only at hq ⊢; unfold rcFull; omega)
  have hInv1 : SfUnifiedTcInvAt cfg Ψ fvSt H1
      (if pred = 0#64 then R else rcAdd1 R pred, A, F) Δ lps k m1 :=
    sfu_repack_mono hFr hdisjA hle1 hwf1 hnd1 htc1 hmpzW1 hmpzB1 hcs1 hndH hRlive1 hR0
      hrc1 hcs hfl hcompat hndV hch hlp hrlp (by dsimp only [Frest] at hm1; fperm hm1)
  dsimp only; by_cases hp0 : pred = 0#64
  · rw [ite_eq_left hp0]; rw [ite_eq_left hp0] at hInv1
    exact sfu_setErr_spec hInv1 (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H2 m2 hle2 hm2 =>
      hQ 0#64 H2 m2 (hle1.trans hle2).to_on
        (by rw [ite_eq_left rfl]; exact hm2) fun h => absurd rfl h
  · rw [ite_eq_right hp0]; rw [ite_eq_right hp0] at hInv1 hrc1 hRlive1
    obtain ⟨hpredLive, _⟩ := hpred hp0
    obtain ⟨regs1, live1, rm1, R1, hmU1, _, hKeep1, hIns1⟩ := lkTwoZoneExt_unpack_mh hm1
    refine ⟨regs1, live1, rm1, R1, hmU1, fun m1' _ hm1' => ?_,
      fun plit m2 ⟨regs2, cap2, hgeom2, hpl0, hplAl, hplNs, h16le, hcapAc2, hnone2, hm2⟩ => ?_⟩
    · have hm1'Inv : SfUnifiedTcInvAt cfg Ψ fvSt H1 (rcAdd1 R pred, A, F) Δ lps k m1' :=
        sfu_repack_mono hFr hdisjA hle1 hwf1 hnd1 htc1 hmpzW1 hmpzB1 hcs1 hndH hRlive1 hR0
          hrc1 hcs hfl hcompat hndV hch hlp hrlp
          (by have h := hKeep1 regs1 m1' (sameRegionsGeom_refl regs1) hm1'
              dsimp only [Frest] at h; fperm h)
      refine sfu_lk_dec_spec hm1'Inv fun _ H2 m2 hle12 hm2 => ?_
      have hle02 : LkHeapLeOn (sfRcReach cfg H R) H H2 :=
        hle1.to_on.trans (hle12.anti (heapReach_of_heapLeOn hfpRc hle1.to_on
          fun _ hp => TwoZoneReach.root hp))
      exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm2
        (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H3 m3 hle23 hm3 =>
          hQ 0#64 H3 m3 (hle02.trans (hle23.to_on.anti (heapReach_of_heapLeOn hfpRc hle02
            fun _ hp => TwoZoneReach.root hp)))
            (by rw [ite_eq_left rfl]; exact hm3) fun h => absurd rfl h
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
        dsimp only [eoL, LkObjPayload.atPtr, array64]
        simp only [List.length_cons, List.length_nil]
        rw [show (8 + 1 * 8 + 0 : Nat) = 16 from rfl,
          show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, bytes_nil, sep_emp, sep_emp]
        fperm hm2
      obtain ⟨hH1plNone, hm2Ext⟩ := hIns1 plit cap2 regs2 m2 eoL.hdr eoL.pay hgeom2 hpl0
        hplAl hplNs (by dsimp only [eoL, lkMkCtorHdr]; decide) hnone2 hwfPL rfl hm2'
      let H2 := H1.insert plit eoL
      have hpredLive1 : LkLiveObjAtH H1 pred := liveNatIn_liveObjAt hpredLive
      obtain ⟨hle12, hwf2, hnd2, htc2, hmpzW2, hmpzB2, hcs2⟩ :=
        sfu_isNatSucc_steal_ctor (eo := eoL) hH1plNone hpl0 hplNs hwf1 hnd1 htc1 hmpzW1 hmpzB1 hcs1
          hpredLive1 rfl (fun _ _ _ _ _ h => by cases h)
          (Or.inl (by dsimp only [eoL, lkMkCtorHdr]; rfl))
          (fun objs sc hpay => by
            cases hpay; dsimp only [eoL, lkMkCtorHdr]
            simp only [List.length_cons, List.length_nil]
            exact ⟨by decide, by rw [hcapAc2]; decide⟩)
      have hle02 : H ⊆_heap H2 := hle1.trans hle12
      let R_tot : BitVec 64 → Nat :=
        fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) + rcFull cfg.R_env R q
      have hsumPr :
          (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull cfg.R_env (rcAdd1 R pred) q) = rcAdd1 R_tot pred := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      have hsumPl :
          (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
            rcFull cfg.R_env (rcAdd1 R plit) q) = rcAdd1 R_tot plit := by
        funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
      obtain ⟨addrs1, hacc1⟩ := hrc1
      have hRtotLive1 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H1 q := fun q hq =>
        hRlive1 q (hsumPr.symm ▸ rcSupp_sub_add1 R_tot pred q hq)
      have hprNePl : pred ≠ plit := lkLiveObjAt_ne_of_fresh hH1plNone hpl0 hplNs hpredLive1
      have hrc2 : LkRcInv H2 (rcAdd1 R_tot plit) :=
        ⟨plit :: addrs1, lkRcAcc_alloc_steal1 (hsumPr ▸ hacc1) hnd1 hRtotLive1 hpl0 hplNs
          hH1plNone rfl rfl hprNePl⟩
      have hup2 : ∀ q, LkLiveObjAtH H1 q → LkLiveObjAtH H2 q := fun q hq =>
        hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
          let ⟨oq', hoq', _⟩ := hle12 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
      have hRlive2 : ∀ q, rcSupp (rcAdd1 R_tot plit) q → LkLiveObjAtH H2 q := fun q hq => by
        unfold rcSupp rcAdd1 at hq; by_cases hqp : q = plit
        · subst hqp; exact Or.inr (Or.inr ⟨eoL, by simp [H2, LkHeapMap.insert]⟩)
        · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup2 q (hRtotLive1 q hq)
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
      · have hm2'Inv : SfUnifiedTcInvAt cfg Ψ fvSt H2 (rcAdd1 R plit, A, F) Δ lps k m2' :=
          sfu_repack_mono hFr hdisjA hle02 hwf2 hnd2 htc2 hmpzW2 hmpzB2 hcs2 hndH
            (hsumPl.symm ▸ hRlive2) hR0 (hsumPl.symm ▸ hrc2) hcs hfl hcompat hndV hch hlp hrlp
            (by have h := hKeep2 regs2' m2' (sameRegionsGeom_refl regs2') hm2'
                dsimp only [Frest] at h; fperm h)
        refine sfu_lk_dec_spec hm2'Inv fun _ H3 m3 hle23 hm3 => ?_
        have hle03 : LkHeapLeOn (sfRcReach cfg H R) H H3 :=
          hle02.to_on.trans (hle23.anti (heapReach_of_heapLeOn hfpRc hle02.to_on
            fun _ hp => TwoZoneReach.root hp))
        exact sfu_setErr_spec (Q := fun () m => Q (0#64, ()) m) hm3
          (Or.inl rfl) (Or.inl rfl) (Or.inl rfl) fun H4 m4 hle34 hm4 =>
            hQ 0#64 H4 m4 (hle03.trans (hle34.to_on.anti (heapReach_of_heapLeOn hfpRc hle03
              fun _ hp => TwoZoneReach.root hp)))
              (by rw [ite_eq_left rfl]; exact hm4) fun h => absurd rfl h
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
          dsimp only [eoE, LkObjPayload.atPtr]
          rw [array64_cons, array64_nil, sep_emp]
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
          sfu_isNatSucc_steal_ctor (eo := eoE) hH2peNone hpe0 hpeNs hwf2 hnd2 htc2 hmpzW2 hmpzB2
            hcs2 hplLive2 rfl (fun _ _ _ _ _ h => by cases h)
            (Or.inr (by dsimp only [eoE, lkMkCtorHdr]; rfl))
            (fun objs sc hpay => by
              cases hpay; dsimp only [eoE, lkMkCtorHdr]
              simp only [List.length_cons, List.length_nil, scalarToBytes_length]
              exact ⟨by decide, by rw [hcapAc3]; decide⟩)
        have hle03 : H ⊆_heap H3 := hle02.trans hle23
        have hsumPe :
            (fun q => (rcUnit dyn.head q + sfTcCachesMapRc cs q + R_pin q) +
              rcFull cfg.R_env (rcAdd1 R pe) q) = rcAdd1 R_tot pe := by
          funext q; dsimp only [R_tot]; simp only [rcFull, rcAdd1]; omega
        obtain ⟨addrs2, hacc2⟩ := hrc2
        have hRtotLive2 : ∀ q, rcSupp R_tot q → LkLiveObjAtH H2 q := fun q hq =>
          hRlive2 q (rcSupp_sub_add1 R_tot plit q hq)
        have hplNePe : plit ≠ pe := lkLiveObjAt_ne_of_fresh hH2peNone hpe0 hpeNs hplLive2
        have hrc3 : LkRcInv H3 (rcAdd1 R_tot pe) :=
          ⟨pe :: addrs2, lkRcAcc_alloc_steal1 hacc2 hnd2 hRtotLive2 hpe0 hpeNs hH2peNone
            rfl rfl hplNePe⟩
        have hup3 : ∀ q, LkLiveObjAtH H2 q → LkLiveObjAtH H3 q := fun q hq =>
          hq.elim Or.inl fun h1 => h1.elim (Or.inr ∘ Or.inl) fun ⟨oq, hoq⟩ =>
            let ⟨oq', hoq', _⟩ := hle23 q oq trivial hoq; Or.inr (Or.inr ⟨oq', hoq'⟩)
        have hRlive3 : ∀ q, rcSupp (rcAdd1 R_tot pe) q → LkLiveObjAtH H3 q := fun q hq => by
          unfold rcSupp rcAdd1 at hq; by_cases hqp : q = pe
          · subst hqp; exact Or.inr (Or.inr ⟨eoE, by simp [H3, LkHeapMap.insert]⟩)
          · rw [ite_eq_right hqp, Nat.add_zero] at hq; exact hup3 q (hRtotLive2 q hq)
        have hCtorE : LkTwoZoneCtor H3 LkPersistMap.empty pe 9 [plit]
            (scalarToBytes i64 (LkExpr.lit (.natVal (n - 1))).data) :=
          ⟨hpe0, hpeNs, Or.inl ⟨eoE, by simp [H3, LkHeapMap.insert],
            by dsimp only [eoE, lkMkCtorHdr]; decide, by dsimp only [eoE, lkMkCtorHdr]; simp, rfl⟩⟩
        have hpeLive : LiveExprIn H3 pe (.lit (.natVal (n - 1))) :=
          ⟨plit, hCtorE, liveLitIn_mono hle23 hlit2⟩
        have hm3Inv := sfu_repack_mono hFr hdisjA hle03 hwf3 hnd3 htc3 hmpzW3 hmpzB3 hcs3 hndH
          (hsumPe.symm ▸ hRlive3) hR0 (hsumPe.symm ▸ hrc3) hcs hfl hcompat hndV hch hlp hrlp
          (by dsimp only [Frest] at hm3Ext; fperm hm3Ext)
        refine hQ pe H3 m3 hle03.to_on (by rw [ite_eq_right hpe0]; exact hm3Inv)
          fun _ => ⟨(fun _ hc => by cases hc), fun e' Aty ⟨eE', he', _, _, htr⟩ heT => ?_⟩
        have heq := liveExprIn_func hwfH he' heOrig; subst heq; cases htr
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
          ⟨.lit (.natVal (n - 1)), hpeLive, rfl, trExprCohSub_of_noProj trivial, .lit⟩,
          hpT, by dsimp only [trLit]; rw [heqN]; exact .appDF hSuccTy hpT, hSuccTy⟩

public section

/-- Extern 30 (`isNatSucc_sound`, ZERO `LkDecDropSafe`!): real compiled `lk_tc_is_nat_succ`
backed by `lkNatSubRcTwoZoneExtSpec` + `lkRcAcc_alloc_leaf` + `lkRcAcc_alloc_steal1` +
`sfu_lk_dec_spec`, returning `(if r = 0 then R else rcAdd1 R r, A, F)` with `∀ uE, eE ≠ .sort uE`
and 19-rule `HasTypeCastB` / `IsDefEqCastB`! -/
theorem sfu_isNatSucc_sound {InBound bud env oc lkenv v okV cfg Ψ} {Γ : Env}
    {fvSt H R A F Δ lps k e eE m} {Q : Post [i64]}
    (hMeta : SfUnifiedCicMeta InBound bud env oc lkenv)
    (hNatS : Γ.Has "lk_tc_is_nat_succ"
      (lkTcIsNatSuccLiveSpec lkNatSubRcTwoZoneExtSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
    (hm : SfUnifiedTcInvAt (InBound := InBound) (bud := bud) (env := env) (oc := oc)
      (lkenv := lkenv) (v := v) (okV := okV) cfg Ψ fvSt H (R, A, F) Δ lps k m)
    (he : LiveExprIn H e eE)
    (hQ : ∀ r H' m', LkHeapLeOn (sfRcReach cfg H R) H H' →
      SfUnifiedTcInvAt cfg Ψ fvSt H' (if r = 0#64 then R else rcAdd1 R r, A, F) Δ lps k m' →
      (r ≠ 0#64 → (∀ uE, eE ≠ .sort uE) ∧
        ∀ e' Aty, denVOfHC InBound bud env oc lkenv lps v H Δ e e' →
          HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx e' Aty →
          ∃ p', denVOfHC InBound bud env oc lkenv lps v H' Δ r p' ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx p' (.const vNameNat []) ∧
            IsDefEqCastB InBound bud env oc lps.length v Δ.toVCtx e' (.app vNatSucc p')
              (.const vNameNat []) ∧
            HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
              (.forallE (.const vNameNat []) (.const vNameNat []))) →
      Q (r, ()) m') :
    Γ "lk_tc_is_nat_succ" [i64, i64] [i64] (cfg.base.tc, e, ()) m Q (fun _ _ _ _ => False) := by
  have hinv := hm.to_liveHeapInv; have hwfH := hm.to_heapWf
  have hcl := hMeta.castMeta.metaCast.closed
  have hcur : ∀ {I np ni nf nrecs curIdx}, oc I np ni nf nrecs curIdx → curIdx < nf :=
    hMeta.castMeta.curIdx_lt
  have hHdr : ∃ R0, (cell64 cfg.base.tc cfg.base.st ⋆ cell64 cfg.base.st cfg.base.rt ⋆
      cell64 (cfg.base.st + 8#64) cfg.base.pool ⋆ R0) m := by
    rcases hm with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmem⟩
    unfold lkTypeCheckerMem at hmem; exact ⟨_, by fperm hmem⟩
  obtain ⟨R0, hR0⟩ := hHdr
  apply hNatS; refine ⟨cfg.base.st, cfg.base.rt, cfg.base.pool, R0, hR0, ?_⟩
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
            rcases hn with (hsc | ⟨_, _, _, _, _, _, _, _, hgt, _⟩) | ⟨_, _, _, _, hp, _⟩
            · exact hv1 hsc.2
            · omega
            · cases hp
          exact sfu_isNatSucc_lit_step hMeta hm ⟨lp, hc, np, hlc, hn⟩ hn hnPos hQ)
  · rw [ite_eq_right ht9]
    by_cases ht5 : t = 5#32
    · rw [ite_eq_left ht5]; obtain ⟨f, a, rfl⟩ := h5 ht5; rcases he with ⟨fp, ap, hc, hf, ha⟩
      refine liveCtor_ctorGet hinv hc (i := 0) (v := fp) (by simp) (by decide) rfl ?_
      refine liveExpr_objTag_ctor hinv hf fun ft _ _ hf4 _ _ => ?_; dsimp only
      by_cases hft : ft = 4#32
      · rw [ite_eq_left hft]; obtain ⟨nm, us, rfl⟩ := hf4 hft
        rcases hf with ⟨nmp, usp, hfc, hnm, hus, hdb⟩
        refine liveCtor_ctorGet hinv hfc (i := 0) (v := nmp) (by simp) (by decide) rfl ?_
        refine sfu_liveName_isNatOp hinv hnm fun op _ h1 => ?_; dsimp only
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
            refine sfu_lk_inc_spec hm (liveExprIn_liveObjAtH ha) fun m1 hle1 hm1Inv => ?_
            refine hQ ap (H.incAtN ap 1) m1 hle1.to_on
              (by rw [ite_eq_right hapNe]; exact hm1Inv)
              fun _ => ⟨(fun _ h => by cases h),
                fun e' Aty ⟨eE', he', hlcE, hcohE, htr⟩ heT => ?_⟩
            have heOrig : LiveExprIn H e (.app (.const nm us) a) :=
              ⟨fp, ap, hc, ⟨nmp, usp, hfc, hnm, hus, hdb⟩, ha⟩
            have heq := liveExprIn_func hwfH he' heOrig
            subst heq; subst hnmEq; subst husNil
            cases htr with
            | app htrF htrA =>
              cases htrF with
              | const hl =>
                simp [lkLevelsToVLevels] at hl; subst hl
                have hHasNat := hMeta.nat_const_of_succ heT
                have hSuccTy : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx vNatSucc
                    (.forallE (.const vNameNat []) (.const vNameNat [])) :=
                  hasTypeCastB_lift_closed0 hcl hcur (hMeta.nat_succ_ty hHasNat v)
                    (by simp [VExpr.ClosedN])
                have haNat : HasTypeCastB InBound bud env oc lps.length v Δ.toVCtx _
                    (.const vNameNat []) := hMeta.nat_succ_arg_ty heT
                exact ⟨_, ⟨a, liveExprIn_mono hle1 ha, ((lkExprLC_app_iff _ _).mp hlcE).2,
                  hcohE.2.2, htrA⟩, haNat, .appDF hSuccTy haNat, hSuccTy⟩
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

#assert_std3 lkNatSubRcTwoZoneExtSpec
#assert_std3 lkNatSubRcTwoZoneExtSpec_mono
#assert_std3 lk_nat_sub_rc_wp
#assert_std3 sfu_isNatSucc_sound

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicUnifiedWpNatSub
