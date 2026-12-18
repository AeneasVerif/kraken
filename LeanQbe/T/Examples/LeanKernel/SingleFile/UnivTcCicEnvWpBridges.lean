/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpStrLit
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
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
# Compiled `LkTwoZoneExtInv` Bridges (`lk_nat_sub`, `lk_expr_instantiate_lparams`, `lk_expr_eqv`)
(`SingleFile/UnivTcCicEnvWpBridges`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3` on 100% of public declarations) real compiled bridges completing
`[P0-6]` with ZERO mocks:

1. **`lk_nat_sub_ext_wp`** (`lkNatSubExtSpec := lkNatSubSpec ∨ lkNatSubSmallBTwoZoneExtSpec`):
   real compiled `lk_nat_sub.body` WP preserving exact `LkTwoZoneExtInv` (including `ext` cache
   buffers and `LkHeapMpzBounded`) on both small and `LkMpz` minuends with small subtrahend `b`.
2. **`lk_expr_instantiate_lparams_ext_wp`** (`lkExprInstantiateLParamsExtSpec :=
   lkExprInstantiateLParamsSpec ∨ lkExprInstantiateLParamsFastExtSpec`): real compiled
   `lk_expr_instantiate_lparams.body` WP covering both the general `LkBaseWorld` allocating path
   and the zero-allocation fast path directly over unrestricted `LkTwoZoneExtInv`.
3. **`lkTwoZoneExt_exprEqv_step`**: bridges `LkTwoZoneExtInv` + `LkHeapTcWf` +
   `LkNoNonMissingSyntaxMData` into real compiled `Core.ProofsCoreAlgExprEq2.lkExprEqvSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.LeanLCNF.Runtime.Spec.BigNum LeanQbe.T.LeanLCNF.Runtime.Proofs.BigNum
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsMpzBridge2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsContainers2
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsHashMap
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ExprEq
open LeanQbe.T.Examples.LeanKernel.Core.Instantiate
open LeanQbe.T.Examples.LeanKernel.Core.ProofsData
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExpr
open LeanQbe.T.Examples.LeanKernel.Core.ProofsExprCtors
open LeanQbe.T.Examples.LeanKernel.Core.ProofsReplaceUpdaters
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgReplace
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgName
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel4
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgPset
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgExprEq2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgInstantiate3
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivTcCicEnvWpBridges leaked arch imports: {arch.toList}"

/-! ## 1. Real Compiled `lk_nat_sub` Bridge over `LkTwoZoneExtInv` -/

private theorem lkHeapObjsMem_ext1_bridge {H : LkHeapMap} :
    ∀ {addrs : List (BitVec 64)} {p : BitVec 64} {o : LkHeapObj} {m : Mem 64},
      p ∈ addrs → H p = some o → lkHeapObjsMem H addrs m →
      ∃ R, (o.atPtr p ⋆ R) m ∧ ∀ m', (o.atPtr p ⋆ R) m' → lkHeapObjsMem H addrs m'
  | [], _, _, _, hmem, _, _ => nomatch hmem
  | a :: rest, p, o, m, hmem, hp, hm => by
    unfold lkHeapObjsMem at hm ⊢
    rcases List.mem_cons.mp hmem with rfl | hmem'
    · rw [hp] at hm ⊢; exact ⟨lkHeapObjsMem H rest, hm, fun _ hm' => hm'⟩
    · obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp hm
      obtain ⟨R, hR, hBack⟩ := lkHeapObjsMem_ext1_bridge hmem' hp h2
      cases ha : H a with
      | none => simp only [ha] at h1
      | some oa =>
        simp only [ha] at h1
        have hcomb : (o.atPtr p ⋆ (R ⋆ oa.atPtr a)) m := by
          have h0 : (oa.atPtr a ⋆ (o.atPtr p ⋆ R)) m := sep_iff.mpr ⟨m1, m2, hu, hd, h1, hR⟩
          fperm h0
        refine ⟨R ⋆ oa.atPtr a, hcomb, fun m' hm' => ?_⟩
        obtain ⟨m1', m2', hu', hd', h1', h2'⟩ := sep_iff.mp (by fperm hm' :
          (oa.atPtr a ⋆ (o.atPtr p ⋆ R)) m')
        exact sep_iff.mpr ⟨m1', m2', hu', hd', h1', hBack m2' h2'⟩

private theorem lkTwoZoneExt_liveNatPair_readOnly {rt a b : BitVec 64} {aVal bVal : Nat}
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
  have hbm : ∀ m', emp m' → LkNatMem b bVal m' := fun _ h => by
    unfold LkNatMem; rw [ite_eq_left hbSmall]; exact ⟨hbEq, h⟩
  by_cases haS : aVal ≤ lkMaxSmallNat
  · have haEq : a = lkBox (BitVec.ofNat 64 aVal) := by
      rcases ha with (⟨_, rfl⟩ | ⟨hgt, _⟩) | ⟨hgt, _⟩
      · rfl
      · omega
      · omega
    have ham : ∀ m', emp m' → LkNatMem a aVal m' := fun _ h => by
      unfold LkNatMem; rw [ite_eq_left haS]; exact ⟨haEq, h⟩
    have h1 : ((emp ⋆ emp) ⋆ Eq m) m := by rw [sep_emp, emp_sep]
    have h2 : ((LkNatMem a aVal ⋆ LkNatMem b bVal) ⋆ Eq m) m :=
      sep_mono (fun _ h => sep_mono_r hbm (sep_mono ham h)) h1
    exact ⟨Eq m, sep_mono (fun _ h => Or.inr h) h2⟩
  · rcases ha with (⟨hle, _⟩ | ⟨_, o, ma, ms, md, ls, lc, ho, _, hpay, hmd, hsz, hpos,
        htop, hval⟩) | ⟨_, _, _, po, hp, _⟩
    · exact absurd hle haS
    · have hwfH := lkTwoZoneExt_heapWf hm
      have haNs : isTaggedScalar a = false := (hwfH a o ho).2
      obtain ⟨addrs, _, _, hdom, hwfO, hObjs⟩ := lkTwoZoneExt_objs_mem hm
      obtain ⟨mO, mF, hu, hd, hO, hF⟩ := sep_iff.mp hObjs
      obtain ⟨R, hR, _⟩ := lkHeapObjsMem_ext1_bridge ((hdom a).mp ⟨o, ho⟩) ho hO
      have hcomb : (o.atPtr a ⋆ (R ⋆ Eq mF)) m := by
        have h0 : ((o.atPtr a ⋆ R) ⋆ Eq mF) m := sep_iff.mpr ⟨mO, mF, hu, hd, hR, rfl⟩
        fperm h0
      have hNatA : ((LkNatMem a aVal ⋆ emp) ⋆ (R ⋆ Eq mF)) m := by
        rw [sep_emp]
        refine sep_mono (fun m1 hm1 => ?_) hcomb
        unfold LkNatMem; rw [ite_eq_right haS]
        exact ⟨o, ma, ms, md, ls, lc, haNs, hpay, hwfO a o ho, hmd, hsz,
          hmpz a o ma ms md ls lc ho hpay, hpos, htop, hval, hm1⟩
      exact ⟨R ⋆ Eq mF, sep_mono (fun _ h => Or.inr (sep_mono_r hbm h)) hNatA⟩
    · unfold LkPersistMap.empty at hp; cases hp

private theorem slabStride_le_2048_b (sc : Nat) : slabStride sc ≤ 2048 := by
  unfold slabStride; repeat (split <;> try omega)

private theorem heapState_liveAt_cap_le_b {st : HeapState} {p : BitVec 64} {c : Nat}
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
            have := slabStride_le_2048_b pm.sc_or_ord.toNat; omega
          · simp at hlive
        · simp at hlive
  · simp at hlive

private theorem multiHeapInv_live_cap_le {mh : BitVec 64} {regs : List RegionEntry}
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
        obtain ⟨_, _, hliveAt, _⟩ := hAlloc; exact heapState_liveAt_cap_le_b (hliveAt.symm ▸ hrl)
      | none => rw [hrl] at h; exact ih m2 h hRest
  exact hgo st.regs mr hlive hmr

private theorem lkNatOut_pack_twoZoneExt {rt : BitVec 64} {H : LkHeapMap} {ext : AllocMap}
    {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta}
    {addrs dsRest : List (BitVec 64)} {dsCapBytes resVal : Nat} {p : BitVec 64}
    {F : Mem 64 → Prop} {m' : Mem 64}
    (hnd : addrs.Nodup) (hdom : ∀ q, (∃ o, H q = some o) ↔ q ∈ addrs)
    (hdelLen : rm.delLen = 0) (hdelLe : rm.delLen ≤ rm.delCap)
    (hliveObjs : rm.liveObjs = addrs.length)
    (hcap0 : rm.delCap = 0 → rm.delStack = 0#64 ∧ dsRest = [] ∧ dsCapBytes = 0)
    (hcapPos : 0 < rm.delCap → rm.delStack ≠ 0#64 ∧ live rm.delStack = some dsCapBytes ∧
      rm.delCap * 8 ≤ dsCapBytes ∧ dsCapBytes ≤ 2 ^ 64 ∧ dsRest.length = rm.delCap)
    (hextra : ∀ q c, ext q = some c → live q = some c)
    (hobjWf : ∀ q o, H q = some o → q ≠ 0#64 ∧ isTaggedScalar q = false ∧ q.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live q = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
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
      H ⊆_heap H' ∧ (∀ q o, H q = some o → H' q = some o) ∧ LkHeapMpzBounded H' ∧
      (∀ q o, H' q = some o → H q = none →
        q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.tag ≠ 10#8 ∧ LkObjCsSzWf o ∧
        o.pay.children = []) ∧
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' ∧
      (p ≠ 0#64 → LiveNatIn H' p resVal ∧ (H p = none ∨ isTaggedScalar p = true) ∧
        (isTaggedScalar p = false → ∃ eo, H' p = some eo ∧ eo.hdr = lkMkMpzHdr ∧
          eo.pay.children = [])) := by
  have hPackSame : ∀ regs' m1,
      (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
       lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F) m1 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 := by
    intro regs' m1 hm1
    have hcore : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
        (LkPersistMem LkPersistMap.empty ⋆ F)) m1 := by
      obtain ⟨mA, mB, hu, hd, hA, hB⟩ := sep_iff.mp (by fperm hm1 :
        ((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆
          lkDelStackMem rm [] dsRest dsCapBytes ⋆ lkHeapObjsMem H addrs ⋆
          lkHeapObjsMem LkHeapMap.empty []) ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m1)
      refine sep_iff.mpr ⟨mA, mB, hu, hd, ?_, hB⟩
      refine ⟨regs', live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil,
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
            · cases hr),
        hA⟩
    exact sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩
  unfold LkNatOut at hout
  by_cases hsm : resVal ≤ lkMaxSmallNat
  · rw [ite_eq_left hsm] at hout
    rcases hout with ⟨rfl, regs', _, hm1⟩
    have hsc : isTaggedScalar (lkBox (BitVec.ofNat 64 resVal)) = true := by
      unfold isTaggedScalar lkBox
      have h0 : ((BitVec.ofNat 64 resVal <<< (1 : Nat)) &&& 1#64) = 0#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_and, BitVec.toNat_shiftLeft,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
        omega
      rw [BitVec.and_or_distrib_right, h0]; decide
    exact ⟨H, LkHeapLe.refl H, (fun _ _ h => h), hmpz,
      (fun _ _ h1 h2 => by rw [h2] at h1; cases h1),
      hPackSame regs' m' (by fperm hm1),
      fun _ => ⟨Or.inl (Or.inl ⟨hsm, rfl⟩), Or.inr hsc, fun hf => by rw [hsc] at hf; cases hf⟩⟩
  · rw [ite_eq_right hsm] at hout
    rcases hout with ⟨rfl, regs', _, hm1⟩ |
        ⟨regs', lp, limbs, lcap, zcap, _, hp0, hpNs, hpAl, hlp0, hlpNeP, hlpAl,
         hlimLen, hlimPos, hlimTop, hlimVal, hlcapGe, hzcapGe, hlpNone, hpNone, hm1⟩
    · exact ⟨H, LkHeapLe.refl H, (fun _ _ h => h), hmpz,
        (fun _ _ h1 h2 => by rw [h2] at h1; cases h1),
        hPackSame regs' m' (by fperm hm1), fun h => absurd rfl h⟩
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
          exact multiHeapInv_live_cap_le hM (AllocMap.insert_self _ _ _)
        have hlcapLe : lcap ≤ 2 ^ 64 := by
          obtain ⟨_, _, _, _, hM, _⟩ := sep_iff.mp (by fperm hm1 :
            (MultiHeapInv rt regs'
              (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) ⋆ _) m')
          have hl : (AllocMap.insert (AllocMap.insert live lp lcap) p zcap) lp = some lcap := by
            rw [AllocMap.insert_ne _ hlpNeP, AllocMap.insert_self]
          exact multiHeapInv_live_cap_le hM hl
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
        have hndNat : ((p :: lp :: addrs).map BitVec.toNat).Nodup :=
          List.pairwise_map.mpr (hndA.imp fun hne heq => hne (BitVec.eq_of_toNat_eq heq))
        have hnodupLen : ∀ (B : Nat) (xs : List Nat), xs.Nodup → (∀ x ∈ xs, x < B) →
            xs.length ≤ B := by
          intro B; induction B with
          | zero => intro xs _ hlt; cases xs with | nil => exact Nat.le_refl _ | cons x _ =>
              have := hlt x List.mem_cons_self; omega
          | succ B ih =>
            intro xs hndX hlt
            by_cases hmem : B ∈ xs
            · have hnd' : (xs.erase B).Nodup := hndX.erase B
              have hlt' : ∀ x ∈ xs.erase B, x < B := fun x hx => by
                have hne : x ≠ B := fun h => by
                  subst h
                  have hnotMem : ∀ (l : List Nat), l.Nodup → x ∉ l.erase x := by
                    intro l; induction l with
                    | nil => intro _; simp
                    | cons y ys ihy =>
                      intro hndY
                      obtain ⟨hny, hndYs⟩ := List.nodup_cons.mp hndY
                      by_cases hyx : y = x
                      · subst hyx; simp [List.erase_cons_head, hny]
                      · rw [List.erase_cons_tail (fun h => hyx (beq_iff_eq.mp h))]
                        simp only [List.mem_cons]
                        rintro (rfl | hmem')
                        · exact hyx rfl
                        · exact ihy hndYs hmem'
                  exact hnotMem xs hndX hx
                have := hlt x (List.mem_of_mem_erase hx); omega
              have hle' := ih (xs.erase B) hnd' hlt'
              rw [List.length_erase_of_mem hmem] at hle'; omega
            · exact Nat.le_trans (ih xs hndX fun x hx => by
                have hne : x ≠ B := fun h => hmem (h ▸ hx)
                have := hlt x hx; omega) (Nat.le_succ B)
        have hle2 := hnodupLen (2 ^ 64) ((p :: lp :: addrs).map BitVec.toNat) hndNat fun x hx => by
          rcases List.mem_map.mp hx with ⟨q, _, rfl⟩; exact q.isLt
        simp at hle2; omega
      let rm' : LkRtMeta :=
        { rm with
            liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat
            liveMpzLimbs := (BitVec.ofNat 64 rm.liveMpzLimbs + 1#64).toNat }
      have hrmObjs : rm'.liveObjs = (p :: addrs).length := by
        dsimp only [rm']; rw [hliveObjs, BitVec.toNat_add, BitVec.toNat_ofNat,
          show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), List.length_cons]
      have hle : H ⊆_heap H.insert p eo := lkHeapLe_of_alloc hHpNone
      have hmpz' : LkHeapMpzBounded (H.insert p eo) := by
        intro q o ma ms md ls lc hqo hpay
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
      refine ⟨H.insert p eo, hle, (fun q o hq => by
        have hqp : q ≠ p := fun h => by rw [h, hHpNone] at hq; cases hq
        simp [LkHeapMap.insert, hqp, hq]), hmpz', (fun q o hqo hq0 => by
        by_cases hqp : q = p
        · subst hqp; simp only [LkHeapMap.insert, ↓reduceIte, Option.some.injEq] at hqo; subst hqo
          exact ⟨hp0, hpNs, by dsimp only [eo, lkMkMpzHdr, lkTagMpz]; decide,
            (fun _ _ h => by cases h), rfl⟩
        · simp only [LkHeapMap.insert, hqp, ↓reduceIte] at hqo; rw [hq0] at hqo; cases hqo),
        sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore)⟩,
        fun _ => ⟨hNat', Or.inl hHpNone, fun _ => ⟨eo, by simp [LkHeapMap.insert], rfl, rfl⟩⟩⟩

public section

/-- `LkTwoZoneExtInv`-native specification for `lk_nat_sub(rt, pool, a, b)` when `b ≤ lkMaxSmallNat`
(as in `lk_tc_is_nat_succ` with `b = lk_box(1)`), preserving `LkTwoZoneExtInv` with arbitrary `ext`
and `LkHeapMpzBounded`. -/
@[expose] def lkNatSubSmallBTwoZoneExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (H : LkHeapMap) (aVal bVal : Nat) (ext : AllocMap) (F : Mem 64 → Prop),
      bVal ≤ lkMaxSmallNat ∧ LkHeapMpzBounded H ∧
      LiveNatIn H a aVal ∧ LiveNatIn H b bVal ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ (p : BitVec 64) (H' : LkHeapMap) (m' : Mem 64),
        H ⊆_heap H' → (∀ q o, H q = some o → H' q = some o) → LkHeapMpzBounded H' →
        (∀ q o, H' q = some o → H q = none →
          q ≠ 0#64 ∧ isTaggedScalar q = false ∧ o.hdr.tag ≠ 10#8 ∧ LkObjCsSzWf o ∧
          o.pay.children = []) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' →
        (p ≠ 0#64 → LiveNatIn H' p (aVal - bVal) ∧ (H p = none ∨ isTaggedScalar p = true) ∧
          (isTaggedScalar p = false → ∃ eo, H' p = some eo ∧ eo.hdr = lkMkMpzHdr ∧
            eo.pay.children = [])) →
        Q (p, ()) m'

/-- Combined compiled specification for `lk_nat_sub`: standard `lkNatSubSpec` OR
`lkNatSubSmallBTwoZoneExtSpec` over `LkTwoZoneExtInv`. -/
@[expose] def lkNatSubExtSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun xs m Q X => lkNatSubSpec xs m Q X ∨ lkNatSubSmallBTwoZoneExtSpec xs m Q X

theorem lkNatSubExtSpec_xfree : lkNatSubExtSpec.XFree :=
  fun _ _ _ _ _ h => h.imp (lkNatSubSpec_xfree _ _ _ _ _) fun ⟨H, aV, bV, ext, F, h⟩ =>
    ⟨H, aV, bV, ext, F, h⟩

/-- Real compiled FrameCalc WP for `lk_nat_sub.body` against `lkNatSubExtSpec`. -/
theorem lk_nat_sub_ext_wp (Γ : Env)
    (hBle : Γ.Has "lk_nat_ble" lkNatBleSpec)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hSub : Γ.Has "bn_sub" bnSubSpec)
    (hFinish : Γ.Has "lk_finish_mpz_limbs" lkFinishMpzLimbsSpec) :
    ∀ xs m Q X, lkNatSubExtSpec xs m Q X → Func.wp Γ lk_nat_sub.body xs m Q X := by
  intro xs m Q X h
  rcases h with hStd | hExt
  · exact lk_nat_sub_wp Γ hBle hMalloc hSub hFinish xs m Q X hStd
  · rcases xs with ⟨rt, pool, a, b, ⟨⟩⟩
    rcases hExt with ⟨H, aVal, bVal, ext, F, hbSmall, hmpz, haLive, hbLive, hm, hQ⟩
    dsimp only [Func.wp, lk_nat_sub, lk_nat_sub_body]
    obtain ⟨Rble, hmBle⟩ := lkTwoZoneExt_liveNatPair_readOnly hmpz hbSmall haLive hbLive hm
    refine wp_call_spec hBle ⟨aVal, bVal, Rble, hmBle, ?_⟩
    by_cases hle : aVal ≤ bVal
    · rw [ite_eq_left hle]
      have hsub0 : aVal - bVal = 0 := by omega
      sym => fsteps; ftactic =>
        refine hQ 1#64 H m (LkHeapLe.refl H) (fun _ _ h => h) hmpz
          (fun _ _ h1 h2 => by rw [h2] at h1; cases h1) hm fun _ => ?_
        rw [hsub0]
        exact ⟨Or.inl (Or.inl ⟨by unfold lkMaxSmallNat; omega, rfl⟩),
          Or.inr (by decide), fun hf => by cases hf⟩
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
          rw [BitVec.ushiftRight_eq',
            BitVec.getLsbD_ushiftRight, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
            show (1 : BitVec 64).toNat = 1 from rfl, BitVec.getLsbD_ofNat, BitVec.getLsbD_ofNat,
            BitVec.getLsbD_ofNat]
          by_cases h63 : i < 63
          · have hlt64 : 1 + i < 64 := by omega
            have hge1 : ¬ (1 + i < 1) := by omega
            have h1b : Nat.testBit 1 (1 + i) = false := by
              rw [Nat.testBit, Nat.shiftRight_eq_div_pow]
              have : 2 ≤ 2 ^ (1 + i) := by
                have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (show 1 ≤ 1 + i by omega)
                omega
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
      have hshB : (b >>> (1 : BitVec 64)).toNat = bVal := by
        rw [hbEq]; exact hboxShr bVal hbSmall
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
              show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod, Nat.shiftLeft_eq]
            omega
          rw [BitVec.and_or_distrib_right, h0]; decide
        have hshA : (a >>> (1 : BitVec 64)).toNat = aVal := by
          rw [haEq]; exact hboxShr aVal haS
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
          exact hQ _ H m (LkHeapLe.refl H) (fun _ _ h => h) hmpz
            (fun _ _ h1 h2 => by rw [h2] at h1; cases h1) hm fun _ =>
              ⟨Or.inl (Or.inl ⟨by omega, rfl⟩), Or.inr hscR, fun hf => by rw [hscR] at hf; cases hf⟩
      · -- Heap `LkMpz` minuend `a`, small subtrahend `b`: unpack `LkTwoZoneExtInv` directly!
        rcases haLive with (⟨hleA, _⟩ | ⟨_, eA, maA, msA, mdA, lsA, lcA, hoA, _, hpayA,
            hmdA, hszA, hposA, htopA, hvalA⟩) | ⟨_, _, _, po, hp, _⟩
        · exact absurd hleA haS
        · have hwfH0 := lkTwoZoneExt_heapWf hm
          have haNs : isTaggedScalar a = false := (hwfH0 a eA hoA).2
          rcases sep_pure_l.mp hm with ⟨_, hm1⟩
          obtain ⟨mCore, mRest0, hu0, hd0, hCore, hRest0⟩ := sep_iff.mp
            (by fperm hm1 :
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
          obtain ⟨Ro, hRo, hRoBack⟩ := lkHeapObjsMem_ext1_bridge ((hdom a).mp ⟨eA, hoA⟩) hoA hObjsM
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
            have := congrArg BitVec.toNat hz; rw [hna64] at this; change lsA.length = 0 at this
            omega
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
              (Ra ⋆ array64 mdA lsA ⋆ Ro ⋆ G) m' → (lkHeapObjsMem H addrs ⋆ G) m' := by
            intro G m' hm'
            have hA : ((eA.atPtr a ⋆ Ro) ⋆ G) m' := by
              have h1 : (eA.atPtr a ⋆ (Ro ⋆ G)) m' := by
                unfold LkHeapObj.atPtr; rw [hpayA]; dsimp only [LkObjPayload.atPtr]
                rw [ite_eq_right hmdA]; dsimp only [Ra] at hm'; fperm hm'
              fperm h1
            exact sep_mono (fun _ h => hRoBack _ h) hA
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
                  exact hQ 0#64 H m1 (LkHeapLe.refl H) (fun _ _ h => h) hmpz
                    (fun _ _ h1 h2 => by rw [h2] at h1; cases h1)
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
                          have : bVal = 0 := by
                            rw [← hshB]; change ub.toNat = 0; rw [hub0]; rfl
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
                        by rw [htakeA, htakeB]; omega,
                        by dsimp only [Ra]; fperm hm2, ?_⟩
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
                          obtain ⟨H', hle', hold', hmpz', hnew', hm', hp'⟩ :=
                            lkNatOut_pack_twoZoneExt hnd hdom hdelLen hdelLe hliveObjs0 hcap0
                              hcapPos0 hextra hobjWf0 hliveDom0 hmpz hResLimbs hout
                          exact hQ p H' m' hle' hold' hmpz' hnew' hm' hp'⟩
                  · sym => fsteps_nogrp; ftactic =>
                      rename_i m2 pk hpk hpkLen hm2
                      have hpkSplit : pk = dstXs.take lsA.length ++ [ub] := by
                        rw [hpk, hszA]
                        have hset : ∀ (l : List (BitVec 64)) (k : Nat) (v : BitVec 64),
                            k < l.length → l.set k v = l.take k ++ v :: l.drop (k + 1) := by
                          intro l; induction l with
                          | nil => intro _ _ h; simp at h
                          | cons y ys ihy =>
                            intro k v hk
                            cases k with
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

/-! ## 2. Real Compiled `lk_expr_instantiate_lparams` Fast/General Ext Bridge -/

/-- Zero-allocation fast-path specification of `lk_expr_instantiate_lparams(rt, pool, e, ps, vs)`
over unrestricted `LkTwoZoneExtInv` when `e.structHasLevelParam = false ∨ lps = [] ∨ lvs = []`. -/
@[expose] def lkExprInstantiateLParamsFastExtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, ep, psp, vsp, ()) m Q _ =>
    ∃ (H : LkHeapMap) (ext : AllocMap) (e : LkExpr) (lps : List LkName) (lvs : List LkLevel)
      (F : Mem 64 → Prop),
      (e.structHasLevelParam = false ∨ lps = [] ∨ lvs = []) ∧
      e.BVarRangeBounded ∧
      (∀ p o, H p = some o → LkObjCsSzWf o) ∧
      LiveExprIn H ep e ∧ LiveLpsIn H psp lps ∧
      LkListRealizes H LkPersistMap.empty (LkLevel.Realizes H LkPersistMap.empty) lvs vsp ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ m', (LkTwoZoneExtInv rt (H.incAtN ep 1) LkPersistMap.empty ext ⋆ F) m' → Q (ep, ()) m'

/-- Combined compiled specification for `lk_expr_instantiate_lparams`: general `LkBaseWorld` spec OR
zero-allocation `LkTwoZoneExtInv` fast-path spec. -/
@[expose] def lkExprInstantiateLParamsExtSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun xs m Q X =>
    lkExprInstantiateLParamsSpec xs m Q X ∨ lkExprInstantiateLParamsFastExtSpec xs m Q X

theorem lkExprInstantiateLParamsExtSpec_xfree : lkExprInstantiateLParamsExtSpec.XFree :=
  fun _ _ _ _ _ h => h.imp (fun ⟨σ, W, L, E, s0, ext, e, lps, lvs, F, h0⟩ =>
    ⟨σ, W, L, E, s0, ext, e, lps, lvs, F, h0⟩)
    (fun ⟨H, ext, e, lps, lvs, F, h0⟩ => ⟨H, ext, e, lps, lvs, F, h0⟩)

/-- Real compiled FrameCalc WP for `lk_expr_instantiate_lparams.body` against
`lkExprInstantiateLParamsExtSpec`. -/
theorem lk_expr_instantiate_lparams_ext_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecCoreSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hHasLP : Γ.Has "lk_expr_has_level_param" lkExprHasLevelParamSpec)
    (hMkSort : Γ.Has "lk_expr_mk_sort" lkExprMkSortSpec)
    (hMkConst : Γ.Has "lk_expr_mk_const" lkExprMkConstSpec)
    (hLvlInst : Γ.Has "lk_level_instantiate" lkLevelInstantiateSpec)
    (hLvlListInst : Γ.Has "lk_level_list_instantiate" lkLevelListInstantiateSpec)
    (hUnsh : Γ.Has "lk_is_likely_unshared" lkIsLikelyUnsharedSpec)
    (hRepInit : Γ.Has "lk_rep_cache_init" lkRepCacheInitSpec)
    (hRepLk : Γ.Has "lk_rep_cache_lookup" lkRepCacheLookupSpec)
    (hRepIns : Γ.Has "lk_rep_cache_insert" lkRepCacheInsertSpec)
    (hRepDes : Γ.Has "lk_rep_cache_destroy" lkRepCacheDestroySpec)
    (hUpdApp : Γ.Has "lk_expr_update_app" lkExprUpdateAppSpec)
    (hUpdLam : Γ.Has "lk_expr_update_lam" (lkExprUpdateBinderSpec 6 29#32))
    (hUpdFor : Γ.Has "lk_expr_update_forall" (lkExprUpdateBinderSpec 7 31#32))
    (hUpdLet : Γ.Has "lk_expr_update_let" lkExprUpdateLetSpec)
    (hUpdMd : Γ.Has "lk_expr_update_mdata" lkExprUpdateMDataSpec)
    (hUpdProj : Γ.Has "lk_expr_update_proj" lkExprUpdateProjSpec) :
    ∀ xs m Q X, lkExprInstantiateLParamsExtSpec xs m Q X →
      Func.wp Γ lk_expr_instantiate_lparams.body xs m Q X := by
  intro xs m Q X h
  rcases h with hGen | hFast
  · exact lk_expr_instantiate_lparams_wp Γ hMalloc hRealloc hFree hTag hInc hDec hGet hHasLP
      hMkSort hMkConst hLvlInst hLvlListInst hUnsh hRepInit hRepLk hRepIns hRepDes
      hUpdApp hUpdLam hUpdFor hUpdLet hUpdMd hUpdProj xs m Q X hGen
  · rcases xs with ⟨rt, pool, ep, psp, vsp, ⟨⟩⟩
    rcases hFast with ⟨H, ext, e, lps, lvs, F, hsc, hbvr, hcs, he, hps, hvs, hm, hQ⟩
    dsimp only [Func.wp, lk_expr_instantiate_lparams, lk_expr_instantiate_lparams_body]
    have hepPtr : ep ≠ 0#64 ∧ isTaggedScalar ep = false := by
      cases e <;>
        first
        | (rcases he with ⟨_, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
        | (rcases he with ⟨_, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
        | (rcases he with ⟨_, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
        | (rcases he with ⟨_, _, _, _, hc, _⟩; exact ⟨hc.1, hc.2.1⟩)
    refine wp_join_group (fun _ ml => ml = m)
      (fun _ _ ml hmEq => by
        subst hmEq
        apply wp_call_of_spec; apply hInc; dsimp only [vals, Arg.val]
        have hepInH : ∃ eo, H ep = some eo := by
          cases e <;>
            first
            | (rcases he with ⟨_, ⟨_, _, ⟨eo, h, _⟩ | ⟨_, hp, _⟩⟩, _⟩; exact ⟨eo, h⟩; cases hp)
            | (rcases he with ⟨_, _, ⟨_, _, ⟨eo, h, _⟩ | ⟨_, hp, _⟩⟩, _⟩; exact ⟨eo, h⟩; cases hp)
            | (rcases he with ⟨_, _, _, ⟨_, _, ⟨eo, h, _⟩ | ⟨_, hp, _⟩⟩, _⟩;
               exact ⟨eo, h⟩; cases hp)
            | (rcases he with ⟨_, _, _, _, ⟨_, _, ⟨eo, h, _⟩ | ⟨_, hp, _⟩⟩, _⟩;
               exact ⟨eo, h⟩; cases hp)
        obtain ⟨eo, heo⟩ := hepInH
        exact lkTwoZoneExt_inc_step hm (Or.inr (Or.inr ⟨eo, heo⟩)) fun m' hm' => by
          dsimp only [wp]; exact hQ m' hm')
      fun Jsc hJsc => ?_
    have hLpsNil : lps = [] → isTaggedScalar psp = true := fun h => by
      subst h; rcases hps with rfl; decide
    have hLpsCons : lps ≠ [] → isTaggedScalar psp = false := fun h => by
      cases lps with
      | nil => exact absurd rfl h
      | cons _ _ => rcases hps with ⟨_, _, hc, _, _⟩; exact hc.2.1
    have hLvsNil : lvs = [] → isTaggedScalar vsp = true := fun h => by
      subst h; rcases hvs with rfl; decide
    have hLvsCons : lvs ≠ [] → isTaggedScalar vsp = false := fun h => by
      cases lvs with
      | nil => exact absurd rfl h
      | cons _ _ => rcases hvs with ⟨_, _, hc, _, _⟩; exact hc.2.1
    by_cases hps0 : lps = []
    · have hne : (psp &&& 1#64) ≠ 0#64 := bne_iff_ne.mp (hLpsNil hps0)
      sym => fsteps_nogrp; ftactic => exact rfl
    · have heq : (psp &&& 1#64) = 0#64 :=
        (isTaggedScalar_false_iff_and1_eq psp).mp (hLpsCons hps0)
      by_cases hvs0 : lvs = []
      · have hne : (vsp &&& 1#64) ≠ 0#64 := bne_iff_ne.mp (hLvsNil hvs0)
        sym => fsteps_nogrp; ftactic => exact rfl
      · have heqV : (vsp &&& 1#64) = 0#64 :=
          (isTaggedScalar_false_iff_and1_eq vsp).mp (hLvsCons hvs0)
        have hnoLP : e.structHasLevelParam = false := by
          rcases hsc with h | h | h
          · exact h
          · exact absurd h hps0
          · exact absurd h hvs0
        have hinv := lkTwoZoneExt_to_liveHeapInv hm hcs
        obtain ⟨hdr, Re, hmE⟩ := lkLiveHeapInv_extract_expr_data hinv he
        have hlpF : lkDataHasLevelParam e.data = false :=
          ((lkExpr_data_invariant e hbvr).2.2.2.2.1).trans hnoLP
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hHasLP
          dsimp only [vals, Arg.val, lkExprHasLevelParamSpec, lkExprDataSpec]
          refine ⟨hdr, e.data, Re, hmE, ?_⟩
          rw [hlpF]; simp only [Bool.false_eq_true, ↓reduceIte]
          sym => fsteps_nogrp; ftactic => exact rfl

/-! ## 3. Real Compiled `lkExprEqvSpec` Bridge over `LkTwoZoneExtInv` -/

private theorem lkStringMemAt_lift_b {F : Mem 64 → Prop} {mR m : Mem 64}
    (hF : (F ⋆ Eq mR) m) {p : BitVec 64} {s : List UInt8} (hs : lkStringMemAt p s mR) :
    lkStringMemAt p s m := by
  rcases hs with ⟨hl, R, hm⟩
  exact ⟨hl, R ⋆ F, by
    have h2 := sep_lift_mid hF (by fperm hm :
      ((cell64 (p + 8#64) (BitVec.ofNat 64 (s.length + 1)) ⋆ bytes (p + 32#64) s) ⋆ R) mR)
    fperm h2⟩

private theorem lkListMemAt_lift_b {α : Type} {E1 E2 : BitVec 64 → α → Prop}
    {F : Mem 64 → Prop} {mR m : Mem 64} (hF : (F ⋆ Eq mR) m)
    (hE : ∀ q a, E1 q a → E2 q a) :
    ∀ {xs : List α} {p : BitVec 64}, lkListMemAt E1 mR xs p → lkListMemAt E2 m xs p
  | [], _, h => h
  | _ :: _, _, ⟨hns, hdr, hp, tp, R, ht, hm, hx, htl⟩ =>
    ⟨hns, hdr, hp, tp, R ⋆ F, ht, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr _ hdr ⋆ cell64 (_ + 8#64) hp ⋆ cell64 (_ + 16#64) tp) ⋆ R) mR)
      fperm h2, hE _ _ hx, lkListMemAt_lift_b hF hE htl⟩

private theorem lkSyntaxMemAt_lift_b {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    (∀ s q, lkSyntaxMemAt NatAt mR s q → lkSyntaxMemAt NatAt m s q) ∧
    (∀ ss qs, lkSyntaxListMemAt NatAt mR ss qs → lkSyntaxListMemAt NatAt m ss qs) := by
  have hSub : ∀ {q : BitVec 64} {ss : LkSubstringRaw},
      lkSubstringRawAt q ss mR → lkSubstringRawAt q ss m := fun {q ss} ⟨sp, bp, ep', R', hm', hs',
      h1', h2', h3', h4'⟩ =>
    ⟨sp, bp, ep', R' ⋆ F, by
      have h2 := sep_lift_mid hF (by fperm hm' :
        ((cell64 (q + 8#64) sp ⋆ cell64 (q + 16#64) bp ⋆ cell64 (q + 24#64) ep') ⋆ R') mR)
      fperm h2, lkStringMemAt_lift_b hF hs', h1', h2', h3', h4'⟩
  have hPr : ∀ q pr, lkSyntaxPreresolvedMemAt NatAt mR pr q →
      lkSyntaxPreresolvedMemAt NatAt m pr q := fun q pr hpr => by
    cases pr with
    | «namespace» _ =>
      rcases hpr with ⟨hnsP, hdrP, npP, RP, htP, hmP, hnP⟩
      exact ⟨hnsP, hdrP, npP, RP ⋆ F, htP, by
        have h2 := sep_lift_mid hF (by fperm hmP :
          ((LeanObjHdr.bytesRep.atPtr q hdrP ⋆ cell64 (q + 8#64) npP) ⋆ RP) mR)
        fperm h2, lkNameMemAt_lift_m hF hnP⟩
    | decl _ _ =>
      rcases hpr with ⟨hnsP, hdrP, npP, fpP, RP, htP, hmP, hnP, hfP⟩
      exact ⟨hnsP, hdrP, npP, fpP, RP ⋆ F, htP, by
        have h2 := sep_lift_mid hF (by fperm hmP :
          ((LeanObjHdr.bytesRep.atPtr q hdrP ⋆ cell64 (q + 8#64) npP ⋆
            cell64 (q + 16#64) fpP) ⋆ RP) mR)
        fperm h2, lkNameMemAt_lift_m hF hnP,
        lkListMemAt_lift_b hF (fun _ _ hs => lkStringMemAt_lift_b hF hs) hfP⟩
  have rec1 : ∀ (n : Nat),
      (∀ s q, sizeOf s ≤ n → lkSyntaxMemAt NatAt mR s q → lkSyntaxMemAt NatAt m s q) ∧
      (∀ ss qs, sizeOf ss ≤ n →
        lkSyntaxListMemAt NatAt mR ss qs → lkSyntaxListMemAt NatAt m ss qs) := by
    intro n; induction n with
    | zero =>
      exact ⟨fun s _ hs => by cases s <;> simp at hs, fun ss _ hss => by cases ss <;> simp at hss⟩
    | succ n ih =>
      refine ⟨fun s q hs hmem => ?_, fun ss qs hss hmem => ?_⟩
      · cases s with
        | missing => exact hmem
        | node _ _ args =>
          rcases hmem with ⟨hnsS, hdrS, ipS, kpS, apS, elems, RS, Ra, htS, hmS, hkS, hlS, haS, hA⟩
          exact ⟨hnsS, hdrS, ipS, kpS, apS, elems, RS ⋆ F, Ra ⋆ F, htS,
            by have h2 := sep_lift_mid hF (by fperm hmS :
                ((LeanObjHdr.bytesRep.atPtr q hdrS ⋆ cell64 (q + 8#64) ipS ⋆
                  cell64 (q + 16#64) kpS ⋆ cell64 (q + 24#64) apS) ⋆ RS) mR)
               fperm h2,
            lkNameMemAt_lift_m hF hkS, hlS,
            by have h2 := sep_lift_mid hF (by fperm haS :
                ((cell64 (apS + 8#64) (BitVec.ofNat 64 elems.length) ⋆
                  array64 (apS + 24#64) elems) ⋆ Ra) mR)
               fperm h2,
            ih.2 args elems (by simp at hs; omega) hA⟩
        | atom _ _ =>
          rcases hmem with ⟨hnsS, hdrS, ipS, vpS, RS, htS, hmS, hvS⟩
          exact ⟨hnsS, hdrS, ipS, vpS, RS ⋆ F, htS, by
            have h2 := sep_lift_mid hF (by fperm hmS :
              ((LeanObjHdr.bytesRep.atPtr q hdrS ⋆ cell64 (q + 8#64) ipS ⋆
                cell64 (q + 16#64) vpS) ⋆ RS) mR)
            fperm h2, lkStringMemAt_lift_b hF hvS⟩
        | ident _ _ _ _ =>
          rcases hmem with ⟨hnsS, hdrS, ipS, rpS, vpS, ppS, RS, htS, hmS, hrS, hvS, hpS⟩
          exact ⟨hnsS, hdrS, ipS, rpS, vpS, ppS, RS ⋆ F, htS, by
            have h2 := sep_lift_mid hF (by fperm hmS :
              ((LeanObjHdr.bytesRep.atPtr q hdrS ⋆ cell64 (q + 8#64) ipS ⋆
                cell64 (q + 16#64) rpS ⋆ cell64 (q + 24#64) vpS ⋆
                cell64 (q + 32#64) ppS) ⋆ RS) mR)
            fperm h2, hSub hrS, lkNameMemAt_lift_m hF hvS,
            lkListMemAt_lift_b hF (fun q' p' => hPr q' p') hpS⟩
      · cases ss with
        | nil => cases qs <;> exact hmem
        | cons s rest =>
          cases qs with
          | nil => exact hmem
          | cons q' qs' =>
            exact ⟨ih.1 s q' (by simp at hss; omega) hmem.1,
              ih.2 rest qs' (by simp at hss; omega) hmem.2⟩
  exact ⟨fun s q h => (rec1 (sizeOf s)).1 s q (Nat.le_refl _) h,
    fun ss qs h => (rec1 (sizeOf ss)).2 ss qs (Nat.le_refl _) h⟩

theorem lkExprMemAt_lift_b {NatAt : BitVec 64 → Nat → Prop} {F : Mem 64 → Prop}
    {mR m : Mem 64} (hF : (F ⋆ Eq mR) m) :
    ∀ {e : LkExpr} {p : BitVec 64},
      lkExprMemAt NatAt (fun _ _ => False) mR e p → lkExprMemAt NatAt (fun _ _ => False) m e p
  | .bvar _, p, ⟨hns, hlt, hdr, ip, R, ht, ho, hm, hn, hsc, hunb⟩ =>
    ⟨hns, hlt, hdr, ip, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) ip ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, hn, hsc, hunb⟩
  | .fvar _, p, ⟨hns, hdr, np, R, ht, ho, hm, hnm⟩ =>
    ⟨hns, hdr, np, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm⟩
  | .mvar _, p, ⟨hns, hdr, np, R, ht, ho, hm, hnm⟩ =>
    ⟨hns, hdr, np, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm⟩
  | .sort _, p, ⟨hns, hdr, up, R, ht, ho, hm, hu⟩ =>
    ⟨hns, hdr, up, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) up ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, lkLevelMemAt_lift_m hF hu⟩
  | .const _ _, p, ⟨hns, hdr, np, usp, R, ht, ho, hm, hnm, hus⟩ =>
    ⟨hns, hdr, np, usp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆
          cell64 (p + 16#64) usp ⋆ cell64 (p + 24#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm,
      lkListMemAt_lift_b hF (fun _ _ h => lkLevelMemAt_lift_m hF h) hus⟩
  | .app _ _, p, ⟨hns, hdr, fp, ap, R, ht, ho, hm, hf, ha⟩ =>
    ⟨hns, hdr, fp, ap, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) fp ⋆
          cell64 (p + 16#64) ap ⋆ cell64 (p + 24#64) _) ⋆ R) mR)
      fperm h2, lkExprMemAt_lift_b hF hf, lkExprMemAt_lift_b hF ha⟩
  | .lam _ _ _ bi, p, ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, hnm, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
          cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) _ ⋆
          cell (t := i8) (p + 40#64) bi.toU8) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm,
      lkExprMemAt_lift_b hF hty, lkExprMemAt_lift_b hF hb⟩
  | .forallE _ _ _ bi, p, ⟨hns, hdr, np, tp, bp, R, ht, ho, hm, hnm, hty, hb⟩ =>
    ⟨hns, hdr, np, tp, bp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
          cell64 (p + 24#64) bp ⋆ cell64 (p + 32#64) _ ⋆
          cell (t := i8) (p + 40#64) bi.toU8) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm,
      lkExprMemAt_lift_b hF hty, lkExprMemAt_lift_b hF hb⟩
  | .letE _ _ _ _ nd, p, ⟨hns, hdr, np, tp, vp, bp, R, ht, ho, hm, hnm, hty, hv, hb⟩ =>
    ⟨hns, hdr, np, tp, vp, bp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) np ⋆ cell64 (p + 16#64) tp ⋆
          cell64 (p + 24#64) vp ⋆ cell64 (p + 32#64) bp ⋆ cell64 (p + 40#64) _ ⋆
          cell (t := i8) (p + 48#64) (if nd then 1#8 else 0#8)) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hnm, lkExprMemAt_lift_b hF hty,
      lkExprMemAt_lift_b hF hv, lkExprMemAt_lift_b hF hb⟩
  | .lit l, p, ⟨hns, hdr, lp, R, ht, ho, hm, hl⟩ =>
    ⟨hns, hdr, lp, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) lp ⋆ cell64 (p + 16#64) _) ⋆ R) mR)
      fperm h2, by
        cases l with
        | natVal _ =>
          rcases hl with ⟨hnsL, hdrL, npL, RL, htL, hmL, hnL⟩
          exact ⟨hnsL, hdrL, npL, RL ⋆ F, htL, by
            have h2 := sep_lift_mid hF (by fperm hmL :
              ((LeanObjHdr.bytesRep.atPtr lp hdrL ⋆ cell64 (lp + 8#64) npL) ⋆ RL) mR)
            fperm h2, hnL⟩
        | strVal _ =>
          rcases hl with ⟨hnsL, hdrL, spL, RL, htL, hmL, hsL⟩
          exact ⟨hnsL, hdrL, spL, RL ⋆ F, htL, by
            have h2 := sep_lift_mid hF (by fperm hmL :
              ((LeanObjHdr.bytesRep.atPtr lp hdrL ⋆ cell64 (lp + 8#64) spL) ⋆ RL) mR)
            fperm h2, lkStringMemAt_lift_b hF hsL⟩⟩
  | .mdata md ch, p, ⟨hns, hdr, mp, ep, R, ht, ho, hm, hmd, hch⟩ =>
    ⟨hns, hdr, mp, ep, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) mp ⋆
          cell64 (p + 16#64) ep ⋆ cell64 (p + 24#64) _) ⋆ R) mR)
      fperm h2,
      lkListMemAt_lift_b hF (fun q ⟨_, v0⟩ ⟨hnsE, hdrE, kpE, vpE, RE, hmE, hkE, hvE⟩ =>
        ⟨hnsE, hdrE, kpE, vpE, RE ⋆ F, by
          have h2 := sep_lift_mid hF (by fperm hmE :
            ((LeanObjHdr.bytesRep.atPtr q hdrE ⋆ cell64 (q + 8#64) kpE ⋆
              cell64 (q + 16#64) vpE) ⋆ RE) mR)
          fperm h2, lkNameMemAt_lift_m hF hkE, by
            cases v0 with
            | ofString _ =>
              rcases hvE with ⟨h1, h2, sD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, sD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) sD) ⋆ RD) mR)
                fperm h6, lkStringMemAt_lift_b hF h5⟩
            | ofBool b =>
              rcases hvE with ⟨h1, h2, RD, h3, h4⟩
              exact ⟨h1, h2, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆
                    cell (t := i8) (vpE + 8#64) (if b then 1#8 else 0#8)) ⋆ RD) mR)
                fperm h6⟩
            | ofName _ =>
              rcases hvE with ⟨h1, h2, nD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, nD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) nD) ⋆ RD) mR)
                fperm h6, lkNameMemAt_lift_m hF h5⟩
            | ofNat _ =>
              rcases hvE with ⟨h1, h2, nD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, nD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) nD) ⋆ RD) mR)
                fperm h6, h5⟩
            | ofInt _ => rcases hvE with ⟨_, _, _, _, _, _, hf⟩; exact False.elim hf
            | ofSyntax _ =>
              rcases hvE with ⟨h1, h2, sD, RD, h3, h4, h5⟩
              exact ⟨h1, h2, sD, RD ⋆ F, h3, by
                have h6 := sep_lift_mid hF (by fperm h4 :
                  ((LeanObjHdr.bytesRep.atPtr vpE h2 ⋆ cell64 (vpE + 8#64) sD) ⋆ RD) mR)
                fperm h6, (lkSyntaxMemAt_lift_b hF).1 _ _ h5⟩⟩) hmd,
      lkExprMemAt_lift_b hF hch⟩
  | .proj _ _ _, p, ⟨hns, hdr, sp, ip, ep, R, ht, ho, hm, hsn, hi, hch⟩ =>
    ⟨hns, hdr, sp, ip, ep, R ⋆ F, ht, ho, by
      have h2 := sep_lift_mid hF (by fperm hm :
        ((LeanObjHdr.bytesRep.atPtr p hdr ⋆ cell64 (p + 8#64) sp ⋆ cell64 (p + 16#64) ip ⋆
          cell64 (p + 24#64) ep ⋆ cell64 (p + 32#64) _) ⋆ R) mR)
      fperm h2, lkNameMemAt_lift_m hF hsn, hi, lkExprMemAt_lift_b hF hch⟩

/-- Bridges `LkTwoZoneExtInv` + `LkHeapTcWf` + `LkNoNonMissingSyntaxMData` directly into real
compiled `Core.ProofsCoreAlgExprEq2.lkExprEqvSpec` (zero mocks!), preserving `ext` and all heap
objects in-place (`SameRegionsGeom`). -/
theorem lkTwoZoneExt_exprEqv_step {rt pool a b : BitVec 64} {ea eb : LkExpr}
    {M : Nat} {H : LkHeapMap} {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64}
    {Q : Post [i32]} {X : XPost}
    (hwfTc : LkHeapTcWf M H) (hNoSyn : LkNoNonMissingSyntaxMData (LiveNatIn H) m)
    (ha : LiveExprIn H a ea) (hb : LiveExprIn H b eb)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ (res : BitVec 32) (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m' →
      (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32) → Q (res, ()) m') :
    lkExprEqvSpec (rt, pool, a, b, ()) m Q X := by
  have hwfH := lkTwoZoneExt_heapWf hm
  rcases sep_pure_l.mp hm with ⟨_, hm1⟩
  obtain ⟨mCore, mRest0, hu0, hd0, hCore, hRest0⟩ := sep_iff.mp
    (by fperm hm1 :
      (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆ (LkPersistMem LkPersistMap.empty ⋆ F)) m)
  rcases hCore with ⟨regs, live, rm, addrs, dsRest, dsCapBytes, hnd, _, _, hdom, _,
    hdelLen, hdelLe, _, hliveObjs, hcap0, hcapPos, hextra, hobjWf, hliveDom, hmCore⟩
  have hmFull : (MultiHeapInv rt regs live ⋆
      (lkHeapObjsMem H addrs ⋆ lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m := by
    have h0 := sep_iff.mpr ⟨mCore, mRest0, hu0, hd0, hmCore, hRest0⟩; fperm h0
  obtain ⟨mMH, mR, huR, hdR, hMH, hR⟩ := sep_iff.mp hmFull
  have hLift : (MultiHeapInv rt regs live ⋆ Eq mR) m :=
    sep_iff.mpr ⟨mMH, mR, huR, hdR, hMH, rfl⟩
  have hwfO : ∀ q o, H q = some o → o.pay.Wf o.hdr o.cap :=
    fun q o hq => (hobjWf q o (Or.inl hq)).2.2.2.2.2.1
  have hR' : (lkHeapObjsMem H addrs ⋆
      (lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) mR := by
    fperm hR
  have hNC := lkHeapObjsMem_to_natPairCompat hnd hdom hwfH hwfO hwfTc.1 hR'
  have hDetR : LkExprMemDet (LiveNatIn H) (fun _ _ => False) mR :=
    lkExprMemDet_of_no_nonmissing_syntax hNC.2
      (fun p md e' k s hExpr hMem => hNoSyn p md e' k s (lkExprMemAt_lift_b hLift hExpr) hMem)
  refine ⟨LiveNatIn H, fun _ _ => False, ea, eb, regs, live, mR, hLift, hNC,
    lkIntPairCompat_false mR, lkLevelMemDet_of_nat_det hNC.2, hDetR,
    lkHeapObjsMem_to_exprMemAt hdom hwfO hR' ha (hwfTc.2.2 a ea ha).2,
    lkHeapObjsMem_to_exprMemAt hdom hwfO hR' hb (hwfTc.2.2 b eb hb).2,
    fun res regs' m' _ hm' hres => ?_⟩
  obtain ⟨mMH', mR', huR', hdR', hMH', hmR'⟩ := sep_iff.mp hm'
  subst hmR'
  have hmFull' : (MultiHeapInv rt regs' live ⋆
      (lkHeapObjsMem H addrs ⋆ lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
       lkHeapObjsMem LkHeapMap.empty [] ⋆ LkPersistMem LkPersistMap.empty ⋆ F)) m' :=
    sep_iff.mpr ⟨mMH', mR, huR', hdR', hMH', hR⟩
  have hcore' : (LkZoneCoreInv rt H [] LkHeapMap.empty 0 ext 0 ⋆
      (LkPersistMem LkPersistMap.empty ⋆ F)) m' := by
    obtain ⟨mA', mB', hu', hd', hA', hB'⟩ := sep_iff.mp (by fperm hmFull' :
      ((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ lkDelStackMem rm [] dsRest dsCapBytes ⋆
        lkHeapObjsMem H addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆
       (LkPersistMem LkPersistMap.empty ⋆ F)) m')
    exact sep_iff.mpr ⟨mA', mB', hu', hd',
      ⟨regs', live, rm, addrs, dsRest, dsCapBytes, hnd, List.Pairwise.nil, fun _ => Or.inr rfl,
       hdom, (fun _ => by simp [LkHeapMap.empty]), hdelLen, hdelLe, Nat.zero_le _, hliveObjs,
       hcap0, hcapPos, hextra, hobjWf, hliveDom, hA'⟩, hB'⟩
  exact hQ res m' (sep_pure_l.mpr ⟨fun _ => Or.inr rfl, (by fperm hcore')⟩) hres

/-! ## 4. Framed `lk_expr_eq_core` & `lk_expr_eqv` Ext WPs (`Func.wp_frame`) -/

private def envCons (nm : String) (as rs : List Ty) (S : Spec as rs) (Γ : Env) : Env :=
  fun f as' rs' =>
    if h : f = nm ∧ as' = as ∧ rs' = rs then
      fun args m Q X => by rcases h with ⟨_, rfl, rfl⟩; exact S args m Q X
    else Γ f as' rs'

private theorem envCons_has_head {nm : String} {as rs : List Ty} {S : Spec as rs} {Γ : Env} :
    (envCons nm as rs S Γ).Has nm S := by
  intro xs m Q X h; unfold envCons; rw [dite_eq_left ⟨rfl, rfl, rfl⟩]; exact h

private theorem envCons_has_tail {nm nm' : String} {as rs as' rs' : List Ty}
    {S : Spec as rs} {S' : Spec as' rs'} {Γ : Env}
    (hne : nm' ≠ nm) (h : Γ.Has nm' S') : (envCons nm as rs S Γ).Has nm' S' := by
  intro xs m Q X hs; unfold envCons; rw [dite_eq_right (fun hc => hne hc.1)]; exact h xs m Q X hs

private def SpecFrameable {as rs : List Ty} (S : Spec as rs) : Prop :=
  ∀ (r : Mem 64) (xs : Tup Val as) (m₁ : Mem 64) (P : Post rs) (E : XPost),
    m₁.inter r = ∅ → S xs m₁ P E →
    S xs (m₁.union r)
      (fun vs m' => (P vs ⋆ Eq r) m')
      (fun g cs ys m' => (E g cs ys ⋆ Eq r) m')

private theorem envCons_frame {r : Mem 64} {nm : String} {as rs : List Ty} {S : Spec as rs}
    {Γ₁ Γ₂ : Env} (hHas : Γ₂.Has nm S) (hFr : SpecFrameable S)
    (hRest : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ → Γ₁ f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m') (fun g cs xs m' => (E g cs xs ⋆ Eq r) m')) :
    ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ → (envCons nm as rs S Γ₁) f as' bs' args m₁ P E →
      Γ₂ f as' bs' args (m₁.union r)
        (fun vs m' => (P vs ⋆ Eq r) m') (fun g cs xs m' => (E g cs xs ⋆ Eq r) m') := by
  intro f as' bs' args m₁ P E hd h
  unfold envCons at h
  by_cases hc : f = nm ∧ as' = as ∧ bs' = rs
  · rw [dite_eq_left hc] at h
    rcases hc with ⟨rfl, rfl, rfl⟩
    exact hHas args (m₁.union r) _ _ (hFr r args m₁ P E hd h)
  · rw [dite_eq_right hc] at h
    exact hRest f as' bs' args m₁ P E hd h

private theorem sep_union_eq {P : Mem 64 → Prop} {m r : Mem 64}
    (hd : m.inter r = ∅) (hm : P m) : (P ⋆ Eq r) (m.union r) :=
  sep_iff.mpr ⟨m, r, rfl, hd, hm, rfl⟩

private theorem sep_frame_r {P R : Mem 64 → Prop} {m r : Mem 64}
    (hd : m.inter r = ∅) (hm : (P ⋆ R) m) : (P ⋆ (R ⋆ Eq r)) (m.union r) := by
  have h := sep_union_eq hd hm; fperm h

private theorem sep_unframe_r {P R : Mem 64 → Prop} {m' r : Mem 64}
    (hm' : (P ⋆ (R ⋆ Eq r)) m') : ((P ⋆ R) ⋆ Eq r) m' := by
  fperm hm'

private theorem frame_c0MheapMalloc : SpecFrameable c0MheapMallocSpec := by
  rintro r ⟨mh, sz, ⟨⟩⟩ m₁ P _ hd ⟨regs, live, R, hm, hQ⟩
  refine ⟨regs, live, R ⋆ Eq r, sep_frame_r hd hm, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm'⟩ | ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, h8, h9, hm'⟩
  · exact sep_mono (fun _ hx => hQ 0#64 _ (Or.inl ⟨rfl, hoom, hx⟩)) (sep_unframe_r hm')
  · exact sep_mono (fun _ hx =>
        hQ p _ (Or.inr ⟨regs', cap, h1, h2, h3, h4, h5, h6, h7, h8, h9, hx⟩))
      (by fperm hm' : ((MultiHeapInv mh regs' (live.insert p cap) ⋆ region p cap ⋆ R) ⋆ Eq r) m')

private theorem frame_c0MheapRealloc : SpecFrameable c0MheapReallocSpec := by
  rintro r ⟨mh, p, newSz, ⟨⟩⟩ m₁ P E hd h
  dsimp only [c0MheapReallocSpec] at h ⊢
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at h ⊢
    exact frame_c0MheapMalloc r (mh, newSz, ()) m₁ P _ hd h
  · rw [ite_eq_right hp0] at h ⊢
    rcases h with ⟨regs, live, R, oldCap, bs, hl, hbl, hm, hbr⟩
    refine ⟨regs, live, R ⋆ Eq r, oldCap, bs, hl, hbl,
      by have h0 := sep_union_eq hd hm; fperm h0, ?_⟩
    by_cases hsz0 : newSz = 0#64
    · rw [ite_eq_left hsz0] at hbr ⊢
      intro regs' m' hg hm'
      exact sep_mono (fun _ hx => hbr regs' _ hg hx) (sep_unframe_r hm')
    · rw [ite_eq_right hsz0] at hbr ⊢
      intro p' m' hres
      rcases hres with ⟨rfl, hoom, hm'⟩ |
        ⟨regs', newCap, bs', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hm'⟩
      · exact sep_mono (fun _ hx => hbr 0#64 _ (Or.inl ⟨rfl, hoom, hx⟩))
          (by fperm hm' : ((MultiHeapInv mh regs live ⋆ bytes p bs ⋆ R) ⋆ Eq r) m')
      · exact sep_mono (fun _ hx =>
            hbr p' _ (Or.inr ⟨regs', newCap, bs', h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
              hx⟩))
          (by fperm hm' :
            ((MultiHeapInv mh regs' ((live.erase p).insert p' newCap) ⋆ bytes p' bs' ⋆ R) ⋆
              Eq r) m')

private theorem frame_c0MheapFree : SpecFrameable c0MheapFreeSpec := by
  rintro r ⟨mh, p, ⟨⟩⟩ m₁ P _ hd ⟨regs, live, R, hbr⟩
  refine ⟨regs, live, R ⋆ Eq r, ?_⟩
  by_cases hp0 : p = 0#64
  · rw [ite_eq_left hp0] at hbr ⊢
    exact ⟨sep_frame_r hd hbr.1,
      fun m' hm' => sep_mono (fun _ hx => hbr.2 _ hx) (sep_unframe_r hm')⟩
  · rw [ite_eq_right hp0] at hbr ⊢
    rcases hbr with ⟨cap, hl, hm, hQ⟩
    exact ⟨cap, hl, by have h0 := sep_union_eq hd hm; fperm h0,
      fun regs' m' hg hm' => sep_mono (fun _ hx => hQ regs' _ hg hx) (sep_unframe_r hm')⟩

private theorem frame_lkObjTag : SpecFrameable lkObjTagSpec := by
  rintro r ⟨o, ⟨⟩⟩ m₁ P _ hd h; dsimp only [lkObjTagSpec] at h ⊢
  by_cases hsc : isTaggedScalar o = true
  · rw [ite_eq_left hsc] at h ⊢; exact sep_union_eq hd h
  · rw [ite_eq_right hsc] at h ⊢
    rcases h with ⟨hdr, R, hm, hQ⟩
    exact ⟨hdr, R ⋆ Eq r, sep_frame_r hd hm, sep_union_eq hd hQ⟩

private theorem frame_lkIsExclusive : SpecFrameable lkIsExclusiveSpec := by
  rintro r ⟨o, ⟨⟩⟩ m₁ P _ hd h; dsimp only [lkIsExclusiveSpec] at h ⊢
  by_cases hbad : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hbad] at h ⊢; exact sep_union_eq hd h
  · rw [ite_eq_right hbad] at h ⊢
    rcases h with ⟨hdr, R, hm, hQ⟩
    exact ⟨hdr, R ⋆ Eq r, sep_frame_r hd hm, sep_union_eq hd hQ⟩

private theorem frame_lkCtorGet : SpecFrameable lkCtorGetSpec := by
  rintro r ⟨o, i, ⟨⟩⟩ m₁ P _ hd ⟨v, R, hm, hQ⟩
  exact ⟨v, R ⋆ Eq r, sep_frame_r hd hm, sep_union_eq hd hQ⟩

private theorem frame_lkNatBeq : SpecFrameable lkNatBeqSpec := by
  rintro r ⟨pool, a, b, ⟨⟩⟩ m₁ P _ hd ⟨aVal, bVal, R, hm, hQ⟩
  exact ⟨aVal, bVal, R ⋆ Eq r, sep_frame_r hd hm, sep_union_eq hd hQ⟩

private theorem frame_lkNameEq : SpecFrameable lkNameEqSpec := by
  rintro r ⟨pool, a, b, ⟨⟩⟩ m₁ P _ hd ⟨NatAt, na, nb, hNC, _, ha, hb, hQ⟩
  have hLift : (Eq r ⋆ Eq m₁) (m₁.union r) := by
    have h := sep_union_eq hd (P := Eq m₁) rfl; fperm h
  have hNC' := lkNatPairCompat_lift_m hLift hNC
  exact ⟨NatAt, na, nb, hNC', lkNameMemDet_of_nat_det hNC'.2,
    lkNameMemAt_lift_m hLift ha, lkNameMemAt_lift_m hLift hb, sep_union_eq hd hQ⟩

private theorem sep_mh_eq_union {rt : BitVec 64} {regs : List RegionEntry} {live : AllocMap}
    {mR m₁ r : Mem 64} (hd : m₁.inter r = ∅) (hm : (MultiHeapInv rt regs live ⋆ Eq mR) m₁) :
    mR.inter r = ∅ ∧ (MultiHeapInv rt regs live ⋆ Eq (mR.union r)) (m₁.union r) := by
  have hcomb : (MultiHeapInv rt regs live ⋆ (Eq mR ⋆ Eq r)) (m₁.union r) := by
    have h := sep_union_eq hd hm; fperm h
  obtain ⟨mMH, mRr, hu, hd0, hMH, hRr⟩ := sep_iff.mp hcomb
  obtain ⟨a, b, huRr, hdRr, ha, hb⟩ := sep_iff.mp hRr
  subst ha; subst hb
  exact ⟨hdRr, sep_iff.mpr ⟨mMH, mRr, hu, hd0, hMH, huRr⟩⟩

private theorem sep_mh_eq_ununion {rt : BitVec 64} {regs' : List RegionEntry} {live : AllocMap}
    {mR r m' : Mem 64} (hdRr : mR.inter r = ∅)
    (hm' : (MultiHeapInv rt regs' live ⋆ Eq (mR.union r)) m') :
    ((MultiHeapInv rt regs' live ⋆ Eq mR) ⋆ Eq r) m' := by
  have h1 : (MultiHeapInv rt regs' live ⋆ (Eq mR ⋆ Eq r)) m' :=
    sep_mono_r (fun _ hx => by subst hx; exact sep_union_eq hdRr rfl) hm'
  fperm h1

private theorem frame_lkLevelEq : SpecFrameable lkLevelEqSpec := by
  rintro r ⟨rt, pool, a, b, ⟨⟩⟩ m₁ P _ hd ⟨NatAt, la, lb, regs, live, mR, hm, hNC, _, ha, hb, hQ⟩
  obtain ⟨hdRr, hmU⟩ := sep_mh_eq_union hd hm
  have hLift : (Eq r ⋆ Eq mR) (mR.union r) := by
    have h := sep_union_eq hdRr (P := Eq mR) rfl; fperm h
  have hNC' := lkNatPairCompat_lift_m hLift hNC
  exact ⟨NatAt, la, lb, regs, live, mR.union r, hmU, hNC', lkLevelMemDet_of_nat_det hNC'.2,
    lkLevelMemAt_lift_m hLift ha, lkLevelMemAt_lift_m hLift hb,
    fun res regs' m' hg hm' hres =>
      sep_mono (fun _ hx => hQ res regs' _ hg hx hres) (sep_mh_eq_ununion hdRr hm')⟩

private theorem frame_lkLevelListEq : SpecFrameable lkLevelListEqSpec := by
  rintro r ⟨rt, pool, us, vs, ⟨⟩⟩ m₁ P _ hd
    ⟨NatAt, lus, lvs, regs, live, mR, hm, hNC, _, hus, hvs, hQ⟩
  obtain ⟨hdRr, hmU⟩ := sep_mh_eq_union hd hm
  have hLift : (Eq r ⋆ Eq mR) (mR.union r) := by
    have h := sep_union_eq hdRr (P := Eq mR) rfl; fperm h
  have hNC' := lkNatPairCompat_lift_m hLift hNC
  exact ⟨NatAt, lus, lvs, regs, live, mR.union r, hmU, hNC', lkLevelMemDet_of_nat_det hNC'.2,
    lkListLevelMemAt_lift_m hLift hus, lkListLevelMemAt_lift_m hLift hvs,
    fun res regs' m' hg hm' hres =>
      sep_mono (fun _ hx => hQ res regs' _ hg hx hres) (sep_mh_eq_ununion hdRr hm')⟩

private theorem frame_lkExprHash : SpecFrameable lkExprHashSpec := by
  rintro r ⟨e, ⟨⟩⟩ m₁ P _ hd ⟨hdr, d, R, hm, hQ⟩
  exact ⟨hdr, d, R ⋆ Eq r, by have h := sep_union_eq hd hm; fperm h, sep_union_eq hd hQ⟩

private theorem frame_lkExprBinderInfo : SpecFrameable lkExprBinderInfoSpec := by
  rintro r ⟨e, ⟨⟩⟩ m₁ P _ hd ⟨hns, hdr, R, hbr⟩
  refine ⟨hns, hdr, R ⋆ Eq r, ?_⟩
  by_cases ht : hdr.tag = 6#8 ∨ hdr.tag = 7#8
  · rw [ite_eq_left ht] at hbr ⊢
    rcases hbr with ⟨bi, hm, hQ⟩
    exact ⟨bi, by have h := sep_union_eq hd hm; fperm h, sep_union_eq hd hQ⟩
  · rw [ite_eq_right ht] at hbr ⊢
    exact ⟨sep_frame_r hd hbr.1, sep_union_eq hd hbr.2⟩

private theorem frame_lkExprLetNondep : SpecFrameable lkExprLetNondepSpec := by
  rintro r ⟨e, ⟨⟩⟩ m₁ P _ hd ⟨hns, hdr, R, hbr⟩
  refine ⟨hns, hdr, R ⋆ Eq r, ?_⟩
  by_cases ht : hdr.tag = 8#8
  · rw [ite_eq_left ht] at hbr ⊢
    rcases hbr with ⟨nd, hm, hQ⟩
    exact ⟨nd, by have h := sep_union_eq hd hm; fperm h, sep_union_eq hd hQ⟩
  · rw [ite_eq_right ht] at hbr ⊢
    exact ⟨sep_frame_r hd hbr.1, sep_union_eq hd hbr.2⟩

private theorem frame_lkLitEq : SpecFrameable lkLitEqSpec := by
  rintro r ⟨pool, a, b, ⟨⟩⟩ m₁ P _ hd h; dsimp only [lkLitEqSpec] at h ⊢
  by_cases hab : a = b
  · rw [ite_eq_left hab] at h ⊢; exact sep_union_eq hd h
  · rw [ite_eq_right hab] at h ⊢
    rcases h with ⟨hnsa, hnsb, hdrA, hdrB, pa, pb, Fa, Fb, hmA, hmB, hbr⟩
    refine ⟨hnsa, hnsb, hdrA, hdrB, pa, pb, Fa ⋆ Eq r, Fb ⋆ Eq r,
      by have h := sep_union_eq hd hmA; fperm h,
      by have h := sep_union_eq hd hmB; fperm h, ?_⟩
    by_cases htag : hdrA.tag ≠ hdrB.tag
    · rw [ite_eq_left htag] at hbr ⊢; exact sep_union_eq hd hbr
    · rw [ite_eq_right htag] at hbr ⊢
      by_cases h0 : hdrA.tag = 0#8
      · rw [ite_eq_left h0] at hbr ⊢
        exact frame_lkNatBeq r (pool, pa, pb, ()) m₁ _ _ hd hbr
      · rw [ite_eq_right h0] at hbr ⊢
        dsimp only [lkStringEqSpec] at hbr ⊢
        by_cases hpab : pa = pb
        · rw [ite_eq_left hpab] at hbr ⊢; exact sep_union_eq hd hbr
        · rw [ite_eq_right hpab] at hbr ⊢
          rcases hbr with ⟨bsA, bsB, hsA, hsB, hQ⟩
          have hLift : (Eq r ⋆ Eq m₁) (m₁.union r) := by
            have h := sep_union_eq hd (P := Eq m₁) rfl; fperm h
          exact ⟨bsA, bsB, lkStringMemAt_lift_b hLift hsA, lkStringMemAt_lift_b hLift hsB,
            sep_union_eq hd hQ⟩

private theorem frame_lkMDataEq : SpecFrameable lkMDataEqSpec := by
  rintro r ⟨rt, pool, a, b, ⟨⟩⟩ m₁ P _ hd ⟨NatAt, IntAt, mda, mdb, regs, live, mR, hm,
    hNC, hIC, ha, hb, hQ⟩
  obtain ⟨hdRr, hmU⟩ := sep_mh_eq_union hd hm
  have hLift : (Eq r ⋆ Eq mR) (mR.union r) := by
    have h := sep_union_eq hdRr (P := Eq mR) rfl; fperm h
  exact ⟨NatAt, IntAt, mda, mdb, regs, live, mR.union r, hmU,
    lkNatPairCompat_lift_m hLift hNC, lkIntPairCompat_lift_m hLift hIC,
    lkMDataMemAt_lift_m hLift ha, lkMDataMemAt_lift_m hLift hb,
    fun res regs' m' hg hm' hres =>
      sep_mono (fun _ hx => hQ res regs' _ hg hx hres) (sep_mh_eq_ununion hdRr hm')⟩

private theorem frame_lkPsetInit : SpecFrameable lkPsetInitSpec := by
  rintro r ⟨p, ⟨⟩⟩ m₁ P _ hd ⟨e0, c0, l0, R, hm, hQ⟩
  exact ⟨e0, c0, l0, R ⋆ Eq r, sep_frame_r hd hm,
    fun m' hm' => sep_mono (fun _ hx => hQ _ hx) (sep_unframe_r hm')⟩

private theorem frame_lkPsetDestroy : SpecFrameable lkPsetDestroySpec := by
  rintro r ⟨mh, p, ⟨⟩⟩ m₁ P _ hd ⟨regs, live, entries, cap, len, R, hbr⟩
  refine ⟨regs, live, entries, cap, len, R ⋆ Eq r, ?_⟩
  by_cases he0 : entries = 0#64
  · rw [ite_eq_left he0] at hbr ⊢
    exact ⟨by have h := sep_union_eq hd hbr.1; fperm h,
      fun m' hm' => sep_mono (fun _ hx => hbr.2 _ hx)
        (by fperm hm' :
          ((MultiHeapInv mh regs live ⋆ lkPsetHdrMem p 0#64 0#64 0#64 ⋆ R) ⋆ Eq r) m')⟩
  · rw [ite_eq_right he0] at hbr ⊢
    rcases hbr with ⟨eCap, hl, hm, hQ⟩
    exact ⟨eCap, hl, by have h := sep_union_eq hd hm; fperm h,
      fun regs' m' hg hm' => sep_mono (fun _ hx => hQ regs' _ hg hx)
        (by fperm hm' : ((MultiHeapInv mh regs' (live.erase entries) ⋆
          lkPsetHdrMem p 0#64 0#64 0#64 ⋆ R) ⋆ Eq r) m')⟩

private theorem frame_lkPsetContains : SpecFrameable lkPsetContainsSpec := by
  rintro r ⟨s, a, b, ⟨⟩⟩ m₁ P _ hd ⟨entries, cap, len, es, R, hwf, hm, hQ⟩
  exact ⟨entries, cap, len, es, R ⋆ Eq r, hwf, by have h := sep_union_eq hd hm; fperm h,
    sep_union_eq hd hQ⟩

private theorem frame_lkPsetInsertStrong : SpecFrameable lkPsetInsertStrongSpec := by
  rintro r ⟨mh, s, a, b, ⟨⟩⟩ m₁ P _ hd ⟨regs, live, entries, cap, len, es, allocCap, R,
    hec, hes, hm, hbr⟩
  refine ⟨regs, live, entries, cap, len, es, allocCap, R ⋆ Eq r, hec, hes,
    by have h := sep_union_eq hd hm; fperm h, ?_⟩
  by_cases hhit : entries ≠ 0#64 ∧
      lkPsetProbeAux es (cap - 1#64) a b (lkHashPair a b &&& (cap - 1#64)) cap.toNat = true
  · rw [ite_eq_left hhit] at hbr ⊢; exact sep_union_eq hd hbr
  · rw [ite_eq_right hhit] at hbr ⊢
    intro res m' hres
    rcases hres with ⟨rfl, hoom, hm'⟩ |
      ⟨regs1, live1, entries1, cap1, es1, allocCap1, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11,
        h12, hmatch⟩
    · exact sep_mono (fun _ hx => hbr 2#32 _ (Or.inl ⟨rfl, hoom, hx⟩))
        (by fperm hm' :
          ((MultiHeapInv mh regs live ⋆ lkPsetHdrMem s entries cap len ⋆
            lkSlot24BufFoot entries cap es allocCap ⋆ R) ⋆ Eq r) m')
    · cases hpr : lkPsetInsProbe es1 cap1 a b with
      | none =>
        rw [hpr] at hmatch
        exact sep_mono (fun _ hx => hbr res _ (Or.inr ⟨regs1, live1, entries1, cap1, es1, allocCap1,
          h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, by rw [hpr]; exact ⟨hmatch.1, hx⟩⟩))
          (by fperm hmatch.2 :
            ((MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
              lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) ⋆ Eq r) m')
      | some o =>
        cases o with
        | none =>
          rw [hpr] at hmatch
          exact sep_mono (fun _ hx => hbr res _ (Or.inr
            ⟨regs1, live1, entries1, cap1, es1, allocCap1, h1, h2, h3, h4, h5, h6, h7, h8, h9,
              h10, h11, h12, by rw [hpr]; exact ⟨hmatch.1, hx⟩⟩))
            (by fperm hmatch.2 :
              ((MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 len ⋆
                lkSlot24BufFoot entries1 cap1 es1 allocCap1 ⋆ R) ⋆ Eq r) m')
        | some dst =>
          rw [hpr] at hmatch
          exact sep_mono (fun _ hx => hbr res _ (Or.inr
            ⟨regs1, live1, entries1, cap1, es1, allocCap1, h1, h2, h3, h4, h5, h6, h7, h8, h9,
              h10, h11, h12, by rw [hpr]; exact ⟨hmatch.1, hmatch.2.1, hmatch.2.2.1, hx⟩⟩))
            (by fperm hmatch.2.2.2 :
              ((MultiHeapInv mh regs1 live1 ⋆ lkPsetHdrMem s entries1 cap1 (len + 1#64) ⋆
                lkSlot24BufFoot entries1 cap1 (es1.set dst.toNat (a, b, 1#64)) allocCap1 ⋆ R) ⋆
               Eq r) m')

/-- Framed specification of `lk_expr_eq_core`, separating immutable object memory `Eq mObjs`
(on which `LkExprMemDet` holds!) from arbitrary mutable frame `F` (e.g., cache buffers). -/
@[expose] def lkExprEqCoreFramedSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun (rt, _pool, a, b, compare_bi, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mObjs : Mem 64)
      (F : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ Eq mObjs ⋆ F) m ∧
      LkNatPairCompat NatAt mObjs ∧ LkIntPairCompat IntAt mObjs ∧
      LkLevelMemDet NatAt mObjs ∧ LkExprMemDet NatAt IntAt mObjs ∧
      lkExprMemAt NatAt IntAt mObjs ea a ∧ lkExprMemAt NatAt IntAt mObjs eb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mObjs ⋆ F) m' →
        (res = (if LkExpr.eqWith (compare_bi != 0#32) ea eb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

/-- Combined specification for `lk_expr_eq_core`: standard `lkExprEqCoreSpec` OR
framed `lkExprEqCoreFramedSpec`. -/
@[expose] def lkExprEqCoreExtSpec : Spec [i64, i64, i64, i64, i32] [i32] :=
  fun xs m Q X => lkExprEqCoreSpec xs m Q X ∨ lkExprEqCoreFramedSpec xs m Q X

/-- Real compiled FrameCalc WP for `lk_expr_eq_core.body` against `lkExprEqCoreExtSpec`, derived
from `lk_expr_eq_core_wp` via `Func.wp_frame` and `lk_expr_eq_core_wf` (ZERO mocks!). -/
theorem lk_expr_eq_core_ext_wp (Γ : Env)
    (hMalloc : Γ.Has "c0_mheap_malloc" c0MheapMallocSpec)
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hFree : Γ.Has "c0_mheap_free" c0MheapFreeSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hExcl : Γ.Has "lk_is_exclusive" lkIsExclusiveSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqSpec)
    (hNEq : Γ.Has "lk_name_eq" lkNameEqSpec) (hLevEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hLLEq : Γ.Has "lk_level_list_eq" lkLevelListEqSpec)
    (hHash : Γ.Has "lk_expr_hash" lkExprHashSpec)
    (hBI : Γ.Has "lk_expr_binder_info" lkExprBinderInfoSpec)
    (hND : Γ.Has "lk_expr_let_nondep" lkExprLetNondepSpec)
    (hLitEq : Γ.Has "lk_lit_eq" lkLitEqSpec) (hMdEq : Γ.Has "lk_mdata_eq" lkMDataEqSpec)
    (hPsetInit : Γ.Has "lk_pset_init" lkPsetInitSpec)
    (hPsetDest : Γ.Has "lk_pset_destroy" lkPsetDestroySpec)
    (hCont : Γ.Has "lk_pset_contains" lkPsetContainsSpec)
    (hIns : Γ.Has "lk_pset_insert" lkPsetInsertStrongSpec) :
    ∀ xs m Q X, lkExprEqCoreExtSpec xs m Q X → Func.wp Γ lk_expr_eq_core.body xs m Q X := by
  intro xs m Q X h
  rcases h with hStd | hFr
  · exact lk_expr_eq_core_wp Γ hMalloc hRealloc hFree hTag hExcl hGet hNatBeq hNEq hLevEq hLLEq
      hHash hBI hND hLitEq hMdEq hPsetInit hPsetDest hCont hIns xs m Q X hStd
  · rcases xs with ⟨rt, pool, a, b, cmpBi, ⟨⟩⟩
    rcases hFr with ⟨NatAt, IntAt, ea, eb, regs, live, mObjs, F, hm, hNC, hIC, hLDet, hEDet,
      ha, hb, hQ⟩
    obtain ⟨mSub, r, rfl, hdisj, hmSub, hrF⟩ := sep_iff.mp (by fperm hm :
      ((MultiHeapInv rt regs live ⋆ Eq mObjs) ⋆ F) m)
    let Γ1 : Env :=
      envCons "c0_mheap_malloc" _ _ c0MheapMallocSpec <|
      envCons "c0_mheap_realloc" _ _ c0MheapReallocSpec <|
      envCons "c0_mheap_free" _ _ c0MheapFreeSpec <|
      envCons "lk_obj_tag" _ _ lkObjTagSpec <|
      envCons "lk_is_exclusive" _ _ lkIsExclusiveSpec <|
      envCons "lk_ctor_get" _ _ lkCtorGetSpec <|
      envCons "lk_nat_beq" _ _ lkNatBeqSpec <|
      envCons "lk_name_eq" _ _ lkNameEqSpec <|
      envCons "lk_level_eq" _ _ lkLevelEqSpec <|
      envCons "lk_level_list_eq" _ _ lkLevelListEqSpec <|
      envCons "lk_expr_hash" _ _ lkExprHashSpec <|
      envCons "lk_expr_binder_info" _ _ lkExprBinderInfoSpec <|
      envCons "lk_expr_let_nondep" _ _ lkExprLetNondepSpec <|
      envCons "lk_lit_eq" _ _ lkLitEqSpec <|
      envCons "lk_mdata_eq" _ _ lkMDataEqSpec <|
      envCons "lk_pset_init" _ _ lkPsetInitSpec <|
      envCons "lk_pset_destroy" _ _ lkPsetDestroySpec <|
      envCons "lk_pset_contains" _ _ lkPsetContainsSpec <|
      envCons "lk_pset_insert" _ _ lkPsetInsertStrongSpec (fun _ _ _ _ _ _ _ => False)
    have hwp1 : Func.wp Γ1 lk_expr_eq_core.body (rt, pool, a, b, cmpBi, ()) mSub
        (fun vs m1 => ∃ regs', SameRegionsGeom regs regs' ∧
          (MultiHeapInv rt regs' live ⋆ Eq mObjs) m1 ∧
          (vs.1 = (if LkExpr.eqWith (cmpBi != 0#32) ea eb then 1#32 else 0#32) ∨ vs.1 = 2#32))
        (fun _ _ _ _ => False) := by
      refine lk_expr_eq_core_wp Γ1
        envCons_has_head
        (envCons_has_tail (by decide) envCons_has_head)
        (envCons_has_tail (by decide) (envCons_has_tail (by decide) envCons_has_head))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        (by repeat (first | exact envCons_has_head | apply envCons_has_tail (by decide)))
        _ _ _ _
        ⟨NatAt, IntAt, ea, eb, regs, live, mObjs, hmSub, hNC, hIC, hLDet, hEDet, ha, hb,
         fun res regs' m1 hg hm1 hres => ⟨regs', hg, hm1, hres⟩⟩
    have hFrEnv : ∀ f as' bs' args m₁ P E, m₁.inter r = ∅ → Γ1 f as' bs' args m₁ P E →
        Γ f as' bs' args (m₁.union r)
          (fun vs m' => (P vs ⋆ Eq r) m') (fun g cs xs m' => (E g cs xs ⋆ Eq r) m') :=
      envCons_frame hMalloc frame_c0MheapMalloc <|
      envCons_frame hRealloc frame_c0MheapRealloc <|
      envCons_frame hFree frame_c0MheapFree <|
      envCons_frame hTag frame_lkObjTag <|
      envCons_frame hExcl frame_lkIsExclusive <|
      envCons_frame hGet frame_lkCtorGet <|
      envCons_frame hNatBeq frame_lkNatBeq <|
      envCons_frame hNEq frame_lkNameEq <|
      envCons_frame hLevEq frame_lkLevelEq <|
      envCons_frame hLLEq frame_lkLevelListEq <|
      envCons_frame hHash frame_lkExprHash <|
      envCons_frame hBI frame_lkExprBinderInfo <|
      envCons_frame hND frame_lkExprLetNondep <|
      envCons_frame hLitEq frame_lkLitEq <|
      envCons_frame hMdEq frame_lkMDataEq <|
      envCons_frame hPsetInit frame_lkPsetInit <|
      envCons_frame hPsetDest frame_lkPsetDestroy <|
      envCons_frame hCont frame_lkPsetContains <|
      envCons_frame hIns frame_lkPsetInsertStrong (fun _ _ _ _ _ _ _ _ hf => False.elim hf)
    have hframed := Func.wp_frame (r := r) hFrEnv lk_expr_eq_core_wf hdisj hwp1
    refine wp_mono (fun vs m' hm' => ?_) (fun _ _ _ _ hm' => by
      obtain ⟨_, _, _, _, hf, _⟩ := sep_iff.mp hm'; exact False.elim hf) _ _ hframed
    obtain ⟨m1, r', hu', hd', ⟨regs', hg, hm1, hres⟩, hrEq⟩ := sep_iff.mp hm'
    subst hrEq
    have hmFull' : (MultiHeapInv rt regs' live ⋆ Eq mObjs ⋆ F) m' := by
      have h0 : ((MultiHeapInv rt regs' live ⋆ Eq mObjs) ⋆ F) m' :=
        sep_iff.mpr ⟨m1, r, hu', hd', hm1, hrF⟩
      fperm h0
    rcases vs with ⟨res, ⟨⟩⟩
    exact hQ res regs' m' hg hmFull' hres

/-- Framed specification of `lk_expr_eqv`, separating immutable object memory `Eq mObjs`
from arbitrary mutable frame `F` (preserved unchanged across cache rehashes!). -/
@[expose] def lkExprEqvFramedSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun (rt, _pool, a, b, ()) m Q _ =>
    ∃ (NatAt : BitVec 64 → Nat → Prop) (IntAt : BitVec 64 → Int → Prop)
      (ea eb : LkExpr) (regs : List RegionEntry) (live : AllocMap) (mObjs : Mem 64)
      (F : Mem 64 → Prop),
      (MultiHeapInv rt regs live ⋆ Eq mObjs ⋆ F) m ∧
      LkNatPairCompat NatAt mObjs ∧ LkIntPairCompat IntAt mObjs ∧
      LkLevelMemDet NatAt mObjs ∧ LkExprMemDet NatAt IntAt mObjs ∧
      lkExprMemAt NatAt IntAt mObjs ea a ∧ lkExprMemAt NatAt IntAt mObjs eb b ∧
      ∀ (res : BitVec 32) (regs' : List RegionEntry) (m' : Mem 64),
        SameRegionsGeom regs regs' →
        (MultiHeapInv rt regs' live ⋆ Eq mObjs ⋆ F) m' →
        (res = (if ea.eqv eb then 1#32 else 0#32) ∨ res = 2#32) →
        Q (res, ()) m'

/-- Combined specification for `lk_expr_eqv`: standard `lkExprEqvSpec` OR
framed `lkExprEqvFramedSpec`. -/
@[expose] def lkExprEqvExtSpec : Spec [i64, i64, i64, i64] [i32] :=
  fun xs m Q X => lkExprEqvSpec xs m Q X ∨ lkExprEqvFramedSpec xs m Q X

theorem lkExprEqvExtSpec_xfree : lkExprEqvExtSpec.XFree :=
  fun _ _ _ _ _ h => h.imp (lkExprEqvSpec_xfree _ _ _ _ _) fun hFr => hFr

/-- Real compiled FrameCalc WP for `lk_expr_eqv.body` against `lkExprEqvExtSpec`. -/
theorem lk_expr_eqv_ext_wp (Γ : Env) (hCore : Γ.Has "lk_expr_eq_core" lkExprEqCoreExtSpec) :
    ∀ xs m Q X, lkExprEqvExtSpec xs m Q X → Func.wp Γ lk_expr_eqv.body xs m Q X := by
  rintro ⟨rt, pool, a, b, ⟨⟩⟩ m0 Q X h
  change wp Γ Q X _ m0; dsimp only [lk_expr_eqv, lk_expr_eqv_body]
  apply wp_call_of_spec; apply hCore; dsimp only [vals, Arg.val, lkExprEqCoreExtSpec]
  rcases h with hStd | hFr
  · exact Or.inl hStd
  · exact Or.inr hFr

end

/-! ## 5. `#assert_std3` Axiom Hygiene Guards (100% Direct Public Coverage) -/

#assert_std3 lkNatSubSmallBTwoZoneExtSpec
#assert_std3 lkNatSubExtSpec
#assert_std3 lkNatSubExtSpec_xfree
#assert_std3 lk_nat_sub_ext_wp
#assert_std3 lkExprInstantiateLParamsFastExtSpec
#assert_std3 lkExprInstantiateLParamsExtSpec
#assert_std3 lkExprInstantiateLParamsExtSpec_xfree
#assert_std3 lk_expr_instantiate_lparams_ext_wp
#assert_std3 lkExprMemAt_lift_b
#assert_std3 lkTwoZoneExt_exprEqv_step
#assert_std3 lkExprEqCoreFramedSpec
#assert_std3 lkExprEqCoreExtSpec
#assert_std3 lk_expr_eq_core_ext_wp
#assert_std3 lkExprEqvFramedSpec
#assert_std3 lkExprEqvExtSpec
#assert_std3 lkExprEqvExtSpec_xfree
#assert_std3 lk_expr_eqv_ext_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpBridges
