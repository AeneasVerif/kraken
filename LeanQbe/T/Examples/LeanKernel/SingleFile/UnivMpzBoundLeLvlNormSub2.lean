/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 Inclusive-MPZ Level Norm Sub-Loops Part 2 (`SingleFile/UnivMpzBoundLeLvlNormSub2`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ mirrors of
`lkNormPendDrainAsc_le_wp` and `lkNormFstkLoop_le_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub2

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap LeanQbe.T.Std.Alloc.Growable.Proofs.MultiHeap
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObjDecOom
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsTwoZoneExt
open LeanQbe.T.Examples.LeanKernel.Core.Level
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsTwoZone
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel2
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevelNormLt
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel3
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel5
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgLevel6Base
open LeanQbe.T.Examples.LeanKernel.Core.ProofsCoreAlgCommon
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivHeapDen
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicRuntimeWpCore
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpZoneEx
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormSub
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm1
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm2
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub1
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlNormSub2 leaked arch imports: {arch.toList}"


local fc_simp_set! wpNS := [
  op1_eq_mk, op2_eq_mk, wp_let_copy_eq, wp_let_add_eq, wp_let_sub_eq, wp_let_mul_eq,
  wp_let_and_eq, wp_let_or_eq, wp_let_shl_eq, wp_let_lshr_eq, wp_let_cmp_eq, wp_let_select_eq,
  wp_let_zext_eq, wp_let_trunc_eq, wp_let_ofBool_eq, wp_load, wp_store, wp_jnz, wp_jump, wp_ret,
  OpCode.eq, OpCode.ne, OpCode.ult, OpCode.ule, OpCode.ugt, OpCode.uge, vals_nil, vals_cons,
  Arg.val_var, Arg.val_imm, Blocks.get_here, Blocks.get_there, evalBits_eq_beq, evalBits_ne_bne,
  evalBits_ult_eq, evalBits_ule_eq, evalBits_ugt_eq, evalBits_uge_eq, lift1, lift2, liftCmp,
  shl_three, cast_eq, ite_self, Bool.false_or, Bool.or_false, Bool.true_and, Bool.and_true,
  Bool.not_true, Bool.not_false, Bool.false_eq_true, Bool.true_eq_false, ite_true, ite_false,
  true_and, and_true, false_implies, true_implies, Option.some.injEq, exists_eq_left',
  decide_eq_true_eq, decide_eq_false_iff_not, beq_iff_eq, bne_iff_ne, ne_eq, Bool.not_eq_true,
  beq_eq_false_iff_ne, bne_eq_false_iff_eq, beq_self_eq_true, BitVec.reduceToNat, Nat.reduceMod,
  Nat.reduceLeDiff]

public section

theorem lkNormPendDrainAsc_le_wp {Γ : Env} {rt pbase pcap0 pPtr0 ptop0 cur0 fPtr aPtr : BitVec 64}
    {hasRes0 : BitVec 32} {H0 H : LkHeapMap} {R0 T0 T : BitVec 64 → Nat} {ext : AllocMap}
    {fCap aCap pRawCap0 : Nat} {orig : LkLevel} {pBelow : List (BitVec 64)}
    {pend0 : List (LkLevel × BitVec 64)} {pTail0 : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jout : Cont [i64, i64, i64, i64, i32, i32, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs : LkTempStateLe H0 R0 H T)
    (hfresh0 : Alloc3Fresh ext fPtr aPtr pPtr0) (hpbase : pBelow.length = pbase.toNat)
    (hptop0 : pBelow.length + pend0.length = ptop0.toNat) (htopLe0 : ptop0.toNat ≤ pcap0.toNat)
    (hcapPos0 : 0 < pcap0.toNat) (hcapLe0 : pcap0.toNat ≤ 0x01000000)
    (hrawGe0 : 8 * pcap0.toNat ≤ pRawCap0) (hrawLt0 : pRawCap0 < 2 ^ 64)
    (htot0 : 8 * (pBelow.length + pend0.length) + pTail0.length = pRawCap0)
    (hreal0 : ∀ e ∈ pend0, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
      lkLevelSize e.1 ≤ lkLevelSize orig)
    (hnb0 : ∀ e ∈ pend0, LkLevelNatsBound e.1)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
      (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
      bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m0)
    (hOom : ∀ pcap' pPtr' ptop' pRawCap' pWords' pTail' m', Alloc3Fresh ext fPtr aPtr pPtr' →
      pWords'.length = ptop'.toNat → ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat →
      pcap'.toNat ≤ 0x01000000 → 8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * pWords'.length + pTail'.length = pRawCap' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 pWords' ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', cur0, hasRes0, 1#32, 0#32, ()) m')
    (hEmpty : pend0 = [] → ∀ m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr0 pRawCap0) ⋆
        bytes pPtr0 (bytes64 (pBelow ++ pend0.map Prod.snd) ++ pTail0) ⋆ F) m' →
      Jout (pcap0, pPtr0, ptop0, cur0, hasRes0, 0#32, 0#32, ()) m')
    (hFound : ∀ pcap' pPtr' ptop' item itemLvl pRawCap' pend' pTail' m',
      Alloc3Fresh ext fPtr aPtr pPtr' → pBelow.length + pend'.length = ptop'.toNat →
      ptop'.toNat ≤ pcap'.toNat → 0 < pcap'.toNat → pcap'.toNat ≤ 0x01000000 →
      8 * pcap'.toNat ≤ pRawCap' → pRawCap' < 2 ^ 64 →
      8 * (pBelow.length + pend'.length) + pTail'.length = pRawCap' →
      LiveLevelIn H item itemLvl → LkProtected H0 H T0 item →
      lkLevelSize itemLvl ≤ lkLevelSize orig → LkLevelNatsBound itemLvl →
      (∀ e ∈ pend', LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) →
      (∀ e ∈ pend', LkLevelNatsBound e.1) →
      lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itemLvl) ++ lkNormPendFlat pend') =
        lkReduceMax (lkNormPendFlat pend0) →
      (1 + lkNormWork itemLvl) + lkNormPendWork pend' + 1 ≤ lkNormPendWork pend0 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty (allocMap3 ext fPtr fCap aPtr aCap pPtr' pRawCap') ⋆
        bytes pPtr' (bytes64 (pBelow ++ pend'.map Prod.snd) ++ pTail') ⋆ F) m' →
      Jout (pcap', pPtr', ptop', item, 0#32, 0#32, 1#32, ()) m') :
    wp Γ Q X (UnivAlgLevelWpNormSub.eNormPendDrainAscTz rt pbase pcap0 pPtr0 ptop0 cur0 hasRes0
      0#32 Jout) m0 := by
  have hcs := lkTempStateLe_objWf_csSz hs
  refine wp_while_record (ts := [i64, i64, i64, i64, i32, i32])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 32 × BitVec 32 ×
      Nat × List (LkLevel × BitVec 64) × List UInt8 × LkLevel)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
    (fun st => (if st.2.2.2.2.2.1 = 0#32 then 1 else 0) + lkNormPendWork st.2.2.2.2.2.2.2.1)
    (fun st => let (pcap, pPtr, ptop, cur, hr, fn, pRawCap, pend, pTail, itLvl) := st
      Alloc3Fresh ext fPtr aPtr pPtr ∧ pBelow.length + pend.length = ptop.toNat ∧
      ptop.toNat ≤ pcap.toNat ∧ 0 < pcap.toNat ∧ pcap.toNat ≤ 0x01000000 ∧
      8 * pcap.toNat ≤ pRawCap ∧ pRawCap < 2 ^ 64 ∧
      8 * (pBelow.length + pend.length) + pTail.length = pRawCap ∧
      (∀ e ∈ pend, LiveLevelIn H e.2 e.1 ∧ LkProtected H0 H T0 e.2 ∧
        lkLevelSize e.1 ≤ lkLevelSize orig) ∧
      (∀ e ∈ pend, LkLevelNatsBound e.1) ∧
      (fn = 0#32 → cur = cur0 ∧ hr = hasRes0 ∧
        (pend = [] → pend0 = [] ∧ pcap = pcap0 ∧ pPtr = pPtr0 ∧ ptop = ptop0 ∧
          pRawCap = pRawCap0 ∧ pTail = pTail0) ∧
        lkReduceMax (lkNormPendFlat pend) = lkReduceMax (lkNormPendFlat pend0) ∧
        lkNormPendWork pend ≤ lkNormPendWork pend0) ∧
      (fn ≠ 0#32 → fn = 1#32 ∧ hr = 0#32 ∧ LiveLevelIn H cur itLvl ∧ LkProtected H0 H T0 cur ∧
        lkLevelSize itLvl ≤ lkLevelSize orig ∧ LkLevelNatsBound itLvl ∧
        lkReduceMax (lkFlattenMax (lkLevelNormalizeLex itLvl) ++ lkNormPendFlat pend) =
          lkReduceMax (lkNormPendFlat pend0) ∧
        (1 + lkNormWork itLvl) + lkNormPendWork pend + 1 ≤ lkNormPendWork pend0))
    (fun st => LkTwoZoneExtInv rt H LkPersistMap.empty
        (allocMap3 ext fPtr fCap aPtr aCap st.2.1 st.2.2.2.2.2.2.1) ⋆
      bytes st.2.1 (bytes64 (pBelow ++ st.2.2.2.2.2.2.2.1.map Prod.snd) ++
        st.2.2.2.2.2.2.2.2.1) ⋆ F) emp
    (fun _ hL => hL (pcap0, pPtr0, ptop0, cur0, hasRes0, 0#32, pRawCap0, pend0, pTail0, .zero) m0
      ⟨hfresh0, hptop0, htopLe0, hcapPos0, hcapLe0, hrawGe0, hrawLt0, htot0, hreal0, hnb0,
        fun _ => ⟨rfl, rfl, fun h => ⟨h, rfl, rfl, rfl, rfl, rfl⟩, rfl, Nat.le_refl _⟩,
        fun h => absurd rfl h⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨pcap, pPtr, ptop, cur, hr, fn, pRawCap, pend, pTail, itLvl⟩ m1
      ⟨hfresh, hptop, htopLe, hcapPos, hcapLe, hrawGe, hrawLt, htot, hreal, hnb, hfn0, hfn1⟩
      hm1 ih => ?_
  rw [sep_emp] at hm1
  dsimp only at hfresh hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hreal hnb hfn0 hfn1 hm1
  dsimp only [Blocks.get] at ⊢
  by_cases hfnZ : fn = 0#32
  · subst hfnZ; rcases hfn0 rfl with ⟨rfl, rfl, hnil0, hred, hwk⟩
    cases pend with
    | nil =>
      rcases hnil0 rfl with ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩; clear ih; fsimp [wpNS]
      exact jnz_f (bv64_ult_f (by simp at hptop; omega)) (hEmpty rfl m1 hm1)
    | cons pe pes =>
      obtain ⟨pInit, ⟨lvl, item⟩, hpEq⟩ := list_exists_snoc (xs := pe :: pes) (by simp)
      rw [hpEq] at hptop htot hreal hnb hred hwk hm1
      have hgt : pbase.toNat < ptop.toNat := by simp at hptop; omega
      have hpm1 := bv64_sub1 (a := ptop) (by omega)
      have hpopLen : (pBelow ++ pInit.map Prod.snd).length + 1 = ptop.toNat := by
        simp at hptop ⊢; omega
      have hpopEq : pBelow ++ (pInit ++ [(lvl, item)]).map Prod.snd =
          (pBelow ++ pInit.map Prod.snd) ++ [item] := by simp [List.append_assoc]
      have hm1' : (bytes pPtr (bytes64 ((pBelow ++ pInit.map Prod.snd) ++ [item]) ++ pTail) ⋆
          (LkTwoZoneExtInv rt H LkPersistMap.empty
            (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆ F)) m1 := by
        rw [← hpopEq]; fperm hm1
      fsimp [wpNS]; refine jnz_t (bv64_ult_t hgt) (jnz_p rfl (jnz_p rfl <| lkU64PopLoad hpopLen
        (by simp [List.length_append, List.length_map] at htot ⊢; omega) hm1' fun hm1p => ?_))
      let pTail1 := Int.toBytes 8 item.toInt ++ pTail
      have htail1Len : 8 * (pBelow.length + pInit.length) + pTail1.length = pRawCap := by
        simp only [pTail1, List.length_append, Int.toBytes_length]
        simp only [List.length_append, List.length_singleton] at htot; omega
      have hm1p' : (LkTwoZoneExtInv rt H LkPersistMap.empty
            (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
          bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m1 := by fperm hm1p
      have hitem := hreal (lvl, item) (by simp)
      have hitemNb : LkLevelNatsBound lvl := hnb (lvl, item) (by simp)
      refine wp_fwd_join fun Jnext hJnext => ?_
      have hfoundStep : ∀ (hl : lkLevelSize lvl ≤ lkLevelSize orig),
          Jnext (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, 0#32, 1#32, ()) m1 := fun hl =>
        hJnext _ m1 <| ih (pcap, pPtr, ptop - (1 : BitVec 64), item, 0#32, 1#32, pRawCap,
          pInit, pTail1, lvl) m1
          (by dsimp only; rw [hpEq]
              simp only [ite_true, show (1#32 : BitVec 32) ≠ 0#32 by decide, ite_false,
                lkNormPendWork_append, lkNormPendWork]; omega)
          ⟨hfresh, by simp at hptop; omega, by omega, hcapPos, hcapLe, hrawGe, hrawLt, htail1Len,
            fun e he => hreal e (List.mem_append_left _ he),
            fun e he => hnb e (List.mem_append_left _ he), fun h => absurd h (by decide),
            fun _ => ⟨rfl, rfl, hitem.1, hitem.2.1, hl, hitemNb,
              by rw [← lkNormPendFlat_snoc]; exact hred,
              by rw [lkNormPendWork_append] at hwk; simp [lkNormPendWork] at hwk; omega⟩⟩
          (by rw [sep_emp]; exact hm1p')
      cases hlv : lvl with
      | zero => fsimp [wpNS]; exact jnz_np ((isTaggedScalar_iff_and1_ne item).mp
          ((liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mpr rfl)) (hfoundStep (hlv ▸ hitem.2.2))
      | succ _ | imax _ _ | param _ | mvar _ =>
        have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
          have := (liveLevelIn_zero_iff_tz (hlv ▸ hitem.1)).2.mp h; cases this
        fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
          wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') (hlv ▸ hitem.1) ?_
        fsimp [wpNS]; dsimp only [lkLevelTag]
        exact jnz_np (by decide) (hfoundStep (hlv ▸ hitem.2.2))
      | max l1 l2 =>
        subst hlv; have hns : isTaggedScalar item = false := Bool.eq_false_iff.mpr fun h => by
          have := (liveLevelIn_zero_iff_tz hitem.1).2.mp h; cases this
        have hOom1 : ∀ m', (LkTwoZoneExtInv rt H LkPersistMap.empty
              (allocMap3 ext fPtr fCap aPtr aCap pPtr pRawCap) ⋆
            bytes pPtr (bytes64 (pBelow ++ pInit.map Prod.snd) ++ pTail1) ⋆ F) m' →
            Jout (pcap, pPtr, ptop - (1 : BitVec 64), cur, hr, 1#32, 0#32, ()) m' := fun m' hm' =>
          hOom pcap pPtr (ptop - (1 : BitVec 64)) pRawCap (pBelow ++ pInit.map Prod.snd) pTail1 m'
            hfresh (by simp at hptop ⊢; omega) (by omega) hcapPos hcapLe hrawGe hrawLt
            (by simp [List.length_append, List.length_map]; exact htail1Len) hm'
        fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq item).mp hns) <|
          wpCall hTag <| lkTwoZoneExt_level_tag hcs (sep_h3 hm1p') hitem.1 ?_
        fsimp [wpNS]; refine jnz_p rfl <| wp_fwd_join fun Jg hJg =>
          lkTwoZoneExt_growU64Plus2_wp hRealloc hfresh (by simp at hptop ⊢; omega) hcapPos hcapLe
            (by omega) hrawGe hrawLt
            (by simp [List.length_append, List.length_map]; exact htail1Len)
            hm1p' (hOom1 m1 hm1p') hOom1
            fun pcap' pPtr' pRawCap' pTail' m2 hfresh' hle2 hcapPos' hcapLe' hrawGe' hrawLt' htot'
              h16 hm2 => hJg _ m2 <| lkNormPendPushMax_le_wp hGet hs hitem
                (by simp at hptop ⊢; omega) (by omega) h16 hrawLt' htot' hreal hred hm2
                fun s1 s0 m4 hpt2 htot4 hreal4 hred4 hmeas hm4' => hJnext _ m4 <| ih (pcap', pPtr',
                  ((ptop - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), cur, hr, 0#32,
                  pRawCap', pInit ++ [(l2, s1), (l1, s0)], pTail'.drop 16, .zero) m4
                  (by dsimp only; rw [hpEq]; omega)
                  ⟨hfresh', by simp at hptop ⊢; omega, by omega, hcapPos', hcapLe', hrawGe',
                    hrawLt', htot4, hreal4, fun e he => by
                      rcases List.mem_append.mp he with h1 | h2
                      · exact hnb e (List.mem_append_left _ h1)
                      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                        rcases h2 with rfl | rfl
                        · exact hitemNb.2
                        · exact hitemNb.1,
                    fun _ => ⟨rfl, rfl, fun h => by simp at h, hred4,
                    by omega⟩, fun h => absurd rfl h⟩ (by rw [sep_emp]; exact hm4')
  · rcases hfn1 hfnZ with ⟨rfl, rfl, hitReal, hitProt, hitSz, hitNb, hred, hwk⟩; clear ih
    fsimp [wpNS]
    by_cases hgt : pbase.toNat < ptop.toNat
    · exact jnz_t (bv64_ult_t hgt) (jnz_np (by decide) (hFound pcap pPtr ptop cur itLvl pRawCap
        pend pTail m1 hfresh hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hitReal hitProt hitSz
        hitNb hreal hnb hred hwk hm1))
    · exact jnz_f (bv64_ult_f hgt) (hFound pcap pPtr ptop cur itLvl pRawCap pend pTail m1 hfresh
        hptop htopLe hcapPos hcapLe hrawGe hrawLt htot hitReal hitProt hitSz hitNb hreal hnb hred
        hwk hm1)

abbrev eNormFstkLoopTz (rt acap0 aPtr0 atop0 fsPtr0 : BitVec 64) (oom0 : BitVec 32)
    (Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64, i64, i64, i64, i64, i64]]) (fun Jf => Blocks.cons (fun p =>
    let jExit := Expr.jump Jafter (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.var oom0,
      Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var p.2.2.2.2.2.1, ())
    nCmp64 CmpOp.ugt (Arg.var p.2.2.2.2.2.1) (Arg.imm 0) fun cgt =>
    Expr.jnz (Arg.var cgt) (nCmp32 CmpOp.eq (Arg.var oom0) (Arg.imm 0) fun coom =>
      Expr.jnz (Arg.var coom)
        (nBin64 (OpCode.sub i64) (Arg.var p.2.2.2.2.2.1) (Arg.imm 1) fun fm1 =>
          let jOom := Expr.jump Jafter (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1, Arg.imm 1,
            Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var fm1, ())
          nLdIdx8 (Arg.var p.2.2.2.2.1) (Arg.var fm1) fun it =>
          Expr.group (sig := [[i64, i64, i64, i32, i64, i64, i64]]) (fun _ =>
            Blocks.cons (fun q => Expr.jump Jf.1 (Arg.var q.1, Arg.var q.2.1, Arg.var q.2.2.1,
              Arg.var q.2.2.2.2.1, Arg.var q.2.2.2.2.2.1, Arg.var q.2.2.2.2.2.2.1, ()))
              Blocks.nil) fun Jnext =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ =>
            Expr.group (sig := [[i64, i64, i32]]) (fun _ => Blocks.cons (fun pa =>
              nStIdx8 (Arg.var pa.2.1) (Arg.var p.2.2.1) (Arg.var it)
                (nBin64 (OpCode.add i64) (Arg.var p.2.2.1) (Arg.imm 1) fun at1 =>
                  Expr.jump Jnext.1 (Arg.var pa.1, Arg.var pa.2.1, Arg.var at1, Arg.var pa.2.2.1,
                    Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, Arg.var fm1, ()))) Blocks.nil)
              fun Ja =>
            let decOomA := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
              (Arg.var rt, Arg.var it, ()) fun _ => jOom
            nCmp64 CmpOp.eq (Arg.var p.2.2.1) (Arg.var p.1) fun ceq =>
            Expr.jnz (Arg.var ceq)
              (nBin64 (OpCode.shl i64) (Arg.var p.1) (Arg.imm 1) fun nac =>
                Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomA) Blocks.nil)
                  fun Jao => eGrowBody rt p.1 p.2.1 nac (OpCode.shl i64) 3 (Expr.jump Jao.1 ())
                    decOomA
                    (fun nc np => Expr.jump Ja.1 (Arg.var nc, Arg.var np, Arg.var oom0, ())))
              (Expr.jump Ja.1 (Arg.var p.1, Arg.var p.2.1, Arg.var oom0, ()))) Blocks.nil)
            fun JpushArg =>
          nBin64 (OpCode.and i64) (Arg.var it) (Arg.imm 1) fun b1 =>
          nCmp64 CmpOp.eq (Arg.var b1) (Arg.imm 0) fun cns =>
          Expr.jnz (Arg.var cns)
            (Expr.call (as := [i64]) (bs := [i32]) "lk_obj_tag" (Arg.var it, ()) fun tg =>
              nCmp32 CmpOp.eq (Arg.var tg.1) (Arg.imm 2) fun cmx =>
              Expr.jnz (Arg.var cmx)
                (Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                  (Arg.var it, Arg.imm 0, ()) fun c0 =>
                  Expr.call (as := [i64, i32]) (bs := [i64]) "lk_ctor_get"
                    (Arg.var it, Arg.imm 1, ()) fun c1 =>
                  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var c0.1, ()) fun _ =>
                  Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var c1.1, ()) fun _ =>
                  Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                    (Arg.var rt, Arg.var it, ()) fun _ =>
                  let decOomF := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                    (Arg.var rt, Arg.var c0.1, ()) fun _ =>
                    Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                      (Arg.var rt, Arg.var c1.1, ()) fun _ => jOom
                  Expr.group (sig := [[i32, i64, i64]]) (fun _ => Blocks.cons (fun pf =>
                    nStIdx8 (Arg.var pf.2.2.1) (Arg.var fm1) (Arg.var c1.1)
                      (nBin64 (OpCode.add i64) (Arg.var fm1) (Arg.imm 1) fun f1 =>
                        nStIdx8 (Arg.var pf.2.2.1) (Arg.var f1) (Arg.var c0.1)
                          (nBin64 (OpCode.add i64) (Arg.var f1) (Arg.imm 1) fun f2 =>
                            Expr.jump Jnext.1 (Arg.var p.1, Arg.var p.2.1, Arg.var p.2.2.1,
                              Arg.var pf.1, Arg.var pf.2.1, Arg.var pf.2.2.1,
                              Arg.var f2, ())))) Blocks.nil) fun Jfs =>
                  nBin64 (OpCode.add i64) (Arg.var fm1) (Arg.imm 2) fun need =>
                  nCmp64 CmpOp.ugt (Arg.var need) (Arg.var p.2.2.2.1) fun cgtf =>
                  Expr.jnz (Arg.var cgtf)
                    (nBin64 (OpCode.shl i64) (Arg.var p.2.2.2.1) (Arg.imm 1) fun sh =>
                      nBin64 (OpCode.add i64) (Arg.var sh) (Arg.imm 2) fun nfc =>
                      Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomF) Blocks.nil)
                        fun Jfo => eGrowBody rt p.2.2.2.1 p.2.2.2.2.1 nfc (OpCode.shl i64) 3
                          (Expr.jump Jfo.1 ()) decOomF
                          (fun nc np => Expr.jump Jfs.1
                            (Arg.var oom0, Arg.var nc, Arg.var np, ())))
                    (Expr.jump Jfs.1 (Arg.var oom0, Arg.var p.2.2.2.1, Arg.var p.2.2.2.2.1, ())))
                (Expr.jump JpushArg.1 ()))
            (Expr.jump JpushArg.1 ())) jExit) jExit)
    Blocks.nil) fun Jf => Expr.jump Jf.1 (Arg.var acap0, Arg.var aPtr0, Arg.var atop0, Arg.imm 8,
      Arg.var fsPtr0, Arg.imm 1, ())

private theorem lkNormFstk_growArg_tz {Γ : Env} {rt acap aPtr atop fcap fsPtr fm1 it fPtr pPtr :
    BitVec 64} {H0 H1 H Hc : LkHeapMap} {R0 T0 Tbase : BitVec 64 → Nat} {ext : AllocMap}
    {fCap pCap aRawCap fsRawCap : Nat} {aBelow : List (BitVec 64)}
    {topArgs fsInit : List (LkLevel × BitVec 64)} {aTail fsTail1 : List UInt8}
    {F : Mem 64 → Prop} {m1 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]} {Ja : Cont [i64, i64, i32]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec)
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hleHc : LkHeapLeOn (LkProtected H0 H Tbase) H Hc)
    (hle1c : LkHeapLeOn (LkProtected H0 H1 T0) H1 Hc)
    (hT0Le : ∀ q, T0 q ≤ Tbase q)
    (hSubH : ∀ p, LkProtected H0 H Tbase p → LkProtected H0 Hc Tbase p)
    (hscSplit : LkTempStateLe H0 R0 Hc (rcAdd1
      (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList (fsInit.map Prod.snd)))) it))
    (hExtFr4 : LkExtFramed
      (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap)
      (bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F))
    (hfresh : Alloc3Fresh ext fPtr aPtr pPtr) (_hfsNe : fsPtr ≠ 0#64)
    (hfsNone : allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr = none)
    (hatop : aBelow.length + topArgs.length = atop.toNat) (haLe : atop.toNat ≤ acap.toNat)
    (haPos : 0 < acap.toNat) (haCap : acap.toNat ≤ 0x01000000)
    (haRawGe : 8 * acap.toNat ≤ aRawCap) (haRawLt : aRawCap < 2 ^ 64)
    (haTot : 8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap)
    (hargs : ∀ e ∈ topArgs, LiveLevelIn Hc e.2 e.1)
    (hm1p' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
        (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
      bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
      bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m1)
    (hPushA : ∀ acap' aPtr' aRawCap' aTail' m2, Alloc3Fresh ext fPtr aPtr' pPtr →
      allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr = none →
      atop.toNat + 1 ≤ acap'.toNat → 0 < acap'.toNat → acap'.toNat ≤ 0x01000000 →
      8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
      8 * (aBelow.length + topArgs.length) + aTail'.length = aRawCap' → 8 ≤ aTail'.length →
      (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr' (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail') ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
      Ja (acap', aPtr', 0#32, ()) m2)
    (hOomAfter : ∀ H2 m3, LkHeapLeOn (LkProtected H0 H Tbase) H H2 →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H2 →
      LkTempStateLe H0 R0 H2
        (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList (fsInit.map Prod.snd)))) →
      (∀ e ∈ topArgs, LiveLevelIn H2 e.2 e.1) →
      (LkTwoZoneExtInv rt H2 LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m3 →
      Jafter (acap, aPtr, atop, 1#32, fcap, fsPtr, fm1, ()) m3) :
    let jOom := Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
      Arg.var fcap, Arg.var fsPtr, Arg.var fm1, ())
    let decOomA := Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
      (Arg.var rt, Arg.var it, ()) fun _ => jOom
    wp Γ Q X (nCmp64 CmpOp.eq (Arg.var atop) (Arg.var acap) fun ceq =>
      Expr.jnz (Arg.var ceq)
        (nBin64 (OpCode.shl i64) (Arg.var acap) (Arg.imm 1) fun nac =>
          Expr.group (sig := [[]]) (fun _ => Blocks.cons (fun _ => decOomA) Blocks.nil)
            fun Jao => eGrowBody rt acap aPtr nac (OpCode.shl i64) 3 (Expr.jump Jao.1 ())
              decOomA (fun nc np => Expr.jump Ja (Arg.var nc, Arg.var np, Arg.var 0#32, ())))
        (Expr.jump Ja (Arg.var acap, Arg.var aPtr, Arg.var 0#32, ()))) m1 := by
  have hTbaseIn : ∀ (ts fs : List (BitVec 64)) q,
      Tbase q ≤ rcAdd Tbase (rcAdd (rcList ts) (rcList fs)) q := fun _ _ q => rcAdd_le_left _ _ q
  by_cases heqA : atop = acap
  · have hnac := bv64_shl1 haCap
    have hOomA : ∀ m2, (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
          bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
          bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
        wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var it,
          ()) fun _ => Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
          Arg.var fcap, Arg.var fsPtr, Arg.var fm1, ())) m2 :=
      fun m2 hm2 => wpCall hDec <| lkTempStateLe_dec hscSplit hExtFr4 (sep_h4 hm2)
        fun _ H2 m3 hs2 hlec2 hm3 =>
        hOomAfter H2 m3
          (LkHeapLeOn.trans hleHc (LkHeapLeOn.anti
            (fun p hp => lkProtected_mono_T (hTbaseIn _ _) (hSubH p hp)) hlec2))
          (lkHeapLeOn_protectedLe_trans_sub hs1
            (fun q => Nat.le_trans (hT0Le q) (hTbaseIn _ _ q)) hle1c hlec2)
          hs2
          (fun e he => liveLevelIn_mono_on hlec2
            (fun a b ha he' => ha.elim (fun h0 => Or.inl
              ((lkTempStateLe_rev_H0 hscSplit).2 a b h0 he'))
              (fun hR => Or.inr (TwoZoneReach.step hR he')))
            (lkProtected_of_T (Nat.lt_of_lt_of_le
              (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
              (Nat.le_trans (rcAdd_le_left _ _ _) (rcAdd_le_right _ _ _)))) (hargs e he))
          (sep_uh4 hm3)
    fsimp [wpNS]; refine jnz_p heqA <| wp_fwd_join fun Jao hJao => ?_; fsimp [wpNS]
    refine jnz_f (bv64_ule_f (a := acap <<< (1 : Nat)) (b := acap) (by omega)) ?_
    by_cases hbig : 0x01000000 < 2 * acap.toNat
    · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hJao () m1 (hOomA m1 hm1p'))
    · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
        lkTwoZoneExt_grow_realloc_wp (stride := 8) (ws := aBelow ++ topArgs.map Prod.snd)
          (nc := acap <<< (1 : Nat)) (sz := BitVec.ofNat 64 (8 * (acap <<< (1 : Nat)).toNat))
          (rawCap := aRawCap) (onOk := fun nc np => Expr.jump Ja (Arg.var nc, Arg.var np,
            Arg.var 0#32, ())) hRealloc hfresh.2.1 (by omega)
          (allocMap4_lookup_a hfresh hfsNone) (by simp; omega) (by simp [haTot])
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
          (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
          (by fperm hm1p' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
                fsPtr fsRawCap) ⋆
            bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            (bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F)) m1)
          (fun m2 hm2 => hOomA m2 (by fperm hm2))
          fun np newCap tail' m2 hnp0 hnone' hle' hlt' htot' hm2 => by
            obtain ⟨hfr', hfsN', heq4⟩ := allocMap4_realloc_a (newCap := newCap) hfresh hfsNone
              hnp0 hnone'
            rw [heq4] at hm2; rw [wp_jump]; dsimp only [vals, Arg.val]
            exact hPushA _ np newCap tail' m2 hfr' hfsN' (by omega) (by omega) (by omega) hle'
              hlt' (by simp at htot'; exact htot') (by simp at htot'; omega) (by fperm hm2)
  · have hltA : atop.toNat < acap.toNat :=
      Nat.lt_of_le_of_ne haLe (fun h => heqA (BitVec.eq_of_toNat_eq h))
    fsimp [wpNS]; exact jnz_np heqA (hPushA acap aPtr aRawCap aTail m1 hfresh hfsNone (by omega)
      haPos haCap haRawGe haRawLt haTot (by omega) hm1p')

theorem lkNormFstkLoop_le_wp {Γ : Env} {rt acap0 aPtr0 atop0 fsPtr0 resPtr fPtr pPtr : BitVec 64}
    {H0 H1 H : LkHeapMap} {R0 T0 Tbase : BitVec 64 → Nat} {ext : AllocMap}
    {fCap pCap aRawCap0 fsRawCap0 : Nat} {resOrig : LkLevel} {aBelow : List (BitVec 64)}
    {topArgs0 : List (LkLevel × BitVec 64)} {aTail0 fsTail0 : List UInt8}
    {F : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jafter : Cont [i64, i64, i64, i32, i64, i64, i64]}
    (hRealloc : Γ.Has "c0_mheap_realloc" c0MheapReallocSpec) (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hDec : Γ.Has "lk_dec" lkDecExtCoreSpec) (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hs1 : LkTempStateLe H0 R0 H1 T0) (hle1 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H)
    (hT0Le : ∀ q, T0 q ≤ Tbase q)
    (hsCur : LkTempStateLe H0 R0 H (rcAdd Tbase (rcAdd (rcList (topArgs0.map Prod.snd))
      (rcList [resPtr]))))
    (hExtFrBase : ∀ aP aC fsP fsC bsA bsFs, 0 < bsA.length → 0 < bsFs.length →
      LkExtFramed (AllocMap.insert (allocMap3 ext fPtr fCap aP aC pPtr pCap) fsP fsC)
        (bytes aP bsA ⋆ bytes fsP bsFs ⋆ F))
    (hfresh0 : Alloc3Fresh ext fPtr aPtr0 pPtr) (hfs0 : fsPtr0 ≠ 0#64)
    (hfsNone0 : allocMap3 ext fPtr fCap aPtr0 aRawCap0 pPtr pCap fsPtr0 = none)
    (hatop0 : aBelow.length + topArgs0.length = atop0.toNat) (haLe0 : atop0.toNat ≤ acap0.toNat)
    (haPos0 : 0 < acap0.toNat) (haCap0 : acap0.toNat ≤ 0x01000000)
    (haRawGe0 : 8 * acap0.toNat ≤ aRawCap0) (haRawLt0 : aRawCap0 < 2 ^ 64)
    (haTot0 : 8 * (aBelow.length + topArgs0.length) + aTail0.length = aRawCap0)
    (hfsRawGe0 : 64 ≤ fsRawCap0) (hfsRawLt0 : fsRawCap0 < 2 ^ 64)
    (hfsTot0 : 8 + fsTail0.length = fsRawCap0)
    (hresReal : LiveLevelIn H resPtr (lkLevelNormalizeLex resOrig))
    (hargs0 : ∀ e ∈ topArgs0, LiveLevelIn H e.2 e.1)
    (hm0 : (LkTwoZoneExtInv rt H LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr0 aRawCap0 pPtr pCap) fsPtr0 fsRawCap0) ⋆
        bytes aPtr0 (bytes64 (aBelow ++ topArgs0.map Prod.snd) ++ aTail0) ⋆
        bytes fsPtr0 (bytes64 [resPtr] ++ fsTail0) ⋆ F) m0)
    (hAfter : ∀ acap' aPtr' atop' oom' fcap' fsPtr' fslen' H' aRawCap' fsRawCap'
      aWords' aTail' fsWords' fsTail' (topArgs' : List (LkLevel × BitVec 64)) m',
      LkHeapLeOn (LkProtected H0 H Tbase) H H' →
      LkHeapLeOn (LkProtected H0 H1 T0) H1 H' →
      LkTempStateLe H0 R0 H' (rcAdd Tbase (rcAdd (rcList (topArgs'.map Prod.snd))
        (rcList fsWords'))) →
      Alloc3Fresh ext fPtr aPtr' pPtr → fsPtr' ≠ 0#64 →
      allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr' = none →
      aWords'.length = atop'.toNat → atop'.toNat ≤ acap'.toNat → 0 < acap'.toNat →
      acap'.toNat ≤ 0x01000000 → 8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
      8 * aWords'.length + aTail'.length = aRawCap' → fsWords'.length = fslen'.toNat →
      fslen'.toNat ≤ fcap'.toNat → 0 < fcap'.toNat → fcap'.toNat ≤ 0x01000000 →
      8 * fcap'.toNat ≤ fsRawCap' → fsRawCap' < 2 ^ 64 →
      8 * fsWords'.length + fsTail'.length = fsRawCap' →
      aWords' = aBelow ++ topArgs'.map Prod.snd → (∀ e ∈ topArgs', LiveLevelIn H' e.2 e.1) →
      (oom' = 0#32 → fslen' = 0#64 ∧ fsWords' = [] ∧ aBelow.length + topArgs'.length = atop'.toNat ∧
        topArgs'.map Prod.fst =
          topArgs0.map Prod.fst ++ lkFlattenMax (lkLevelNormalizeLex resOrig)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap) fsPtr' fsRawCap') ⋆
        bytes aPtr' (bytes64 aWords' ++ aTail') ⋆
        bytes fsPtr' (bytes64 fsWords' ++ fsTail') ⋆ F) m' →
      Jafter (acap', aPtr', atop', oom', fcap', fsPtr', fslen', ()) m') :
    wp Γ Q X (eNormFstkLoopTz rt acap0 aPtr0 atop0 fsPtr0 0#32 Jafter) m0 := by
  have hTbaseIn : ∀ (ts fs : List (BitVec 64)) q,
      Tbase q ≤ rcAdd Tbase (rcAdd (rcList ts) (rcList fs)) q := fun _ _ q => rcAdd_le_left _ _ q
  refine wp_while_record (ts := [i64, i64, i64, i64, i64, i64])
    (α := BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × LkHeapMap ×
      Nat × Nat × List (LkLevel × BitVec 64) × List UInt8 × List (LkLevel × BitVec 64) × List UInt8)
    (fun st => (st.1, st.2.1, st.2.2.1, st.2.2.2.1, st.2.2.2.2.1, st.2.2.2.2.2.1, ()))
    (fun st => lkFstkSizeSum st.2.2.2.2.2.2.2.2.2.2.2.1)
    (fun st => let (acap, aPtr, atop, fcap, fsPtr, fslen, Hc, aRawCap, fsRawCap,
        topArgs, aTail, fstk, fsTail) := st
      LkHeapLeOn (LkProtected H0 H Tbase) H Hc ∧
      LkHeapLeOn (LkProtected H0 H1 T0) H1 Hc ∧
      LkTempStateLe H0 R0 Hc
        (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList (fstk.map Prod.snd)))) ∧
      Alloc3Fresh ext fPtr aPtr pPtr ∧ fsPtr ≠ 0#64 ∧
      allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr = none ∧
      aBelow.length + topArgs.length = atop.toNat ∧ atop.toNat ≤ acap.toNat ∧ 0 < acap.toNat ∧
      acap.toNat ≤ 0x01000000 ∧ 8 * acap.toNat ≤ aRawCap ∧ aRawCap < 2 ^ 64 ∧
      8 * (aBelow.length + topArgs.length) + aTail.length = aRawCap ∧
      fstk.length = fslen.toNat ∧ fslen.toNat ≤ fcap.toNat ∧ 0 < fcap.toNat ∧
      fcap.toNat ≤ 0x01000000 ∧ 8 * fcap.toNat ≤ fsRawCap ∧ fsRawCap < 2 ^ 64 ∧
      8 * fstk.length + fsTail.length = fsRawCap ∧
      (∀ e ∈ topArgs, LiveLevelIn Hc e.2 e.1) ∧ (∀ e ∈ fstk, LiveLevelIn Hc e.2 e.1) ∧
      topArgs.map Prod.fst ++ lkFstkFlat fstk =
        topArgs0.map Prod.fst ++ lkFlattenMax (lkLevelNormalizeLex resOrig))
    (fun st =>
      let (_, aPtr, _, _, fsPtr, _, Hc, aRawCap, fsRawCap, topArgs, aTail, fstk, fsTail) := st
      LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fstk.map Prod.snd) ++ fsTail) ⋆ F) emp
    (fun _ hL => hL (acap0, aPtr0, atop0, 8#64, fsPtr0, 1#64, H, aRawCap0, fsRawCap0, topArgs0,
        aTail0, [(lkLevelNormalizeLex resOrig, resPtr)], fsTail0) m0
      ⟨LkHeapLeOn.refl _ H, hle1, hsCur, hfresh0, hfs0, hfsNone0, hatop0, haLe0, haPos0, haCap0,
        haRawGe0, haRawLt0, haTot0, rfl, by decide, by decide, by decide, hfsRawGe0, hfsRawLt0,
        by simpa using hfsTot0, hargs0, fun e he => by simp at he; subst he; exact hresReal,
        by simp [lkFstkFlat]⟩ (by rw [sep_emp]; exact hm0))
    fun _ ⟨acap, aPtr, atop, fcap, fsPtr, fslen, Hc, aRawCap, fsRawCap, topArgs, aTail, fstk,
      fsTail⟩ m1 ⟨hleHc, hle1c, hsc, hfresh, hfsNe, hfsNone, hatop, haLe, haPos, haCap, haRawGe,
      haRawLt, haTot, hfslen, hfsLe, hfsPos, hfsCap, hfsRawGe, hfsRawLt, hfsTot, hargs, hfsReal,
      hflatInv⟩ hm1 ih => ?_
  rw [sep_emp] at hm1; dsimp only at hm1; dsimp only [Blocks.get] at ⊢
  cases fstk with
  | nil =>
    have hf0 : fslen = 0#64 := BitVec.eq_of_toNat_eq (by simp at hfslen ⊢; exact hfslen.symm)
    subst hf0; clear ih; fsimp [wpNS]
    refine jnz_f (bv64_ult_f (by decide)) (hAfter acap aPtr atop 0#32 fcap fsPtr 0#64 Hc aRawCap
      fsRawCap (aBelow ++ topArgs.map Prod.snd) aTail [] fsTail topArgs m1 hleHc hle1c hsc hfresh
      hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt (by simp; exact haTot) rfl
      hfsLe hfsPos hfsCap hfsRawGe hfsRawLt hfsTot rfl hargs
      (fun _ => ⟨rfl, rfl, hatop, by simpa [lkFstkFlat] using hflatInv⟩) hm1)
  | cons fe fes =>
    obtain ⟨fsInit, ⟨lvl, it⟩, hfsEq⟩ := list_exists_snoc (xs := fe :: fes) (by simp)
    rw [hfsEq] at hsc hfslen hfsTot hfsReal hflatInv hm1
    have hfsPos' : 0 < fslen.toNat := by simp at hfslen; omega
    have hfm1 := bv64_sub1 hfsPos'
    have hpopLen : (fsInit.map Prod.snd).length + 1 = fslen.toNat := by simp at hfslen ⊢; omega
    have hm1' : (bytes fsPtr (bytes64 (fsInit.map Prod.snd ++ [it]) ++ fsTail) ⋆
        (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
          bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F)) m1 := by
      rw [List.map_append] at hm1; fperm hm1
    fsimp [wpNS]; refine jnz_t (bv64_ult_t (by change 0 < fslen.toNat; exact hfsPos'))
      (jnz_p rfl ?_)
    refine lkU64PopLoad hpopLen (by simp [List.length_map] at hfsTot ⊢; omega) hm1' fun hm1p => ?_
    let fsTail1 := Int.toBytes 8 it.toInt ++ fsTail
    have hfsTail1Len : 8 * fsInit.length + fsTail1.length = fsRawCap := by
      simp only [fsTail1, List.length_append, Int.toBytes_length]
      simp only [List.length_append, List.length_singleton] at hfsTot; omega
    have hm1p' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
          (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
        bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
        bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m1 := by fperm hm1p
    have hExtFr4 := hExtFrBase aPtr aRawCap fsPtr fsRawCap
      (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) (bytes64 (fsInit.map Prod.snd) ++ fsTail1)
      (by rw [List.length_append, bytes64_length]; simp at haTot ⊢; omega)
      (by rw [List.length_append, bytes64_length]; simp at hfsTail1Len ⊢; omega)
    have hitReal : LiveLevelIn Hc it lvl := hfsReal (lvl, it) (by simp)
    have hscSplit : LkTempStateLe H0 R0 Hc (rcAdd1
        (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList
          (fsInit.map Prod.snd)))) it) := by
      simpa only [List.map_append, List.map_singleton, rcList_append, rcList_cons, rcList_nil,
        rcAdd_rcAdd1_right, rcAdd_zero_right] using hsc
    have hSubH : ∀ p, LkProtected H0 H Tbase p → LkProtected H0 Hc Tbase p := fun p hp =>
      hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
        (liveFootprint_reach hsCur.2.2.1 fun q hq => hsCur.2.2.2.1 q
          (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
        (LkHeapLeOn.anti (fun _ h => Or.inr h) hleHc) (fun _ hr => TwoZoneReach.root hr) p hR)
    have hcsC := lkTempStateLe_objWf_csSz hsc
    refine wp_fwd_join fun Jnext hJnext => wp_fwd_join fun JpushArg hJpushArg => ?_
    have hPushArgOk : (∀ a b, lvl ≠ .max a b) → JpushArg () m1 := fun hnm => by
      refine hJpushArg () m1 ?_; dsimp only [Blocks.get]
      refine wp_fwd_join fun Ja hJa => ?_
      have hPushA : ∀ acap' aPtr' aRawCap' aTail' m2, Alloc3Fresh ext fPtr aPtr' pPtr →
          allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap fsPtr = none →
          atop.toNat + 1 ≤ acap'.toNat → 0 < acap'.toNat → acap'.toNat ≤ 0x01000000 →
          8 * acap'.toNat ≤ aRawCap' → aRawCap' < 2 ^ 64 →
          8 * (aBelow.length + topArgs.length) + aTail'.length = aRawCap' → 8 ≤ aTail'.length →
          (LkTwoZoneExtInv rt Hc LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap) fsPtr fsRawCap) ⋆
            bytes aPtr' (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail') ⋆
            bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m2 →
          Ja (acap', aPtr', 0#32, ()) m2 :=
        fun acap' aPtr' aRawCap' aTail' m2 hfr' hfsN' hat1 haPos' haCap' haRG' haRL' haT' h8 hm2 =>
        hJa _ m2 <| by
          dsimp only [Blocks.get]; fsimp [wpNS]
          refine lkU64Push1 (ws := aBelow ++ topArgs.map Prod.snd) (top := atop) (w := it)
            (by simp [hatop]) h8 (by simp; omega) (sep_2of4 hm2) fun m3 hm3 => ?_
          have hatp1 := bv64_add1 (a := atop) (by omega)
          have hm3' : (LkTwoZoneExtInv rt Hc LkPersistMap.empty
                (AllocMap.insert (allocMap3 ext fPtr fCap aPtr' aRawCap' pPtr pCap)
                  fsPtr fsRawCap) ⋆
              bytes aPtr' (bytes64 (aBelow ++ (topArgs ++ [(lvl, it)]).map Prod.snd) ++
                aTail'.drop 8) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m3 := by
            simp only [List.map_append, List.map_singleton, List.append_assoc] at hm3 ⊢; fperm hm3
          have hscMove : LkTempStateLe H0 R0 Hc
              (rcAdd Tbase (rcAdd (rcList ((topArgs ++ [(lvl, it)]).map Prod.snd))
                (rcList (fsInit.map Prod.snd)))) := by
            simpa only [List.map_append, List.map_singleton, rcList_append, rcList_cons,
              rcList_nil, rcAdd_rcAdd1_right, rcAdd_rcAdd1_left, rcAdd_zero_right] using hscSplit
          exact hJnext _ m3 <| ih (acap', aPtr', atop + (1 : BitVec 64), fcap, fsPtr,
              fslen - (1 : BitVec 64), Hc, aRawCap', fsRawCap, topArgs ++ [(lvl, it)],
              aTail'.drop 8, fsInit, fsTail1) m3
            (by dsimp only; rw [hfsEq, lkFstkSizeSum_append]; simp only [lkFstkSizeSum]
                have := lkLevelSize_pos lvl; omega)
            ⟨hleHc, hle1c, hscMove, hfr', hfsNe, hfsN', by simp; omega, by omega, haPos', haCap',
              haRG', haRL', by simp [List.length_drop]; omega, by simp at hfslen; omega, by omega,
              hfsPos, hfsCap, hfsRawGe, hfsRawLt, hfsTail1Len, fun e he => by
                rcases List.mem_append.mp he with h1 | h2
                · exact hargs e h1
                · simp at h2; subst h2; exact hitReal,
              fun e he => hfsReal e (List.mem_append_left _ he),
              by rw [lkFstkFlat_snoc, lkFlattenMax_of_not_max hnm] at hflatInv
                 simpa [List.append_assoc] using hflatInv⟩ (by rw [sep_emp]; exact hm3')
      exact lkNormFstk_growArg_tz hRealloc hDec hs1 hleHc hle1c hT0Le hSubH hscSplit hExtFr4
        hfresh hfsNe hfsNone hatop haLe haPos haCap haRawGe haRawLt haTot
        hargs hm1p' hPushA fun H2 m3 hleH2 hle12 hs2 hargs2 hm3 =>
        hAfter acap aPtr atop 1#32 fcap fsPtr (fslen - (1 : BitVec 64)) H2 aRawCap fsRawCap
          (aBelow ++ topArgs.map Prod.snd) aTail (fsInit.map Prod.snd) fsTail1 topArgs m3
          hleH2 hle12 hs2 hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt
          (by simp; exact haTot) (by simp at hfslen ⊢; omega) (by omega) hfsPos hfsCap
          hfsRawGe hfsRawLt (by simp; exact hfsTail1Len) rfl hargs2
          (fun h => absurd h (by decide)) hm3
    cases hlv : lvl with
    | zero =>
      subst hlv; fsimp [wpNS]
      exact jnz_np ((isTaggedScalar_iff_and1_ne it).mp
        ((liveLevelIn_zero_iff_tz hitReal).2.mpr rfl))
        (hPushArgOk fun _ _ h => by cases h)
    | succ _ | imax _ _ | param _ | mvar _ =>
      subst hlv; have hns : isTaggedScalar it = false := Bool.eq_false_iff.mpr fun h => by
        have := (liveLevelIn_zero_iff_tz hitReal).2.mp h; cases this
      fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq it).mp hns) <|
        wpCall hTag <| lkTwoZoneExt_level_tag hcsC (sep_h4 hm1p') hitReal ?_
      fsimp [wpNS]; dsimp only [lkLevelTag]
      exact jnz_np (by decide) (hPushArgOk fun _ _ h => by cases h)
    | max c0l c1l =>
      subst hlv; have hns : isTaggedScalar it = false := Bool.eq_false_iff.mpr fun h => by
        have := (liveLevelIn_zero_iff_tz hitReal).2.mp h; cases this
      fsimp [wpNS]; refine jnz_p ((isTaggedScalar_false_iff_and1_eq it).mp hns) <|
        wpCall hTag <| lkTwoZoneExt_level_tag hcsC (sep_h4 hm1p') hitReal ?_
      fsimp [wpNS]; refine jnz_p rfl <| wpCall hGet <| lkTwoZoneExt_level_max_lhs_plainLe hsc
        (sep_h4 hm1p') hitReal fun c0 hc0 => wpCall hGet <| lkTwoZoneExt_level_max_rhs_plainLe hsc
        (sep_h4 hm1p') hitReal fun c1 hc1 => ?_
      have hc0L := liveLevelIn_liveObjAt hc0
      refine wpCall hInc <| lkTwoZoneExt_inc_step (sep_h4 hm1p') hc0L fun m2 hm2 => ?_
      obtain ⟨hs2, hle2⟩ := lkTempStateLe_inc hscSplit hc0L
      have hc1_2 := liveLevelIn_mono hle2 hc1; have hc1L := liveLevelIn_liveObjAt hc1_2
      refine wpCall hInc <| lkTwoZoneExt_inc_step hm2 hc1L fun m3 hm3 => ?_
      obtain ⟨hs3, hle3⟩ := lkTempStateLe_inc hs2 hc1L
      have hle23 : Hc ⊆_heap ((Hc.incAtN c0 1).incAtN c1 1) := LkHeapLe.trans hle2 hle3
      let Trest := rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd)) (rcList
        (fsInit.map Prod.snd)))
      have hs3Sw : LkTempStateLe H0 R0 ((Hc.incAtN c0 1).incAtN c1 1)
          (rcAdd1 (rcAdd1 (rcAdd1 Trest c0) c1) it) := by
        have hEq : rcAdd1 (rcAdd1 (rcAdd1 Trest it) c0) c1 =
            rcAdd1 (rcAdd1 (rcAdd1 Trest c0) c1) it := by
          funext q; simp only [rcAdd1]; split <;> split <;> split <;> omega
        exact hEq ▸ hs3
      refine wpCall hDec <| lkTempStateLe_dec hs3Sw hExtFr4 hm3 fun _ H4 m4 hs4 hle34 hm4 => ?_
      have hleC4 : LkHeapLeOn (LkProtected H0 Hc (rcAdd1 (rcAdd1 Trest c0) c1)) Hc H4 :=
        LkHeapLeOn.trans hle23.to_on
          (LkHeapLeOn.anti (fun p hp => hp.elim Or.inl fun hR =>
            Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hscSplit.2.2.1 fun q hq => by
                simp only [rcSupp, rcAdd1] at hq
                by_cases h1 : q = c1
                · subst h1; exact liveLevelIn_liveObjAt hc1
                · by_cases h0 : q = c0
                  · subst h0; exact hc0L
                  · simp [h1, h0] at hq
                    exact hscSplit.2.2.2.1 q (Nat.lt_of_lt_of_le hq (rc_le_add1 Trest it q)))
              (LkHeapLeOn.anti (fun _ _ => trivial) hle23.to_on)
              (fun _ hr => TwoZoneReach.root hr) p hR)) hle34)
      have hTbaseLe2 : ∀ q, Tbase q ≤ rcAdd1 (rcAdd1 Trest c0) c1 q := fun q =>
        Nat.le_trans (hTbaseIn _ _ q) (Nat.le_trans (rc_le_add1 _ c0 q) (rc_le_add1 _ c1 q))
      have hleH4 : LkHeapLeOn (LkProtected H0 H Tbase) H H4 :=
        LkHeapLeOn.trans hleHc
          (LkHeapLeOn.anti (fun p hp => lkProtected_mono_T hTbaseLe2 (hSubH p hp)) hleC4)
      have hle14 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H4 :=
        lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (hTbaseLe2 q))
          hle1c hleC4
      have hmonoC4 : ∀ {p u}, 0 < rcAdd1 (rcAdd1 Trest c0) c1 p → LiveLevelIn Hc p u →
          LiveLevelIn H4 p u := fun hp hu =>
        liveLevelIn_mono_on hle34 (fun a b ha he => ha.elim
          (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs3Sw).2 a b h0 he))
          (fun hR => Or.inr (TwoZoneReach.step hR he)))
          (lkProtected_of_T hp) (liveLevelIn_mono hle23 hu)
      have hc0_4 : LiveLevelIn H4 c0 c0l :=
        hmonoC4 (Nat.lt_of_lt_of_le (rcAdd1_self_pos Trest c0) (rc_le_add1 _ c1 c0)) hc0
      have hc1_4 : LiveLevelIn H4 c1 c1l := hmonoC4 (rcAdd1_self_pos _ c1) hc1
      have hfsInitLen : fsInit.length = (fslen - (1 : BitVec 64)).toNat := by simp at hfslen; omega
      have hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
            (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
          bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
          bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m4 := sep_uh4 hm4
      refine wp_fwd_join fun Jfs hJfs => ?_
      have hPushFs : ∀ fcap' fsPtr' fsRawCap' fsTail' m5, fsPtr' ≠ 0#64 →
          allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap fsPtr' = none →
          (fslen - (1 : BitVec 64)).toNat + 2 ≤ fcap'.toNat → 0 < fcap'.toNat →
          fcap'.toNat ≤ 0x01000000 → 8 * fcap'.toNat ≤ fsRawCap' → fsRawCap' < 2 ^ 64 →
          8 * fsInit.length + fsTail'.length = fsRawCap' → 16 ≤ fsTail'.length →
          (LkTwoZoneExtInv rt H4 LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr' fsRawCap') ⋆
            bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            bytes fsPtr' (bytes64 (fsInit.map Prod.snd) ++ fsTail') ⋆ F) m5 →
          Jfs (0#32, fcap', fsPtr', ()) m5 :=
        fun fcap' fsPtr' fsRawCap' fsTail' m5 hfs0' hfsN' hle2' hfsP' hfsC' hfsRG' hfsRL'
          hfsT' h16 hm5 => hJfs _ m5 <| by
        dsimp only [Blocks.get]; fsimp [wpNS]
        refine lkU64Push1 (ws := fsInit.map Prod.snd) (top := fslen - (1 : BitVec 64)) (w := c1)
          (Q := fun m6 =>
            storeOk m6 i64 (fsPtr' + ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) * 8#64) ∧
            Jnext (acap, aPtr, atop, 0#32, fcap', fsPtr',
              ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), ())
              (storeMem m6 i64 (fsPtr' + ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) * 8#64) c0))
          (by simp [hfsInitLen]) (by omega) (by simp; omega) (sep_3of4 hm5) fun m6 hm6 => ?_
        have hf1 := bv64_add1 (a := fslen - (1 : BitVec 64)) (by omega)
        have hf2 := bv64_add1 (a := (fslen - (1 : BitVec 64)) + (1 : BitVec 64)) (by omega)
        refine lkU64Push1 (ws := fsInit.map Prod.snd ++ [c1])
          (top := (fslen - (1 : BitVec 64)) + (1 : BitVec 64)) (w := c0)
          (by rw [List.length_append, List.length_singleton, List.length_map, hfsInitLen, hf1])
          (by simp [List.length_drop]; omega) (by simp [List.length_drop]; omega) hm6
          fun m7 hm7 => ?_
        have hm7' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr' fsRawCap') ⋆
            bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
            bytes fsPtr' (bytes64 ((fsInit ++ [(c1l, c1), (c0l, c0)]).map Prod.snd) ++
              fsTail'.drop 16) ⋆ F) m7 := by
          rw [List.drop_drop] at hm7; simp only [List.map_append, List.map_cons, List.map_nil,
            List.append_assoc, List.cons_append, List.nil_append] at hm7 ⊢; fperm hm7
        have hs4Eq : LkTempStateLe H0 R0 H4 (rcAdd Tbase (rcAdd (rcList (topArgs.map Prod.snd))
            (rcList ((fsInit ++ [(c1l, c1), (c0l, c0)]).map Prod.snd)))) := by
          simpa only [Trest, List.map_append, List.map_cons, List.map_nil, rcList_append,
            rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right, rcAdd1_comm] using hs4
        exact hJnext _ m7 <| ih (acap, aPtr, atop, fcap', fsPtr',
            ((fslen - (1 : BitVec 64)) + (1 : BitVec 64)) + (1 : BitVec 64), H4, aRawCap,
            fsRawCap', topArgs, aTail, fsInit ++ [(c1l, c1), (c0l, c0)], fsTail'.drop 16) m7
          (by dsimp only; rw [hfsEq]; simp only [lkFstkSizeSum_append, lkFstkSizeSum, lkLevelSize]
              omega)
          ⟨hleH4, hle14, hs4Eq, hfresh, hfs0', hfsN', hatop, haLe, haPos, haCap, haRawGe, haRawLt,
            haTot, by rw [List.length_append, List.length_cons, List.length_singleton, hfsInitLen,
              hf2, hf1], by omega, hfsP', hfsC', hfsRG', hfsRL', by simp [List.length_drop]; omega,
            fun e he => hmonoC4 (Nat.lt_of_lt_of_le
              (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
              (Nat.le_trans (rcAdd_le_left _ _ _)
                (Nat.le_trans (rcAdd_le_right _ _ _)
                  (Nat.le_trans (rc_le_add1 _ c0 _) (rc_le_add1 _ c1 _))))) (hargs e he),
            fun e he => by
              rcases List.mem_append.mp he with h1 | h2
              · exact hmonoC4 (Nat.lt_of_lt_of_le
                  (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) h1))
                  (Nat.le_trans (rcAdd_le_right _ _ _)
                    (Nat.le_trans (rcAdd_le_right _ _ _)
                      (Nat.le_trans (rc_le_add1 _ c0 _) (rc_le_add1 _ c1 _)))))
                  (hfsReal e (List.mem_append_left _ h1))
              · simp only [List.mem_cons, List.not_mem_nil, or_false] at h2
                rcases h2 with rfl | rfl
                · exact hc1_4
                · exact hc0_4,
            by rw [← hflatInv, show fsInit ++ [(c1l, c1), (c0l, c0)] =
                (fsInit ++ [(c1l, c1)]) ++ [(c0l, c0)] by simp,
                lkFstkFlat_snoc, lkFstkFlat_snoc, lkFstkFlat_snoc, lkFlattenMax,
                List.append_assoc]⟩ (by rw [sep_emp]; exact hm7')
      have hadd2 := bv64_add2 (a := fslen - (1 : BitVec 64)) (by omega)
      by_cases hneed : fcap.toNat < (fslen - (1 : BitVec 64)).toNat + 2
      · have hnfc := bv64_shl1_add2 hfsCap
        have hOomF : ∀ m5, (LkTwoZoneExtInv rt H4 LkPersistMap.empty
              (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap) fsPtr fsRawCap) ⋆
              bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆
              bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆ F) m5 →
            wp Γ Q X (Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec"
                (Arg.var rt, Arg.var c0, ()) fun _ =>
              Expr.call (as := [i64, i64]) (bs := [i32]) "lk_dec" (Arg.var rt, Arg.var c1, ())
                fun _ => Expr.jump Jafter (Arg.var acap, Arg.var aPtr, Arg.var atop, Arg.imm 1,
                Arg.var fcap, Arg.var fsPtr, Arg.var (fslen - (1 : BitVec 64)), ())) m5 :=
          fun m5 hm5 => by
          have hs4Sw : LkTempStateLe H0 R0 H4 (rcAdd1 (rcAdd1 Trest c1) c0) := by
            rwa [rcAdd1_comm]
          refine wpCall hDec <| lkTempStateLe_dec hs4Sw hExtFr4 (sep_h4 hm5)
            fun _ H5 m6 hs5 hle45 hm6 =>
            wpCall hDec <| lkTempStateLe_dec hs5 hExtFr4 hm6 fun _ H6 m7 hs6 hle56 hm7 => ?_
          have hsub45 : ∀ p, LkProtected H0 H4 Trest p → LkProtected H0 H5 Trest p := fun p hp =>
            hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hs4Sw.2.2.1 fun q hq => hs4Sw.2.2.2.1 q
                (Nat.lt_of_lt_of_le hq (Nat.le_trans (rc_le_add1 _ c1 q) (rc_le_add1 _ c0 q))))
              (LkHeapLeOn.anti (fun _ h => lkProtected_mono_T (rc_le_add1 Trest c1) (Or.inr h))
                hle45)
              (fun _ hr => TwoZoneReach.root hr) p hR)
          have hle46 : LkHeapLeOn (LkProtected H0 H4 Trest) H4 H6 :=
            LkHeapLeOn.trans (LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 _ c1) hp)
              hle45) (LkHeapLeOn.anti hsub45 hle56)
          have hSubH4 : ∀ p, LkProtected H0 H Tbase p → LkProtected H0 H4 Tbase p := fun p hp =>
            hp.elim Or.inl fun hR => Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hsCur.2.2.1 fun q hq => hsCur.2.2.2.1 q
                (Nat.lt_of_lt_of_le hq (rcAdd_le_left _ _ q)))
              (LkHeapLeOn.anti (fun _ h => Or.inr h) hleH4)
              (fun _ hr => TwoZoneReach.root hr) p hR)
          have hleH6 : LkHeapLeOn (LkProtected H0 H Tbase) H H6 :=
            LkHeapLeOn.trans hleH4 (LkHeapLeOn.anti (fun p hp =>
              lkProtected_mono_T (hTbaseIn _ _) (hSubH4 p hp)) hle46)
          have hle16 : LkHeapLeOn (LkProtected H0 H1 T0) H1 H6 :=
            lkHeapLeOn_protectedLe_trans_sub hs1 (fun q => Nat.le_trans (hT0Le q) (hTbaseIn _ _ q))
              hle14 hle46
          exact hAfter acap aPtr atop 1#32 fcap fsPtr (fslen - (1 : BitVec 64)) H6 aRawCap fsRawCap
            (aBelow ++ topArgs.map Prod.snd) aTail (fsInit.map Prod.snd) fsTail1 topArgs m7
            hleH6 hle16 hs6 hfresh hfsNe hfsNone (by simp [hatop]) haLe haPos haCap haRawGe haRawLt
            (by simp; exact haTot) (by simp [hfsInitLen]) (by omega) hfsPos hfsCap hfsRawGe hfsRawLt
            (by simp; exact hfsTail1Len) rfl
            (fun e he =>
              have h4e : LiveLevelIn H4 e.2 e.1 := hmonoC4 (Nat.lt_of_lt_of_le
                (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
                (Nat.le_trans (rcAdd_le_left _ _ _)
                  (Nat.le_trans (rcAdd_le_right _ _ _)
                    (Nat.le_trans (rc_le_add1 _ c0 _) (rc_le_add1 _ c1 _))))) (hargs e he)
              liveLevelIn_mono_on hle46 (fun a b ha he' => ha.elim
                (fun h0 => Or.inl ((lkTempStateLe_rev_H0 hs4Sw).2 a b h0 he'))
                (fun hR => Or.inr (TwoZoneReach.step hR he')))
                (lkProtected_of_T (Nat.lt_of_lt_of_le
                  (rcList_pos_of_mem (List.mem_map_of_mem (f := Prod.snd) he))
                  (Nat.le_trans (rcAdd_le_left _ _ _) (rcAdd_le_right _ _ _)))) h4e)
            (fun h => absurd h (by decide)) (sep_uh4 hm7)
        fsimp [wpNS]; refine jnz_t (bv64_ult_t (by omega)) <| wp_fwd_join fun Jfo hJfo => ?_
        fsimp [wpNS]
        refine jnz_f (bv64_ule_f (a := (fcap <<< (1 : Nat)) + (2 : BitVec 64)) (b := fcap)
          (by omega)) ?_
        by_cases hbig : 0x01000000 < 2 * fcap.toNat + 2
        · exact jnz_t (bv64_ult_t (by change 0x01000000 < _; omega)) (hJfo () m4 (hOomF m4 hm4'))
        · refine jnz_f (bv64_ult_f (by change ¬ 0x01000000 < _; omega)) <|
            lkTwoZoneExt_grow_realloc_wp (stride := 8) (ws := fsInit.map Prod.snd)
              (nc := (fcap <<< (1 : Nat)) + (2 : BitVec 64))
              (sz := BitVec.ofNat 64 (8 * ((fcap <<< (1 : Nat)) + (2 : BitVec 64)).toNat))
              (rawCap := fsRawCap) (onOk := fun nc np => Expr.jump Jfs (Arg.var 0#32, Arg.var nc,
                Arg.var np, ())) hRealloc hfsNe (by omega) (by simp [AllocMap.insert])
              (by simp; omega) (by simp [hfsTail1Len])
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
              (by fperm hm4' : (LkTwoZoneExtInv rt H4 LkPersistMap.empty
                  (AllocMap.insert (allocMap3 ext fPtr fCap aPtr aRawCap pPtr pCap)
                    fsPtr fsRawCap) ⋆
                bytes fsPtr (bytes64 (fsInit.map Prod.snd) ++ fsTail1) ⋆
                (bytes aPtr (bytes64 (aBelow ++ topArgs.map Prod.snd) ++ aTail) ⋆ F)) m4)
              (fun m5 hm5 => hOomF m5 (by fperm hm5))
              fun np newCap tail' m5 hnp0 hnone' hle' hlt' htot' hm5 => by
                rw [allocMap_erase_insert6 hfsNone] at hnone' hm5
                rw [wp_jump]; dsimp only [vals, Arg.val]
                exact hPushFs _ np newCap tail' m5 hnp0 hnone' (by omega) (by omega) (by omega) hle'
                  hlt' (by simp at htot'; exact htot') (by simp at htot'; omega) (by fperm hm5)
      · fsimp [wpNS]; exact jnz_f (bv64_ult_f (by omega)) (hPushFs fcap fsPtr fsRawCap fsTail1 m4
          hfsNe hfsNone (by omega) hfsPos hfsCap hfsRawGe hfsRawLt hfsTail1Len (by omega) hm4')

end

#assert_std3 eNormFstkLoopTz
#assert_std3 lkNormPendDrainAsc_le_wp
#assert_std3 lkNormFstkLoop_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNormSub2
