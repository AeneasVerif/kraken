/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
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
# Wave-E6 Inclusive-MPZ Level Norm Primitives (`SingleFile/UnivMpzBoundLeLvlNorm1`)

Architecture-free (`0` ISA imports, `0` `@[extern]`, `0` `unsafe`, `0` `maxHeartbeats`, `<= std3`,
`100%` direct `#assert_std3` on ALL public declarations, `0` `sorry`) inclusive-MPZ mirrors of
`lkTempStateLe_mk_{succ,bin}_step`, `lk_level_add_offset_le_wp`, and `lk_level_mk_imax_aux_le_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option Elab.async false

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm1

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
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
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
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpCtors
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpLvlChk
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcCicEnvWpState
  (liveCtor_objTag liveCtor_ctorGet)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivTcWhnfDeepWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgNatRecWpBase (LkHeapMpzBoundLe)
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAlgLevelWpNormBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeNats
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlBase
open LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlDec
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivMpzBoundLeLvlNorm1 leaked arch imports: {arch.toList}"

local fc_simp_set! wpN := [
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


private theorem bv64_add1_n {a : BitVec 64} (h : a.toNat + 1 < 2 ^ 64) :
    (a + 1#64).toNat = a.toNat + 1 := bv64_add_nat h
private theorem bv64_sub1_n {a : BitVec 64} (h : 0 < a.toNat) :
    (a - 1#64).toNat = a.toNat - 1 := bv64_sub1 h
private theorem bv64_ule_t_n {a b : BitVec 64} (h : a.toNat ≤ b.toNat) :
    a.ule b = true := by simp [BitVec.ule, h]


public section

private theorem ctor1_u64_pay_atPtr_n (p f0 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [f0] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) f0 ⋆ cell64 (p + 16#64) d ⋆ region (p + 24#64) (cap - 24)) := by
  funext mx; dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_nil,
    show p + BitVec.ofNat 64 (8 + [f0].length * 8) = p + 16#64 from rfl,
    show bytes (p + 16#64) (scalarToBytes i64 d) = cell64 (p + 16#64) d from rfl,
    show (scalarToBytes i64 d).length = 8 from scalarToBytes_length _ _,
    show 8 + [f0].length * 8 + 8 = 24 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ctor2_u64_pay_atPtr_n (p f0 f1 d : BitVec 64) (cap : Nat) :
    (LkObjPayload.ctor [f0, f1] (scalarToBytes i64 d)).atPtr p cap =
    (cell64 (p + 8#64) f0 ⋆ cell64 (p + 16#64) f1 ⋆ cell64 (p + 24#64) d ⋆
      region (p + 32#64) (cap - 32)) := by
  funext mx; dsimp only [LkObjPayload.atPtr]
  rw [array64_cons, array64_cons, array64_nil,
    show p + 8#64 + 8 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
    show p + BitVec.ofNat 64 (8 + [f0, f1].length * 8) = p + 24#64 from rfl,
    show bytes (p + 24#64) (scalarToBytes i64 d) = cell64 (p + 24#64) d from rfl,
    show (scalarToBytes i64 d).length = 8 from scalarToBytes_length _ _,
    show 8 + [f0, f1].length * 8 + 8 = 32 from rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem ctor1_u64_wf_n (f0 d : BitVec 64) (tag : Nat) {cap : Nat}
    (htag : tag ≤ lkMaxCtorTag) (hcapLo : 24 ≤ cap) (hcapHi : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 1 8, cap := cap, pay := .ctor [f0] (scalarToBytes i64 d) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧
      eo.hdr.rc = 1#32 ∧ eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 1 := by
  dsimp only
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have htEq : (lkMkCtorHdr tag 1 8).tag.toNat = tag := by
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢; rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 1 8).other.toNat = 1 := by dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 1 8).csSz.toNat = 24 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, rfl, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

private theorem ctor2_u64_wf_n (f0 f1 d : BitVec 64) (tag : Nat) {cap : Nat}
    (htag : tag ≤ lkMaxCtorTag) (hcapLo : 32 ≤ cap) (hcapHi : cap ≤ 2 ^ 64) :
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 2 8, cap := cap, pay := .ctor [f0, f1] (scalarToBytes i64 d) }
    eo.pay.Wf eo.hdr eo.cap ∧ LkObjCsSzWf eo ∧
      eo.hdr.rc = 1#32 ∧ eo.hdr.tag.toNat = tag ∧ eo.hdr.other.toNat = 2 := by
  dsimp only
  have hlen : (scalarToBytes i64 d).length = 8 := scalarToBytes_length i64 d
  have htEq : (lkMkCtorHdr tag 2 8).tag.toNat = tag := by
    dsimp only [lkMkCtorHdr, lkMaxCtorTag] at htag ⊢; rw [BitVec.toNat_ofNat]; omega
  have hoth : (lkMkCtorHdr tag 2 8).other.toNat = 2 := by dsimp only [lkMkCtorHdr]; decide
  have hcs : (lkMkCtorHdr tag 2 8).csSz.toNat = 32 := by
    dsimp only [lkMkCtorHdr, lkCtorAlignedSize, lkAlign8, lkCtorRawSize]; decide
  refine ⟨⟨by rw [htEq]; exact htag, by rw [hoth]; rfl,
    by dsimp only [List.length_cons, List.length_nil, lkMaxCtorNumObjs]; omega, ?_, hcapHi⟩,
    ?_, rfl, htEq, hoth⟩
  · dsimp only [List.length_cons, List.length_nil]; rw [hlen]; omega
  · intro objs' sc' heq; injection heq with h1 h2; subst h1; subst h2
    dsimp only [List.length_cons, List.length_nil]; rw [hlen, hcs]; omega

theorem lkTempStateLe_mk_succ_step {rt u : BitVec 64} {lu : LkLevel}
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {H : LkHeapMap} {T : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H (rcAdd1 T u)) (hu : LiveLevelIn H u lu)
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      LkHeapLeOn (LkProtected H0 H T) H H' →
      LkTempStateLe H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
      (r ≠ 0#64 → H ⊆_heap H' ∧ LiveLevelIn H' r (.succ lu)) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkLevelMkSuccExtSpec (rt, u, ()) m Q X := by
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)
  refine ⟨lu.data, lkLiveHeapInv_extract_level_data hLH hu, ?_⟩
  by_cases hbig : lkLevelMaxDepth < lkLvlDataDepth lu.data + 1
  · rw [ite_eq_left hbig]
    exact lkTempStateLe_dec hs hExtFr hm fun _ H' m' hs' hle' hm' =>
      hQ 0#64 H' m' hle' (by simp [hs']) (fun h => absurd rfl h) hm'
  · rw [ite_eq_right hbig]
    obtain ⟨regs, live, rm, R0m, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0m, hmU, fun m1 _ hm1 => ?_, fun p m' hres => ?_⟩
    · exact lkTempStateLe_dec hs hExtFr (hKeep regs m1 (SameRegionsGeom.refl regs) hm1)
        fun _ H' m2 hs' hle' hm2 =>
          hQ 0#64 H' m2 hle' (by simp [hs']) (fun h => absurd rfl h) hm2
    · rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h24, hcapEq, hliveNone, hm'⟩
      have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
      let eo : LkHeapObj :=
        { hdr := lkMkCtorHdr 1 1 8, cap := cap,
          pay := .ctor [u] (scalarToBytes i64 (lkLevelSuccData lu.data)) }
      obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
        ctor1_u64_wf_n u (lkLevelSuccData lu.data) 1 (by decide) h24 hcapLt
      have hm'Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0m) m' := by
        dsimp only [eo]; rw [ctor1_u64_pay_atPtr_n]; fperm hm'
      obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns
        (by rw [heoRc]; decide) hliveNone heoWf rfl hm'Pay
      have hrcEq : rcAdd1 T u = rcAdd T (rcList eo.pay.children) := by
        dsimp only [eo, LkObjPayload.children]
        rw [rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_zero_right]
      have hlvl : LkTempLvlObj eo :=
        ⟨heoCs, Or.inl ⟨rfl, u, scalarToBytes i64 (lkLevelSuccData lu.data), rfl,
          scalarToBytes_length _ _⟩⟩
      obtain ⟨hs', hle⟩ := lkTempStateLe_alloc_steal (hrcEq ▸ hs) hp0 hns hfresh heoRc hlvl
      have hpLive : LiveLevelIn (H.insert p eo) p (.succ lu) :=
        ⟨u, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
          liveLevelIn_mono hle hu⟩
      exact hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hs')
        (fun _ => ⟨hle, hpLive⟩) hm'Ext

theorem lkTempStateLe_mk_bin_step {rt u v : BitVec 64} {lu lv : LkLevel}
    {tag : Nat} {seed : BitVec 64} (htag : tag = 2 ∨ tag = 3)
    {H0 : LkHeapMap} {R0 : BitVec 64 → Nat} {H : LkHeapMap} {T : BitVec 64 → Nat}
    {ext : AllocMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hs : LkTempStateLe H0 R0 H (rcAdd1 (rcAdd1 T u) v))
    (hu : LiveLevelIn H u lu) (hv : LiveLevelIn H v lv)
    (hExtFr : LkExtFramed ext F)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m)
    (hQ : ∀ r H' m',
      LkHeapLeOn (LkProtected H0 H T) H H' →
      LkTempStateLe H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
      (r ≠ 0#64 → H ⊆_heap H' ∧
        (tag = 2 → seed = 2251#64 → LiveLevelIn H' r (.max lu lv)) ∧
        (tag = 3 → seed = 2267#64 → LiveLevelIn H' r (.imax lu lv))) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m') :
    lkLevelMkBinExtSpec tag seed (rt, u, v, ()) m Q X := by
  have hLH := lkTwoZoneExt_to_liveHeapInv hm (lkTempStateLe_objWf_csSz hs)
  have hdrop2 : ∀ m1, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 →
      lkDecExtCoreSpec (rt, u, ()) m1
        (fun _ m2 => lkDecExtCoreSpec (rt, v, ()) m2
          (fun _ m3 => Q (0#64, ()) m3) (fun _ _ _ _ => False))
        (fun _ _ _ _ => False) := fun m1 hm1 => by
    have hsSw : LkTempStateLe H0 R0 H (rcAdd1 (rcAdd1 T v) u) := by rwa [rcAdd1_comm]
    exact lkTempStateLe_dec hsSw hExtFr hm1 fun _ H1 m2 hs1 hle1 hm2 =>
      lkTempStateLe_dec hs1 hExtFr hm2 fun _ H2 m3 hs2 hle2 hm3 => by
        have hle1T : LkHeapLeOn (LkProtected H0 H T) H H1 :=
          LkHeapLeOn.anti (fun _ hp => lkProtected_mono_T (rc_le_add1 T v) hp) hle1
        have hsub12 : ∀ p, LkProtected H0 H T p → LkProtected H0 H1 T p := fun p hp =>
          hp.elim Or.inl fun hR =>
            Or.inr (heapReach_of_heapLeOn
              (liveFootprint_reach hs.2.2.1 fun q hq => hs.2.2.2.1 q
                (rcSupp_sub_add1 _ v q (rcSupp_sub_add1 T u q hq)))
              (LkHeapLeOn.anti (fun _ h => Or.inr h) hle1T)
              (fun _ hr => TwoZoneReach.root hr) p hR)
        exact hQ 0#64 H2 m3 (LkHeapLeOn.trans hle1T (LkHeapLeOn.anti hsub12 hle2))
          (by simp [hs2]) (fun h => absurd rfl h) hm3
  refine ⟨lu.data, lv.data, lkLiveHeapInv_extract_level_data hLH hu,
    lkLiveHeapInv_extract_level_data hLH hv, ?_⟩
  by_cases hbig : lkLevelMaxDepth < Nat.max (lkLvlDataDepth lu.data) (lkLvlDataDepth lv.data) + 1
  · rw [ite_eq_left hbig]; exact hdrop2 m hm
  · rw [ite_eq_right hbig]
    obtain ⟨regs, live, rm, R0m, hmU, _, hKeep, hIns⟩ := lkTwoZoneExt_unpack_mh hm
    refine ⟨regs, live, rm, R0m, hmU,
      fun m1 _ hm1 => hdrop2 m1 (hKeep regs m1 (SameRegionsGeom.refl regs) hm1),
      fun p m' hres => ?_⟩
    rcases hres with ⟨regs', cap, hgeom, hp0, hal, hns, h32, hcapEq, hliveNone, hm'⟩
    have hcapLt : cap ≤ 2 ^ 64 := by subst hcapEq; decide
    have htagLe : tag ≤ lkMaxCtorTag := by rcases htag with rfl | rfl <;> decide
    let eo : LkHeapObj :=
      { hdr := lkMkCtorHdr tag 2 8, cap := cap,
        pay := .ctor [u, v] (scalarToBytes i64 (lkLevelBinData seed lu.data lv.data)) }
    obtain ⟨heoWf, heoCs, heoRc, heoTag, heoOth⟩ :=
      ctor2_u64_wf_n u v (lkLevelBinData seed lu.data lv.data) tag htagLe h32 hcapLt
    have hm'Pay : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p eo.hdr ⋆ eo.pay.atPtr p cap ⋆ R0m) m' := by
      dsimp only [eo]; rw [ctor2_u64_pay_atPtr_n]; fperm hm'
    obtain ⟨hfresh, hm'Ext⟩ := hIns p cap regs' m' eo.hdr eo.pay hgeom hp0 hal hns
      (by rw [heoRc]; decide) hliveNone heoWf rfl hm'Pay
    have hrcEq : rcAdd1 (rcAdd1 T u) v = rcAdd T (rcList eo.pay.children) := by
      dsimp only [eo, LkObjPayload.children]
      rw [rcList_cons, rcList_cons, rcList_nil, rcAdd_rcAdd1_right, rcAdd_rcAdd1_right,
        rcAdd_zero_right, rcAdd1_comm]
    have hlvl : LkTempLvlObj eo := by
      refine ⟨heoCs, Or.inr ⟨?_, u, v, scalarToBytes i64 (lkLevelBinData seed lu.data lv.data),
        rfl, scalarToBytes_length _ _⟩⟩
      rcases htag with rfl | rfl
      · left; rfl
      · right; rfl
    obtain ⟨hs', hle⟩ := lkTempStateLe_alloc_steal (hrcEq ▸ hs) hp0 hns hfresh heoRc hlvl
    refine hQ p (H.insert p eo) m' hle.to_on (by rw [ite_eq_right hp0]; exact hs')
      (fun _ => ⟨hle, fun ht hs1 => ?_, fun ht hs1 => ?_⟩) hm'Ext
    · subst ht; subst hs1
      exact ⟨u, v, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle hu, liveLevelIn_mono hle hv⟩
    · subst ht; subst hs1
      exact ⟨u, v, ⟨hp0, hns, Or.inl ⟨eo, by simp [LkHeapMap.insert], heoTag, heoOth, rfl⟩⟩,
        liveLevelIn_mono hle hu, liveLevelIn_mono hle hv⟩

/-! ## 3. `lk_level_add_offset` & `lk_level_mk_imax_aux` on `LkTempStateLe` -/

private theorem liveLevelIn_ne_zero_n {H : LkHeapMap} {p : BitVec 64} {u : LkLevel}
    (h : LiveLevelIn H p u) : p ≠ 0#64 := by
  cases u with
  | zero => rw [h]; decide
  | succ _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | max _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | imax _ _ => rcases h with ⟨_, _, hc, _, _⟩; exact hc.1
  | param _ => rcases h with ⟨_, hc, _⟩; exact hc.1
  | mvar _ => rcases h with ⟨_, hc, _⟩; exact hc.1

private theorem liveLevelIn_zero_iff_n {H : LkHeapMap} (_hwf : LkHeapWf H)
    {p : BitVec 64} {u : LkLevel} (h : LiveLevelIn H p u) :
    (p = 1#64 ↔ u = .zero) ∧ (isTaggedScalar p = true ↔ u = .zero) := by
  cases u with
  | zero => rw [h]; exact ⟨⟨fun _ => rfl, fun _ => rfl⟩, ⟨fun _ => rfl, fun _ => by decide⟩⟩
  | succ _ | param _ | mvar _ =>
    rcases h with ⟨_, hc, _⟩
    exact ⟨⟨fun h1 => by subst h1; exact absurd hc.2.1 (by decide), fun h => by cases h⟩,
      ⟨(fun hs => by rw [hc.2.1] at hs; cases hs), (fun h => by cases h)⟩⟩
  | max _ _ | imax _ _ =>
    rcases h with ⟨_, _, hc, _, _⟩
    exact ⟨⟨fun h1 => by subst h1; exact absurd hc.2.1 (by decide), fun h => by cases h⟩,
      ⟨(fun hs => by rw [hc.2.1] at hs; cases hs), (fun h => by cases h)⟩⟩

@[expose] def lkLevelAddOffsetLeSpec : Spec [i64, i64, i64] [i64] :=
  fun (rt, u, k, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempStateLe H0 R0 H T ∧ LkExtFramed ext F ∧ LiveLevelIn H u lu ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempStateLe H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
        (r ≠ 0#64 → LiveLevelIn H' r (lu.addOffset k.toNat)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem lk_level_add_offset_le_wp (Γ : Env)
    (hInc : Γ.Has "lk_inc" lkIncSpec)
    (hMkSucc : Γ.Has "lk_level_mk_succ" lkLevelMkSuccExtSpec) :
    ∀ xs m Q X, lkLevelAddOffsetLeSpec xs m Q X →
      Func.wp Γ lk_level_add_offset.body xs m Q X := by
  dsimp [lk_level_add_offset]
  rintro ⟨rt, u0, k, ⟨⟩⟩ m0 Q X ⟨H0, H1, R0, T, lu0, ext, F, hs1, hExtFr, hu0, hm0, hQ0⟩
  unfold Func.wp lk_level_add_offset_body
  have hu0Live : LkLiveObjAtH H1 u0 := liveLevelIn_liveObjAt hu0
  refine wpCall hInc <| lkTwoZoneExt_inc_step hm0 hu0Live fun m1 hm1 => ?_
  obtain ⟨hs2, hle12⟩ := lkTempStateLe_inc hs1 hu0Live
  refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkHeapMap)
    (fun st => (st.1, st.2.1, ())) (fun st => k.toNat - st.2.1.toNat)
    (fun st => st.2.1.toNat ≤ k.toNat ∧
      LkHeapLeOn (LkProtected H0 H1 T) H1 st.2.2 ∧
      LkTempStateLe H0 R0 st.2.2 (rcAdd1 T st.1) ∧
      LiveLevelIn st.2.2 st.1 (lu0.addOffset st.2.1.toNat))
    (fun st => LkTwoZoneExtInv rt st.2.2 LkPersistMap.empty ext ⋆ F) emp
    (fun _L hL => hL (u0, 0#64, H1.incAtN u0 1) m1
      ⟨Nat.zero_le _, hle12.to_on, hs2, liveLevelIn_mono hle12 hu0⟩ (by rw [sep_emp]; exact hm1))
    fun _L ⟨acc, i, Hc⟩ m2 ⟨hile, hle1c, hsc, hacc⟩ hm2 ih => ?_
  rw [sep_emp] at hm2; dsimp only [Blocks.get] at hile hle1c hsc hacc ⊢
  by_cases hlt : i.toNat < k.toNat
  · have hlt' := bv64_ult_t hlt
    fsimp [wpN]; refine ⟨fun _ => wpCall hMkSucc <|
      lkTempStateLe_mk_succ_step hsc hacc hExtFr hm2 fun r H' m3 hle' hs' hres hm3 => ?_,
      fun h => by rw [hlt'] at h; cases h⟩
    have hle1' : LkHeapLeOn (LkProtected H0 H1 T) H1 H' :=
      lkHeapLeOn_protectedLe_trans hs1 hle1c hle'
    by_cases hr0 : r = 0#64
    · subst hr0; rw [ite_eq_left rfl] at hs'; clear ih; fsimp [wpN]
      exact ⟨fun _ => hQ0 0#64 H' m3 hle1' (by simp [hs']) (fun h => absurd rfl h) hm3,
        fun h => absurd rfl h⟩
    · rw [ite_eq_right hr0] at hs'
      have hi1 := bv64_add1_n (a := i) (by have := k.isLt; omega)
      fsimp [wpN]
      exact ⟨fun h => absurd h hr0, fun _ => ih (r, i + 1#64, H') m3
        (by dsimp only; rw [hi1]; omega)
        ⟨by dsimp only; rw [hi1]; omega, hle1', hs',
          by dsimp only; rw [hi1]; exact (hres hr0).2⟩
        (by rw [sep_emp]; exact hm3)⟩
  · have hlt' := bv64_ult_f hlt
    rw [show i.toNat = k.toNat by omega] at hacc; clear ih
    have haccNe0 : acc ≠ 0#64 := liveLevelIn_ne_zero_n hacc
    fsimp [wpN]; exact ⟨(fun h => by rw [hlt'] at h; cases h), fun _ =>
      hQ0 acc Hc m2 hle1c (by rw [ite_eq_right haccNe0]; exact hsc) (fun _ => hacc) hm2⟩

@[expose] def lkLevelMkIMaxAuxLeSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (rt, _pool, u1, u2, ()) m Q _ =>
    ∃ (H0 H : LkHeapMap) (R0 T : BitVec 64 → Nat) (lu1 lu2 : LkLevel) (ext : AllocMap)
      (F : Mem 64 → Prop),
      LkTempStateLe H0 R0 H T ∧ LkExtFramed ext F ∧ LiveLevelIn H u1 lu1 ∧ LiveLevelIn H u2 lu2 ∧
      LkLevelNatsBound lu1 ∧ LkLevelNatsBound lu2 ∧
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m ∧
      ∀ r H' m',
        LkHeapLeOn (LkProtected H0 H T) H H' →
        LkTempStateLe H0 R0 H' (if r = 0#64 then T else rcAdd1 T r) →
        (r ≠ 0#64 → LiveLevelIn H' r (lkMkIMaxAux lu1 lu2)) →
        (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆ F) m' → Q (r, ()) m'

theorem lk_level_mk_imax_aux_le_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec) (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hInc : Γ.Has "lk_inc" lkIncSpec) (hEq : Γ.Has "lk_level_eq" lkLevelEqSpec)
    (hMkIMax : Γ.Has "lk_level_mk_imax_raw" lkLevelMkIMaxRawExtSpec) :
    ∀ xs m Q X, lkLevelMkIMaxAuxLeSpec xs m Q X →
      Func.wp Γ lk_level_mk_imax_aux.body xs m Q X := by
  dsimp [lk_level_mk_imax_aux]
  rintro ⟨rt, pool, u1, u2, ⟨⟩⟩ m0 Q X
    ⟨H0, H, R0, T, lu1, lu2, ext, F, hs, hExtFr, hu1, hu2, hnb1, hnb2, hm0, hQ0⟩
  unfold Func.wp lk_level_mk_imax_aux_body
  have hwf := hs.2.1; have hcs := lkTempStateLe_objWf_csSz hs
  have hmpzLe := lkTempStateLe_mpzBoundLe hs
  have hLH := lkTwoZoneExt_to_liveHeapInv hm0 hcs
  have hincRet : ∀ {p : BitVec 64} {lp : LkLevel} {m1 : Mem 64},
      LiveLevelIn H p lp → lp = lkMkIMaxAux lu1 lu2 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ F) m1 →
      wp Γ Q X (Expr.call (as := [i64]) (bs := []) "lk_inc" (Arg.var p, ())
        fun _ => Expr.ret (Arg.var p, ())) m1 := by
    intro p lp m1 hp hlp hm1
    have hpLive := liveLevelIn_liveObjAt hp; have hpNe0 := liveLevelIn_ne_zero_n hp
    refine wpCall hInc <| lkTwoZoneExt_inc_step hm1 hpLive fun m2 hm2 => ?_
    obtain ⟨hs', hle'⟩ := lkTempStateLe_inc hs hpLive
    fsimp [wpN]
    exact hQ0 p (H.incAtN p 1) m2 hle'.to_on (by rw [ite_eq_right hpNe0]; exact hs')
      (fun _ => hlp ▸ liveLevelIn_mono hle' hp) hm2
  by_cases hu2Z : u2 = 1#64
  · have hlu2Z : lu2 = .zero := (liveLevelIn_zero_iff_n hwf hu2).1.mp hu2Z
    subst hu2Z; fsimp [wpN]
    exact ⟨fun _ => hQ0 1#64 H m0 (LkHeapLeOn.refl _ H)
      (by rw [ite_eq_right (by decide)]
          have hinc := (lkTempStateLe_inc hs (liveLevelIn_liveObjAt hu2)).1
          have hnone : H 1#64 = none := by
            cases h : H 1#64 with
            | none => rfl
            | some o => exact False.elim (by have := (hwf 1#64 o h).2; revert this; decide)
          have heqH : H.incAtN 1#64 1 = H := by unfold LkHeapMap.incAtN; rw [hnone]
          rwa [heqH] at hinc)
      (fun _ => by unfold lkMkIMaxAux; simp [hlu2Z]; rfl) hm0, fun h => absurd rfl h⟩
  · have hlu2NZ : (lu2 == .zero) = false :=
      beq_false_of_ne fun h => hu2Z ((liveLevelIn_zero_iff_n hwf hu2).1.mpr h)
    fsimp [wpN]; refine ⟨fun h => absurd h hu2Z, fun _ => ?_⟩
    by_cases hu1Z : u1 = 1#64
    · have hlu1Z : lu1 = .zero := (liveLevelIn_zero_iff_n hwf hu1).1.mp hu1Z
      subst hu1Z
      exact ⟨fun _ => hincRet hu2 (by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1Z]) hm0,
        fun h => absurd rfl h⟩
    · have hlu1NZ : lu1 ≠ .zero := fun h => hu1Z ((liveLevelIn_zero_iff_n hwf hu1).1.mpr h)
      have hlu1NZb : (lu1 == .zero) = false := beq_false_of_ne hlu1NZ
      have hand1 := (isTaggedScalar_false_iff_and1_eq u1).mp
        (Bool.eq_false_iff.mpr fun h => hlu1NZ ((liveLevelIn_zero_iff_n hwf hu1).2.mp h))
      refine ⟨fun h => absurd h hu1Z, fun _ => ?_⟩
      refine wp_join_state0 (α := Unit) (fun _ m' => m0 = m' ∧ (lu1 == .succ .zero) = false) ?_ ?_
      · rintro _J _ _ ⟨rfl, hnot1⟩
        refine wpCall hEq <| lkTwoZoneExt_level_eq_le hwf hmpzLe hm0 hu1 hu2 hnb1 hnb2
          fun res m1 hm1 hres => ?_
        rcases hres with rfl | rfl
        · cases hb : (lu1 == lu2) with
          | true =>
            fsimp [wpN]
            exact ⟨fun h => absurd h (by decide), fun _ => ⟨fun _ =>
              hincRet hu1 (by unfold lkMkIMaxAux; simp [hlu2NZ, hlu1NZb, hnot1, hb]) hm1,
              fun h => absurd h (by decide)⟩⟩
          | false =>
            fsimp [wpN]
            refine ⟨fun h => absurd h (by decide), fun _ => ⟨fun h => absurd rfl h, fun _ => ?_⟩⟩
            have hu1L := liveLevelIn_liveObjAt hu1
            refine wpCall hInc <| lkTwoZoneExt_inc_step hm1 hu1L fun m2 hm2 => ?_
            obtain ⟨hs1, hle1⟩ := lkTempStateLe_inc hs hu1L
            have hu2' := liveLevelIn_mono hle1 hu2
            have hu2L := liveLevelIn_liveObjAt hu2'
            refine wpCall hInc <| lkTwoZoneExt_inc_step hm2 hu2L fun m3 hm3 => ?_
            obtain ⟨hs2, hle2⟩ := lkTempStateLe_inc hs1 hu2L
            have hle12 : H ⊆_heap ((H.incAtN u1 1).incAtN u2 1) := LkHeapLe.trans hle1 hle2
            refine wpCall hMkIMax <| lkTempStateLe_mk_bin_step (tag := 3) (seed := 2267#64)
              (Or.inr rfl) hs2 (liveLevelIn_mono hle12 hu1) (liveLevelIn_mono hle12 hu2)
              hExtFr hm3 fun r H' m4 hle' hs' hres' hm4 => ?_
            have hleTot : LkHeapLeOn (LkProtected H0 H T) H H' :=
              lkHeapLeOn_protectedLe_trans hs hle12.to_on hle'
            exact hQ0 r H' m4 hleTot hs' (fun hr0 => by
              have hEqIM : lkMkIMaxAux lu1 lu2 = .imax lu1 lu2 := by
                unfold lkMkIMaxAux; simp [hlu2NZ, hlu1NZb, hnot1, hb]
              rw [hEqIM]; exact (hres' hr0).2.2 rfl rfl) hm4
        · fsimp [wpN]
          exact ⟨fun _ => hQ0 0#64 H m1 (LkHeapLeOn.refl _ H) (by simp [hs])
            (fun h => absurd rfl h) hm1, fun h => absurd rfl h⟩
      · intro J hJ; fsimp [wpN]
        refine ⟨fun _ => wpCall hTag <| lkTwoZoneExt_level_tag hcs hm0 hu1 ?_,
          fun h => absurd hand1 h⟩
        cases lu1 with
        | zero => exact absurd rfl hlu1NZ
        | succ u1' =>
          rcases hu1 with ⟨up1, hc1, hup1⟩
          fsimp [wpN]
          refine ⟨fun _ => wpCall hGet <| lkCtorGetSpec_xfree _ _ _ _ _
            (liveCtor_ctorGet hLH hc1 (i := 0) (v := up1) (by simp) (by decide) rfl ?_),
            fun h => absurd rfl h⟩
          by_cases hup1Z : up1 = 1#64
          · have hu1'Z := (liveLevelIn_zero_iff_n hwf hup1).1.mp hup1Z
            subst hup1Z; fsimp [wpN]
            exact ⟨fun _ => hincRet hu2 (by unfold lkMkIMaxAux; simp [hlu2NZ, hu1'Z]) hm0,
              fun h => absurd rfl h⟩
          · have hnot1 : (LkLevel.succ u1' == .succ .zero) = false := beq_false_of_ne fun h => by
              injection h with h'; exact hup1Z ((liveLevelIn_zero_iff_n hwf hup1).1.mpr h')
            fsimp [wpN]
            exact ⟨fun h => absurd h hup1Z, fun _ => hJ () m0 ⟨rfl, hnot1⟩⟩
        | max _ _ | imax _ _ | param _ | mvar _ =>
          fsimp [wpN]
          exact ⟨(fun h => by cases h), fun _ => hJ () m0 ⟨rfl,
            beq_false_of_ne (fun h => by cases h)⟩⟩


end

#assert_std3 lkTempStateLe_mk_succ_step
#assert_std3 lkTempStateLe_mk_bin_step
#assert_std3 lkLevelAddOffsetLeSpec
#assert_std3 lk_level_add_offset_le_wp
#assert_std3 lkLevelMkIMaxAuxLeSpec
#assert_std3 lk_level_mk_imax_aux_le_wp

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivMpzBoundLeLvlNorm1
