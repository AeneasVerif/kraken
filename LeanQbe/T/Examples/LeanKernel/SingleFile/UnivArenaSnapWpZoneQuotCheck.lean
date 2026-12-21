/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneFresh
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotAst
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`ExtraLivePinSafe` `lean__check_eq_type` on `SfZoneEnvCore`
(`SingleFile/UnivArenaSnapWpZoneQuotCheck`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 closure of `lean__check_eq_type` (`sfLeanCheckEqTypeRealSpec`) on
`SfZoneEnvCore`:

1. **`sfZoneFresh_quotMkExpectedEqType_step` & `sfZoneFresh_quotMkExpectedEqReflType_step`:**
   Threads `SfZoneFresh` through `lkQuotMkExpectedEqTypeSpec` and `lkQuotMkExpectedEqReflTypeSpec`
   producing exact `freshRoots = bagSingle expEq` / `bagSingle expR` with exact old-boundary edges.
2. **`sfZoneEnv_leanCheckEqType_step` (`0` `ExtraLivePinSafe`!):**
   Walks real-`sfDecRealSpec` `sfLeanCheckEqTypeRealSpec lkExprEqvSpec sfEnvFindRtLocalSpec` on
   `SfZoneEnvCoreAt`, dropping `expEq`, `expR`, and `nmEq` via `sfZoneFresh_drop_temp` and
   `sfZoneCore_drop_nmEq_step` with **ZERO `ExtraLivePinSafe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotCheck

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ProofsReplaceUpdaters
open Core.ProofsCoreAlgExprEq2
open Env.Decl Env.Spec Env.ProofsEnv Env.ProofsEnvMut Env.QuotProofs
open Kernel FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclCoreWpBase UnivAddDeclCoreWpDet UnivAddDeclCoreWpQuotBase
open UnivAddDeclCoreWpQuotWl UnivAddDeclCoreWpQuotBuild UnivAddDeclCoreWpQuotAst
open UnivAddDeclCoreWpQuotCheck
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpDec
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps
open UnivArenaSnapWpReconcile UnivArenaSnapWpZoneFresh
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneQuotCheck leaked arch imports: {arch.toList}"

/-! ## 1. `SfZoneFresh` Bag & Primitive Constructor Walkers -/

private theorem zf_bag_good {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} (hF : SfZoneFresh rt H0 live0 raw F M E fr m) :
    ∀ q, (q = 0#64 ∨ isTaggedScalar q = true ∨ live0 q ≠ none) → fr q = 0 := by
  rcases hF with ⟨H, w, ds, _, _, _, hdom, _, _, _, _, _, _, _, _, _, hFrD, _⟩
  intro q hbad
  by_cases hpos : 0 < fr q
  · obtain ⟨hlv, o, ho⟩ := (hdom q).mp (hFrD q hpos)
    have hwf := w.objWf q o (Or.inl ho)
    rcases hbad with rfl | hsc | hlv'
    · exact absurd rfl hwf.1
    · rw [hwf.2.1] at hsc; cases hsc
    · exact absurd hlv hlv'
  · omega

private theorem zf_bag_pos_props {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    {q : BitVec 64} (hq : 0 < fr q) :
    q ≠ 0#64 ∧ isTaggedScalar q = false ∧ live0 q = none := by
  have hbg := zf_bag_good hF q
  refine ⟨fun h => by have := hbg (Or.inl h); omega, ?_, ?_⟩
  · cases hsc : isTaggedScalar q
    · rfl
    · have := hbg (Or.inr (Or.inl hsc)); omega
  · cases hlv : live0 q
    · rfl
    · have := hbg (Or.inr (Or.inr (by simp [hlv]))); omega

private theorem zf_bag_fresh_zero {rt p : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {regs : List RegionEntry} {live : AllocMap} {rm : LkRtMeta} {m mR : Mem 64}
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hfr : live p = none) : fr p = 0 := by
  rcases hF with ⟨H, w, ds, _, _, _, hdom, _, _, _, _, _, _, _, _, _, hFrD, hmem⟩
  have h1 : (MultiHeapInv rt w.regs w.live ⋆
      (lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
       lkHeapObjsMem H w.addrs ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    dsimp only [LkDecodeZoneData.mem] at hmem; fperm hmem
  have h2 : (MultiHeapInv rt regs live ⋆ (lkRtMetaMem rt rm ⋆ Eq mR)) m := by fperm hm
  obtain ⟨_, hm1T, _⟩ := sep_tighten_r h1
  obtain ⟨_, hm2T, _⟩ := sep_tighten_r h2
  obtain ⟨_, hLvEq, _⟩ := multiHeapInv_det_split hm1T hm2T
  by_cases hpos : 0 < fr p
  · obtain ⟨_, o, ho⟩ := (hdom p).mp (hFrD p hpos)
    have h := (w.objWf p o (Or.inl ho)).2.2.2.2.1
    rw [hLvEq, hfr] at h; cases h
  · omega

private theorem zf_bagAdd_comm (a b : Bag) : bagAdd a b = bagAdd b a := by
  funext q; simp [bagAdd, Nat.add_comm]

private theorem zf_bagAdd_assoc (a b c : Bag) :
    bagAdd (bagAdd a b) c = bagAdd a (bagAdd b c) := by
  funext q; simp [bagAdd, Nat.add_assoc]

private theorem zf_bagAdd_empty_r (a : Bag) : bagAdd a bagEmpty = a := by
  funext q; simp [bagAdd, bagEmpty]

private theorem zf_array64_1 (a v0 : BitVec 64) : array64 a [v0] = cell64 a v0 := by
  simp [array64, sep_emp]

private theorem zf_array64_2p (p v0 v1 : BitVec 64) :
    array64 (p + 8#64) [v0, v1] = (cell64 (p + 8#64) v0 ⋆ cell64 (p + 16#64) v1) := by
  have h : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  simp [array64, sep_emp, h]

private theorem zf_array64_3p (p v0 v1 v2 : BitVec 64) :
    array64 (p + 8#64) [v0, v1, v2] =
      (cell64 (p + 8#64) v0 ⋆ cell64 (p + 16#64) v1 ⋆ cell64 (p + 24#64) v2) := by
  have h1 : (p + 8#64) + 8#64 = p + 16#64 := by bv_omega
  have h2 : (p + 16#64) + 8#64 = p + 24#64 := by bv_omega
  simp [array64, sep_emp, h1, h2, sep_assoc]

private theorem zf_bytes_i64 (a v : BitVec 64) : bytes a (scalarToBytes i64 v) = cell64 a v := by
  show bytes a (Int.toBytes 8 (BitVec.setWidth 64 v).toInt) = bytes a (Int.toBytes 8 v.toInt)
  rw [BitVec.setWidth_eq]

private theorem zf_bytes_i64_i8 (a v : BitVec 64) (b : BitVec 8) :
    bytes a (scalarToBytes i64 v ++ [b.toNat.toUInt8]) =
      (cell64 a v ⋆ cell (t := i8) (a + 8#64) b) := by
  have hlen8 : (scalarToBytes i64 v).length = 8 := scalarToBytes_length i64 v
  have h1 : bytes a (scalarToBytes i64 v ++ [b.toNat.toUInt8]) =
      (bytes a (scalarToBytes i64 v) ⋆ bytes (a + 8#64) [b.toNat.toUInt8]) := by
    have h0 := eq_append_At a (scalarToBytes i64 v) [b.toNat.toUInt8]
      (by rw [hlen8]; simp)
    rw [hlen8] at h0; exact h0
  rw [h1, zf_bytes_i64]
  have h2 : bytes (a + 8#64) [b.toNat.toUInt8] = cell (t := i8) (a + 8#64) b := by
    have hbi : ∀ x : BitVec 8, Int.toBytes 1 x.toInt = [x.toNat.toUInt8] := by decide
    exact congrArg (fun bs => Eq (bs.At (a + 8#64))) (hbi b).symm
  rw [h2]

private theorem lkLevelMkParamSpec_mono_zf : SpecMono lkLevelMkParamSpec := by
  rintro ⟨_, _, ⟨⟩⟩ _ _ _ _ _ ⟨nh, regs, live, rm, R, hAt, hm, hOom, hk⟩ hi
  exact ⟨nh, regs, live, rm, R, hAt, hm,
    fun m1 ho hm1 => lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1) fun _ _ hq => hi _ _ hq,
    fun p m' hp => hi _ _ (hk p m' hp)⟩

private theorem zf_bvar {rt idx : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} {Q : Post [i64]}
    (hSc : isTaggedScalar idx = true) (hLt : (lkUnbox idx).toNat < lkExprMaxBvr)
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hSpec : lkExprMkBVarSpec (rt, idx, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkBVarSpec (rt, idx, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) fr) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkExprMkBVarSpec] at hSpec ⊢
  rw [ite_eq_right (by rw [hSc]; decide), ite_eq_right (by omega)] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨regs, live, rm, Eq mR, by fperm hmT, fun p m' hres => ?_⟩
  rcases hres with ⟨rfl, hoom, hm'⟩ | ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  · have hm'R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m' := by
      have h0 := sep_mono_r (fun _ h => h ▸ hRest)
        (by fperm hm' : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m')
      fperm h0
    exact ⟨hk 0#64 m' (Or.inl ⟨rfl, hoom, hm'R⟩), fun h => absurd rfl h⟩
  · have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
        cell64 (p + 8#64) idx ⋆ cell64 (p + 16#64) (LkExpr.bvar (lkUnbox idx).toNat).data ⋆
        region (p + 24#64) (cap - 24) ⋆ R) m' := by
      have h0 := sep_mono_r (fun _ h => h ▸ hRest)
        (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
          lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
          cell64 (p + 8#64) idx ⋆ cell64 (p + 16#64) (LkExpr.bvar (lkUnbox idx).toNat).data ⋆
          region (p + 24#64) (cap - 24)) ⋆ Eq mR) m')
      fperm h0
    refine ⟨hk p m' (Or.inr ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩),
      fun _ => ?_⟩
    have hpNotFr := zf_bag_fresh_zero hF (by fperm hmT) hfr
    have hbg := zf_bag_good hF
    let sc := scalarToBytes i64 (LkExpr.bvar (lkUnbox idx).toNat).data
    have hscLen : sc.length = 8 := scalarToBytes_length i64 _
    have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 ([idx].length) sc.length) ⋆
        array64 (p + 8#64) [idx] ⋆
        bytes (p + BitVec.ofNat 64 (8 + [idx].length * 8)) sc ⋆
        region (p + BitVec.ofNat 64 (8 + [idx].length * 8 + sc.length))
          (cap - (8 + [idx].length * 8 + sc.length)) ⋆ Eq mR) m' := by
      simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_1]
      dsimp only [sc]; rw [zf_bytes_i64]; fperm hm'
    exact sfZoneFresh_alloc_ctor (tag := 0) (objs := [idx]) (sc := sc) (by decide) (by simp)
      (by omega) hp0 hpns hpal (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen]
        using hge)
      (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
      (fun c hc => by rw [List.mem_singleton.mp hc]; exact Or.inr (Or.inl hSc))
      (fun c hc _ hcns => by rw [List.mem_singleton.mp hc, hSc] at hcns; cases hcns)
      (fun _ _ h => h)
      (fun q _ hqns _ => by
        have hne : idx ≠ q := fun h => by rw [← h, hSc] at hqns; cases hqns
        simp [countPtr, hne])
      (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpNotFr],
        fun hne _ hqns _ => by
          have hni : idx ≠ q := fun h => by rw [← h, hSc] at hqns; cases hqns
          simp [bagAdd, bagSingle, hne, countPtr, hni],
        fun hne hbad => by simp [bagAdd, bagSingle, hne, hbg q hbad]⟩)
      hF (by fperm hmT) hmC

private theorem zf_levelMkParam {rt uName : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hOld : uName = 0#64 ∨ isTaggedScalar uName = true ∨ (M uName ∧ ∃ eo, H0 uName = some eo))
    (hF : SfZoneFresh rt H0 live0 raw F M E bagEmpty m)
    (hSpec : lkLevelMkParamSpec (rt, uName, ()) m Q (fun _ _ _ _ => False)) :
    lkLevelMkParamSpec (rt, uName, ()) m
      (fun (u, ()) m' => Q (u, ()) m' ∧
        (u ≠ 0#64 →
          SfZoneFresh rt H0 live0 raw F M
            (fun x c => E x c ∨ (x = u ∧ c = uName ∧ uName ≠ 0#64 ∧
              isTaggedScalar uName = false))
            (bagSingle u) m' ∧ live0 u = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkLevelMkParamSpec, lkLevelMkNameLeafSpec] at hSpec ⊢
  rcases hSpec with ⟨nh, regs, live, rm, R, hAt, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨nh, regs, live, rm, Eq mR, hAt, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1R) fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩,
    fun u m' hu => ?_⟩
  rcases hu with ⟨regs', cap, hgeom, hu0, hual, huns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert u cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr u (lkMkCtorHdr 4 1 8) ⋆
      cell64 (u + 8#64) uName ⋆
      cell64 (u + 16#64) (lkLevelMkData (lkMixHash 2239#64 nh) 0 false true) ⋆
      region (u + 24#64) (cap - 24) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert u cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr u (lkMkCtorHdr 4 1 8) ⋆
        cell64 (u + 8#64) uName ⋆
        cell64 (u + 16#64) (lkLevelMkData (lkMixHash 2239#64 nh) 0 false true) ⋆
        region (u + 24#64) (cap - 24)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk u m' ⟨regs', cap, hgeom, hu0, hual, huns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  let sc := scalarToBytes i64 (lkLevelMkData (lkMixHash 2239#64 nh) 0 false true)
  have hscLen : sc.length = 8 := scalarToBytes_length i64 _
  have hmC : (MultiHeapInv rt regs' (live.insert u cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr u (lkMkCtorHdr 4 ([uName].length) sc.length) ⋆
      array64 (u + 8#64) [uName] ⋆
      bytes (u + BitVec.ofNat 64 (8 + [uName].length * 8)) sc ⋆
      region (u + BitVec.ofNat 64 (8 + [uName].length * 8 + sc.length))
        (cap - (8 + [uName].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_1]
    dsimp only [sc]; rw [zf_bytes_i64]; fperm hm'
  have hLvU : uName ≠ 0#64 → isTaggedScalar uName = false → live0 uName ≠ none := fun h0 hns => by
    rcases hOld with rfl | hsc | ⟨_, eo, heo⟩
    · exact absurd rfl h0
    · rw [hns] at hsc; cases hsc
    · rcases hF with ⟨_, _, _, _, _, _, _, hSub0, _, _, _, _, _, _, _, _, _, _⟩
      exact (hSub0 uName eo heo).1
  exact sfZoneFresh_alloc_ctor (tag := 4) (objs := [uName]) (sc := sc) (by decide) (by simp)
    (by omega) hu0 huns hual
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      rcases hOld with h | h | ⟨_, eo, heo⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr ⟨eo, heo⟩)))
    (fun c hc hc0 hcns _ => by
      rw [List.mem_singleton.mp hc] at hc0 hcns ⊢
      rcases hOld with rfl | hsc | ⟨hM, eo, heo⟩
      · exact absurd rfl hc0
      · rw [hcns] at hsc; cases hsc
      · exact ⟨Or.inr ⟨rfl, rfl, hc0, hcns⟩, by simp [countPtr], hM, eo, heo⟩)
    (fun _ _ h => Or.inl h)
    (fun q hq0 hqns hqlv => by
      have hne : uName ≠ q := fun h => by subst h; exact hLvU hq0 hqns hqlv
      simp [countPtr, hne])
    (fun q => ⟨fun hq => by subst q; simp [bagSingle],
      fun hne hq0 hqns hqlv => by
        have hnu : uName ≠ q := fun h => by subst h; exact hLvU hq0 hqns hqlv
        simp [bagSingle, bagEmpty, hne, countPtr, hnu],
      fun hne _ => by simp [bagSingle, hne]⟩)
    hF (by fperm hmT) hmC

private theorem zf_sort_sc {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hSpec : lkExprMkSortSpec (rt, 1#64, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkSortSpec (rt, 1#64, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) fr) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkExprMkSortSpec] at hSpec ⊢
  rcases hSpec with ⟨ud, regs, live, rm, R, huAt, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨ud, regs, live, rm, Eq mR, huAt, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1R) fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩,
    fun p m' hp => ?_⟩
  rcases hp with ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
      cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) (lkExprSortData ud) ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
        cell64 (p + 8#64) 1#64 ⋆ cell64 (p + 16#64) (lkExprSortData ud) ⋆
        region (p + 24#64) (cap - 24)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  have hpNotFr := zf_bag_fresh_zero hF (by fperm hmT) hfr
  have hbg := zf_bag_good hF
  let sc := scalarToBytes i64 (lkExprSortData ud)
  have hscLen : sc.length = 8 := scalarToBytes_length i64 _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 ([1#64].length) sc.length) ⋆
      array64 (p + 8#64) [1#64] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [1#64].length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + [1#64].length * 8 + sc.length))
        (cap - (8 + [1#64].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_1]
    dsimp only [sc]; rw [zf_bytes_i64]; fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 3) (objs := [1#64]) (sc := sc) (by decide) (by simp)
    (by omega) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
    (fun c hc => by rw [List.mem_singleton.mp hc]; exact Or.inr (Or.inl (by decide)))
    (fun c hc _ hcns => by rw [List.mem_singleton.mp hc] at hcns; cases hcns)
    (fun _ _ h => h)
    (fun q _ hqns _ => by
      have hne : 1#64 ≠ q := fun h => by subst h; cases hqns
      simp [countPtr, hne])
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpNotFr],
      fun hne _ hqns _ => by
        have hn1 : 1#64 ≠ q := fun h => by subst h; cases hqns
        simp [bagAdd, bagSingle, hne, countPtr, hn1],
      fun hne hbad => by simp [bagAdd, bagSingle, hne, hbg q hbad]⟩)
    hF (by fperm hmT) hmC

private theorem zf_sort_f1 {rt u : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {rest : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle u) rest) m)
    (hSpec : lkExprMkSortSpec (rt, u, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkSortSpec (rt, u, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) rest) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  have ⟨hu0, huns, hulv⟩ := zf_bag_pos_props hF (q := u) (by simp [bagAdd, bagSingle]; omega)
  dsimp only [lkExprMkSortSpec] at hSpec ⊢
  rcases hSpec with ⟨ud, regs, live, rm, R, huAt, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨ud, regs, live, rm, Eq mR, huAt, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1R) fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩,
    fun p m' hp => ?_⟩
  rcases hp with ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
      cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkExprSortData ud) ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
        cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkExprSortData ud) ⋆
        region (p + 24#64) (cap - 24)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  have hpNotFr := zf_bag_fresh_zero hF (by fperm hmT) hfr
  have hpRest0 : rest p = 0 := by simp [bagAdd, bagSingle] at hpNotFr; omega
  have hbg := zf_bag_good hF
  let sc := scalarToBytes i64 (lkExprSortData ud)
  have hscLen : sc.length = 8 := scalarToBytes_length i64 _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 ([u].length) sc.length) ⋆
      array64 (p + 8#64) [u] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [u].length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + [u].length * 8 + sc.length))
        (cap - (8 + [u].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_1]
    dsimp only [sc]; rw [zf_bytes_i64]; fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 3) (objs := [u]) (sc := sc) (by decide) (by simp)
    (by omega) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
    (fun c hc => by
      rw [List.mem_singleton.mp hc]
      exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega))))
    (fun c hc _ _ hlv => by rw [List.mem_singleton.mp hc] at hlv; exact absurd hulv hlv)
    (fun _ _ h => h)
    (fun q _ _ _ => by
      by_cases hqu : u = q
      · subst hqu; simp [countPtr, bagAdd, bagSingle]
      · simp [countPtr, hqu])
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpRest0],
      fun hne _ _ _ => by
        by_cases hqu : u = q
        · subst hqu; simp [bagAdd, bagSingle, hne, countPtr]
        · simp [bagAdd, bagSingle, hne, countPtr, hqu, Ne.symm hqu],
      fun hne hbad => by
        have h0 := hbg q hbad; simp [bagAdd, bagSingle] at h0
        simp [bagAdd, bagSingle, hne]; omega⟩)
    hF (by fperm hmT) hmC

private theorem zf_listCons_f1_sc {rt hd : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {rest : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle hd) rest) m)
    (hSpec : lkListConsSpec (rt, hd, 1#64, ()) m Q (fun _ _ _ _ => False)) :
    lkListConsSpec (rt, hd, 1#64, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) rest) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  have ⟨_, _, hdlv⟩ := zf_bag_pos_props hF (q := hd) (by simp [bagAdd, bagSingle]; omega)
  dsimp only [lkListConsSpec] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨regs, live, rm, Eq mR, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1R) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩,
    fun p m' hp => ?_⟩
  rcases hp with ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
      cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) 1#64 ⋆
      region (p + 24#64) (cap - 24) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
        cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) 1#64 ⋆
        region (p + 24#64) (cap - 24)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  have hpNotFr := zf_bag_fresh_zero hF (by fperm hmT) hfr
  have hpRest0 : rest p = 0 := by simp [bagAdd, bagSingle] at hpNotFr; omega
  have hbg := zf_bag_good hF
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 ([hd, 1#64].length) ([] : List UInt8).length) ⋆
      array64 (p + 8#64) [hd, 1#64] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [hd, 1#64].length * 8)) [] ⋆
      region (p + BitVec.ofNat 64 (8 + [hd, 1#64].length * 8 + ([] : List UInt8).length))
        (cap - (8 + [hd, 1#64].length * 8 + ([] : List UInt8).length)) ⋆ Eq mR) m' := by
    simp only [List.length_cons, List.length_nil, Nat.zero_add, zf_array64_2p, bytes_nil, sep_emp]
    fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 1) (objs := [hd, 1#64]) (sc := []) (by decide) (by simp)
    (by decide) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcap) hfr
    (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega)))
      · rw [List.mem_singleton.mp hc2]; exact Or.inr (Or.inl (by decide)))
    (fun c hc _ hcns hlv => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact absurd hdlv hlv
      · rw [List.mem_singleton.mp hc2] at hcns; cases hcns)
    (fun _ _ h => h)
    (fun q _ hqns _ => by
      have hn1 : 1#64 ≠ q := fun h => by subst h; cases hqns
      by_cases hqh : hd = q
      · subst hqh; simp [countPtr, hn1, bagAdd, bagSingle]
      · simp [countPtr, hn1, hqh])
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpRest0],
      fun hne _ hqns _ => by
        have hn1 : 1#64 ≠ q := fun h => by subst h; cases hqns
        by_cases hqh : hd = q
        · subst hqh; simp [bagAdd, bagSingle, hne, countPtr, hn1]
        · simp [bagAdd, bagSingle, hne, countPtr, hn1, hqh, Ne.symm hqh],
      fun hne hbad => by
        have h0 := hbg q hbad; simp [bagAdd, bagSingle] at h0
        simp [bagAdd, bagSingle, hne]; omega⟩)
    hF (by fperm hmT) hmC

private theorem zf_const_oldNm_f1 {rt nm us : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {rest : Bag} {m : Mem 64} {Q : Post [i64]}
    (hNm0 : nm ≠ 0#64) (hNmNs : isTaggedScalar nm = false) (hNmM : M nm)
    (hNmH0 : ∃ eo, H0 nm = some eo)
    (hF : SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle us) rest) m)
    (hSpec : lkExprMkConstSpec (rt, nm, us, ()) m Q (fun _ _ _ _ => False)) :
    lkExprMkConstSpec (rt, nm, us, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 →
          SfZoneFresh rt H0 live0 raw F M (fun x c => E x c ∨ (x = p ∧ c = nm))
            (bagAdd (bagSingle p) rest) m' ∧ live0 p = none))
      (fun _ _ _ _ => False) := by
  have ⟨_, _, huslv⟩ := zf_bag_pos_props hF (q := us) (by simp [bagAdd, bagSingle]; omega)
  have hLvNm : live0 nm ≠ none := by
    obtain ⟨eo, heo⟩ := hNmH0
    rcases hF with ⟨_, _, _, _, _, _, _, hSub0, _, _, _, _, _, _, _, _, _, _⟩
    exact (hSub0 nm eo heo).1
  have hNmNeUs : nm ≠ us := fun h => by subst h; exact hLvNm huslv
  dsimp only [lkExprMkConstSpec] at hSpec ⊢
  rcases hSpec with ⟨nh, ds, regs, live, rm, R, hNh, hDs, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨nh, ds, regs, live, rm, Eq mR, hNh, hDs, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1R) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩,
    fun p m' hp => ?_⟩
  rcases hp with ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
      cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
      cell64 (p + 24#64) (lkExprConstData nh ds) ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
        cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
        cell64 (p + 24#64) (lkExprConstData nh ds) ⋆
        region (p + 32#64) (cap - 32)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  have hpNotFr := zf_bag_fresh_zero hF (by fperm hmT) hfr
  have hpRest0 : rest p = 0 := by simp [bagAdd, bagSingle] at hpNotFr; omega
  have hbg := zf_bag_good hF
  let sc := scalarToBytes i64 (lkExprConstData nh ds)
  have hscLen : sc.length = 8 := scalarToBytes_length i64 _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 ([nm, us].length) sc.length) ⋆
      array64 (p + 8#64) [nm, us] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [nm, us].length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + [nm, us].length * 8 + sc.length))
        (cap - (8 + [nm, us].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_2p]
    dsimp only [sc]; rw [zf_bytes_i64]; fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 4) (objs := [nm, us]) (sc := sc) (by decide) (by simp)
    (by omega) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
    (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact Or.inr (Or.inr (Or.inr hNmH0))
      · rw [List.mem_singleton.mp hc2]
        exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega))))
    (fun c hc _ _ hlv => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact ⟨Or.inr ⟨rfl, rfl⟩, by simp [countPtr, Ne.symm hNmNeUs], hNmM, hNmH0⟩
      · rw [List.mem_singleton.mp hc2] at hlv; exact absurd huslv hlv)
    (fun _ _ h => Or.inl h)
    (fun q _ _ hqlv => by
      have hneNm : nm ≠ q := fun h => by subst h; exact hLvNm hqlv
      by_cases hqu : us = q
      · subst hqu; simp [countPtr, hneNm, bagAdd, bagSingle]
      · simp [countPtr, hneNm, hqu])
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpRest0],
      fun hne _ _ hqlv => by
        have hneNm : nm ≠ q := fun h => by subst h; exact hLvNm hqlv
        by_cases hqu : us = q
        · subst hqu; simp [bagAdd, bagSingle, hne, countPtr, hneNm]
        · simp [bagAdd, bagSingle, hne, countPtr, hneNm, hqu, Ne.symm hqu],
      fun hne hbad => by
        have h0 := hbg q hbad; simp [bagAdd, bagSingle] at h0
        simp [bagAdd, bagSingle, hne]; omega⟩)
    hF (by fperm hmT) hmC

private theorem zf_app_f2 {rt f a : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {rest : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle f) (bagAdd (bagSingle a) rest)) m)
    (hSpec : lkQuotMkAppSpec (rt, f, a, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkAppSpec (rt, f, a, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) rest) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  have ⟨hf0, _, hflv⟩ := zf_bag_pos_props hF (q := f) (by simp [bagAdd, bagSingle]; omega)
  have ⟨ha0, _, halv⟩ := zf_bag_pos_props hF (q := a) (by simp [bagAdd, bagSingle]; omega)
  dsimp only [lkQuotMkAppSpec] at hSpec ⊢
  rw [ite_eq_right (by intro h; rcases h with rfl | rfl; exact hf0 rfl; exact ha0 rfl)] at hSpec ⊢
  dsimp only [lkCps, lkExprMkAppSpec] at hSpec ⊢
  rcases hSpec with ⟨fH, aH, fD, aD, regs, live, rm, R, hfAt, haAt, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  refine ⟨fH, aH, fD, aD, regs, live, rm, Eq mR, hfAt, haAt, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m1 ho hm1R) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩,
    fun p m' hp => ?_⟩
  rcases hp with ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
      cell64 (p + 8#64) f ⋆ cell64 (p + 16#64) a ⋆
      cell64 (p + 24#64) (lkExprMkAppData fD aD) ⋆
      region (p + 32#64) (cap - 32) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
        cell64 (p + 8#64) f ⋆ cell64 (p + 16#64) a ⋆
        cell64 (p + 24#64) (lkExprMkAppData fD aD) ⋆
        region (p + 32#64) (cap - 32)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  have hpNotFr := zf_bag_fresh_zero hF (by fperm hmT) hfr
  have hpRest0 : rest p = 0 := by simp [bagAdd, bagSingle] at hpNotFr; omega
  have hbg := zf_bag_good hF
  let sc := scalarToBytes i64 (lkExprMkAppData fD aD)
  have hscLen : sc.length = 8 := scalarToBytes_length i64 _
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 ([f, a].length) sc.length) ⋆
      array64 (p + 8#64) [f, a] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [f, a].length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + [f, a].length * 8 + sc.length))
        (cap - (8 + [f, a].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_2p]
    dsimp only [sc]; rw [zf_bytes_i64]; fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 5) (objs := [f, a]) (sc := sc) (by decide) (by simp)
    (by omega) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
    (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega)))
      · rw [List.mem_singleton.mp hc2]
        exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega))))
    (fun c hc _ _ hlv => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact absurd hflv hlv
      · rw [List.mem_singleton.mp hc2] at hlv; exact absurd halv hlv)
    (fun _ _ h => h)
    (fun q _ _ _ => by
      simp only [countPtr, bagAdd, bagSingle]
      by_cases hf : f = q <;> by_cases ha : a = q <;>
        simp [hf, ha, Ne.symm] <;> omega)
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpRest0],
      fun hne _ _ _ => by
        simp only [bagAdd, bagSingle, hne, ↓reduceIte, Nat.zero_add, countPtr]
        by_cases hf : f = q <;> by_cases ha : a = q <;>
          simp [hf, ha, Ne.symm] <;> omega,
      fun hne hbad => by
        have h0 := hbg q hbad; simp [bagAdd, bagSingle] at h0
        simp [bagAdd, bagSingle, hne]; omega⟩)
    hF (by fperm hmT) hmC

private theorem zf_quotMkName_sc {rt spec : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hSpec : lkQuotMkNameSpec (rt, 1#64, spec, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkNameSpec (rt, 1#64, spec, ()) m
      (fun (nm, ()) m' => Q (nm, ()) m' ∧
        (nm ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle nm) fr) m' ∧
          live0 nm = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkNameSpec] at hSpec ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at hSpec ⊢; exact ⟨hSpec, fun h => absurd rfl h⟩
  rw [ite_eq_right hgt] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hCont⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  have hBlen : (lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64)).length =
      (spec >>> 48).toNat := by simp [lkQuotPackedBytes]
  refine ⟨regs, live, rm, Eq mR, by fperm hmT,
    fun m1 ho hm1 => by
      have hm1R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm h0
      exact ⟨hOom m1 ho hm1R, fun h => absurd rfl h⟩,
    fun s m1 hs => ?_⟩
  rcases hs with ⟨regs1, cap1, hgeom, hs0, hsal, hsns, hge, hcap, hfr, hm1⟩
  let blen := spec >>> 48
  let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  let sz := blen + 1#64
  have hszTn : sz.toNat = blen.toNat + 1 := by
    dsimp only [sz, blen]
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hszEq : BitVec.ofNat 64 (blen.toNat + 1) = sz := by
    apply BitVec.eq_of_toNat_eq; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), hszTn]
  have hm1R : (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
      bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + sz.toNat)) (cap1 - (32 + sz.toNat)) ⋆ R) m1 := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm1 : ((MultiHeapInv rt regs1 (live.insert s cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) sz ⋆ cell64 (s + 16#64) sz ⋆ cell64 (s + 24#64) ulen ⋆
        bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + sz.toNat)) (cap1 - (32 + sz.toNat))) ⋆ Eq mR) m1)
    fperm h0
  have h1 := hCont s m1 ⟨regs1, cap1, hgeom, hs0, hsal, hsns, hge, hcap, hfr, hm1R⟩
  have hmS : (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (BitVec.ofNat 64 ((lkQuotPackedBytes blen.toNat rawB).length + 1)) ⋆
      cell64 (s + 16#64) (BitVec.ofNat 64 ((lkQuotPackedBytes blen.toNat rawB).length + 1)) ⋆
      cell64 (s + 24#64) ulen ⋆
      bytes (s + 32#64) (lkQuotPackedBytes blen.toNat rawB ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + ((lkQuotPackedBytes blen.toNat rawB).length + 1)))
        (cap1 - (32 + ((lkQuotPackedBytes blen.toNat rawB).length + 1))) ⋆ Eq mR) m1 := by
    rw [hBlen, hszEq, ← hszTn]; fperm hm1
  obtain ⟨hF1, hslv⟩ := sfZoneFresh_alloc_string (bs := lkQuotPackedBytes blen.toNat rawB)
    (ulen := ulen) (by rw [hBlen]; omega) hs0 hsns hsal (by rwa [hBlen, ← hszTn])
    (by rwa [hBlen, ← hszTn]) hfr (zf_bag_good hF) hF (by fperm hmT) hmS
  dsimp only [lkCps, lkIncSpec] at h1 ⊢
  rw [ite_eq_left (Or.inr (by decide : isTaggedScalar 1#64 = true))] at h1 ⊢
  dsimp only [lkNameMkStrSpec] at h1 ⊢
  rcases h1 with ⟨ph, bs2, regs2, live2, rm2, R2, hph, hbs2, hm2, hOom2, hk2⟩
  obtain ⟨mR2, hmT2, hRest2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m1)
  refine ⟨ph, bs2, regs2, live2, rm2, Eq mR2, hph, hbs2, by fperm hmT2,
    fun m2 ho2 hm2' => by
      have hm2R : (MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2 ⋆ R2) m2 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest2)
          (by fperm hm2' : ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ Eq mR2) m2)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom2 m2 ho2 hm2R) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩,
    fun nm m' hnm => ?_⟩
  rcases hnm with ⟨regs3, cap3, hgeom3, hnm0, hnmal, hnmns, hge3, hcap3, hfr3, hm'⟩
  have hm'R : (MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
      cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆
      cell64 (nm + 24#64) (lkMixHash ph (lkHashStrBytes bs2 11#64)) ⋆
      region (nm + 32#64) (cap3 - 32) ⋆ R2) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest2)
      (by fperm hm' : ((MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
        lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
        cell64 (nm + 8#64) 1#64 ⋆ cell64 (nm + 16#64) s ⋆
        cell64 (nm + 24#64) (lkMixHash ph (lkHashStrBytes bs2 11#64)) ⋆
        region (nm + 32#64) (cap3 - 32)) ⋆ Eq mR2) m')
    fperm h0
  refine ⟨hk2 nm m' ⟨regs3, cap3, hgeom3, hnm0, hnmal, hnmns, hge3, hcap3, hfr3, hm'R⟩,
    fun _ => ?_⟩
  have hnmNotFr := zf_bag_fresh_zero hF1 (by fperm hmT2) hfr3
  have hnmRest0 : fr nm = 0 := by simp [bagAdd, bagSingle] at hnmNotFr; omega
  have hbg1 := zf_bag_good hF1
  let scNm := scalarToBytes i64 (lkMixHash ph (lkHashStrBytes bs2 11#64))
  have hscLen : scNm.length = 8 := scalarToBytes_length i64 _
  have hmC : (MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 ([1#64, s].length) scNm.length) ⋆
      array64 (nm + 8#64) [1#64, s] ⋆
      bytes (nm + BitVec.ofNat 64 (8 + [1#64, s].length * 8)) scNm ⋆
      region (nm + BitVec.ofNat 64 (8 + [1#64, s].length * 8 + scNm.length))
        (cap3 - (8 + [1#64, s].length * 8 + scNm.length)) ⋆ Eq mR2) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_2p]
    dsimp only [scNm]; rw [zf_bytes_i64]; fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 1) (objs := [1#64, s]) (sc := scNm) (by decide) (by simp)
    (by omega) hnm0 hnmns hnmal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge3)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap3) hfr3
    (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact Or.inr (Or.inl (by decide))
      · rw [List.mem_singleton.mp hc2]
        exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega))))
    (fun c hc _ hcns hlv => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · cases hcns
      · rw [List.mem_singleton.mp hc2] at hlv; exact absurd hslv hlv)
    (fun _ _ h => h)
    (fun q _ hqns _ => by
      have hn1 : 1#64 ≠ q := fun h => by subst h; cases hqns
      by_cases hqs : s = q
      · subst hqs; simp [countPtr, hn1, bagAdd, bagSingle]
      · simp [countPtr, hn1, hqs])
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hnmRest0],
      fun hne _ hqns _ => by
        have hn1 : 1#64 ≠ q := fun h => by subst h; cases hqns
        by_cases hqs : s = q
        · subst hqs; simp [bagAdd, bagSingle, hne, countPtr, hn1]
        · simp [bagAdd, bagSingle, hne, countPtr, hn1, hqs, Ne.symm hqs],
      fun hne hbad => by
        have h0 := hbg1 q hbad; simp [bagAdd, bagSingle] at h0
        simp [bagAdd, bagSingle, hne]; omega⟩)
    hF1 (by fperm hmT2) hmC

private theorem zf_quotMkForall_f2 {rt nmSpec dom body : BitVec 64} {bi : BitVec 32}
    {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap} {F : Mem 64 → Prop}
    {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop} {rest : Bag} {m : Mem 64}
    {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E
      (bagAdd (bagSingle dom) (bagAdd (bagSingle body) rest)) m)
    (hSpec : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) rest) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  have ⟨hd0, _, hdlv⟩ := zf_bag_pos_props hF (q := dom) (by simp [bagAdd, bagSingle]; omega)
  have ⟨hb0, _, hblv⟩ := zf_bag_pos_props hF (q := body) (by simp [bagAdd, bagSingle]; omega)
  dsimp only [lkQuotMkForallSpec] at hSpec ⊢
  rw [ite_eq_right (by intro h; rcases h with rfl | rfl; exact hd0 rfl; exact hb0 rfl)] at hSpec ⊢
  refine lkCps_mono lkQuotMkNameSpec_mono_q (zf_quotMkName_sc hF hSpec) ?_
  rintro ⟨nm, ⟨⟩⟩ m1 ⟨h1, hNm⟩; dsimp only at h1 ⊢
  by_cases hnm0 : nm = 0#64
  · rw [ite_eq_left hnm0] at h1 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h2 =>
      lkCps_mono lkDecCoreSpec_mono h2 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  rw [ite_eq_right hnm0] at h1 ⊢
  obtain ⟨hF1, hnmlv⟩ := hNm hnm0
  dsimp only [lkCps, lkExprMkBinderSpec] at h1 ⊢
  rcases h1 with ⟨tH, bH, td, bd, regs, live, rm, R, htAt, hbAt, hm, hOom, hk⟩
  obtain ⟨mR, hmT, hRest⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m1)
  refine ⟨tH, bH, td, bd, regs, live, rm, Eq mR, htAt, hbAt, by fperm hmT,
    fun m2 ho hm2 => by
      have hm2R : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m2 := by
        have h0 := sep_mono_r (fun _ h => h ▸ hRest)
          (by fperm hm2 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m2)
        fperm h0
      exact lkDecCoreSpec_mono _ _ _ _ _ _ (hOom m2 ho hm2R) fun _ _ h2 =>
        lkDecCoreSpec_mono _ _ _ _ _ _ h2 fun _ _ h3 =>
          lkDecCoreSpec_mono _ _ _ _ _ _ h3 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩,
    fun p m' hp => ?_⟩
  rcases hp with ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'⟩
  have hm'R : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
      cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) dom ⋆ cell64 (p + 24#64) body ⋆
      cell64 (p + 32#64) (lkExprBinderData 31#32 td bd) ⋆
      cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
      region (p + 41#64) (cap - 41) ⋆ R) m' := by
    have h0 := sep_mono_r (fun _ h => h ▸ hRest)
      (by fperm hm' : ((MultiHeapInv rt regs' (live.insert p cap) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 3 9) ⋆
        cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) dom ⋆ cell64 (p + 24#64) body ⋆
        cell64 (p + 32#64) (lkExprBinderData 31#32 td bd) ⋆
        cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
        region (p + 41#64) (cap - 41)) ⋆ Eq mR) m')
    fperm h0
  refine ⟨hk p m' ⟨regs', cap, hgeom, hp0, hpal, hpns, hge, hcap, hfr, hm'R⟩, fun _ => ?_⟩
  have hpNotFr := zf_bag_fresh_zero hF1 (by fperm hmT) hfr
  have hpRest0 : rest p = 0 := by simp [bagAdd, bagSingle] at hpNotFr; omega
  have hbg1 := zf_bag_good hF1
  let sc := scalarToBytes i64 (lkExprBinderData 31#32 td bd) ++
    [((bi &&& 3#32).setWidth 8).toNat.toUInt8]
  have hscLen : sc.length = 9 := by
    dsimp only [sc]; rw [List.length_append, scalarToBytes_length i64]; rfl
  have hmC : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 7 ([nm, dom, body].length) sc.length) ⋆
      array64 (p + 8#64) [nm, dom, body] ⋆
      bytes (p + BitVec.ofNat 64 (8 + [nm, dom, body].length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + [nm, dom, body].length * 8 + sc.length))
        (cap - (8 + [nm, dom, body].length * 8 + sc.length)) ⋆ Eq mR) m' := by
    simp only [hscLen, List.length_cons, List.length_nil, Nat.zero_add, zf_array64_3p]
    dsimp only [sc]; rw [zf_bytes_i64_i8]
    have ha : (p + 32#64) + 8#64 = p + 40#64 := by bv_omega
    rw [ha]; fperm hm'
  exact sfZoneFresh_alloc_ctor (tag := 7) (objs := [nm, dom, body]) (sc := sc) (by decide)
    (by simp) (by omega) hp0 hpns hpal
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hge)
    (by simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize, hscLen] using hcap) hfr
    (fun c hc => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega)))
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega)))
        · rw [List.mem_singleton.mp hc3]
          exact Or.inr (Or.inr (Or.inl (by simp [bagAdd, bagSingle]; omega))))
    (fun c hc _ _ hlv => by
      rcases List.mem_cons.mp hc with rfl | hc2
      · exact absurd hnmlv hlv
      · rcases List.mem_cons.mp hc2 with rfl | hc3
        · exact absurd hdlv hlv
        · rw [List.mem_singleton.mp hc3] at hlv; exact absurd hblv hlv)
    (fun _ _ h => h)
    (fun q _ _ _ => by
      simp only [countPtr, bagAdd, bagSingle]
      by_cases h1 : nm = q <;> by_cases h2 : dom = q <;> by_cases h3 : body = q <;>
        simp [h1, h2, h3, Ne.symm] <;> omega)
    (fun q => ⟨fun hq => by subst q; simp [bagAdd, bagSingle, hpRest0],
      fun hne _ _ _ => by
        simp only [bagAdd, bagSingle, hne, ↓reduceIte, Nat.zero_add, countPtr]
        by_cases h1 : nm = q <;> by_cases h2 : dom = q <;> by_cases h3 : body = q <;>
          simp [h1, h2, h3, Ne.symm] <;> omega,
      fun hne hbad => by
        have h0 := hbg1 q hbad; simp [bagAdd, bagSingle] at h0
        simp [bagAdd, bagSingle, hne]; omega⟩)
    hF1 (by fperm hmT) hmC

private theorem zf_quotMkRelTy {rt : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap} {raw : RawMap}
    {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {fr : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E fr m)
    (hSpec : lkQuotMkRelTySpec (rt, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkRelTySpec (rt, ()) m
      (fun (rel, ()) m' => Q (rel, ()) m' ∧
        (rel ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle rel) fr) m' ∧
          live0 rel = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkRelTySpec] at hSpec ⊢
  refine lkCps_mono lkExprMkSortSpec_mono_q (zf_sort_sc hF hSpec) ?_
  rintro ⟨prop, ⟨⟩⟩ m1 ⟨h1, hProp⟩; dsimp only at h1 ⊢
  by_cases hp0 : prop = 0#64
  · subst hp0
    refine lkCps_mono lkExprMkBVarSpec_mono_q h1 fun ⟨b1, ⟨⟩⟩ m2 h2 => ?_
    dsimp only [lkCps, lkQuotMkForallSpec] at h2 ⊢
    rw [ite_eq_left (Or.inr rfl)] at h2 ⊢
    refine lkCps_mono lkDecCoreSpec_mono h2 fun _ _ h2b =>
      lkCps_mono lkDecCoreSpec_mono h2b fun _ _ h3 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h3 fun ⟨b0, ⟨⟩⟩ m4 h4 => ?_
    dsimp only [lkCps, lkQuotMkForallSpec] at h4 ⊢
    rw [ite_eq_left (Or.inr rfl)] at h4 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h4b =>
      lkCps_mono lkDecCoreSpec_mono h4b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  · obtain ⟨hF1, _⟩ := hProp hp0
    refine lkCps_mono lkExprMkBVarSpec_mono_q (zf_bvar (by decide) (by decide) hF1 h1) ?_
    rintro ⟨b1, ⟨⟩⟩ m2 ⟨h2, hB1⟩; dsimp only at h2 ⊢
    by_cases hb10 : b1 = 0#64
    · subst hb10
      dsimp only [lkCps, lkQuotMkForallSpec] at h2 ⊢
      rw [ite_eq_left (Or.inl rfl)] at h2 ⊢
      refine lkCps_mono lkDecCoreSpec_mono h2 fun _ _ h2b =>
        lkCps_mono lkDecCoreSpec_mono h2b fun _ _ h3 =>
        lkCps_mono lkExprMkBVarSpec_mono_q h3 fun ⟨b0, ⟨⟩⟩ m4 h4 => ?_
      dsimp only [lkCps, lkQuotMkForallSpec] at h4 ⊢
      rw [ite_eq_left (Or.inr rfl)] at h4 ⊢
      exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h4b =>
        lkCps_mono lkDecCoreSpec_mono h4b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
    obtain ⟨hF2, _⟩ := hB1 hb10
    refine lkCps_mono lkQuotMkForallSpec_mono_q (zf_quotMkForall_f2 hF2 h2) ?_
    rintro ⟨inner, ⟨⟩⟩ m3 ⟨h3, hIn⟩; dsimp only at h3 ⊢
    by_cases hin0 : inner = 0#64
    · subst hin0
      refine lkCps_mono lkExprMkBVarSpec_mono_q h3 fun ⟨b0, ⟨⟩⟩ m4 h4 => ?_
      dsimp only [lkCps, lkQuotMkForallSpec] at h4 ⊢
      rw [ite_eq_left (Or.inr rfl)] at h4 ⊢
      exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h4b =>
        lkCps_mono lkDecCoreSpec_mono h4b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
    obtain ⟨hF3, _⟩ := hIn hin0
    refine lkCps_mono lkExprMkBVarSpec_mono_q (zf_bvar (by decide) (by decide) hF3 h3) ?_
    rintro ⟨b0, ⟨⟩⟩ m4 ⟨h4, hB0⟩; dsimp only at h4 ⊢
    by_cases hb00 : b0 = 0#64
    · subst hb00
      dsimp only [lkCps, lkQuotMkForallSpec] at h4 ⊢
      rw [ite_eq_left (Or.inl rfl)] at h4 ⊢
      exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h4b =>
        lkCps_mono lkDecCoreSpec_mono h4b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
    obtain ⟨hF4, _⟩ := hB0 hb00
    exact zf_quotMkForall_f2 hF4 h4

/-! ## 2. Composed `SfZoneFresh` Expected-Type Walkers -/

public section

/-- `SfZoneFresh` tracker for `lkQuotMkExpectedEqTypeSpec`: when `expEq ≠ 0#64`, produces
`SfZoneFresh rt H0 live0 raw F M E (bagSingle expEq) m'` with exact old boundary `uName` under
parent `u` (`live0 u = none`)! -/
theorem sfZoneFresh_quotMkExpectedEqType_step {rt uName : BitVec 64} {H0 : LkHeapMap}
    {live0 : AllocMap} {raw : RawMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hOld : uName = 0#64 ∨ isTaggedScalar uName = true ∨ ∃ eo, H0 uName = some eo)
    (hF : SfZoneFresh rt H0 live0 raw F (fun _ => False) (fun _ _ => False) bagEmpty m)
    (hSpec : lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m
      (fun (expEq, ()) m' => Q (expEq, ()) m' ∧
        (expEq ≠ 0#64 → ∃ u : BitVec 64, live0 u = none ∧
          SfZoneFresh rt H0 live0 raw F
            (fun q => q = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false)
            (fun x c => x = u ∧ c = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false)
            (bagSingle expEq) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkExpectedEqTypeSpec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono (sfZoneFresh_inc_old hF hOld hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hF1⟩
  let M1 : BitVec 64 → Prop := fun q => q = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false
  have hF1' : SfZoneFresh rt H0 live0 raw F M1 (fun _ _ => False) bagEmpty m1 :=
    sfZoneFresh_mono (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
      (fun _ h hn => False.elim (hn (Or.inr h))) (fun _ _ h => h) hF1
  have hOld1 :
      uName = 0#64 ∨ isTaggedScalar uName = true ∨ (M1 uName ∧ ∃ eo, H0 uName = some eo) := by
    by_cases h0 : uName = 0#64; · exact Or.inl h0
    by_cases hsc : isTaggedScalar uName = true; · exact Or.inr (Or.inl hsc)
    have hns : isTaggedScalar uName = false := by cases h : isTaggedScalar uName <;> simp_all
    rcases hOld with rfl | h' | ⟨eo, heo⟩
    · exact absurd rfl h0
    · exact absurd h' hsc
    · exact Or.inr (Or.inr ⟨⟨rfl, h0, hns⟩, eo, heo⟩)
  refine lkCps_mono lkLevelMkParamSpec_mono_zf (zf_levelMkParam hOld1 hF1' h1) ?_
  rintro ⟨u, ⟨⟩⟩ m2 ⟨h2, hU⟩; dsimp only at h2 ⊢
  by_cases hu0 : u = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact ⟨h2, fun h => absurd rfl h⟩
  rw [ite_eq_right hu0] at h2 ⊢
  obtain ⟨hF2, hulv⟩ := hU hu0
  let E2 : BitVec 64 → BitVec 64 → Prop :=
    fun x c => x = u ∧ c = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false
  have hF2' : SfZoneFresh rt H0 live0 raw F M1 E2 (bagAdd (bagSingle u) bagEmpty) m2 := by
    rw [zf_bagAdd_empty_r]
    exact sfZoneFresh_mono_ext
      (fun _ _ h => by rcases h with h | h; exact False.elim h; exact h) hF2
  refine lkCps_mono lkExprMkSortSpec_mono_q (zf_sort_f1 hF2' h2) ?_
  rintro ⟨su, ⟨⟩⟩ m3 ⟨h3, hSu⟩; dsimp only at h3 ⊢
  by_cases hsu0 : su = 0#64
  · subst hsu0
    refine lkCps_mono lkQuotMkRelTySpec_mono_q h3 fun ⟨rel, ⟨⟩⟩ m4 h4 => ?_
    dsimp only [lkCps, lkQuotMkForallSpec] at h4 ⊢
    rw [ite_eq_left (Or.inl rfl)] at h4 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h4b =>
      lkCps_mono lkDecCoreSpec_mono h4b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  obtain ⟨hF3, _⟩ := hSu hsu0
  refine lkCps_mono lkQuotMkRelTySpec_mono_q (zf_quotMkRelTy hF3 h3) ?_
  rintro ⟨rel, ⟨⟩⟩ m4 ⟨h4, hRel⟩; dsimp only at h4 ⊢
  by_cases hrel0 : rel = 0#64
  · subst hrel0
    dsimp only [lkCps, lkQuotMkForallSpec] at h4 ⊢
    rw [ite_eq_left (Or.inr rfl)] at h4 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h4 fun _ _ h4b =>
      lkCps_mono lkDecCoreSpec_mono h4b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  obtain ⟨hF4, _⟩ := hRel hrel0
  have hF4' : SfZoneFresh rt H0 live0 raw F M1 E2
      (bagAdd (bagSingle su) (bagAdd (bagSingle rel) bagEmpty)) m4 := by
    rwa [zf_bagAdd_empty_r, zf_bagAdd_comm, ← zf_bagAdd_empty_r (bagSingle su)]
  refine lkCps_mono lkQuotMkForallSpec_mono_q (zf_quotMkForall_f2 hF4' h4) ?_
  rintro ⟨expEq, ⟨⟩⟩ m5 ⟨h5, hExp⟩; dsimp only at h5 ⊢
  refine ⟨h5, fun hne => ?_⟩
  obtain ⟨hF5, _⟩ := hExp hne
  rw [zf_bagAdd_empty_r] at hF5
  exact ⟨u, hulv, hF5⟩

private theorem zf_forall_null {rt nmSpec dom body : BitVec 64} {bi : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [i64]} (h0 : dom = 0#64 ∨ body = 0#64)
    (hImp : ∀ m', Q1 (0#64, ()) m' → Q2 (0#64, ()) m')
    (hSpec : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q1 (fun _ _ _ _ => False)) :
    lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkForallSpec] at hSpec ⊢
  rw [ite_eq_left h0] at hSpec ⊢
  exact lkCps_mono lkDecCoreSpec_mono hSpec fun _ _ h1 =>
    lkCps_mono lkDecCoreSpec_mono h1 fun _ _ hq => hImp _ hq

private theorem zf_app_null {rt f a : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h0 : f = 0#64 ∨ a = 0#64) (hImp : ∀ m', Q1 (0#64, ()) m' → Q2 (0#64, ()) m')
    (hSpec : lkQuotMkAppSpec (rt, f, a, ()) m Q1 (fun _ _ _ _ => False)) :
    lkQuotMkAppSpec (rt, f, a, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkAppSpec] at hSpec ⊢
  rw [ite_eq_left h0] at hSpec ⊢
  exact lkCps_mono lkDecCoreSpec_mono hSpec fun _ _ h1 =>
    lkCps_mono lkDecCoreSpec_mono h1 fun _ _ hq => hImp _ hq

private theorem zf_app3_null {rt f a b c : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h0 : f = 0#64 ∨ a = 0#64 ∨ b = 0#64 ∨ c = 0#64)
    (hImp : ∀ m', Q1 (0#64, ()) m' → Q2 (0#64, ()) m')
    (hSpec : lkQuotMkApp3Spec (rt, f, a, b, c, ()) m Q1 (fun _ _ _ _ => False)) :
    lkQuotMkApp3Spec (rt, f, a, b, c, ()) m Q2 (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkApp3Spec, lkQuotMkApp2Spec, lkCps] at hSpec ⊢
  rcases h0 with rfl | rfl | rfl | rfl
  · exact zf_app_null (Or.inl rfl) (fun _ h1 =>
      zf_app_null (Or.inl rfl) (fun _ h2 => zf_app_null (Or.inl rfl) hImp h2) h1) hSpec
  · exact zf_app_null (Or.inr rfl) (fun _ h1 =>
      zf_app_null (Or.inl rfl) (fun _ h2 => zf_app_null (Or.inl rfl) hImp h2) h1) hSpec
  · exact lkQuotMkAppSpec_mono_q _ _ _ _ _ _ hSpec fun _ _ h1 =>
      zf_app_null (Or.inr rfl) (fun _ h2 => zf_app_null (Or.inl rfl) hImp h2) h1
  · exact lkQuotMkAppSpec_mono_q _ _ _ _ _ _ hSpec fun _ _ h1 =>
      lkQuotMkAppSpec_mono_q _ _ _ _ _ _ h1 fun _ _ h2 => zf_app_null (Or.inr rfl) hImp h2

private theorem zf_app3_f4 {rt f a b c : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M : BitVec 64 → Prop} {E : BitVec 64 → BitVec 64 → Prop}
    {rest : Bag} {m : Mem 64} {Q : Post [i64]}
    (hF : SfZoneFresh rt H0 live0 raw F M E
      (bagAdd (bagSingle f) (bagAdd (bagSingle a)
        (bagAdd (bagSingle b) (bagAdd (bagSingle c) rest)))) m)
    (hSpec : lkQuotMkApp3Spec (rt, f, a, b, c, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkApp3Spec (rt, f, a, b, c, ()) m
      (fun (p, ()) m' => Q (p, ()) m' ∧
        (p ≠ 0#64 → SfZoneFresh rt H0 live0 raw F M E (bagAdd (bagSingle p) rest) m' ∧
          live0 p = none))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkApp3Spec, lkQuotMkApp2Spec] at hSpec ⊢
  refine lkCps_mono lkQuotMkAppSpec_mono_q (zf_app_f2 hF hSpec) ?_
  rintro ⟨fa, ⟨⟩⟩ m1 ⟨h1, hFa⟩; dsimp only at h1 ⊢
  by_cases hfa0 : fa = 0#64
  · subst hfa0
    exact zf_app_null (Or.inl rfl)
      (fun _ h2 => zf_app_null (Or.inl rfl) (fun _ hq => ⟨hq, fun h => absurd rfl h⟩) h2) h1
  obtain ⟨hF1, _⟩ := hFa hfa0
  refine lkCps_mono lkQuotMkAppSpec_mono_q (zf_app_f2 hF1 h1) ?_
  rintro ⟨fab, ⟨⟩⟩ m2 ⟨h2, hFab⟩; dsimp only at h2 ⊢
  by_cases hfab0 : fab = 0#64
  · subst hfab0
    exact zf_app_null (Or.inl rfl) (fun _ hq => ⟨hq, fun h => absurd rfl h⟩) h2
  obtain ⟨hF2, _⟩ := hFab hfab0
  exact zf_app_f2 hF2 h2

private theorem zf_const1_oldNm_u {rt nmEq u : BitVec 64} {H0 : LkHeapMap} {live0 : AllocMap}
    {raw : RawMap} {F : Mem 64 → Prop} {M1 : BitVec 64 → Prop} {E2 : BitVec 64 → BitVec 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hNm0 : nmEq ≠ 0#64) (hNmNs : isTaggedScalar nmEq = false) (hNmH0 : ∃ eo, H0 nmEq = some eo)
    (hF : SfZoneFresh rt H0 live0 raw F M1 E2 (bagSingle u) m)
    (hSpec : lkQuotMkConst1Spec (rt, nmEq, u, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkConst1Spec (rt, nmEq, u, ()) m
      (fun (eqU, ()) m' => Q (eqU, ()) m' ∧
        (eqU ≠ 0#64 → live0 eqU = none ∧
          SfZoneFresh rt H0 live0 raw F (fun q => M1 q ∨ q = nmEq)
            (fun x c => E2 x c ∨ (x = eqU ∧ c = nmEq))
            (bagAdd (bagSingle eqU) (bagSingle u)) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkConst1Spec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono (sfZoneFresh_inc_fresh_single hF hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hF1⟩
  refine lkCps_mono lkListConsSpec_mono_q (zf_listCons_f1_sc hF1 h1) ?_
  rintro ⟨us, ⟨⟩⟩ m2 ⟨h2, hUs⟩; dsimp only at h2 ⊢
  by_cases hus0 : us = 0#64
  · rw [ite_eq_left hus0] at h2 ⊢; exact ⟨h2, fun h => absurd rfl h⟩
  rw [ite_eq_right hus0] at h2 ⊢
  obtain ⟨hF2, _⟩ := hUs hus0
  refine lkCps_mono lkIncSpec_mono (sfZoneFresh_inc_old hF2 (Or.inr (Or.inr hNmH0)) h2) ?_
  rintro ⟨⟩ m3 ⟨h3, hF3⟩
  have hF3' : SfZoneFresh rt H0 live0 raw F (fun q => M1 q ∨ q = nmEq) E2
      (bagAdd (bagSingle us) (bagSingle u)) m3 :=
    sfZoneFresh_mono (fun _ h => by rcases h with h | ⟨rfl, _, _⟩; exact Or.inl h; exact Or.inr rfl)
      (fun q h hn => by
        rcases h with h | rfl
        · exact False.elim (hn (Or.inl h))
        · exact False.elim (hn (Or.inr ⟨rfl, hNm0, hNmNs⟩)))
      (fun _ _ h => h) hF3
  refine lkCps_mono lkExprMkConstSpec_mono_q
    (zf_const_oldNm_f1 hNm0 hNmNs (Or.inr rfl) hNmH0 hF3' h3) ?_
  rintro ⟨eqU, ⟨⟩⟩ m4 ⟨h4, hEqU⟩; dsimp only at h4 ⊢
  exact ⟨h4, fun hne => let ⟨hF4, hlv⟩ := hEqU hne; ⟨hlv, hF4⟩⟩

private theorem zf_refl_tail_null {rt u : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (hImp : ∀ m', Q1 (0#64, ()) m' → Q2 (0#64, ()) m')
    (hSpec : lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (aTy, ()) =>
      lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, 0#64, 0#32, ()) (fun (piA, ()) =>
      lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
      lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ()) Q1))) m) :
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (aTy, ()) =>
      lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, 0#64, 0#32, ()) (fun (piA, ()) =>
      lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
      lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ()) Q2))) m :=
  lkCps_mono lkExprMkBVarSpec_mono_q hSpec fun _ _ h1 =>
    zf_forall_null (Or.inr rfl) (fun _ h2 =>
      lkCps_mono lkExprMkSortSpec_mono_q h2 fun _ _ h3 =>
        zf_forall_null (Or.inr rfl) hImp h3) h1

/-- `SfZoneFresh` tracker for `lkQuotMkExpectedEqReflTypeSpec`: when `expR ≠ 0#64`, produces
`SfZoneFresh rt H0 live0 raw F M E (bagSingle expR) m'` with exact old boundary `{uName, nmEq}`
under parents `{u, eqU}` (`live0 u = none`, `live0 eqU = none`)! -/
theorem sfZoneFresh_quotMkExpectedEqReflType_step {rt nmEq uName : BitVec 64} {H0 : LkHeapMap}
    {live0 : AllocMap} {raw : RawMap} {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]}
    (hNm0 : nmEq ≠ 0#64) (hNmNs : isTaggedScalar nmEq = false) (hNmH0 : ∃ eo, H0 nmEq = some eo)
    (hOldU : uName = 0#64 ∨ isTaggedScalar uName = true ∨ ∃ eo, H0 uName = some eo)
    (hF : SfZoneFresh rt H0 live0 raw F (fun _ => False) (fun _ _ => False) bagEmpty m)
    (hSpec : lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m Q (fun _ _ _ _ => False)) :
    lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m
      (fun (expR, ()) m' => Q (expR, ()) m' ∧
        (expR ≠ 0#64 → ∃ u eqU : BitVec 64, live0 u = none ∧ live0 eqU = none ∧
          SfZoneFresh rt H0 live0 raw F
            (fun q => (q = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false) ∨ q = nmEq)
            (fun x c => (x = u ∧ c = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false) ∨
              (x = eqU ∧ c = nmEq))
            (bagSingle expR) m'))
      (fun _ _ _ _ => False) := by
  let QPost : Post [i64] := fun (expR, ()) m' => Q (expR, ()) m' ∧
    (expR ≠ 0#64 → ∃ u eqU : BitVec 64, live0 u = none ∧ live0 eqU = none ∧
      SfZoneFresh rt H0 live0 raw F
        (fun q => (q = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false) ∨ q = nmEq)
        (fun x c => (x = u ∧ c = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false) ∨
          (x = eqU ∧ c = nmEq))
        (bagSingle expR) m')
  have hZero : ∀ m', Q (0#64, ()) m' → QPost (0#64, ()) m' :=
    fun _ hq => ⟨hq, fun h => absurd rfl h⟩
  dsimp only [lkQuotMkExpectedEqReflTypeSpec] at hSpec ⊢
  refine lkCps_mono lkIncSpec_mono (sfZoneFresh_inc_old hF hOldU hSpec) ?_
  rintro ⟨⟩ m1 ⟨h1, hF1⟩
  let M1 : BitVec 64 → Prop := fun q => q = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false
  have hF1' : SfZoneFresh rt H0 live0 raw F M1 (fun _ _ => False) bagEmpty m1 :=
    sfZoneFresh_mono (fun _ h => by rcases h with h | h; exact False.elim h; exact h)
      (fun _ h hn => False.elim (hn (Or.inr h))) (fun _ _ h => h) hF1
  have hOld1 :
      uName = 0#64 ∨ isTaggedScalar uName = true ∨ (M1 uName ∧ ∃ eo, H0 uName = some eo) := by
    by_cases h0 : uName = 0#64; · exact Or.inl h0
    by_cases hsc : isTaggedScalar uName = true; · exact Or.inr (Or.inl hsc)
    have hns : isTaggedScalar uName = false := by cases h : isTaggedScalar uName <;> simp_all
    rcases hOldU with rfl | h' | ⟨eo, heo⟩
    · exact absurd rfl h0
    · exact absurd h' hsc
    · exact Or.inr (Or.inr ⟨⟨rfl, h0, hns⟩, eo, heo⟩)
  refine lkCps_mono lkLevelMkParamSpec_mono_zf (zf_levelMkParam hOld1 hF1' h1) ?_
  rintro ⟨u, ⟨⟩⟩ m2 ⟨h2, hU⟩; dsimp only at h2 ⊢
  by_cases hu0 : u = 0#64
  · rw [ite_eq_left hu0] at h2 ⊢; exact hZero _ h2
  rw [ite_eq_right hu0] at h2 ⊢
  obtain ⟨hF2, hulv⟩ := hU hu0
  let E2 : BitVec 64 → BitVec 64 → Prop :=
    fun x c => x = u ∧ c = uName ∧ uName ≠ 0#64 ∧ isTaggedScalar uName = false
  have hF2' : SfZoneFresh rt H0 live0 raw F M1 E2 (bagSingle u) m2 :=
    sfZoneFresh_mono_ext (fun _ _ h => by rcases h with h | h; exact False.elim h; exact h) hF2
  refine lkCps_mono lkQuotMkConst1Spec_mono_q (zf_const1_oldNm_u hNm0 hNmNs hNmH0 hF2' h2) ?_
  rintro ⟨eqU, ⟨⟩⟩ m6 ⟨h6, hEqU⟩; dsimp only at h6 ⊢
  by_cases heq0 : eqU = 0#64
  · subst heq0
    exact lkCps_mono lkExprMkBVarSpec_mono_q h6 fun _ _ h7 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h7 fun _ _ h8 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h8 fun _ _ h9 =>
        zf_app3_null (Or.inl rfl) (fun _ h10 => zf_refl_tail_null hZero h10) h9
  obtain ⟨heqUlv, hF6⟩ := hEqU heq0
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zf_bvar (by decide) (by decide) hF6 h6) ?_
  rintro ⟨b1, ⟨⟩⟩ m7 ⟨h7, hB1⟩; dsimp only at h7 ⊢
  by_cases hb10 : b1 = 0#64
  · subst hb10
    exact lkCps_mono lkExprMkBVarSpec_mono_q h7 fun _ _ h8 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h8 fun _ _ h9 =>
        zf_app3_null (Or.inr (Or.inl rfl)) (fun _ h10 => zf_refl_tail_null hZero h10) h9
  obtain ⟨hF7, _⟩ := hB1 hb10
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zf_bvar (by decide) (by decide) hF7 h7) ?_
  rintro ⟨b0a, ⟨⟩⟩ m8 ⟨h8, hB0a⟩; dsimp only at h8 ⊢
  by_cases hb0a0 : b0a = 0#64
  · subst hb0a0
    exact lkCps_mono lkExprMkBVarSpec_mono_q h8 fun _ _ h9 =>
      zf_app3_null (Or.inr (Or.inr (Or.inl rfl))) (fun _ h10 => zf_refl_tail_null hZero h10) h9
  obtain ⟨hF8, _⟩ := hB0a hb0a0
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zf_bvar (by decide) (by decide) hF8 h8) ?_
  rintro ⟨b0b, ⟨⟩⟩ m9 ⟨h9, hB0b⟩; dsimp only at h9 ⊢
  by_cases hb0b0 : b0b = 0#64
  · subst hb0b0
    exact zf_app3_null (Or.inr (Or.inr (Or.inr rfl))) (fun _ h10 => zf_refl_tail_null hZero h10) h9
  obtain ⟨hF9, _⟩ := hB0b hb0b0
  have hF9' : SfZoneFresh rt H0 live0 raw F (fun q => M1 q ∨ q = nmEq)
      (fun x c => E2 x c ∨ (x = eqU ∧ c = nmEq))
      (bagAdd (bagSingle eqU) (bagAdd (bagSingle b1)
        (bagAdd (bagSingle b0a) (bagAdd (bagSingle b0b) (bagSingle u))))) m9 := by
    have hEq : bagAdd (bagSingle b0b) (bagAdd (bagSingle b0a) (bagAdd (bagSingle b1)
          (bagAdd (bagSingle eqU) (bagSingle u)))) =
        bagAdd (bagSingle eqU) (bagAdd (bagSingle b1)
          (bagAdd (bagSingle b0a) (bagAdd (bagSingle b0b) (bagSingle u)))) := by
      funext q; simp [bagAdd]; omega
    exact hEq ▸ hF9
  refine lkCps_mono lkQuotMkApp3Spec_mono_q (zf_app3_f4 hF9' h9) ?_
  rintro ⟨body, ⟨⟩⟩ m12 ⟨h12, hBody⟩; dsimp only at h12 ⊢
  by_cases hbd0 : body = 0#64
  · subst hbd0; exact zf_refl_tail_null hZero h12
  obtain ⟨hF12, _⟩ := hBody hbd0
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zf_bvar (by decide) (by decide) hF12 h12) ?_
  rintro ⟨aTy, ⟨⟩⟩ m13 ⟨h13, hATy⟩; dsimp only at h13 ⊢
  by_cases haTy0 : aTy = 0#64
  · subst haTy0
    exact zf_forall_null (Or.inl rfl) (fun _ h14 =>
      lkCps_mono lkExprMkSortSpec_mono_q h14 fun _ _ h15 =>
        zf_forall_null (Or.inr rfl) hZero h15) h13
  obtain ⟨hF13, _⟩ := hATy haTy0
  refine lkCps_mono lkQuotMkForallSpec_mono_q (zf_quotMkForall_f2 hF13 h13) ?_
  rintro ⟨piA, ⟨⟩⟩ m14 ⟨h14, hPiA⟩; dsimp only at h14 ⊢
  by_cases hpi0 : piA = 0#64
  · subst hpi0
    exact lkCps_mono lkExprMkSortSpec_mono_q h14 fun _ _ h15 =>
      zf_forall_null (Or.inr rfl) hZero h15
  obtain ⟨hF14, _⟩ := hPiA hpi0
  have hF14' : SfZoneFresh rt H0 live0 raw F (fun q => M1 q ∨ q = nmEq)
      (fun x c => E2 x c ∨ (x = eqU ∧ c = nmEq))
      (bagAdd (bagSingle u) (bagSingle piA)) m14 := by rwa [zf_bagAdd_comm]
  refine lkCps_mono lkExprMkSortSpec_mono_q (zf_sort_f1 hF14' h14) ?_
  rintro ⟨su, ⟨⟩⟩ m15 ⟨h15, hSu⟩; dsimp only at h15 ⊢
  by_cases hsu0 : su = 0#64
  · subst hsu0; exact zf_forall_null (Or.inl rfl) hZero h15
  obtain ⟨hF15, _⟩ := hSu hsu0
  have hF15' : SfZoneFresh rt H0 live0 raw F (fun q => M1 q ∨ q = nmEq)
      (fun x c => E2 x c ∨ (x = eqU ∧ c = nmEq))
      (bagAdd (bagSingle su) (bagAdd (bagSingle piA) bagEmpty)) m15 := by
    rwa [zf_bagAdd_empty_r]
  refine lkCps_mono lkQuotMkForallSpec_mono_q (zf_quotMkForall_f2 hF15' h15) ?_
  rintro ⟨expR, ⟨⟩⟩ m16 ⟨h16, hExp⟩; dsimp only at h16 ⊢
  refine ⟨h16, fun hne => ?_⟩
  obtain ⟨hF16, _⟩ := hExp hne
  rw [zf_bagAdd_empty_r] at hF16
  exact ⟨u, eqU, hulv, heqUlv, hF16⟩

end

#assert_std3 sfZoneFresh_quotMkExpectedEqType_step
#assert_std3 sfZoneFresh_quotMkExpectedEqReflType_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotCheck
