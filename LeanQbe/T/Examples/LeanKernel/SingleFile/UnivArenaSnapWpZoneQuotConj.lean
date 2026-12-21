/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotCheck
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpQuotMut
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivAddDeclCoreWpDet
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Zero-`ExtraLivePinSafe` `lean__check_eq_type` & `lk_env_add_quot` on `SfZoneEnvCore`
(`SingleFile/UnivArenaSnapWpZoneQuotConj`)

Architecture-free (`0` ISA imports, `<= std3`, `0` `sorry`, `0` `maxHeartbeats`, `100%`
`#assert_std3`) Round-3 closure of `.quotDecl` (`sfLeanCheckEqTypeRealSpec` + `sfEnvAddQuot0Spec`)
with **ZERO `ExtraLivePinSafe`**!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotConj

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsLeanObj2
open Core.Name Core.Level Core.Expr Core.ExprEq Core.Spec Core.ProofsTwoZone
open Core.ProofsNameLevelCtors Core.ProofsExprCtors Core.ProofsReplaceUpdaters
open Core.ProofsCoreAlgCommon Core.ProofsCoreAlgExprEq2
open Env.Decl Env.Spec Env.ProofsUpstreamBase Env.ProofsEnv Env.ProofsEnvMut
open Env.QuotProofs Env.AddDeclProofs Env.InductiveCicBridge
open Kernel Wp FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclCoreWpBase UnivAddDeclCoreWpDet
open UnivAddDeclCoreWpQuotBase UnivAddDeclCoreWpQuotWl UnivAddDeclCoreWpQuotBuild
open UnivAddDeclCoreWpQuotAst UnivAddDeclCoreWpQuotCheck UnivAddDeclCoreWpQuotMut
open UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps UnivDecodeBridgeWpDec
open UnivArenaDriverWpBase UnivArenaDriverWpExt
open UnivArenaSnapWpBase UnivArenaSnapWpZone UnivArenaSnapWpZoneOps UnivArenaSnapWpCleanCore
open UnivArenaSnapWpReconcile UnivArenaSnapWpZoneFresh UnivArenaSnapWpZoneQuotCheck
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivArenaSnapWpZoneQuotConj leaked arch imports: {arch.toList}"

attribute [local irreducible] sfL1WpEnv sfQuotWpEnv sfDecRealSpec

/-! ## 1. Deterministic Frame & Nonzero-Conjunction Lemmas for Quot Allocators -/

private theorem zq_rtMeta_eq_mem {rt : BitVec 64} {rm1 rm2 : LkRtMeta} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (lkRtMetaMem rt rm1 ⋆ R1) m) (h2 : (lkRtMetaMem rt rm2 ⋆ R2) m) :
    lkRtMetaMem rt rm1 = lkRtMetaMem rt rm2 ∧
    lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } =
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } := by
  unfold lkRtMetaMem at h1 h2 ⊢
  have det : ∀ {a v1 v2 : BitVec 64} {A B : Mem 64 → Prop},
      (cell64 a v1 ⋆ A) m → (cell64 a v2 ⋆ B) m → v1 = v2 := fun ha hb => by
    have e1 := loadVal_cell64 ha; have e2 := loadVal_cell64 hb
    rw [e1] at e2; exact Option.some.inj e2
  have hds := det (by fperm h1 : (cell64 (rt + 1552#64) rm1.delStack ⋆ _) m)
    (by fperm h2 : (cell64 (rt + 1552#64) rm2.delStack ⋆ _) m)
  have hdl := det (by fperm h1 : (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm1.delLen) ⋆ _) m)
    (by fperm h2 : (cell64 (rt + 1560#64) (BitVec.ofNat 64 rm2.delLen) ⋆ _) m)
  have hdc := det (by fperm h1 : (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm1.delCap) ⋆ _) m)
    (by fperm h2 : (cell64 (rt + 1568#64) (BitVec.ofNat 64 rm2.delCap) ⋆ _) m)
  have hlo := det (by fperm h1 : (cell64 (rt + 1576#64) (BitVec.ofNat 64 rm1.liveObjs) ⋆ _) m)
    (by fperm h2 : (cell64 (rt + 1576#64) (BitVec.ofNat 64 rm2.liveObjs) ⋆ _) m)
  have hlm := det (by fperm h1 : (cell64 (rt + 1584#64) (BitVec.ofNat 64 rm1.liveMpzLimbs) ⋆ _) m)
    (by fperm h2 : (cell64 (rt + 1584#64) (BitVec.ofNat 64 rm2.liveMpzLimbs) ⋆ _) m)
  have hod := det (by fperm h1 : (cell64 (rt + 1592#64) (BitVec.ofNat 64 rm1.oomDrops) ⋆ _) m)
    (by fperm h2 : (cell64 (rt + 1592#64) (BitVec.ofNat 64 rm2.oomDrops) ⋆ _) m)
  refine ⟨by rw [hds, hdl, hdc, hlo, hlm, hod], by dsimp only; rw [hds, hdl, hdc, hlo, hlm, hod]⟩

private theorem zq_mh_rm_det {rt : BitVec 64} {r1 r2 : List RegionEntry} {l1 l2 : AllocMap}
    {rm1 rm2 : LkRtMeta} {mR1 mR2 m : Mem 64}
    (h1 : (MultiHeapInv rt r1 l1 ⋆ lkRtMetaMem rt rm1 ⋆ Eq mR1) m)
    (h2 : (MultiHeapInv rt r2 l2 ⋆ lkRtMetaMem rt rm2 ⋆ Eq mR2) m) :
    r1 = r2 ∧ l1 = l2 ∧ mR1 = mR2 ∧
    lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } =
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } := by
  obtain ⟨mA1, hmA1, hEq1⟩ := sep_tighten_r (by fperm h1 :
    (MultiHeapInv rt r1 l1 ⋆ (lkRtMetaMem rt rm1 ⋆ Eq mR1)) m)
  obtain ⟨mA2, hmA2, hEq2⟩ := sep_tighten_r (by fperm h2 :
    (MultiHeapInv rt r2 l2 ⋆ (lkRtMetaMem rt rm2 ⋆ Eq mR2)) m)
  obtain ⟨rfl, rfl, hEqA⟩ := multiHeapInv_det_split hmA1 hmA2
  subst hEqA
  obtain ⟨mB1, mC1, hu1, hd1, hrm1, rfl⟩ := sep_iff.mp hEq1
  obtain ⟨mB2, mC2, hu2, hd2, hrm2, rfl⟩ := sep_iff.mp hEq2
  have hrm1' : (lkRtMetaMem rt rm1 ⋆ Eq mR1) mA1 := sep_iff.mpr ⟨mB1, mR1, hu1, hd1, hrm1, rfl⟩
  have hrm2' : (lkRtMetaMem rt rm2 ⋆ Eq mR2) mA1 := sep_iff.mpr ⟨mB2, mR2, hu2, hd2, hrm2, rfl⟩
  have hREq : mR1 = mR2 := lkRtMetaMem_det_split hrm1' hrm2'
  have hRmEq := (zq_rtMeta_eq_mem hrm1' hrm2').2
  exact ⟨rfl, rfl, hREq, hRmEq⟩

private theorem zq_hdr_det_split {p : BitVec 64} {h1 h2 : LeanObjHdr} {mR1 mR2 m : Mem 64}
    (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ Eq mR1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ Eq mR2) m) : h1 = h2 ∧ mR1 = mR2 := by
  have heq : h1 = h2 := upHdrAt_det ⟨_, hm1⟩ ⟨_, hm2⟩
  subst heq
  exact ⟨rfl, sep_fixedDom_cancel (hasFixedDom_cell64 p h1.toWord)
    (hasFixedDom_cell64 p h1.toWord) hm1 hm2⟩

private theorem zq_nameHashAt_det {p h1 h2 : BitVec 64} {m : Mem 64}
    (a : lkNameHashAt p h1 m) (b : lkNameHashAt p h2 m) : h1 = h2 := by
  unfold lkNameHashAt at a b
  by_cases hsc : isTaggedScalar p = true
  · rw [ite_eq_left hsc] at a b; exact a.trans b.symm
  · rw [ite_eq_right hsc] at a b
    obtain ⟨F1, hm1⟩ := a; obtain ⟨F2, hm2⟩ := b
    have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
    rw [e1] at e2; exact Option.some.inj e2

private theorem zq_exprObjDataAt_det {p : BitVec 64} {h1 h2 : LeanObjHdr} {d1 d2 : BitVec 64}
    {m : Mem 64} (a : lkExprObjDataAt p h1 d1 m) (b : lkExprObjDataAt p h2 d2 m) :
    h1 = h2 ∧ d1 = d2 := by
  rcases a with ⟨F1, hm1⟩; rcases b with ⟨F2, hm2⟩
  have hh : h1 = h2 := upHdrAt_det ⟨_, by fperm hm1⟩ ⟨_, by fperm hm2⟩
  subst hh
  have e1 := loadVal_cell64
    (by fperm hm1 : (cell64 (p + 8#64 + (h1.other.setWidth 64 <<< 3)) d1 ⋆ _) m)
  have e2 := loadVal_cell64
    (by fperm hm2 : (cell64 (p + 8#64 + (h1.other.setWidth 64 <<< 3)) d2 ⋆ _) m)
  rw [e1] at e2; exact ⟨rfl, Option.some.inj e2⟩

private theorem zq_levelDataAt_det {u d1 d2 : BitVec 64} {m : Mem 64}
    (a : lkLevelDataAt u d1 m) (b : lkLevelDataAt u d2 m) : d1 = d2 := by
  unfold lkLevelDataAt at a b
  by_cases hsc : isTaggedScalar u = true
  · rw [ite_eq_left hsc] at a b; exact a.trans b.symm
  · rw [ite_eq_right hsc] at a b
    obtain ⟨h1, ha⟩ := a; obtain ⟨h2, hb⟩ := b
    exact (zq_exprObjDataAt_det ha hb).2

private theorem zq_levelListMemAt_det {m : Mem 64} :
    ∀ {p : BitVec 64} {ds1 ds2 : List (BitVec 64)},
      lkLevelListMemAt p ds1 m → lkLevelListMemAt p ds2 m → ds1 = ds2
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, h2 => by dsimp only [lkLevelListMemAt] at h1 h2; rw [h1] at h2; cases h2.1
  | _, _ :: _, [], h1, h2 => by dsimp only [lkLevelListMemAt] at h1 h2; rw [h2] at h1; cases h1.1
  | p, d1 :: r1, d2 :: r2, h1, h2 => by
    rcases h1 with ⟨_, u1, t1, F1, hm1, hu1, hr1⟩
    rcases h2 with ⟨_, u2, t2, F2, hm2, hu2, hr2⟩
    have hU : u1 = u2 := by
      have e1 := loadVal_cell64 (by fperm hm1 : (cell64 (p + 8#64) u1 ⋆ _) m)
      have e2 := loadVal_cell64 (by fperm hm2 : (cell64 (p + 8#64) u2 ⋆ _) m)
      rw [e1] at e2; exact Option.some.inj e2
    have hT : t1 = t2 := by
      have e1 := loadVal_cell64 (by fperm hm1 : (cell64 (p + 16#64) t1 ⋆ _) m)
      have e2 := loadVal_cell64 (by fperm hm2 : (cell64 (p + 16#64) t2 ⋆ _) m)
      rw [e1] at e2; exact Option.some.inj e2
    subst hU; subst hT
    rw [zq_levelDataAt_det hu1 hu2, zq_levelListMemAt_det hr1 hr2]

private theorem zq_stringMemAt_det {s : BitVec 64} {bs1 bs2 : List UInt8} {m : Mem 64}
    (h1 : lkStringMemAt s bs1 m) (h2 : lkStringMemAt s bs2 m) : bs1 = bs2 := by
  rcases h1 with ⟨hlt1, F1, hm1⟩; rcases h2 with ⟨hlt2, F2, hm2⟩
  have hSz : BitVec.ofNat 64 (bs1.length + 1) = BitVec.ofNat 64 (bs2.length + 1) := by
    have e1 := loadVal_cell64 (by fperm hm1 : (cell64 (s + 8#64) _ ⋆ _) m)
    have e2 := loadVal_cell64 (by fperm hm2 : (cell64 (s + 8#64) _ ⋆ _) m)
    rw [e1] at e2; exact Option.some.inj e2
  have hLen : bs1.length = bs2.length := by
    have ht := congrArg BitVec.toNat hSz
    rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt1,
      Nat.mod_eq_of_lt hlt2] at ht; omega
  have hlb1 : m.loadBytes (s + 32#64) bs1.length = some bs1 :=
    loadBytes_sep_At (by omega) (by fperm hm1 : (bytes (s + 32#64) bs1 ⋆ _) m)
  have hlb2 : m.loadBytes (s + 32#64) bs2.length = some bs2 :=
    loadBytes_sep_At (by omega) (by fperm hm2 : (bytes (s + 32#64) bs2 ⋆ _) m)
  rw [← hLen, hlb1] at hlb2; exact Option.some.inj hlb2

private theorem zq_inc_conj {o : BitVec 64} {m : Mem 64} {Q1 Q2 : Post []}
    (h1 : lkIncSpec (o, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkIncSpec (o, ()) m Q2 (fun _ _ _ _ => False)) :
    lkIncSpec (o, ()) m (fun () m' => Q1 () m' ∧ Q2 () m') (fun _ _ _ _ => False) := by
  dsimp only [lkIncSpec] at h1 h2 ⊢
  by_cases ht : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left ht] at h1 h2 ⊢; exact ⟨h1, h2⟩
  rw [ite_eq_right ht] at h1 h2 ⊢
  rcases h1 with ⟨hdr1, R1, hm1, hk1⟩; rcases h2 with ⟨hdr2, R2, hm2, hk2⟩
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r hm1
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r hm2
  obtain ⟨rfl, rfl⟩ := zq_hdr_det_split hm1' hm2'
  refine ⟨hdr1, Eq mR1, hm1', fun m' hm' => ⟨hk1 m' (sep_mono_r (fun _ h => h ▸ hR1) hm'),
    hk2 m' (sep_mono_r (fun _ h => h ▸ hR2) hm')⟩⟩

private theorem zq_levelMkParam_conj_nz {rt nm : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkLevelMkParamSpec (rt, nm, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkLevelMkParamSpec (rt, nm, ()) m Q2 (fun _ _ _ _ => False)) :
    lkLevelMkParamSpec (rt, nm, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨nh1, regs1, live1, rm1, R1, hAt1, hm1, hO1, hK1⟩
  rcases h2 with ⟨nh2, regs2, live2, rm2, R2, hAt2, hm2, _, hK2⟩
  have hnh := zq_nameHashAt_det hAt1 hAt2; subst hnh
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨nh1, regs1, live1, rm1, Eq mR1, hAt1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
       cell64 (p + 8#64) nm ⋆
       cell64 (p + 16#64) (lkLevelMkData (lkMixHash 2239#64 nh1) 0 false true) ⋆
       region (p + 24#64) (cap - 24) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 1 8) ⋆
        cell64 (p + 8#64) nm ⋆
        cell64 (p + 16#64) (lkLevelMkData (lkMixHash 2239#64 nh1) 0 false true) ⋆
        region (p + 24#64) (cap - 24)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_listCons_conj_nz {rt hd tl : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkListConsSpec (rt, hd, tl, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkListConsSpec (rt, hd, tl, ()) m Q2 (fun _ _ _ _ => False)) :
    lkListConsSpec (rt, hd, tl, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨regs1, live1, rm1, R1, hm1, hO1, hK1⟩
  rcases h2 with ⟨regs2, live2, rm2, R2, hm2, _, hK2⟩
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨regs1, live1, rm1, Eq mR1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ h2a => lkCps_mono lkDecCoreSpec_mono h2a fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
       cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆
       region (p + 24#64) (cap - 24) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 0) ⋆
        cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl ⋆
        region (p + 24#64) (cap - 24)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_exprMkSort_conj_nz {rt u : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkExprMkSortSpec (rt, u, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkExprMkSortSpec (rt, u, ()) m Q2 (fun _ _ _ _ => False)) :
    lkExprMkSortSpec (rt, u, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨ud1, regs1, live1, rm1, R1, hAt1, hm1, hO1, hK1⟩
  rcases h2 with ⟨ud2, regs2, live2, rm2, R2, hAt2, hm2, _, hK2⟩
  have hud := zq_levelDataAt_det hAt1 hAt2; subst hud
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨ud1, regs1, live1, rm1, Eq mR1, hAt1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
       cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkExprSortData ud1) ⋆
       region (p + 24#64) (cap - 24) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 3 1 8) ⋆
        cell64 (p + 8#64) u ⋆ cell64 (p + 16#64) (lkExprSortData ud1) ⋆
        region (p + 24#64) (cap - 24)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_exprMkBVar_conj_nz {rt idx : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkExprMkBVarSpec (rt, idx, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkExprMkBVarSpec (rt, idx, ()) m Q2 (fun _ _ _ _ => False)) :
    lkExprMkBVarSpec (rt, idx, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkExprMkBVarSpec] at h1 h2 ⊢
  by_cases hsc : isTaggedScalar idx = false
  · rw [ite_eq_left hsc] at h1 h2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  rw [ite_eq_right hsc] at h1 h2 ⊢
  by_cases hmx : lkExprMaxBvr ≤ (lkUnbox idx).toNat
  · rw [ite_eq_left hmx] at h1 h2 ⊢; exact ⟨h1, fun h => absurd rfl h⟩
  rw [ite_eq_right hmx] at h1 h2 ⊢
  rcases h1 with ⟨regs1, live1, rm1, R1, hm1, hK1⟩
  rcases h2 with ⟨regs2, live2, rm2, R2, hm2, hK2⟩
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨regs1, live1, rm1, Eq mR1, by fperm hm1', fun p m' hbr => ?_⟩
  rcases hbr with ⟨rfl, ho, hm1a⟩ | ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩
  · have hm1R : (MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1 ⋆ R1) m' := by
      have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m')
      fperm t
    exact ⟨hK1 0#64 m' (Or.inl ⟨rfl, ho, hm1R⟩), fun h => absurd rfl h⟩
  · have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
        (MultiHeapInv rt regs' (live1.insert p cap) ⋆
         lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
         LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
         cell64 (p + 8#64) idx ⋆ cell64 (p + 16#64) (LkExpr.bvar (lkUnbox idx).toNat).data ⋆
         region (p + 24#64) (cap - 24) ⋆ Rx) m' := fun hRx => by
      have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
        ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
          lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
          LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 0 1 8) ⋆
          cell64 (p + 8#64) idx ⋆ cell64 (p + 16#64) (LkExpr.bvar (lkUnbox idx).toNat).data ⋆
          region (p + 24#64) (cap - 24)) ⋆ Eq mR1) m')
      fperm t
    exact ⟨hK1 p m' (Or.inr ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩),
      fun _ => hK2 p m' (Or.inr
        ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩)⟩

private theorem zq_exprMkConst_conj_nz {rt nm us : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkExprMkConstSpec (rt, nm, us, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkExprMkConstSpec (rt, nm, us, ()) m Q2 (fun _ _ _ _ => False)) :
    lkExprMkConstSpec (rt, nm, us, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨nh1, ds1, regs1, live1, rm1, R1, hN1, hL1, hm1, hO1, hK1⟩
  rcases h2 with ⟨nh2, ds2, regs2, live2, rm2, R2, hN2, hL2, hm2, _, hK2⟩
  have hnh := zq_nameHashAt_det hN1 hN2; subst hnh
  have hds := zq_levelListMemAt_det hL1 hL2; subst hds
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨nh1, ds1, regs1, live1, rm1, Eq mR1, hN1, hL1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ h2a => lkCps_mono lkDecCoreSpec_mono h2a fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
       cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
       cell64 (p + 24#64) (lkExprConstData nh1 ds1) ⋆
       region (p + 32#64) (cap - 32) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 4 2 8) ⋆
        cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) us ⋆
        cell64 (p + 24#64) (lkExprConstData nh1 ds1) ⋆
        region (p + 32#64) (cap - 32)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_exprMkApp_conj_nz {rt fn arg : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkExprMkAppSpec (rt, fn, arg, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkExprMkAppSpec (rt, fn, arg, ()) m Q2 (fun _ _ _ _ => False)) :
    lkExprMkAppSpec (rt, fn, arg, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨fh1, ah1, fd1, ad1, regs1, live1, rm1, R1, hf1, ha1, hm1, hO1, hK1⟩
  rcases h2 with ⟨fh2, ah2, fd2, ad2, regs2, live2, rm2, R2, hf2, ha2, hm2, _, hK2⟩
  obtain ⟨rfl, rfl⟩ := zq_exprObjDataAt_det hf1 hf2
  obtain ⟨rfl, rfl⟩ := zq_exprObjDataAt_det ha1 ha2
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨fh1, ah1, fd1, ad1, regs1, live1, rm1, Eq mR1, hf1, ha1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ h2a => lkCps_mono lkDecCoreSpec_mono h2a fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
       cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg ⋆
       cell64 (p + 24#64) (lkExprMkAppData fd1 ad1) ⋆
       region (p + 32#64) (cap - 32) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 5 2 8) ⋆
        cell64 (p + 8#64) fn ⋆ cell64 (p + 16#64) arg ⋆
        cell64 (p + 24#64) (lkExprMkAppData fd1 ad1) ⋆
        region (p + 32#64) (cap - 32)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_exprMkBinder_conj_nz {tag : Nat} {seed : BitVec 32}
    {rt nm ty body : BitVec 64} {bi : BitVec 32} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkExprMkBinderSpec tag seed (rt, nm, ty, body, bi, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkExprMkBinderSpec tag seed (rt, nm, ty, body, bi, ()) m Q2 (fun _ _ _ _ => False)) :
    lkExprMkBinderSpec tag seed (rt, nm, ty, body, bi, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨th1, bh1, td1, bd1, regs1, live1, rm1, R1, ht1, hb1, hm1, hO1, hK1⟩
  rcases h2 with ⟨th2, bh2, td2, bd2, regs2, live2, rm2, R2, ht2, hb2, hm2, _, hK2⟩
  obtain ⟨rfl, rfl⟩ := zq_exprObjDataAt_det ht1 ht2
  obtain ⟨rfl, rfl⟩ := zq_exprObjDataAt_det hb1 hb2
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨th1, bh1, td1, bd1, regs1, live1, rm1, Eq mR1, ht1, hb1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ h2a => lkCps_mono lkDecCoreSpec_mono h2a fun _ _ h3a =>
        lkCps_mono lkDecCoreSpec_mono h3a fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
       cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
       cell64 (p + 32#64) (lkExprBinderData seed td1 bd1) ⋆
       cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
       region (p + 41#64) (cap - 41) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr tag 3 9) ⋆
        cell64 (p + 8#64) nm ⋆ cell64 (p + 16#64) ty ⋆ cell64 (p + 24#64) body ⋆
        cell64 (p + 32#64) (lkExprBinderData seed td1 bd1) ⋆
        cell (t := i8) (p + 40#64) ((bi &&& 3#32).setWidth 8) ⋆
        region (p + 41#64) (cap - 41)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_nameMkStr_conj_nz {rt pre s : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkNameMkStrSpec (rt, pre, s, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkNameMkStrSpec (rt, pre, s, ()) m Q2 (fun _ _ _ _ => False)) :
    lkNameMkStrSpec (rt, pre, s, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨ph1, bs1, regs1, live1, rm1, R1, hN1, hS1, hm1, hO1, hK1⟩
  rcases h2 with ⟨ph2, bs2, regs2, live2, rm2, R2, hN2, hS2, hm2, _, hK2⟩
  have hph := zq_nameHashAt_det hN1 hN2; subst hph
  have hbs := zq_stringMemAt_det hS1 hS2; subst hbs
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨ph1, bs1, regs1, live1, rm1, Eq mR1, hN1, hS1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecCoreSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ h2a => lkCps_mono lkDecCoreSpec_mono h2a fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
       cell64 (p + 24#64) (lkMixHash ph1 (lkHashStrBytes bs1 11#64)) ⋆
       region (p + 32#64) (cap - 32) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
        cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
        cell64 (p + 24#64) (lkMixHash ph1 (lkHashStrBytes bs1 11#64)) ⋆
        region (p + 32#64) (cap - 32)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_nameMkStrExtDec_conj_nz {rt pre s : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkNameMkStrExtDecSpec (rt, pre, s, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkNameMkStrExtDecSpec (rt, pre, s, ()) m Q2 (fun _ _ _ _ => False)) :
    lkNameMkStrExtDecSpec (rt, pre, s, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  rcases h1 with ⟨ph1, bs1, regs1, live1, rm1, R1, hN1, hS1, hm1, hO1, hK1⟩
  rcases h2 with ⟨ph2, bs2, regs2, live2, rm2, R2, hN2, hS2, hm2, _, hK2⟩
  have hph := zq_nameHashAt_det hN1 hN2; subst hph
  have hbs := zq_stringMemAt_det hS1 hS2; subst hbs
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨ph1, bs1, regs1, live1, rm1, Eq mR1, hN1, hS1, by fperm hm1',
    fun m1 ho hm1a => lkCps_mono lkDecExtOrDecodeSpec_mono
      (hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
        ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t))
      (fun _ _ h2a => lkCps_mono lkDecExtOrDecodeSpec_mono h2a fun _ _ hq =>
        ⟨hq, fun h => absurd rfl h⟩),
    fun p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm'⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert p cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
       cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
       cell64 (p + 24#64) (lkMixHash ph1 (lkHashStrBytes bs1 11#64)) ⋆
       region (p + 32#64) (cap - 32) ⋆ Rx) m' := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm' :
      ((MultiHeapInv rt regs' (live1.insert p cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
        cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
        cell64 (p + 24#64) (lkMixHash ph1 (lkHashStrBytes bs1 11#64)) ⋆
        region (p + 32#64) (cap - 32)) ⋆ Eq mR1) m')
    fperm t
  exact ⟨hK1 p m' ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩,
    fun _ => hK2 p m'
      ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩⟩

private theorem zq_quotMkName_conj_nz {rt pre spec : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkNameSpec (rt, pre, spec, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkNameSpec (rt, pre, spec, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkNameSpec (rt, pre, spec, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkNameSpec] at h1 h2 ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at h1 h2 ⊢; exact ⟨h1, fun h => absurd rfl h⟩
  rw [ite_eq_right hgt] at h1 h2 ⊢
  rcases h1 with ⟨regs1, live1, rm1, R1, hm1, hO1, hK1⟩
  rcases h2 with ⟨regs2, live2, rm2, R2, hm2, _, hK2⟩
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨regs1, live1, rm1, Eq mR1, by fperm hm1',
    fun m1 ho hm1a => ⟨hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
      ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t),
      fun h => absurd rfl h⟩,
    fun s m1 ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm1s⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert s cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
       cell64 (s + 8#64) ((spec >>> 48) + 1#64) ⋆ cell64 (s + 16#64) ((spec >>> 48) + 1#64) ⋆
       cell64 (s + 24#64) ((spec >>> 32) &&& 0xFFFF#64) ⋆
       bytes (s + 32#64) (lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64) ++ [0]) ⋆
       region (s + BitVec.ofNat 64 (32 + ((spec >>> 48) + 1#64).toNat))
         (cap - (32 + ((spec >>> 48) + 1#64).toNat)) ⋆ Rx) m1 := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm1s :
      ((MultiHeapInv rt regs' (live1.insert s cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) ((spec >>> 48) + 1#64) ⋆ cell64 (s + 16#64) ((spec >>> 48) + 1#64) ⋆
        cell64 (s + 24#64) ((spec >>> 32) &&& 0xFFFF#64) ⋆
        bytes (s + 32#64) (lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64) ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + ((spec >>> 48) + 1#64).toNat))
          (cap - (32 + ((spec >>> 48) + 1#64).toNat))) ⋆ Eq mR1) m1)
    fperm t
  exact lkCps_mono lkIncSpec_mono
    (zq_inc_conj (hK1 s m1 ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩)
      (hK2 s m1 ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩))
    fun () m2 ⟨ha, hb⟩ => zq_nameMkStr_conj_nz ha hb

private theorem zq_sfQuotMkNameReal_conj_nz {rt pre spec : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]}
    (h1 : sfQuotMkNameRealSpec (rt, pre, spec, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : sfQuotMkNameRealSpec (rt, pre, spec, ()) m Q2 (fun _ _ _ _ => False)) :
    sfQuotMkNameRealSpec (rt, pre, spec, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [sfQuotMkNameRealSpec] at h1 h2 ⊢
  by_cases hgt : 4 < (spec >>> 48).toNat
  · rw [ite_eq_left hgt] at h1 h2 ⊢; exact ⟨h1, fun h => absurd rfl h⟩
  rw [ite_eq_right hgt] at h1 h2 ⊢
  rcases h1 with ⟨regs1, live1, rm1, R1, hm1, hO1, hK1⟩
  rcases h2 with ⟨regs2, live2, rm2, R2, hm2, _, hK2⟩
  obtain ⟨mR1, hm1', hR1⟩ := sep_tighten_r (by fperm hm1 :
    ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ R1) m)
  obtain ⟨mR2, hm2', hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m)
  obtain ⟨rfl, rfl, rfl, hRmEq⟩ := zq_mh_rm_det (by fperm hm1') (by fperm hm2')
  refine ⟨regs1, live1, rm1, Eq mR1, by fperm hm1',
    fun m1 ho hm1a => ⟨hO1 m1 ho (by have t := sep_mono_r (fun _ h => h ▸ hR1) (by fperm hm1a :
      ((MultiHeapInv rt regs1 live1 ⋆ lkRtMetaMem rt rm1) ⋆ Eq mR1) m1); fperm t),
      fun h => absurd rfl h⟩,
    fun s m1 ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hm1s⟩ => ?_⟩
  have hlift : ∀ {Rx : Mem 64 → Prop}, Rx mR1 →
      (MultiHeapInv rt regs' (live1.insert s cap) ⋆
       lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
       LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
       cell64 (s + 8#64) ((spec >>> 48) + 1#64) ⋆ cell64 (s + 16#64) ((spec >>> 48) + 1#64) ⋆
       cell64 (s + 24#64) ((spec >>> 32) &&& 0xFFFF#64) ⋆
       bytes (s + 32#64) (lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64) ++ [0]) ⋆
       region (s + BitVec.ofNat 64 (32 + ((spec >>> 48) + 1#64).toNat))
         (cap - (32 + ((spec >>> 48) + 1#64).toNat)) ⋆ Rx) m1 := fun hRx => by
    have t := sep_mono_r (fun _ h => h ▸ hRx) (by fperm hm1s :
      ((MultiHeapInv rt regs' (live1.insert s cap) ⋆
        lkRtMetaMem rt { rm1 with liveObjs := (BitVec.ofNat 64 rm1.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) ((spec >>> 48) + 1#64) ⋆ cell64 (s + 16#64) ((spec >>> 48) + 1#64) ⋆
        cell64 (s + 24#64) ((spec >>> 32) &&& 0xFFFF#64) ⋆
        bytes (s + 32#64) (lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64) ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + ((spec >>> 48) + 1#64).toNat))
          (cap - (32 + ((spec >>> 48) + 1#64).toNat))) ⋆ Eq mR1) m1)
    fperm t
  exact lkCps_mono lkIncSpec_mono
    (zq_inc_conj (hK1 s m1 ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, hlift hR1⟩)
      (hK2 s m1 ⟨regs', cap, h1a, h2a, h3a, h4a, h5a, h6a, h7a, by rw [← hRmEq]; exact hlift hR2⟩))
    fun () m2 ⟨ha, hb⟩ => zq_nameMkStrExtDec_conj_nz ha hb

public theorem zq_sfQuotMkNameExpReal_conj_ok {rt pre spec : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [.bool, i64, i32]}
    (h1 : sfQuotMkNameExpRealSpec (rt, pre, spec, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : sfQuotMkNameExpRealSpec (rt, pre, spec, ()) m Q2 (fun _ _ _ _ => False)) :
    sfQuotMkNameExpRealSpec (rt, pre, spec, ()) m
      (fun (ok, nm, err, ()) m' =>
        Q1 (ok, nm, err, ()) m' ∧ (ok = true → Q2 (true, nm, 0#32, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [sfQuotMkNameExpRealSpec] at h1 h2 ⊢
  refine lkCps_mono sfQuotMkNameRealSpec_mono (zq_sfQuotMkNameReal_conj_nz h1 h2)
    fun ⟨nm, ⟨⟩⟩ m' ⟨ha, hb⟩ => ?_
  dsimp only at ha hb ⊢
  by_cases h0 : nm = 0#64
  · rw [ite_eq_left h0] at ha ⊢; exact ⟨ha, fun hc => Bool.noConfusion hc⟩
  · rw [ite_eq_right h0] at ha ⊢
    have hb' := hb h0; rw [ite_eq_right h0] at hb'; exact ⟨ha, fun _ => hb'⟩

private theorem zq_quotMkForall_conj_nz {rt nmSpec dom body : BitVec 64} {bi : BitVec 32}
    {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkForallSpec] at h1 h2 ⊢
  by_cases h0 : dom = 0#64 ∨ body = 0#64
  · rw [ite_eq_left h0] at h1 h2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h1b =>
      lkCps_mono lkDecCoreSpec_mono h1b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  rw [ite_eq_right h0] at h1 h2 ⊢
  refine lkCps_mono lkQuotMkNameSpec_mono_q (zq_quotMkName_conj_nz h1 h2)
    fun ⟨nm, ⟨⟩⟩ m1 ⟨ha, hb⟩ => ?_
  dsimp only at ha hb ⊢
  by_cases hnm : nm = 0#64
  · rw [ite_eq_left hnm] at ha ⊢
    exact lkCps_mono lkDecCoreSpec_mono ha fun _ _ h1b =>
      lkCps_mono lkDecCoreSpec_mono h1b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  · rw [ite_eq_right hnm] at ha ⊢
    have hb' := hb hnm; rw [ite_eq_right hnm] at hb'
    exact zq_exprMkBinder_conj_nz ha hb'

private theorem zq_quotMkApp_conj_nz {rt f a : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkAppSpec (rt, f, a, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkAppSpec (rt, f, a, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkAppSpec (rt, f, a, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkAppSpec] at h1 h2 ⊢
  by_cases h0 : f = 0#64 ∨ a = 0#64
  · rw [ite_eq_left h0] at h1 h2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h1b =>
      lkCps_mono lkDecCoreSpec_mono h1b fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  rw [ite_eq_right h0] at h1 h2 ⊢
  exact zq_exprMkApp_conj_nz h1 h2

private theorem zq_quotMkApp3_conj_nz {rt f a b c : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkApp3Spec (rt, f, a, b, c, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkApp3Spec (rt, f, a, b, c, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkApp3Spec (rt, f, a, b, c, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkApp3Spec, lkQuotMkApp2Spec] at h1 h2 ⊢
  refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_quotMkApp_conj_nz h1 h2)
    fun ⟨fa, ⟨⟩⟩ m1 ⟨ha, hb⟩ => ?_
  by_cases hfa : fa = 0#64
  · subst hfa
    have h0 : ∀ m2, lkCps lkQuotMkAppSpec (rt, 0#64, b, ()) (fun (fab, ()) =>
        lkCps lkQuotMkAppSpec (rt, fab, c, ()) Q1) m2 →
        lkCps lkQuotMkAppSpec (rt, 0#64, b, ()) (fun (fab, ()) =>
          lkCps lkQuotMkAppSpec (rt, fab, c, ()) (fun (r, ()) m' =>
            Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))) m2 := by
      intro m2 h
      change lkQuotMkAppSpec (rt, 0#64, b, ()) m2 _ (fun _ _ _ _ => False) at h ⊢
      dsimp only [lkQuotMkAppSpec] at h ⊢
      rw [ite_eq_left (Or.inl rfl)] at h ⊢
      refine lkCps_mono lkDecCoreSpec_mono h fun _ _ h2a =>
        lkCps_mono lkDecCoreSpec_mono h2a fun _ _ h3a => ?_
      change lkQuotMkAppSpec (rt, 0#64, c, ()) _ _ (fun _ _ _ _ => False) at h3a ⊢
      dsimp only [lkQuotMkAppSpec] at h3a ⊢
      rw [ite_eq_left (Or.inl rfl)] at h3a ⊢
      exact lkCps_mono lkDecCoreSpec_mono h3a fun _ _ h4a =>
        lkCps_mono lkDecCoreSpec_mono h4a fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
    exact h0 m1 ha
  refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_quotMkApp_conj_nz ha (hb hfa))
    fun ⟨fab, ⟨⟩⟩ m2 ⟨ha2, hb2⟩ => ?_
  by_cases hfab : fab = 0#64
  · subst hfab
    change lkQuotMkAppSpec (rt, 0#64, c, ()) m2 _ (fun _ _ _ _ => False) at ha2 ⊢
    dsimp only [lkQuotMkAppSpec] at ha2 ⊢; rw [ite_eq_left (Or.inl rfl)] at ha2 ⊢
    exact lkCps_mono lkDecCoreSpec_mono ha2 fun _ _ h3a =>
      lkCps_mono lkDecCoreSpec_mono h3a fun _ _ hq => ⟨hq, fun h => absurd rfl h⟩
  exact zq_quotMkApp_conj_nz ha2 (hb2 hfab)

private theorem zq_quotMkConst1_conj_nz {rt nm lvl : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkConst1Spec (rt, nm, lvl, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkConst1Spec (rt, nm, lvl, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkConst1Spec (rt, nm, lvl, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkConst1Spec] at h1 h2 ⊢
  refine lkCps_mono lkIncSpec_mono (zq_inc_conj h1 h2) fun () m1 ⟨ha1, hb1⟩ => ?_
  refine lkCps_mono lkListConsSpec_mono_q (zq_listCons_conj_nz ha1 hb1)
    fun ⟨us, ⟨⟩⟩ m2 ⟨ha2, hb2⟩ => ?_
  dsimp only at ha2 hb2 ⊢
  by_cases hus : us = 0#64
  · rw [ite_eq_left hus] at ha2 ⊢; exact ⟨ha2, fun h => absurd rfl h⟩
  · rw [ite_eq_right hus] at ha2 ⊢
    have hb2' := hb2 hus; rw [ite_eq_right hus] at hb2'
    exact lkCps_mono lkIncSpec_mono (zq_inc_conj ha2 hb2') fun () m3 ⟨ha3, hb3⟩ =>
      zq_exprMkConst_conj_nz ha3 hb3

private theorem zq_forall_null_nz {rt nmSpec dom body : BitVec 64} {bi : BitVec 32} {m : Mem 64}
    {Q1 Q2 : Post [i64]} (h0 : dom = 0#64 ∨ body = 0#64)
    (h : lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m Q1 (fun _ _ _ _ => False)) :
    lkQuotMkForallSpec (rt, nmSpec, dom, body, bi, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkForallSpec] at h ⊢; rw [ite_eq_left h0] at h ⊢
  exact lkCps_mono lkDecCoreSpec_mono h fun _ _ h1 =>
    lkCps_mono lkDecCoreSpec_mono h1 fun _ _ hq => ⟨hq, fun hc => absurd rfl hc⟩

private theorem zq_quotMkRelTy_conj_nz {rt : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkRelTySpec (rt, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkRelTySpec (rt, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkRelTySpec (rt, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkRelTySpec] at h1 h2 ⊢
  refine lkCps_mono lkExprMkSortSpec_mono_q (zq_exprMkSort_conj_nz h1 h2)
    fun ⟨prop, ⟨⟩⟩ m1 ⟨ha1, hb1⟩ => ?_
  by_cases hp : prop = 0#64
  · subst hp
    exact lkCps_mono lkExprMkBVarSpec_mono_q ha1 fun ⟨b1, ⟨⟩⟩ m2 h2a =>
      lkCps_mono lkQuotMkForallSpec_mono_q
        (zq_forall_null_nz (Q2 := fun (r, ()) _ => r = 0#64) (Or.inr rfl) h2a)
        fun ⟨in1, ⟨⟩⟩ m3 ⟨h3a, h3z⟩ =>
          lkCps_mono lkExprMkBVarSpec_mono_q h3a fun ⟨b0, ⟨⟩⟩ m4 h4a =>
            zq_forall_null_nz (Or.inr (Classical.byContradiction fun hne => hne (h3z hne))) h4a
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zq_exprMkBVar_conj_nz ha1 (hb1 hp))
    fun ⟨b1, ⟨⟩⟩ m2 ⟨ha2, hb2⟩ => ?_
  by_cases hb10 : b1 = 0#64
  · subst hb10
    exact lkCps_mono lkQuotMkForallSpec_mono_q
      (zq_forall_null_nz (Q2 := fun (r, ()) _ => r = 0#64) (Or.inl rfl) ha2)
      fun ⟨in1, ⟨⟩⟩ m3 ⟨h3a, h3z⟩ =>
        lkCps_mono lkExprMkBVarSpec_mono_q h3a fun ⟨b0, ⟨⟩⟩ m4 h4a =>
          zq_forall_null_nz (Or.inr (Classical.byContradiction fun hne => hne (h3z hne))) h4a
  refine lkCps_mono lkQuotMkForallSpec_mono_q (zq_quotMkForall_conj_nz ha2 (hb2 hb10))
    fun ⟨in1, ⟨⟩⟩ m3 ⟨ha3, hb3⟩ => ?_
  by_cases hin0 : in1 = 0#64
  · subst hin0
    exact lkCps_mono lkExprMkBVarSpec_mono_q ha3 fun ⟨b0, ⟨⟩⟩ m4 h4a =>
      zq_forall_null_nz (Or.inr rfl) h4a
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zq_exprMkBVar_conj_nz ha3 (hb3 hin0))
    fun ⟨b0, ⟨⟩⟩ m4 ⟨ha4, hb4⟩ => ?_
  by_cases hb00 : b0 = 0#64
  · subst hb00; exact zq_forall_null_nz (Or.inl rfl) ha4
  exact zq_quotMkForall_conj_nz ha4 (hb4 hb00)

public theorem zq_levelMkParam_mono : SpecMono lkLevelMkParamSpec := by
  rintro ⟨rt, nm, ⟨⟩⟩ m Q1 Q2 _ _ ⟨nh, regs, live, rm, R, hAt, hm, hO, hK⟩ hi
  exact ⟨nh, regs, live, rm, R, hAt, hm,
    fun m1 ho hm1 => lkCps_mono lkDecCoreSpec_mono (hO m1 ho hm1) fun _ _ hq => hi _ _ hq,
    fun p m' hp => hi _ _ (hK p m' hp)⟩

public theorem zq_quotMkExpectedEqType_conj_nz {rt uName : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkExpectedEqTypeSpec (rt, uName, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  dsimp only [lkQuotMkExpectedEqTypeSpec] at h1 h2 ⊢
  refine lkCps_mono lkIncSpec_mono (zq_inc_conj h1 h2) fun () m1 ⟨ha1, hb1⟩ => ?_
  refine lkCps_mono zq_levelMkParam_mono (zq_levelMkParam_conj_nz ha1 hb1)
    fun ⟨u, ⟨⟩⟩ m2 ⟨ha2, hb2⟩ => ?_
  dsimp only at ha2 hb2 ⊢
  by_cases hu : u = 0#64
  · rw [ite_eq_left hu] at ha2 ⊢; exact ⟨ha2, fun h => absurd rfl h⟩
  rw [ite_eq_right hu] at ha2 ⊢
  have hb2' := hb2 hu; rw [ite_eq_right hu] at hb2'
  refine lkCps_mono lkExprMkSortSpec_mono_q (zq_exprMkSort_conj_nz ha2 hb2')
    fun ⟨su, ⟨⟩⟩ m3 ⟨ha3, hb3⟩ => ?_
  by_cases hsu : su = 0#64
  · subst hsu
    exact lkCps_mono lkQuotMkRelTySpec_mono_q ha3 fun ⟨rel, ⟨⟩⟩ m4 h4a =>
      zq_forall_null_nz (Or.inl rfl) h4a
  refine lkCps_mono lkQuotMkRelTySpec_mono_q (zq_quotMkRelTy_conj_nz ha3 (hb3 hsu))
    fun ⟨rel, ⟨⟩⟩ m4 ⟨ha4, hb4⟩ => ?_
  by_cases hrel : rel = 0#64
  · subst hrel; exact zq_forall_null_nz (Or.inr rfl) ha4
  exact zq_quotMkForall_conj_nz ha4 (hb4 hrel)

private theorem zq_app0_zero {rt x y : BitVec 64} {m : Mem 64} {P : Post [i64]}
    (hxy : x = 0#64 ∨ y = 0#64) (hp : lkCps lkQuotMkAppSpec (rt, x, y, ()) P m) :
    lkCps lkQuotMkAppSpec (rt, x, y, ()) (fun (r, ()) m' => P (r, ()) m' ∧ r = 0#64) m := by
  change lkQuotMkAppSpec (rt, x, y, ()) m _ (fun _ _ _ _ => False) at hp ⊢
  dsimp only [lkQuotMkAppSpec] at hp ⊢; rw [ite_eq_left hxy] at hp ⊢
  exact lkCps_mono lkDecCoreSpec_mono hp fun _ _ h1 =>
    lkCps_mono lkDecCoreSpec_mono h1 fun _ _ h2 => ⟨h2, rfl⟩

private theorem zq_refl_tail_null {rt u aTy body : BitVec 64} {m : Mem 64} {Q1 Q2 : Post [i64]}
    (h0 : aTy = 0#64 ∨ body = 0#64)
    (h : lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, body, 0#32, ()) (fun (piA, ()) =>
      lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
      lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ()) Q1)) m) :
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, body, 0#32, ()) (fun (piA, ()) =>
      lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
      lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ())
        (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m')))) m :=
  lkCps_mono lkQuotMkForallSpec_mono_q
    (zq_forall_null_nz (Q2 := fun (r, ()) _ => r = 0#64) h0 h)
    fun ⟨_, ⟨⟩⟩ _ ⟨h1a, h1z⟩ =>
      lkCps_mono lkExprMkSortSpec_mono_q h1a fun ⟨_, ⟨⟩⟩ _ h2a =>
        zq_forall_null_nz (Or.inr (Classical.byContradiction fun hne => hne (h1z hne))) h2a

private theorem zq_app3_null_zero {rt f a b c : BitVec 64} {m : Mem 64} {P : Post [i64]}
    (h0 : f = 0#64 ∨ a = 0#64 ∨ b = 0#64 ∨ c = 0#64)
    (h : lkCps lkQuotMkApp3Spec (rt, f, a, b, c, ()) P m) :
    lkCps lkQuotMkApp3Spec (rt, f, a, b, c, ())
      (fun (r, ()) m' => P (r, ()) m' ∧ r = 0#64) m := by
  change lkCps lkQuotMkAppSpec (rt, f, a, ()) (fun (fa, ()) =>
    lkCps lkQuotMkAppSpec (rt, fa, b, ()) (fun (fab, ()) =>
    lkCps lkQuotMkAppSpec (rt, fab, c, ()) P)) m at h
  change lkCps lkQuotMkAppSpec (rt, f, a, ()) (fun (fa, ()) =>
    lkCps lkQuotMkAppSpec (rt, fa, b, ()) (fun (fab, ()) =>
    lkCps lkQuotMkAppSpec (rt, fab, c, ()) (fun (r, ()) m' => P (r, ()) m' ∧ r = 0#64))) m
  rcases h0 with rfl | rfl | rfl | rfl
  · refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_app0_zero (Or.inl rfl) h) ?_
    rintro ⟨_, ⟨⟩⟩ _ ⟨h1, rfl⟩
    refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_app0_zero (Or.inl rfl) h1) ?_
    rintro ⟨_, ⟨⟩⟩ _ ⟨h2, rfl⟩
    exact zq_app0_zero (Or.inl rfl) h2
  · refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_app0_zero (Or.inr rfl) h) ?_
    rintro ⟨_, ⟨⟩⟩ _ ⟨h1, rfl⟩
    refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_app0_zero (Or.inl rfl) h1) ?_
    rintro ⟨_, ⟨⟩⟩ _ ⟨h2, rfl⟩
    exact zq_app0_zero (Or.inl rfl) h2
  · refine lkCps_mono lkQuotMkAppSpec_mono_q h fun ⟨_, ⟨⟩⟩ _ h1 => ?_
    refine lkCps_mono lkQuotMkAppSpec_mono_q (zq_app0_zero (Or.inr rfl) h1) ?_
    rintro ⟨_, ⟨⟩⟩ _ ⟨h2, rfl⟩
    exact zq_app0_zero (Or.inl rfl) h2
  · exact lkCps_mono lkQuotMkAppSpec_mono_q h fun ⟨_, ⟨⟩⟩ _ h1 =>
      lkCps_mono lkQuotMkAppSpec_mono_q h1 fun ⟨_, ⟨⟩⟩ _ h2 => zq_app0_zero (Or.inr rfl) h2

public theorem zq_quotMkExpectedEqReflType_conj_nz {rt nmEq uName : BitVec 64} {m : Mem 64}
    {Q1 Q2 : Post [i64]}
    (h1 : lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m Q1 (fun _ _ _ _ => False))
    (h2 : lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m Q2 (fun _ _ _ _ => False)) :
    lkQuotMkExpectedEqReflTypeSpec (rt, nmEq, uName, ()) m
      (fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m'))
      (fun _ _ _ _ => False) := by
  let kTail (u : BitVec 64) (Q : Post [i64]) (body : BitVec 64) (mx : Mem 64) : Prop :=
    lkCps lkExprMkBVarSpec (rt, lkBox 0#64, ()) (fun (aTy, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x0001000100000061#64, aTy, body, 0#32, ()) (fun (piA, ()) =>
    lkCps lkExprMkSortSpec (rt, u, ()) (fun (su, ()) =>
    lkCps lkQuotMkForallSpec (rt, 0x000200010000B1CE#64, su, piA, 1#32, ()) Q))) mx
  let Qout : Post [i64] := fun (r, ()) m' => Q1 (r, ()) m' ∧ (r ≠ 0#64 → Q2 (r, ()) m')
  have hApp3Null : ∀ {u f a b c : BitVec 64} {mx : Mem 64},
      (f = 0#64 ∨ a = 0#64 ∨ b = 0#64 ∨ c = 0#64) →
      lkCps lkQuotMkApp3Spec (rt, f, a, b, c, ()) (fun (body, ()) => kTail u Q1 body) mx →
      lkCps lkQuotMkApp3Spec (rt, f, a, b, c, ()) (fun (body, ()) => kTail u Qout body) mx := by
    intro u f a b c mx h0 h
    refine lkCps_mono lkQuotMkApp3Spec_mono_q (zq_app3_null_zero h0 h) ?_
    rintro ⟨_, ⟨⟩⟩ _ ⟨h4, rfl⟩
    exact lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 => zq_refl_tail_null (Or.inr rfl) h5
  dsimp only [lkQuotMkExpectedEqReflTypeSpec] at h1 h2 ⊢
  refine lkCps_mono lkIncSpec_mono (zq_inc_conj h1 h2) fun () m1 ⟨ha1, hb1⟩ => ?_
  refine lkCps_mono zq_levelMkParam_mono (zq_levelMkParam_conj_nz ha1 hb1)
    fun ⟨u, ⟨⟩⟩ m2 ⟨ha2, hb2⟩ => ?_
  dsimp only at ha2 hb2 ⊢
  by_cases hu : u = 0#64
  · rw [ite_eq_left hu] at ha2 ⊢; exact ⟨ha2, fun h => absurd rfl h⟩
  rw [ite_eq_right hu] at ha2 ⊢
  have hb2' := hb2 hu; rw [ite_eq_right hu] at hb2'
  refine lkCps_mono lkQuotMkConst1Spec_mono_q (zq_quotMkConst1_conj_nz ha2 hb2')
    fun ⟨eqU, ⟨⟩⟩ m3 ⟨ha3, hb3⟩ => ?_
  by_cases heqU : eqU = 0#64
  · subst heqU
    exact lkCps_mono lkExprMkBVarSpec_mono_q ha3 fun _ _ h4 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h4 fun _ _ h5 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 => hApp3Null (Or.inl rfl) h6
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zq_exprMkBVar_conj_nz ha3 (hb3 heqU))
    fun ⟨b1, ⟨⟩⟩ m4 ⟨ha4, hb4⟩ => ?_
  by_cases hb10 : b1 = 0#64
  · subst hb10
    exact lkCps_mono lkExprMkBVarSpec_mono_q ha4 fun _ _ h5 =>
      lkCps_mono lkExprMkBVarSpec_mono_q h5 fun _ _ h6 => hApp3Null (Or.inr (Or.inl rfl)) h6
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zq_exprMkBVar_conj_nz ha4 (hb4 hb10))
    fun ⟨b0a, ⟨⟩⟩ m5 ⟨ha5, hb5⟩ => ?_
  by_cases hb0a0 : b0a = 0#64
  · subst hb0a0
    exact lkCps_mono lkExprMkBVarSpec_mono_q ha5 fun _ _ h6 =>
      hApp3Null (Or.inr (Or.inr (Or.inl rfl))) h6
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zq_exprMkBVar_conj_nz ha5 (hb5 hb0a0))
    fun ⟨b0b, ⟨⟩⟩ m6 ⟨ha6, hb6⟩ => ?_
  by_cases hb0b0 : b0b = 0#64
  · subst hb0b0; exact hApp3Null (Or.inr (Or.inr (Or.inr rfl))) ha6
  refine lkCps_mono lkQuotMkApp3Spec_mono_q (zq_quotMkApp3_conj_nz ha6 (hb6 hb0b0))
    fun ⟨body, ⟨⟩⟩ m7 ⟨ha7, hb7⟩ => ?_
  by_cases hbd : body = 0#64
  · subst hbd
    exact lkCps_mono lkExprMkBVarSpec_mono_q ha7 fun _ _ h8 => zq_refl_tail_null (Or.inr rfl) h8
  refine lkCps_mono lkExprMkBVarSpec_mono_q (zq_exprMkBVar_conj_nz ha7 (hb7 hbd))
    fun ⟨aTy, ⟨⟩⟩ m8 ⟨ha8, hb8⟩ => ?_
  by_cases haTy0 : aTy = 0#64
  · subst haTy0; exact zq_refl_tail_null (Or.inl rfl) ha8
  refine lkCps_mono lkQuotMkForallSpec_mono_q (zq_quotMkForall_conj_nz ha8 (hb8 haTy0))
    fun ⟨piA, ⟨⟩⟩ m9 ⟨ha9, hb9⟩ => ?_
  by_cases hpiA : piA = 0#64
  · subst hpiA
    exact lkCps_mono lkExprMkSortSpec_mono_q ha9 fun _ _ h10 => zq_forall_null_nz (Or.inr rfl) h10
  refine lkCps_mono lkExprMkSortSpec_mono_q (zq_exprMkSort_conj_nz ha9 (hb9 hpiA))
    fun ⟨su, ⟨⟩⟩ m10 ⟨ha10, hb10⟩ => ?_
  by_cases hsu : su = 0#64
  · subst hsu; exact zq_forall_null_nz (Or.inl rfl) ha10
  exact zq_quotMkForall_conj_nz ha10 (hb10 hsu)

/-! ## 2. Real-`sfDecRealSpec` `univEnvAt_quotMkNameExp_real_step` (`0` `ExtraLivePinSafe`!) -/

private theorem zq_allocCap_le_64 {n : Nat} (h : n ≤ 64) : allocCap n ≤ 2 ^ 64 := by
  unfold allocCap
  rw [ite_eq_left (by omega : n ≤ 2048)]
  unfold slabSizeToClass
  by_cases h1 : n ≤ 16
  · rw [ite_eq_left h1]; decide
  · rw [ite_eq_right h1, ite_eq_left (by omega : n ≤ 128)]
    have hk : (n - 1) >>> 4 ≤ 3 := by
      have : (n - 1) >>> 4 = (n - 1) / 16 := Nat.shiftRight_eq_div_pow (n - 1) 4
      omega
    rcases (by omega : (n - 1) >>> 4 = 0 ∨ (n - 1) >>> 4 = 1 ∨ (n - 1) >>> 4 = 2 ∨
        (n - 1) >>> 4 = 3) with h0 | h0 | h0 | h0 <;> rw [h0] <;> decide

private theorem zq_alloc_string {rt s : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv}
    {eqQ : Bool} {H : LkHeapMap} {regs regs' : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {k : Nat} {bs : List UInt8} {ulen : BitVec 64} {cap : Nat}
    {m m' mR : Mem 64}
    (hlen : bs.length ≤ 4) (hs0 : s ≠ 0#64) (hsns : isTaggedScalar s = false)
    (hsal : s.toNat % 16 = 0) (hcapGe : 32 + (bs.length + 1) ≤ cap)
    (hcapEq : cap = allocCap (32 + (bs.length + 1))) (hfresh : live s = none)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert s cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 16#64) (BitVec.ofNat 64 (bs.length + 1)) ⋆
      cell64 (s + 24#64) ulen ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + (bs.length + 1)))
        (cap - (32 + (bs.length + 1))) ⋆ Eq mR) m') :
    let o : LkHeapObj :=
      { hdr := lkMkStringHdr, cap := cap,
        pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
    H s = none ∧ FreshAllocLog H (H.insert s o) (fun _ _ => False) ∧
    LiveStrIn (H.insert s o) s bs ∧
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert s o) m' := by
  dsimp only
  let o : LkHeapObj :=
    { hdr := lkMkStringHdr, cap := cap,
      pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
  have hcap64 : cap ≤ 2 ^ 64 := hcapEq ▸ zq_allocCap_le_64 (by omega)
  have hwfO : o.pay.Wf o.hdr o.cap := by
    dsimp only [o, LkObjPayload.Wf, lkMkStringHdr, lkTagString]
    exact ⟨rfl, by omega, Nat.le_refl _, by simp, hcapGe, hcap64⟩
  have hcsO : LkObjCsSzWf o := fun _ _ h => by cases h
  have hmO : (MultiHeapInv rt regs' (live.insert s o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr s ⋆ Eq mR) m' := by
    dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
    have hdl : (bs ++ [0]).length = bs.length + 1 := by simp
    rw [hdl, BitVec.ofNat_toNat, BitVec.setWidth_eq]; fperm hm'
  obtain ⟨hnone, hle, hEnv'⟩ := univEnvAt_alloc_obj hs0 hsns hsal
    (show (1#32 : BitVec 32) ≠ 0#32 by decide) hwfO hcsO rfl
    hfresh hEnv hm hmO
  have hlog : FreshAllocLog H (H.insert s o) (fun _ _ => False) :=
    ⟨⟨hle, fun q oq hq hnl => by
      have hne : q ≠ s := fun he => by rw [he, hnone] at hq; cases hq
      exact ⟨oq, by simp [LkHeapMap.insert, hne, hq], hnl⟩⟩,
     fun x ox h0x h1x c hc _ _ => by
       by_cases hxs : x = s
       · subst hxs; have := Option.some.inj (by simpa [LkHeapMap.insert] using h1x.symm)
         subst this; cases hc
       · simp only [LkHeapMap.insert, hxs, ↓reduceIte] at h1x; rw [h0x] at h1x; cases h1x⟩
  have hstr : LiveStrIn (H.insert s o) s bs :=
    ⟨hs0, hsns, by omega, Or.inl ⟨o, bs.length + 1, bs.length + 1, ulen.toNat,
      by simp [LkHeapMap.insert], rfl, rfl, by simp⟩⟩
  exact ⟨hnone, hlog, hstr, hEnv'⟩

private theorem zq_alloc_nameCtor {rt p pre s : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv}
    {eqQ : Bool} {H : LkHeapMap} {regs regs' : List RegionEntry} {live : AllocMap}
    {rm : LkRtMeta} {k : Nat} {preNm : LkName} {bs : List UInt8} {cap : Nat}
    {m m' mR : Mem 64}
    (hp0 : p ≠ 0#64) (hpns : isTaggedScalar p = false) (hpal : p.toNat % 16 = 0)
    (hcapGe : 32 ≤ cap) (hcapEq : cap = allocCap 32) (hfresh : live p = none)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hPre : LiveNameIn H pre preNm) (hStr : LiveStrIn H s bs)
    (hm : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mR) m)
    (hm' : (MultiHeapInv rt regs' (live.insert p cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆
      LeanObjHdr.bytesRep.atPtr p (lkMkCtorHdr 1 2 8) ⋆
      cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s ⋆
      cell64 (p + 24#64) (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)) ⋆
      region (p + 32#64) (cap - 32) ⋆ Eq mR) m') :
    let sc := scalarToBytes i64 (LkName.str preNm bs).hash
    let o : LkHeapObj := { hdr := lkMkCtorHdr 1 2 8, cap := cap, pay := .ctor [pre, s] sc }
    H p = none ∧
    FreshAllocLog H (H.insert p o)
      (fun x c => x = p ∧ c ∈ [pre, s] ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) ∧
    LiveNameIn (H.insert p o) p (.str preNm bs) ∧
    UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ (H.insert p o) m' := by
  dsimp only
  let sc := scalarToBytes i64 (LkName.str preNm bs).hash
  let o : LkHeapObj := { hdr := lkMkCtorHdr 1 2 8, cap := cap, pay := .ctor [pre, s] sc }
  have hscLen : sc.length = 8 := by dsimp only [sc, scalarToBytes]; exact Int.toBytes_length 8 _
  have hcap64 : cap ≤ 2 ^ 64 := hcapEq ▸ zq_allocCap_le_64 (by decide)
  have hwfO : o.pay.Wf o.hdr o.cap := by
    dsimp only [o, LkObjPayload.Wf, lkMkCtorHdr]; rw [hscLen]
    refine ⟨by decide, show (2#8).toNat = 2 by decide, show 2 ≤ lkMaxCtorNumObjs by decide,
      ?_, hcap64⟩
    show 8 + 2 * 8 + 8 ≤ cap; omega
  have hcsO : LkObjCsSzWf o := by
    have h0 := lkObjCsSzWf_mkCtor (tag := 1) (objs := [pre, s]) (sc := sc) (cap := cap)
      (by rw [hscLen]; show lkCtorAlignedSize 2 8 < 65536; decide)
      (by rw [hscLen]; show lkCtorAlignedSize 2 8 ≤ cap
          simpa [lkCtorAlignedSize, lkAlign8, lkCtorRawSize] using hcapGe)
    simpa [o, hscLen] using h0
  have hScBytes : bytes (p + 24#64) sc =
      cell64 (p + 24#64) (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)) := by
    show bytes (p + 24#64) (Int.toBytes 8 (BitVec.setWidth 64
        (lkMixHash preNm.hash (lkHashStrBytes bs 11#64))).toInt) =
      bytes (p + 24#64) (Int.toBytes 8 (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)).toInt)
    rw [BitVec.setWidth_eq]
  have hmO : (MultiHeapInv rt regs' (live.insert p o.cap) ⋆
      lkRtMetaMem rt { rm with liveObjs := k } ⋆ o.atPtr p ⋆ Eq mR) m' := by
    have hArr2 : array64 (p + 8#64) [pre, s] = (cell64 (p + 8#64) pre ⋆ cell64 (p + 16#64) s) := by
      simp only [array64, sep_emp]; rw [show p + 8#64 + 8 = p + 16#64 by bv_omega]
    dsimp only [o, LkHeapObj.atPtr, LkObjPayload.atPtr]
    rw [hArr2, hscLen, show (8 + [pre, s].length * 8 : Nat) = 24 from rfl,
      show BitVec.ofNat 64 24 = 24#64 from rfl,
      show BitVec.ofNat 64 (24 + 8) = 32#64 from rfl, hScBytes]
    fperm hm'
  obtain ⟨hnone, hle, hEnv'⟩ := univEnvAt_alloc_obj hp0 hpns hpal
    (show (1#32 : BitVec 32) ≠ 0#32 by decide) hwfO hcsO rfl
    hfresh hEnv hm hmO
  have hlog : FreshAllocLog H (H.insert p o)
      (fun x c => x = p ∧ c ∈ [pre, s] ∧ c ≠ 0#64 ∧ isTaggedScalar c = false) :=
    ⟨⟨hle, fun q oq hq hnl => by
      have hne : q ≠ p := fun he => by rw [he, hnone] at hq; cases hq
      exact ⟨oq, by simp [LkHeapMap.insert, hne, hq], hnl⟩⟩,
     fun x ox h0x h1x c hc hc0 hcns => by
       by_cases hxp : x = p
       · subst hxp; have := Option.some.inj (by simpa [LkHeapMap.insert] using h1x.symm)
         subst this; exact Or.inr ⟨rfl, hc, hc0, hcns⟩
       · simp only [LkHeapMap.insert, hxp, ↓reduceIte] at h1x; rw [h0x] at h1x; cases h1x⟩
  have hCtor : LkTwoZoneCtor (H.insert p o) LkPersistMap.empty p 1 [pre, s] sc :=
    ⟨hp0, hpns, Or.inl ⟨o, by simp [LkHeapMap.insert], rfl, rfl, rfl⟩⟩
  have hNm : LiveNameIn (H.insert p o) p (.str preNm bs) :=
    ⟨pre, s, hCtor, liveNameIn_mono hle hPre, liveStrIn_mono hle hStr⟩
  exact ⟨hnone, hlog, hNm, hEnv'⟩

private theorem zq_liveNameIn_hashAt {rt p : BitVec 64} {H : LkHeapMap} {nm : LkName}
    {m : Mem 64} (hInv : LkLiveHeapInv rt H m) (hNm : LiveNameIn H p nm) :
    lkNameHashAt p nm.hash m := by
  cases nm with
  | anonymous =>
    rcases hNm with rfl
    unfold lkNameHashAt; rw [ite_eq_left (by decide)]; rfl
  | str pre bs =>
    rcases hNm with ⟨pp, sp, ⟨hp0, hpns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
      dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
      dsimp only [LkObjPayload.atPtr] at hSep
      have hsc : bytes (p + 24#64) (scalarToBytes i64 (LkName.str pre bs).hash) =
          cell64 (p + 24#64) (LkName.str pre bs).hash := by
        show bytes (p + 24#64) (Int.toBytes 8 (BitVec.setWidth 64 (LkName.str pre bs).hash).toInt) =
          bytes (p + 24#64) (Int.toBytes 8 (LkName.str pre bs).hash.toInt)
        rw [BitVec.setWidth_eq]
      simp only [List.length_cons, List.length_nil] at hSep
      rw [show (8 + (0 + 1 + 1) * 8 : Nat) = 24 from rfl,
        show BitVec.ofNat 64 24 = 24#64 from rfl, hsc] at hSep
      unfold lkNameHashAt; rw [ite_eq_right (by rw [hpns]; decide)]
      exact ⟨_, by fperm hSep⟩
    · cases hp
  | num pre n =>
    rcases hNm with ⟨pp, np, ⟨hp0, hpns, ⟨o, ho, ht, _, hpay⟩ | ⟨_, hp, _⟩⟩, _, _⟩
    · obtain ⟨F, hSep⟩ := lkLiveHeapInv_obj_sep hInv ho
      dsimp only [LkHeapObj.atPtr] at hSep; rw [hpay] at hSep
      dsimp only [LkObjPayload.atPtr] at hSep
      have hsc : bytes (p + 24#64) (scalarToBytes i64 (LkName.num pre n).hash) =
          cell64 (p + 24#64) (LkName.num pre n).hash := by
        show bytes (p + 24#64) (Int.toBytes 8 (BitVec.setWidth 64 (LkName.num pre n).hash).toInt) =
          bytes (p + 24#64) (Int.toBytes 8 (LkName.num pre n).hash.toInt)
        rw [BitVec.setWidth_eq]
      simp only [List.length_cons, List.length_nil] at hSep
      rw [show (8 + (0 + 1 + 1) * 8 : Nat) = 24 from rfl,
        show BitVec.ofNat 64 24 = 24#64 from rfl, hsc] at hSep
      unfold lkNameHashAt; rw [ite_eq_right (by rw [hpns]; decide)]
      exact ⟨_, by fperm hSep⟩
    · cases hp

public section

/-- `sfQuotMkNameExpRealSpec` step on `UnivEnvAt ... eqQ` (`0` `ExtraLivePinSafe` when
`eqQ = false`!). -/
theorem univEnvAt_quotMkNameExp_real_step {rt : BitVec 64} {addrs : LkTcCallbackAddrs}
    {opsPtr envPtr pre spec : BitVec 64} {ExtFrame KeepMeta : Mem 64 → Prop} {lkenv : LkEnv}
    {eqQ : Bool} {H : LkHeapMap} {preNm : LkName} {m : Mem 64} {Q : Post [.bool, i64, i32]}
    (hblen : (spec >>> 48).toNat ≤ 4)
    (hEnv : UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H m)
    (hPre : LiveNameIn H pre preNm)
    (hSpec : sfQuotMkNameExpRealSpec (rt, pre, spec, ()) m Q (fun _ _ _ _ => False)) :
    let bs := lkQuotPackedBytes (spec >>> 48).toNat (spec &&& 0xFFFFFFFF#64)
    sfQuotMkNameExpRealSpec (rt, pre, spec, ()) m
      (fun (ok, nm, err, ()) m' =>
        Q (ok, nm, err, ()) m' ∧ (ok = false → err ≠ 0#32) ∧
        (ok = true → nm ≠ 0#64 ∧ ∃ H' s o_s o_nm,
          H s = none ∧ H nm = none ∧ s ≠ nm ∧
          H' s = some o_s ∧ o_s.pay.children = [] ∧
          H' nm = some o_nm ∧ o_nm.pay.children = [pre, s] ∧
          FreshAllocLog H H' (fun x c => x = nm ∧ c = pre ∧ isTaggedScalar pre = false) ∧
          (∀ eo, H pre = some eo → ∃ eo', H' pre = some eo' ∧ lkRcIsLastRef eo'.hdr.rc = false) ∧
          LiveNameIn H' nm (.str preNm bs) ∧
          UnivEnvAt rt addrs opsPtr envPtr ExtFrame KeepMeta lkenv eqQ H' m'))
      (fun _ _ _ _ => False) := by
  dsimp only [sfQuotMkNameExpRealSpec, lkCps, sfQuotMkNameRealSpec] at hSpec ⊢
  rw [ite_eq_right (by omega : ¬ 4 < (spec >>> 48).toNat)] at hSpec ⊢
  rcases hSpec with ⟨regs, live, rm, R, hm, hOom, hOk⟩
  obtain ⟨mR, hmR, hR⟩ := sep_tighten_r (by fperm hm :
    ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ R) m)
  let blen := spec >>> 48; let ulen := (spec >>> 32) &&& 0xFFFF#64
  let rawB := spec &&& 0xFFFFFFFF#64
  let bs := lkQuotPackedBytes blen.toNat rawB
  have hBlenLe : blen.toNat ≤ 4 := hblen
  have hBsLen : bs.length = blen.toNat := by simp [bs, lkQuotPackedBytes]
  have hSzEq : blen + 1#64 = BitVec.ofNat 64 (bs.length + 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [hBsLen, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hSzNat : (blen + 1#64).toNat = bs.length + 1 := by
    rw [hSzEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  refine ⟨regs, live, rm, Eq mR, by fperm hmR,
    fun m1 ho hm1 => by
      have hm1' : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ R) m1 := by
        have t := sep_mono_r (fun _ h => h ▸ hR)
          (by fperm hm1 : ((MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm) ⋆ Eq mR) m1)
        fperm t
      have h0 := hOom m1 ho hm1'; rw [ite_eq_left rfl] at h0 ⊢
      exact ⟨h0, fun _ => by decide, fun h => Bool.noConfusion h⟩,
    fun s m1 ⟨regs1, cap1, hgeom1, hs0, hsal, hsns, hcap1Ge, hcap1Eq, hfresh1, hm1⟩ => ?_⟩
  have hm1R : (MultiHeapInv rt regs1 (live.insert s cap1) ⋆
      lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
      cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
      cell64 (s + 24#64) ulen ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
      region (s + BitVec.ofNat 64 (32 + (blen + 1#64).toNat))
        (cap1 - (32 + (blen + 1#64).toNat)) ⋆ R) m1 := by
    have t := sep_mono_r (fun _ h => h ▸ hR) (by fperm hm1 :
      ((MultiHeapInv rt regs1 (live.insert s cap1) ⋆
        lkRtMetaMem rt { rm with liveObjs := (BitVec.ofNat 64 rm.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr s lkMkStringHdr ⋆
        cell64 (s + 8#64) (blen + 1#64) ⋆ cell64 (s + 16#64) (blen + 1#64) ⋆
        cell64 (s + 24#64) ulen ⋆ bytes (s + 32#64) (bs ++ [0]) ⋆
        region (s + BitVec.ofNat 64 (32 + (blen + 1#64).toNat))
          (cap1 - (32 + (blen + 1#64).toNat))) ⋆ Eq mR) m1)
    fperm t
  have hCont := hOk s m1 ⟨regs1, cap1, hgeom1, hs0, hsal, hsns, hcap1Ge, hcap1Eq, hfresh1, hm1R⟩
  obtain ⟨hHsNone, hLog1, hStr1, hEnv1⟩ := zq_alloc_string (by rw [hBsLen]; exact hBlenLe)
    hs0 hsns hsal (by rw [← hSzNat]; exact hcap1Ge) (by rw [← hSzNat]; exact hcap1Eq) hfresh1 hEnv
    (by fperm hmR) (by rw [← hSzEq, ← hSzNat]; exact hm1)
  let o_s : LkHeapObj :=
    { hdr := lkMkStringHdr, cap := cap1,
      pay := .string (bs.length + 1) (bs.length + 1) ulen.toNat (bs ++ [0]) }
  let H1 := H.insert s o_s
  have hPre1 := liveNameIn_mono hLog1.1.1 hPre
  refine lkCps_mono lkIncSpec_mono
    (univEnvAt_inc_step_full hEnv1 (liveNameIn_in_heap_or_scalar_q hPre1) hCont) ?_
  rintro ⟨⟩ m2 ⟨hMkStr, hLog2, hNL2, hEnv2, _⟩
  let H2 := H1.incAtN pre 1
  have hPre2 := liveNameIn_mono hLog2.1.1 hPre1
  have hStr2 := liveStrIn_mono hLog2.1.1 hStr1
  rcases hMkStr with ⟨preH, bs', regs2, live2, rm2, R2, hN2, hS2, hm2, hOom2, hOk2⟩
  have hPreHEq : preH = preNm.hash :=
    zq_nameHashAt_det hN2 (zq_liveNameIn_hashAt (univEnvAt_to_liveHeapInv hEnv2) hPre2)
  have hBsEq : bs' = bs :=
    zq_stringMemAt_det hS2 (liveStrIn_to_lkStringMemAt (univEnvAt_to_liveHeapInv hEnv2) hStr2)
  subst hPreHEq; subst hBsEq
  obtain ⟨mR2, hmR2, hR2⟩ := sep_tighten_r (by fperm hm2 :
    ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ R2) m2)
  refine ⟨preNm.hash, bs, regs2, live2, rm2, Eq mR2, hN2, hS2, by fperm hmR2,
    fun m3 ho3 hm3 => by
      have hm3' : (MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2 ⋆ R2) m3 := by
        have t := sep_mono_r (fun _ h => h ▸ hR2)
          (by fperm hm3 : ((MultiHeapInv rt regs2 live2 ⋆ lkRtMetaMem rt rm2) ⋆ Eq mR2) m3)
        fperm t
      exact lkCps_mono lkDecExtOrDecodeSpec_mono (hOom2 m3 ho3 hm3') fun _ _ hd2 =>
        lkCps_mono lkDecExtOrDecodeSpec_mono hd2 fun _ _ hq => by
          dsimp only at hq ⊢; rw [ite_eq_left rfl] at hq ⊢
          exact ⟨hq, fun _ => by decide, fun h => Bool.noConfusion h⟩,
    fun nm m3 ⟨regs3, cap3, hgeom3, hnm0, hnmal, hnmns, hcap3Ge, hcap3Eq, hfresh3, hm3⟩ => ?_⟩
  have hm3R : (MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
      lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
      LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
      cell64 (nm + 8#64) pre ⋆ cell64 (nm + 16#64) s ⋆
      cell64 (nm + 24#64) (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)) ⋆
      region (nm + 32#64) (cap3 - 32) ⋆ R2) m3 := by
    have t := sep_mono_r (fun _ h => h ▸ hR2) (by fperm hm3 :
      ((MultiHeapInv rt regs3 (live2.insert nm cap3) ⋆
        lkRtMetaMem rt { rm2 with liveObjs := (BitVec.ofNat 64 rm2.liveObjs + 1#64).toNat } ⋆
        LeanObjHdr.bytesRep.atPtr nm (lkMkCtorHdr 1 2 8) ⋆
        cell64 (nm + 8#64) pre ⋆ cell64 (nm + 16#64) s ⋆
        cell64 (nm + 24#64) (lkMixHash preNm.hash (lkHashStrBytes bs 11#64)) ⋆
        region (nm + 32#64) (cap3 - 32)) ⋆ Eq mR2) m3)
    fperm t
  have hQ3 := hOk2 nm m3 ⟨regs3, cap3, hgeom3, hnm0, hnmal, hnmns, hcap3Ge, hcap3Eq, hfresh3, hm3R⟩
  dsimp only at hQ3 ⊢; rw [ite_eq_right hnm0] at hQ3 ⊢
  obtain ⟨hH2NmNone, hLog3, hNm3, hEnv3⟩ := zq_alloc_nameCtor hnm0 hnmns hnmal hcap3Ge hcap3Eq
    hfresh3 hEnv2 hPre2 hStr2 (by fperm hmR2) hm3
  let scNm := scalarToBytes i64 (LkName.str preNm bs).hash
  let o_nm : LkHeapObj := { hdr := lkMkCtorHdr 1 2 8, cap := cap3, pay := .ctor [pre, s] scNm }
  let H3 := H2.insert nm o_nm
  have hH12 : FreshAllocLog H H2 (fun _ _ => False) :=
    (hLog1.trans hLog2).mono fun _ _ h => by rcases h with hf | ⟨_, hf⟩ <;> exact hf
  have hHnmNone : H nm = none := by
    cases h0 : H nm with
    | none => rfl
    | some o0 =>
      obtain ⟨_, h2, _⟩ := hH12.1.1 nm o0 trivial h0
      change H2 nm = none at hH2NmNone; rw [hH2NmNone] at h2; cases h2
  have h1s : H1 s = some o_s := by dsimp only [H1]; simp [LkHeapMap.insert]
  obtain ⟨o_s2, hH2s, hPayS2, _, _, _⟩ := hLog2.1.1 s o_s trivial h1s
  have hH2NmNone' : H2 nm = none := hH2NmNone
  have hsNeNm : s ≠ nm := fun he => by
    change H2 s = some o_s2 at hH2s; rw [he, hH2NmNone'] at hH2s; cases hH2s
  have hH3s : H3 s = some o_s2 := by
    dsimp only [H3]; simp [LkHeapMap.insert, hsNeNm]; exact hH2s
  have hLogAll : FreshAllocLog H H3 (fun x c => x = nm ∧ c = pre ∧ isTaggedScalar pre = false) := by
    refine ⟨hH12.1.trans hLog3.1, fun x ox h0x h3x c hc hc0 hcns => ?_⟩
    by_cases hxnm : x = nm
    · subst hxnm
      have hoEq : ox = o_nm := Option.some.inj (by simpa [H3, LkHeapMap.insert] using h3x.symm)
      subst hoEq; rcases List.mem_cons.mp hc with rfl | hcs
      · exact Or.inr ⟨rfl, rfl, hcns⟩
      · have hcsEq := List.mem_singleton.mp hcs; subst hcsEq
        exact Or.inl ⟨hHsNone, o_s2, hH3s⟩
    · simp only [H3, LkHeapMap.insert, hxnm, ↓reduceIte] at h3x
      rcases hH12.2 x ox h0x h3x c hc hc0 hcns with ⟨h0c, oc, h2c⟩ | hf
      · obtain ⟨oc3, h3c, _⟩ := hLog3.1.1 c oc trivial h2c; exact Or.inl ⟨h0c, oc3, h3c⟩
      · exact False.elim hf
  refine ⟨hQ3, fun hc => Bool.noConfusion hc, fun _ =>
    ⟨hnm0, H3, s, o_s2, o_nm, hHsNone, hHnmNone, hsNeNm,
      hH3s, by rw [hPayS2]; rfl,
      by dsimp only [H3]; simp [LkHeapMap.insert], rfl, hLogAll, fun eo heo => ?_, hNm3, hEnv3⟩⟩
  have hnePre : pre ≠ s := fun he => by rw [he, hHsNone] at heo; cases heo
  have h1pre : H1 pre = some eo := by dsimp only [H1]; simp [LkHeapMap.insert, hnePre, heo]
  obtain ⟨eo2, heo2, hnl2⟩ := hNL2 eo h1pre
  exact hLog3.1.2 pre eo2 heo2 hnl2

end


#assert_std3 zq_sfQuotMkNameExpReal_conj_ok
#assert_std3 zq_quotMkExpectedEqType_conj_nz
#assert_std3 zq_quotMkExpectedEqReflType_conj_nz
#assert_std3 zq_levelMkParam_mono
#assert_std3 univEnvAt_quotMkNameExp_real_step

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivArenaSnapWpZoneQuotConj
