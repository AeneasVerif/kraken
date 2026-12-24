/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2CapstoneSoundStepCore
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# V2 Sound Step Leaf Close — Unconditional `hGdSound` & `hS3Sound` Compiled Gate Discharges
(`SingleFile/UnivV2SoundStepLeafCloseDet`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO new open `structure`/`inductive`/`class`/
`abbrev .*Hyp`**):

1. **Exact-`live` `LkLiveHeapInvCoreAt` & Same-Memory Determinism:**
   - `LkLiveHeapInvCoreAt rt H live` splits into `MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆
     Eq mObj` (`LkCoreObjsRo H mObj`), automatically preserving `SfScratchOwned (sfScratchOwn rt)`
     across every `MultiHeapInv`-only temporary allocation/free!
   - `lkEnvDataReflectsLkEnv_of_lkEnvLiveMem` & `lkDeclStd3GateOk_transfer_same_mem`: prove
     `LkEnvDataReflectsLkEnv` and transfer `LkDeclStd3GateOk` between `st.1` (`lkDecodeModel.inv`)
     and `H` (`LkLiveHeapInvCore`) on the same memory `m` with `0` extra hypotheses!
2. **Unconditional `hGdSound` Discharge (`sfV2Leaf_hGdSound_discharged`, `0` Extra Hyps!):**
   - Proves compiled C0 WPs for all 4 `lkSfV2GuardSrc_fns` directly on `LkLiveHeapInvCoreAt rt H
     live ⋆ R`, lifts `lkSfV2DeclDepthNoMDataCoreSpec` into `foldFnEnv ro Ψ Γ0 lkSfV2AdPreFns`
     (`sfV2AdPre_has_decl_depth_core`), and discharges the EXACT `hGdSound` obligation of
     `UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed` for
     **arbitrary** `RoFrame` and `F0` (with `H1 = H0`, `F1 = F0`, `SfScratchOwned` preserved)!
3. **Unconditional `hS3Sound` Discharges (`sfV2Leaf_hS3Sound_nonQuot_discharged`,
   `sfV2Leaf_hS3Sound_all7_discharged`):**
   - Discharges `hS3Sound` unconditionally (`0` extra hyps!) for ALL 6 non-`.quotDecl` declaration
     kinds directly on `UnivV2CapstoneSoundStepTop`'s exact signature (`m2 = m1`, zero body re-walk
     via `v2PreDeclHooks_conj`!).
   - Discharges `hS3Sound` unconditionally (`0` extra hyps!) for ALL 7/7 declaration kinds
     (INCLUDING `.quotDecl`!) whenever `sfTcStateInitMem ⋆ RoFrame` is separated from
     `lkDecodeModel.inv ⋆ envD.mem` (the exact real driver-loop memory decomposition!).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.FC.Index64 LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Spec.Slab
open LeanQbe.T.Std.Alloc.Growable.Src.MultiHeap LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj
open Core.Abstract Core.Spec Core.ProofsTwoZone Core.ProofsCoreAlgCommon
open Env.Spec Env.Decl Env.ProofsDecl Env.ProofsEnv Env.ProofsUpstreamBase
open Env.QuotProofs (SpecMono lkCps lkCps_mono)
open TypeChecker.EngineWpFullCic
open Kernel KernelV2 SimpleInductV2 Wp FullWpCanon FullWpBadHdr FullWpL1Env
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivModeVTotalSafeRo
open UnivLeafUpdQuotSafeUpdRo
open UnivArenaDriverWpBase UnivArenaTotalSafetyWpBase
open UnivDeclStepTotalSafeBase UnivDeclStepTotalSafeEnvBase UnivDeclStepTotalSafeDec
open UnivAddDeclOwned UnivAddDeclIndWpBase UnivAddDeclCoreWpBase UnivAddDeclLeafTotalSafeBase
open UnivTcBudgetStepSoundScc (sfBudSccCovers_b sfCheckDisj5 sfLiveTree)
open UnivV2DriverBodyCloseChain
open UnivV2Std3GateWpBase UnivV2Std3GateWpSc UnivV2Std3GateWpEnv UnivV2Std3GateWpTop
open UnivV2IndObsBase
open UnivV2CapstoneSoundStepBase UnivV2CapstoneSoundStepGates UnivV2CapstoneSoundStepCore
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2SoundStepLeafCloseDet leaked arch imports: {arch.toList}"

attribute [local irreducible] sfCanonΓL1

/-! ## 1. `LkCoreObjsRo`, `LkLiveHeapInvCoreAt`, & Same-Memory Determinism -/

public section

/-- Read-only heap-objects snapshot extracted directly from `LkLiveHeapInvCore` (no `mpzWf`
required — suffices for all constructor/name/expr/decl read-only accessors). -/
@[expose] def LkCoreObjsRo (H : LkHeapMap) (mObj : Mem 64) : Prop :=
  ∃ addrs : List (BitVec 64),
    addrs.Nodup ∧
    (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ o.pay.Wf o.hdr o.cap ∧ LkObjCsSzWf o) ∧
    lkHeapObjsMem H addrs mObj

/-- Exact-`live` variant of `LkLiveHeapInvCore`: exposes `live : AllocMap` so `MultiHeapInv`-only
temporary allocations (`c0_mheap_malloc` + `c0_mheap_free`) preserve `SfScratchOwned`
automatically! -/
@[expose] def LkLiveHeapInvCoreAt (rt : BitVec 64) (H : LkHeapMap) (live : AllocMap)
    (m : Mem 64) : Prop :=
  ∃ (regs : List RegionEntry) (rm : LkRtMeta) (addrs : List (BitVec 64)),
    addrs.Nodup ∧ (∀ p, (∃ o, H p = some o) ↔ p ∈ addrs) ∧
    (∀ p o, H p = some o →
      p ≠ 0#64 ∧ isTaggedScalar p = false ∧ p.toNat % 16 = 0 ∧
      o.hdr.rc ≠ 0#32 ∧ live p = some o.cap ∧ o.pay.Wf o.hdr o.cap ∧
      LkObjCsSzWf o ∧
      (∀ mpD lcap, o.pay.mpzBuf? = some (mpD, lcap) →
        mpD ≠ 0#64 ∧ mpD ≠ p ∧ live mpD = some lcap)) ∧
    (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ lkHeapObjsMem H addrs) m

theorem lkLiveHeapInvCore_iff_at {rt : BitVec 64} {H : LkHeapMap} {m : Mem 64} :
    LkLiveHeapInvCore rt H m ↔ ∃ live, LkLiveHeapInvCoreAt rt H live m :=
  ⟨fun ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm⟩ => ⟨live, regs, rm, addrs, hnd, hdom, hwf, hm⟩,
   fun ⟨live, regs, rm, addrs, hnd, hdom, hwf, hm⟩ => ⟨regs, live, rm, addrs, hnd, hdom, hwf, hm⟩⟩

theorem lkLiveHeapInvCoreAt_split_mObj {rt : BitVec 64} {H : LkHeapMap} {live : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} (hm : (LkLiveHeapInvCoreAt rt H live ⋆ F) m) :
    ∃ (regs : List RegionEntry) (rm : LkRtMeta) (mObj : Mem 64),
      LkCoreObjsRo H mObj ∧
      (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mObj ⋆ F) m ∧
      (∀ (regs' : List RegionEntry) (F' : Mem 64 → Prop) (m' : Mem 64),
        (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm ⋆ Eq mObj ⋆ F') m' →
        (LkLiveHeapInvCoreAt rt H live ⋆ F') m') := by
  obtain ⟨mC, mF, hu0, hd0, ⟨regs, rm, addrs, hnd, hdom, hwf, hmC⟩, hF⟩ := sep_iff.mp hm
  obtain ⟨mObj, mMR, hu1, hd1, hObj, hMR⟩ := sep_iff.mp (by fperm hmC :
    (lkHeapObjsMem H addrs ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm)) mC)
  have hRo : LkCoreObjsRo H mObj :=
    ⟨addrs, hnd, hdom, fun p o ho =>
      let hw := hwf p o ho
      ⟨hw.1, hw.2.1, hw.2.2.1, hw.2.2.2.1, hw.2.2.2.2.2.1, hw.2.2.2.2.2.2.1⟩, hObj⟩
  have hmSp : (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm ⋆ Eq mObj ⋆ F) m := by
    have t1 : (Eq mObj ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm)) mC :=
      sep_iff.mpr ⟨mObj, mMR, hu1, hd1, rfl, hMR⟩
    have t2 : ((Eq mObj ⋆ (MultiHeapInv rt regs live ⋆ lkRtMetaMem rt rm)) ⋆ F) m :=
      sep_iff.mpr ⟨mC, mF, hu0, hd0, t1, hF⟩
    fperm t2
  refine ⟨regs, rm, mObj, hRo, hmSp, fun regs' F' m' hm' => ?_⟩
  have h1 : (((MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm) ⋆ Eq mObj) ⋆ F') m' := by
    fperm hm'
  refine sep_mono (P' := LkLiveHeapInvCoreAt rt H live) (fun m1 hm1 => ?_) h1
  have h2 : (Eq mObj ⋆ (MultiHeapInv rt regs' live ⋆ lkRtMetaMem rt rm)) m1 := by fperm hm1
  have h3 := sep_mono (P := Eq mObj) (P' := lkHeapObjsMem H addrs) (fun _ he => he ▸ hObj) h2
  exact ⟨regs', rm, addrs, hnd, hdom, hwf, by fperm h3⟩

theorem lkLiveHeapInvCoreAt_preserves_scratch {rt : BitVec 64} {H : LkHeapMap} {live : AllocMap}
    {R1 R2 : Mem 64 → Prop} {kept : List (BitVec 64 × BitVec 64)} {m0 m1 : Mem 64}
    (hm0 : (LkLiveHeapInvCoreAt rt H live ⋆ R1) m0)
    (hm1 : (LkLiveHeapInvCoreAt rt H live ⋆ R2) m1)
    (hOwn0 : SfScratchOwned (sfScratchOwn rt) kept m0) :
    SfScratchOwned (sfScratchOwn rt) kept m1 := by
  obtain ⟨regs0, rm0, mObj0, _, hmSp0, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm0
  obtain ⟨regs1, rm1, mObj1, _, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hm1
  intro bp hbp
  obtain ⟨regsA, liveA, RA, hmA, hlvA⟩ := hOwn0 bp hbp
  obtain ⟨_, hm0Eq, _⟩ := sep_tighten_r
    (by fperm hmSp0 : (MultiHeapInv rt regs0 live ⋆ (lkRtMetaMem rt rm0 ⋆ Eq mObj0 ⋆ R1)) m0)
  obtain ⟨_, hmAEq, _⟩ := sep_tighten_r hmA
  obtain ⟨_, hlvEq, _⟩ := multiHeapInv_det_split hm0Eq hmAEq
  rw [← hlvEq] at hlvA
  exact ⟨regs1, live, lkRtMetaMem rt rm1 ⋆ Eq mObj1 ⋆ R2, by fperm hmSp1, hlvA⟩

end

public section

/-! ### Read-Only Accessors on `LkCoreObjsRo` -/

theorem core_obj_sep {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {o : LkHeapObj}
    {R : Mem 64 → Prop} (hRo : LkCoreObjsRo H mObj) (ho : H p = some o)
    (hm : (Eq mObj ⋆ R) m) : ∃ F, (o.atPtr p ⋆ F) m := by
  rcases hRo with ⟨addrs, hnd, hdom, _, hObjs⟩
  have hpMem : p ∈ addrs := (hdom p).mp ⟨o, ho⟩
  have h1 : (lkHeapObjsMem H addrs ⋆ R) m := sep_mono (fun _ he => he ▸ hObjs) hm
  rw [lkHeapObjsMem_split_mem H hnd hpMem ho] at h1
  exact ⟨lkHeapObjsMem H (addrs.erase p) ⋆ R, by fperm h1⟩

theorem core_ctor_tag {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (BitVec.ofNat 32 tag, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  obtain ⟨_, hns, o, ho, htag, _, _⟩ := liveCtor_extract_lt hc
  obtain ⟨F, hFo⟩ := core_obj_sep hRo ho hm
  obtain ⟨Fh, hFh⟩ := lkHeapObj_hdr_sep hFo
  dsimp only [lkObjTagSpec]; rw [ite_eq_right (by rw [hns]; decide)]
  refine ⟨o.hdr, Fh, hFh, ?_⟩
  have hteq : o.hdr.tag.setWidth 32 = BitVec.ofNat 32 tag := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  rwa [hteq]

private theorem core_array64_extract :
    ∀ {p : BitVec 64} {xs : List (BitVec 64)} {m : Mem 64},
      array64 p xs m → ∀ (i : Nat) (hi : i < xs.length),
        ∃ F : Mem 64 → Prop, (cell64 (p + BitVec.ofNat 64 (8 * i)) (xs[i]'hi) ⋆ F) m
  | _, [], _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | p, x :: xs, m, hm, 0, _ =>
    ⟨array64 (p + 8#64) xs, by simpa [array64] using hm⟩
  | p, x :: xs, m, hm, i + 1, hi => by
    obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp (by simpa [array64] using hm :
      (cell64 p x ⋆ array64 (p + 8#64) xs) m)
    obtain ⟨F, hF⟩ := core_array64_extract h2 i (Nat.lt_of_succ_lt_succ hi)
    have hoff : p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [hoff] at hF
    refine ⟨cell64 p x ⋆ F, ?_⟩
    have t : (cell64 p x ⋆
        (cell64 (p + BitVec.ofNat 64 (8 * (i + 1))) (xs[i]'(Nat.lt_of_succ_lt_succ hi)) ⋆ F)) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h1, hF⟩
    fperm t

theorem core_ctor_get {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (i : Nat) (hi : i < objs.length) (_hlt : i < 2 ^ 32)
    (hQ : Q (objs[i]'hi, ()) m) :
    lkCtorGetSpec (p, BitVec.ofNat 32 i, ()) m Q X := by
  obtain ⟨_, _, o, ho, _, _, hpay⟩ := liveCtor_extract_lt hc
  obtain ⟨F, hFo⟩ := core_obj_sep hRo ho hm
  have h1 : (array64 (p + 8#64) objs ⋆ (LeanObjHdr.bytesRep.atPtr p o.hdr ⋆
      bytes (p + BitVec.ofNat 64 (8 + objs.length * 8)) sc ⋆
      region (p + BitVec.ofNat 64 (8 + objs.length * 8 + sc.length))
        (o.cap - (8 + objs.length * 8 + sc.length)) ⋆ F)) m := by
    dsimp only [LkHeapObj.atPtr] at hFo; rw [hpay] at hFo
    dsimp only [LkObjPayload.atPtr] at hFo; fperm hFo
  obtain ⟨mA, mB, hu, hd, hA, _⟩ := sep_iff.mp h1
  obtain ⟨Fa, hFa⟩ := core_array64_extract hA i hi
  have hCell : (cell64 (p + 8#64 + BitVec.ofNat 64 (8 * i)) (objs[i]'hi) ⋆ (Fa ⋆ Eq mB)) m := by
    have t : ((cell64 (p + 8#64 + BitVec.ofNat 64 (8 * i)) (objs[i]'hi) ⋆ Fa) ⋆ Eq mB) m :=
      sep_iff.mpr ⟨mA, mB, hu, hd, hFa, rfl⟩
    fperm t
  have hoff : (BitVec.ofNat 32 i).setWidth 64 <<< 3 = BitVec.ofNat 64 (8 * i) := by
    apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨objs[i]'hi, Fa ⋆ Eq mB, by rwa [hoff], hQ⟩

theorem core_ctor_get0 {H : LkHeapMap} {mObj m : Mem 64} {p v0 : BitVec 64} {tag : Nat}
    {tl : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: tl) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v0, ()) m) : lkCtorGetSpec (p, 0#32, ()) m Q X :=
  core_ctor_get hRo hc hm 0 (Nat.zero_lt_succ _) (by decide) hQ

theorem core_ctor_get1 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 : BitVec 64} {tag : Nat}
    {tl : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: tl) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v1, ()) m) : lkCtorGetSpec (p, 1#32, ()) m Q X :=
  core_ctor_get hRo hc hm 1 (by simp) (by decide) hQ

theorem core_ctor_get2 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 : BitVec 64}
    {tag : Nat} {tl : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hRo : LkCoreObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: tl) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v2, ()) m) : lkCtorGetSpec (p, 2#32, ()) m Q X :=
  core_ctor_get hRo hc hm 2 (by simp) (by decide) hQ

theorem core_ctor_get3 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 v3 : BitVec 64}
    {tag : Nat} {tl : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hRo : LkCoreObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: v3 :: tl) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v3, ()) m) : lkCtorGetSpec (p, 3#32, ()) m Q X :=
  core_ctor_get hRo hc hm 3 (by simp) (by decide) hQ

theorem core_fieldGet_k {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc)
    (hm : (Eq mObj ⋆ R) m) (k : Nat) (hk : k < objs.length) (hk32 : k < 2 ^ 30)
    (hQ : Q (objs[k]'hk, ()) m) : lkFieldGetSpec k (p, ()) m Q X := by
  rcases core_ctor_get (X := X) hRo hc hm k hk (by omega) hQ with ⟨v, Rf, hmf, hQf⟩
  have hoff : p + 8#64 + (BitVec.ofNat 32 k).setWidth 64 <<< 3 =
      p + BitVec.ofNat 64 (8 + k * 8) := by
    rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; wnf; omega
  exact ⟨v, Rf, by rwa [hoff] at hmf, hQf⟩

theorem core_fieldGet0 {H : LkHeapMap} {mObj m : Mem 64} {p v0 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj) (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v0, ()) m) : lkFieldGetSpec 0 (p, ()) m Q X :=
  core_fieldGet_k hRo hc hm 0 (Nat.zero_lt_succ _) (by decide) hQ

theorem core_fieldGet1 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 : BitVec 64} {tag : Nat}
    {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v1, ()) m) : lkFieldGetSpec 1 (p, ()) m Q X :=
  core_fieldGet_k hRo hc hm 1 (by simp) (by decide) hQ

theorem core_fieldGet2 {H : LkHeapMap} {mObj m : Mem 64} {p v0 v1 v2 : BitVec 64}
    {tag : Nat} {rest : List (BitVec 64)} {sc : List UInt8} {R : Mem 64 → Prop} {Q : Post [i64]}
    {X : XPost} (hRo : LkCoreObjsRo H mObj)
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag (v0 :: v1 :: v2 :: rest) sc)
    (hm : (Eq mObj ⋆ R) m) (hQ : Q (v2, ()) m) : lkFieldGetSpec 2 (p, ()) m Q X :=
  core_fieldGet_k hRo hc hm 2 (by simp) (by decide) hQ

theorem core_liveExpr_tag_spec {H : LkHeapMap} {mObj m : Mem 64} {e : BitVec 64}
    {eV : LkExpr} {R : Mem 64 → Prop} {Q : Post [i32]} {X : XPost}
    (hRo : LkCoreObjsRo H mObj) (he : LiveExprIn H e eV) (hm : (Eq mObj ⋆ R) m)
    (hQ : Q (lkExprTag eV, ()) m) : lkObjTagSpec (e, ()) m Q X := by
  cases eV with
  | bvar _ | fvar _ | mvar _ | sort _ | lit _ =>
    rcases he with ⟨_, hc, _⟩; exact core_ctor_tag hRo hc hm hQ
  | const _ _ | app _ _ | mdata _ _ =>
    rcases he with ⟨_, _, hc, _⟩; exact core_ctor_tag hRo hc hm hQ
  | lam _ _ _ _ | forallE _ _ _ _ | proj _ _ _ =>
    rcases he with ⟨_, _, _, hc, _⟩; exact core_ctor_tag hRo hc hm hQ
  | letE _ _ _ _ _ =>
    rcases he with ⟨_, _, _, _, hc, _⟩; exact core_ctor_tag hRo hc hm hQ

theorem core_isScalar_of_liveCtor {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hc : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    p ≠ 0#64 ∧ isTaggedScalar p = false := by
  obtain ⟨hne, hns, _⟩ := liveCtor_extract_lt hc; exact ⟨hne, hns⟩

end

private theorem core_decodeObjsRo_to_core {H : LkHeapMap} {mObj : Mem 64}
    (h : LkDecodeObjsRo H mObj) : LkCoreObjsRo H mObj := by
  rcases h with ⟨addrs, hnd, hdom, hwf, _, hobjs⟩
  exact ⟨addrs, hnd, hdom, hwf, hobjs⟩

private theorem sameMem_cell8_det {a : BitVec 64} {v1 v2 : BitVec 8} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (h1 : (cell (t := i8) a v1 ⋆ R1) m) (h2 : (cell (t := i8) a v2 ⋆ R2) m) :
    v1 = v2 := by
  have e1 := loadVal_cell (t := i8) (by decide) h1
  have e2 := loadVal_cell (t := i8) (by decide) h2
  rw [e1] at e2; exact Option.some.inj e2

private theorem sameMem_hdr_det {p : BitVec 64} {h1 h2 : LeanObjHdr} {R1 R2 : Mem 64 → Prop}
    {m : Mem 64} (hm1 : (LeanObjHdr.bytesRep.atPtr p h1 ⋆ R1) m)
    (hm2 : (LeanObjHdr.bytesRep.atPtr p h2 ⋆ R2) m) :
    h1.tag = h2.tag ∧ h1.other = h2.other ∧ h1.csSz = h2.csSz := by
  have heq : h1 = h2 := upHdrAt_det ⟨R1, hm1⟩ ⟨R2, hm2⟩
  subst heq; exact ⟨rfl, rfl, rfl⟩

private theorem sameMem_bytes_single_eq_cell (a : BitVec 64) (u : UInt8) :
    bytes a [u] = cell (t := i8) a u.toBitVec := by
  rw [LeanQbe.T.FC.cell_i8_eq_bytes]; congr 1
  show [u] = Int.toBytes 1 (BitVec.setWidth 8 u.toBitVec).toInt
  have h : ∀ x : BitVec 8, Int.toBytes 1 (BitVec.setWidth 8 x).toInt = [x.toNat.toUInt8] := by
    decide
  rw [h u.toBitVec]; congr 1
  cases u with | ofBitVec b =>
    exact congrArg UInt8.ofBitVec (by simp)

private theorem sameMem_bytes_det :
    ∀ {a : BitVec 64} {b1 b2 : List UInt8} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      b1.length = b2.length → b1.length ≤ 2 ^ 64 →
      (bytes a b1 ⋆ R1) m → (bytes a b2 ⋆ R2) m → b1 = b2
  | _, [], [], _, _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _, _ => by cases hl
  | a, x :: xs, y :: ys, R1, R2, m, hl, hfit, h1, h2 => by
    have hsp1 : bytes a (x :: xs) = (bytes a [x] ⋆ bytes (a + 1#64) xs) :=
      Mem.At_append_sep [x] xs a (by simp at hfit ⊢; omega)
    have hsp2 : bytes a (y :: ys) = (bytes a [y] ⋆ bytes (a + 1#64) ys) :=
      Mem.At_append_sep [y] ys a (by simp at hl hfit ⊢; omega)
    rw [hsp1, sameMem_bytes_single_eq_cell] at h1
    rw [hsp2, sameMem_bytes_single_eq_cell] at h2
    have hxy : x = y := by
      have hbv := sameMem_cell8_det (by fperm h1) (by fperm h2)
      exact UInt8.eq_of_toBitVec_eq hbv
    subst hxy
    exact congrArg (x :: ·)
      (sameMem_bytes_det (Nat.succ.inj hl) (by simp at hfit; omega) (by fperm h1) (by fperm h2))

private theorem sameMem_array64_det :
    ∀ {a : BitVec 64} {xs ys : List (BitVec 64)} {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      xs.length = ys.length → (array64 a xs ⋆ R1) m → (array64 a ys ⋆ R2) m → xs = ys
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | a, x :: xs, y :: ys, R1, R2, m, hl, h1, h2 => by
    simp only [array64] at h1 h2
    have hxy : x = y := Option.some.inj
      ((loadVal_cell64 (by fperm h1)).symm.trans (loadVal_cell64 (by fperm h2)))
    subst hxy
    exact congrArg (x :: ·) (sameMem_array64_det (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

public section

theorem sameMem_ctor_eq {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} {p : BitVec 64} {t1 t2 : Nat}
    {os1 os2 : List (BitVec 64)} {sc1 sc2 : List UInt8}
    (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    (hc1 : LkTwoZoneCtor H1 LkPersistMap.empty p t1 os1 sc1)
    (hc2 : LkTwoZoneCtor H2 LkPersistMap.empty p t2 os2 sc2) :
    t1 = t2 ∧ os1 = os2 ∧ (sc1.length = sc2.length → sc1 = sc2) := by
  obtain ⟨_, _, o1, ho1, ht1, hoth1, hpay1⟩ := liveCtor_extract_lt hc1
  obtain ⟨_, _, o2, ho2, ht2, hoth2, hpay2⟩ := liveCtor_extract_lt hc2
  obtain ⟨F1, hFo1⟩ := core_obj_sep hRo1 ho1 hm1
  obtain ⟨F2, hFo2⟩ := core_obj_sep hRo2 ho2 hm2
  obtain ⟨_, _, _, hObjWf1, _⟩ := hRo1
  obtain ⟨_, _, _, hObjWf2, _⟩ := hRo2
  have hw1 := hObjWf1 p o1 ho1
  have hw2 := hObjWf2 p o2 ho2
  dsimp only [LkHeapObj.atPtr] at hFo1 hFo2
  rw [hpay1] at hFo1; rw [hpay2] at hFo2
  dsimp only [LkObjPayload.atPtr] at hFo1 hFo2
  obtain ⟨htEq, hothEq, _⟩ := sameMem_hdr_det (by fperm hFo1) (by fperm hFo2)
  have ht12 : t1 = t2 := by rw [← ht1, ← ht2, htEq]
  have hlenO : os1.length = os2.length := by rw [← hoth1, ← hoth2, hothEq]
  have hOs : os1 = os2 := sameMem_array64_det hlenO (by fperm hFo1) (by fperm hFo2)
  subst hOs
  have hwf1 := hw1.2.2.2.2.1; rw [hpay1] at hwf1; dsimp only [LkObjPayload.Wf] at hwf1
  have hb1 : (bytes (p + BitVec.ofNat 64 (8 + os1.length * 8)) sc1 ⋆
      (LeanObjHdr.bytesRep.atPtr p o1.hdr ⋆ array64 (p + 8#64) os1 ⋆
        region (p + BitVec.ofNat 64 (8 + os1.length * 8 + sc1.length))
          (o1.cap - (8 + os1.length * 8 + sc1.length)) ⋆ F1)) m := by fperm hFo1
  have hb2 : (bytes (p + BitVec.ofNat 64 (8 + os1.length * 8)) sc2 ⋆
      (LeanObjHdr.bytesRep.atPtr p o2.hdr ⋆ array64 (p + 8#64) os1 ⋆
        region (p + BitVec.ofNat 64 (8 + os1.length * 8 + sc2.length))
          (o2.cap - (8 + os1.length * 8 + sc2.length)) ⋆ F2)) m := by fperm hFo2
  exact ⟨ht12, rfl, fun hlenS => sameMem_bytes_det hlenS (by omega) hb1 hb2⟩

theorem sameMem_str_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} {p : BitVec 64} {s1 s2 : List UInt8}
    (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    (hs1 : LiveStrIn H1 p s1) (hs2 : LiveStrIn H2 p s2) : s1 = s2 := by
  have ⟨_, _, _, hObjWf1, _⟩ := hRo1
  have ⟨_, _, _, hObjWf2, _⟩ := hRo2
  rcases hs1 with ⟨_, _, hlt1, ⟨o1, sz1, cap1, utf1, ho1, _, hpay1, hsz1⟩ | ⟨_, _, _, _, hp1, _⟩⟩
  · rcases hs2 with ⟨_, _, hlt2, ⟨o2, sz2, cap2, utf2, ho2, _, hpay2, hsz2⟩ | ⟨_, _, _, _, hp2, _⟩⟩
    · obtain ⟨F1, hFo1⟩ := core_obj_sep hRo1 ho1 hm1
      obtain ⟨F2, hFo2⟩ := core_obj_sep hRo2 ho2 hm2
      dsimp only [LkHeapObj.atPtr] at hFo1 hFo2
      rw [hpay1] at hFo1; rw [hpay2] at hFo2
      dsimp only [LkObjPayload.atPtr] at hFo1 hFo2
      have hszEq : BitVec.ofNat 64 sz1 = BitVec.ofNat 64 sz2 :=
        Option.some.inj
          ((loadVal_cell64 (by fperm hFo1)).symm.trans (loadVal_cell64 (by fperm hFo2)))
      have hlenEq : s1.length = s2.length := by
        have h1 := congrArg BitVec.toNat hszEq
        simp only [BitVec.toNat_ofNat] at h1
        rw [hsz1, hsz2, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at h1; omega
      have hby := sameMem_bytes_det (m := m) (b1 := s1 ++ [0]) (b2 := s2 ++ [0])
        (by simp [hlenEq]) (by simp; omega) (by fperm hFo1) (by fperm hFo2)
      exact List.append_inj_left' hby rfl
    · cases hp2
  · cases hp1

theorem sameMem_nat_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} {p : BitVec 64} {n1 n2 : Nat}
    (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    (hn1 : LiveNatIn H1 p n1) (hn2 : LiveNatIn H2 p n2) : n1 = n2 := by
  have ⟨_, _, _, hObjWf1, _⟩ := hRo1
  have ⟨_, _, _, hObjWf2, _⟩ := hRo2
  rcases hn1 with (⟨hlt1, rfl⟩ | ⟨hge1, o1, ma1, ms1, md1, ls1, lc1, ho1, _, hpay1, _, _, hval1⟩) |
      ⟨_, _, _, po1, hp1, _⟩
  · rcases hn2 with (⟨hlt2, hEq⟩ | ⟨_, o2, _, _, _, _, _, ho2, _, _, _, _, _⟩) |
        ⟨_, _, _, po2, hp2, _⟩
    · have h1 := congrArg (fun x : BitVec 64 => (x >>> 1).toNat) hEq
      have hl : (lkBox (BitVec.ofNat 64 n1) >>> 1).toNat = n1 := by
        unfold lkBox; unfold lkMaxSmallNat at hlt1; wnf; omega
      have hr : (lkBox (BitVec.ofNat 64 n2) >>> 1).toNat = n2 := by
        unfold lkBox; unfold lkMaxSmallNat at hlt2; wnf; omega
      rw [hl, hr] at h1; exact h1
    · have hns := (hObjWf2 _ o2 ho2).2.1
      rw [lkBox_isTaggedScalar] at hns; cases hns
    · cases hp2
  · rcases hn2 with (⟨_, hEq⟩ | ⟨_, o2, ma2, ms2, md2, ls2, lc2, ho2, _, hpay2, _, _, hval2⟩) |
        ⟨_, _, _, po2, hp2, _⟩
    · have hns := (hObjWf1 _ o1 ho1).2.1
      rw [hEq, lkBox_isTaggedScalar] at hns; cases hns
    · obtain ⟨F1, hFo1⟩ := core_obj_sep hRo1 ho1 hm1
      obtain ⟨F2, hFo2⟩ := core_obj_sep hRo2 ho2 hm2
      dsimp only [LkHeapObj.atPtr] at hFo1 hFo2
      rw [hpay1] at hFo1; rw [hpay2] at hFo2
      dsimp only [LkObjPayload.atPtr] at hFo1 hFo2
      have hmdEq : md1 = md2 := Option.some.inj
        ((loadVal_cell64 (by fperm hFo1)).symm.trans (loadVal_cell64 (by fperm hFo2)))
      have hmsEq : ms1 = ms2 := Option.some.inj
        ((loadVal_cell (t := i32) (by decide) (by fperm hFo1)).symm.trans
          (loadVal_cell (t := i32) (by decide) (by fperm hFo2)))
      have hw1 := (hObjWf1 p o1 ho1).2.2.2.2.1
      have hw2 := (hObjWf2 p o2 ho2).2.2.2.2.1
      rw [hpay1] at hw1; rw [hpay2] at hw2; dsimp only [LkObjPayload.Wf] at hw1 hw2
      subst hmdEq
      by_cases hmd0 : md1 = 0#64
      · rw [(hw1.2.2.2.1 hmd0).1] at hval1; exact False.elim (by simp at hval1)
      · rw [ite_eq_right hmd0] at hFo1 hFo2
        have hlenL : ls1.length = ls2.length := by
          have h1 := congrArg (fun x : BitVec 32 => x.toInt.natAbs) hmsEq
          rw [(hw1.2.2.2.2 hmd0).1, (hw2.2.2.2.2 hmd0).1] at h1; exact h1
        have hLs : ls1 = ls2 := sameMem_array64_det hlenL (by fperm hFo1) (by fperm hFo2)
        rw [← hval1.2.2, ← hval2.2.2, hLs]
    · cases hp2
  · cases hp1

theorem sameMem_name_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) :
    ∀ {p : BitVec 64} {n1 n2 : LkName},
      LiveNameIn H1 p n1 → LiveNameIn H2 p n2 → n1 = n2
  | p, .anonymous, .anonymous, _, _ => rfl
  | p, .anonymous, .str _ _, h1, h2 => by
    rw [LiveNameIn, LkName.Realizes] at h1; subst h1
    rcases h2 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | p, .anonymous, .num _ _, h1, h2 => by
    rw [LiveNameIn, LkName.Realizes] at h1; subst h1
    rcases h2 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | p, .str _ _, .anonymous, h1, h2 => by
    rw [LiveNameIn, LkName.Realizes] at h2; subst h2
    rcases h1 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | p, .num _ _, .anonymous, h1, h2 => by
    rw [LiveNameIn, LkName.Realizes] at h2; subst h2
    rcases h1 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | p, .str p1 s1, .str p2 s2, h1, h2 => by
    rcases h1 with ⟨pp1, sp1, hc1, hp1, hs1⟩; rcases h2 with ⟨pp2, sp2, hc2, hp2, hs2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpp htl; injection htl with hsp _; subst hpp hsp
    rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hp1 hp2, sameMem_str_det hRo1 hRo2 hm1 hm2 hs1 hs2]
  | p, .str _ _, .num _ _, h1, h2 => by
    rcases h1 with ⟨_, _, hc1, _⟩; rcases h2 with ⟨_, _, hc2, _⟩
    exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | p, .num _ _, .str _ _, h1, h2 => by
    rcases h1 with ⟨_, _, hc1, _⟩; rcases h2 with ⟨_, _, hc2, _⟩
    exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | p, .num p1 k1, .num p2 k2, h1, h2 => by
    rcases h1 with ⟨pp1, kp1, hc1, hp1, hk1⟩; rcases h2 with ⟨pp2, kp2, hc2, hp2, hk2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpp htl; injection htl with hkp _; subst hpp hkp
    rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hp1 hp2, sameMem_nat_det hRo1 hRo2 hm1 hm2 hk1 hk2]

theorem sameMem_list_det {α : Type} {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} {P1 P2 : α → BitVec 64 → Prop}
    (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    (hEl : ∀ q a b, P1 a q → P2 b q → a = b) :
    ∀ {p : BitVec 64} {xs ys : List α},
      LkListRealizes H1 LkPersistMap.empty P1 xs p →
      LkListRealizes H2 LkPersistMap.empty P2 ys p → xs = ys
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, h1, h2 => by
    rw [LkListRealizes] at h1; subst h1
    rcases h2 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | _, _ :: _, [], h1, h2 => by
    rw [LkListRealizes] at h2; subst h2
    rcases h1 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | _, x :: xs, y :: ys, h1, h2 => by
    rcases h1 with ⟨hp1, tp1, hc1, hx, hxs⟩; rcases h2 with ⟨hp2, tp2, hc2, hy, hys⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hh htl; injection htl with ht _; subst hh ht
    rw [hEl hp1 x y hx hy, sameMem_list_det hRo1 hRo2 hm1 hm2 hEl hxs hys]

theorem sameMem_level_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) :
    ∀ {p : BitVec 64} {u1 u2 : LkLevel},
      LiveLevelIn H1 p u1 → LiveLevelIn H2 p u2 → u1 = u2
  | _, .zero, .zero, _, _ => rfl
  | _, .zero, .succ _, h1, h2 | _, .zero, .param _, h1, h2 | _, .zero, .mvar _, h1, h2 => by
    rw [LiveLevelIn, LkLevel.Realizes] at h1; subst h1
    rcases h2 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | _, .zero, .max _ _, h1, h2 | _, .zero, .imax _ _, h1, h2 => by
    rw [LiveLevelIn, LkLevel.Realizes] at h1; subst h1
    rcases h2 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | _, .succ _, .zero, h1, h2 | _, .param _, .zero, h1, h2 | _, .mvar _, .zero, h1, h2 => by
    rw [LiveLevelIn, LkLevel.Realizes] at h2; subst h2
    rcases h1 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | _, .max _ _, .zero, h1, h2 | _, .imax _ _, .zero, h1, h2 => by
    rw [LiveLevelIn, LkLevel.Realizes] at h2; subst h2
    rcases h1 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | _, .succ a1, .succ a2, h1, h2 => by
    rcases h1 with ⟨pa1, hc1, ha1⟩; rcases h2 with ⟨pa2, hc2, ha2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpa _; subst hpa
    exact congrArg LkLevel.succ (sameMem_level_det hRo1 hRo2 hm1 hm2 ha1 ha2)
  | _, .max a1 b1, .max a2 b2, h1, h2 => by
    rcases h1 with ⟨pa1, pb1, hc1, ha1, hb1⟩; rcases h2 with ⟨pa2, pb2, hc2, ha2, hb2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpa htl; injection htl with hpb _; subst hpa hpb
    rw [sameMem_level_det hRo1 hRo2 hm1 hm2 ha1 ha2, sameMem_level_det hRo1 hRo2 hm1 hm2 hb1 hb2]
  | _, .imax a1 b1, .imax a2 b2, h1, h2 => by
    rcases h1 with ⟨pa1, pb1, hc1, ha1, hb1⟩; rcases h2 with ⟨pa2, pb2, hc2, ha2, hb2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpa htl; injection htl with hpb _; subst hpa hpb
    rw [sameMem_level_det hRo1 hRo2 hm1 hm2 ha1 ha2, sameMem_level_det hRo1 hRo2 hm1 hm2 hb1 hb2]
  | _, .param n1, .param n2, h1, h2 => by
    rcases h1 with ⟨pn1, hc1, hn1⟩; rcases h2 with ⟨pn2, hc2, hn2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpn _; subst hpn
    exact congrArg LkLevel.param (sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2)
  | _, .mvar n1, .mvar n2, h1, h2 => by
    rcases h1 with ⟨pn1, hc1, hn1⟩; rcases h2 with ⟨pn2, hc2, hn2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hpn _; subst hpn
    exact congrArg LkLevel.mvar (sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2)
  | _, .succ _, .max _ _, h1, h2 | _, .succ _, .imax _ _, h1, h2
  | _, .succ _, .param _, h1, h2 | _, .succ _, .mvar _, h1, h2
  | _, .max _ _, .succ _, h1, h2 | _, .max _ _, .imax _ _, h1, h2
  | _, .max _ _, .param _, h1, h2 | _, .max _ _, .mvar _, h1, h2
  | _, .imax _ _, .succ _, h1, h2 | _, .imax _ _, .max _ _, h1, h2
  | _, .imax _ _, .param _, h1, h2 | _, .imax _ _, .mvar _, h1, h2
  | _, .param _, .succ _, h1, h2 | _, .param _, .max _ _, h1, h2
  | _, .param _, .imax _ _, h1, h2 | _, .param _, .mvar _, h1, h2
  | _, .mvar _, .succ _, h1, h2 | _, .mvar _, .max _ _, h1, h2
  | _, .mvar _, .imax _ _, h1, h2 | _, .mvar _, .param _, h1, h2 => by
    first
    | (rcases h1 with ⟨_, hc1, _⟩; first
        | (rcases h2 with ⟨_, hc2, _⟩;
           exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide))
        | (rcases h2 with ⟨_, _, hc2, _⟩;
           exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)))
    | (rcases h1 with ⟨_, _, hc1, _⟩; first
        | (rcases h2 with ⟨_, hc2, _⟩;
           exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide))
        | (rcases h2 with ⟨_, _, hc2, _⟩;
           exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)))

theorem sameMem_lit_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {l1 l2 : LkLiteral}
    (h1 : LiveLitIn H1 p l1) (h2 : LiveLitIn H2 p l2) : l1 = l2 := by
  cases l1 <;> cases l2
  · rcases h1 with ⟨p1, hc1, hn1⟩; rcases h2 with ⟨p2, hc2, hn2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkLiteral.natVal (sameMem_nat_det hRo1 hRo2 hm1 hm2 hn1 hn2)
  · rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
    exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  · rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
    exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  · rcases h1 with ⟨p1, hc1, hs1⟩; rcases h2 with ⟨p2, hc2, hs2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkLiteral.strVal (sameMem_str_det hRo1 hRo2 hm1 hm2 hs1 hs2)

theorem sameMem_expr_tag_eq {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {e1 e2 : LkExpr}
    (h1 : LiveExprIn H1 p e1) (h2 : LiveExprIn H2 p e2) : lkExprTag e1 = lkExprTag e2 := by
  have ht1 := core_liveExpr_tag_spec (Q := fun r _ => r.1 = lkExprTag e1)
    (X := fun _ _ _ _ => False) hRo1 h1 hm1 rfl
  have ht2 := core_liveExpr_tag_spec (Q := fun r _ => r.1 = lkExprTag e2)
    (X := fun _ _ _ _ => False) hRo2 h2 hm2 rfl
  obtain ⟨_, hns1⟩ := ro_liveExpr_ne0_even h1
  have hsc1 : isTaggedScalar p = false := by unfold isTaggedScalar; simp [hns1]
  dsimp only [lkObjTagSpec] at ht1 ht2
  rw [ite_eq_right (by simp [hsc1])] at ht1 ht2
  rcases ht1 with ⟨hdr1, R1', hm1', he1⟩; rcases ht2 with ⟨hdr2, R2', hm2', he2⟩
  have hteq := (sameMem_hdr_det hm1' hm2').1
  rw [← he1, ← he2, hteq]

end

private theorem sameMem_bool_of_u8 {b1 b2 : Bool}
    (h : ([if b1 then (1 : UInt8) else 0]) = [if b2 then 1 else 0]) : b1 = b2 := by
  cases b1 <;> cases b2 <;> simp at h ⊢

private theorem sameMem_int_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {q : BitVec 64} {z1 z2 : Int}
    (hz1 : LkIntTwoZone H1 LkPersistMap.empty q z1)
    (hz2 : LkIntTwoZone H2 LkPersistMap.empty q z2) : z1 = z2 := by
  have ⟨_, _, _, hObjWf1, _⟩ := hRo1
  have ⟨_, _, _, hObjWf2, _⟩ := hRo2
  rcases hz1 with ⟨hlo1, hhi1, rfl⟩ | ⟨_, _, _, ⟨o1, ma1, ms1, md1, ls1, lc1, ho1, _, hpay1,
      hmd1Ne, _, _, hms1, _, hval1⟩ | ⟨_, _, _, _, _, _, hp1, _⟩⟩
  · rcases hz2 with ⟨hlo2, hhi2, hEq⟩ |
        ⟨_, _, _, ⟨o2, _, _, _, _, _, ho2, _⟩ | ⟨_, _, _, _, _, _, hp2, _⟩⟩
    · have h1' := congrArg (fun x : BitVec 64 => ((x >>> 1).setWidth 32).toInt) hEq
      have hbv : ∀ z : Int, lkMinSmallInt ≤ z → z ≤ lkMaxSmallInt →
          ((lkBox ((BitVec.ofInt 32 z).setWidth 64) >>> 1).setWidth 32).toInt = z := by
        intro z hlo hhi
        unfold lkBox; unfold lkMinSmallInt at hlo; unfold lkMaxSmallInt at hhi
        have h32 : ((((BitVec.ofInt 32 z).setWidth 64 <<< 1 ||| 1#64) >>> 1).setWidth 32) =
            BitVec.ofInt 32 z := by
          apply BitVec.eq_of_toNat_eq; wnf; omega
        rw [h32, BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]
      rw [hbv z1 hlo1 hhi1, hbv z2 hlo2 hhi2] at h1'; exact h1'
    · have hns := (hObjWf2 _ o2 ho2).2.1; rw [lkBox_isTaggedScalar] at hns; cases hns
    · cases hp2
  · rcases hz2 with ⟨_, _, hEq⟩ | ⟨_, _, _, ⟨o2, ma2, ms2, md2, ls2, lc2, ho2, _, hpay2,
        hmd2Ne, _, _, hms2, _, hval2⟩ | ⟨_, _, _, _, _, _, hp2, _⟩⟩
    · have hns := (hObjWf1 _ o1 ho1).2.1; rw [hEq, lkBox_isTaggedScalar] at hns; cases hns
    · obtain ⟨F1, hFo1⟩ := core_obj_sep hRo1 ho1 hm1
      obtain ⟨F2, hFo2⟩ := core_obj_sep hRo2 ho2 hm2
      dsimp only [LkHeapObj.atPtr] at hFo1 hFo2; rw [hpay1] at hFo1; rw [hpay2] at hFo2
      dsimp only [LkObjPayload.atPtr] at hFo1 hFo2
      rw [ite_eq_right hmd1Ne] at hFo1; rw [ite_eq_right hmd2Ne] at hFo2
      have hmdEq : md1 = md2 := Option.some.inj
        ((loadVal_cell64 (by fperm hFo1)).symm.trans (loadVal_cell64 (by fperm hFo2)))
      have hmsEq : ms1 = ms2 := Option.some.inj
        ((loadVal_cell (t := i32) (by decide) (by fperm hFo1)).symm.trans
          (loadVal_cell (t := i32) (by decide) (by fperm hFo2)))
      have hw1 := (hObjWf1 q o1 ho1).2.2.2.2.1; rw [hpay1] at hw1
      have hw2 := (hObjWf2 q o2 ho2).2.2.2.2.1; rw [hpay2] at hw2
      dsimp only [LkObjPayload.Wf] at hw1 hw2
      have hlenL : ls1.length = ls2.length := by
        have h1' := congrArg (fun x : BitVec 32 => x.toInt.natAbs) hmsEq
        rw [(hw1.2.2.2.2 hmd1Ne).1, (hw2.2.2.2.2 hmd2Ne).1] at h1'; exact h1'
      subst hmdEq
      have hLs : ls1 = ls2 := sameMem_array64_det hlenL (by fperm hFo1) (by fperm hFo2)
      have habs : z1.natAbs = z2.natAbs := by rw [← hval1, ← hval2, hLs]
      rw [hms1, hms2, hLs] at hmsEq
      unfold lkMpzIntSize at hmsEq
      have hPosI : (BitVec.ofNat 32 ls2.length).toInt = (ls2.length : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]
        have hlLt : ls2.length < 2 ^ 31 := by omega
        simp [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show ls2.length < 2 ^ 32 by omega),
          show 2 * ls2.length < 2 ^ 32 by omega]
      by_cases hneg1 : z1 < 0 <;> by_cases hneg2 : z2 < 0
      · omega
      · rw [ite_eq_left hneg1, ite_eq_right hneg2] at hmsEq
        have hi := congrArg BitVec.toInt hmsEq
        rw [BitVec.toInt_ofInt, hPosI, Int.bmod_eq_of_le (by omega) (by omega)] at hi; omega
      · rw [ite_eq_right hneg1, ite_eq_left hneg2] at hmsEq
        have hi := congrArg BitVec.toInt hmsEq
        rw [BitVec.toInt_ofInt, hPosI, Int.bmod_eq_of_le (by omega) (by omega)] at hi; omega
      · omega
    · cases hp2
  · cases hp1

private theorem sameMem_sub_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {q : BitVec 64} {a b : LkSubstringRaw}
    (ha : a.Realizes H1 LkPersistMap.empty q) (hb : b.Realizes H2 LkPersistMap.empty q) :
    a = b := by
  rcases a with ⟨s1, b1, e1⟩; rcases b with ⟨s2, b2, e2⟩
  rcases ha with ⟨sp1, bp1, ep1, hc1, hs1, hb1, he1⟩
  rcases hb with ⟨sp2, bp2, ep2, hc2, hs2, hb2, he2⟩
  obtain ⟨_, hOs', _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
  injection hOs' with x1 tl1; injection tl1 with x2 tl2; injection tl2 with x3 _; subst x1 x2 x3
  rw [sameMem_str_det hRo1 hRo2 hm1 hm2 hs1 hs2,
    sameMem_nat_det hRo1 hRo2 hm1 hm2 hb1 hb2, sameMem_nat_det hRo1 hRo2 hm1 hm2 he1 he2]

private theorem sameMem_src_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {q : BitVec 64} {a b : LkSourceInfo}
    (ha : a.Realizes H1 LkPersistMap.empty q) (hb : b.Realizes H2 LkPersistMap.empty q) :
    a = b := by
  cases a with
  | original _ _ _ _ =>
    cases b with
    | original _ _ _ _ =>
      rcases ha with ⟨l1, p1, t1, e1, hc1, hl1, hp1, ht1, he1⟩
      rcases hb with ⟨l2, p2, t2, e2, hc2, hl2, hp2, ht2, he2⟩
      obtain ⟨_, hOs', _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs' with x1 tl1; injection tl1 with x2 tl2
      injection tl2 with x3 tl3; injection tl3 with x4 _; subst x1 x2 x3 x4
      rw [sameMem_sub_det hRo1 hRo2 hm1 hm2 hl1 hl2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hp1 hp2,
        sameMem_sub_det hRo1 hRo2 hm1 hm2 ht1 ht2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 he1 he2]
    | synthetic _ _ _ =>
      rcases ha with ⟨_, _, _, _, hc1, _⟩; rcases hb with ⟨_, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | none =>
      rw [LkSourceInfo.Realizes] at hb; subst hb; rcases ha with ⟨_, _, _, _, hc1, _⟩
      exact absurd (core_isScalar_of_liveCtor hc1).2 (by decide)
  | synthetic _ _ c1 =>
    cases b with
    | original _ _ _ _ =>
      rcases ha with ⟨_, _, hc1, _⟩; rcases hb with ⟨_, _, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | synthetic _ _ c2 =>
      rcases ha with ⟨p1, e1, hc1, hp1, he1⟩; rcases hb with ⟨p2, e2, hc2, hp2, he2⟩
      obtain ⟨_, hOs', hSc'⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs' with x1 tl1; injection tl1 with x2 _; subst x1 x2
      rw [sameMem_nat_det hRo1 hRo2 hm1 hm2 hp1 hp2, sameMem_nat_det hRo1 hRo2 hm1 hm2 he1 he2,
        sameMem_bool_of_u8 (hSc' rfl)]
    | none =>
      rw [LkSourceInfo.Realizes] at hb; subst hb; rcases ha with ⟨_, _, hc1, _⟩
      exact absurd (core_isScalar_of_liveCtor hc1).2 (by decide)
  | none =>
    rw [LkSourceInfo.Realizes] at ha; subst ha
    cases b with
    | original _ _ _ _ =>
      rcases hb with ⟨_, _, _, _, hc2, _⟩
      exact absurd (core_isScalar_of_liveCtor hc2).2 (by decide)
    | synthetic _ _ _ =>
      rcases hb with ⟨_, _, hc2, _⟩; exact absurd (core_isScalar_of_liveCtor hc2).2 (by decide)
    | none => rfl

private theorem sameMem_arr_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {q : BitVec 64}
    {es1 es2 : List (BitVec 64)}
    (h1 : LkArrayPtrs H1 LkPersistMap.empty es1 q)
    (h2 : LkArrayPtrs H2 LkPersistMap.empty es2 q) : es1 = es2 := by
  rcases h1 with ⟨_, _, ha1⟩; rcases h2 with ⟨_, _, ha2⟩
  rcases ha1 with ⟨o1, ac1, ho1, _, hpay1⟩ | ⟨_, _, _, hp1, _⟩
  · rcases ha2 with ⟨o2, ac2, ho2, _, hpay2⟩ | ⟨_, _, _, hp2, _⟩
    · obtain ⟨F1, hFo1⟩ := core_obj_sep hRo1 ho1 hm1
      obtain ⟨F2, hFo2⟩ := core_obj_sep hRo2 ho2 hm2
      dsimp only [LkHeapObj.atPtr] at hFo1 hFo2; rw [hpay1] at hFo1; rw [hpay2] at hFo2
      dsimp only [LkObjPayload.atPtr] at hFo1 hFo2
      have hszEq : BitVec.ofNat 64 es1.length = BitVec.ofNat 64 es2.length :=
        Option.some.inj
          ((loadVal_cell64 (by fperm hFo1)).symm.trans (loadVal_cell64 (by fperm hFo2)))
      have ⟨_, _, _, hObjWf1, _⟩ := hRo1; have ⟨_, _, _, hObjWf2, _⟩ := hRo2
      have hw1 := (hObjWf1 q o1 ho1).2.2.2.2.1; rw [hpay1] at hw1
      have hw2 := (hObjWf2 q o2 ho2).2.2.2.2.1; rw [hpay2] at hw2
      dsimp only [LkObjPayload.Wf] at hw1 hw2
      have hlen : es1.length = es2.length := by
        have h1' := congrArg BitVec.toNat hszEq; simp only [BitVec.toNat_ofNat] at h1'
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1'; exact h1'
      exact sameMem_array64_det hlen (by fperm hFo1) (by fperm hFo2)
    · cases hp2
  · cases hp1

mutual
private theorem sameMem_syntax_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) :
    ∀ (s1 : LkSyntax) {q : BitVec 64} {s2 : LkSyntax},
      s1.Realizes H1 LkPersistMap.empty q → s2.Realizes H2 LkPersistMap.empty q → s1 = s2
  | .missing, _, s2, h1, h2 => by
    rw [LkSyntax.Realizes] at h1; subst h1
    cases s2 with
    | missing => rfl
    | node _ _ _ =>
      rcases h2 with ⟨_, _, _, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | atom _ _ =>
      rcases h2 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | ident _ _ _ _ =>
      rcases h2 with ⟨_, _, _, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | .node info1 kind1 args1, _, s2, h1, h2 => by
    cases s2 with
    | missing =>
      rw [LkSyntax.Realizes] at h2; subst h2
      rcases h1 with ⟨_, _, _, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | node info2 kind2 args2 =>
      rcases h1 with ⟨i1, k1, a1, es1, hc1, hi1, hk1, ha1, hl1⟩
      rcases h2 with ⟨i2, k2, a2, es2, hc2, hi2, hk2, ha2, hl2⟩
      obtain ⟨_, hOs', _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs' with x1 tl1; injection tl1 with x2 tl2; injection tl2 with x3 _
      subst x1 x2 x3
      have hesEq := sameMem_arr_det hRo1 hRo2 hm1 hm2 ha1 ha2; subst hesEq
      rw [sameMem_src_det hRo1 hRo2 hm1 hm2 hi1 hi2,
        sameMem_name_det hRo1 hRo2 hm1 hm2 hk1 hk2,
        sameMem_syntaxList_det hRo1 hRo2 hm1 hm2 args1 hl1 hl2]
    | atom _ _ =>
      rcases h1 with ⟨_, _, _, _, hc1, _⟩; rcases h2 with ⟨_, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | ident _ _ _ _ =>
      rcases h1 with ⟨_, _, _, _, hc1, _⟩; rcases h2 with ⟨_, _, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | .atom info1 val1, _, s2, h1, h2 => by
    cases s2 with
    | missing =>
      rw [LkSyntax.Realizes] at h2; subst h2
      rcases h1 with ⟨_, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | node _ _ _ =>
      rcases h1 with ⟨_, _, hc1, _⟩; rcases h2 with ⟨_, _, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | atom info2 val2 =>
      rcases h1 with ⟨i1, v1, hc1, hi1, hv1⟩; rcases h2 with ⟨i2, v2, hc2, hi2, hv2⟩
      obtain ⟨_, hOs', _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs' with x1 tl1; injection tl1 with x2 _; subst x1 x2
      rw [sameMem_src_det hRo1 hRo2 hm1 hm2 hi1 hi2, sameMem_str_det hRo1 hRo2 hm1 hm2 hv1 hv2]
    | ident _ _ _ _ =>
      rcases h1 with ⟨_, _, hc1, _⟩; rcases h2 with ⟨_, _, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | .ident info1 raw1 val1 pre1, _, s2, h1, h2 => by
    cases s2 with
    | missing =>
      rw [LkSyntax.Realizes] at h2; subst h2
      rcases h1 with ⟨_, _, _, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | node _ _ _ =>
      rcases h1 with ⟨_, _, _, _, hc1, _⟩; rcases h2 with ⟨_, _, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | atom _ _ =>
      rcases h1 with ⟨_, _, _, _, hc1, _⟩; rcases h2 with ⟨_, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | ident info2 raw2 val2 pre2 =>
      rcases h1 with ⟨i1, r1, v1, p1, hc1, hi1, hr1, hv1, hp1⟩
      rcases h2 with ⟨i2, r2, v2, p2, hc2, hi2, hr2, hv2, hp2⟩
      obtain ⟨_, hOs', _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs' with x1 tl1; injection tl1 with x2 tl2
      injection tl2 with x3 tl3; injection tl3 with x4 _; subst x1 x2 x3 x4
      have hPreDet : pre1 = pre2 := sameMem_list_det hRo1 hRo2 hm1 hm2 (fun _ a b ha hb => by
        cases a <;> cases b <;> dsimp only [LkSyntaxPreresolved.Realizes] at ha hb
        · rcases ha with ⟨n1, hca, hn1⟩; rcases hb with ⟨n2, hcb, hn2⟩
          obtain ⟨_, hOsP, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb
          injection hOsP with xn _; subst xn
          exact congrArg LkSyntaxPreresolved.namespace (sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2)
        · rcases ha with ⟨_, hca, _⟩; rcases hb with ⟨_, _, hcb, _⟩
          exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb).1 (by decide)
        · rcases ha with ⟨_, _, hca, _⟩; rcases hb with ⟨_, hcb, _⟩
          exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb).1 (by decide)
        · rcases ha with ⟨n1, f1, hca, hn1, hf1⟩; rcases hb with ⟨n2, f2, hcb, hn2, hf2⟩
          obtain ⟨_, hOsP, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb
          injection hOsP with xn tlP; injection tlP with xf _; subst xn xf
          rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2,
            sameMem_list_det (P1 := fun bs q => LkStringRealizes H1 LkPersistMap.empty q bs)
              (P2 := fun bs q => LkStringRealizes H2 LkPersistMap.empty q bs)
              hRo1 hRo2 hm1 hm2 (fun _ _ _ x y => sameMem_str_det hRo1 hRo2 hm1 hm2 x y) hf1 hf2])
        hp1 hp2
      rw [sameMem_src_det hRo1 hRo2 hm1 hm2 hi1 hi2, sameMem_sub_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_name_det hRo1 hRo2 hm1 hm2 hv1 hv2, hPreDet]

private theorem sameMem_syntaxList_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) :
    ∀ (xs : List LkSyntax) {ys : List LkSyntax} {ps : List (BitVec 64)},
      LkSyntax.RealizesList H1 LkPersistMap.empty xs ps →
      LkSyntax.RealizesList H2 LkPersistMap.empty ys ps → xs = ys
  | [], ys, ps, hx, hy => by cases ps <;> cases ys <;> simp [LkSyntax.RealizesList] at hx hy ⊢
  | x :: xs, ys, ps, hx, hy => by
    cases ps with
    | nil => cases hx
    | cons p ps' =>
      cases ys with
      | nil => cases hy
      | cons y ys' =>
        rw [sameMem_syntax_det hRo1 hRo2 hm1 hm2 x hx.1 hy.1,
          sameMem_syntaxList_det hRo1 hRo2 hm1 hm2 xs hx.2 hy.2]
end

public section

theorem sameMem_expr_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) :
    ∀ {p : BitVec 64} {e1 e2 : LkExpr}, LiveExprIn H1 p e1 → LiveExprIn H2 p e2 → e1 = e2 := by
  intro p e1
  induction e1 generalizing p with
  | bvar i1 =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨p1, hc1, hn1, _⟩; rcases h2 with ⟨p2, hc2, hn2, _⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkExpr.bvar (sameMem_nat_det hRo1 hRo2 hm1 hm2 hn1 hn2)
  | fvar n1 =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨p1, hc1, hn1⟩; rcases h2 with ⟨p2, hc2, hn2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkExpr.fvar (sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2)
  | mvar n1 =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨p1, hc1, hn1⟩; rcases h2 with ⟨p2, hc2, hn2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkExpr.mvar (sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2)
  | sort u1 =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨p1, hc1, hu1, _⟩; rcases h2 with ⟨p2, hc2, hu2, _⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkExpr.sort (sameMem_level_det hRo1 hRo2 hm1 hm2 hu1 hu2)
  | const n1 us1 =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨np1, up1, hc1, hn1, hu1, _⟩; rcases h2 with ⟨np2, up2, hc2, hn2, hu2, _⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hnp htl; injection htl with hup _; subst hnp hup
    rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2,
      sameMem_list_det (P1 := LkLevel.Realizes H1 LkPersistMap.empty)
        (P2 := LkLevel.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
        (fun _ _ _ x y => sameMem_level_det hRo1 hRo2 hm1 hm2 x y) hu1 hu2]
  | app f1 a1 ihf iha =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨fp1, ap1, hc1, hf1, ha1⟩; rcases h2 with ⟨fp2, ap2, hc2, hf2, ha2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hfp htl; injection htl with hap _; subst hfp hap
    rw [ihf hf1 hf2, iha ha1 ha2]
  | lam n1 t1 b1 bi1 iht ihb =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 with
    | lam n2 t2 b2 bi2 =>
      rcases h1 with ⟨np1, tp1, bp1, hc1, hn1, ht1, hb1⟩
      rcases h2 with ⟨np2, tp2, bp2, hc2, hn2, ht2, hb2⟩
      obtain ⟨_, hOs, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hnp htl1; injection htl1 with htp htl2; injection htl2 with hbp _
      subst hnp htp hbp
      have hbi : bi1 = bi2 := by
        have hSc' := hSc (by simp [scalarToBytes, Ty.bytes, Int.toBytes_length])
        have hLast := List.append_inj_right' hSc' rfl
        cases bi1 <;> cases bi2 <;> first | rfl | (simp [LkBinderInfo.toU8] at hLast)
      rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2, iht ht1 ht2, ihb hb1 hb2, hbi]
    | _ => simp [lkExprTag] at ht
  | forallE n1 t1 b1 bi1 iht ihb =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 with
    | forallE n2 t2 b2 bi2 =>
      rcases h1 with ⟨np1, tp1, bp1, hc1, hn1, ht1, hb1⟩
      rcases h2 with ⟨np2, tp2, bp2, hc2, hn2, ht2, hb2⟩
      obtain ⟨_, hOs, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hnp htl1; injection htl1 with htp htl2; injection htl2 with hbp _
      subst hnp htp hbp
      have hbi : bi1 = bi2 := by
        have hSc' := hSc (by simp [scalarToBytes, Ty.bytes, Int.toBytes_length])
        have hLast := List.append_inj_right' hSc' rfl
        cases bi1 <;> cases bi2 <;> first | rfl | (simp [LkBinderInfo.toU8] at hLast)
      rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2, iht ht1 ht2, ihb hb1 hb2, hbi]
    | _ => simp [lkExprTag] at ht
  | letE n1 t1 v1 b1 nd1 iht ihv ihb =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 with
    | letE n2 t2 v2 b2 nd2 =>
      rcases h1 with ⟨np1, tp1, vp1, bp1, hc1, hn1, ht1, hv1, hb1⟩
      rcases h2 with ⟨np2, tp2, vp2, bp2, hc2, hn2, ht2, hv2, hb2⟩
      obtain ⟨_, hOs, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hnp htl1; injection htl1 with htp htl2
      injection htl2 with hvp htl3; injection htl3 with hbp _
      subst hnp htp hvp hbp
      have hnd : nd1 = nd2 := by
        have hSc' := hSc (by simp [scalarToBytes, Ty.bytes, Int.toBytes_length])
        have hLast := List.append_inj_right' hSc' rfl
        cases nd1 <;> cases nd2 <;> first | rfl | (simp at hLast)
      rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2, iht ht1 ht2, ihv hv1 hv2, ihb hb1 hb2, hnd]
    | _ => simp [lkExprTag] at ht
  | lit l1 =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨p1, hc1, hl1⟩; rcases h2 with ⟨p2, hc2, hl2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hp _; subst hp
    exact congrArg LkExpr.lit (sameMem_lit_det hRo1 hRo2 hm1 hm2 hl1 hl2)
  | mdata md1 e1' ihe =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 with
    | mdata md2 e2' =>
      rcases h1 with ⟨mp1, ep1, hc1, hmd1, he1'⟩; rcases h2 with ⟨mp2, ep2, hc2, hmd2, he2'⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hmp htl; injection htl with hep _; subst hmp hep
      have hmdEq : md1 = md2 := sameMem_list_det hRo1 hRo2 hm1 hm2 (fun q a b ha hb => by
        rcases a with ⟨ak, av⟩; rcases b with ⟨bk, bv⟩
        rcases ha with ⟨ka1, va1, hca1, hka1, hva1⟩; rcases hb with ⟨kb1, vb1, hcb1, hkb1, hvb1⟩
        obtain ⟨_, hOsP, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca1 hcb1
        injection hOsP with hk htlP; injection htlP with hv _; subst hk hv
        have hkEq := sameMem_name_det hRo1 hRo2 hm1 hm2 hka1 hkb1
        subst hkEq; congr 1
        cases av <;> cases bv <;> dsimp only [LkDataValue.Realizes] at hva1 hvb1 <;> first
          | (rcases hva1 with ⟨p1, h1', x1⟩; rcases hvb1 with ⟨p2, h2', x2⟩;
             obtain ⟨htv, hOv, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 h1' h2';
             first
             | (injection hOv with hpv _; subst hpv;
                first
                | exact congrArg LkDataValue.ofString (sameMem_str_det hRo1 hRo2 hm1 hm2 x1 x2)
                | exact congrArg LkDataValue.ofName (sameMem_name_det hRo1 hRo2 hm1 hm2 x1 x2)
                | exact congrArg LkDataValue.ofNat (sameMem_nat_det hRo1 hRo2 hm1 hm2 x1 x2)
                | exact congrArg LkDataValue.ofInt (sameMem_int_det hRo1 hRo2 hm1 hm2 x1 x2)
                | exact congrArg LkDataValue.ofSyntax
                    (sameMem_syntax_det hRo1 hRo2 hm1 hm2 _ x1 x2))
             | exact absurd htv (by decide))
          | (obtain ⟨_, _, hSv⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hva1 hvb1;
             exact congrArg LkDataValue.ofBool (sameMem_bool_of_u8 (hSv rfl)))
          | (rcases hva1 with ⟨_, h1', _⟩;
             exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 h1' hvb1).1 (by decide))
          | (rcases hvb1 with ⟨_, h2', _⟩;
             exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hva1 h2').1 (by decide))) hmd1 hmd2
      rw [hmdEq, ihe he1' he2']
    | _ => simp [lkExprTag] at ht
  | proj s1 i1 st1 ihs =>
    intro e2 h1 h2; have ht := sameMem_expr_tag_eq hRo1 hRo2 hm1 hm2 h1 h2
    cases e2 <;> try (simp [lkExprTag] at ht)
    rcases h1 with ⟨sp1, ip1, stp1, hc1, hs1, hi1, hst1⟩
    rcases h2 with ⟨sp2, ip2, stp2, hc2, hs2, hi2, hst2⟩
    obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
    injection hOs with hsp htl1; injection htl1 with hip htl2; injection htl2 with hstp _
    subst hsp hip hstp
    rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hs1 hs2, sameMem_nat_det hRo1 hRo2 hm1 hm2 hi1 hi2,
      ihs hst1 hst2]

theorem sameMem_cval_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {c1 c2 : LkConstantVal}
    (h1 : c1.Realizes H1 LkPersistMap.empty p) (h2 : c2.Realizes H2 LkPersistMap.empty p) :
    c1 = c2 := by
  rcases c1 with ⟨n1, l1, t1⟩; rcases c2 with ⟨n2, l2, t2⟩
  rcases h1 with ⟨np1, lp1, tp1, hc1, hn1, hl1, ht1⟩
  rcases h2 with ⟨np2, lp2, tp2, hc2, hn2, hl2, ht2⟩
  obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
  injection hOs with hnp htl1; injection htl1 with hlp htl2; injection htl2 with htp _
  subst hnp hlp htp
  rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hn1 hn2,
    sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
      (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
      (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hl1 hl2,
    sameMem_expr_det hRo1 hRo2 hm1 hm2 ht1 ht2]

end

private theorem sameMem_hints_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m)
    {p : BitVec 64} {h1 h2 : LkReducibilityHints}
    (r1 : h1.Realizes H1 LkPersistMap.empty p) (r2 : h2.Realizes H2 LkPersistMap.empty p) :
    h1 = h2 := by
  cases h1 <;> cases h2 <;> simp only [LkReducibilityHints.Realizes] at r1 r2
  · rfl
  · rw [r1] at r2; exact absurd r2 (by decide)
  · subst r1; exact absurd (core_isScalar_of_liveCtor r2).2 (by decide)
  · rw [r1] at r2; exact absurd r2 (by decide)
  · rfl
  · subst r1; exact absurd (core_isScalar_of_liveCtor r2).2 (by decide)
  · subst r2; exact absurd (core_isScalar_of_liveCtor r1).2 (by decide)
  · subst r2; exact absurd (core_isScalar_of_liveCtor r1).2 (by decide)
  · rename_i a b
    obtain ⟨_, _, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 r1 r2
    have hSc' := hSc (by simp [scalarToBytes, Ty.bytes, Int.toBytes_length])
    have hB := congrArg (fun bs => BitVec.ofInt 32 (Int.ofBytes bs)) hSc'
    change BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 a.toInt)) =
      BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 b.toInt)) at hB
    simp only [ofInt_ofBytes_toBytes_4] at hB
    exact congrArg LkReducibilityHints.regularHint hB

private theorem sameMem_cinfo_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {c1 c2 : LkConstInfo}
    (h1 : LiveCInfoIn H1 p c1) (h2 : LiveCInfoIn H2 p c2) : c1 = c2 := by
  cases c1 with
  | axInfo a1 =>
    cases c2 with
    | axInfo a2 =>
      rcases a1 with ⟨_, _⟩; rcases a2 with ⟨_, _⟩
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_bool_of_u8 (hScV rfl)]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | defnInfo d1 =>
    cases c2 with
    | defnInfo d2 =>
      rcases d1 with ⟨_, _, _, s1, _⟩; rcases d2 with ⟨_, _, _, s2, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, hp1, ap1, hcv1, hr1, hv1, hh1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, hp2, ap2, hcv2, hr2, hv2, hh2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2
      injection htl2 with h3' htl3; injection htl3 with h4' _
      subst h1' h2' h3' h4'
      have hScV' := hScV rfl
      have hsEq : s1 = s2 := by cases s1 <;> cases s2 <;> simp [LkDefSafety.toU8] at hScV' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        sameMem_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | thmInfo t1 =>
    cases c2 with
    | thmInfo t2 =>
      rcases t1 with ⟨_, _, _⟩; rcases t2 with ⟨_, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' _
      subst h1' h2' h3'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | opaqueInfo o1 =>
    cases c2 with
    | opaqueInfo o2 =>
      rcases o1 with ⟨_, _, _, _⟩; rcases o2 with ⟨_, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' _
      subst h1' h2' h3'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        sameMem_bool_of_u8 (hScV rfl),
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | quotInfo q1 =>
    cases c2 with
    | quotInfo q2 =>
      rcases q1 with ⟨_, k1⟩; rcases q2 with ⟨_, k2⟩
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      have hScV' := hScV rfl
      have hkEq : k1 = k2 := by cases k1 <;> cases k2 <;> simp [LkQuotKind.toU8] at hScV' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, hkEq]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | inductInfo iv1 =>
    cases c2 with
    | inductInfo iv2 =>
      rcases iv1 with ⟨_, _, _, _, _, _, r1, u1, n1, p1, k1, e1, l1, rf1⟩
      rcases iv2 with ⟨_, _, _, _, _, _, r2, u2, n2, p2, k2, e2, l2, rf2⟩
      rcases h1 with ⟨v1, hc1, hrf1, cv1, np1, ni1, al1, ct1, nn1, hcv1, hr1, hnp1, hni1,
        hal1, hct1, hnn1⟩
      rcases h2 with ⟨v2, hc2, hrf2, cv2, np2, ni2, al2, ct2, nn2, hcv2, hr2, hnp2, hni2,
        hal2, hct2, hnn2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' htl3
      injection htl3 with h4' htl4; injection htl4 with h5' htl5; injection htl5 with h6' _
      subst h1' h2' h3' h4' h5' h6'
      have hScV' := hScV rfl
      subst hrf1 hrf2
      simp only [List.cons.injEq] at hScV'
      have h1r : r1 = r2 := sameMem_bool_of_u8 (by simp [hScV'.1])
      have h2r : u1 = u2 := sameMem_bool_of_u8 (by simp [hScV'.2.1])
      have h3r : n1 = n2 := sameMem_bool_of_u8 (by simp [hScV'.2.2.1])
      have h4r : p1 = p2 := sameMem_bool_of_u8 (by simp [hScV'.2.2.2.1])
      have h5r : k1 = k2 := sameMem_bool_of_u8 (by simp [hScV'.2.2.2.2.1])
      have h6r : e1 = e2 := sameMem_bool_of_u8 (by simp [hScV'.2.2.2.2.2.1])
      have h7r : l1 = l2 := sameMem_bool_of_u8 (by simp [hScV'.2.2.2.2.2.2.1])
      subst h1r h2r h3r h4r h5r h6r h7r
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hni1 hni2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hal1 hal2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hct1 hct2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnn1 hnn2]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | ctorInfo cv1' =>
    cases c2 with
    | ctorInfo cv2' =>
      rcases cv1' with ⟨_, _, _, _, _, _⟩; rcases cv2' with ⟨_, _, _, _, _, _⟩
      rcases h1 with ⟨v1, hc1, cv1, in1, ci1, np1, nf1, hcv1, hr1, hin1, hci1, hnp1, hnf1⟩
      rcases h2 with ⟨v2, hc2, cv2, in2, ci2, np2, nf2, hcv2, hr2, hin2, hci2, hnp2, hnf2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' htl3
      injection htl3 with h4' htl4; injection htl4 with h5' _
      subst h1' h2' h3' h4' h5'
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_name_det hRo1 hRo2 hm1 hm2 hin1 hin2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hci1 hci2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnf1 hnf2,
        sameMem_bool_of_u8 (hScV rfl)]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | recInfo rv1 =>
    cases c2 with
    | recInfo rv2 =>
      rcases rv1 with ⟨_, _, _, _, _, _, _, k1, u1⟩
      rcases rv2 with ⟨_, _, _, _, _, _, _, k2, u2⟩
      rcases h1 with ⟨v1, hc1, cv1, al1, np1, ni1, nm1, nmi1, ru1, hcv1, hr1, hal1, hnp1, hni1,
        hnm1, hnmi1, hru1⟩
      rcases h2 with ⟨v2, hc2, cv2, al2, np2, ni2, nm2, nmi2, ru2, hcv2, hr2, hal2, hnp2, hni2,
        hnm2, hnmi2, hru2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with h1' htl1; injection htl1 with h2' htl2; injection htl2 with h3' htl3
      injection htl3 with h4' htl4; injection htl4 with h5' htl5; injection htl5 with h6' htl6
      injection htl6 with h7' _
      subst h1' h2' h3' h4' h5' h6' h7'
      have hScV' := hScV rfl
      simp only [List.cons.injEq] at hScV'
      have hkEq : k1 = k2 := sameMem_bool_of_u8 (by simp [hScV'.1])
      have huEq : u1 = u2 := sameMem_bool_of_u8 (by simp [hScV'.2.1])
      subst hkEq huEq
      have hRuEq := sameMem_list_det hRo1 hRo2 hm1 hm2 (fun q a b ha hb => by
        rcases a with ⟨an1, af1, ar1⟩; rcases b with ⟨an2, af2, ar2⟩
        rcases ha with ⟨p1, p2, p3, hca, ha1, ha2, ha3⟩
        rcases hb with ⟨q1, q2, q3, hcb, hb1, hb2, hb3⟩
        obtain ⟨_, hOsR, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb
        injection hOsR with x1 xtl1; injection xtl1 with x2 xtl2; injection xtl2 with x3 _
        subst x1 x2 x3
        rw [sameMem_name_det hRo1 hRo2 hm1 hm2 ha1 hb1, sameMem_nat_det hRo1 hRo2 hm1 hm2 ha2 hb2,
          sameMem_expr_det hRo1 hRo2 hm1 hm2 ha3 hb3]) hru1 hru2
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hal1 hal2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnp1 hnp2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hni1 hni2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnm1 hnm2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hnmi1 hnmi2, hRuEq]
    | _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)

private theorem sameMem_decl_det {H1 H2 : LkHeapMap} {mObj1 mObj2 m : Mem 64}
    {R1 R2 : Mem 64 → Prop} (hRo1 : LkCoreObjsRo H1 mObj1) (hRo2 : LkCoreObjsRo H2 mObj2)
    (hm1 : (Eq mObj1 ⋆ R1) m) (hm2 : (Eq mObj2 ⋆ R2) m) {p : BitVec 64} {d1 d2 : LkDecl}
    (h1 : LiveDeclIn H1 p d1) (h2 : LiveDeclIn H2 p d2) : d1 = d2 := by
  cases d1 with
  | quotDecl =>
    rw [LiveDeclIn, LkDecl.Realizes] at h1; subst h1
    cases d2 with
    | quotDecl => rfl
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases h2 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | inductDecl _ _ _ _ =>
      rcases h2 with ⟨_, _, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
  | axDecl a1 =>
    cases d2 with
    | quotDecl =>
      rw [LiveDeclIn, LkDecl.Realizes] at h2; subst h2
      rcases h1 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | axDecl a2 =>
      rcases h1 with ⟨v1, hc1, cv1, hcv1, hr1⟩; rcases h2 with ⟨v2, hc2, cv2, hcv2, hr2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with hcv _; subst hcv
      rcases a1 with ⟨_, _⟩; rcases a2 with ⟨_, _⟩
      dsimp only at hr1 hr2
      have hU := sameMem_bool_of_u8 (hScV rfl); dsimp only at hU
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, hU]
    | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | inductDecl _ _ _ _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | defnDecl d1 =>
    cases d2 with
    | quotDecl =>
      rw [LiveDeclIn, LkDecl.Realizes] at h2; subst h2
      rcases h1 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | defnDecl d2 =>
      rcases h1 with ⟨v1, hc1, cv1, vp1, hp1, ap1, hcv1, hr1, hv1, hh1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, hp2, ap2, hcv2, hr2, hv2, hh2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with x1 tl1; injection tl1 with x2 tl2
      injection tl2 with x3 tl3; injection tl3 with x4 _
      subst x1 x2 x3 x4
      rcases d1 with ⟨_, _, _, s1, _⟩; rcases d2 with ⟨_, _, _, s2, _⟩
      dsimp only at hr1 hr2 hv1 hv2 hh1 hh2 ha1 ha2
      have hScV' := hScV rfl
      have hsEq : s1 = s2 := by cases s1 <;> cases s2 <;> simp [LkDefSafety.toU8] at hScV' ⊢
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        sameMem_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | axDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | inductDecl _ _ _ _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | thmDecl t1 =>
    cases d2 with
    | quotDecl =>
      rw [LiveDeclIn, LkDecl.Realizes] at h2; subst h2
      rcases h1 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | thmDecl t2 =>
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with x1 tl1; injection tl1 with x2 tl2; injection tl2 with x3 _
      subst x1 x2 x3
      rcases t1 with ⟨_, _, _⟩; rcases t2 with ⟨_, _, _⟩
      dsimp only at hr1 hr2 hv1 hv2 ha1 ha2
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | axDecl _ | defnDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | inductDecl _ _ _ _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | opaqueDecl o1 =>
    cases d2 with
    | quotDecl =>
      rw [LiveDeclIn, LkDecl.Realizes] at h2; subst h2
      rcases h1 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | opaqueDecl o2 =>
      rcases h1 with ⟨v1, hc1, cv1, vp1, ap1, hcv1, hr1, hv1, ha1⟩
      rcases h2 with ⟨v2, hc2, cv2, vp2, ap2, hcv2, hr2, hv2, ha2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hv _; subst hv
      obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
      injection hOsV with x1 tl1; injection tl1 with x2 tl2; injection tl2 with x3 _
      subst x1 x2 x3
      rcases o1 with ⟨_, _, _, _⟩; rcases o2 with ⟨_, _, _, _⟩
      dsimp only at hr1 hr2 hv1 hv2 ha1 ha2
      have hU := sameMem_bool_of_u8 (hScV rfl); dsimp only at hU
      rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
        hU,
        sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
          (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]
    | axDecl _ | defnDecl _ | thmDecl _ | mutualDefnDecl _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | inductDecl _ _ _ _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | mutualDefnDecl vs1 =>
    cases d2 with
    | quotDecl =>
      rw [LiveDeclIn, LkDecl.Realizes] at h2; subst h2
      rcases h1 with ⟨_, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | mutualDefnDecl vs2 =>
      rcases h1 with ⟨vp1, hc1, hvs1⟩; rcases h2 with ⟨vp2, hc2, hvs2⟩
      obtain ⟨_, hOs, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with hvp _; subst hvp
      exact congrArg LkDecl.mutualDefnDecl
        (sameMem_list_det hRo1 hRo2 hm1 hm2 (fun q a b ha hb => by
        rcases a with ⟨_, _, _, s1, _⟩; rcases b with ⟨_, _, _, s2, _⟩
        rcases ha with ⟨cv1, vp1, hp1, ap1, hcv1, hr1, hv1, hh1, ha1⟩
        rcases hb with ⟨cv2, vp2, hp2, ap2, hcv2, hr2, hv2, hh2, ha2⟩
        obtain ⟨_, hOsV, hScV⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcv1 hcv2
        injection hOsV with x1 tl1; injection tl1 with x2 tl2
        injection tl2 with x3 tl3; injection tl3 with x4 _
        subst x1 x2 x3 x4
        have hScV' := hScV rfl
        have hsEq : s1 = s2 := by cases s1 <;> cases s2 <;> simp [LkDefSafety.toU8] at hScV' ⊢
        rw [sameMem_cval_det hRo1 hRo2 hm1 hm2 hr1 hr2, sameMem_expr_det hRo1 hRo2 hm1 hm2 hv1 hv2,
          sameMem_hints_det hRo1 hRo2 hm1 hm2 hh1 hh2, hsEq,
          sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
            (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
            (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) ha1 ha2]) hvs1 hvs2)
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
    | inductDecl _ _ _ _ =>
      rcases h1 with ⟨_, hc1, _⟩; rcases h2 with ⟨_, _, _, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)
  | inductDecl lp1 np1 ty1 u1 =>
    cases d2 with
    | quotDecl =>
      rw [LiveDeclIn, LkDecl.Realizes] at h2; subst h2
      rcases h1 with ⟨_, _, _, hc, _⟩; exact absurd (core_isScalar_of_liveCtor hc).2 (by decide)
    | inductDecl lp2 np2 ty2 u2 =>
      rcases h1 with ⟨l1, n1, t1, hc1, hl1, hn1, ht1⟩
      rcases h2 with ⟨l2, n2, t2, hc2, hl2, hn2, ht2⟩
      obtain ⟨_, hOs, hSc⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2
      injection hOs with x1 tl1; injection tl1 with x2 tl2; injection tl2 with x3 _
      subst x1 x2 x3
      have hTyEq := sameMem_list_det hRo1 hRo2 hm1 hm2 (fun q a b ha hb => by
        rcases a with ⟨_, _, _, a1, a2, a3, a4, a5⟩; rcases b with ⟨_, _, _, b1, b2, b3, b4, b5⟩
        rcases ha with ⟨p1, p2, p3, hca, ha1, ha2, ha3⟩
        rcases hb with ⟨q1, q2, q3, hcb, hb1, hb2, hb3⟩
        obtain ⟨_, hOsI, hScI⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hca hcb
        injection hOsI with y1 ytl1; injection ytl1 with y2 ytl2; injection ytl2 with y3 _
        subst y1 y2 y3
        have hScI' := hScI rfl
        simp only [List.cons.injEq] at hScI'
        have hf1 : a1 = b1 := sameMem_bool_of_u8 (by simp [hScI'.1])
        have hf2 : a2 = b2 := sameMem_bool_of_u8 (by simp [hScI'.2.1])
        have hf3 : a3 = b3 := sameMem_bool_of_u8 (by simp [hScI'.2.2.1])
        have hf4 : a4 = b4 := sameMem_bool_of_u8 (by simp [hScI'.2.2.2.1])
        have hf5 : a5 = b5 := sameMem_bool_of_u8 (by simp [hScI'.2.2.2.2.1])
        subst hf1 hf2 hf3 hf4 hf5
        have hCsEq := sameMem_list_det hRo1 hRo2 hm1 hm2 (fun q c d hc' hd' => by
          rcases c with ⟨_, _⟩; rcases d with ⟨_, _⟩
          rcases hc' with ⟨z1, z2, hcc, hc1', hc2'⟩; rcases hd' with ⟨w1, w2, hcd, hd1', hd2'⟩
          obtain ⟨_, hOsC, _⟩ := sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hcc hcd
          injection hOsC with u1' utl; injection utl with u2' _; subst u1' u2'
          rw [sameMem_name_det hRo1 hRo2 hm1 hm2 hc1' hd1',
            sameMem_expr_det hRo1 hRo2 hm1 hm2 hc2' hd2']) ha3 hb3
        rw [sameMem_name_det hRo1 hRo2 hm1 hm2 ha1 hb1,
          sameMem_expr_det hRo1 hRo2 hm1 hm2 ha2 hb2, hCsEq]) ht1 ht2
      rw [sameMem_list_det (P1 := LkName.Realizes H1 LkPersistMap.empty)
            (P2 := LkName.Realizes H2 LkPersistMap.empty) hRo1 hRo2 hm1 hm2
          (fun _ _ _ x y => sameMem_name_det hRo1 hRo2 hm1 hm2 x y) hl1 hl2,
        sameMem_nat_det hRo1 hRo2 hm1 hm2 hn1 hn2, hTyEq, sameMem_bool_of_u8 (hSc rfl)]
    | axDecl _ | defnDecl _ | thmDecl _ | opaqueDecl _ | mutualDefnDecl _ =>
      rcases h1 with ⟨_, _, _, hc1, _⟩; rcases h2 with ⟨_, hc2, _⟩
      exact absurd (sameMem_ctor_eq hRo1 hRo2 hm1 hm2 hc1 hc2).1 (by decide)

private theorem sameMem_slots_det :
    ∀ {base : BitVec 64} {s1 : List LkEnvSlot} {s2 : List LkEnvEntryVal}
      {R1 R2 : Mem 64 → Prop} {m : Mem 64},
      s1.length = s2.length → (lkEnvSlots base s1 ⋆ R1) m →
      (lkEnvEntriesMem base s2 ⋆ R2) m → s2 = s1.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩
  | _, [], [], _, _, _, _, _, _ => rfl
  | _, [], _ :: _, _, _, _, hl, _, _ => by cases hl
  | _, _ :: _, [], _, _, _, hl, _, _ => by cases hl
  | base, a :: as, b :: bs, R1, R2, m, hl, h1, h2 => by
    simp only [lkEnvSlots, lkEnvEntriesMem] at h1 h2
    rcases a with ⟨a0, a1, a2, a3⟩; rcases b with ⟨b0, b1, b2, b3⟩
    unfold LkEnvSlot.atPtr at h1; unfold LkEnvEntryVal.atPtr at h2
    have e0 : b0 = a0 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    have e1 : b1 = a1 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    have e2 : b2 = a2 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    have e3 : b3 = a3 := Option.some.inj
      ((loadVal_cell64 (by fperm h2)).symm.trans (loadVal_cell64 (by fperm h1)))
    subst e0 e1 e2 e3
    exact congrArg _ (sameMem_slots_det (Nat.succ.inj hl) (by fperm h1) (by fperm h2))

public section

/-- Proves BOTH `LkEnvDataReflectsLkEnv H1 envD lkenv` AND `LkEnvHasEntry st.1 envD →
LkEnvHasEntry H1 envD` directly from `(lkDecodeModel.inv rt st roots ⋆ envD.mem st envPtr ⋆ P1) m`
and `(LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envPtr lkenv ⋆ P2) m` in the same memory `m`
(`0` extra hypotheses!). -/
theorem lkEnvData_sync_of_lkEnvLiveMem {rt envPtr : BitVec 64} {st : DecodeSt} {roots : Bag}
    {envD : LkDecodeEnvData} {H1 : LkHeapMap} {lkenv : LkEnv}
    {P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (hDec : (lkDecodeModel.inv rt st roots ⋆ envD.mem st envPtr ⋆ P1) m)
    (hSem : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envPtr lkenv ⋆ P2) m) :
    LkEnvDataReflectsLkEnv H1 envD lkenv ∧
    (∀ nm ci, LkEnvHasEntry st.1 envD nm ci → LkEnvHasEntry H1 envD nm ci) := by
  obtain ⟨_, mObjD, hRoD, _, _, _, hmSpD, _⟩ :=
    lkDecodeInv_split_mObj (by fperm hDec : (lkDecodeModel.inv rt st roots ⋆ _) m)
  obtain ⟨mC1, mE1, hu1, hd1, ⟨regs1, live1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩ :=
    sep_iff.mp (by fperm hSem : (LkLiveHeapInvCore rt H1 ⋆ (lkEnvLiveMem H1 envPtr lkenv ⋆ P2)) m)
  have hSemAt : (LkLiveHeapInvCoreAt rt H1 live1 ⋆ (lkEnvLiveMem H1 envPtr lkenv ⋆ P2)) m :=
    sep_iff.mpr ⟨mC1, mE1, hu1, hd1, ⟨regs1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hSemAt
  obtain ⟨ROd, hmObjD⟩ : ∃ ROd, (Eq mObjD ⋆ ROd) m := ⟨_, by fperm hmSpD⟩
  obtain ⟨RO1, hmObj1⟩ : ∃ RO1, (Eq mObj1 ⋆ RO1) m := ⟨_, by fperm hmSp1⟩
  have hEnvDec : (envD.mem st envPtr ⋆ (lkDecodeModel.inv rt st roots ⋆ P1)) m := by fperm hDec
  have hEnvSem : (lkEnvLiveMem H1 envPtr lkenv ⋆ (LkLiveHeapInvCore rt H1 ⋆ P2)) m := by fperm hSem
  obtain ⟨mEL, mPL, huL, hdL, ⟨_, es, cap, len, tomb, ver, upGen, qi, tl, slots,
    _, _, hsl, hcne, hsnd, _, hmEL⟩, hPL⟩ := sep_iff.mp hEnvSem
  have hZAtR : (lkEnvStructMem envPtr es cap len tomb qi tl ⋆
      cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
      cell64 (envPtr + 56#64) upGen ⋆
      (if cap = 0#64 then emp else lkEnvEntriesMem es slots) ⋆ Eq mPL) m := by
    have t : ((lkEnvStructMem envPtr es cap len tomb qi tl ⋆
        cell64 (envPtr + 40#64) ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
        cell64 (envPtr + 56#64) upGen ⋆
        (if cap = 0#64 then emp else lkEnvEntriesMem es slots)) ⋆ Eq mPL) m :=
      sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, rfl⟩
    fperm t
  have hSlEq : slots = envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
    obtain ⟨mED, _, _, _, hmED, _⟩ := sep_iff.mp hEnvDec
    unfold LkDecodeEnvData.mem at hmED
    by_cases hesD : envD.es = 0#64
    · rw [ite_eq_left hesD] at hmED
      have hFmD : (lkEnvFullMem envPtr 0#64 envD.cap envD.len envD.tombs envD.qi envD.tl envD.ver
          0#64 envD.upGen ⋆ (lkDecodeModel.inv rt st roots ⋆ P1)) m := by
        obtain ⟨mE', mR', hu', hd', hmE', hR'⟩ := sep_iff.mp hEnvDec
        unfold LkDecodeEnvData.mem at hmE'; rw [ite_eq_left hesD] at hmE'
        exact sep_iff.mpr ⟨mE', mR', hu', hd', hmE'.2.2, hR'⟩
      have hEs0 : es = 0#64 := by
        unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
        have h1 := loadVal_cell64 (by fperm hFmD : (cell64 envPtr 0#64 ⋆ _) m)
        have h2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es ⋆ _) m)
        rw [h1] at h2; exact (Option.some.inj h2).symm
      have hCap0 : cap = 0#64 := Classical.byContradiction fun hne => hcne hne hEs0
      have hSl0 : slots = [] := List.eq_nil_of_length_eq_zero (by rw [hsl, hCap0]; rfl)
      rw [hmED.1, hSl0]; rfl
    · rw [ite_eq_right hesD] at hmED
      cases htok : envD.tokEs with
      | none => rw [htok] at hmED; exact False.elim hmED
      | some aSz =>
        rw [htok] at hmED
        have hFmD : (lkEnvFullMem envPtr envD.es envD.cap envD.len envD.tombs envD.qi envD.tl
            envD.ver 0#64 envD.upGen ⋆ lkEnvSlots envD.es envD.slots ⋆
            lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz ⋆
            (lkDecodeModel.inv rt st roots ⋆ P1)) m := by
          obtain ⟨mE', mR', hu', hd', hmE', hR'⟩ := sep_iff.mp hEnvDec
          unfold LkDecodeEnvData.mem at hmE'; rw [ite_eq_right hesD, htok] at hmE'
          have t := sep_iff.mpr ⟨mE', mR', hu', hd', hmE'.2.2, hR'⟩
          fperm t
        have hEsEq : envD.es = es := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
          have h1 := loadVal_cell64 (by fperm hFmD : (cell64 envPtr envD.es ⋆ _) m)
          have h2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        have hCapEq : envD.cap = cap := by
          unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
          have h1 := loadVal_cell64 (by fperm hFmD : (cell64 (envPtr + 8#64) envD.cap ⋆ _) m)
          have h2 := loadVal_cell64 (by fperm hZAtR : (cell64 (envPtr + 8#64) cap ⋆ _) m)
          rw [h1] at h2; exact Option.some.inj h2
        -- Cleanly split on `cap = 0#64` directly:
        by_cases hCapZ : cap = 0#64
        · have hS0 : slots = [] := List.eq_nil_of_length_eq_zero (by rw [hsl, hCapZ]; rfl)
          have hD0 : envD.slots = [] :=
            List.eq_nil_of_length_eq_zero (by rw [hmED.1, hCapEq, hCapZ]; rfl)
          rw [hS0, hD0]; rfl
        · rw [ite_eq_right hCapZ] at hZAtR
          have hLenEq : envD.slots.length = slots.length := by rw [hmED.1, hCapEq, hsl]
          rw [hEsEq] at hFmD
          exact sameMem_slots_det hLenEq (by fperm hFmD) (by fperm hZAtR)
  have hwf1 : LkHeapWf H1 := fun p o ho => ⟨(hwf1 p o ho).1, (hwf1 p o ho).2.1⟩
  refine ⟨fun nm ci ⟨s, hsMem, hst, hnm, hci, _⟩ => ?_,
    fun nm ci ⟨s, hsMem, hst, hnmD, hciD, hcn⟩ => ?_⟩
  · have hEntMem : (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal) ∈ slots := by
      rw [hSlEq]; exact List.mem_map_of_mem hsMem
    obtain ⟨nm0, ci0, hnm0, _, hci0, _, hfind⟩ := hsnd _ hEntMem hst
    have hnmEq := liveNameIn_func hwf1 hnm0 hnm
    have hciEq := liveCInfoIn_func hwf1 hci0 hci
    rw [← hnmEq, ← hciEq]; exact hfind
  · have hEntMem : (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal) ∈ slots := by
      rw [hSlEq]; exact List.mem_map_of_mem hsMem
    obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0, _⟩ := hsnd _ hEntMem hst
    have hnmEq := sameMem_name_det (core_decodeObjsRo_to_core hRoD) hRo1 hmObjD hmObj1 hnmD hnm0
    have hciEq := sameMem_cinfo_det (core_decodeObjsRo_to_core hRoD) hRo1 hmObjD hmObj1 hciD hci0
    subst hnmEq hciEq
    exact ⟨s, hsMem, hst, hnm0, hci0, hcn0⟩

/-- Transfers `LkDeclStd3GateOk st.1 envD d` directly to `LkDeclStd3GateOk H1 envD decl` on the
same memory `m` (and proves `d = decl` simultaneously!). -/
theorem lkDeclStd3GateOk_transfer_same_mem {rt envPtr declPtr : BitVec 64} {st : DecodeSt}
    {roots : Bag} {envD : LkDecodeEnvData} {H1 : LkHeapMap} {lkenv : LkEnv}
    {d decl : LkDecl} {P1 P2 : Mem 64 → Prop} {m : Mem 64}
    (hDec : (lkDecodeModel.inv rt st roots ⋆ envD.mem st envPtr ⋆ P1) m)
    (hSem : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envPtr lkenv ⋆ P2) m)
    (hD : LiveDeclIn st.1 declPtr d) (hDecl : LiveDeclIn H1 declPtr decl)
    (hGate : LkDeclStd3GateOk st.1 envD d) :
    d = decl ∧ LkDeclStd3GateOk H1 envD decl ∧ LkEnvDataReflectsLkEnv H1 envD lkenv := by
  obtain ⟨_, mObjD, hRoD, _, _, _, hmSpD, _⟩ :=
    lkDecodeInv_split_mObj (by fperm hDec : (lkDecodeModel.inv rt st roots ⋆ _) m)
  obtain ⟨mC1, mE1, hu1, hd1, ⟨regs1, live1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩ :=
    sep_iff.mp (by fperm hSem : (LkLiveHeapInvCore rt H1 ⋆ (lkEnvLiveMem H1 envPtr lkenv ⋆ P2)) m)
  have hSemAt : (LkLiveHeapInvCoreAt rt H1 live1 ⋆ (lkEnvLiveMem H1 envPtr lkenv ⋆ P2)) m :=
    sep_iff.mpr ⟨mC1, mE1, hu1, hd1, ⟨regs1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩
  obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hSemAt
  have hEqD : d = decl := sameMem_decl_det (core_decodeObjsRo_to_core hRoD) hRo1
    (by fperm hmSpD) (by fperm hmSp1) hD hDecl
  subst hEqD
  obtain ⟨hRef, hTrE⟩ := lkEnvData_sync_of_lkEnvLiveMem hDec hSem
  refine ⟨rfl, ?_, hRef⟩
  have trEq : LkEnvHasCanonEq st.1 envD → LkEnvHasCanonEq H1 envD :=
    fun ⟨⟨iv, h1, h2⟩, ⟨cv, h3, h4⟩⟩ =>
    ⟨⟨iv, hTrE _ _ h1, h2⟩, ⟨cv, hTrE _ _ h3, h4⟩⟩
  have trIff : LkEnvHasCanonIff st.1 envD → LkEnvHasCanonIff H1 envD :=
    fun ⟨⟨iv, h1, h2⟩, ⟨cv, h3, h4⟩⟩ => ⟨⟨iv, hTrE _ _ h1, h2⟩, ⟨cv, hTrE _ _ h3, h4⟩⟩
  have trNe : LkEnvHasCanonNonempty st.1 envD → LkEnvHasCanonNonempty H1 envD :=
    fun ⟨⟨iv, h1, h2⟩, ⟨cv, h3, h4⟩⟩ => ⟨⟨iv, hTrE _ _ h1, h2⟩, ⟨cv, hTrE _ _ h3, h4⟩⟩
  have trQt : ∀ q m', LkEnvHasCanonQuotTypes st.1 envD q m' → LkEnvHasCanonQuotTypes H1 envD q m' :=
    fun _ _ ⟨⟨iv, h1, h2⟩, ⟨cv, h3, h4⟩⟩ => ⟨⟨iv, hTrE _ _ h1, h2⟩, ⟨cv, hTrE _ _ h3, h4⟩⟩
  cases d with
  | quotDecl => exact trEq hGate
  | axDecl av =>
    refine ⟨hGate.1, ?_⟩
    rcases hGate.2 with ⟨hn, he, hi⟩ | ⟨hn, hne⟩ | ⟨hn, he, hq⟩
    · exact Or.inl ⟨hn, trEq he, trIff hi⟩
    · exact Or.inr (Or.inl ⟨hn, trNe hne⟩)
    · exact Or.inr (Or.inr ⟨hn, trEq he, trQt _ _ hq⟩)
  | defnDecl _ | thmDecl _ | inductDecl _ _ _ _ | opaqueDecl _ | mutualDefnDecl _ => exact hGate

/-! ## 3. Unconditional `hS3Sound` Discharges (`Non-Quot` Exact & `All-7/7` Real-Loop) -/

/-- **UNCONDITIONAL `hS3Sound` DISCHARGE FOR ALL 6 NON-`.quotDecl` KINDS
(`sfV2Leaf_hS3Sound_nonQuot_discharged`, `0` Extra Hyps!):**
directly discharges the EXACT `hS3Sound` signature of
`UnivV2CapstoneSoundStepTop.v2AdPost_std3_arenaSpecLiftNoWrap_dom_soundStepClosed` for every
`decl ≠ .quotDecl` (`axDecl`, `defnDecl`, `thmDecl`, `inductDecl`, `opaqueDecl`,
`mutualDefnDecl`) via `v2PreDeclHooks_conj` + `m2 = m1` + `lkDeclStd3GateOk_transfer_same_mem`! -/
theorem sfV2Leaf_hS3Sound_nonQuot_discharged (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H1 : LkHeapMap)
    (declPtr : BitVec 64) (decl : LkDecl) (Roots : BitVec 64 → Prop)
    (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32])
    (hNeQuot : decl ≠ .quotDecl)
    (_hGuard : LkDeclGuardOk 64 decl) (hDecl1 : LiveDeclIn H1 declPtr decl)
    (_hRoot1 : Roots declPtr)
    (hm1 : (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1)
    (hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1)
    (hPre1 : lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
      [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
      (fun (s3, ()) m2 =>
        Q1 (s3, ()) m2 ∧
        (s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
            LkDeclStd3GateOk H2 envD decl ∧
            LkEnvDataReflectsLkEnv H2 envD lkenv ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
      (fun _ _ _ _ => False) := by
  have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
  have hHasS3 := h5.2.1
  have hMonoDH := h5.2.2.2.2.2.1
  have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
  have hCall1 := hHasS3 (rt, 0#64, envPtr, declPtr, ()) m1 Q1 (fun _ _ _ _ => False) hPre1
  have hCall2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
      [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
      (fun (s3, ()) m2 =>
        s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
            LkDeclStd3GateOk H2 envD decl ∧
            LkEnvDataReflectsLkEnv H2 envD lkenv ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2)
      (fun _ _ _ _ => False) := by
    apply hHasS3
    dsimp only [Env.QuotProofs.lkCps, lkSfV2CheckStd3DeclSpec] at hPre1 ⊢
    by_cases hbad : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
    · rw [ite_eq_left hbad]; intro _ h0; exact absurd rfl h0
    · rw [ite_eq_right hbad] at hPre1 ⊢
      rcases hPre1 with ⟨st, roots, envD, d, R, hEnv, hD, hmDec, _⟩
      have hmSem : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envPtr lkenv ⋆
          (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1)) m1 := by
        dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm1; fperm hm1
      have hEqD : d = decl := by
        obtain ⟨_, mObjD, hRoD, _, _, _, hmSpD, _⟩ :=
          lkDecodeInv_split_mObj (by fperm hmDec : (lkDecodeModel.inv rt st _ ⋆ _) m1)
        obtain ⟨mC1, mE1, hu1, hd1, ⟨regs1, live1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩ :=
          sep_iff.mp (by fperm hmSem : (LkLiveHeapInvCore rt H1 ⋆ (lkEnvLiveMem H1 envPtr lkenv ⋆
            (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1))) m1)
        have hAt : (LkLiveHeapInvCoreAt rt H1 live1 ⋆
            (lkEnvLiveMem H1 envPtr lkenv ⋆
              (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1))) m1 :=
          sep_iff.mpr ⟨mC1, mE1, hu1, hd1, ⟨regs1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩
        obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hAt
        exact sameMem_decl_det (core_decodeObjsRo_to_core hRoD) hRo1
          (by fperm hmSpD) (by fperm hmSp1) hD hDecl1
      subst hEqD
      refine ⟨st, roots, envD, d, R, hEnv, hD, hmDec,
        fun rc st' ex m2 hrc hRoEq _ _ _ hGate _ hne2 hne0 => ?_⟩
      have hrc1 : rc = 1#32 := by
        rcases hrc with rfl | rfl | rfl
        · exact absurd rfl hne0
        · rfl
        · exact absurd rfl hne2
      obtain ⟨_, _, _, hmEq⟩ := hRoEq hNeQuot
      subst hmEq
      obtain ⟨_, hGateH1, hRefH1⟩ :=
        lkDeclStd3GateOk_transfer_same_mem hmDec hmSem hD hDecl1 (hGate hrc1).1
      exact ⟨H1, envD, F1, hGateH1, hRefH1, LkHeapLeOn.refl _ H1, hDecl1, hm1, hOwn1⟩
  exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hCall1 hCall2)

/-- **UNCONDITIONAL ALL-`7/7` `hS3Sound` DISCHARGE (INCLUDING `.quotDecl`!)
(`sfV2Leaf_hS3Sound_all7_discharged`, `0` Extra Hyps!):**
discharges `hS3Sound` for ALL 7 declaration kinds (including `.quotDecl`!) whenever
`sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame` is separated from
`lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr` (the exact real
driver-loop decomposition produced by `hStepPlainSafe`/`hStepMvSafe`), preserving
`SfLiveEnvCore`, `SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)]`, and `LkHeapLeOn`! -/
theorem sfV2Leaf_hS3Sound_all7_discharged (ro : RoState) (Ψ : CodeSpecEnv) {Γ0 : Env}
    (hxb : EnvXFree Γ0)
    (hL1 : Env.le (sfCanonΓL1 lkSfRtLiveMod RoState.empty) Γ0)
    (hShortNm : Γ0.Has "lk_v2_ind_mk_short_name" lkV2IndMkShortNameEqSpec)
    (hGd : Γ0.Has "lk_sf_v2_decl_depth_no_mdata" lkSfV2DeclDepthNoMDataSpec)
    (hΨM : v2ObsCodeSpecMono Ψ) (hΨA : v2ObsCodeSpecAll Ψ)
    (hM0 : v2ObsEnvPostMono Γ0) (hA0 : v2ObsEnvAll Γ0)
    (rt envPtr stRaw : BitVec 64) (lkenv : LkEnv) (H1 : LkHeapMap)
    (declPtr : BitVec 64) (decl : LkDecl) (Roots : BitVec 64 → Prop)
    (RoFrame F1 : Mem 64 → Prop) (m1 : Mem 64) (Q1 : Post [i32])
    (hGuard : LkDeclGuardOk 64 decl) (hDecl1 : LiveDeclIn H1 declPtr decl) (hRoot1 : Roots declPtr)
    (hm1 : (SfLiveEnvCore (lkConcreteHeapDen rt) H1 envPtr lkenv ⋆
      sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1) m1)
    (hOwn1 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m1)
    (hQuotSep : decl = .quotDecl →
      ∃ (st : DecodeSt) (roots : Bag) (envD : LkDecodeEnvData) (Frest : Mem 64 → Prop),
        sfSafeEnvInv st envPtr envD ∧
        (∀ q, Roots q → 0 < bagAdd envD.bag roots q) ∧
        lkDecodeModel.rawLive st stRaw 216 (allocCap 216) ∧
        LkHeapLeOn (HeapReach H1 Roots) H1 st.1 ∧
        (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆ envD.mem st envPtr ⋆
          sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest) m1)
    (hPre1 : lkCps lkSfV2CheckStd3DeclSpec (rt, 0#64, envPtr, declPtr, ()) Q1 m1) :
    foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
      [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
      (fun (s3, ()) m2 =>
        Q1 (s3, ()) m2 ∧
        (s3 ≠ 2#32 → s3 ≠ 0#32 →
          ∃ (H2 : LkHeapMap) (envD : LkDecodeEnvData) (F2 : Mem 64 → Prop),
            LkDeclStd3GateOk H2 envD decl ∧
            LkEnvDataReflectsLkEnv H2 envD lkenv ∧
            LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
            LiveDeclIn H2 declPtr decl ∧
            (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
              sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
            SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2))
      (fun _ _ _ _ => False) := by
  by_cases hq : decl = .quotDecl
  · subst hq
    have h5 := sfV2Capstone_preDeclHooks_has_all5 ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
    have hHasS3 := h5.2.1
    have hMonoDH := h5.2.2.2.2.2.1
    have hConjDH : v2ObsEnvConj (foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks) := h5.2.2.2.2.2.2
    have hCall1 := hHasS3 (rt, 0#64, envPtr, declPtr, ()) m1 Q1 (fun _ _ _ _ => False) hPre1
    obtain ⟨st, roots, envD, Frest, hEnv, hRootsIn, hStRaw, hLeH1St, hmDec1⟩ := hQuotSep rfl
    have hmSem1 : (LkLiveHeapInvCore rt H1 ⋆ lkEnvLiveMem H1 envPtr lkenv ⋆
        (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1)) m1 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm1; fperm hm1
    have hRef1 : LkEnvDataReflectsLkEnv st.1 envD lkenv := by
      obtain ⟨hRefH1, hTrE⟩ := lkEnvData_sync_of_lkEnvLiveMem (by fperm hmDec1) hmSem1
      exact fun nm ci hE => hRefH1 nm ci (hTrE nm ci hE)
    have hEnvLk1 : (lkEnvLiveMem H1 envPtr lkenv ⋆ (LkLiveHeapInvCore rt H1 ⋆
        sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1)) m1 := by
      dsimp only [SfLiveEnvCore, lkConcreteHeapDen] at hm1; fperm hm1
    have hDeclSt : LiveDeclIn st.1 declPtr .quotDecl := hDecl1
    have hCall2 : foldFnEnv ro Ψ Γ0 lkSfV2AdPostPreDeclHooks "lk_sf_v2_check_std3_decl"
        [i64, i64, i64, i64] [i32] (rt, 0#64, envPtr, declPtr, ()) m1
        (fun (s3, ()) m2 =>
          s3 ≠ 2#32 → s3 ≠ 0#32 →
            ∃ (H2 : LkHeapMap) (envD2 : LkDecodeEnvData) (F2 : Mem 64 → Prop),
              LkDeclStd3GateOk H2 envD2 .quotDecl ∧
              LkEnvDataReflectsLkEnv H2 envD2 lkenv ∧
              LkHeapLeOn (HeapReach H1 Roots) H1 H2 ∧
              LiveDeclIn H2 declPtr .quotDecl ∧
              (SfLiveEnvCore (lkConcreteHeapDen rt) H2 envPtr lkenv ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F2) m2 ∧
              SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2)
        (fun _ _ _ _ => False) := by
      apply hHasS3
      dsimp only [lkSfV2CheckStd3DeclSpec]
      by_cases hbad : rt = 0#64 ∨ envPtr = 0#64 ∨ declPtr = 0#64
      · rw [ite_eq_left hbad]; intro _ h0; exact absurd rfl h0
      · rw [ite_eq_right hbad]
        refine ⟨st, roots, envD, .quotDecl,
          sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest,
          hEnv, hDeclSt, by fperm hmDec1,
          fun rc st' ex m2 hrc _ hpr hle hEnv' hGate hm2 hne2 hne0 => ?_⟩
        have hrc1 : rc = 1#32 := by
          rcases hrc with rfl | rfl | rfl
          · exact absurd rfl hne0
          · rfl
          · exact absurd rfl hne2
        have hReachSub : ∀ {H : LkHeapMap} {S1 S2 : BitVec 64 → Prop},
            (∀ q, S1 q → S2 q) → ∀ p, HeapReach H S1 p → HeapReach H S2 p := by
          intro H S1 S2 hsub p hr; induction hr with
          | root h => exact .root (hsub _ h)
          | step _ he ih => exact .step ih he
        have hLeFull : LkHeapLeOn (HeapReach H1 Roots) H1 st'.1 :=
          LkHeapLeOn.trans hLeH1St (fun p o hp ho =>
            hle p o (hReachSub (fun q hq => hRootsIn q hq) p
              (lkHeapLeOn_reach_mono hLeH1St hp)) ho)
        -- Extract `LkLiveHeapInvCore rt st'.1` and `SfScratchOwned` from `lkDecodeModel.inv`:
        obtain ⟨mInv2, mR2, hu2, hd2, hInv2, hR2⟩ := sep_iff.mp (by fperm hm2 :
          (lkDecodeModel.inv rt st' (bagAdd ex (bagAdd envD.bag roots)) ⋆
            (envD.mem st' envPtr ⋆
              (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest))) m2)
        obtain ⟨Fds2, hCore2⟩ := lkDecodeInv_to_liveHeapInvCore hInv2
        have hOwn2 : SfScratchOwned (sfScratchOwn rt) [(216#64, stRaw)] m2 := by
          intro bp hbp; rcases List.mem_singleton.mp hbp with rfl
          rcases hInv2 with ⟨w2, _, _, _, hwmem2⟩
          have hRaw2 : lkDecodeModel.rawLive st' stRaw 216 (allocCap 216) :=
            hpr.2 stRaw 216 (allocCap 216) hStRaw
          have hLive2 : w2.live stRaw = some (allocCap 216) := w2.rawInLive stRaw _ hRaw2.1
          dsimp only [LkDecodeZoneData.mem] at hwmem2
          have hmMh2 : (MultiHeapInv rt w2.regs w2.live ⋆
              ((lkRtMetaMem rt w2.rm ⋆ lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes ⋆
                lkHeapObjsMem st'.1 w2.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mR2)) m2 := by
            have t : ((MultiHeapInv rt w2.regs w2.live ⋆ lkRtMetaMem rt w2.rm ⋆
                lkDelStackMem w2.rm [] w2.dsRest w2.dsCapBytes ⋆
                lkHeapObjsMem st'.1 w2.addrs ⋆ lkHeapObjsMem LkHeapMap.empty []) ⋆ Eq mR2) m2 :=
              sep_iff.mpr ⟨mInv2, mR2, hu2, hd2, hwmem2, rfl⟩
            fperm t
          exact ⟨w2.regs, w2.live, _, hmMh2, hLive2⟩
        -- Build `LkEnvDataReflectsLkEnv st'.1 envD lkenv` and `lkEnvLiveMem st'.1 envPtr lkenv`:
        have hRef2 : LkEnvDataReflectsLkEnv st'.1 envD lkenv := by
          intro nm ci hE
          have hwf2 : LkHeapWf st'.1 := fun p o ho =>
            let ⟨w, _, _, _, _⟩ := hInv2
            ⟨(w.objWf p o (Or.inl ho)).1, (w.objWf p o (Or.inl ho)).2.1⟩
          have hE1 : LkEnvHasEntry st.1 envD nm ci := by
            rcases hE with ⟨s, hs, hu, hnm2, hci2, hcn⟩
            have hes : envD.es ≠ 0#64 := fun h0 => by
              rw [(hEnv.2.1 h0).2.2.2.1] at hs; cases hs
            obtain ⟨nm0, ci0, hnm0, _, hci0, hcn0⟩ :=
              (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hs hu
            have hBagPos :
                0 < bagAdd envD.bag roots s.name ∧ 0 < bagAdd envD.bag roots s.cinfo := by
              have hB : 0 < envD.bag s.name ∧ 0 < envD.bag s.cinfo := by
                have aux : ∀ (ss : List LkEnvSlot), s ∈ ss → (s.state &&& 3#64) = 1#64 →
                    0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
                  intro ss; induction ss with
                  | nil => intro h; cases h
                  | cons a rest ih =>
                    intro hm' hu'; unfold bagOfEnvSlots
                    rcases List.mem_cons.mp hm' with rfl | htl
                    · simp only [hu', ↓reduceIte, bagAdd, bagSingle]; omega
                    · obtain ⟨h1, h2⟩ := ih htl hu'; split
                      · dsimp only [bagAdd]; omega
                      · exact ⟨h1, h2⟩
                exact aux envD.slots hs hu
              exact ⟨by dsimp only [bagAdd]; omega, by dsimp only [bagAdd]; omega⟩
            have hnm0Ne : s.name ≠ 0#64 := by
              cases nm0 with
              | anonymous => rw [LiveNameIn, LkName.Realizes] at hnm0; rw [hnm0]; decide
              | str _ _ | num _ _ => rcases hnm0 with ⟨_, _, hC, _⟩; exact hC.1
            have hci0Ne : s.cinfo ≠ 0#64 := by
              cases ci0 <;> (rcases hci0 with ⟨_, hC, _⟩; exact hC.1)
            have hnm0' := (hpr.1 s.name (.name nm0) hBagPos.1 ⟨hnm0Ne, hnm0⟩).2
            have hci0' := (hpr.1 s.cinfo (.cinfo ci0) hBagPos.2 ⟨hci0Ne, hci0⟩).2
            have heqN := liveNameIn_func hwf2 hnm0' hnm2
            have heqC := liveCInfoIn_func hwf2 hci0' hci2
            subst heqN heqC; exact ⟨s, hs, hu, hnm0, hci0, hcn0⟩
          exact hRef1 nm ci hE1
        have hEnvMem2 : ∀ mE, envD.mem st' envPtr mE →
            ∃ Fsl, (lkEnvLiveMem st'.1 envPtr lkenv ⋆ Fsl) mE := by
          intro mE hmE
          -- Use `hEnv'` + `hRef2` + `hm1` header fields (`qi`, `tl`):
          have hHdrEq : ((envD.qi &&& 1#32 != 0#32) = lkenv.quotInit) ∧
              (envD.tl.toNat = lkenv.trustLevel) := by
            obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ := sep_iff.mp (by fperm hmDec1 :
              (envD.mem st envPtr ⋆ (lkDecodeModel.inv rt st (bagAdd envD.bag roots) ⋆
                sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest)) m1)
            unfold LkDecodeEnvData.mem at hED
            have hFull1 : ∃ R1', (lkEnvFullMem envPtr envD.es envD.cap envD.len envD.tombs envD.qi
                envD.tl envD.ver 0#64 envD.upGen ⋆ R1') m1 := by
              by_cases hes : envD.es = 0#64
              · rw [ite_eq_left hes] at hED; rw [hes]
                exact ⟨_, sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩⟩
              · rw [ite_eq_right hes] at hED
                cases htk : envD.tokEs with
                | none => rw [htk] at hED; exact False.elim hED
                | some a =>
                  rw [htk] at hED
                  have t := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
                  exact ⟨_, by fperm t⟩
            obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl',
              slots', hqi', htl', _, _, _, _, hmEL⟩, hPL⟩ := sep_iff.mp hEnvLk1
            have hFull2 : ∃ R2', (lkEnvStructMem envPtr es' cap' len' tomb' qi' tl' ⋆ R2') m1 :=
              ⟨_, by
                have t := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, hPL⟩
                exact (by fperm t : (lkEnvStructMem envPtr es' cap' len' tomb' qi' tl' ⋆
                  (cell64 (envPtr + 40#64) ver' ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
                    cell64 (envPtr + 56#64) upGen' ⋆
                    (if cap' = 0#64 then emp else lkEnvEntriesMem es' slots') ⋆
                    LkLiveHeapInvCore rt H1 ⋆ sfTcStateInitMem stRaw rt 0#64 envPtr ⋆
                    RoFrame ⋆ F1)) m1)⟩
            obtain ⟨R1', hF1'⟩ := hFull1
            obtain ⟨R2', hF2'⟩ := hFull2
            have hqiEq : envD.qi = qi' := by
              unfold lkEnvFullMem lkEnvStructMem at hF1'; unfold lkEnvStructMem at hF2'
              have e1 := loadVal_cell (t := i32) (by decide) (by fperm hF1' :
                (cell (t := i32) (envPtr + 32#64) envD.qi ⋆
                  (cell64 envPtr envD.es ⋆ cell64 (envPtr + 8#64) envD.cap ⋆
                    cell64 (envPtr + 16#64) envD.len ⋆ cell64 (envPtr + 24#64) envD.tombs ⋆
                    cell (t := i32) (envPtr + 36#64) envD.tl ⋆
                    cell64 (envPtr + 40#64) envD.ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
                    cell64 (envPtr + 56#64) envD.upGen ⋆ R1')) m1)
              have e2 := loadVal_cell (t := i32) (by decide) (by fperm hF2' :
                (cell (t := i32) (envPtr + 32#64) qi' ⋆
                  (cell64 envPtr es' ⋆ cell64 (envPtr + 8#64) cap' ⋆
                    cell64 (envPtr + 16#64) len' ⋆ cell64 (envPtr + 24#64) tomb' ⋆
                    cell (t := i32) (envPtr + 36#64) tl' ⋆ R2')) m1)
              rw [e1] at e2; exact Option.some.inj e2
            have htlEq : envD.tl = tl' := by
              unfold lkEnvFullMem lkEnvStructMem at hF1'; unfold lkEnvStructMem at hF2'
              have e1 := loadVal_cell (t := i32) (by decide) (by fperm hF1' :
                (cell (t := i32) (envPtr + 36#64) envD.tl ⋆
                  (cell64 envPtr envD.es ⋆ cell64 (envPtr + 8#64) envD.cap ⋆
                    cell64 (envPtr + 16#64) envD.len ⋆ cell64 (envPtr + 24#64) envD.tombs ⋆
                    cell (t := i32) (envPtr + 32#64) envD.qi ⋆
                    cell64 (envPtr + 40#64) envD.ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
                    cell64 (envPtr + 56#64) envD.upGen ⋆ R1')) m1)
              have e2 := loadVal_cell (t := i32) (by decide) (by fperm hF2' :
                (cell (t := i32) (envPtr + 36#64) tl' ⋆
                  (cell64 envPtr es' ⋆ cell64 (envPtr + 8#64) cap' ⋆
                    cell64 (envPtr + 16#64) len' ⋆ cell64 (envPtr + 24#64) tomb' ⋆
                    cell (t := i32) (envPtr + 32#64) qi' ⋆ R2')) m1)
              rw [e1] at e2; exact Option.some.inj e2
            exact ⟨by rw [hqiEq]; exact hqi', by rw [htlEq]; exact htl'⟩
          -- Build `lkEnvLiveMem st'.1 envPtr lkenv`:
          have hEnvNe : envPtr ≠ 0#64 := fun h0 => hbad (Or.inr (Or.inl h0))
          have hSlToEnt : ∀ base (ss : List LkEnvSlot),
              lkEnvSlots base ss =
                lkEnvEntriesMem base (ss.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩) := by
            intro base ss; induction ss generalizing base with
            | nil => rfl
            | cons a as ih => simp only [lkEnvSlots, lkEnvEntriesMem, List.map_cons, ih]; rfl
          have hCmp2 : ∀ nm ci, lkenv.find? nm = some ci →
              ∃ ent ∈ envD.slots.map (fun s : LkEnvSlot =>
                  (⟨s.name, s.hash, s.cinfo, s.state⟩ : LkEnvEntryVal)),
                (ent.state &&& 3#64) = 1#64 ∧ LiveNameIn st'.1 ent.name nm ∧
                ent.hash = nm.hash ∧ LiveCInfoIn st'.1 ent.cinfo ci := by
            intro nm ci hfind
            -- In `m1`, `lkEnvLiveMem H1 envPtr lkenv` gives an occupied slot in `envD.slots`,
            -- and `hpr` preserves `s.name` / `s.cinfo` into `st'.1`!
            obtain ⟨_, mObjD1, hRoD1, _, _, _, hmSpD1, _⟩ :=
              lkDecodeInv_split_mObj (by fperm hmDec1 : (lkDecodeModel.inv rt st _ ⋆ _) m1)
            obtain ⟨mC1, mE1, hu1, hd1,
                ⟨regs1, live1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩ :=
              sep_iff.mp (by fperm hmSem1 :
                (LkLiveHeapInvCore rt H1 ⋆ (lkEnvLiveMem H1 envPtr lkenv ⋆
                (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1))) m1)
            have hAt1 : (LkLiveHeapInvCoreAt rt H1 live1 ⋆
                (lkEnvLiveMem H1 envPtr lkenv ⋆
                  (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ F1))) m1 :=
              sep_iff.mpr ⟨mC1, mE1, hu1, hd1, ⟨regs1, rm1, addrs1, hnd1, hdom1, hwf1, hmC1⟩, hE1⟩
            obtain ⟨_, _, mObj1, hRo1, hmSp1, _⟩ := lkLiveHeapInvCoreAt_split_mObj hAt1
            obtain ⟨mEL, mPL, huL, hdL, ⟨_, es', cap', len', tomb', ver', upGen', qi', tl',
              slots', _, _, hsl', hcne', hsnd', hcmp', hmEL⟩, hPL⟩ := sep_iff.mp hEnvLk1
            have hSlEq' : slots' = envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩ := by
              obtain ⟨mED, mRD, huD, hdD, hED, hRD⟩ :=
                sep_iff.mp (by fperm hmDec1 : (envD.mem st envPtr ⋆ _) m1)
              have hZAtR := sep_iff.mpr ⟨mEL, mPL, huL, hdL, hmEL, hPL⟩
              unfold LkDecodeEnvData.mem at hED
              by_cases hes : envD.es = 0#64
              · rw [ite_eq_left hes] at hED
                have hFmD := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
                have hEs0 : es' = 0#64 := by
                  unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
                  have e1 := loadVal_cell64 (by fperm hFmD : (cell64 envPtr 0#64 ⋆ _) m1)
                  have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es' ⋆ _) m1)
                  rw [e1] at e2; exact (Option.some.inj e2).symm
                have hCap0 : cap' = 0#64 := Classical.byContradiction fun hne => hcne' hne hEs0
                rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hCap0]; rfl),
                  hED.1]; rfl
              · rw [ite_eq_right hes] at hED
                cases htk : envD.tokEs with
                | none => rw [htk] at hED; exact False.elim hED
                | some aSz =>
                  rw [htk] at hED
                  have hFmD := sep_iff.mpr ⟨mED, mRD, huD, hdD, hED.2.2, hRD⟩
                  have hEsEq : envD.es = es' := by
                    unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
                    have e1 := loadVal_cell64 (by fperm hFmD : (cell64 envPtr envD.es ⋆ _) m1)
                    have e2 := loadVal_cell64 (by fperm hZAtR : (cell64 envPtr es' ⋆ _) m1)
                    rw [e1] at e2; exact Option.some.inj e2
                  have hCapEq : envD.cap = cap' := by
                    unfold lkEnvFullMem lkEnvStructMem at hFmD; unfold lkEnvStructMem at hZAtR
                    have e1 := loadVal_cell64
                      (by fperm hFmD : (cell64 (envPtr + 8#64) envD.cap ⋆ _) m1)
                    have e2 := loadVal_cell64
                      (by fperm hZAtR : (cell64 (envPtr + 8#64) cap' ⋆ _) m1)
                    rw [e1] at e2; exact Option.some.inj e2
                  by_cases hCapZ : cap' = 0#64
                  · rw [List.eq_nil_of_length_eq_zero (l := slots') (by rw [hsl', hCapZ]; rfl),
                      List.eq_nil_of_length_eq_zero (l := envD.slots)
                        (by rw [hED.1, hCapEq, hCapZ]; rfl)]; rfl
                  · rw [ite_eq_right hCapZ] at hZAtR
                    rw [hEsEq] at hFmD
                    exact sameMem_slots_det (by rw [hED.1, hCapEq, hsl'])
                      (by fperm hFmD) (by fperm hZAtR)
            obtain ⟨ent, hentMem, hstE, hnmE, hhashE, hciE⟩ := hcmp' nm ci hfind
            rw [hSlEq'] at hentMem
            obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hentMem
            have hes : envD.es ≠ 0#64 := fun h0 => by
              rw [(hEnv.2.1 h0).2.2.2.1] at hsMem; cases hsMem
            obtain ⟨nm0, ci0, hnm0, hhash0, hci0, _⟩ :=
              (hEnv.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hsMem hstE
            have hnmEq := sameMem_name_det (core_decodeObjsRo_to_core hRoD1) hRo1
              (by fperm hmSpD1) (by fperm hmSp1) hnm0 hnmE
            have hciEq := sameMem_cinfo_det (core_decodeObjsRo_to_core hRoD1) hRo1
              (by fperm hmSpD1) (by fperm hmSp1) hci0 hciE
            subst hnmEq hciEq
            have hBagPos :
                0 < bagAdd envD.bag roots s.name ∧ 0 < bagAdd envD.bag roots s.cinfo := by
              have aux : ∀ (ss : List LkEnvSlot), s ∈ ss → (s.state &&& 3#64) = 1#64 →
                  0 < bagOfEnvSlots ss s.name ∧ 0 < bagOfEnvSlots ss s.cinfo := by
                intro ss; induction ss with
                | nil => intro h; cases h
                | cons a rest ih =>
                  intro hm' hu'; unfold bagOfEnvSlots
                  rcases List.mem_cons.mp hm' with rfl | htl
                  · simp only [hu', ↓reduceIte, bagAdd, bagSingle]; omega
                  · obtain ⟨h1, h2⟩ := ih htl hu'; split
                    · dsimp only [bagAdd]; omega
                    · exact ⟨h1, h2⟩
              have hB : 0 < envD.bag s.name ∧ 0 < envD.bag s.cinfo := aux envD.slots hsMem hstE
              exact ⟨by dsimp only [bagAdd]; omega, by dsimp only [bagAdd]; omega⟩
            have hnm0Ne : s.name ≠ 0#64 := by
              cases nm0 with
              | anonymous => rw [LiveNameIn, LkName.Realizes] at hnm0; rw [hnm0]; decide
              | str _ _ | num _ _ => rcases hnm0 with ⟨_, _, hC, _⟩; exact hC.1
            have hci0Ne : s.cinfo ≠ 0#64 := by
              cases ci0 <;> (rcases hci0 with ⟨_, hC, _⟩; exact hC.1)
            exact ⟨⟨s.name, s.hash, s.cinfo, s.state⟩, List.mem_map_of_mem hsMem, hstE,
              (hpr.1 s.name (.name nm0) hBagPos.1 ⟨hnm0Ne, hnm0⟩).2, hhash0,
              (hpr.1 s.cinfo (.cinfo ci0) hBagPos.2 ⟨hci0Ne, hci0⟩).2⟩
          unfold LkDecodeEnvData.mem at hmE
          by_cases hes : envD.es = 0#64
          · rw [ite_eq_left hes] at hmE
            have hCap0 : envD.cap = 0#64 := (hEnv'.2.1 hes).1
            refine ⟨emp, ?_⟩; rw [sep_emp]
            refine ⟨hEnvNe, envD.es, envD.cap, envD.len, envD.tombs, envD.ver, envD.upGen,
              envD.qi, envD.tl, [], hHdrEq.1, hHdrEq.2,
              by simp [hCap0], fun hc => absurd hCap0 hc, (fun _ h _ => by cases h),
              (by simpa [hmE.1] using hCmp2), ?_⟩
            rw [ite_eq_left hCap0, hes]
            unfold lkEnvFullMem at hmE; fperm hmE.2.2
          · rw [ite_eq_right hes] at hmE
            cases htk : envD.tokEs with
            | none => rw [htk] at hmE; exact False.elim hmE
            | some aSz =>
              rw [htk] at hmE
              have hCapNe : envD.cap ≠ 0#64 := fun h0 => by
                have := (hEnv'.2.2 hes).1; rw [h0] at this; exact Nat.lt_irrefl 0 this
              refine ⟨lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz, ?_⟩
              have hMemE' : ((lkEnvStructMem envPtr envD.es envD.cap envD.len envD.tombs envD.qi
                  envD.tl ⋆ cell64 (envPtr + 40#64) envD.ver ⋆ cell64 (envPtr + 48#64) 0#64 ⋆
                  cell64 (envPtr + 56#64) envD.upGen ⋆
                  (if envD.cap = 0#64 then emp
                   else lkEnvEntriesMem envD.es
                     (envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩))) ⋆
                  lkDecodeModel.rawSlack envD.es (envD.cap.toNat * 32) aSz) mE := by
                rw [ite_eq_right hCapNe, ← hSlToEnt]; unfold lkEnvFullMem at hmE; fperm hmE.2.2
              refine sep_mono (fun _ hx => ⟨hEnvNe, envD.es, envD.cap, envD.len, envD.tombs,
                envD.ver, envD.upGen, envD.qi, envD.tl,
                envD.slots.map fun s => ⟨s.name, s.hash, s.cinfo, s.state⟩,
                hHdrEq.1, hHdrEq.2,
                by simp [hmE.1], fun _ => hes, fun ent hent hstE => ?_, hCmp2, hx⟩) hMemE'
              obtain ⟨s, hsMem, rfl⟩ := List.mem_map.mp hent
              obtain ⟨nm0, ci0, hnm0, hhash0, hci0, hcn0⟩ :=
                (hEnv'.2.2 hes).2.2.2.2.2.2.2.2.2.2.1 s hsMem hstE
              exact ⟨nm0, ci0, hnm0, hhash0, hci0, hcn0,
                hRef2 nm0 ci0 ⟨s, hsMem, hstE, hnm0, hci0, hcn0⟩⟩
        obtain ⟨mE2, mRest2, huE2, hdE2, hmE2, hmRest2⟩ := sep_iff.mp hR2
        obtain ⟨Fsl2, hEnv2⟩ := hEnvMem2 mE2 hmE2
        have hAll2 : (SfLiveEnvCore (lkConcreteHeapDen rt) st'.1 envPtr lkenv ⋆
            sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ (Fds2 ⋆ Fsl2 ⋆ Frest)) m2 := by
          have t : ((LkLiveHeapInvCore rt st'.1 ⋆ Fds2) ⋆
              ((lkEnvLiveMem st'.1 envPtr lkenv ⋆ Fsl2) ⋆
               (sfTcStateInitMem stRaw rt 0#64 envPtr ⋆ RoFrame ⋆ Frest))) m2 :=
            sep_iff.mpr ⟨mInv2, mR2, hu2, hd2, hCore2,
              sep_iff.mpr ⟨mE2, mRest2, huE2, hdE2, hEnv2, hmRest2⟩⟩
          dsimp only [SfLiveEnvCore, lkConcreteHeapDen]; fperm t
        exact ⟨st'.1, envD, Fds2 ⋆ Fsl2 ⋆ Frest, (hGate hrc1).2, hRef2, hLeFull, hDecl1, hAll2,
          hOwn2⟩
    exact hMonoDH _ _ _ _ _ _ _ _ (fun _ _ h => h) (hConjDH hCall1 hCall2)
  · exact sfV2Leaf_hS3Sound_nonQuot_discharged ro Ψ hxb hL1 hShortNm hGd hΨM hΨA hM0 hA0
      rt envPtr stRaw lkenv H1 declPtr decl Roots RoFrame F1 m1 Q1 hq hGuard hDecl1 hRoot1
      hm1 hOwn1 hPre1

end


#assert_std3 LkCoreObjsRo
#assert_std3 LkLiveHeapInvCoreAt
#assert_std3 lkLiveHeapInvCore_iff_at
#assert_std3 lkLiveHeapInvCoreAt_split_mObj
#assert_std3 lkLiveHeapInvCoreAt_preserves_scratch
#assert_std3 core_obj_sep
#assert_std3 core_ctor_tag
#assert_std3 core_ctor_get
#assert_std3 core_ctor_get0
#assert_std3 core_ctor_get1
#assert_std3 core_ctor_get2
#assert_std3 core_ctor_get3
#assert_std3 core_fieldGet_k
#assert_std3 core_fieldGet0
#assert_std3 core_fieldGet1
#assert_std3 core_fieldGet2
#assert_std3 core_liveExpr_tag_spec
#assert_std3 core_isScalar_of_liveCtor
#assert_std3 sameMem_ctor_eq
#assert_std3 sameMem_nat_det
#assert_std3 sameMem_name_det
#assert_std3 sameMem_list_det
#assert_std3 sameMem_expr_det
#assert_std3 sameMem_str_det
#assert_std3 sameMem_level_det
#assert_std3 sameMem_lit_det
#assert_std3 sameMem_expr_tag_eq
#assert_std3 sameMem_cval_det
#assert_std3 lkEnvData_sync_of_lkEnvLiveMem
#assert_std3 lkDeclStd3GateOk_transfer_same_mem
#assert_std3 sfV2Leaf_hS3Sound_nonQuot_discharged
#assert_std3 sfV2Leaf_hS3Sound_all7_discharged

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2SoundStepLeafCloseDet
