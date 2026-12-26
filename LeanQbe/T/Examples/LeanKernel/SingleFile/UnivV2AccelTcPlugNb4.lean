/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugOps
public import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVRootedCbSafeGate4
import LeanQbe.T.Examples.LeanKernel.SingleFile.FullWpBadHdr
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeRo
import LeanQbe.T.Examples.LeanKernel.SingleFile.UnivModeVTotalSafeGates
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Native.NatBytes
import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
meta import Lean
meta import LeanQbe.T.Native.Std3Guard

/-!
# Wave-E6 MR 128 NativeBin Recognizer & Runners (`SingleFile/UnivV2AccelTcPlugNb4`)

100% architecture-free (`0` ISA imports `#eval` guard, `set_option framecalc.check true`,
`set_option autoImplicit false`, `XPost := False`, `<= std3`, `100%` direct `#assert_std3`,
`0` `sorry`, `0` custom axioms, `0` `unsafe`, `0` `maxHeartbeats`, **ZERO** new
`structure`/`inductive`/`class`/`abbrev .*Hyp` declarations!) MR 128 NativeBin helpers:

1. `plug_nbExecRaw_mr128`: shared `bvSolveVerifiedBin` raw-buffer executor (`H' = H`!).
2. `plug_nb4RunBin_mr128` & `plug_nb5RunBin_mr128`: MR 128 `LkAlgHeapInvLe` runners for 4-arg and
   5-arg NativeBin!
3. `plug_nb4Recognize_noDepth`: depth-free MR 128 `lkSfNbRecognizeTriggerSpec` over
   `LkTwoZoneExtInv` with safe-miss MPZ guards!
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb4

open _root_.Std _root_.Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Rep LeanQbe.T.Native LeanQbe.T.Native.NatBytes
open LeanQbe.T.Std.Alloc.Spec LeanQbe.T.Std.Alloc.Growable.Spec.MultiHeap
open Runtime.LeanObj Runtime.Spec Runtime.ProofsLeanObj Runtime.ProofsTwoZoneExt
open Core.Spec Core.Expr Core.ProofsTwoZone
open Env.Spec (lkDataIsGround)
open TypeChecker.Spec TypeChecker.Proofs
open TypeChecker.EngineWpState (SpecMono lkCps lkCps_mono)
open FullWpBadHdr (sf_region_split sf_region_merge)
open Accel.Hook.Spec
open Kernel KernelV2 SimpleInductV2 Wp Wp2 NativeBinCb NativeBinWpCore NativeBinWp NativeBinMulti
open KissatWitness
open UnivHeapDen hiding LkHeapDen
open UnivDecodeSpec UnivDecodeHelpersWp UnivDecodeBridgeWpBase UnivDecodeBridgeWpOps
open UnivDeclStepTotalSafeBase
  hiding sfSafeEnvInv sfSafeEnvInv_empty sfSafeExprMapInv sfSafeExprMapInv_empty
    sfSafeExprMapInv_preserve sfSafeExprPsetInv sfSafeExprPsetInv_empty
    sfSafeExprPsetInv_preserve
open UnivModeVTotalSafeRo
open UnivModeVTotalSafeGates
  (lkSfNbStrEqSliceRealSpec lkSfNbRoNameEqDottedRealSpec lkSfNbTableFindRealSpec
   lkDataIsGround_lit lkDataIsGround_app)
open UnivModeVRootedCbSafeGate4
  (SfNativeBinTableMem SfNativeBinTrigsMem sfNativeBinTrigsMem_split rb_sep_to_roLoadMem)
open UnivTcCicEnvWpZoneEx (lkDecExtCoreSpec)
open UnivTcCicEnvWpCtors (lkLitMkExtSpec lkExprMkLitExtSpec lkExprMkAppExtSpec)
open UnivTcWhnfDeepWpBase
  (rcAdd1 rcSupp rcSupp_sub_add1 rcAdd1_self_pos LkRcInv heapReach_mono_root)
open UnivTcDefEqDeltaWpBase (LkHeapNoDanglingH LkLiveObjAtH)
open UnivAlgNatRecWpBase (LkAlgHeapInvLe)
open UnivMpzBoundLeBase UnivMpzBoundLeCoreOps UnivMpzBoundLePin
open UnivV2AccelTcSafeNb5Wp2 (lkSfV2Nb5RunBinSpec)
open UnivV2AccelTcPlugNb5Rec UnivV2AccelTcPlugNb5Gates
open UnivV2AccelTcPlugRo UnivV2AccelTcPlugBridge UnivV2AccelTcPlugGate UnivV2AccelTcPlugOps
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.UnivV2AccelTcPlugNb4 leaked arch imports: {arch.toList}"


/-! ## 1. Pure Helpers -/

private theorem pn_cell64_det {p v1 v2 : BitVec 64} {m : Mem 64}
    (h1 : RoCell64 m p v1) (h2 : RoCell64 m p v2) : v1 = v2 := by
  obtain ⟨R1, hm1⟩ := h1; obtain ⟨R2, hm2⟩ := h2
  have e1 := loadVal_cell64 hm1; have e2 := loadVal_cell64 hm2
  rw [e1] at e2; exact Option.some.inj e2

private theorem pn_heapReach_mono_on {H0 H1 : LkHeapMap} {S : BitVec 64 → Prop}
    (hle : LkHeapLeOn (HeapReach H0 S) H0 H1) :
    ∀ {p : BitVec 64}, HeapReach H0 S p → HeapReach H1 S p := by
  intro p hp; induction hp with
  | root hr => exact TwoZoneReach.root hr
  | step h1 hedge ih =>
    rcases hedge with ⟨tag, objs, sc, ⟨hp0, hns, ⟨o0, hHo, htg, hoth, hpy⟩ | ⟨_, hP, _⟩⟩, hq⟩ |
      ⟨elems, ⟨hp0, hns, ⟨o0, ac, hHo, htg, hpy⟩ | ⟨_, _, _, hP, _⟩⟩, hq⟩
    · obtain ⟨o1, hH1, hpy1, htg1, hoth1, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inl ⟨tag, objs, sc,
        ⟨hp0, hns, Or.inl ⟨o1, hH1, htg1 ▸ htg, hoth1 ▸ hoth, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP
    · obtain ⟨o1, hH1, hpy1, htg1, _, _⟩ := hle _ o0 h1 hHo
      exact TwoZoneReach.step ih (Or.inr ⟨elems,
        ⟨hp0, hns, Or.inl ⟨o1, ac, hH1, htg1 ▸ htg, hpy1.trans hpy⟩⟩, hq⟩)
    · cases hP

private theorem pn_heapLeOn_trans {S : BitVec 64 → Prop} {H0 H1 H2 : LkHeapMap}
    (h01 : LkHeapLeOn (HeapReach H0 S) H0 H1) (h12 : LkHeapLeOn (HeapReach H1 S) H1 H2) :
    LkHeapLeOn (HeapReach H0 S) H0 H2 :=
  h01.trans (h12.anti fun _ hp => pn_heapReach_mono_on h01 hp)

private theorem pn_liveCtor_good {H : LkHeapMap} {p : BitVec 64} {tag : Nat}
    {objs : List (BitVec 64)} {sc : List UInt8}
    (hct : LkTwoZoneCtor H LkPersistMap.empty p tag objs sc) :
    LkTwoZoneCtor (lkHeapGoodMpz H) LkPersistMap.empty p tag objs sc := by
  rcases hct with ⟨hp0, hns, ⟨o, ho, htg, hoth, hpy⟩ | ⟨_, hp, _⟩⟩
  · exact ⟨hp0, hns, Or.inl ⟨o, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hoth, hpy⟩⟩
  · cases hp

private theorem pn_liveStr_good {H : LkHeapMap} {p : BitVec 64} {bs : List UInt8}
    (hs : LiveStrIn H p bs) : LiveStrIn (lkHeapGoodMpz H) p bs := by
  rcases hs with ⟨hp0, hns, hlt, ⟨o, sz, ac, ul, ho, htg, hpy, hsz⟩ | ⟨_, _, _, _, hp, _⟩⟩
  · exact ⟨hp0, hns, hlt,
      Or.inl ⟨o, sz, ac, ul, by simp [lkHeapGoodMpz, ho, lkObjGoodMpz, hpy], htg, hpy, hsz⟩⟩
  · cases hp

private theorem pn_allocCopyBufSafe_mono :
    SpecMono (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec
      lkRoSizedBytesCopySafeSpec) := by
  rintro ⟨rt0, sb, ls, ⟨⟩⟩ m0 Q1 Q2 _ _ ⟨v, R0, hm0, hk⟩ hi
  refine ⟨v, R0, hm0, lkCps_mono UnivArenaDriverWpBase.c0MheapMallocSpec_mono_d2 hk
    fun ⟨p, ⟨⟩⟩ m1 h1 => ?_⟩
  dsimp only at h1 ⊢
  by_cases hp : p = 0#64
  · rw [ite_eq_left hp] at h1 ⊢; exact hi _ _ h1
  rw [ite_eq_right hp] at h1 ⊢
  refine lkCps_mono lkRoSizedBytesCopySafeSpec_mono h1 fun ⟨ok, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hok : ok = 0#32
  · rw [ite_eq_left hok] at h2 ⊢
    exact lkCps_mono UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2 h2 fun _ _ hq => hi _ _ hq
  rw [ite_eq_right hok] at h2 ⊢
  rcases h2 with ⟨v2, R3, hm3, hbr⟩
  refine ⟨v2, R3, hm3, ?_⟩
  by_cases hne : v2 ≠ v
  · rw [ite_eq_left hne] at hbr ⊢
    exact lkCps_mono UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2 hbr fun _ _ hq => hi _ _ hq
  · rw [ite_eq_right hne] at hbr ⊢; exact hi _ _ hbr

private theorem pn_allocCopyBuf_mObj {H : LkHeapMap} {rt sbNat lenSlot : BitVec 64}
    {bs : ByteArray} {n : Nat} {rgs : List RegionEntry} {lv : AllocMap}
    {mObjOk mObjBad m0 : Mem 64} {Rf : Mem 64 → Prop} {K : Post [i64]}
    (hfit : bs.size ≤ qbe3MaxBytes) (hEnc : encodeBytesU8 bs.data.toList = n)
    (hRoOk : LkDecodeObjsRo (lkHeapGoodMpz H) mObjOk) (hBad : LkBadMpzRo H mObjBad)
    (hn : LiveNatIn H sbNat n)
    (hm0 : (MultiHeapInv rt rgs lv ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆
            Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m0)
    (hOom : ∀ rgs' vL' m1, SameRegionsGeom rgs rgs' →
      (MultiHeapInv rt rgs' lv ⋆ cell64 lenSlot vL' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m1 →
      K (0#64, ()) m1)
    (hOk : ∀ (p : BitVec 64) (cap : Nat) (rgs' : List RegionEntry) (m1 : Mem 64),
      SameRegionsGeom rgs rgs' → p ≠ 0#64 → bs.size ≤ cap → p.toNat + cap < 2 ^ 64 →
      lv p = none →
      (MultiHeapInv rt rgs' (lv.insert p cap) ⋆
       bytes p bs.data.toList ⋆ region (p + BitVec.ofNat 64 bs.size) (cap - bs.size) ⋆
       cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m1 → K (p, ()) m1) :
    lkCps (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
      (rt, sbNat, lenSlot, ()) K m0 := by
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hbsTn : (BitVec.ofNat 64 bs.size).toNat = bs.size := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  let capReq : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size)
    then BitVec.ofNat 64 bs.size else 1#64
  have hcapLe : bs.size ≤ capReq.toNat := by
    dsimp only [capReq]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 bs.size) = true
    · rw [ite_eq_left h0, hbsTn]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hbsTn] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨BitVec.ofNat 64 bs.size, MultiHeapInv rt rgs lv ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf,
    by framecalc using hm0, rgs, lv,
    cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf,
    by framecalc using hm0, fun raw m1 hres => ?_⟩
  rcases hres with ⟨rfl, _, hm1⟩ |
      ⟨rgs1, cap, hG1, hraw0, _, hcapGe, _, _, _, hnw, hlvNone, hm1⟩
  · dsimp only; rw [ite_eq_left rfl]
    exact hOom rgs _ m1 ⟨rfl, fun _ _ _ => ⟨rfl, rfl, rfl⟩⟩ (by framecalc using hm1)
  dsimp only; rw [ite_eq_right hraw0]
  have hsp1 := sf_region_split (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
    (by omega) (by rw [Nat.add_sub_of_le hcapGe]; fperm hm1)
  obtain ⟨mA, mB, hu, hd, ⟨dst0, hdst0L, hdst0At⟩, hmB⟩ := sep_iff.mp (by fperm hsp1 :
    (region raw capReq.toNat ⋆ _) m1)
  have hm1d : (Eq (dst0.At raw) ⋆ cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆
      Eq mObjOk ⋆ Eq mObjBad ⋆
      region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
      MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) m1 := by
    have h0 := sep_iff.mpr ⟨mA, mB, hu, hd, hdst0At.symm, hmB⟩; framecalc using h0
  have hFree : ∀ vL' (bs' : List UInt8) m2, bs'.length = capReq.toNat →
      (Eq (bs'.At raw) ⋆ cell64 lenSlot vL' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
       MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf) m2 →
      lkCps c0MheapFreeSpec (rt, raw, ()) (fun _ m3 => K (0#64, ()) m3) m2 := by
    intro vL' bs' m2 hlen' hm2
    have hrg : (region raw capReq.toNat ⋆
        (region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
         MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ cell64 lenSlot vL' ⋆
         Eq mObjOk ⋆ Eq mObjBad ⋆ Rf)) m2 :=
      sep_mono (P := Eq (bs'.At raw)) (fun _ h => ⟨bs', hlen', h.symm⟩) (by fperm hm2)
    have hmg := sf_region_merge (a := raw) (n₁ := capReq.toNat) (n₂ := cap - capReq.toNat)
      (by omega) (by fperm hrg)
    rw [Nat.add_sub_of_le hcapGe] at hmg
    refine ⟨rgs1, lv.insert raw cap, cell64 lenSlot vL' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf, ?_⟩
    rw [ite_eq_right hraw0]
    refine ⟨cap, AllocMap.insert_self _ _ _, by framecalc using hmg, fun rgs2 m3 hG2 hm3 => ?_⟩
    have her : AllocMap.erase (lv.insert raw cap) raw = lv := by
      funext q; by_cases hq : q = raw
      · subst hq; simp [AllocMap.erase, hlvNone]
      · simp [AllocMap.erase, AllocMap.insert, hq]
    rw [her] at hm3
    have hG12 : SameRegionsGeom rgs rgs2 := by
      refine ⟨hG2.1.trans hG1.1, fun i hi hi2 => ?_⟩
      have hi1 : i < rgs1.length := by rw [hG1.1]; exact hi
      obtain ⟨a1, b1, c1⟩ := hG1.2 i hi hi1
      obtain ⟨a2, b2, c2⟩ := hG2.2 i hi1 hi2
      exact ⟨a2.trans a1, b2.trans b1, c2.trans c1⟩
    exact hOom rgs2 vL' m3 hG12 (by framecalc using hm3)
  rcases plug_liveNat_roOrBadMpz hRoOk hBad hn with hRo |
      ⟨hdrB, mpAB, mpSB, mpDB, Rbad, hneB, hevB, htgB, hsltB, hmBad⟩
  · refine Or.inl ⟨mObjOk, n, dst0, BitVec.ofNat 64 bs.size,
      Eq mObjBad ⋆ region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
      MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf, hRo, hdst0L, by framecalc using hm1d, ?_, ?_⟩
    · intro cp tl m2 hct _ hEncCp hm2
      dsimp only; rw [ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
      refine ⟨BitVec.ofNat 64 cp.length, _, by framecalc using hm2, ?_⟩
      by_cases hne : BitVec.ofNat 64 cp.length ≠ BitVec.ofNat 64 bs.size
      · rw [ite_eq_left hne]
        exact hFree _ (cp ++ tl) m2 (by rw [List.length_append]; omega) (by framecalc using hm2)
      rw [ite_eq_right hne]
      have hEqBs : cp = bs.data.toList := by
        have h1 : encodeBytesU8 cp = encodeBytesU8 bs.data.toList := hEncCp.trans hEnc.symm
        have h2 : encodeBytes cp = encodeBytes bs.data.toList := by
          simpa only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native] using h1
        have h3 := congrArg decodeBytes h2
        rwa [decodeBytes_encodeBytes, decodeBytes_encodeBytes] at h3
      subst hEqBs
      have hbsL : bs.data.toList.length = bs.size := by rw [Array.length_toList]; rfl
      have hsp2 : (bytes raw bs.data.toList ⋆
          region (raw + BitVec.ofNat 64 bs.size) tl.length ⋆
          region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
          MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆
          cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ Rf) m2 := by
        have hA : (Eq ((bs.data.toList ++ tl).At raw) ⋆
            (cell64 lenSlot (BitVec.ofNat 64 bs.size) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
             region (raw + BitVec.ofNat 64 capReq.toNat) (cap - capReq.toNat) ⋆
             MultiHeapInv rt rgs1 (lv.insert raw cap) ⋆ Rf)) m2 := by fperm hm2
        have hB := sep_mono (P := Eq ((bs.data.toList ++ tl).At raw))
          (P' := bytes raw bs.data.toList ⋆ region (raw + BitVec.ofNat 64 bs.size) tl.length)
          (fun _ hx => by
            have hs := bytes_append_split raw bs.data.toList tl bs.size hbsL
              (by rw [List.length_append, hbsL]; omega)
            have h1 : (bytes raw bs.data.toList ⋆ bytes (raw + BitVec.ofNat 64 bs.size) tl)
                ((bs.data.toList ++ tl).At raw) := hs ▸ rfl
            rw [← hx]
            exact sep_mono_r (fun _ h => ⟨tl, rfl, h.symm⟩) h1) hA
        framecalc using hB
      have htlEq : tl.length = capReq.toNat - bs.size := by
        rw [hbsL] at hct; exact Nat.eq_sub_of_add_eq' hct
      rw [htlEq] at hsp2
      have hbc : bs.size ≤ cap := Nat.le_trans hcapLe hcapGe
      have hSubAdd : capReq.toNat - bs.size + (cap - capReq.toNat) = cap - bs.size := by
        rw [Nat.add_comm, Nat.sub_add_sub_cancel hcapGe hcapLe]
      have hmgTail := sf_region_merge (a := raw + BitVec.ofNat 64 bs.size)
        (n₁ := capReq.toNat - bs.size) (n₂ := cap - capReq.toNat)
        (by rw [hSubAdd]; omega)
        (by rw [show raw + BitVec.ofNat 64 bs.size + BitVec.ofNat 64 (capReq.toNat - bs.size) =
                raw + BitVec.ofNat 64 capReq.toNat by
              rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
              rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega]
            fperm hsp2)
      rw [hSubAdd] at hmgTail
      exact hOk raw cap rgs1 m2 hG1 hraw0 hbc hnw hlvNone (by framecalc using hmgTail)
    · intro v' m2 hm2; dsimp only; rw [ite_eq_left rfl]
      exact hFree v' dst0 m2 hdst0L (by framecalc using hm2)
  · have hmBadLift := sep_mono (P := Eq mObjBad) (fun _ heq => heq ▸ hmBad)
      (by fperm hm1d : (Eq mObjBad ⋆ _) m1)
    refine Or.inr ⟨hdrB, mpAB, mpSB, mpDB, _, hneB, hevB, by framecalc using hmBadLift,
      htgB, hsltB, ?_⟩
    dsimp only; rw [ite_eq_left rfl]
    exact hFree _ dst0 m1 hdst0L (by framecalc using hm1d)

private def pnExprTag : LkExpr → BitVec 32
  | .bvar _ => 0#32 | .fvar _ => 1#32 | .mvar _ => 2#32 | .sort _ => 3#32
  | .const _ _ => 4#32 | .app _ _ => 5#32 | .lam _ _ _ _ => 6#32
  | .forallE _ _ _ _ => 7#32 | .letE _ _ _ _ _ => 8#32 | .lit _ => 9#32
  | .mdata _ _ => 10#32 | .proj _ _ _ => 11#32

private theorem pn_liveExpr_hdr {H : LkHeapMap} {mObj : Mem 64} {p : BitVec 64} {e : LkExpr}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mObj) (hE : LiveExprIn H p e) :
    ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
      hdrTag hdr = pnExprTag e ∧
      (11#32 : BitVec 32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
      RoCell64 mObj p hdr ∧
      RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data := by
  have hmk : ∀ {t : Nat} {objs : List (BitVec 64)} {sc : List UInt8},
      t ≤ 11 → objs.length ≤ 4 →
      LkTwoZoneCtor H LkPersistMap.empty p t objs sc →
      (sc = scalarToBytes i64 e.data ∨ ∃ b, sc = scalarToBytes i64 e.data ++ [b]) →
      ∃ hdr : BitVec 64, p ≠ 0#64 ∧ (p &&& 1#64) = 0#64 ∧
        hdrTag hdr = BitVec.ofNat 32 t ∧
        (11#32 : BitVec 32).ult (hdrTag hdr) = false ∧ (hdrNumObjs hdr).toNat ≤ 4 ∧
        RoCell64 mObj p hdr ∧
        RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))) e.data := by
    intro t objs sc ht hno hct hsc
    obtain ⟨hdr, hne, hev, htg, hnum, hcH, _, hbytes, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (pn_liveCtor_good hct)
    have hshEq : ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)) =
        BitVec.ofNat 64 (objs.length * 8) := by
      rw [hnum]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        BitVec.toNat_ofNat, BitVec.toNat_ofNat, show (3 : BitVec 64).toNat = 3 from rfl,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have hcD : RoCell64 mObj (p + 8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)))
        e.data := by
      rw [hshEq]
      rcases hbytes with ⟨Rb, hmb⟩
      rcases hsc with rfl | ⟨b, rfl⟩
      · exact ⟨Rb, hmb⟩
      · have hs := bytes_append_split (p + 8#64 + BitVec.ofNat 64 (objs.length * 8))
          (scalarToBytes i64 e.data) [b] 8 (scalarToBytes_length i64 e.data)
          (by rw [List.length_append, scalarToBytes_length, List.length_singleton]; decide)
        change (bytes _ _ ⋆ Rb) mObj at hmb
        rw [hs] at hmb
        exact ⟨bytes (p + 8#64 + BitVec.ofNat 64 (objs.length * 8) + 8#64) [b] ⋆ Rb, by
          change (bytes _ (scalarToBytes i64 e.data) ⋆ _) mObj; fperm hmb⟩
    refine ⟨hdr, hne, hev, htg, ?_, ?_, hcH, hcD⟩
    · rw [htg]; simp only [BitVec.ult, decide_eq_false_iff_not, BitVec.toNat_ofNat]; omega
    · rw [hnum, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hno
  cases e with
  | bvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | fvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | mvar _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | sort _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | const _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | app _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | lam _ _ _ bi =>
    rcases hE with ⟨_, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨bi.toU8.toNat.toUInt8, rfl⟩)
  | forallE _ _ _ bi =>
    rcases hE with ⟨_, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨bi.toU8.toNat.toUInt8, rfl⟩)
  | letE _ _ _ _ nd =>
    rcases hE with ⟨_, _, _, _, hct, _⟩
    exact hmk (by omega) (by simp) hct (Or.inr ⟨if nd then 1 else 0, rfl⟩)
  | lit _ => rcases hE with ⟨_, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | mdata _ _ => rcases hE with ⟨_, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)
  | proj _ _ _ => rcases hE with ⟨_, _, _, hct, _⟩; exact hmk (by omega) (by simp) hct (Or.inl rfl)

private theorem pn_roExprIsGround_safe {H : LkHeapMap} {mObj m : Mem 64} {p : BitVec 64}
    {e : LkExpr} {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mObj) (hE : LiveExprIn H p e)
    (hm : (Eq mObj ⋆ R) m)
    (hK : K (if exprDataIsGround e.data then 1#32 else 0#32, ()) m) :
    lkCps lkRoExprIsGroundSpec (p, ()) K m := by
  obtain ⟨hdr, hne, hev, _, htle, hno, hcH, hcD⟩ := pn_liveExpr_hdr hRo hE
  have hOffBnd : 8 ≤ (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat ∧
      (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))).toNat + 8 ≤ 2 ^ 64 := by
    have hsh :
        ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64)).toNat = (hdrNumObjs hdr).toNat * 8 := by
      rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft, BitVec.toNat_setWidth,
        show (3 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt (by omega),
        Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega)]
    rw [BitVec.toNat_add, hsh, show (8#64 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  have hcD' : RoCell64 mObj (p + (8#64 + ((hdrNumObjs hdr).setWidth 64 <<< (3 : BitVec 64))))
      e.data := by rwa [← BitVec.add_assoc]
  obtain ⟨R2, hm2⟩ := lkDecodeRoCell64_sep_of_off hOffBnd.1 hOffBnd.2 hcH hcD'
  rw [← BitVec.add_assoc] at hm2
  have hLift := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hm2) hm
  exact Or.inr (Or.inr ⟨hdr, e.data, _, hne, hev, by framecalc using hLift, htle, hK⟩)

private theorem pn_extractNatLit_safe {H : LkHeapMap} {S : BitVec 64 → Prop}
    {mObj m : Mem 64} {a outP old : BitVec 64}
    {e : LkExpr} {R : Mem 64 → Prop} {K : Post [i32]}
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mObj) (hE : LiveExprIn H a e) (hRa : HeapReach H S a)
    (hm : (Eq mObj ⋆ cell64 outP old ⋆ R) m)
    (hFail : K (0#32, ()) m)
    (hOk : ∀ (nP : BitVec 64) (n : Nat) (m' : Mem 64),
      LiveNatIn H nP n → HeapReach H S nP → (Eq mObj ⋆ cell64 outP nP ⋆ R) m' → K (1#32, ()) m') :
    lkCps lkRoExtractNatLitSpec (a, outP, ()) K m := by
  cases e with
  | lit l =>
    rcases hE with ⟨lp, hctE, hl⟩
    obtain ⟨eHdr, heNe, heEv, heTag, _, hcEH, harrE, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRo (pn_liveCtor_good hctE)
    have hcEL : RoCell64 mObj (a + 8#64) lp := by
      rcases harrE with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
    have hRlp : HeapReach H S lp := TwoZoneReach.step hRa (Or.inl ⟨9, [lp], _, hctE, by simp⟩)
    cases l with
    | strVal _ =>
      rcases hl with ⟨sp, hctL, _⟩
      obtain ⟨lHdr, hlNe, hlEv, hlTag, _, hcLH, _, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (pn_liveCtor_good hctL)
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨mObj, eHdr, lp, lHdr,
        cell64 outP old ⋆ R, heNe, heEv, hlNe, hlEv, hcEH, hcEL, hcLH,
        by rw [heTag], by rw [hlTag]; decide, by fperm hm, hFail⟩))))))
    | natVal n =>
      rcases hl with ⟨nP, hctL, hn⟩
      obtain ⟨lHdr, hlNe, hlEv, hlTag, _, hcLH, harrL, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRo (pn_liveCtor_good hctL)
      have hcLN : RoCell64 mObj (lp + 8#64) nP := by
        rcases harrL with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
      have hRnP : HeapReach H S nP := TwoZoneReach.step hRlp (Or.inl ⟨0, [nP], _, hctL, by simp⟩)
      refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨mObj, eHdr, lp, lHdr, nP, old,
        R, heNe, heEv, hlNe, hlEv, hcEH, hcEL, hcLH, hcLN, by rw [heTag], by rw [hlTag],
        by framecalc using hm, fun m' hm' => hOk nP n m' hn hRnP (by framecalc using hm')⟩))))))
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | mdata _ _ | proj _ _ _ =>
    obtain ⟨hdr, hne, hev, htg, _, _, hcH, _⟩ := pn_liveExpr_hdr hRo hE
    have htagNe : hdrTag hdr ≠ 9#32 := by rw [htg]; dsimp only [pnExprTag]; decide
    rcases hcH with ⟨Rh, hmh⟩
    have hLift := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmh) (by fperm hm : (Eq mObj ⋆ _) m)
    exact Or.inr (Or.inl ⟨hdr, _, hne, hev, by framecalc using hLift, htagNe, hFail⟩)

private theorem pn_findSegStart_le (bs : List UInt8) :
    ∀ pos : Nat, findSegStartPure bs pos ≤ pos
  | 0 => Nat.le_refl 0
  | k + 1 => by
    unfold findSegStartPure
    split
    · exact Nat.le_refl _
    · exact Nat.le_trans (pn_findSegStart_le bs k) (Nat.le_succ k)

private theorem pn_bytes_slice {base : BitVec 64} {bs : List UInt8} {a l : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hal : a + l ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ R', ((bs.drop a).take l).length = l ∧
      (bytes (base + BitVec.ofNat 64 a) ((bs.drop a).take l) ⋆ R') m := by
  have h1 : bs = bs.take a ++ bs.drop a := (List.take_append_drop a bs).symm
  have h2 : bs.drop a = (bs.drop a).take l ++ (bs.drop a).drop l :=
    (List.take_append_drop l (bs.drop a)).symm
  have hlen1 : (bs.take a).length = a := by simp; omega
  have hlen2 : ((bs.drop a).take l).length = l := by simp; omega
  have hm1 : (bytes base (bs.take a) ⋆ bytes (base + BitVec.ofNat 64 a) (bs.drop a) ⋆ R) m := by
    have h := sep_mono (P := bytes base bs) (fun _ hx => by
      rw [h1] at hx
      have hs := bytes_append_split base (bs.take a) (bs.drop a) a hlen1
        (by rw [← h1]; omega)
      rwa [hs] at hx) hm
    fperm h
  have hm2 : (bytes (base + BitVec.ofNat 64 a) ((bs.drop a).take l) ⋆
      bytes (base + BitVec.ofNat 64 a + BitVec.ofNat 64 l) ((bs.drop a).drop l) ⋆
      bytes base (bs.take a) ⋆ R) m := by
    have h := sep_mono (P := bytes (base + BitVec.ofNat 64 a) (bs.drop a)) (fun _ hx => by
      rw [h2] at hx
      have hfit2 : ((bs.drop a).take l ++ (bs.drop a).drop l).length ≤ 2 ^ 64 := by
        rw [← h2, List.length_drop]; omega
      have hs := bytes_append_split (base + BitVec.ofNat 64 a)
        ((bs.drop a).take l) ((bs.drop a).drop l) l hlen2 hfit2
      rwa [hs] at hx) (by fperm hm1)
    fperm h
  exact ⟨_, hlen2, by fperm hm2⟩

private theorem pn_roNameEqDotted_safe {H : LkHeapMap} {ro : RoState} {s len nmPtr : BitVec 64}
    {bs : List UInt8} {nm : LkName} {mObj m : Mem 64} {R Rtr : Mem 64 → Prop} {K : Post [i32]}
    (hbsLen : bs.length = len.toNat)
    (hRo : LkDecodeObjsRo (lkHeapGoodMpz H) mObj) (hNm : LiveNameIn H nmPtr nm)
    (hmObj : (Eq mObj ⋆ R) m) (hmRo : (bytes s bs ⋆ Rtr) (roLoadMem ro.mem m))
    (hK : ∀ r : BitVec 32, (r = 0#32 ∨ r = 1#32) → K (r, ()) m) :
    lkCps (lkSfNbRoNameEqDottedRealSpec ro) (nmPtr, s, len, ()) K m := by
  have hLift64 : ∀ {a v}, RoCell64 mObj a v → ∃ R', (cell64 a v ⋆ R') m := fun ⟨Rc, hmc⟩ =>
    ⟨Rc ⋆ R, by have h := sep_mono (P := Eq mObj) (fun _ heq => heq ▸ hmc) hmObj; fperm h⟩
  dsimp only [lkSfNbRoNameEqDottedRealSpec, lkSfNbRoNameEqDottedSpec, lkCps]
  by_cases h0 : s = 0#64 ∨ len = 0#64
  · rw [ite_eq_left h0]; exact hK 0#32 (Or.inl rfl)
  rw [ite_eq_right h0]
  have hlp : ∀ (fuel : Nat) (nmP pos : BitVec 64) (nmCur : LkName),
      pos.toNat ≤ len.toNat → LiveNameIn H nmP nmCur →
      lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
        (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s fuel nmP pos m K := by
    intro fuel; induction fuel with
    | zero => intro _ _ _ _ _; exact hK 0#32 (Or.inl rfl)
    | succ f ih =>
      intro nmP pos nmCur hple hNmCur
      dsimp only [lkSfNbRoNameEqLoopSpec, lkRoIsPtrSpec, lkCps]
      cases nmCur with
      | anonymous =>
        have h1 : nmP = 1#64 := hNmCur; subst h1
        rw [show ((1#64 : BitVec 64) != 0#64 && (1#64 &&& 1#64) == 0#64) = false by decide]
        simp only [Bool.false_eq_true, ↓reduceIte]; exact hK 0#32 (Or.inl rfl)
      | num pre _ =>
        rcases hNmCur with ⟨_, _, hct, _, _⟩
        obtain ⟨hdr, hne, hev, ht, _, hcH, _, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (pn_liveCtor_good hct)
        rw [show (nmP != 0#64 && (nmP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh, hmh⟩ := hLift64 hcH
        refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
        rw [ht, ite_eq_left (by decide)]; exact hK 0#32 (Or.inl rfl)
      | str pre sBs0 =>
        rcases hNmCur with ⟨preP, strP, hct, hPreL, hStrL⟩
        obtain ⟨hdr, hne, hev, ht, _, hcH, harr, _, _⟩ :=
          lkDecodeObjsRo_ctor_ro hRo (pn_liveCtor_good hct)
        have hcPre : RoCell64 mObj (nmP + 8#64) preP := by
          rcases harr with ⟨Ra, hma⟩; simp only [array64] at hma; exact ⟨_, by fperm hma⟩
        have hcStr : RoCell64 mObj (nmP + 16#64) strP := by
          rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
          exact ⟨_, by fperm hma⟩
        have hStrRo := lkDecodeObjsRo_roString hRo (pn_liveStr_good hStrL)
        let sBs := sBs0 ++ [0]
        rw [show (nmP != 0#64 && (nmP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
          ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rh, hmh⟩ := hLift64 hcH
        refine Or.inr (Or.inr ⟨hdr, Rh, hne, hev, hmh, ?_⟩); dsimp only
        rw [ht, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) ≠ 1#32)]
        refine ⟨bs, Rtr, by omega, by omega, hmRo, ?_⟩; dsimp only
        let segStart : BitVec 64 := BitVec.ofNat 64 (findSegStartPure bs pos.toNat)
        have hssLe : findSegStartPure bs pos.toNat ≤ pos.toNat := pn_findSegStart_le bs pos.toNat
        have hssTn : segStart.toNat = findSegStartPure bs pos.toNat := by
          dsimp only [segStart]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        by_cases hsl0 : pos - segStart = 0#64
        · rw [ite_eq_left hsl0]; exact hK 0#32 (Or.inl rfl)
        rw [ite_eq_right hsl0]
        obtain ⟨Rst, hmst⟩ := hLift64 hcStr
        refine ⟨strP, Rst,
          by simpa [show nmP + 8#64 + 8#64 = nmP + 16#64 by bv_omega] using hmst, ?_⟩
        dsimp only [lkSfNbStrEqSliceRealSpec, lkSfNbStrEqSliceSpec, lkRoIsPtrSpec, lkCps]
        by_cases hmax : pos - segStart = 0xFFFFFFFFFFFFFFFF#64
        · rw [ite_eq_left hmax]; rw [ite_eq_left rfl]; exact hK 0#32 (Or.inl rfl)
        rw [ite_eq_right hmax]
        rcases hStrRo with ⟨sHdr, hsNe, hsEv, hsTag, hsLen, hsCellH, hsCellSz, hsBytes⟩
        rw [show (strP != 0#64 && (strP &&& 1#64) == 0#64) = true by
            simp [bne_iff_ne.mpr hsNe, hsEv], ite_eq_left rfl,
          ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
        obtain ⟨Rsh, hmsh⟩ := hLift64 hsCellH
        refine Or.inr (Or.inr ⟨sHdr, Rsh, hsNe, hsEv, hmsh, ?_⟩); dsimp only
        rw [hsTag, ite_eq_right (by decide : ¬ (249#32 : BitVec 32) ≠ 249#32)]
        obtain ⟨Rsz, hmsz⟩ := hLift64 hsCellSz
        refine ⟨BitVec.ofNat 64 sBs.length, Rsz, hmsz, ?_⟩
        have hCont : ∀ eq : BitVec 32, (eq = 0#32 ∨ eq = 1#32) →
            (if eq = 0#32 then K (0#32, ()) m
             else lkCps lkRoCtorGetSpec (nmP, 0#32, ()) (fun (pre', ()) m6 =>
               if segStart = 0#64 then K (if pre' = 1#64 then 1#32 else 0#32, ()) m6
               else if segStart - 1#64 = 0#64 then K (0#32, ()) m6
               else lkSfNbRoNameEqLoopSpec lkRoIsPtrSpec lkRoObjTagSpec lkRoCtorGetSpec
                 (lkSfNbFindSegStartSpec ro) (lkSfNbStrEqSliceRealSpec ro) s f pre'
                 (segStart - 1#64) m6 K) m) := by
          intro eq heq; rcases heq with rfl | rfl
          · rw [ite_eq_left rfl]; exact hK 0#32 (Or.inl rfl)
          · rw [ite_eq_right (by decide)]
            obtain ⟨Rpr, hmpr⟩ := hLift64 hcPre
            refine ⟨preP, Rpr, by simpa using hmpr, ?_⟩; dsimp only
            by_cases hss0 : segStart = 0#64
            · rw [ite_eq_left hss0]
              by_cases hp1 : preP = 1#64
              · rw [ite_eq_left hp1]; exact hK 1#32 (Or.inr rfl)
              · rw [ite_eq_right hp1]; exact hK 0#32 (Or.inl rfl)
            rw [ite_eq_right hss0]
            by_cases hp0 : segStart - 1#64 = 0#64
            · rw [ite_eq_left hp0]; exact hK 0#32 (Or.inl rfl)
            rw [ite_eq_right hp0]
            have hssPos : 0 < segStart.toNat :=
              Classical.byContradiction fun h0 => hss0 (BitVec.eq_of_toNat_eq (by simp; omega))
            have hsm1 : (segStart - 1#64).toNat = segStart.toNat - 1 := by
              rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; change 1 ≤ _; omega)]; rfl
            exact ih preP (segStart - 1#64) pre (by omega) hPreL
        by_cases hszNe : BitVec.ofNat 64 sBs.length ≠ pos - segStart + 1#64
        · rw [ite_eq_left hszNe]; exact hCont 0#32 (Or.inl rfl)
        rw [ite_eq_right hszNe]
        have hszEq := Classical.not_not.mp hszNe
        have hslTn : (pos - segStart).toNat = pos.toNat - segStart.toNat := by
          rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]
        have hslLtMax : (pos - segStart).toNat + 1 < 2 ^ 64 := by
          have hne : (pos - segStart).toNat ≠ 2 ^ 64 - 1 := fun heq =>
            hmax (BitVec.eq_of_toNat_eq (by rw [heq]; rfl))
          have hlt := (pos - segStart).isLt; omega
        have hsBsLen : sBs.length = (pos - segStart).toNat + 1 := by
          have ht := congrArg BitVec.toNat hszEq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsLen, BitVec.toNat_add,
            show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hslLtMax] at ht
          exact ht
        obtain ⟨Rdb, hmdb⟩ := hsBytes
        have hmdb' : (bytes (strP + 32#64) sBs ⋆ (Rdb ⋆ R)) m := by
          have h1 := sep_mono (P := Eq mObj)
            (fun _ heq => heq ▸ (show (bytes (strP + 32#64) sBs ⋆ Rdb) mObj from hmdb)) hmObj
          fperm h1
        obtain ⟨Rsl, hslL, hmsl⟩ := pn_bytes_slice (a := segStart.toNat)
          (l := (pos - segStart).toNat) (by omega) (by omega) hmRo
        rw [BitVec.ofNat_toNat] at hmsl
        refine ⟨sBs, (bs.drop segStart.toNat).take (pos - segStart).toNat, Rdb ⋆ R, Rsl,
          hsBsLen, hslL, hmdb', hmsl, ?_⟩
        by_cases heqB : sBs = (bs.drop segStart.toNat).take (pos - segStart).toNat ++ [0]
        · rw [ite_eq_left heqB]; exact hCont 1#32 (Or.inr rfl)
        · rw [ite_eq_right heqB]; exact hCont 0#32 (Or.inl rfl)
  exact hlp 64 nmPtr len nm (Nat.le_refl _) hNm


/-! ## 2. Public MR 128 NativeBin Helpers (`ExecRaw`, `RunBin4/5`, `MkExp4`, `Recognize4`) -/

public section

/-- **Shared MR 128 Raw `bvSolveVerifiedBin` Executor (`plug_nbExecRaw_mr128`):**
runs `allocCopyBuf` ×2 + `allocZeroWork` + `Ψ fnPtr` (`bvSolveVerifiedBin`) + `free` ×3 over
`LkTwoZoneExtInv`, leaving `H` 100% UNCHANGED (`H' = H`)! -/
theorem plug_nbExecRaw_mr128 {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt tbl nctx trBuf fnPtr b0N b1N : BitVec 64} {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {K_oom : BitVec 64 → BitVec 64 → Mem 64 → Prop} {K_ok : BitVec 64 → Mem 64 → Prop}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hSt : LkAlgHeapInvLe M H R)
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ v0' v1' m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → K_oom v0' v1' m')
    (hOk : ∀ (rc : BitVec 64) (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → K_ok rc m') :
    lkCps (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
        (rt, b0N, trBuf + 24#64, ()) (fun (b0Raw, ()) m1 =>
      if b0Raw = 0#64 then ∃ v0', K_oom v0' (BitVec.ofNat 64 b1.size) m1
      else ∃ (b1N' : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (trBuf + 16#64) b1N' ⋆ R1) m1 ∧
        lkCps (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
            (rt, b1N', trBuf + 32#64, ()) (fun (b1Raw, ()) m2 =>
          if b1Raw = 0#64 then
            lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m3 =>
              ∃ v1', K_oom (BitVec.ofNat 64 b0.size) v1' m3) m2
          else lkCps (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec)
              (rt, BitVec.ofNat 64 workCap, ()) (fun (workRaw, ()) m3 =>
            if workRaw = 0#64 then
              lkCps c0MheapFreeSpec (rt, b1Raw, ()) (fun () m4 =>
              lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m5 =>
                K_oom (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m5) m4) m3
            else ∃ (fnPtr' : BitVec 64) (Rf : Mem 64 → Prop),
              (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr' ⋆ Rf) (roLoadMem ro.mem m3) ∧
              Ψ fnPtr' qbe3Sig [i64]
                (b0Raw, BitVec.ofNat 64 b0.size, b1Raw, BitVec.ofNat 64 b1.size,
                 workRaw, BitVec.ofNat 64 workCap, ()) m3
                (fun (rc, ()) m4 =>
                  lkCps c0MheapFreeSpec (rt, workRaw, ()) (fun () m5 =>
                  lkCps c0MheapFreeSpec (rt, b1Raw, ()) (fun () m6 =>
                  lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m7 =>
                    K_ok rc m7) m6) m5) m4)
                (fun _ _ _ _ => False)) m2) m1) m := by
  let Ff : Mem 64 → Prop := cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ F
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hSt (by fperm hm)
  let RtMeta : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty []
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
      RtMeta ⋆ Ff) m := by
    dsimp only [RtMeta, Ff]; framecalc using hmSp
  have hRepack : ∀ rgs' v0' v1' m',
      (MultiHeapInv rt rgs' w.live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       RtMeta ⋆ Ff) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' := fun rgs' v0' v1' m' hm' => by
    have h1 := hRepackSp rgs'
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Ff) m'
      (by dsimp only [RtMeta] at hm'; framecalc using hm')
    dsimp only [Ff] at h1; fperm h1
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEraseIns : ∀ (lv : AllocMap) (p : BitVec 64) (c : Nat), lv p = none →
      AllocMap.erase (lv.insert p c) p = lv := fun lv p c h => by
    funext q; by_cases hq : q = p
    · subst hq; simp [AllocMap.erase, h]
    · simp [AllocMap.erase, AllocMap.insert, hq]
  -- 1. `allocCopyBuf b0`
  refine pn_allocCopyBuf_mObj
    (Rf := cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)
    (by omega) hEnc0 hRoOk hBad hn0 (by fperm hmUnp)
    (fun rgs' v0' m1 _ hm1 => by
      dsimp only; rw [ite_eq_left rfl]
      exact ⟨v0', hOom v0' (BitVec.ofNat 64 b1.size) m1
        (hRepack rgs' v0' (BitVec.ofNat 64 b1.size) m1 (by fperm hm1))⟩)
    fun p0 cap0 rgs1 m1 _ hp0 hle0 hnw0 hlv0 hm1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, _, by framecalc using hm1, ?_⟩
  -- 2. `allocCopyBuf b1`
  refine pn_allocCopyBuf_mObj
    (Rf := bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)
    (by omega) hEnc1 hRoOk hBad hn1 (by fperm hm1)
    (fun rgs2 v1' m2 _ hm2 => by
      dsimp only; rw [ite_eq_left rfl]
      have hrg0 : (region p0 b0.size ⋆
          (MultiHeapInv rt rgs2 (w.live.insert p0 cap0) ⋆
           cell64 (trBuf + 32#64) v1' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
           region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff)) m2 :=
        sep_mono (P := bytes p0 b0.data.toList)
          (fun _ h => ⟨b0.data.toList, by rw [Array.length_toList]; rfl, h.symm⟩)
          (by fperm hm2)
      have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
        (by fperm hrg0)
      rw [Nat.add_sub_of_le hle0] at hmg0
      refine ⟨rgs2, w.live.insert p0 cap0,
        cell64 (trBuf + 32#64) v1' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
        cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ Ff, ?_⟩; rw [ite_eq_right hp0]
      refine ⟨cap0, AllocMap.insert_self _ _ _, by fperm hmg0, fun rgs3 m3 _ hm3 => ?_⟩
      rw [hEraseIns w.live p0 cap0 hlv0] at hm3
      exact ⟨v1', hOom (BitVec.ofNat 64 b0.size) v1' m3
        (hRepack rgs3 (BitVec.ofNat 64 b0.size) v1' m3 (by fperm hm3))⟩)
    fun p1 cap1 rgs2 m2 _ hp1 hle1 hnw1 hlv1 hm2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  let Fbuf : Mem 64 → Prop :=
    cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
    cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
    cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ RtMeta ⋆ Ff
  have hFreeB1B0 : ∀ rgsX mX,
      (MultiHeapInv rt rgsX ((w.live.insert p0 cap0).insert p1 cap1) ⋆
       region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) mX →
      ∀ (K2 : Mem 64 → Prop),
        (∀ mY, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) mY → K2 mY) →
        lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ mA =>
          lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ mB => K2 mB) mA) mX := by
    intro rgsX mX hmX K2 hK2
    have hmg1 := sf_region_merge (a := p1) (n₁ := b1.size) (n₂ := cap1 - b1.size) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hle1] at hmg1
    refine ⟨rgsX, (w.live.insert p0 cap0).insert p1 cap1,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Fbuf, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, AllocMap.insert_self _ _ _, by framecalc using hmg1, fun rgsA mA _ hmA => ?_⟩
    rw [hEraseIns (w.live.insert p0 cap0) p1 cap1 hlv1] at hmA
    have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
      (by fperm hmA)
    rw [Nat.add_sub_of_le hle0] at hmg0
    refine ⟨rgsA, w.live.insert p0 cap0, Fbuf, ?_⟩; rw [ite_eq_right hp0]
    refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgsB mB _ hmB => ?_⟩
    rw [hEraseIns w.live p0 cap0 hlv0] at hmB
    exact hK2 mB (hRepack rgsB _ _ mB (by dsimp only [Fbuf] at hmB; framecalc using hmB))
  -- 3. `allocZeroWork`
  dsimp only [lkSfNbAllocZeroWorkSpec, lkCps]
  let capW : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hcapWLe : workCap ≤ capW.toNat := by
    dsimp only [capW]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left h0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hwToNat] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨rgs2, (w.live.insert p0 cap0).insert p1 cap1,
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by dsimp only [Fbuf]; fperm hm2, fun pw m3 hresW => ?_⟩
  rcases hresW with ⟨rfl, _, hm3⟩ |
      ⟨rgs3, cap2, _, hpw0, _, hcap2Ge, _, _, _, hnw2, hlv2, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]
    have hm3r : (MultiHeapInv rt rgs2 ((w.live.insert p0 cap0).insert p1 cap1) ⋆
        region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) m3 := by
      have h0 := sep_mono (P := bytes p0 b0.data.toList) (P' := region p0 b0.size)
        (fun _ h => ⟨b0.data.toList, by simp, h.symm⟩) (by fperm hm3)
      have h1 := sep_mono (P := bytes p1 b1.data.toList) (P' := region p1 b1.size)
        (fun _ h => ⟨b1.data.toList, by simp, h.symm⟩) (by fperm h0)
      fperm h1
    exact hFreeB1B0 rgs2 m3 hm3r _ fun mY hmY => hOom _ _ mY hmY
  dsimp only; rw [ite_eq_right hpw0]
  have hwcLe2 : workCap ≤ cap2 := Nat.le_trans hcapWLe hcap2Ge
  have hspW := sf_region_split (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
    (by rw [Nat.add_sub_of_le hwcLe2]; fperm hm3)
  dsimp only [lkSfNbZeroBytesSpec]
  refine ⟨MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2) ⋆
    region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by omega, by rw [hwToNat]; fperm hspW, fun m3z hm3z => ?_⟩
  have hzb : bytes pw (List.replicate (BitVec.ofNat 64 workCap).toNat 0) =
      bytes pw (zeroByteArray workCap).data.toList := by
    rw [hwToNat]; simp [zeroByteArray]
  rw [hzb] at hm3z
  rw [ite_eq_right hpw0]
  -- 4. Call `Ψ fnPtr` (`bvSolveVerifiedBin`) + free all 3 buffers
  have hm3zRo : (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
      (MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2) ⋆
       bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆
       bytes pw (zeroByteArray workCap).data.toList ⋆
       region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       RtMeta ⋆ F)) m3z := by dsimp only [Fbuf, Ff] at hm3z; fperm hm3z
  obtain ⟨RfRo, hmRo⟩ := rb_sep_to_roLoadMem (roMem := ro.mem) hm3zRo
  have hwpKissat : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      b0 b1 (zeroByteArray workCap) :=
    UnivModeVRootedCbSafeKissat.bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  refine ⟨fnPtr, RfRo, hmRo, hΨNb _ _ _ _ _ _ _
    ⟨bvSolveVerifiedBin, List.mem_cons_self, rfl, rfl, hAddr, ?_⟩⟩
  have hNoWrap3 : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
      (pw, (zeroByteArray workCap).data.toList)] := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [zeroByteArray] <;> omega
  refine ⟨b0, b1, workCap, hwpKissat, _, rfl, rfl, rfl, hp0, hp1, hpw0,
    by omega, hfit, hwLe, hNoWrap3,
    by dsimp only [Fbuf, RtMeta, Ff, bytes] at hm3z ⊢; framecalc using hm3z, fun m4 hm4 => ?_⟩
  have hmgW := sf_region_merge (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
    (by fperm hm4)
  rw [Nat.add_sub_of_le hwcLe2] at hmgW
  refine ⟨rgs3, ((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2,
    region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf, ?_⟩
  rw [ite_eq_right hpw0]
  refine ⟨cap2, AllocMap.insert_self _ _ _,
    by dsimp only [Fbuf, RtMeta, Ff]; framecalc using hmgW, fun rgs4 m5 _ hm5 => ?_⟩
  rw [hEraseIns ((w.live.insert p0 cap0).insert p1 cap1) pw cap2 hlv2] at hm5
  exact hFreeB1B0 rgs4 m5 (by framecalc using hm5) _ fun m7 hm7 =>
    hOk (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1 workCap
      hwpKissat).toBitVec m7 hm7

/-- **MR 128 4-Arg NativeBin Runner (`plug_nb4RunBin_mr128`):**
discharges `lkSfNbRunBinSpec` over `LkTwoZoneExtInv + LkAlgHeapInvLe + LkHeapMpzBoundWfOnReach`! -/
theorem plug_nb4RunBin_mr128 {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt wctx nctx trBuf tbl fnPtr b0N b1N u64H : BitVec 64} {u64E : LkExpr}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hFr : LkExtFramed ext
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 (nctx + 24#64) tbl ⋆ cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F))
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hu64 : LiveExprIn H u64H u64E) (hRu64 : HeapReach H (rcSupp R) u64H)
    (hu64G : lkDataIsGround u64E.data = true)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 (nctx + 72#64) u64H ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ H' v0' v1' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R → LkHeapMpzBoundWfOnReach H' (rcSupp R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE H' m' (outExpr : LkExpr), outE ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (rcAdd1 R outE) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (rcAdd1 R outE)) →
      LiveExprIn H' outE outExpr → lkDataIsGround outExpr.data = true →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 (nctx + 72#64) u64H ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfNbRunBinSpec ro Ψ
        (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
        (lkSfNbMkU64ExprSpec lkNatFromU64Spec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkExprMkAppExtSpec)) (rt, wctx, nctx, ()) Q m := by
  dsimp only [lkCps, lkSfNbRunBinSpec]
  refine ⟨trBuf, tbl, 0#64, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, _, by framecalc using hm, ?_⟩
  have hExec := plug_nbExecRaw_mr128 (tbl := tbl) (nctx := nctx) (trBuf := trBuf) (m := m)
    (F := cell64 (nctx + 72#64) u64H ⋆ F)
    (K_oom := fun v0' v1' m' => sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (K_ok := fun rc m7 =>
      ∃ (u64H' : BitVec 64) (Ru : Mem 64 → Prop), (cell64 (nctx + 72#64) u64H' ⋆ Ru) m7 ∧
        lkCps (lkSfNbMkU64ExprSpec lkNatFromU64Spec
          (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
          lkIncSpec lkExprMkAppExtSpec) (rt, u64H', rc, ()) (fun (outE, ()) m8 =>
          if outE = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
          else Q (outE, ()) m8) m7)
    hΨNb hAddr hfit hwLe hSt
    hn0 hn1 hEnc0 hEnc1 (by fperm hm)
    (fun v0' v1' m' hm' => hOom H v0' v1' m' (LkHeapLeOn.refl _ _) hSt hB (by fperm hm'))
    fun rc m7 hm7 => by
      refine ⟨u64H, _, by framecalc using hm7, ?_⟩
      refine plug_mkU64Expr_mr128
        (F := cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆
          cell64 (nctx + 72#64) u64H ⋆ F)
        (fun q c hq mx hmx => hFr q c hq mx (by fperm hmx))
        hSt hB hu64 hRu64 (by fperm hm7) fun outE H' m8 hle' hSt' hB' hm8 hout => ?_
      dsimp only
      by_cases ho0 : outE = 0#64
      · rw [ite_eq_left ho0]; subst ho0; rw [ite_eq_left rfl] at hSt' hB'
        exact hOom H' _ _ m8 hle' hSt' hB' (by fperm hm8)
      · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt' hB'
        exact hOk outE H' m8 _ ho0 hle' hSt' hB' (hout ho0)
          (lkDataIsGround_app hu64G (lkDataIsGround_lit _)) (by fperm hm8)
  -- Strip existential wrappers in `K_oom`
  refine lkCps_mono pn_allocCopyBufSafe_mono hExec fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : b0Raw = 0#64
  · rw [ite_eq_left h0] at h1 ⊢; exact h1.choose_spec
  rw [ite_eq_right h0] at h1 ⊢
  rcases h1 with ⟨b1N', R1, hm1, h2⟩
  refine ⟨b1N', R1, hm1, lkCps_mono pn_allocCopyBufSafe_mono h2 fun ⟨b1Raw, ⟨⟩⟩ m2 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases h10 : b1Raw = 0#64
  · rw [ite_eq_left h10] at h3 ⊢
    exact lkCps_mono UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2 h3 fun _ _ hx => hx.choose_spec
  rw [ite_eq_right h10] at h3 ⊢; exact h3

private theorem pn_ro_sep_to_roLoadMem {P Rro : Mem 64 → Prop} {roMem m : Mem 64}
    (hRo : (P ⋆ Rro) roMem) (hDisj : m.inter roMem = ∅) :
    ∃ R, (P ⋆ R) (roLoadMem roMem m) := by
  have hd : roMem.inter m = ∅ := by
    apply Std.ExtHashMap.ext_getElem?; intro k
    have h := congrArg (fun mp => mp[k]?) hDisj
    simp only [Std.ExtHashMap.inter_eq, Std.ExtHashMap.getElem?_inter,
      Std.ExtHashMap.getElem?_empty] at h ⊢
    by_cases hr : k ∈ roMem
    · by_cases hm : k ∈ m
      · rw [ite_eq_left hr, Std.ExtHashMap.getElem?_eq_some_getElem hm] at h; cases h
      · rw [ite_eq_right hm]
    · rw [Std.ExtHashMap.getElem?_eq_none hr]; split <;> rfl
  have h1 := sep_iff.mpr ⟨roMem, m, rfl, hd, hRo, rfl⟩
  exact ⟨Rro ⋆ Eq m, by unfold roLoadMem; fperm h1⟩

/-- `.rodata`-table counterpart of `plug_nbExecRaw_mr128`: reads `cell64 (tbl + 16) fnPtr` directly
from `ro.mem` via RO-disjoint `S_allocCp` & `S_allocWork` (zero table bytes in mutable `m`)! -/
theorem plug_nbExecRaw_ro_mr128 {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt tbl nctx trBuf fnPtr b0N b1N : BitVec 64} {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {K_oom : BitVec 64 → BitVec 64 → Mem 64 → Prop} {K_ok : BitVec 64 → Mem 64 → Prop}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hCellRo : ∃ Rro, (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ Rro) ro.mem)
    (hDisjRo : m.inter ro.mem = ∅)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hSt : LkAlgHeapInvLe M H R)
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ v0' v1' m',
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → K_oom v0' v1' m')
    (hOk : ∀ (rc : BitVec 64) (m' : Mem 64),
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → K_ok rc m') :
    let S_ac : Spec [i64, i64, i64] [i64] := fun args m0 Q0 X0 =>
      m0.inter ro.mem = ∅ ∧
      lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
        args m0 (fun r m1 => m1.inter ro.mem = ∅ → Q0 r m1) X0
    let S_aw : Spec [i64, i64] [i64] := fun args m0 Q0 X0 =>
      m0.inter ro.mem = ∅ ∧
      lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
        args m0 (fun r m1 => m1.inter ro.mem = ∅ → Q0 r m1) X0
    lkCps S_ac (rt, b0N, trBuf + 24#64, ()) (fun (b0Raw, ()) m1 =>
      if b0Raw = 0#64 then ∃ v0', K_oom v0' (BitVec.ofNat 64 b1.size) m1
      else ∃ (b1N' : BitVec 64) (R1 : Mem 64 → Prop), (cell64 (trBuf + 16#64) b1N' ⋆ R1) m1 ∧
        lkCps S_ac (rt, b1N', trBuf + 32#64, ()) (fun (b1Raw, ()) m2 =>
          if b1Raw = 0#64 then
            lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m3 =>
              ∃ v1', K_oom (BitVec.ofNat 64 b0.size) v1' m3) m2
          else lkCps S_aw (rt, BitVec.ofNat 64 workCap, ()) (fun (workRaw, ()) m3 =>
            if workRaw = 0#64 then
              lkCps c0MheapFreeSpec (rt, b1Raw, ()) (fun () m4 =>
              lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m5 =>
                K_oom (BitVec.ofNat 64 b0.size) (BitVec.ofNat 64 b1.size) m5) m4) m3
            else ∃ (fnPtr' : BitVec 64) (Rf : Mem 64 → Prop),
              (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr' ⋆ Rf) (roLoadMem ro.mem m3) ∧
              Ψ fnPtr' qbe3Sig [i64]
                (b0Raw, BitVec.ofNat 64 b0.size, b1Raw, BitVec.ofNat 64 b1.size,
                 workRaw, BitVec.ofNat 64 workCap, ()) m3
                (fun (rc, ()) m4 =>
                  lkCps c0MheapFreeSpec (rt, workRaw, ()) (fun () m5 =>
                  lkCps c0MheapFreeSpec (rt, b1Raw, ()) (fun () m6 =>
                  lkCps c0MheapFreeSpec (rt, b0Raw, ()) (fun () m7 =>
                    K_ok rc m7) m6) m5) m4)
                (fun _ _ _ _ => False)) m2) m1) m := by
  obtain ⟨Rro, hmCellRo⟩ := hCellRo
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hSt (by fperm hm)
  let RtMeta : Mem 64 → Prop :=
    lkRtMetaMem rt w.rm ⋆ lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆
    lkHeapObjsMem LkHeapMap.empty []
  have hmUnp : (MultiHeapInv rt w.regs w.live ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
      RtMeta ⋆ F) m := by
    dsimp only [RtMeta]; framecalc using hmSp
  have hRepack : ∀ rgs' v0' v1' m',
      (MultiHeapInv rt rgs' w.live ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
       RtMeta ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' := fun rgs' v0' v1' m' hm' => by
    have h1 := hRepackSp rgs'
      (cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m'
      (by dsimp only [RtMeta] at hm'; framecalc using hm')
    fperm h1
  have hQbeLt : qbe3MaxBytes < 2 ^ 64 := by decide
  have hwToNat : (BitVec.ofNat 64 workCap).toNat = workCap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hEraseIns : ∀ (lv : AllocMap) (p : BitVec 64) (c : Nat), lv p = none →
      AllocMap.erase (lv.insert p c) p = lv := fun lv p c h => by
    funext q; by_cases hq : q = p
    · subst hq; simp [AllocMap.erase, h]
    · simp [AllocMap.erase, AllocMap.insert, hq]
  refine ⟨hDisjRo, ?_⟩
  refine pn_allocCopyBuf_mObj
    (Rf := cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ F)
    (by omega) hEnc0 hRoOk hBad hn0 (by fperm hmUnp)
    (fun rgs' v0' m1 _ hm1 _ => by
      dsimp only; rw [ite_eq_left rfl]
      exact ⟨v0', hOom v0' (BitVec.ofNat 64 b1.size) m1
        (hRepack rgs' v0' (BitVec.ofNat 64 b1.size) m1 (by fperm hm1))⟩)
    fun p0 cap0 rgs1 m1 _ hp0 hle0 hnw0 hlv0 hm1 hDisj1 => ?_
  dsimp only; rw [ite_eq_right hp0]
  refine ⟨b1N, _, by framecalc using hm1, hDisj1, ?_⟩
  refine pn_allocCopyBuf_mObj
    (Rf := bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
      cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
      cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
      cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
      cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ F)
    (by omega) hEnc1 hRoOk hBad hn1 (by fperm hm1)
    (fun rgs2 v1' m2 _ hm2 _ => by
      dsimp only; rw [ite_eq_left rfl]
      have hrg0 : (region p0 b0.size ⋆
          (MultiHeapInv rt rgs2 (w.live.insert p0 cap0) ⋆
           cell64 (trBuf + 32#64) v1' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
           region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ F)) m2 :=
        sep_mono (P := bytes p0 b0.data.toList)
          (fun _ h => ⟨b0.data.toList, by rw [Array.length_toList]; rfl, h.symm⟩)
          (by fperm hm2)
      have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
        (by fperm hrg0)
      rw [Nat.add_sub_of_le hle0] at hmg0
      refine ⟨rgs2, w.live.insert p0 cap0,
        cell64 (trBuf + 32#64) v1' ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆
        cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
        cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
        cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
        cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ RtMeta ⋆ F, ?_⟩; rw [ite_eq_right hp0]
      refine ⟨cap0, AllocMap.insert_self _ _ _, by fperm hmg0, fun rgs3 m3 _ hm3 => ?_⟩
      rw [hEraseIns w.live p0 cap0 hlv0] at hm3
      exact ⟨v1', hOom (BitVec.ofNat 64 b0.size) v1' m3
        (hRepack rgs3 (BitVec.ofNat 64 b0.size) v1' m3 (by fperm hm3))⟩)
    fun p1 cap1 rgs2 m2 _ hp1 hle1 hnw1 hlv1 hm2 hDisj2 => ?_
  dsimp only; rw [ite_eq_right hp1]
  let Fbuf : Mem 64 → Prop :=
    cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
    cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
    cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
    cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
    cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ Eq mObjOk ⋆ Eq mObjBad ⋆ RtMeta ⋆ F
  have hFreeB1B0 : ∀ rgsX mX,
      (MultiHeapInv rt rgsX ((w.live.insert p0 cap0).insert p1 cap1) ⋆
       region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
       region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) mX →
      ∀ (K2 : Mem 64 → Prop),
        (∀ mY, (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
          cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
          cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
          cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
          cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
          cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) mY → K2 mY) →
        lkCps c0MheapFreeSpec (rt, p1, ()) (fun _ mA =>
          lkCps c0MheapFreeSpec (rt, p0, ()) (fun _ mB => K2 mB) mA) mX := by
    intro rgsX mX hmX K2 hK2
    have hmg1 := sf_region_merge (a := p1) (n₁ := b1.size) (n₂ := cap1 - b1.size) (by omega)
      (by fperm hmX)
    rw [Nat.add_sub_of_le hle1] at hmg1
    refine ⟨rgsX, (w.live.insert p0 cap0).insert p1 cap1,
      region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆ Fbuf, ?_⟩
    rw [ite_eq_right hp1]
    refine ⟨cap1, AllocMap.insert_self _ _ _, by framecalc using hmg1, fun rgsA mA _ hmA => ?_⟩
    rw [hEraseIns (w.live.insert p0 cap0) p1 cap1 hlv1] at hmA
    have hmg0 := sf_region_merge (a := p0) (n₁ := b0.size) (n₂ := cap0 - b0.size) (by omega)
      (by fperm hmA)
    rw [Nat.add_sub_of_le hle0] at hmg0
    refine ⟨rgsA, w.live.insert p0 cap0, Fbuf, ?_⟩; rw [ite_eq_right hp0]
    refine ⟨cap0, AllocMap.insert_self _ _ _, by framecalc using hmg0, fun rgsB mB _ hmB => ?_⟩
    rw [hEraseIns w.live p0 cap0 hlv0] at hmB
    exact hK2 mB (hRepack rgsB _ _ mB (by dsimp only [Fbuf] at hmB; framecalc using hmB))
  refine ⟨hDisj2, ?_⟩
  dsimp only [lkSfNbAllocZeroWorkSpec, lkCps]
  let capW : BitVec 64 := if (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap)
    then BitVec.ofNat 64 workCap else 1#64
  have hcapWLe : workCap ≤ capW.toNat := by
    dsimp only [capW]; by_cases h0 : (0#64 : BitVec 64).ult (BitVec.ofNat 64 workCap) = true
    · rw [ite_eq_left h0, hwToNat]; exact Nat.le_refl _
    · rw [ite_eq_right h0]; simp only [BitVec.ult, decide_eq_true_eq, hwToNat] at h0
      rw [show (0#64 : BitVec 64).toNat = 0 from rfl] at h0
      rw [show (1#64 : BitVec 64).toNat = 1 from rfl]; omega
  refine ⟨rgs2, (w.live.insert p0 cap0).insert p1 cap1,
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by dsimp only [Fbuf]; fperm hm2, fun pw m3 hresW => ?_⟩
  rcases hresW with ⟨rfl, _, hm3⟩ |
      ⟨rgs3, cap2, _, hpw0, _, hcap2Ge, _, _, _, hnw2, hlv2, hm3⟩
  · dsimp only; rw [ite_eq_left rfl]; intro _
    have hm3r : (MultiHeapInv rt rgs2 ((w.live.insert p0 cap0).insert p1 cap1) ⋆
        region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
        region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf) m3 := by
      have h0 := sep_mono (P := bytes p0 b0.data.toList) (P' := region p0 b0.size)
        (fun _ h => ⟨b0.data.toList, by simp, h.symm⟩) (by fperm hm3)
      have h1 := sep_mono (P := bytes p1 b1.data.toList) (P' := region p1 b1.size)
        (fun _ h => ⟨b1.data.toList, by simp, h.symm⟩) (by fperm h0)
      fperm h1
    exact hFreeB1B0 rgs2 m3 hm3r _ fun mY hmY => hOom _ _ mY hmY
  dsimp only; rw [ite_eq_right hpw0]
  have hwcLe2 : workCap ≤ cap2 := Nat.le_trans hcapWLe hcap2Ge
  have hspW := sf_region_split (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
    (by rw [Nat.add_sub_of_le hwcLe2]; fperm hm3)
  dsimp only [lkSfNbZeroBytesSpec]
  refine ⟨MultiHeapInv rt rgs3 (((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2) ⋆
    region (pw + BitVec.ofNat 64 workCap) (cap2 - workCap) ⋆
    bytes p0 b0.data.toList ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    bytes p1 b1.data.toList ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf,
    by omega, by rw [hwToNat]; fperm hspW, fun m3z hm3z hDisj3 => ?_⟩
  have hzb : bytes pw (List.replicate (BitVec.ofNat 64 workCap).toNat 0) =
      bytes pw (zeroByteArray workCap).data.toList := by
    rw [hwToNat]; simp [zeroByteArray]
  rw [hzb] at hm3z
  rw [ite_eq_right hpw0]
  obtain ⟨RfRo, hmRo⟩ := pn_ro_sep_to_roLoadMem hmCellRo hDisj3
  have hwpKissat : Qbe3WpSingleton bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn
      b0 b1 (zeroByteArray workCap) :=
    UnivModeVRootedCbSafeKissat.bvSolve_universal_qbe3WpSingleton b0 b1 workCap hfit
  refine ⟨fnPtr, RfRo, hmRo, hΨNb _ _ _ _ _ _ _
    ⟨bvSolveVerifiedBin, List.mem_cons_self, rfl, rfl, hAddr, ?_⟩⟩
  have hNoWrap3 : ArenaNoWrap [(p0, b0.data.toList), (p1, b1.data.toList),
      (pw, (zeroByteArray workCap).data.toList)] := by
    intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> simp [zeroByteArray] <;> omega
  refine ⟨b0, b1, workCap, hwpKissat, _, rfl, rfl, rfl, hp0, hp1, hpw0,
    by omega, hfit, hwLe, hNoWrap3,
    by dsimp only [Fbuf, RtMeta, bytes] at hm3z ⊢; framecalc using hm3z, fun m4 hm4 => ?_⟩
  have hmgW := sf_region_merge (a := pw) (n₁ := workCap) (n₂ := cap2 - workCap) (by omega)
    (by fperm hm4)
  rw [Nat.add_sub_of_le hwcLe2] at hmgW
  refine ⟨rgs3, ((w.live.insert p0 cap0).insert p1 cap1).insert pw cap2,
    region p0 b0.size ⋆ region (p0 + BitVec.ofNat 64 b0.size) (cap0 - b0.size) ⋆
    region p1 b1.size ⋆ region (p1 + BitVec.ofNat 64 b1.size) (cap1 - b1.size) ⋆ Fbuf, ?_⟩
  rw [ite_eq_right hpw0]
  refine ⟨cap2, AllocMap.insert_self _ _ _,
    by dsimp only [Fbuf, RtMeta]; framecalc using hmgW, fun rgs4 m5 _ hm5 => ?_⟩
  rw [hEraseIns ((w.live.insert p0 cap0).insert p1 cap1) pw cap2 hlv2] at hm5
  exact hFreeB1B0 rgs4 m5 (by framecalc using hm5) _ fun m7 hm7 =>
    hOk (evalNativeBinRc bvSolveVerifiedBin.unit.mod bvSolveVerifiedBin.fn b0 b1 workCap
      hwpKissat).toBitVec m7 hm7

/-- `.rodata`-table counterpart of `plug_nb5RunBin_mr128`: reads `cell64 (tbl + 16) fnPtr` directly
from `ro.mem` via RO-disjoint `S_allocCp` & `S_allocWork` (zero table bytes in mutable `m`)! -/
theorem plug_nb5RunBin_ro_mr128 {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt wctx nctx trBuf tbl fnPtr b0N b1N : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hCellRo : ∃ Rro, (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ Rro) ro.mem)
    (hDisjRo : m.inter ro.mem = ∅)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hFr : LkExtFramed ext
      (cell64 (nctx + 40#64) trBuf ⋆
       cell64 (nctx + 24#64) tbl ⋆ cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆
       cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F))
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ H' v0' v1' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R → LkHeapMpzBoundWfOnReach H' (rcSupp R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE H' m' (outExpr : LkExpr), outE ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (rcAdd1 R outE) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (rcAdd1 R outE)) →
      LiveExprIn H' outE outExpr → lkDataIsGround outExpr.data = true →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    let S_ac : Spec [i64, i64, i64] [i64] := fun args m0 Q0 X0 =>
      m0.inter ro.mem = ∅ ∧
      lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
        args m0 (fun r m1 => m1.inter ro.mem = ∅ → Q0 r m1) X0
    let S_aw : Spec [i64, i64] [i64] := fun args m0 Q0 X0 =>
      m0.inter ro.mem = ∅ ∧
      lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec
        args m0 (fun r m1 => m1.inter ro.mem = ∅ → Q0 r m1) X0
    lkCps (lkSfV2Nb5RunBinSpec ro Ψ S_ac S_aw c0MheapFreeSpec
        lkNatFromU64Spec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
      (rt, wctx, nctx, ()) Q m := by
  dsimp only [lkCps, lkSfV2Nb5RunBinSpec]
  refine ⟨trBuf, tbl, 0#64, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, _, by framecalc using hm, ?_⟩
  have hExec := plug_nbExecRaw_ro_mr128 (F := F)
    (K_oom := fun v0' v1' m' => sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (K_ok := fun rc m7 =>
      lkCps lkNatFromU64Spec (rt, rc, ()) (fun (rcNat, ()) m8 =>
        if rcNat = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
        else lkCps (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
            (rt, rcNat, ()) (fun (outE, ()) m9 =>
          if outE = 0#64 then sfPropOomToWctx wctx 15#32 m9 fun m10 => Q (0#64, ()) m10
          else Q (outE, ()) m9) m8) m7)
    hΨNb hAddr hCellRo hDisjRo hfit hwLe hSt hn0 hn1 hEnc0 hEnc1 hm
    (fun v0' v1' m' hm' => hOom H v0' v1' m' (LkHeapLeOn.refl _ _) hSt hB hm')
    fun rc m7 hm7 => by
      refine plug_natFromU64_mr128
        hSt hB (by fperm hm7) fun rcNat H1 m8 hle1 hSt1 hB1 hm8 hrcNat => ?_
      dsimp only
      by_cases hrn0 : rcNat = 0#64
      · rw [ite_eq_left hrn0]; subst hrn0; rw [ite_eq_left rfl] at hSt1 hB1
        exact hOom H1 _ _ m8 hle1 hSt1 hB1 (by fperm hm8)
      rw [ite_eq_right hrn0]; rw [ite_eq_right hrn0] at hSt1 hB1
      refine plug_mkNatLit_mr128 (fun q c hq mx hmx => hFr q c hq mx (by fperm hmx))
        hSt1 hB1 (hrcNat hrn0) hm8 fun outE H2 m9 hle2 hSt2 hB2 hm9 hout => ?_
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := pn_heapLeOn_trans hle1 hle2
      dsimp only
      by_cases ho0 : outE = 0#64
      · rw [ite_eq_left ho0]; subst ho0; rw [ite_eq_left rfl] at hSt2 hB2
        exact hOom H2 _ _ m9 hle02 hSt2 hB2 (by fperm hm9)
      · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt2 hB2
        exact hOk outE H2 m9 _ ho0 hle02 hSt2 hB2 (hout ho0).2 (lkDataIsGround_lit _)
          (by fperm hm9)
  have hAcRoM : SpecMono (fun args m0 Q0 X0 => m0.inter ro.mem = ∅ ∧
      lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec
        args m0 (fun r m1 => m1.inter ro.mem = ∅ → Q0 r m1) X0) :=
    fun args m0 _ _ X1 X2 ⟨hd, hs⟩ hi =>
      ⟨hd, pn_allocCopyBufSafe_mono args m0 _ _ X1 X2 hs fun r m1 h h1 => hi r m1 (h h1)⟩
  refine lkCps_mono hAcRoM hExec fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : b0Raw = 0#64
  · rw [ite_eq_left h0] at h1 ⊢; exact h1.choose_spec
  rw [ite_eq_right h0] at h1 ⊢
  rcases h1 with ⟨b1N', R1, hm1, h2⟩
  refine ⟨b1N', R1, hm1, lkCps_mono hAcRoM h2 fun ⟨b1Raw, ⟨⟩⟩ m2 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases h10 : b1Raw = 0#64
  · rw [ite_eq_left h10] at h3 ⊢
    exact lkCps_mono UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2 h3 fun _ _ hx => hx.choose_spec
  rw [ite_eq_right h10] at h3 ⊢; exact h3

/-- **MR 128 5-Arg NativeBin Runner (`plug_nb5RunBin_mr128`):**
discharges `lkSfV2Nb5RunBinSpec` over `LkTwoZoneExtInv + LkAlgHeapInvLe + LkHeapMpzBoundWfOnReach`!
-/
theorem plug_nb5RunBin_mr128 {M : Nat} {ro : RoState} {Ψ : CodeSpecEnv}
    {rt wctx nctx trBuf tbl fnPtr b0N b1N : BitVec 64}
    {b0 b1 : ByteArray} {workCap n0 n1 : Nat}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {ext : AllocMap} {F : Mem 64 → Prop}
    {m : Mem 64} {Q : Post [i64]}
    (hΨNb : ∀ p a b xs m Q X, lkSfNativeBinsCodeSpec ro [bvSolveVerifiedBin] p a b xs m Q X →
      Ψ p a b xs m Q X)
    (hAddr : ro.codeAddr bvSolveVerifiedBin.fn = some fnPtr)
    (hfit : b0.size + b1.size + workCap ≤ qbe3MaxBytes)
    (hwLe : workCap ≤ bvSolveVerifiedBin.maxWorkCap)
    (hSt : LkAlgHeapInvLe M H R) (hB : LkHeapMpzBoundWfOnReach H (rcSupp R))
    (hFr : LkExtFramed ext
      (cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆ cell64 (nctx + 40#64) trBuf ⋆
       cell64 (nctx + 24#64) tbl ⋆ cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆
       cell64 (trBuf + 16#64) b1N ⋆ cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F))
    (hn0 : LiveNatIn H b0N n0) (hn1 : LiveNatIn H b1N n1)
    (hEnc0 : encodeBytesU8 b0.data.toList = n0) (hEnc1 : encodeBytesU8 b1.data.toList = n1)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
           cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
           cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
           cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
           cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
           cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
           cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m)
    (hOom : ∀ H' v0' v1' m', LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' R → LkHeapMpzBoundWfOnReach H' (rcSupp R) →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) v0' ⋆ cell64 (trBuf + 32#64) v1' ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' →
      sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (hOk : ∀ outE H' m' (outExpr : LkExpr), outE ≠ 0#64 →
      LkHeapLeOn (HeapReach H (rcSupp R)) H H' →
      LkAlgHeapInvLe M H' (rcAdd1 R outE) →
      LkHeapMpzBoundWfOnReach H' (rcSupp (rcAdd1 R outE)) →
      LiveExprIn H' outE outExpr → lkDataIsGround outExpr.data = true →
      (LkTwoZoneExtInv rt H' LkPersistMap.empty ext ⋆
       cell64 (tbl + 0#64 * 40#64 + 16#64) fnPtr ⋆
       cell64 (nctx + 40#64) trBuf ⋆ cell64 (nctx + 24#64) tbl ⋆
       cell64 trBuf 0#64 ⋆ cell64 (trBuf + 8#64) b0N ⋆ cell64 (trBuf + 16#64) b1N ⋆
       cell64 (trBuf + 24#64) (BitVec.ofNat 64 b0.size) ⋆
       cell64 (trBuf + 32#64) (BitVec.ofNat 64 b1.size) ⋆
       cell64 (trBuf + 40#64) (BitVec.ofNat 64 workCap) ⋆ F) m' → Q (outE, ()) m') :
    lkCps (lkSfV2Nb5RunBinSpec ro Ψ
        (lkSfNbAllocCopyBufSpec c0MheapMallocSpec c0MheapFreeSpec lkRoSizedBytesCopySafeSpec)
        (lkSfNbAllocZeroWorkSpec c0MheapMallocSpec lkSfNbZeroBytesSpec) c0MheapFreeSpec
        lkNatFromU64Spec (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec))
      (rt, wctx, nctx, ()) Q m := by
  dsimp only [lkCps, lkSfV2Nb5RunBinSpec]
  refine ⟨trBuf, tbl, 0#64, b0N, BitVec.ofNat 64 b0.size, BitVec.ofNat 64 b1.size,
    BitVec.ofNat 64 workCap, _, by framecalc using hm, ?_⟩
  have hExec := plug_nbExecRaw_mr128 (F := F)
    (K_oom := fun v0' v1' m' => sfPropOomToWctx wctx 15#32 m' fun m'' => Q (0#64, ()) m'')
    (K_ok := fun rc m7 =>
      lkCps lkNatFromU64Spec (rt, rc, ()) (fun (rcNat, ()) m8 =>
        if rcNat = 0#64 then sfPropOomToWctx wctx 15#32 m8 fun m9 => Q (0#64, ()) m9
        else lkCps (lkCpp0MkNatLitExprSpec (lkLitMkExtSpec 0) lkExprMkLitExtSpec)
            (rt, rcNat, ()) (fun (outE, ()) m9 =>
          if outE = 0#64 then sfPropOomToWctx wctx 15#32 m9 fun m10 => Q (0#64, ()) m10
          else Q (outE, ()) m9) m8) m7)
    hΨNb hAddr hfit hwLe hSt hn0 hn1 hEnc0 hEnc1 hm
    (fun v0' v1' m' hm' => hOom H v0' v1' m' (LkHeapLeOn.refl _ _) hSt hB hm')
    fun rc m7 hm7 => by
      refine plug_natFromU64_mr128
        hSt hB (by fperm hm7) fun rcNat H1 m8 hle1 hSt1 hB1 hm8 hrcNat => ?_
      dsimp only
      by_cases hrn0 : rcNat = 0#64
      · rw [ite_eq_left hrn0]; subst hrn0; rw [ite_eq_left rfl] at hSt1 hB1
        exact hOom H1 _ _ m8 hle1 hSt1 hB1 (by fperm hm8)
      rw [ite_eq_right hrn0]; rw [ite_eq_right hrn0] at hSt1 hB1
      refine plug_mkNatLit_mr128 (fun q c hq mx hmx => hFr q c hq mx (by fperm hmx))
        hSt1 hB1 (hrcNat hrn0) hm8 fun outE H2 m9 hle2 hSt2 hB2 hm9 hout => ?_
      have hle02 : LkHeapLeOn (HeapReach H (rcSupp R)) H H2 := pn_heapLeOn_trans hle1 hle2
      dsimp only
      by_cases ho0 : outE = 0#64
      · rw [ite_eq_left ho0]; subst ho0; rw [ite_eq_left rfl] at hSt2 hB2
        exact hOom H2 _ _ m9 hle02 hSt2 hB2 (by fperm hm9)
      · rw [ite_eq_right ho0]; rw [ite_eq_right ho0] at hSt2 hB2
        exact hOk outE H2 m9 _ ho0 hle02 hSt2 hB2 (hout ho0).2 (lkDataIsGround_lit _)
          (by fperm hm9)
  refine lkCps_mono pn_allocCopyBufSafe_mono hExec fun ⟨b0Raw, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : b0Raw = 0#64
  · rw [ite_eq_left h0] at h1 ⊢; exact h1.choose_spec
  rw [ite_eq_right h0] at h1 ⊢
  rcases h1 with ⟨b1N', R1, hm1, h2⟩
  refine ⟨b1N', R1, hm1, lkCps_mono pn_allocCopyBufSafe_mono h2 fun ⟨b1Raw, ⟨⟩⟩ m2 h3 => ?_⟩
  dsimp only at h3 ⊢
  by_cases h10 : b1Raw = 0#64
  · rw [ite_eq_left h10] at h3 ⊢
    exact lkCps_mono UnivArenaDriverWpBase.c0MheapFreeSpec_mono_d2 h3 fun _ _ hx => hx.choose_spec
  rw [ite_eq_right h10] at h3 ⊢; exact h3

/-- **Depth-Free 4-Arg NativeBin Recognizer (`plug_nb4Recognize_noDepth`):**
discharges `lkSfNbRecognizeTriggerSpec ro ...` with safe-miss MPZ guards over `LkTwoZoneExtInv`
with ZERO `roExprNamesDepthOk` requirement, returning `HeapReach` for `(b0N, b1N, proofE)`! -/
theorem plug_nb4Recognize_noDepth {M : Nat} {ro : RoState} {bins : List VerifiedNativeBin}
    {rt e tbl trBuf : BitVec 64} {eE : LkExpr} {trW : List (BitVec 64)}
    {H : LkHeapMap} {R : BitVec 64 → Nat} {S : BitVec 64 → Prop} {ext : AllocMap}
    {F : Mem 64 → Prop} {m : Mem 64} {Q : Post [i32]}
    (htrL : trW.length = 7)
    (hSt : LkAlgHeapInvLe M H R)
    (hE : LiveExprIn H e eE) (hRE : HeapReach H S e)
    (hm : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      SfNativeBinTableMem ro bins tbl ⋆ array64 trBuf trW ⋆ F) m)
    (hFail : ∀ (trW' : List (BitVec 64)) (m' : Mem 64), trW'.length = 7 →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
        SfNativeBinTableMem ro bins tbl ⋆ array64 trBuf trW' ⋆ F) m' → Q (0#32, ()) m')
    (hHit : ∀ (i : Nat) (hi : i < bins.length) (b0N b1N proofE : BitVec 64)
       (b0 b1 : ByteArray) (workCap n0 n1 : Nat) (proofExpr : LkExpr) (m' : Mem 64),
       let bin := bins[i]'hi
       b0.size + b1.size + workCap ≤ qbe3MaxBytes → workCap ≤ bin.maxWorkCap →
       LiveNatIn H b0N n0 → LiveNatIn H b1N n1 →
       HeapReach H S b0N → HeapReach H S b1N →
       encodeBytesU8 b0.data.toList = n0 → encodeBytesU8 b1.data.toList = n1 →
       LiveExprIn H proofE proofExpr → HeapReach H S proofE →
       (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ SfNativeBinTableMem ro bins tbl ⋆
        array64 trBuf [BitVec.ofNat 64 i, b0N, b1N, BitVec.ofNat 64 b0.size,
          BitVec.ofNat 64 b1.size, BitVec.ofNat 64 workCap, proofE] ⋆ F) m' →
       Q (1#32, ()) m') :
    lkCps (lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
        lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro)
        (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
          lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec))
      (e, tbl, BitVec.ofNat 64 bins.length, trBuf, ()) Q m := by
  obtain ⟨mTbl, mRemT, huT, hdT, ⟨hLenLe, entries, hEntL, hEntOk, hmTbl⟩, hmRemT⟩ :=
    sep_iff.mp (by fperm hm : (SfNativeBinTableMem ro bins tbl ⋆ _) m)
  have hmT0 : (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆
      array64 trBuf trW ⋆ Eq mTbl ⋆ F) m := by
    have h1 := sep_iff.mpr ⟨mTbl, mRemT, huT, hdT, rfl, hmRemT⟩; fperm h1
  obtain ⟨w, mObjOk, mObjBad, hRoOk, hBad, hmSp, hRepackSp⟩ :=
    plug_twoZoneExt_split_goodMpz hSt (by fperm hmT0)
  rcases trW with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | ⟨w6, _ | _⟩⟩⟩⟩⟩⟩⟩ <;>
    try (simp at htrL)
  have hBack : ∀ (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (m' : Mem 64),
      (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mTbl ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆
       cell64 (trBuf + 16#64) a2 ⋆ cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆
       cell64 (trBuf + 40#64) a5 ⋆ cell64 (trBuf + 48#64) a6 ⋆
       MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F) m' →
      (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ SfNativeBinTableMem ro bins tbl ⋆
        array64 trBuf [a0, a1, a2, a3, a4, a5, a6] ⋆ F) m' := fun a0 a1 a2 a3 a4 a5 a6 m' hm' => by
    have h := hRepackSp w.regs
      (array64 trBuf [a0, a1, a2, a3, a4, a5, a6] ⋆ Eq mTbl ⋆ F) m'
      (by simp only [array64, sep_emp, BitVec.add_assoc]; framecalc using hm')
    have h2 := sep_mono (P := Eq mTbl)
      (P' := SfNativeBinTableMem ro bins tbl)
      (fun _ hx => hx ▸ ⟨hLenLe, entries, hEntL, hEntOk, hmTbl⟩) (by fperm h : (Eq mTbl ⋆ _) m')
    fperm h2
  have hm0 : (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mTbl ⋆ cell64 trBuf w0 ⋆ cell64 (trBuf + 8#64) w1 ⋆
      cell64 (trBuf + 16#64) w2 ⋆ cell64 (trBuf + 24#64) w3 ⋆ cell64 (trBuf + 32#64) w4 ⋆
      cell64 (trBuf + 40#64) w5 ⋆ cell64 (trBuf + 48#64) w6 ⋆
      (MultiHeapInv rt w.regs w.live ⋆ lkRtMetaMem rt w.rm ⋆
       lkDelStackMem w.rm [] w.dsRest w.dsCapBytes ⋆ lkHeapObjsMem LkHeapMap.empty [] ⋆ F)) m := by
    simp only [array64, sep_emp, BitVec.add_assoc] at hmSp; framecalc using hmSp
  revert hm0
  suffices hCore : ∀ (Ftail : Mem 64 → Prop),
      (∀ (a0 a1 a2 a3 a4 a5 a6 : BitVec 64) (m' : Mem 64),
        (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mTbl ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆
         cell64 (trBuf + 16#64) a2 ⋆ cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆
         cell64 (trBuf + 40#64) a5 ⋆ cell64 (trBuf + 48#64) a6 ⋆ Ftail) m' →
        (LkTwoZoneExtInv rt H LkPersistMap.empty ext ⋆ SfNativeBinTableMem ro bins tbl ⋆
          array64 trBuf [a0, a1, a2, a3, a4, a5, a6] ⋆ F) m') →
      (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mTbl ⋆ cell64 trBuf w0 ⋆ cell64 (trBuf + 8#64) w1 ⋆
       cell64 (trBuf + 16#64) w2 ⋆ cell64 (trBuf + 24#64) w3 ⋆ cell64 (trBuf + 32#64) w4 ⋆
       cell64 (trBuf + 40#64) w5 ⋆ cell64 (trBuf + 48#64) w6 ⋆ Ftail) m →
      lkCps (lkSfNbRecognizeTriggerSpec ro lkRoIsPtrSpec lkRoObjTagSpec lkRoExprIsGroundSpec
          lkRoCtorGetSpec (lkSfNbTableFindRealSpec ro)
          (lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
            lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec))
        (e, tbl, BitVec.ofNat 64 bins.length, trBuf, ()) Q m from
    fun hm0 => hCore _ (fun a0 a1 a2 a3 a4 a5 a6 m' hm' =>
      hBack a0 a1 a2 a3 a4 a5 a6 m' (by framecalc using hm')) hm0
  intro Ftail hBack7 hm0
  have hStepApp : ∀ {p : BitVec 64} {ex : LkExpr} (K : BitVec 64 → BitVec 64 → Prop),
      LiveExprIn H p ex → HeapReach H S p →
      (∀ (fnP argP : BitVec 64) (fnE argE : LkExpr),
        ex = .app fnE argE → LiveExprIn H fnP fnE → LiveExprIn H argP argE →
        HeapReach H S fnP → HeapReach H S argP → K fnP argP) →
      lkCps lkRoIsPtrSpec (p, ()) (fun (ip, ()) m1 =>
        if ip = 0#32 then Q (0#32, ()) m1
        else lkCps lkRoObjTagSpec (p, ()) (fun (tg, ()) m2 =>
          if tg ≠ 5#32 then Q (0#32, ()) m2
          else lkCps lkRoCtorGetSpec (p, 1#32, ()) (fun (aP, ()) m3 =>
            lkCps lkRoCtorGetSpec (p, 0#32, ()) (fun (fP, ()) _ => K fP aP) m3) m2) m1) m := by
    intro p ex K hEx hRp hK
    obtain ⟨hdr, hne, hev, htg, _, _, hcH, _⟩ := pn_liveExpr_hdr hRoOk hEx
    dsimp only [lkRoIsPtrSpec, lkCps]
    rw [show (p != 0#64 && (p &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hne, hev],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    rcases hcH with ⟨Rh, hmh⟩
    have hLH := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmh)
      (by fperm hm0 : (Eq mObjOk ⋆ _) m)
    refine Or.inr (Or.inr ⟨hdr, _, hne, hev, by framecalc using hLH, ?_⟩); dsimp only
    cases ex with
    | app fnE argE =>
      rcases hEx with ⟨fnP, argP, hct, hfn, harg⟩
      obtain ⟨hdr', _, _, ht', _, hcH', harr, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRoOk (pn_liveCtor_good hct)
      rw [pn_cell64_det ⟨Rh, hmh⟩ hcH', ht', ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
      rcases harr with ⟨Ra, hma⟩; simp only [array64, BitVec.add_assoc] at hma
      have hLA := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hma)
        (by fperm hm0 : (Eq mObjOk ⋆ _) m)
      have hEdge : ∀ c ∈ [fnP, argP], TwoZoneEdge H LkPersistMap.empty p c := fun c hc =>
        Or.inl ⟨5, [fnP, argP], _, hct, hc⟩
      refine ⟨argP, _, by simpa [show p + 8#64 + 8#64 = p + 16#64 by bv_omega] using
        (show (cell64 (p + 16#64) argP ⋆ _) m by framecalc using hLA),
        fnP, _, by simpa using (show (cell64 (p + 8#64) fnP ⋆ _) m by framecalc using hLA),
        hK fnP argP fnE argE rfl hfn harg
          (TwoZoneReach.step hRp (hEdge fnP (by simp)))
          (TwoZoneReach.step hRp (hEdge argP (by simp)))⟩
    | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      have htNe5 : hdrTag hdr ≠ 5#32 := by rw [htg]; dsimp only [pnExprTag]; decide
      rw [ite_eq_left htNe5]; exact hFail _ m rfl hm
  dsimp only [lkSfNbRecognizeTriggerSpec, lkRoIsPtrSpec, lkCps]
  obtain ⟨eHdr, heNe, heEv, heTg, _, _, hcEH, _⟩ := pn_liveExpr_hdr hRoOk hE
  rw [show (e != 0#64 && (e &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr heNe, heEv],
    ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
  rcases hcEH with ⟨ReH, hmeH⟩
  have hLEH := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmeH)
    (by fperm hm0 : (Eq mObjOk ⋆ _) m)
  refine Or.inr (Or.inr ⟨eHdr, _, heNe, heEv, by framecalc using hLEH, ?_⟩); dsimp only
  cases eE with
  | app e1E aHwpE =>
    rcases hE with ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
    obtain ⟨hdr0, _, _, ht0, _, hcH0, harr0, _, _⟩ :=
      lkDecodeObjsRo_ctor_ro hRoOk (pn_liveCtor_good hct0)
    rw [pn_cell64_det ⟨ReH, hmeH⟩ hcH0, ht0, ite_eq_right (by decide : ¬ (5#32 : BitVec 32) ≠ 5#32)]
    refine pn_roExprIsGround_safe (e := LkExpr.app e1E aHwpE) hRoOk
      ⟨e1P, aHwpP, hct0, he1L, haHwpL⟩
      (by fperm hm0) ?_; dsimp only
    by_cases hg0 : (if exprDataIsGround (LkExpr.app e1E aHwpE).data then 1#32 else 0#32) = 0#32
    · rw [ite_eq_left hg0]; exact hFail _ m rfl hm
    rw [ite_eq_right hg0]
    rcases harr0 with ⟨Ra0, hma0⟩; simp only [array64, BitVec.add_assoc] at hma0
    have hLA0 := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hma0)
      (by fperm hm0 : (Eq mObjOk ⋆ _) m)
    have hEdge0 : ∀ c ∈ [e1P, aHwpP], TwoZoneEdge H LkPersistMap.empty e c := fun c hc =>
      Or.inl ⟨5, [e1P, aHwpP], _, hct0, hc⟩
    have hRe1 := TwoZoneReach.step hRE (hEdge0 e1P (by simp))
    have hRprf := TwoZoneReach.step hRE (hEdge0 aHwpP (by simp))
    refine ⟨aHwpP, _, by simpa [show e + 8#64 + 8#64 = e + 16#64 by bv_omega] using
      (show (cell64 (e + 16#64) aHwpP ⋆ _) m by framecalc using hLA0),
      e1P, _, by simpa using (show (cell64 (e + 8#64) e1P ⋆ _) m by framecalc using hLA0), ?_⟩
    refine hStepApp _ he1L hRe1 fun e2P aWcapP e2E aWcapE _ he2L haWcapL hRe2 hRaW => ?_
    refine hStepApp _ he2L hRe2 fun e3P aB1P e3E aB1E _ he3L haB1L hRe3 hRaB1 => ?_
    refine hStepApp _ he3L hRe3 fun hdP aB0P hdE aB0E _ hhdL haB0L _ hRaB0 => ?_
    obtain ⟨hdHdr, hhdNe, hhdEv, hhdTg, _, _, hcHdH, _⟩ := pn_liveExpr_hdr hRoOk hhdL
    rw [show (hdP != 0#64 && (hdP &&& 1#64) == 0#64) = true by simp [bne_iff_ne.mpr hhdNe, hhdEv],
      ite_eq_left rfl, ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
    rcases hcHdH with ⟨RhdH, hmhdH⟩
    have hLHd := sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmhdH)
      (by fperm hm0 : (Eq mObjOk ⋆ _) m)
    refine Or.inr (Or.inr ⟨hdHdr, _, hhdNe, hhdEv, by framecalc using hLHd, ?_⟩); dsimp only
    cases hdE with
    | const hNm us =>
      rcases hhdL with ⟨hNmP, usP, hctHd, hNmL, _, _⟩
      obtain ⟨hdrHd', _, _, htHd', _, hcHd', harrHd, _, _⟩ :=
        lkDecodeObjsRo_ctor_ro hRoOk (pn_liveCtor_good hctHd)
      rw [pn_cell64_det ⟨RhdH, hmhdH⟩ hcHd', htHd',
        ite_eq_right (by decide : ¬ (4#32 : BitVec 32) ≠ 4#32)]
      rcases harrHd with ⟨RaH, hmaH⟩; simp only [array64, BitVec.add_assoc] at hmaH
      have hLAH :=
        sep_mono (P := Eq mObjOk) (fun _ heq => heq ▸ hmaH) (by fperm hm0 : (Eq mObjOk ⋆ _) m)
      refine ⟨usP, _, by simpa [show hdP + 8#64 + 8#64 = hdP + 16#64 by bv_omega] using
        (show (cell64 (hdP + 16#64) usP ⋆ _) m by framecalc using hLAH), ?_⟩; dsimp only
      by_cases hus1 : usP ≠ 1#64; · rw [ite_eq_left hus1]; exact hFail _ m rfl hm
      rw [ite_eq_right hus1]
      refine ⟨hNmP, _,
        by simpa using (show (cell64 (hdP + 8#64) hNmP ⋆ _) m by framecalc using hLAH), ?_⟩
      -- Table find
      let es : List NativeBinEntryVal := entries.map Prod.fst
      have hesLen : es.length = (BitVec.ofNat 64 bins.length).toNat := by
        simp [es, hEntL, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bins.length < 2 ^ 64)]
      have hMemE : ∀ (idx : Nat) (hidx : idx < bins.length) (mX : Mem 64) (RX : Mem 64 → Prop),
          (Eq mTbl ⋆ RX) mX →
          ∃ Rro, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (idx * 40))
            (entries[idx]'(by omega)).1 ⋆ Rro) (roLoadMem ro.mem mX) := by
        intro idx hidx mX RX hmX
        have hltE : idx < es.length := by simp [es, hEntL]; exact hidx
        have h1 := hmTbl
        rw [lkSfNativeBinTableMem_split tbl es idx hltE] at h1
        have h2 : (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (idx * 40))
            (entries[idx]'(by omega)).1 ⋆
            (lkSfNativeBinTableMem tbl (es.take idx) ⋆
             lkSfNativeBinTableMem (tbl + BitVec.ofNat 64 ((idx + 1) * 40)) (es.drop (idx + 1)) ⋆
             SfNativeBinTrigsMem entries ⋆ RX)) mX := by
          have h3 := sep_mono (P := Eq mTbl) (fun _ hx => hx ▸ h1) hmX
          simp only [es, List.getElem_map] at h3; fperm h3
        exact rb_sep_to_roLoadMem (roMem := ro.mem) h2
      have hMemTr : ∀ (idx : Nat) (hidx : idx < bins.length),
          ∃ Rtr, (bytes (entries[idx]'(by omega)).1.trigPtr (entries[idx]'(by omega)).2 ⋆ Rtr)
            (roLoadMem ro.mem m) := by
        intro idx hidx
        have h1 := hmTbl
        rw [sfNativeBinTrigsMem_split entries idx (by omega)] at h1
        have h3 := sep_mono (P := Eq mTbl) (fun _ hx => hx ▸ h1) (by fperm hm0 : (Eq mTbl ⋆ _) m)
        exact rb_sep_to_roLoadMem (roMem := ro.mem)
          (by fperm h3 : (bytes (entries[idx]'(by omega)).1.trigPtr (entries[idx]'(by omega)).2 ⋆
            (lkSfNativeBinTableMem tbl (entries.map Prod.fst) ⋆
             SfNativeBinTrigsMem (entries.take idx) ⋆
             SfNativeBinTrigsMem (entries.drop (idx + 1)) ⋆
             Eq mObjOk ⋆ Eq mObjBad ⋆ cell64 trBuf w0 ⋆ cell64 (trBuf + 8#64) w1 ⋆
             cell64 (trBuf + 16#64) w2 ⋆ cell64 (trBuf + 24#64) w3 ⋆ cell64 (trBuf + 32#64) w4 ⋆
             cell64 (trBuf + 40#64) w5 ⋆ cell64 (trBuf + 48#64) w6 ⋆ Ftail)) m)
      have hOnHit : ∀ (idx : Nat) (hidx : idx < bins.length),
          (if (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 bins.length) = false then Q (0#32, ()) m
           else ∃ oldI Ro, (cell64 trBuf oldI ⋆ Ro) m ∧ ∀ m23,
             (cell64 trBuf (BitVec.ofNat 64 idx) ⋆ Ro) m23 →
             ∃ maxW Rt, (cell64 (tbl + BitVec.ofNat 64 idx * 40#64 + 24#64) maxW ⋆ Rt)
               (roLoadMem ro.mem m23) ∧
             lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
               lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec
               (aB0P, aB1P, aWcapP, aHwpP, maxW, trBuf, ()) m23 Q (fun _ _ _ _ => False)) := by
        intro idx hidx
        have hultT : (BitVec.ofNat 64 idx).ult (BitVec.ofNat 64 bins.length) = true := by
          simp only [BitVec.ult, decide_eq_true_eq, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : bins.length < 2 ^ 64)]; exact hidx
        rw [ite_eq_right (by rw [hultT]; decide)]
        refine ⟨w0, _, by framecalc using hm0, fun m23 hm23 => ?_⟩
        obtain ⟨_, hMaxW, _, _, _⟩ := hEntOk idx hidx (by omega)
        obtain ⟨Rro, hme⟩ := hMemE idx hidx m23 _ (by fperm hm23 : (Eq mTbl ⋆ _) m23)
        have h40 : BitVec.ofNat 64 idx * 40#64 = BitVec.ofNat 64 (idx * 40) := by
          apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_mul, BitVec.toNat_ofNat,
            show (40#64 : BitVec 64).toNat = 40 from rfl,
            Nat.mod_eq_of_lt (by omega : idx < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : idx * 40 < 2 ^ 64)]
        refine ⟨(entries[idx]'(by omega)).1.maxWork,
            cell64 (tbl + BitVec.ofNat 64 (idx * 40)) (entries[idx]'(by omega)).1.trigPtr ⋆
            cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 8#64) (entries[idx]'(by omega)).1.trigLen ⋆
            cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 16#64) (entries[idx]'(by omega)).1.fnPtr ⋆
            cell64 (tbl + BitVec.ofNat 64 (idx * 40) + 32#64) (entries[idx]'(by omega)).1.outLen ⋆
            Rro, ?_, ?_⟩
        · rw [h40]; unfold lkSfNativeBinEntryMem at hme; fperm hme
        dsimp only [lkSfNbExtractArgsSpec, lkCps]
        have hFB : ∀ {a0 a1 a2 a3 a4 a5 a6 m'},
            (Eq mObjOk ⋆ Eq mObjBad ⋆ Eq mTbl ⋆ cell64 trBuf a0 ⋆ cell64 (trBuf + 8#64) a1 ⋆
             cell64 (trBuf + 16#64) a2 ⋆ cell64 (trBuf + 24#64) a3 ⋆ cell64 (trBuf + 32#64) a4 ⋆
             cell64 (trBuf + 40#64) a5 ⋆ cell64 (trBuf + 48#64) a6 ⋆ Ftail) m' →
            Q (0#32, ()) m' := fun hm' => hFail _ _ rfl (hBack7 _ _ _ _ _ _ _ _ hm')
        refine pn_extractNatLit_safe hRoOk haB0L hRaB0 (by framecalc using hm23)
          (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm23))
          fun b0N n0 m1 hb0L hRB0 hm1 => ?_
        dsimp only; rw [ite_eq_right (by decide)]
        refine pn_extractNatLit_safe hRoOk haB1L hRaB1 (by framecalc using hm1)
          (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm1))
          fun b1N n1 m2 hb1L hRB1 hm2 => ?_
        dsimp only; rw [ite_eq_right (by decide)]
        refine pn_extractNatLit_safe hRoOk haWcapL hRaW (by framecalc using hm2)
          (by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm2))
          fun wNat nw m3 hwL _ hm3 => ?_
        dsimp only; rw [ite_eq_right (by decide)]
        refine ⟨wNat, _, by framecalc using hm3, fun m4 hm4 => ?_⟩
        rcases plug_liveNat_roOrBadMpz hRoOk hBad hwL with hRoW |
            ⟨hdrW, mpAW, mpSW, mpDW, RbadW, hneW, hevW, htgW, hsltW, hmBadW⟩
        · refine Or.inl (Or.inr (Or.inr ⟨mObjOk, nw, 0#64, _, hRoW,
            by framecalc using hm4, fun hnwLt m5 hm5 => ?_,
            fun _ => by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm4)⟩))
          dsimp only; rw [ite_eq_right (by decide)]
          refine ⟨BitVec.ofNat 64 nw, _, by framecalc using hm5, ?_⟩
          by_cases hmw : (entries[idx]'(by omega)).1.maxWork.ult (BitVec.ofNat 64 nw) = true
          · rw [ite_eq_left hmw]; exact hFB (by framecalc using hm5)
          rw [ite_eq_right hmw]
          have hwcLe : nw ≤ (bins[idx]'hidx).maxWorkCap := by
            rw [hMaxW] at hmw; simp only [BitVec.ult, decide_eq_true_eq] at hmw
            have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
            rw [hnwTn] at hmw
            have hmc : (BitVec.ofNat 64 (bins[idx]'hidx).maxWorkCap).toNat ≤
                (bins[idx]'hidx).maxWorkCap := by rw [BitVec.toNat_ofNat]; exact Nat.mod_le _ _
            omega
          refine ⟨b0N, _, by framecalc using hm5, ?_⟩
          rcases plug_liveNat_roOrBadMpz hRoOk hBad hb0L with hRoB0 |
              ⟨hdr0, mpA0, mpS0, mpD0, Rbad0, hne0, hev0, htg0, hslt0, hmBad0⟩
          · refine Or.inl ⟨mObjOk, n0, w3, _, hRoB0, by framecalc using hm5,
              fun l0 m6 hsz0 hl0Max hm6 => ?_,
              fun _ m6 hm6 => by
                dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm6)⟩
            dsimp only; rw [ite_eq_right (by decide)]
            refine ⟨b1N, _, by framecalc using hm6, ?_⟩
            rcases plug_liveNat_roOrBadMpz hRoOk hBad hb1L with hRoB1 |
                ⟨hdr1, mpA1, mpS1, mpD1, Rbad1, hne1, hev1, htg1, hslt1, hmBad1⟩
            · refine Or.inl ⟨mObjOk, n1, w4, _, hRoB1, by framecalc using hm6,
                fun l1 m7 hsz1 hl1Max hm7 => ?_,
                fun _ m7 hm7 => by
                  dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm7)⟩
              dsimp only; rw [ite_eq_right (by decide)]
              refine ⟨BitVec.ofNat 64 l0, BitVec.ofNat 64 l1, BitVec.ofNat 64 nw, _,
                by framecalc using hm7, ?_⟩
              let cap64 : BitVec 64 := 0x1000000000#64
              by_cases hov : cap64.ult (BitVec.ofNat 64 l0) = true ∨
                  (cap64 - BitVec.ofNat 64 l0).ult (BitVec.ofNat 64 l1) = true ∨
                  (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).ult (BitVec.ofNat 64 nw) = true
              · rw [ite_eq_left hov]; exact hFB (by framecalc using hm7)
              rw [ite_eq_right hov]
              have hfit3 : l0 + l1 + nw ≤ qbe3MaxBytes := by
                have ⟨ho1, ho23⟩ := not_or.mp hov; have ⟨ho2, ho3⟩ := not_or.mp ho23
                have hcapTn : cap64.toNat = qbe3MaxBytes := rfl
                have hl0Tn : (BitVec.ofNat 64 l0).toNat = l0 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl0Max (by decide))]
                have hl1Tn : (BitVec.ofNat 64 l1).toNat = l1 := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans hl1Max (by decide))]
                have hnwTn : (BitVec.ofNat 64 nw).toNat = nw := by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnwLt]
                simp only [BitVec.ult, decide_eq_true_eq] at ho1 ho2 ho3
                rw [hcapTn, hl0Tn] at ho1
                have hs1 : (cap64 - BitVec.ofNat 64 l0).toNat = qbe3MaxBytes - l0 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hcapTn, hl0Tn]; omega),
                    hcapTn, hl0Tn]
                rw [hs1, hl1Tn] at ho2
                have hs2 : (cap64 - BitVec.ofNat 64 l0 - BitVec.ofNat 64 l1).toNat =
                    qbe3MaxBytes - l0 - l1 := by
                  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hs1, hl1Tn]; omega),
                    hs1, hl1Tn]
                rw [hs2, hnwTn] at ho3; omega
              obtain ⟨_, hprNe, hprEv, _, _, _, _, _⟩ := pn_liveExpr_hdr hRoOk haHwpL
              dsimp only [lkRoIsPtrSpec]
              rw [show (aHwpP != 0#64 && (aHwpP &&& 1#64) == 0#64) = true by
                  simp [bne_iff_ne.mpr hprNe, hprEv], ite_eq_left rfl,
                ite_eq_right (by decide : ¬ (1#32 : BitVec 32) = 0#32)]
              refine pn_roExprIsGround_safe hRoOk haHwpL (by framecalc using hm7) ?_; dsimp only
              by_cases hpg : (if exprDataIsGround aHwpE.data then 1#32 else 0#32) = 0#32
              · rw [ite_eq_left hpg]; exact hFB (by framecalc using hm7)
              rw [ite_eq_right hpg]
              refine ⟨w6, _, by framecalc using hm7, fun m10 hm10 => ?_⟩
              obtain ⟨_, hEnc0, hLen0⟩ := sizedBytesLen?_iff_native.mp hsz0
              obtain ⟨_, hEnc1, hLen1⟩ := sizedBytesLen?_iff_native.mp hsz1
              let b0 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n0).toArray
              let b1 : ByteArray := ByteArray.mk (LeanQbe.T.Native.decodeBytes n1).toArray
              have hb0Sz : b0.size = l0 := by
                dsimp only [b0, ByteArray.size]
                rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen0]
              have hb1Sz : b1.size = l1 := by
                dsimp only [b1, ByteArray.size]
                rw [List.size_toArray, LeanQbe.T.Native.decodeBytes_length, hLen1]
              have hb0Enc : encodeBytesU8 b0.data.toList = n0 := by
                have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n0) =
                    LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n0) := by
                  simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
                simpa [b0, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc0
              have hb1Enc : encodeBytesU8 b1.data.toList = n1 := by
                have heq : encodeBytesU8 (LeanQbe.T.Native.decodeBytes n1) =
                    LeanQbe.T.Native.encodeBytes (LeanQbe.T.Native.decodeBytes n1) := by
                  simp only [encodeBytesU8, NatBytes.bytesToNats, encodeBytesNat_eq_native]
                simpa [b1, heq] using LeanQbe.T.Native.encodeBytes_decodeBytes hEnc1
              refine hHit idx hidx b0N b1N aHwpP b0 b1 nw n0 n1 aHwpE m10
                (by rw [hb0Sz, hb1Sz]; exact hfit3) hwcLe hb0L hb1L
                hRB0 hRB1 hb0Enc hb1Enc haHwpL hRprf ?_
              rw [hb0Sz, hb1Sz]; exact hBack7 _ _ _ _ _ _ _ _ (by framecalc using hm10)
            · have hmBL := sep_mono (P := Eq mObjBad) (fun _ heq => heq ▸ hmBad1)
                (by fperm hm6 : (Eq mObjBad ⋆ _) m6)
              exact Or.inr ⟨hdr1, mpA1, mpS1, mpD1, _, hne1, hev1, by framecalc using hmBL,
                htg1, hslt1,
                by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm6)⟩
          · have hmBL := sep_mono (P := Eq mObjBad) (fun _ heq => heq ▸ hmBad0)
              (by fperm hm5 : (Eq mObjBad ⋆ _) m5)
            exact Or.inr ⟨hdr0, mpA0, mpS0, mpD0, _, hne0, hev0, by framecalc using hmBL,
              htg0, hslt0, by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm5)⟩
        · have hmBL := sep_mono (P := Eq mObjBad) (fun _ heq => heq ▸ hmBadW)
            (by fperm hm4 : (Eq mObjBad ⋆ _) m4)
          exact Or.inr ⟨hdrW, mpAW, mpSW, mpDW, _, hneW, hevW, by framecalc using hmBL,
            htgW, hsltW, by dsimp only; rw [ite_eq_left rfl]; exact hFB (by framecalc using hm4)⟩
      refine ⟨es, hesLen, by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, ?_⟩
      let Kfind : Post [i64] := fun x m22 =>
        if x.fst.ult (BitVec.ofNat 64 bins.length) = false then Q (0#32, ()) m22
        else ∃ oldI Ro, (cell64 trBuf oldI ⋆ Ro) m22 ∧ ∀ m23,
          (cell64 trBuf x.fst ⋆ Ro) m23 →
          ∃ maxW Rt, (cell64 (tbl + x.fst * 40#64 + 24#64) maxW ⋆ Rt) (roLoadMem ro.mem m23) ∧
          lkSfNbExtractArgsSpec lkRoExtractNatLitSpec lkRoNatToU64SafeSpec
            lkRoSizedBytesLenSafeSpec lkRoIsPtrSpec lkRoExprIsGroundSpec
            (aB0P, aB1P, aWcapP, aHwpP, maxW, trBuf, ()) m23 Q (fun _ _ _ _ => False)
      have hlp : ∀ (n idx : Nat), bins.length - idx ≤ n → idx ≤ bins.length →
          lkSfNbTableFindLoopSpec ro (lkSfNbRoNameEqDottedRealSpec ro) tbl
            (BitVec.ofNat 64 bins.length) hNmP idx (es.drop idx) m Kfind := by
        intro n; induction n with
        | zero =>
          intro idx hidx _
          rw [List.drop_eq_nil_of_le (by simp [es, hEntL]; omega)]
          dsimp only [lkSfNbTableFindLoopSpec, Kfind]
          rw [ite_eq_left
            (by unfold BitVec.ult; simp only [decide_eq_false_iff_not]; exact Nat.lt_irrefl _)]
          exact hFail _ m rfl hm
        | succ f ih =>
          intro idx hidx hle
          by_cases hlt : idx < bins.length
          · have hltE : idx < es.length := by simp [es, hEntL, hlt]
            rw [List.drop_eq_getElem_cons hltE]
            obtain ⟨_, _, _, htbL, htlLt⟩ := hEntOk idx hlt (by omega)
            have heEq : es[idx]'hltE = (entries[idx]'(by omega)).1 := by simp [es]
            rw [heEq]; dsimp only [lkSfNbTableFindLoopSpec]
            refine ⟨hMemE idx hlt m _ (by fperm hm0 : (Eq mTbl ⋆ _) m), ?_⟩
            by_cases hact : (entries[idx]'(by omega)).1.fnPtr ≠ 0#64 ∧
                (entries[idx]'(by omega)).1.outLen = 0#64
            · rw [ite_eq_left hact]
              obtain ⟨_, htrM⟩ := hMemTr idx hlt
              refine pn_roNameEqDotted_safe htbL hRoOk hNmL
                (by fperm hm0) htrM fun eq _ => ?_
              dsimp only
              by_cases heq0 : eq ≠ 0#32
              · rw [ite_eq_left heq0]; exact hOnHit idx hlt
              · rw [ite_eq_right heq0]; exact ih (idx + 1) (by omega) (by omega)
            · rw [ite_eq_right hact]; exact ih (idx + 1) (by omega) (by omega)
          · rw [List.drop_eq_nil_of_le (by simp [es, hEntL]; omega)]
            dsimp only [lkSfNbTableFindLoopSpec, Kfind]
            rw [ite_eq_left
              (by unfold BitVec.ult; simp only [decide_eq_false_iff_not]; exact Nat.lt_irrefl _)]
            exact hFail _ m rfl hm
      exact hlp bins.length 0 (by omega) (Nat.zero_le _)
    | bvar _ | fvar _ | mvar _ | sort _ | app _ _ | lam _ _ _ _ | forallE _ _ _ _
    | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
      have htNe4 : hdrTag hdHdr ≠ 4#32 := by rw [hhdTg]; dsimp only [pnExprTag]; decide
      rw [ite_eq_left htNe4]; exact hFail _ m rfl hm
  | bvar _ | fvar _ | mvar _ | sort _ | const _ _ | lam _ _ _ _ | forallE _ _ _ _
  | letE _ _ _ _ _ | lit _ | mdata _ _ | proj _ _ _ =>
    have htNe5 : hdrTag eHdr ≠ 5#32 := by rw [heTg]; dsimp only [pnExprTag]; decide
    rw [ite_eq_left htNe5]; exact hFail _ m rfl hm

end

/-! ## Direct `#assert_std3` Guard on 100% of Public Declarations -/

#assert_std3 plug_nbExecRaw_mr128
#assert_std3 plug_nbExecRaw_ro_mr128
#assert_std3 plug_nb4RunBin_mr128
#assert_std3 plug_nb5RunBin_mr128
#assert_std3 plug_nb5RunBin_ro_mr128
#assert_std3 plug_nb4Recognize_noDepth

end LeanQbe.T.Examples.LeanKernel.SingleFile.UnivV2AccelTcPlugNb4
