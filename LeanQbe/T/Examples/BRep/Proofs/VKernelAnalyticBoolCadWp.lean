/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Spec.VKernelAnalyticBool
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolGradWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolClassWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolJetWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolFastWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelAnalyticBoolCadAux
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Omega

/-!
# FrameCalc V2.10 CAD Escalation & Regularization WP Proof (`18`)
  (`BRep/Proofs/VKernelAnalyticBoolCadWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proof for:
18. `vkab_cad_escalate_regularize_wp` — full Tier-1 `iff` + exact `VkabAtotalCell3OutArrayAt`
    (`atotalRegularizeBool3D`), exact `VkabAtotalBndFaceArrayAt` (`atotalExtractRegBoundary`),
    and exact `vkabCadKilledLowCount`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.VKernelAnalyticBool
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind



private theorem vkab_cad_loop4_sheet_step {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} {s nOut : BitVec 64} {P : Mem 64 → Prop} {mS : Mem 64}
    (hsLt : s.toNat < sheets.length) (hW64 : wits.length < 2 ^ 64)
    (hS64 : sheets.length < 2 ^ 32)
    (hC3Len : (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op).length =
      wits.length)
    (hSid32 : (sheets[s.toNat]'hsLt).sheetId < 2 ^ 32)
    (hSu32 : (sheets[s.toNat]'hsLt).surfId < 2 ^ 32)
    (hCb32 : (sheets[s.toNat]'hsLt).cellBelow < 2 ^ 32)
    (hCa32 : (sheets[s.toNat]'hsLt).cellAbove < 2 ^ 32)
    (hUv32 : (sheets[s.toNat]'hsLt).uvLoopId < 2 ^ 32)
    (hNOutLe : nOut.toNat ≤ s.toNat)
    (hNOutEq : nOut.toNat = (atotalExtractRegBoundary
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
      (sheets.take s.toNat)).length)
    (hMemS : (VkabAtotalCell3OutArrayAt cPtr
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
      VkabAtotalBndFaceArrayAt bfPtr (atotalExtractRegBoundary
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
        (sheets.take s.toNat)) ⋆
      VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat))
        (sheets.length - nOut.toNat) ⋆ P) mS) :
    let cells3' := atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op
    let sh := sheets[s.toNat]'hsLt
    let V := VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap
    (BitVec.setWidth 64 (BitVec.ofNat 32 sh.sheetId) ≠ s → ¬ V) ∧
    ((BitVec.ofNat 64 wits.length).toNat ≤
      (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow)).toNat → ¬ V) ∧
    ((BitVec.ofNat 64 wits.length).toNat ≤
      (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove)).toNat → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow) =
      BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove) → ¬ V) ∧
    (sh.sheetId = s.toNat → sh.cellBelow < wits.length → sh.cellAbove < wits.length →
      ∃ (hCbN : sh.cellBelow < cells3'.length) (hCaN : sh.cellAbove < cells3'.length),
        let kb := (cells3'[sh.cellBelow]'hCbN).keep3d
        let ka := (cells3'[sh.cellAbove]'hCaN).keep3d
        kb < 2 ^ 32 ∧ ka < 2 ^ 32 ∧
        loadVal mS i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow) * 64#64 + 52#64) =
          some (BitVec.ofNat 32 kb) ∧
        loadVal mS i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove) * 64#64 + 52#64) =
          some (BitVec.ofNat 32 ka) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 kb) = BitVec.setWidth 64 (BitVec.ofNat 32 ka) →
          atotalExtractRegBoundary cells3' (sheets.take (s.toNat + 1)) =
            atotalExtractRegBoundary cells3' (sheets.take s.toNat)) ∧
        (BitVec.setWidth 64 (BitVec.ofNat 32 kb) ≠ BitVec.setWidth 64 (BitVec.ofNat 32 ka) →
          let q := bfPtr + nOut * 32#64
          let v3 := if kb = 1 then
            BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow))
            else BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove))
          let v4 := if kb = 1 then
            BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove))
            else BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow))
          let v5 : BitVec 32 := if kb = 1 then 1#32 else 0#32 - 1#32
          let m1 := storeMem mS i32 q (BitVec.truncate 32 nOut)
          let m2 := storeMem m1 i32 (q + 4#64) (BitVec.truncate 32 s)
          let m3 := storeMem m2 i32 (q + 8#64) (BitVec.ofNat 32 sh.surfId)
          let m4 := storeMem m3 i32 (q + 12#64) v3
          let m5 := storeMem m4 i32 (q + 16#64) v4
          let m6 := storeMem m5 i32 (q + 20#64) v5
          let m7 := storeMem m6 i32 (q + 24#64) (BitVec.ofNat 32 sh.uvLoopId)
          let m8 := storeMem m7 i32 (q + 28#64) 1#32
          storeOk mS i32 q ∧ storeOk m1 i32 (q + 4#64) ∧ storeOk m2 i32 (q + 8#64) ∧
          storeOk m3 i32 (q + 12#64) ∧ storeOk m4 i32 (q + 16#64) ∧ storeOk m5 i32 (q + 20#64) ∧
          storeOk m6 i32 (q + 24#64) ∧ storeOk m7 i32 (q + 28#64) ∧
          (∃ Q2, (Q2 ⋆ P) m2) ∧ (∃ Q6, (Q6 ⋆ P) m6) ∧
          nOut.toNat + 1 = (atotalExtractRegBoundary cells3' (sheets.take (s.toNat + 1))).length ∧
          (VkabAtotalCell3OutArrayAt cPtr cells3' ⋆
           VkabAtotalBndFaceArrayAt bfPtr
             (atotalExtractRegBoundary cells3' (sheets.take (s.toNat + 1))) ⋆
           VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * (nOut.toNat + 1)))
             (sheets.length - (nOut.toNat + 1)) ⋆ P) m8)) := by
  let cells3' := atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op
  let sh := sheets[s.toNat]'hsLt
  refine ⟨fun h0 hV => h0 ((vkab_bv32_zext_eq_bv hSid32 s).mpr
      (hV.2.2.2.2.2.2.2.2.2.2.2.2 s.toNat hsLt).1),
    fun h0 hV => ?_, fun h0 hV => ?_,
    fun h0 hV => (hV.2.2.2.2.2.2.2.2.2.2.2.2 s.toNat hsLt).2.2.2
      ((vkab_bv32_zext_eq_zext hCb32 hCa32).mp h0), fun hSidE hCbW hCaW => ?_⟩
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2.2 s.toNat hsLt).2.1
    rw [vkab_bv32_zext64_toNat _ hCb32, vkab_bv64_ofNat_toNat hW64] at h0; omega
  · have := (hV.2.2.2.2.2.2.2.2.2.2.2.2 s.toNat hsLt).2.2.1
    rw [vkab_bv32_zext64_toNat _ hCa32, vkab_bv64_ofNat_toNat hW64] at h0; omega
  · have hCbN : sh.cellBelow < cells3'.length := by rw [hC3Len]; exact hCbW
    have hCaN : sh.cellAbove < cells3'.length := by rw [hC3Len]; exact hCaW
    obtain ⟨_, _, hKb32, _, _, _, lKb, _⟩ := vkab_cell3Out_load_fields hCbN (fperm% hMemS)
    obtain ⟨_, _, hKa32, _, _, _, lKa, _⟩ := vkab_cell3Out_load_fields hCaN (fperm% hMemS)
    rw [← vkab_u32_mul_off cPtr _ 64 hCb32] at lKb; rw [← vkab_u32_mul_off cPtr _ 64 hCa32] at lKa
    have hGetKb : (cells3'.getD sh.cellBelow default).keep3d =
        (cells3'[sh.cellBelow]'hCbN).keep3d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbN]; rfl
    have hGetKa : (cells3'.getD sh.cellAbove default).keep3d =
        (cells3'[sh.cellAbove]'hCaN).keep3d := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaN]; rfl
    have hBndStep := vkab_cad_extract_bnd_step cells3' sheets hsLt
    refine ⟨hCbN, hCaN, hKb32, hKa32, lKb, lKa, fun hSame => ?_, fun hDiff => ?_⟩
    · have hKEq := (vkab_bv32_zext_eq_zext hKb32 hKa32).mp hSame
      change atotalExtractRegBoundary cells3' _ = atotalExtractRegBoundary cells3' _
      rw [hBndStep]; dsimp only [sh] at hGetKb hGetKa hKEq
      rw [hGetKb, hGetKa, hKEq]; simp only [ne_eq, not_true_eq_false, ↓reduceIte]
    · have hKNe : (cells3'[sh.cellBelow]'hCbN).keep3d ≠ (cells3'[sh.cellAbove]'hCaN).keep3d :=
        fun h => hDiff ((vkab_bv32_zext_eq_zext hKb32 hKa32).mpr h)
      let fc : AtotalBndFaceModel :=
        if (cells3'[sh.cellBelow]'hCbN).keep3d = 1 then
          { outId := nOut.toNat, sheetId := sh.sheetId, surfId := sh.surfId,
            cellIn := sh.cellBelow, cellOut := sh.cellAbove, orient := 1,
            uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
        else
          { outId := nOut.toNat, sheetId := sh.sheetId, surfId := sh.surfId,
            cellIn := sh.cellAbove, cellOut := sh.cellBelow, orient := -1,
            uvLoopId := sh.uvLoopId, flags := atotalFlagActive }
      have hTrNO : BitVec.truncate 32 nOut = BitVec.ofNat 32 nOut.toNat :=
        BitVec.eq_of_toNat_eq (by
          simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : nOut.toNat < 2 ^ 32)])
      have hTrS : BitVec.truncate 32 s = BitVec.ofNat 32 sh.sheetId := by
        rw [show sh.sheetId = s.toNat from hSidE]
        apply BitVec.eq_of_toNat_eq
        simp [BitVec.truncate, Nat.mod_eq_of_lt (by omega : s.toNat < 2 ^ 32)]
      have hTrCb : BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow)) =
          BitVec.ofNat 32 sh.cellBelow := by simp [BitVec.truncate]
      have hTrCa : BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove)) =
          BitVec.ofNat 32 sh.cellAbove := by simp [BitVec.truncate]
      obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨Q2, hQ2⟩, ⟨Q6, hQ6⟩, hS8⟩ :=
        vkab_cad_bf_emit_step (P := VkabAtotalCell3OutArrayAt cPtr cells3' ⋆ P) (fc := fc)
          hNOutEq (by omega) (by dsimp [fc]; split <;> dsimp <;> omega)
          (by dsimp [fc]; split <;> exact hSid32) (by dsimp [fc]; split <;> exact hSu32)
          (by dsimp [fc]; split; exact hCb32; exact hCa32)
          (by dsimp [fc]; split; exact hCa32; exact hCb32)
          (by dsimp [fc]; split <;> (dsimp; unfold vkabInI32; omega))
          (by dsimp [fc]; split <;> exact hUv32)
          (BitVec.truncate 32 nOut) (BitVec.truncate 32 s) (BitVec.ofNat 32 sh.surfId)
          (if (cells3'[sh.cellBelow]'hCbN).keep3d = 1 then
            BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow))
           else BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove)))
          (if (cells3'[sh.cellBelow]'hCbN).keep3d = 1 then
            BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove))
           else BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow)))
          (if (cells3'[sh.cellBelow]'hCbN).keep3d = 1 then 1#32 else 0#32 - 1#32)
          (BitVec.ofNat 32 sh.uvLoopId) 1#32
          (by dsimp [fc]; split <;> exact hTrNO) (by dsimp [fc]; split <;> exact hTrS)
          (by dsimp [fc]; split <;> rfl)
          (by dsimp [fc]; split; exact hTrCb; exact hTrCa)
          (by dsimp [fc]; split; exact hTrCa; exact hTrCb)
          (by dsimp [fc]; split <;> rfl)
          (by dsimp [fc]; split <;> rfl) (by dsimp [fc]; split <;> rfl) (fperm% hMemS)
      have hStepEq : atotalExtractRegBoundary cells3' (sheets.take (s.toNat + 1)) =
          atotalExtractRegBoundary cells3' (sheets.take s.toNat) ++ [fc] := by
        rw [hBndStep]; dsimp only [sh] at hGetKb hGetKa hKNe
        rw [hGetKb, hGetKa]
        split
        · dsimp only [fc]; rw [← hNOutEq]
        · contradiction
      refine ⟨s0, s1, s2, s3, s4, s5, s6, s7,
        ⟨Q2 ⋆ VkabAtotalCell3OutArrayAt cPtr cells3', by fperm hQ2⟩,
        ⟨Q6 ⋆ VkabAtotalCell3OutArrayAt cPtr cells3', by fperm hQ6⟩,
        by rw [hStepEq, List.length_append, List.length_singleton, hNOutEq],
        by rw [hStepEq]; fperm hS8⟩

private abbrev VkabCadRestHdr (outPtr cPtr bfPtr scrPtr : BitVec 64)
    (cCap bCap scrCap : Nat) (mR : Mem 64) : Mem 64 → Prop :=
  cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
  cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆
  VkabWord64Slots (outPtr + 32#64) 1 ⋆ VkabWord64Slots (outPtr + 40#64) 1 ⋆
  VkabWord64Slots scrPtr scrCap ⋆ Eq mR

private abbrev vkabCadStore8Mem (m3 : Mem 64) (cPtr b p : BitVec 64)
    (sf inAN inBN keepN : Nat) : Mem 64 :=
  let q := cPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p) * 64#64
  storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem m3 i32 q
    (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p))) i32 (q + 4#64)
    (BitVec.truncate 32 b)) i32 (q + 8#64) (BitVec.truncate 32 p)) i32 (q + 12#64)
    (BitVec.truncate 32 (p &&& 1#64))) i32 (q + 24#64) (BitVec.truncate 32 (BitVec.ofNat 64 inAN)))
    i32 (q + 28#64) (BitVec.truncate 32 (BitVec.ofNat 64 inBN))) i32 (q + 52#64)
    (BitVec.truncate 32 (BitVec.ofNat 64 keepN))) i32 (q + 56#64)
    (BitVec.truncate 32 (BitVec.ofNat 64 keepN))

private abbrev vkabCadBfStore6Mem (mS : Mem 64) (bfPtr nOut s : BitVec 64)
    (sh : AtotalSheetModel) (kb : Nat) : Mem 64 :=
  let q := bfPtr + nOut * 32#64
  storeMem (storeMem (storeMem (storeMem (storeMem (storeMem mS i32 q (BitVec.truncate 32 nOut))
    i32 (q + 4#64) (BitVec.truncate 32 s)) i32 (q + 8#64) (BitVec.ofNat 32 sh.surfId))
    i32 (q + 12#64) (if kb = 1 then
      BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow))
      else BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove))))
    i32 (q + 16#64) (if kb = 1 then
      BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellAbove))
      else BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sh.cellBelow))))
    i32 (q + 20#64) (if kb = 1 then 1#32 else 0#32 - 1#32)

private abbrev VkabCadWitOk (solA solB : VkabSolidDescModel)
    (wits : List VkabCellWitnessModel) (scrCap d2 sf sl q : Nat) : Prop :=
  let cid := sf + q
  let unb := if q = 0 ∨ q + 1 = sl then 1 else 0
  let w := wits.getD cid default
  w.cellId = cid ∧ w.isUnbounded = unb ∧
  (d2 = 2 ∧ q % 2 = 0 ∧ unb = 0 →
    VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
    solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
    vkabInCoord w.wit.x ∧ vkabInCoord w.wit.y ∧ vkabInCoord w.wit.z ∧
    vkabClassifyPointCsg solA w.wit ≤ 1 ∧ vkabClassifyPointCsg solB w.wit ≤ 1)

private theorem vkab_cad_out_loads {outPtr cPtr bfPtr : BitVec 64} {cCap bCap : Nat}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 outPtr cPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 cCap) ⋆
      cell64 (outPtr + 16#64) bfPtr ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 bCap) ⋆ P) m) :
    loadVal m i64 outPtr = some cPtr ∧
    loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 cCap) ∧
    loadVal m i64 (outPtr + 16#64) = some bfPtr ∧
    loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 bCap) :=
  ⟨loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm),
   loadVal_cell64 (fperm% hm), loadVal_cell64 (fperm% hm)⟩

private theorem vkab_cad_base_norm {bc : AtotalBaseCell2DModel} {nc : Nat} {b sumSt : BitVec 64}
    (hBid32 : bc.baseId < 2 ^ 32) (hD232 : bc.dim2 < 2 ^ 32)
    (hSf32 : bc.stackFirst < 2 ^ 32) (hSl32 : bc.stackLen < 2 ^ 32)
    (hNc64 : nc < 2 ^ 64) (hSum : sumSt.toNat ≤ nc)
    (hBidEq : BitVec.setWidth 64 (BitVec.ofNat 32 bc.baseId) = b)
    (hD2Le : (BitVec.setWidth 64 (BitVec.ofNat 32 bc.dim2)).toNat ≤ (2#64 : BitVec 64).toNat)
    (hSlNz : BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen) ≠ 0#64)
    (hSlOdd : BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen) &&& 1#64 ≠ 0#64)
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackFirst) = sumSt)
    (hSlFit : (BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen)).toNat ≤
      (BitVec.ofNat 64 nc - BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackFirst)).toNat) :
    bc.baseId = b.toNat ∧ bc.dim2 ≤ 2 ∧ 1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧
    bc.stackFirst = sumSt.toNat ∧ bc.stackLen ≤ nc - sumSt.toNat := by
  have hSlN := vkab_bv32_zext64_toNat _ hSl32
  obtain ⟨hSfSum, hSlBd⟩ := vkab_cad_sl_bound hSf32 hSl32 hNc64 hSum hSfEq hSlFit
  have hBidE : bc.baseId = b.toNat := (vkab_bv32_zext_eq_bv hBid32 b).mp hBidEq
  have hD2Bd : bc.dim2 ≤ 2 := by
    rw [vkab_bv32_zext64_toNat _ hD232] at hD2Le; change _ ≤ 2 at hD2Le; exact hD2Le
  have hSlPos : 1 ≤ bc.stackLen := by
    have : bc.stackLen ≠ 0 := fun h => hSlNz (BitVec.eq_of_toNat_eq (by rw [hSlN, h]; rfl)); omega
  have hSlOddN : bc.stackLen % 2 = 1 := by
    have : bc.stackLen % 2 ≠ 0 := fun h => hSlOdd (BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_and, hSlN, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.and_one_is_mod]; exact h))
    omega
  exact ⟨hBidE, hD2Bd, hSlPos, hSlOddN, hSfSum, hSlBd⟩

private theorem vkab_cad_loop1_unb_ok {sl : Nat} {p : BitVec 64} (hSl32 : sl < 2 ^ 32)
    (hp1 : (p + 1#64).toNat = p.toNat + 1) :
    let unbN : Nat := if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0
    (p = 0#64 → 1#64 = BitVec.ofNat 64 unbN) ∧
    (p + 1#64 = BitVec.setWidth 64 (BitVec.ofNat 32 sl) → 1#64 = BitVec.ofNat 64 unbN) ∧
    (p ≠ 0#64 → p + 1#64 ≠ BitVec.setWidth 64 (BitVec.ofNat 32 sl) →
      0#64 = BitVec.ofNat 64 unbN) := by
  have hSlN := vkab_bv32_zext64_toNat _ hSl32
  refine ⟨fun h0 => by have hp0 : p.toNat = 0 := congrArg BitVec.toNat h0; simp [hp0],
    fun hL => by
      have hPL : p.toNat + 1 = sl := by have := congrArg BitVec.toNat hL; rwa [hp1, hSlN] at this
      simp [hPL],
    fun hN0 hNL => by
      have hNz : p.toNat ≠ 0 := fun h => hN0 (vkab_bv64_eq_ofNat h)
      have hNl : p.toNat + 1 ≠ sl :=
        fun h => hNL (BitVec.eq_of_toNat_eq (by rw [hp1, hSlN]; exact h))
      simp [hNz, hNl]⟩

private theorem vkab_cad_loop1_cfl_ok {unbN : Nat} (hUnb : unbN ≤ 1) :
    let cflV : BitVec 32 := if unbN = 1 then atotalFlagUnbounded else atotalFlagActive
    (BitVec.ofNat 64 unbN = 1#64 → atotalFlagUnbounded = cflV) ∧
    (BitVec.ofNat 64 unbN ≠ 1#64 → atotalFlagActive = cflV) := by
  refine ⟨fun h1 => ?_, fun h0 => ?_⟩
  · have h : unbN = 1 := by
      have := congrArg BitVec.toNat h1; rwa [vkab_bv64_ofNat_toNat (by omega)] at this
    simp [h]
  · have h : unbN ≠ 1 := fun hx => h0 (by rw [hx])
    simp [h]

private theorem vkab_cad_loop3_kill_step {cPtr basePtr : BitVec 64}
    {solA solB : VkabSolidDescModel} {base : List AtotalBaseCell2DModel}
    {wits : List VkabCellWitnessModel} {adjs : List AtotalCadAdjModel}
    {op : Nat} {c killed : BitVec 64} {P : Mem 64 → Prop} {mA mR : Mem 64}
    (hcLt : c.toNat < wits.length) (hW64 : wits.length < 2 ^ 64)
    (hInitLen : (vkabCadInitCells solA solB base wits).length = wits.length)
    (hC3Len : (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op).length =
      wits.length)
    (hKLt : killed.toNat ≤ c.toNat)
    (hKEq : killed.toNat = vkabCadKilledLowCount base
      ((atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op).take c.toNat))
    (hBases : ∀ (i : Nat) (hi : i < base.length),
      VkabAtotalBaseRoAt (basePtr + BitVec.ofNat 64 (32 * i)) (base[i]'hi) mR)
    (hMemA : (VkabAtotalCell3OutArrayAt cPtr
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
        (P ⋆ Eq mR)) mA) :
    let cells3' := atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op
    ∃ (hc3 : c.toNat < cells3'.length) (hCbLt : (cells3'[c.toNat]'hc3).baseId < base.length),
      let cl := cells3'[c.toNat]'hc3
      let d2 := (base[cl.baseId]'hCbLt).dim2
      loadVal mA i32 (cPtr + c * 64#64 + 4#64) = some (BitVec.ofNat 32 cl.baseId) ∧
      loadVal mA i32 (cPtr + c * 64#64 + 12#64) = some (BitVec.ofNat 32 cl.isSection) ∧
      loadVal mA i32 (cPtr + c * 64#64 + 56#64) = some (BitVec.ofNat 32 cl.inClosure) ∧
      loadVal mR i32 (basePtr + BitVec.setWidth 64 (BitVec.ofNat 32 cl.baseId) * 32#64 + 4#64) =
        some (BitVec.ofNat 32 d2) ∧
      ((BitVec.setWidth 64 (BitVec.ofNat 32 d2)).toNat < (2#64 : BitVec 64).toNat →
        d2 < 2 ∨ cl.isSection = 1) ∧
      (BitVec.setWidth 64 (BitVec.ofNat 32 cl.isSection) = 1#64 →
        d2 < 2 ∨ cl.isSection = 1) ∧
      ((2#64 : BitVec 64).toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 d2)).toNat →
        BitVec.setWidth 64 (BitVec.ofNat 32 cl.isSection) ≠ 1#64 →
        killed.toNat ≤ c.toNat + 1 ∧
        killed.toNat = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1))) ∧
      ((d2 < 2 ∨ cl.isSection = 1) → BitVec.ofNat 32 cl.inClosure = 0#32 →
        (killed + 1#64).toNat ≤ c.toNat + 1 ∧
        (killed + 1#64).toNat = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1))) ∧
      (BitVec.ofNat 32 cl.inClosure ≠ 0#32 →
        killed.toNat ≤ c.toNat + 1 ∧
        killed.toNat = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1))) := by
  let cellsInit := vkabCadInitCells solA solB base wits
  let cellsCls := atotalClassifyOpenCells base cellsInit op
  let cells3' := atotalRegularizeBool3D base cellsInit adjs op
  have hClsP := vkab_cad_classify_preserves base cellsInit op
  have hc3 : c.toNat < cells3'.length := by rw [hC3Len]; exact hcLt
  have hcI : c.toNat < cellsInit.length := by rw [hInitLen]; exact hcLt
  have hCbLt : (cells3'[c.toNat]'hc3).baseId < base.length := by
    have h1 : (cells3'[c.toNat]'hc3).baseId =
        (cellsCls[c.toNat]'(by rw [hClsP.1]; exact hcI)).baseId :=
      (vkab_cad_prop_fold_preserves cellsCls adjs c.toNat (by rw [hClsP.1]; exact hcI)).1
    rw [h1, (hClsP.2 c.toNat hcI).1]
    exact (vkab_cad_init_base_lt _ _ _ _ _ (List.getElem_mem hcI)).1
  obtain ⟨hCb32, hCs32, _, hCl32, lCb, lCSec, _, lCCl⟩ :=
    vkab_cell3Out_load_fields (cs := cells3') hc3 hMemA
  rw [← vkab_bv64_mul_off cPtr c 64] at lCb lCSec lCCl
  rcases hBases _ hCbLt with ⟨_, hCd32, _, _, _, lCbD2, _, _⟩
  rw [← vkab_u32_mul_off basePtr _ 32 hCb32] at lCbD2
  have hGetB : (base.getD (cells3'[c.toNat]'hc3).baseId default).dim2 =
      (base[(cells3'[c.toNat]'hc3).baseId]'hCbLt).dim2 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbLt]; rfl
  have hKStep := vkab_cad_killed_take_step base cells3' hc3
  dsimp only at hKStep
  have hK1 : (killed + 1#64).toNat = killed.toNat + 1 := vkab_bv64_add1_toNat (by omega)
  refine ⟨hc3, hCbLt, lCb, lCSec, lCCl, lCbD2, fun hD2Lt => ?_, fun hS1 => ?_,
    fun hD2Ge hSNe1 => ?_, fun hLow hCl0 => ?_, fun hClNz => ?_⟩
  · left; rw [vkab_bv32_zext64_toNat _ hCd32] at hD2Lt; exact hD2Lt
  · right; have := congrArg BitVec.toNat hS1; rwa [vkab_bv32_zext64_toNat _ hCs32] at this
  · have hd : ¬ (base[(cells3'[c.toNat]'hc3).baseId]'hCbLt).dim2 < 2 := by
      rw [vkab_bv32_zext64_toNat _ hCd32] at hD2Ge; change 2 ≤ _ at hD2Ge; omega
    have hsN1 : (cells3'[c.toNat]'hc3).isSection ≠ 1 := fun h => hSNe1 (by rw [h]; rfl)
    refine ⟨by omega, ?_⟩
    change _ = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1))
    rw [hKStep, hKEq, hGetB]; simp only [hd, hsN1, or_self, false_and, ↓reduceIte, Nat.add_zero]
    rfl
  · have hc0 : (cells3'[c.toNat]'hc3).inClosure = 0 := by
      have := congrArg BitVec.toNat hCl0
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hCl32] at this
    change (base[(cells3'[c.toNat]'hc3).baseId]'hCbLt).dim2 < 2 ∨
      (cells3'[c.toNat]'hc3).isSection = 1 at hLow
    refine ⟨by omega, ?_⟩
    change _ = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1))
    rw [hK1, hKStep, hKEq, hGetB]; simp only [hLow, hc0, and_self, ↓reduceIte]; rfl
  · have hcNe : (cells3'[c.toNat]'hc3).inClosure ≠ 0 := fun h => hClNz (by rw [h])
    refine ⟨by omega, ?_⟩
    change _ = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1))
    rw [hKStep, hKEq, hGetB]; simp only [hcNe, and_false, ↓reduceIte, Nat.add_zero]; rfl

private theorem vkab_cad_hdr_norm {op nb nc na nsh cCap bCap : Nat}
    (hOp64 : op < 2 ^ 64) (hB64 : nb < 2 ^ 64) (hC64 : nc < 2 ^ 64) (hA64 : na < 2 ^ 64)
    (hS64 : nsh < 2 ^ 64) (hcC64 : cCap < 2 ^ 64) (hbC64 : bCap < 2 ^ 64)
    (hOpLe : (BitVec.ofNat 64 op).toNat ≤ (2#64 : BitVec 64).toNat)
    (hNbPos : BitVec.ofNat 64 nb ≠ 0#64)
    (hNbLe : (BitVec.ofNat 64 nb).toNat ≤ (4096#64 : BitVec 64).toNat)
    (hNcPos : BitVec.ofNat 64 nc ≠ 0#64)
    (hNcLe : (BitVec.ofNat 64 nc).toNat ≤ (16384#64 : BitVec 64).toNat)
    (hNaLe : (BitVec.ofNat 64 na).toNat ≤ (16384#64 : BitVec 64).toNat)
    (hNshLe : (BitVec.ofNat 64 nsh).toNat ≤ (16384#64 : BitVec 64).toNat)
    (hcFit : (BitVec.ofNat 64 nc).toNat ≤ (BitVec.ofNat 64 cCap).toNat)
    (hbFit : (BitVec.ofNat 64 nsh).toNat ≤ (BitVec.ofNat 64 bCap).toNat) :
    op ≤ 2 ∧ 0 < nb ∧ nb ≤ 4096 ∧ 0 < nc ∧ nc ≤ 16384 ∧ na ≤ 16384 ∧ nsh ≤ 16384 ∧
    nc ≤ cCap ∧ nsh ≤ bCap :=
  ⟨vkab_nat_le_of_le hOp64 hOpLe, vkab_nat_pos_of_ne0 hNbPos, vkab_nat_le_of_le hB64 hNbLe,
   vkab_nat_pos_of_ne0 hNcPos, vkab_nat_le_of_le hC64 hNcLe, vkab_nat_le_of_le hA64 hNaLe,
   vkab_nat_le_of_le hS64 hNshLe, vkab_nat_le_of_bv_le hC64 hcC64 hcFit,
   vkab_nat_le_of_bv_le hS64 hbC64 hbFit⟩

private theorem vkab_cad_cls_join_ok {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {scrCap op d2 sf sl p cid : Nat} {kv : BitVec 64}
    (hCidLt : cid < wits.length) (hGetW : wits.getD (sf + p) default = wits[cid]'hCidLt)
    (hd2e : d2 = 2) (hs0 : p % 2 = 0)
    (hu0 : (if p = 0 ∨ p + 1 = sl then 1 else 0) = 0)
    (hOkA : VkabSolidDescValid solA ∧ vkabInCoord (wits[cid]'hCidLt).wit.x ∧
      vkabInCoord (wits[cid]'hCidLt).wit.y ∧ vkabInCoord (wits[cid]'hCidLt).wit.z ∧
      solA.nodes.length ≤ scrCap)
    (hOkB : VkabSolidDescValid solB ∧ vkabInCoord (wits[cid]'hCidLt).wit.x ∧
      vkabInCoord (wits[cid]'hCidLt).wit.y ∧ vkabInCoord (wits[cid]'hCidLt).wit.z ∧
      solB.nodes.length ≤ scrCap)
    (hA1 : vkabClassifyPointCsg solA (wits[cid]'hCidLt).wit ≤ 1)
    (hB1 : vkabClassifyPointCsg solB (wits[cid]'hCidLt).wit ≤ 1)
    (hK : atotalBoolOpBit op (vkabClassifyPointCsg solA (wits[cid]'hCidLt).wit)
      (vkabClassifyPointCsg solB (wits[cid]'hCidLt).wit) = kv.toNat)
    (hKv : kv = BitVec.ofNat 64 kv.toNat) :
    let unbN := if p = 0 ∨ p + 1 = sl then 1 else 0
    let inAN := if d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 then
      vkabClassifyPointCsg solA (wits.getD (sf + p) default).wit else 0
    let inBN := if d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 then
      vkabClassifyPointCsg solB (wits.getD (sf + p) default).wit else 0
    let keepN := if d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 then atotalBoolOpBit op inAN inBN else 0
    BitVec.ofNat 64 (vkabClassifyPointCsg solA (wits[cid]'hCidLt).wit) = BitVec.ofNat 64 inAN ∧
    BitVec.ofNat 64 (vkabClassifyPointCsg solB (wits[cid]'hCidLt).wit) = BitVec.ofNat 64 inBN ∧
    kv = BitVec.ofNat 64 keepN ∧
    (d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 →
      VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
      solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
      vkabInCoord (wits[cid]'hCidLt).wit.x ∧ vkabInCoord (wits[cid]'hCidLt).wit.y ∧
      vkabInCoord (wits[cid]'hCidLt).wit.z ∧
      vkabClassifyPointCsg solA (wits[cid]'hCidLt).wit ≤ 1 ∧
      vkabClassifyPointCsg solB (wits[cid]'hCidLt).wit ≤ 1) :=
  ⟨by simp only [hd2e, hs0, hu0, and_self, ↓reduceIte, hGetW],
   by simp only [hd2e, hs0, hu0, and_self, ↓reduceIte, hGetW],
   by simp only [hd2e, hs0, hu0, and_self, ↓reduceIte, hGetW, hK, ← hKv],
   fun _ => ⟨hOkA.1, hOkB.1, hOkA.2.2.2.2, hOkB.2.2.2.2, hOkA.2.1, hOkA.2.2.1, hOkA.2.2.2.1,
     hA1, hB1⟩⟩

private theorem vkab_cad_cls_skip_ok {solA solB : VkabSolidDescModel}
    {wits : List VkabCellWitnessModel} {scrCap op d2 sf sl p cid : Nat}
    (hCidLt : cid < wits.length)
    (hNot : ¬ (d2 = 2 ∧ p % 2 = 0 ∧ (if p = 0 ∨ p + 1 = sl then 1 else 0) = 0)) :
    let unbN := if p = 0 ∨ p + 1 = sl then 1 else 0
    let inAN := if d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 then
      vkabClassifyPointCsg solA (wits.getD (sf + p) default).wit else 0
    let inBN := if d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 then
      vkabClassifyPointCsg solB (wits.getD (sf + p) default).wit else 0
    let keepN := if d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 then atotalBoolOpBit op inAN inBN else 0
    0#64 = BitVec.ofNat 64 inAN ∧ 0#64 = BitVec.ofNat 64 inBN ∧ 0#64 = BitVec.ofNat 64 keepN ∧
    (d2 = 2 ∧ p % 2 = 0 ∧ unbN = 0 →
      VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
      solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
      vkabInCoord (wits[cid]'hCidLt).wit.x ∧ vkabInCoord (wits[cid]'hCidLt).wit.y ∧
      vkabInCoord (wits[cid]'hCidLt).wit.z ∧
      vkabClassifyPointCsg solA (wits[cid]'hCidLt).wit ≤ 1 ∧
      vkabClassifyPointCsg solB (wits[cid]'hCidLt).wit ≤ 1) :=
  ⟨by simp only [hNot, ↓reduceIte], by simp only [hNot, ↓reduceIte],
   by simp only [hNot, ↓reduceIte], fun h => absurd h hNot⟩

private abbrev VkabCadLoop1BaseInv (cPtr bfPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (sheetsLen scrCap op : Nat) (RestHdr : Mem 64 → Prop) (sumSt b : BitVec 64)
    (m1 : Mem 64) : Prop :=
  b.toNat ≤ base.length ∧ sumSt.toNat ≤ wits.length ∧
  sumSt.toNat = atotalStackPrefixSum base b.toNat ∧
  (∀ (k : Nat) (_ : k < b.toNat) (hkL : k < base.length),
    VkabCadBaseOk solA solB base wits scrCap k hkL) ∧
  (VkabAtotalCell3OutArrayAt cPtr
     (atotalClassifyOpenCells base (vkabCadInitPrefix solA solB base wits b.toNat) op) ⋆
   VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * sumSt.toNat))
     (wits.length - sumSt.toNat) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m1

private abbrev VkabCadLoop1StackInv (cPtr bfPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (sheetsLen scrCap op b d2 sf sl : Nat) (sumSt : BitVec 64) (RestHdr : Mem 64 → Prop)
    (p : BitVec 64) (m2 : Mem 64) : Prop :=
  p.toNat ≤ sl ∧
  (∀ q, q < p.toNat → VkabCadWitOk solA solB wits scrCap d2 sf sl q) ∧
  (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
     (vkabCadInitPrefix solA solB base wits b ++
      (vkabCadInitStack solA solB wits b d2 sf sl).take p.toNat) op) ⋆
   VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
     (wits.length - (sumSt.toNat + p.toNat)) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m2

private abbrev VkabCadLoop1ClsInv (cPtr bfPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (sheetsLen scrCap op b d2 sf sl : Nat) (sumSt p : BitVec 64)
    (hCidLt : sumSt.toNat + p.toNat < wits.length)
    (RestHdr : Mem 64 → Prop) (inA inB keep : BitVec 64) (m3 : Mem 64) : Prop :=
  let unbN := if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0
  let inAN := if d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
    vkabClassifyPointCsg solA (wits.getD (sf + p.toNat) default).wit else 0
  let inBN := if d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
    vkabClassifyPointCsg solB (wits.getD (sf + p.toNat) default).wit else 0
  let keepN := if d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then atotalBoolOpBit op inAN inBN else 0
  inA = BitVec.ofNat 64 inAN ∧ inB = BitVec.ofNat 64 inBN ∧ keep = BitVec.ofNat 64 keepN ∧
  (d2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 →
    VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
    solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
    vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.x ∧
    vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.y ∧
    vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.z ∧
    vkabClassifyPointCsg solA (wits[sumSt.toNat + p.toNat]'hCidLt).wit ≤ 1 ∧
    vkabClassifyPointCsg solB (wits[sumSt.toNat + p.toNat]'hCidLt).wit ≤ 1) ∧
  (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
     (vkabCadInitPrefix solA solB base wits b ++
      (vkabCadInitStack solA solB wits b d2 sf sl).take p.toNat) op) ⋆
   VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
     (wits.length - (sumSt.toNat + p.toNat)) ⋆
   VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m3

private abbrev VkabCadLoop2Inv (cPtr bfPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (adjs : List AtotalCadAdjModel) (sheetsLen op : Nat) (RestHdr : Mem 64 → Prop)
    (a : BitVec 64) (mA : Mem 64) : Prop :=
  let cellsInit := vkabCadInitCells solA solB base wits
  let cellsCls := atotalClassifyOpenCells base cellsInit op
  a.toNat ≤ adjs.length ∧
  (∀ (k : Nat) (_ : k < a.toNat) (hkL : k < adjs.length),
    let ad := adjs[k]'hkL
    ad.lowCell < wits.length ∧ ad.openCell < wits.length ∧
    ¬ atotalIsOpen3DCell base cellsInit ad.lowCell ∧
    atotalIsOpen3DCell base cellsInit ad.openCell) ∧
  (VkabAtotalCell3OutArrayAt cPtr ((adjs.take a.toNat).foldl atotalPropAdjStep cellsCls) ⋆
   VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) mA

private abbrev VkabCadLoop4Inv (cPtr bfPtr : BitVec 64) (solA solB : VkabSolidDescModel)
    (base : List AtotalBaseCell2DModel) (wits : List VkabCellWitnessModel)
    (adjs : List AtotalCadAdjModel) (sheets : List AtotalSheetModel)
    (op : Nat) (RestHdr : Mem 64 → Prop) (nOut s : BitVec 64) (mS : Mem 64) : Prop :=
  let cells3' := atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op
  s.toNat ≤ sheets.length ∧ nOut.toNat ≤ s.toNat ∧
  nOut.toNat = (atotalExtractRegBoundary cells3' (sheets.take s.toNat)).length ∧
  (∀ (k : Nat) (_ : k < s.toNat) (hkL : k < sheets.length),
    let sh := sheets[k]'hkL
    sh.sheetId = k ∧ sh.cellBelow < wits.length ∧ sh.cellAbove < wits.length ∧
    sh.cellBelow ≠ sh.cellAbove) ∧
  (VkabAtotalCell3OutArrayAt cPtr cells3' ⋆
   VkabAtotalBndFaceArrayAt bfPtr (atotalExtractRegBoundary cells3' (sheets.take s.toNat)) ⋆
   VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat)) (sheets.length - nOut.toNat) ⋆
   RestHdr) mS

private theorem vkab_cad_loop1_wit_ok {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} {b sumSt p : BitVec 64}
    (hbLt : b.toNat < base.length) (hpLt : p.toNat < (base[b.toNat]'hbLt).stackLen)
    (hCidLt : sumSt.toNat + p.toNat < wits.length) (hW64 : wits.length < 2 ^ 64)
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) = sumSt)
    (hSfSum : (base[b.toNat]'hbLt).stackFirst = sumSt.toNat)
    (hWid64 : (wits[sumSt.toNat + p.toNat]'hCidLt).cellId < 2 ^ 64)
    (hUnb64 : (wits[sumSt.toNat + p.toNat]'hCidLt).isUnbounded < 2 ^ 64) :
    let sf := (base[b.toNat]'hbLt).stackFirst
    let sl := (base[b.toNat]'hbLt).stackLen
    let unbN : Nat := if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0
    let w := wits[sumSt.toNat + p.toNat]'hCidLt
    let V := VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap
    wits.getD (sf + p.toNat) default = w ∧
    (BitVec.ofNat 64 w.cellId ≠ BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p → ¬ V) ∧
    (BitVec.ofNat 64 w.isUnbounded ≠ BitVec.ofNat 64 unbN → ¬ V) ∧
    (BitVec.ofNat 64 w.cellId = BitVec.setWidth 64 (BitVec.ofNat 32 sf) + p →
      w.cellId = sf + p.toNat) ∧
    (BitVec.ofNat 64 w.isUnbounded = BitVec.ofNat 64 unbN → w.isUnbounded = unbN) := by
  have hGetW : wits.getD ((base[b.toNat]'hbLt).stackFirst + p.toNat) default =
      wits[sumSt.toNat + p.toNat]'hCidLt := by
    rw [hSfSum, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCidLt]; rfl
  have hCidBv : (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackFirst) + p).toNat =
      (base[b.toNat]'hbLt).stackFirst + p.toNat := by
    rw [hSfEq, BitVec.toNat_add, hSfSum, Nat.mod_eq_of_lt (by omega)]
  refine ⟨hGetW, fun h0 hV => h0 (by
      have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2 p.toNat hpLt).1
      rw [hGetW] at h1; rw [h1, ← vkab_bv64_eq_ofNat hCidBv]),
    fun h0 hV => h0 (by
      have h1 := ((hV.2.2.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2 p.toNat hpLt).2.1
      rw [hGetW] at h1; rw [h1]),
    fun hEq => by
      have := congrArg BitVec.toNat hEq
      rwa [vkab_bv64_ofNat_toNat hWid64, hCidBv] at this,
    fun hEq => by
      have := congrArg BitVec.toNat hEq
      rwa [vkab_bv64_ofNat_toNat hUnb64, vkab_bv64_ofNat_toNat (by split <;> omega)] at this⟩

private theorem vkab_cad_loop1_base_step {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {sheetsLen op : Nat} {b sumSt p : BitVec 64} {RestHdr : Mem 64 → Prop} {m2 : Mem 64}
    (hbLt : b.toNat < base.length) (hW64 : wits.length < 2 ^ 64)
    (hSl32 : (base[b.toNat]'hbLt).stackLen < 2 ^ 32)
    (hSlBd : (base[b.toNat]'hbLt).stackLen ≤ wits.length - sumSt.toNat)
    (hSumPref : sumSt.toNat = atotalStackPrefixSum base b.toNat)
    (hpLe : p.toNat ≤ (base[b.toNat]'hbLt).stackLen)
    (hpDone : (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackLen)).toNat ≤ p.toNat)
    (hMemP : (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
        (vkabCadInitPrefix solA solB base wits b.toNat ++
         (vkabCadInitStack solA solB wits b.toNat (base[b.toNat]'hbLt).dim2
           (base[b.toNat]'hbLt).stackFirst (base[b.toNat]'hbLt).stackLen).take p.toNat) op) ⋆
      VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
        (wits.length - (sumSt.toNat + p.toNat)) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m2) :
    p.toNat = (base[b.toNat]'hbLt).stackLen ∧
    (sumSt + BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackLen)).toNat =
      sumSt.toNat + (base[b.toNat]'hbLt).stackLen ∧
    sumSt.toNat + (base[b.toNat]'hbLt).stackLen = atotalStackPrefixSum base (b.toNat + 1) ∧
    (VkabAtotalCell3OutArrayAt cPtr
       (atotalClassifyOpenCells base (vkabCadInitPrefix solA solB base wits (b.toNat + 1)) op) ⋆
     VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64
         (64 * (sumSt.toNat + (base[b.toNat]'hbLt).stackLen)))
       (wits.length - (sumSt.toNat + (base[b.toNat]'hbLt).stackLen)) ⋆
     VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m2 := by
  have hSlN := vkab_bv32_zext64_toNat _ hSl32
  have hpEq : p.toNat = (base[b.toNat]'hbLt).stackLen := by rw [hSlN] at hpDone; omega
  refine ⟨hpEq, by rw [BitVec.toNat_add, hSlN, Nat.mod_eq_of_lt (by omega)],
    by simp only [atotalStackPrefixSum, List.getElem?_eq_getElem hbLt, ← hSumPref], ?_⟩
  rw [hpEq, List.take_of_length_le (by simp [vkabCadInitStack])] at hMemP
  rwa [vkab_cad_init_prefix_succ solA solB base wits hbLt]

private theorem vkab_cad_loop1_skip_inv {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {sheetsLen scrCap op b d2 sf sl : Nat} {sumSt p : BitVec 64}
    {hCidLt : sumSt.toNat + p.toNat < wits.length} {RestHdr : Mem 64 → Prop} {m2 : Mem 64}
    (hNot : ¬ (d2 = 2 ∧ p.toNat % 2 = 0 ∧ (if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0) = 0))
    (hMemP : (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
        (vkabCadInitPrefix solA solB base wits b ++
         (vkabCadInitStack solA solB wits b d2 sf sl).take p.toNat) op) ⋆
      VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
        (wits.length - (sumSt.toNat + p.toNat)) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m2) :
    VkabCadLoop1ClsInv cPtr bfPtr solA solB base wits sheetsLen scrCap op b d2 sf sl
      sumSt p hCidLt RestHdr 0#64 0#64 0#64 m2 := by
  have hSk := vkab_cad_cls_skip_ok (solA := solA) (solB := solB) (scrCap := scrCap) (op := op)
    (d2 := d2) (sf := sf) (sl := sl) (p := p.toNat) hCidLt hNot
  exact ⟨hSk.1, hSk.2.1, hSk.2.2.1, hSk.2.2.2, hMemP⟩

private theorem vkab_cad_loop1_stack_next {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {sheetsLen scrCap op b d2 sf sl : Nat} {sumSt p : BitVec 64}
    {RestHdr : Mem 64 → Prop} {m4 : Mem 64}
    (hpLt : p.toNat < sl) (hp1 : (p + 1#64).toNat = p.toNat + 1)
    (hCidLt : sumSt.toNat + p.toNat < wits.length)
    (hGetW : wits.getD (sf + p.toNat) default = wits[sumSt.toNat + p.toNat]'hCidLt)
    (hWidE : (wits[sumSt.toNat + p.toNat]'hCidLt).cellId = sf + p.toNat)
    (hUnbE : (wits[sumSt.toNat + p.toNat]'hCidLt).isUnbounded =
      if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0)
    (hOpenOk : d2 = 2 ∧ p.toNat % 2 = 0 ∧ (if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0) = 0 →
      VkabSolidDescValid solA ∧ VkabSolidDescValid solB ∧
      solA.nodes.length ≤ scrCap ∧ solB.nodes.length ≤ scrCap ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.x ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.y ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.z ∧
      vkabClassifyPointCsg solA (wits[sumSt.toNat + p.toNat]'hCidLt).wit ≤ 1 ∧
      vkabClassifyPointCsg solB (wits[sumSt.toNat + p.toNat]'hCidLt).wit ≤ 1)
    (hPrevP : ∀ q, q < p.toNat → VkabCadWitOk solA solB wits scrCap d2 sf sl q)
    (hMem4 : (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
        (vkabCadInitPrefix solA solB base wits b ++
         (vkabCadInitStack solA solB wits b d2 sf sl).take (p.toNat + 1)) op) ⋆
      VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + (p.toNat + 1))))
        (wits.length - (sumSt.toNat + (p.toNat + 1))) ⋆
      VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m4) :
    VkabCadLoop1StackInv cPtr bfPtr solA solB base wits sheetsLen scrCap op b d2 sf sl
      sumSt RestHdr (p + 1#64) m4 := by
  dsimp only [VkabCadLoop1StackInv]; rw [hp1]
  refine ⟨by omega, fun q hq => ?_, hMem4⟩
  by_cases hqp : q = p.toNat
  · subst hqp; dsimp only [VkabCadWitOk]; rw [hGetW]; exact ⟨hWidE, hUnbE, hOpenOk⟩
  · exact hPrevP q (by omega)

private theorem vkab_cad_loop2_next {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheetsLen op : Nat} {RestHdr : Mem 64 → Prop}
    {a : BitVec 64} {mA' : Mem 64}
    (haLt : a.toNat < adjs.length) (ha1 : (a + 1#64).toNat = a.toNat + 1)
    (hLoN : (adjs[a.toNat]'haLt).lowCell < wits.length)
    (hOpN : (adjs[a.toNat]'haLt).openCell < wits.length)
    (hLoNotOpen : ¬ atotalIsOpen3DCell base (vkabCadInitCells solA solB base wits)
      (adjs[a.toNat]'haLt).lowCell)
    (hOpOpen : atotalIsOpen3DCell base (vkabCadInitCells solA solB base wits)
      (adjs[a.toNat]'haLt).openCell)
    (hPrevA : ∀ (k : Nat) (_ : k < a.toNat) (hkL : k < adjs.length),
      let ad := adjs[k]'hkL
      ad.lowCell < wits.length ∧ ad.openCell < wits.length ∧
      ¬ atotalIsOpen3DCell base (vkabCadInitCells solA solB base wits) ad.lowCell ∧
      atotalIsOpen3DCell base (vkabCadInitCells solA solB base wits) ad.openCell)
    (hMemA' : (VkabAtotalCell3OutArrayAt cPtr (atotalPropAdjStep
        ((adjs.take a.toNat).foldl atotalPropAdjStep
          (atotalClassifyOpenCells base (vkabCadInitCells solA solB base wits) op))
        (adjs[a.toNat]'haLt)) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) mA') :
    VkabCadLoop2Inv cPtr bfPtr solA solB base wits adjs sheetsLen op RestHdr (a + 1#64) mA' := by
  dsimp only [VkabCadLoop2Inv]; rw [ha1]
  refine ⟨by omega, fun k hk hkL => ?_, ?_⟩
  · by_cases hka : k = a.toNat
    · subst hka; exact ⟨hLoN, hOpN, hLoNotOpen, hOpOpen⟩
    · exact hPrevA k (by omega) hkL
  · rwa [List.take_succ_eq_append_getElem haLt, List.foldl_append, List.foldl_cons, List.foldl_nil]

private theorem vkab_cad_loop4_emit_next {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {op : Nat} {RestHdr : Mem 64 → Prop} {nOut s : BitVec 64} {mS' : Mem 64}
    (hsLt : s.toNat < sheets.length) (hs1 : (s + 1#64).toNat = s.toNat + 1)
    (hNO1 : (nOut + 1#64).toNat = nOut.toNat + 1) (hNOutLe : nOut.toNat ≤ s.toNat)
    (hSidE : (sheets[s.toNat]'hsLt).sheetId = s.toNat)
    (hCbN : (sheets[s.toNat]'hsLt).cellBelow < wits.length)
    (hCaN : (sheets[s.toNat]'hsLt).cellAbove < wits.length)
    (hCbNe : (sheets[s.toNat]'hsLt).cellBelow ≠ (sheets[s.toNat]'hsLt).cellAbove)
    (hLenN : nOut.toNat + 1 = (atotalExtractRegBoundary
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
      (sheets.take (s.toNat + 1))).length)
    (hPrevSh : ∀ (k : Nat) (_ : k < s.toNat) (hkL : k < sheets.length),
      let sh := sheets[k]'hkL
      sh.sheetId = k ∧ sh.cellBelow < wits.length ∧ sh.cellAbove < wits.length ∧
      sh.cellBelow ≠ sh.cellAbove)
    (hS8 : (VkabAtotalCell3OutArrayAt cPtr
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
      VkabAtotalBndFaceArrayAt bfPtr (atotalExtractRegBoundary
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
        (sheets.take (s.toNat + 1))) ⋆
      VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * (nOut.toNat + 1)))
        (sheets.length - (nOut.toNat + 1)) ⋆ RestHdr) mS') :
    VkabCadLoop4Inv cPtr bfPtr solA solB base wits adjs sheets op RestHdr
      (nOut + 1#64) (s + 1#64) mS' := by
  dsimp only [VkabCadLoop4Inv]; rw [hs1, hNO1]
  refine ⟨by omega, by omega, hLenN, fun k hk hkL => ?_, hS8⟩
  by_cases hks : k = s.toNat
  · subst hks; exact ⟨hSidE, hCbN, hCaN, hCbNe⟩
  · exact hPrevSh k (by omega) hkL

private theorem vkab_cad_loop4_skip_next {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {op : Nat} {RestHdr : Mem 64 → Prop} {nOut s : BitVec 64} {mS : Mem 64}
    (hsLt : s.toNat < sheets.length) (hs1 : (s + 1#64).toNat = s.toNat + 1)
    (hNOutLe : nOut.toNat ≤ s.toNat)
    (hSidE : (sheets[s.toNat]'hsLt).sheetId = s.toNat)
    (hCbN : (sheets[s.toNat]'hsLt).cellBelow < wits.length)
    (hCaN : (sheets[s.toNat]'hsLt).cellAbove < wits.length)
    (hCbNe : (sheets[s.toNat]'hsLt).cellBelow ≠ (sheets[s.toNat]'hsLt).cellAbove)
    (hSameB : atotalExtractRegBoundary
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
      (sheets.take (s.toNat + 1)) =
      atotalExtractRegBoundary
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
      (sheets.take s.toNat))
    (hNOutEq : nOut.toNat = (atotalExtractRegBoundary
      (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
      (sheets.take s.toNat)).length)
    (hPrevSh : ∀ (k : Nat) (_ : k < s.toNat) (hkL : k < sheets.length),
      let sh := sheets[k]'hkL
      sh.sheetId = k ∧ sh.cellBelow < wits.length ∧ sh.cellAbove < wits.length ∧
      sh.cellBelow ≠ sh.cellAbove)
    (hMemS : (VkabAtotalCell3OutArrayAt cPtr
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
      VkabAtotalBndFaceArrayAt bfPtr (atotalExtractRegBoundary
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op)
        (sheets.take s.toNat)) ⋆
      VkabU32x8Slots (bfPtr + BitVec.ofNat 64 (32 * nOut.toNat))
        (sheets.length - nOut.toNat) ⋆ RestHdr) mS) :
    VkabCadLoop4Inv cPtr bfPtr solA solB base wits adjs sheets op RestHdr nOut (s + 1#64) mS := by
  dsimp only [VkabCadLoop4Inv]; rw [hs1, hSameB]
  refine ⟨by omega, by omega, hNOutEq, fun k hk hkL => ?_, hMemS⟩
  by_cases hks : k = s.toNat
  · subst hks; exact ⟨hSidE, hCbN, hCaN, hCbNe⟩
  · exact hPrevSh k (by omega) hkL

private theorem vkab_cad_loop1_base_next {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {sheetsLen scrCap op : Nat} {RestHdr : Mem 64 → Prop} {b sumSt p : BitVec 64} {m2 : Mem 64}
    (hbLt : b.toNat < base.length) (hb1 : (b + 1#64).toNat = b.toNat + 1)
    (hW64 : wits.length < 2 ^ 64)
    (hSl32 : (base[b.toNat]'hbLt).stackLen < 2 ^ 32)
    (hSlBd : (base[b.toNat]'hbLt).stackLen ≤ wits.length - sumSt.toNat)
    (hSumPref : sumSt.toNat = atotalStackPrefixSum base b.toNat)
    (hpLe : p.toNat ≤ (base[b.toNat]'hbLt).stackLen)
    (hpDone : (BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackLen)).toNat ≤ p.toNat)
    (hBidE : (base[b.toNat]'hbLt).baseId = b.toNat) (hD2Bd : (base[b.toNat]'hbLt).dim2 ≤ 2)
    (hSlPos : 0 < (base[b.toNat]'hbLt).stackLen) (hSlOddN : (base[b.toNat]'hbLt).stackLen % 2 = 1)
    (hSfSum : (base[b.toNat]'hbLt).stackFirst = sumSt.toNat)
    (hPrevB : ∀ (k : Nat) (_ : k < b.toNat) (hkL : k < base.length),
      VkabCadBaseOk solA solB base wits scrCap k hkL)
    (hPrevP : ∀ q, q < p.toNat → VkabCadWitOk solA solB wits scrCap (base[b.toNat]'hbLt).dim2
      (base[b.toNat]'hbLt).stackFirst (base[b.toNat]'hbLt).stackLen q)
    (hMemP : (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
        (vkabCadInitPrefix solA solB base wits b.toNat ++
         (vkabCadInitStack solA solB wits b.toNat (base[b.toNat]'hbLt).dim2
           (base[b.toNat]'hbLt).stackFirst (base[b.toNat]'hbLt).stackLen).take p.toNat) op) ⋆
      VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
        (wits.length - (sumSt.toNat + p.toNat)) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) m2) :
    VkabCadLoop1BaseInv cPtr bfPtr solA solB base wits sheetsLen scrCap op RestHdr
      (sumSt + BitVec.setWidth 64 (BitVec.ofNat 32 (base[b.toNat]'hbLt).stackLen))
      (b + 1#64) m2 := by
  obtain ⟨hpEq, hSumAdd, hPrefAdd, hMemNext⟩ :=
    vkab_cad_loop1_base_step hbLt hW64 hSl32 hSlBd hSumPref hpLe hpDone hMemP
  dsimp only [VkabCadLoop1BaseInv]; rw [hb1, hSumAdd]
  refine ⟨by omega, by omega, hPrefAdd, fun k hk hkL => ?_, hMemNext⟩
  by_cases hkb : k = b.toNat
  · subst hkb
    exact ⟨hBidE, hD2Bd, hSlPos, hSlOddN, hSfSum.trans hSumPref, by omega,
      fun q hq => hPrevP q (by omega)⟩
  · exact hPrevB k (by omega) hkL

private theorem vkab_cad_loop1_init_inv {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {sheetsLen scrCap op : Nat} {RestHdr : Mem 64 → Prop} {m : Mem 64}
    (hMem0 : (VkabAtotalCell3Slots cPtr wits.length ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆
      RestHdr) m) :
    VkabCadLoop1BaseInv cPtr bfPtr solA solB base wits sheetsLen scrCap op RestHdr 0#64 0#64 m := by
  dsimp only [VkabCadLoop1BaseInv]
  refine ⟨Nat.zero_le _, Nat.zero_le _, rfl, fun _ hk _ => by simp at hk, ?_⟩
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, vkabCadInitPrefix, List.range_zero,
    List.flatMap_nil, atotalClassifyOpenCells, List.map_nil, VkabAtotalCell3OutArrayAt,
    Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMem0

private theorem vkab_cad_loop1_done {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {scrCap op cCap bCap : Nat} {RestHdr : Mem 64 → Prop} {b sumSt : BitVec 64} {m1 : Mem 64}
    (hB64 : base.length < 2 ^ 64) (hW64 : wits.length < 2 ^ 64)
    (hbLe : b.toNat ≤ base.length) (hbDone : (BitVec.ofNat 64 base.length).toNat ≤ b.toNat)
    (hSumPref : sumSt.toNat = atotalStackPrefixSum base b.toNat)
    (hMemB : (VkabAtotalCell3OutArrayAt cPtr
        (atotalClassifyOpenCells base (vkabCadInitPrefix solA solB base wits b.toNat) op) ⋆
      VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * sumSt.toNat))
        (wits.length - sumSt.toNat) ⋆ VkabU32x8Slots bfPtr sheets.length ⋆ RestHdr) m1) :
    b.toNat = base.length ∧
    (sumSt ≠ BitVec.ofNat 64 wits.length →
      ¬ VkabCadEscalateValid solA solB base wits adjs sheets scrCap op cCap bCap) ∧
    (sumSt = BitVec.ofNat 64 wits.length →
      atotalStackPrefixSum base base.length = wits.length ∧
      (vkabCadInitCells solA solB base wits).length = wits.length ∧
      (VkabAtotalCell3OutArrayAt cPtr
         (atotalClassifyOpenCells base (vkabCadInitCells solA solB base wits) op) ⋆
       VkabU32x8Slots bfPtr sheets.length ⋆ RestHdr) m1) := by
  rw [vkab_bv64_ofNat_toNat hB64] at hbDone
  have hbEnd : b.toNat = base.length := by omega
  refine ⟨hbEnd, fun h0 hV => h0 (by
      rw [hbEnd] at hSumPref
      exact vkab_bv64_eq_ofNat (hSumPref.trans hV.2.2.2.2.2.2.2.2.2.1)),
    fun hSumEq => ?_⟩
  have hSumAll : sumSt.toNat = wits.length := by
    have := congrArg BitVec.toNat hSumEq; rwa [vkab_bv64_ofNat_toNat hW64] at this
  rw [hbEnd] at hSumPref hMemB
  rw [hSumAll, Nat.sub_self] at hMemB; simp only [VkabAtotalCell3Slots] at hMemB
  refine ⟨hSumPref.symm.trans hSumAll,
    (vkab_cad_init_prefix_len solA solB base wits base.length (Nat.le_refl _)).trans
      (hSumPref.symm.trans hSumAll), by fperm hMemB⟩

private theorem vkab_cad_loop4_init_inv {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {adjs : List AtotalCadAdjModel} {sheets : List AtotalSheetModel}
    {op : Nat} {RestHdr : Mem 64 → Prop} {mA : Mem 64}
    (hMemA : (VkabAtotalCell3OutArrayAt cPtr
        (atotalRegularizeBool3D base (vkabCadInitCells solA solB base wits) adjs op) ⋆
      VkabU32x8Slots bfPtr sheets.length ⋆ RestHdr) mA) :
    VkabCadLoop4Inv cPtr bfPtr solA solB base wits adjs sheets op RestHdr 0#64 0#64 mA := by
  dsimp only [VkabCadLoop4Inv]
  refine ⟨Nat.zero_le _, Nat.zero_le _,
    by simp [atotalExtractRegBoundary, atotalExtractRegBoundaryAux],
    fun _ hk _ => by simp at hk, ?_⟩
  simp only [show (0#64 : BitVec 64).toNat = 0 from rfl, List.take_zero,
    atotalExtractRegBoundary, atotalExtractRegBoundaryAux, VkabAtotalBndFaceArrayAt,
    Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMemA

private theorem vkab_cad_cls_join_inv {cPtr bfPtr : BitVec 64} {solA solB : VkabSolidDescModel}
    {base : List AtotalBaseCell2DModel} {wits : List VkabCellWitnessModel}
    {sheetsLen scrCap op b d2 sf sl : Nat} {sumSt p kv : BitVec 64}
    {hCidLt : sumSt.toNat + p.toNat < wits.length} {RestHdr : Mem 64 → Prop} {mB : Mem 64}
    (hGetW : wits.getD (sf + p.toNat) default = wits[sumSt.toNat + p.toNat]'hCidLt)
    (hd2e : d2 = 2) (hs0 : p.toNat % 2 = 0)
    (hu0 : (if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0) = 0)
    (hOkA : VkabSolidDescValid solA ∧ vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.x ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.y ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.z ∧ solA.nodes.length ≤ scrCap)
    (hOkB : VkabSolidDescValid solB ∧ vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.x ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.y ∧
      vkabInCoord (wits[sumSt.toNat + p.toNat]'hCidLt).wit.z ∧ solB.nodes.length ≤ scrCap)
    (hA1 : vkabClassifyPointCsg solA (wits[sumSt.toNat + p.toNat]'hCidLt).wit ≤ 1)
    (hB1 : vkabClassifyPointCsg solB (wits[sumSt.toNat + p.toNat]'hCidLt).wit ≤ 1)
    (hK : atotalBoolOpBit op (vkabClassifyPointCsg solA (wits[sumSt.toNat + p.toNat]'hCidLt).wit)
      (vkabClassifyPointCsg solB (wits[sumSt.toNat + p.toNat]'hCidLt).wit) = kv.toNat)
    (hKv : kv = BitVec.ofNat 64 kv.toNat)
    (hMemB : (VkabAtotalCell3OutArrayAt cPtr (atotalClassifyOpenCells base
        (vkabCadInitPrefix solA solB base wits b ++
         (vkabCadInitStack solA solB wits b d2 sf sl).take p.toNat) op) ⋆
      VkabAtotalCell3Slots (cPtr + BitVec.ofNat 64 (64 * (sumSt.toNat + p.toNat)))
        (wits.length - (sumSt.toNat + p.toNat)) ⋆ VkabU32x8Slots bfPtr sheetsLen ⋆ RestHdr) mB) :
    VkabCadLoop1ClsInv cPtr bfPtr solA solB base wits sheetsLen scrCap op b d2 sf sl sumSt p
      hCidLt RestHdr (BitVec.ofNat 64 (vkabClassifyPointCsg solA
        (wits[sumSt.toNat + p.toNat]'hCidLt).wit))
      (BitVec.ofNat 64 (vkabClassifyPointCsg solB (wits[sumSt.toNat + p.toNat]'hCidLt).wit))
      kv mB :=
  let hJ := vkab_cad_cls_join_ok (kv := kv) hCidLt hGetW hd2e hs0 hu0 hOkA hOkB hA1 hB1 hK hKv
  ⟨hJ.1, hJ.2.1, hJ.2.2.1, hJ.2.2.2, hMemB⟩

private theorem vkab_cad_cls_fail_rc {Q : Cont [i64]} {rc : BitVec 64} {mx : Mem 64} {V : Prop}
    (hF3 : ∀ mx, ¬ V → Q (3#64, ()) mx) (hF5 : ∀ mx, ¬ V → Q (5#64, ()) mx)
    (hD : rc = 3#64 ∨ rc = 5#64) (hNot : ¬ V) : Q (rc, ()) mx ∧ rc ≠ 1#64 := by
  rcases hD with rfl | rfl
  · exact ⟨hF3 mx hNot, by decide⟩
  · exact ⟨hF5 mx hNot, by decide⟩

private theorem vkab_cad_open_conds {d2 sl : Nat} {p : BitVec 64} (hD232 : d2 < 2 ^ 32)
    (hD2Eq : BitVec.setWidth 64 (BitVec.ofNat 32 d2) = 2#64)
    (hSec0 : p &&& 1#64 = 0#64)
    (hUnb0 : BitVec.ofNat 64 (if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0) = 0#64) :
    d2 = 2 ∧ p.toNat % 2 = 0 ∧ (if p.toNat = 0 ∨ p.toNat + 1 = sl then 1 else 0) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg BitVec.toNat hD2Eq; rwa [vkab_bv32_zext64_toNat _ hD232] at this
  · have := congrArg BitVec.toNat hSec0
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
    exact this
  · have := congrArg BitVec.toNat hUnb0
    rwa [vkab_bv64_ofNat_toNat (by split <;> omega)] at this

/-! ## 4. Function `18`: `brep_vkab_cad_escalate_regularize_wp` -/

/-- 18. `brep_vkab_cad_escalate_regularize_wp` (3D Collins CAD escalation & regularization). -/
public theorem vkab_cad_escalate_regularize_wp (Γ : Env)
    (hCls : Γ.Has "brep_vkab_classify_point_csg" vkabClassifyPointCsgSpec) :
    ∀ xs m Q X, vkabCadEscalateRegularizeSpec xs m Q X →
      Func.wp Γ brep_vkab_cad_escalate_regularize.body xs m Q X := by
  dsimp [brep_vkab_cad_escalate_regularize]
  rintro ⟨inpPtr, outPtr, ⟨⟩⟩ m Q X hPre
  dsimp only [Func.wp, brep_vkab_cad_escalate_regularize_body]
  rcases hPre with ⟨hNull, hQ⟩ |
    ⟨hInpNe, hOutNe, solA, solB, base, wits, adjs, sheets, scrPtr, cPtr, bfPtr,
     scrCap, op, cCap, bCap, R, _, hRIn, hMem, hQ⟩
  · rcases hNull with rfl | rfl <;> (sym => fsteps_nogrp)
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64),
      (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      VkabCadEscalatePost rc outPtr cPtr bfPtr scrPtr solA solB base wits adjs sheets
        scrCap op cCap bCap R m' → Q (rc, ()) m') := ⟨hQ⟩; clear hQ
  have hF3 := fun mx hN => hHold.val 3#64 mx (.inr (.inl rfl)) (vkab_cad_post_fail (by decide) hN)
  have hF5 := fun mx => hHold.val 5#64 mx (.inr (.inr (.inl rfl))) ∘ vkab_cad_post_fail (by decide)
  have hF6 := fun mx => hHold.val 6#64 mx (.inr (.inr (.inr rfl))) ∘ vkab_cad_post_fail (by decide)
  obtain ⟨mR, hRm, hcCap64, hbCap64, hcPtrNe, hbfPtrNe, hO32Ne, hO40Ne, hMem0⟩ :=
    vkab_cad_unpack_out hMem
  rcases hRIn mR hRm with
    ⟨aPtr, bPtr, basePtr, wPtr, adjPtr, shPtr, haNe, hbNe, hBaseNe, hwNe, hScrNe,
     hAdjNe, hShNe, hBLen58, hWLen57, hALen58, hSLen58, hSC64, hOp64,
     laP, lbP, lBaseP, lnb, lwP, lnc, lAdjP, lna, lShP, lnsh, lScrP, lScrC, lOp,
     hSolA, hSolB, hBases, hWits, hAdjs, hSheets⟩
  have hHC := vkab_cad_hdr_contra (solA := solA) (solB := solB) (base := base) (wits := wits)
    (adjs := adjs) (sheets := sheets) (scrCap := scrCap) hOp64 (by omega) (by omega) (by omega)
    (by omega) hcCap64 hbCap64
  obtain ⟨lOutC, lOutCC, lOutBf, lOutBC⟩ := vkab_cad_out_loads (fperm% hMem0)
  have hM0R : (_ ⋆ Eq mR) m := fperm% hMem0
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _; fsteps_straight
  apply vkab_wp_ld64_eq hM0R lnb; fsteps_straight; apply vkab_wp_ld64_eq hM0R lnc
  fsteps_straight; apply vkab_wp_ld64_eq hM0R lna; fsteps_straight
  apply vkab_wp_ld64_eq hM0R lnsh; fsteps_straight; apply vkab_wp_ld64_eq hM0R lOp
  fsteps_straight; fguard => h0 hOpLe; · exact hF6 m (hHC.1 h0)
  fsteps_straight; fguard => h0 hNbPos; · exact hF6 m (hHC.2.1 h0)
  fsteps_straight; fguard => h0 hNbLe; · exact hF6 m (hHC.2.2.1 h0)
  fsteps_straight; fguard => h0 hNcPos; · exact hF6 m (hHC.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hNcLe; · exact hF6 m (hHC.2.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hNaLe; · exact hF6 m (hHC.2.2.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hNshLe; · exact hF6 m (hHC.2.2.2.2.2.2.1 h0)
  fsteps_straight; apply vkab_wp_ld64_eq hM0R laP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq hM0R lbP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq hM0R lBaseP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq hM0R lwP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_ld64_eq hM0R lScrP; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutC; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutBf; fsteps_straight; fguard => _ _
  apply wp_join_group (ts := []) (P := fun () mx => m = mx)
  · rintro _J1 ⟨⟩ _ rfl
    apply wp_join_group (ts := []) (P := fun () mx => m = mx)
    · rintro _J2 ⟨⟩ _ rfl
      fsteps_straight; apply vkab_wp_load64 lOutCC; fsteps_straight; fguard => h0 hcFit
      · exact hF5 m (hHC.2.2.2.2.2.2.2.1 h0)
      fsteps_straight; apply vkab_wp_load64 lOutBC; fsteps_straight; fguard => h0 hbFit
      · exact hF5 m (hHC.2.2.2.2.2.2.2.2 h0)
      clear hHC
      obtain ⟨hOp2, hNbPos', hNbMax, hNcPos', hNcMax, hNaBd, hNshBd, hcFitN, hbFitN⟩ :=
        vkab_cad_hdr_norm hOp64 (by omega) (by omega) (by omega) (by omega) hcCap64 hbCap64
          hOpLe hNbPos hNbLe hNcPos hNcLe hNaLe hNshLe hcFit hbFit
      simp only [hcFitN, hbFitN, and_self, ↓reduceIte] at hMem0
      rw [vkab_word64Slots_split2 (outPtr + 32#64),
        show outPtr + 32#64 + 8#64 = outPtr + 40#64 by rw [BitVec.add_assoc]; rfl] at hMem0
      let RestHdr := VkabCadRestHdr outPtr cPtr bfPtr scrPtr cCap bCap scrCap mR
      fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMem0) lBaseP; fsteps_straight
      apply vkab_wp_ld64_eq (fperm% hMem0) lwP; fsteps_straight; apply vkab_wp_load64 lOutC
      fsteps_straight
      floop_inv (inv := fun (sumSt, b, ()) m1 =>
          VkabCadLoop1BaseInv cPtr bfPtr solA solB base wits sheets.length scrCap op RestHdr
            sumSt b m1)
        (μ := fun (_, b, ()) => base.length - b.toNat)
      · fjump; exact vkab_cad_loop1_init_inv (by fperm hMem0)
      · rename_i m1 ihB hbLe hSumLe hSumPref hPrevB hMemB
        fsteps_straight; fguard => hbLt hbDone
        · rw [vkab_bv64_ofNat_toNat (by omega)] at hbLt
          have hb1 : (b + 1#64).toNat = b.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          rcases hBases b.toNat hbLt with ⟨hBid32, hD232, hSf32, hSl32, lBid, lD2, lSf, lSl⟩
          rw [← vkab_bv64_mul_off basePtr b 32] at lBid lD2 lSf lSl
          have hBC := vkab_cad_base_contra (solA := solA) (solB := solB) (adjs := adjs)
            (sheets := sheets) (scrCap := scrCap) (op := op) (cCap := cCap) (bCap := bCap)
            hbLt (by omega) hSumPref hSumLe hBid32 hD232 hSf32 hSl32
          fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemB) lSf; fsteps_straight
          apply vkab_wp_ld32_eq (fperm% hMemB) lSl; fsteps_straight
          apply vkab_wp_ld32_eq (fperm% hMemB) lD2; fsteps_straight
          apply vkab_wp_ld32_eq (fperm% hMemB) lBid
          fsteps_straight; fguard => h0 hBidEq; · exact hF6 m1 (hBC.1 h0)
          fsteps_straight; fguard => h0 hD2Le; · exact hF6 m1 (hBC.2.1 h0)
          fsteps_straight; fguard => h0 hSlNz; · exact hF6 m1 (hBC.2.2.1 h0)
          fsteps_straight; fguard => h0 hSlOdd; · exact hF6 m1 (hBC.2.2.2.1 h0)
          fsteps_straight; fguard => h0 hSfEq; · exact hF6 m1 (hBC.2.2.2.2.1 h0)
          fsteps_straight; fguard => h0 hSlFit; · exact hF6 m1 (hBC.2.2.2.2.2 hSfEq h0)
          clear hBC
          obtain ⟨hBidE, hD2Bd, hSlPos, hSlOddN, hSfSum, hSlBd⟩ := vkab_cad_base_norm
            hBid32 hD232 hSf32 hSl32 (by omega) hSumLe hBidEq hD2Le hSlNz hSlOdd hSfEq hSlFit
          fsteps_straight
          floop_inv (inv := fun (p, ()) m2 =>
              VkabCadLoop1StackInv cPtr bfPtr solA solB base wits sheets.length scrCap op
                b.toNat (base[b.toNat]'hbLt).dim2 (base[b.toNat]'hbLt).stackFirst
                (base[b.toNat]'hbLt).stackLen sumSt RestHdr p m2)
            (μ := fun (p, ()) => (base[b.toNat]'hbLt).stackLen - p.toNat)
          · fjump; refine ⟨Nat.zero_le _, fun _ hq => by simp at hq, ?_⟩
            simpa only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, List.append_nil,
              Nat.add_zero] using hMemB
          · rename_i m2 ihP hpLe hPrevP hMemP
            fsteps_straight; fguard => hpLt hpDone
            · rw [vkab_bv32_zext64_toNat _ hSl32] at hpLt
              have hp1 : (p + 1#64).toNat = p.toNat + 1 := vkab_bv64_add1_toNat (by omega)
              have hCidLt : sumSt.toNat + p.toNat < wits.length := by omega
              rcases hWits _ hCidLt with ⟨hWitPtNe, hWid64, hUnb64, _, lWid, lUnb, _, hWitPt⟩
              rw [← vkab_cad_cid_off wPtr (p := p) hSfEq (by omega)] at hWitPtNe lWid lUnb hWitPt
              let unbN : Nat :=
                if p.toNat = 0 ∨ p.toNat + 1 = (base[b.toNat]'hbLt).stackLen then 1 else 0
              fsteps_straight
              apply wp_join_group (ts := [i64]) (P := fun (unb, ()) mx =>
                m2 = mx ∧ unb = BitVec.ofNat 64 unbN)
              · rintro _Ju ⟨unb, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                obtain ⟨hGetW, hWidBad, hUnbBad, hWidOf, hUnbOf⟩ := vkab_cad_loop1_wit_ok
                  (solA := solA) (solB := solB) (adjs := adjs) (sheets := sheets)
                  (scrCap := scrCap) (op := op) (cCap := cCap) (bCap := bCap)
                  hbLt hpLt hCidLt (by omega) hSfEq hSfSum hWid64 hUnb64
                fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) lWid
                fsteps_straight; fguard => h0 hWidEq; · exact hF6 m2 (hWidBad h0)
                fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) lUnb
                fsteps_straight; fguard => h0 hUnbEq; · exact hF6 m2 (hUnbBad h0)
                have hWidE := hWidOf hWidEq; have hUnbE := hUnbOf hUnbEq
                let inAN := if (base[b.toNat]'hbLt).dim2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
                  vkabClassifyPointCsg solA
                    (wits.getD ((base[b.toNat]'hbLt).stackFirst + p.toNat) default).wit else 0
                let inBN := if (base[b.toNat]'hbLt).dim2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
                  vkabClassifyPointCsg solB
                    (wits.getD ((base[b.toNat]'hbLt).stackFirst + p.toNat) default).wit else 0
                let keepN := if (base[b.toNat]'hbLt).dim2 = 2 ∧ p.toNat % 2 = 0 ∧ unbN = 0 then
                  atotalBoolOpBit op inAN inBN else 0
                apply wp_join_group (ts := [i64, i64, i64]) (P := fun (inA, inB, keep, ()) m3 =>
                  VkabCadLoop1ClsInv cPtr bfPtr solA solB base wits sheets.length scrCap op
                    b.toNat (base[b.toNat]'hbLt).dim2 (base[b.toNat]'hbLt).stackFirst
                    (base[b.toNat]'hbLt).stackLen sumSt p hCidLt RestHdr inA inB keep m3)
                · rintro _Jk ⟨inA, inB, keep, ⟨⟩⟩ m3 ⟨rfl, rfl, rfl, hOpenOk, hMem3⟩
                  obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, hMem4⟩ :=
                    vkab_cad_loop1_store9 (P := VkabU32x8Slots bfPtr sheets.length ⋆ RestHdr)
                      hbLt hNbMax hNcMax hSf32 hSfEq hSfSum hSumPref hpLt hCidLt (by fperm hMem3)
                  fsteps_straight; apply vkab_wp_store32 s0; fsteps_straight
                  apply vkab_wp_store32 s1; fsteps_straight; apply vkab_wp_store32 s2
                  fsteps_straight; apply vkab_wp_store32 s3; fsteps_straight
                  apply vkab_wp_store32 s4; fsteps_straight; apply vkab_wp_store32 s5
                  fsteps_straight; apply vkab_wp_store32 s6; fsteps_straight
                  apply vkab_wp_store32 s7; fsteps_straight
                  apply wp_join_group (ts := [i32]) (P := fun (cfl, ()) mx =>
                    vkabCadStore8Mem m3 cPtr b p (base[b.toNat]'hbLt).stackFirst inAN inBN keepN =
                      mx ∧ cfl = if unbN = 1 then atotalFlagUnbounded else atotalFlagActive)
                  · rintro _Jf ⟨cfl, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    fsteps_straight; apply vkab_wp_store32 s8; fsteps_straight; fjump
                    · rw [show (p + 1).toNat = p.toNat + 1 from hp1]; omega
                    · exact vkab_cad_loop1_stack_next hpLt hp1 hCidLt hGetW hWidE hUnbE hOpenOk
                        hPrevP (by fperm hMem4)
                  · intro _Jf _hJf
                    have hCf := vkab_cad_loop1_cfl_ok (unbN := unbN)
                      (by dsimp [unbN]; split <;> omega)
                    fsteps_straight; fguard => hU1 hU0
                    · fsteps_straight; fjump; exact ⟨rfl, hCf.1 hU1⟩
                    · fsteps_straight; fjump; exact ⟨rfl, hCf.2 hU0⟩
                · intro _Jk _hJk; fsteps_straight; fguard => hD2Eq hD2Ne
                  · fsteps_straight; fguard => hSec0 hSecNe
                    · fsteps_straight; fguard => hUnb0 hUnbNe
                      · obtain ⟨hd2e, hs0, hu0⟩ := vkab_cad_open_conds hD232 hD2Eq hSec0 hUnb0
                        have hCF := vkab_cad_cls_fail (solA := solA) (solB := solB) (adjs := adjs)
                          (sheets := sheets) (scrCap := scrCap) (op := op) (cCap := cCap)
                          (bCap := bCap) hbLt hpLt ⟨hd2e, hs0, hu0⟩ (by rw [hSfSum]; omega)
                        fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemP) laP; fsteps_straight
                        apply vkab_wp_ld64_eq (fperm% hMemP) lScrP; fsteps_straight
                        apply vkab_wp_ld64_eq (fperm% hMemP) lScrC; fsteps_straight
                        apply vkab_cad_call_cls hCls haNe hWitPtNe hScrNe hO32Ne hSC64 hSolA hWitPt
                          (fperm% hMemP) (fun _ mx hD hNotA => by
                            have hE := vkab_cad_cls_fail_rc (mx := mx) hF3 hF5 hD
                              (hCF.1 (by simpa [hSfSum] using hNotA))
                            fsteps_straight; fguard => _ h1 <;>
                              first | exact hE.1 | exact absurd h1 hE.2)
                        intro mA hOkA hMemA; fsteps_straight; fguard => _ _
                        have lCA :=
                          loadVal_cell64 (fperm% hMemA : (cell64 (outPtr + 32#64) _ ⋆ _) mA)
                        have hMemA' := vkab_word64Slots_of_cell64
                          (fperm% hMemA : (cell64 (outPtr + 32#64) _ ⋆ _) mA)
                        fsteps_straight; apply vkab_wp_load64 lCA; fsteps_straight
                        apply vkab_wp_ld64_eq (fperm% hMemA') lbP; fsteps_straight
                        apply vkab_wp_ld64_eq (fperm% hMemA') lScrP; fsteps_straight
                        apply vkab_wp_ld64_eq (fperm% hMemA') lScrC; fsteps_straight
                        apply vkab_cad_call_cls hCls hbNe hWitPtNe hScrNe hO40Ne hSC64 hSolB hWitPt
                          (fperm% hMemA') (fun _ mx hD hNotB => by
                            have hE := vkab_cad_cls_fail_rc (mx := mx) hF3 hF5 hD
                              (hCF.2.1 (by simpa [hSfSum] using hNotB))
                            fsteps_straight; fguard => _ h1 <;>
                              first | exact hE.1 | exact absurd h1 hE.2)
                        intro mB hOkB hMemB2; fsteps_straight; fguard => _ _
                        have lCB :=
                          loadVal_cell64 (fperm% hMemB2 : (cell64 (outPtr + 40#64) _ ⋆ _) mB)
                        have hMemB3 := vkab_word64Slots_of_cell64
                          (fperm% hMemB2 : (cell64 (outPtr + 40#64) _ ⋆ _) mB)
                        fsteps_straight; apply vkab_wp_load64 lCB; fsteps_straight
                        fguard => hA2 hAne2
                        · exact hF3 mB (hCF.2.2.1 (by simpa [hSfSum] using hA2))
                        fsteps_straight; fguard => hB2 hBne2
                        · exact hF3 mB (hCF.2.2.2 (by simpa [hSfSum] using hB2))
                        have hA1 := vkab_cad_cls_le1 hAne2; have hB1 := vkab_cad_cls_le1 hBne2
                        have hBo := vkab_cad_boolop_eq hOp64 hOp2 hA1 hB1
                        have hFin := fun {kv : BitVec 64} hK hKv =>
                          vkab_cad_cls_join_inv (kv := kv) (RestHdr := RestHdr) (mB := mB) hGetW
                            hd2e hs0 hu0 hOkA hOkB hA1 hB1 hK hKv (by fperm hMemB3)
                        fsteps_straight; fguard => hO0 hO0n
                        · fsteps_straight; fguard => hA hAn
                          · fsteps_straight; fjump; exact hFin ((hBo.1 hO0).1 hA) rfl
                          · fsteps_straight; fguard => hB hBn
                            · fsteps_straight; fjump; exact hFin ((hBo.1 hO0).2.1 hAn hB) rfl
                            · fsteps_straight; fjump; exact hFin ((hBo.1 hO0).2.2 hAn hBn) rfl
                        · fsteps_straight; fguard => hO1 hO1n
                          · fsteps_straight; fguard => hA hAn
                            · fsteps_straight; fguard => hB hBn
                              · fsteps_straight; fjump; exact hFin ((hBo.2.1 hO0n hO1).1 hA hB) rfl
                              · fsteps_straight; fjump
                                exact hFin ((hBo.2.1 hO0n hO1).2.1 hA hBn) rfl
                            · fsteps_straight; fjump; exact hFin ((hBo.2.1 hO0n hO1).2.2 hAn) rfl
                          · fsteps_straight; fguard => hA hAn
                            · fsteps_straight; fguard => hB hBn
                              · fsteps_straight; fjump; exact hFin ((hBo.2.2 hO0n hO1n).1 hA hB) rfl
                              · fsteps_straight; fjump
                                exact hFin ((hBo.2.2 hO0n hO1n).2.1 hA hBn) rfl
                            · fsteps_straight; fjump; exact hFin ((hBo.2.2 hO0n hO1n).2.2 hAn) rfl
                      · fsteps_straight; fjump
                        exact vkab_cad_loop1_skip_inv
                          (fun h => hUnbNe (by dsimp [unbN]; rw [h.2.2])) hMemP
                    · fsteps_straight; fjump
                      exact vkab_cad_loop1_skip_inv (fun h => hSecNe (BitVec.eq_of_toNat_eq (by
                        rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
                            Nat.and_one_is_mod]; exact h.2.1))) hMemP
                  · fsteps_straight; fjump
                    exact vkab_cad_loop1_skip_inv (fun h => hD2Ne (by rw [h.1]; rfl)) hMemP
              · intro _Ju _hJu; have hUb := vkab_cad_loop1_unb_ok hSl32 hp1
                fsteps_straight; fguard => hP0 hPne0
                · fsteps_straight; fjump; exact ⟨rfl, hUb.1 hP0⟩
                · fsteps_straight; fguard => hPLast hPNotLast
                  · fsteps_straight; fjump; exact ⟨rfl, hUb.2.1 hPLast⟩
                  · fsteps_straight; fjump; exact ⟨rfl, hUb.2.2 hPne0 hPNotLast⟩
            · fsteps_straight; fjump
              · rw [show (b + 1).toNat = b.toNat + 1 from hb1]; omega
              · exact vkab_cad_loop1_base_next hbLt hb1 (by omega) hSl32 hSlBd hSumPref hpLe hpDone
                  hBidE hD2Bd hSlPos hSlOddN hSfSum hPrevB hPrevP hMemP
        · obtain ⟨hbEnd, hSumBad, hSumOk⟩ := vkab_cad_loop1_done (adjs := adjs) (sheets := sheets)
            (scrCap := scrCap) (cCap := cCap) (bCap := bCap) (by omega) (by omega) hbLe hbDone
            hSumPref hMemB
          fsteps_straight; fguard => h0 hSumEq; · exact hF6 m1 (hSumBad h0)
          obtain ⟨hPrefAll, hInitLen, hMemInit⟩ := hSumOk hSumEq
          let cellsInit := vkabCadInitCells solA solB base wits
          let cellsCls := atotalClassifyOpenCells base cellsInit op
          fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemInit) lAdjP; fsteps_straight
          floop_inv (inv := fun (a, ()) mA =>
            VkabCadLoop2Inv cPtr bfPtr solA solB base wits adjs sheets.length op RestHdr a mA)
            (μ := fun (a, ()) => adjs.length - a.toNat)
          · fjump; exact ⟨Nat.zero_le _, fun _ hk _ => by simp at hk, hMemInit⟩
          · rename_i mA ihA haLe hPrevA hMemA
            fsteps_straight; fguard => haLt haDone
            · rw [vkab_bv64_ofNat_toNat (by omega)] at haLt
              have ha1 : (a + 1#64).toNat = a.toNat + 1 := vkab_bv64_add1_toNat (by omega)
              rcases hAdjs a.toNat haLt with ⟨hLo32, hOp32, lLo, lOpC⟩
              rw [← vkab_bv64_mul_off adjPtr a 32] at lLo lOpC
              have hAS := vkab_cad_loop2_adj_step (sheets := sheets) (scrCap := scrCap)
                (cCap := cCap) (bCap := bCap) haLt (by omega) hInitLen hLo32 hOp32 hBases
                (fperm% hMemA)
              fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemA) lLo; fsteps_straight
              apply vkab_wp_ld32_eq (fperm% hMemA) lOpC
              fsteps_straight; fguard => h0 hLoLt; · exact hF6 mA (hAS.1 h0)
              fsteps_straight; fguard => h0 hOpLt; · exact hF6 mA (hAS.2.1 h0)
              have hLoN := vkab_u32_lt_nat hLo32 (by omega) hLoLt
              have hOpN := vkab_u32_lt_nat hOp32 (by omega) hOpLt
              obtain ⟨_, _, _, _, lLoB, lLoSec, lLoD2, lOpB, lOpSec, lOpKp, lOpD2,
                hLoBad, hLoNotD2, hLoNotS, hOpBadD2, hOpBadS, hOpOpenOf, hProp1, hProp0⟩ :=
                hAS.2.2 hLoN hOpN
              fsteps_straight; apply vkab_wp_load32 lLoB
              apply wp_join_group (ts := []) (P := fun () mx =>
                mA = mx ∧ ¬ atotalIsOpen3DCell base cellsInit (adjs[a.toNat]'haLt).lowCell)
              · rintro _Jlo ⟨⟩ _ ⟨rfl, hLoNotOpen⟩
                fsteps_straight; apply vkab_wp_load32 lOpB; fsteps_straight
                apply vkab_wp_load32 lOpD2; fsteps_straight; fguard => h0 hOpD2Eq
                · exact hF6 mA (hOpBadD2 h0)
                fsteps_straight; apply vkab_wp_load32 lOpSec; fsteps_straight; fguard => h0 hOpS0
                · exact hF6 mA (hOpBadS h0)
                have hOpOpen := hOpOpenOf hOpD2Eq hOpS0
                apply wp_join_group (ts := []) (P := fun () mx =>
                  (VkabAtotalCell3OutArrayAt cPtr (atotalPropAdjStep
                     ((adjs.take a.toNat).foldl atotalPropAdjStep cellsCls) (adjs[a.toNat]'haLt)) ⋆
                   VkabU32x8Slots bfPtr sheets.length ⋆ RestHdr) mx)
                · rintro _Jcl ⟨⟩ mA' hMemA'; fsteps_straight; fjump
                  · rw [show (a + 1).toNat = a.toNat + 1 from ha1]; omega
                  · exact vkab_cad_loop2_next haLt ha1 hLoN hOpN hLoNotOpen hOpOpen hPrevA hMemA'
                · intro _Jcl _hJcl; fsteps_straight; apply vkab_wp_load32 lOpKp; fsteps_straight
                  fguard => hKpEq1 hKpNe1
                  · obtain ⟨stCl, hMemA'⟩ := hProp1 hKpEq1
                    fsteps_straight; apply vkab_wp_store32_arg stCl; dsimp only [Arg.val]
                    fsteps_straight; fjump; fperm hMemA'
                  · fsteps_straight; fjump; fperm (hProp0 hKpNe1)
              · intro _Jlo _hJlo; fsteps_straight; apply vkab_wp_load32 lLoD2; fsteps_straight
                fguard => hLoD2Eq hLoD2Ne
                · fsteps_straight; apply vkab_wp_load32 lLoSec; fsteps_straight
                  fguard => hLoS0 hLoSNz
                  · exact hF6 mA (hLoBad hLoD2Eq hLoS0)
                  · fsteps_straight; fjump; exact ⟨rfl, hLoNotS hLoSNz⟩
                · fsteps_straight; fjump; exact ⟨rfl, hLoNotD2 hLoD2Ne⟩
            · rw [vkab_bv64_ofNat_toNat (by omega)] at haDone
              have haEnd : a.toNat = adjs.length := by omega
              rw [haEnd, List.take_of_length_le (Nat.le_refl _)] at hMemA
              let cells3' := atotalRegularizeBool3D base cellsInit adjs op
              have hC3Len : cells3'.length = wits.length :=
                (vkab_cad_prop_fold_len cellsCls adjs).trans
                  ((vkab_cad_classify_preserves base cellsInit op).1.trans hInitLen)
              fsteps_straight
              floop_inv (inv := fun (killed, c, ()) mK =>
                  mA = mK ∧ c.toNat ≤ wits.length ∧ killed.toNat ≤ c.toNat ∧
                  killed.toNat = vkabCadKilledLowCount base (cells3'.take c.toNat))
                (μ := fun (_, c, ()) => wits.length - c.toNat)
              · fjump; exact ⟨rfl, Nat.zero_le _, Nat.zero_le _, by simp [vkabCadKilledLowCount]⟩
              · rename_i ihK hcLe hKLt hKEq; fsteps_straight; fguard => hcLt hcDone
                · rw [vkab_bv64_ofNat_toNat (by omega)] at hcLt
                  have hc1 : (c + 1#64).toNat = c.toNat + 1 := vkab_bv64_add1_toNat (by omega)
                  have hMemA3 : (VkabAtotalCell3OutArrayAt cPtr cells3' ⋆
                      VkabU32x8Slots bfPtr sheets.length ⋆ RestHdr) mA := hMemA
                  obtain ⟨hc3, hCbLt, lCb, lCSec, lCCl, lCbD2, hLowD2, hLowS, hNotLow, hInc, hNoInc⟩
                    := vkab_cad_loop3_kill_step hcLt (by omega) hInitLen hC3Len hKLt hKEq hBases
                      (fperm% hMemA3)
                  fsteps_straight; apply vkab_wp_load32 lCb; fsteps_straight
                  apply wp_join_group (ts := [i64]) (P := fun (k', ()) mx => mA = mx ∧
                    k'.toNat ≤ c.toNat + 1 ∧
                    k'.toNat = vkabCadKilledLowCount base (cells3'.take (c.toNat + 1)))
                  · rintro _Jk3 ⟨k', ⟨⟩⟩ _ ⟨rfl, hk'Le, hk'Eq⟩; fsteps_straight; fjump
                    · rw [show (c + 1).toNat = c.toNat + 1 from hc1]; omega
                    · rw [show (c + 1).toNat = c.toNat + 1 from hc1]
                      exact ⟨rfl, by omega, hk'Le, hk'Eq⟩
                  · intro _Jk3 _hJk3
                    apply wp_join_group (ts := []) (P := fun () mx => mA = mx ∧
                      ((base[(cells3'[c.toNat]'hc3).baseId]'hCbLt).dim2 < 2 ∨
                        (cells3'[c.toNat]'hc3).isSection = 1))
                    · rintro _Jor ⟨⟩ _ ⟨rfl, hLow⟩; fsteps_straight; apply vkab_wp_load32 lCCl
                      fsteps_straight; fguard => hCl0 hClNz
                      · fsteps_straight; fjump; exact ⟨rfl, hInc hLow hCl0⟩
                      · fsteps_straight; fjump; exact ⟨rfl, hNoInc hClNz⟩
                    · intro _Jor _hJor; fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemA) lCbD2
                      fsteps_straight; fguard => hD2Lt hD2Ge
                      · fsteps_straight; fjump; exact ⟨rfl, hLowD2 hD2Lt⟩
                      · fsteps_straight; apply vkab_wp_load32 lCSec; fsteps_straight
                        fguard => hS1 hSNe1
                        · fsteps_straight; fjump; exact ⟨rfl, hLowS hS1⟩
                        · fsteps_straight; fjump; exact ⟨rfl, hNotLow hD2Ge hSNe1⟩
                · rw [vkab_bv64_ofNat_toNat (by omega)] at hcDone
                  have hcEnd : c.toNat = wits.length := by omega
                  rw [hcEnd, List.take_of_length_le (by omega)] at hKEq
                  fsteps_straight; apply vkab_wp_ld64_eq (fperm% hMemA) lShP; fsteps_straight
                  apply vkab_wp_load64 (loadVal_cell64 (fperm% hMemA :
                    (cell64 (outPtr + 16#64) bfPtr ⋆ _) mA)); fsteps_straight
                  floop_inv (inv := fun (nOut, s, ()) mS =>
                    VkabCadLoop4Inv cPtr bfPtr solA solB base wits adjs sheets op RestHdr nOut s mS)
                    (μ := fun (_, s, ()) => sheets.length - s.toNat)
                  · fjump; exact vkab_cad_loop4_init_inv hMemA
                  · rename_i mS ihS hsLe hNOutLe hNOutEq hPrevSh hMemS
                    fsteps_straight; fguard => hsLt hsDone
                    · rw [vkab_bv64_ofNat_toNat (by omega)] at hsLt
                      have hs1 : (s + 1#64).toNat = s.toNat + 1 := vkab_bv64_add1_toNat (by omega)
                      have hNO1 := vkab_bv64_add1_toNat (x := nOut) (by omega)
                      rcases hSheets s.toNat hsLt with
                        ⟨hSid32, hSu32, hCb32, hCa32, hUv32, lShId, lShSu, lShCb, lShCa, lShUv⟩
                      rw [← vkab_bv64_mul_off shPtr s 32] at lShId lShSu lShCb lShCa lShUv
                      have hSS := vkab_cad_loop4_sheet_step (scrCap := scrCap) (cCap := cCap)
                        (bCap := bCap) hsLt (by omega) (by omega) hC3Len hSid32 hSu32 hCb32 hCa32
                        hUv32 hNOutLe hNOutEq (fperm% hMemS)
                      fsteps_straight; apply vkab_wp_ld32_eq (fperm% hMemS) lShCb; fsteps_straight
                      apply vkab_wp_ld32_eq (fperm% hMemS) lShCa; fsteps_straight
                      apply vkab_wp_ld32_eq (fperm% hMemS) lShId; fsteps_straight
                      fguard => h0 hShIdEq; · exact hF6 mS (hSS.1 h0)
                      fsteps_straight; fguard => h0 hCbLt; · exact hF6 mS (hSS.2.1 h0)
                      fsteps_straight; fguard => h0 hCaLt; · exact hF6 mS (hSS.2.2.1 h0)
                      fsteps_straight; fguard => h0 hCbNeCa; · exact hF6 mS (hSS.2.2.2.1 h0)
                      have hSidE := (vkab_bv32_zext_eq_bv hSid32 s).mp hShIdEq
                      have hCbN := vkab_u32_lt_nat hCb32 (by omega) hCbLt
                      have hCaN := vkab_u32_lt_nat hCa32 (by omega) hCaLt
                      have hCbNe : (sheets[s.toNat]'hsLt).cellBelow ≠
                          (sheets[s.toNat]'hsLt).cellAbove :=
                        fun h => hCbNeCa ((vkab_bv32_zext_eq_zext hCb32 hCa32).mpr h)
                      obtain ⟨hCb3, _, hKb32, _, lKb, lKa, hSameB, hEmit⟩ :=
                        hSS.2.2.2.2 hSidE hCbN hCaN
                      fsteps_straight; apply vkab_wp_load32 lKb; fsteps_straight
                      apply vkab_wp_load32 lKa; fsteps_straight; fguard => hDiff hSame
                      · obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, ⟨_, hS2⟩, ⟨_, hS6⟩, hLenN, hS8⟩ :=
                          hEmit hDiff
                        fsteps_straight; apply vkab_wp_store32 s0; fsteps_straight
                        apply vkab_wp_store32 s1; fsteps_straight
                        apply vkab_wp_ld32_eq (fperm% hS2) lShSu; fsteps_straight
                        apply vkab_wp_store32 s2
                        let kb := (cells3'[(sheets[s.toNat]'hsLt).cellBelow]'hCb3).keep3d
                        apply wp_join_group (ts := []) (P := fun () mJ =>
                          mJ = vkabCadBfStore6Mem mS bfPtr nOut s (sheets[s.toNat]'hsLt) kb)
                        · rintro _J4 ⟨⟩ _ rfl
                          fsteps_straight; apply vkab_wp_ld32_eq (fperm% hS6) lShUv; fsteps_straight
                          apply vkab_wp_store32 s6; fsteps_straight; apply vkab_wp_store32_arg s7
                          dsimp only [Arg.val]; fsteps_straight; fjump
                          · rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega
                          · exact vkab_cad_loop4_emit_next hsLt hs1 hNO1 hNOutLe hSidE hCbN hCaN
                              hCbNe hLenN hPrevSh (by fperm hS8)
                        · intro _J4 _hJ4; fsteps_straight; fguard => hKb1 hKbNe1
                          · have hk1 : kb = 1 := by
                              have := congrArg BitVec.toNat hKb1
                              rwa [vkab_bv32_zext64_toNat _ hKb32] at this
                            simp only [kb, cells3', cellsInit] at hk1
                            simp only [hk1, ↓reduceIte] at s3 s4 s5 ⊢
                            fsteps_straight; apply vkab_wp_store32 s3; fsteps_straight
                            apply vkab_wp_store32 s4; fsteps_straight; apply vkab_wp_store32_arg s5
                            dsimp only [Arg.val]; fsteps_straight; fjump
                            simp only [vkabCadBfStore6Mem, kb, cells3', cellsInit, hk1, ↓reduceIte]
                            rfl
                          · have hk0 : kb ≠ 1 := fun h => hKbNe1 (by
                              dsimp only [kb, cells3', cellsInit] at h; rw [h]; rfl)
                            simp only [kb, cells3', cellsInit] at hk0
                            simp only [hk0, ↓reduceIte] at s3 s4 s5 ⊢
                            fsteps_straight; apply vkab_wp_store32 s3; fsteps_straight
                            apply vkab_wp_store32 s4; fsteps_straight; apply vkab_wp_store32 s5
                            fsteps_straight; fjump
                            simp only [vkabCadBfStore6Mem, kb, cells3', cellsInit, hk0, ↓reduceIte]
                            rfl
                      · fsteps_straight; fjump
                        · rw [show (s + 1).toNat = s.toNat + 1 from hs1]; omega
                        · exact vkab_cad_loop4_skip_next hsLt hs1 hNOutLe hSidE hCbN hCaN hCbNe
                            (hSameB hSame) hNOutEq hPrevSh hMemS
                    · rw [vkab_bv64_ofNat_toNat (by omega)] at hsDone
                      have hsEnd : s.toNat = sheets.length := by omega
                      rw [hsEnd, List.take_of_length_le (Nat.le_refl _)] at hNOutEq hMemS
                      obtain ⟨stBnd, stKil, hPostOk⟩ := vkab_cad_finish_ok hRm
                        ⟨hOp2, hNbPos', hNbMax, hNcPos', hNcMax, hNaBd, hNshBd, hcFitN, hbFitN,
                         hPrefAll, fun b hb => hPrevB b (by omega) hb,
                         fun a ha => hPrevA a (by omega) ha, fun s hs => hPrevSh s (by omega) hs⟩
                        hC3Len hNOutEq (by omega) hKEq (by omega) (fperm% hMemS)
                      fsteps_straight; apply vkab_wp_store64 stBnd; fsteps_straight
                      apply vkab_wp_store64 stKil; fsteps_straight
                      exact hHold.val 1#64 _ (Or.inl rfl) hPostOk
    · intro _J2 _hJ2; fsteps_straight; fguard => hNshPos _
      · have := hShNe (vkab_nat_pos_of_bv_gt0 (by omega) hNshPos)
        fsteps_straight; apply vkab_wp_ld64_eq hM0R lShP; fsteps_straight; fguard => _ _
        fsteps_straight; fjump; rfl
      · fsteps_straight; fjump; rfl
  · intro _J1 _hJ1; fsteps_straight; fguard => hNaPos _
    · have := hAdjNe (vkab_nat_pos_of_bv_gt0 (by omega) hNaPos)
      fsteps_straight; apply vkab_wp_ld64_eq hM0R lAdjP; fsteps_straight; fguard => _ _
      fsteps_straight; fjump; rfl
    · fsteps_straight; fjump; rfl

#assert_std3 vkab_cad_escalate_regularize_wp

end LeanQbe.T.Examples.BRep.Proofs
