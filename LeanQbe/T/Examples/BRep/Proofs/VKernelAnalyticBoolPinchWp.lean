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
import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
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
# FrameCalc V2.10 Branch Pinch Decomposition WP Proof (`17`)
  (`BRep/Proofs/VKernelAnalyticBoolPinchWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 450` lines) WP proof for:
17. `vkab_decompose_branch_pinches_wp` — full Tier-1 `iff` + exact `VkabAtotalPinchTwinArrayAt`
    matching `vkabDecomposeAllPinches` and `AtotalPinchTwinsValid`.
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

private theorem vkab_jetSectorArrayAt_head_ne {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hne : 0 < xs.length)
    (hm : (VkabJetSectorArrayAt base xs ⋆ R) m) : base ≠ 0#64 := by
  cases xs with
  | nil => simp at hne
  | cons x rest =>
    simp only [VkabJetSectorArrayAt] at hm
    obtain ⟨_, _, _, _, hAt, _⟩ := sep_iff.mp (fperm% hm : (VkabJetSectorAt base x ⋆ _) m)
    exact hAt.1

private theorem vkab_sort_all_step {secs secsCur sorted : List AtotalJetSectorModel}
    {brs : List AtotalBranchModel} {b sf sd : Nat}
    (hb : b < brs.length) (hSf : (brs[b]'hb).sectorFirst = sf) (hSd : (brs[b]'hb).sectorDeg = sd)
    (hLen : secsCur.length = secs.length) (hBound : sf + sd ≤ secs.length)
    (hPrev : atotalSortAllBranchesAux secs (brs.take b) = some (secsCur.take sf))
    (hSort : atotalSortJetSectors ((secs.drop sf).take sd) = some sorted)
    (hSLen : sorted.length = sd) :
    let secsNext := secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)
    secsNext.length = secs.length ∧ secsNext.take sf = secsCur.take sf ∧
    secsNext.take (sf + sd) = secsCur.take sf ++ sorted ∧
    secsNext.drop (sf + sd) = secsCur.drop (sf + sd) ∧
    atotalSortAllBranchesAux secs (brs.take (b + 1)) = some (secsNext.take (sf + sd)) := by
  dsimp only
  have hL1 : (secsCur.take sf).length = sf := List.length_take_of_le (by omega)
  have hL2 : (secsCur.take sf ++ sorted).length = sf + sd := by rw [List.length_append, hL1, hSLen]
  have hLenN : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).length = secs.length := by
    rw [List.length_append, hL2, List.length_drop]; omega
  have hTk1 : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).take sf = secsCur.take sf := by
    rw [List.append_assoc, List.take_append_of_le_length (by omega),
        List.take_of_length_le (by omega)]
  have hTk2 : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).take (sf + sd) =
      secsCur.take sf ++ sorted := by
    rw [List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]
  have hDr : (secsCur.take sf ++ sorted ++ secsCur.drop (sf + sd)).drop (sf + sd) =
      secsCur.drop (sf + sd) := by
    rw [List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append, hL2, Nat.sub_self,
        List.drop_zero]
  have hAll : atotalSortAllBranchesAux secs (brs.take (b + 1)) =
      some (secsCur.take sf ++ sorted) := by
    rw [List.take_succ_eq_append_getElem hb, atotalSortAllBranchesAux_append, hPrev]
    simp only [atotalSortAllBranchesAux, hSf, hSd, hSort, List.append_nil]
  exact ⟨hLenN, hTk1, hTk2, hDr, by rw [hTk2]; exact hAll⟩

private theorem vkab_bv64_add_u32_mul (base : BitVec 64) (a b : BitVec 64) (stride : Nat)
    (ha : a.toNat + b.toNat < 2 ^ 64) :
    base + (a + b) * BitVec.ofNat 64 stride =
      base + BitVec.ofNat 64 (stride * (a.toNat + b.toNat)) := by
  have h1 := vkab_bv64_mul_off base (a + b) stride
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt ha] at h1; exact h1

private theorem vkab_pinch_sec_ro {sPtr : BitVec 64} {secs : List AtotalJetSectorModel}
    {sf : Nat} {k : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (hSf32 : sf < 2 ^ 32) (hIdx : sf + k.toNat < secs.length) (hSum : sf + k.toNat < 2 ^ 64)
    (hm : (VkabJetSectorArrayAt sPtr secs ⋆ P) m) :
    let sk := secs[sf + k.toNat]'hIdx
    let p := sPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) * 128#64
    sk.cellBelow < 2 ^ 32 ∧ sk.cellAbove < 2 ^ 32 ∧
    loadVal m i32 (p + 92#64) = some (BitVec.ofNat 32 sk.cellBelow) ∧
    loadVal m i32 (p + 96#64) = some (BitVec.ofNat 32 sk.cellAbove) ∧
    loadVal m i32 (p + 100#64) = some (BitVec.ofNat 32 sk.faceId) := by
  have hRo := (vkab_jetSectorArrayAt_to_ro hm hIdx).2
  have hOff : sPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k) * 128#64 =
      sPtr + BitVec.ofNat 64 (128 * (sf + k.toNat)) := by
    have := vkab_bv64_add_u32_mul sPtr (BitVec.setWidth 64 (BitVec.ofNat 32 sf)) k 128
      (by rw [vkab_bv32_zext64_toNat _ hSf32]; exact hSum)
    rw [vkab_bv32_zext64_toNat _ hSf32] at this; exact this
  rw [hOff]
  exact ⟨hRo.1.2.2.2.2.2.2.2.1, hRo.1.2.2.2.2.2.2.2.2.1,
    hRo.2.2.2.2.2.2.2.1, hRo.2.2.2.2.2.2.2.2.1, hRo.2.2.2.2.2.2.2.2.2.1⟩

private theorem vkab_pinch_keep_ro {cPtr : BitVec 64} {cells : List AtotalCadCell3Model}
    {secs : List AtotalJetSectorModel} {sf : Nat} {k : BitVec 64} {P : Mem 64 → Prop}
    {mR m : Mem 64} (hIdx : sf + k.toNat < secs.length)
    (hCbLt : (secs[sf + k.toNat]'hIdx).cellBelow < cells.length)
    (hCaLt : (secs[sf + k.toNat]'hIdx).cellAbove < cells.length)
    (hCb32 : (secs[sf + k.toNat]'hIdx).cellBelow < 2 ^ 32)
    (hCa32 : (secs[sf + k.toNat]'hIdx).cellAbove < 2 ^ 32)
    (hCellsRo : ∀ (j : Nat) (hj : j < cells.length),
      VkabAtotalCell3RoAt (cPtr + BitVec.ofNat 64 (64 * j)) (cells[j]'hj) mR)
    (hm : (P ⋆ Eq mR) m) :
    let sk := secs[sf + k.toNat]'hIdx
    let kb := (cells[sk.cellBelow]'hCbLt).keep3d
    let ka := (cells[sk.cellAbove]'hCaLt).keep3d
    kb < 2 ^ 32 ∧ ka < 2 ^ 32 ∧
    loadVal m i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellBelow) * 64#64 + 52#64) =
      some (BitVec.ofNat 32 kb) ∧
    loadVal m i32 (cPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellAbove) * 64#64 + 52#64) =
      some (BitVec.ofNat 32 ka) ∧
    (atotalBranchSurviving cells secs sf (k.toNat + 1)).length =
      (atotalBranchSurviving cells secs sf k.toNat).length + (if kb ≠ ka then 1 else 0) := by
  let sk := secs[sf + k.toNat]'hIdx
  have hCbOff := vkab_bv64_mul_zext32 cPtr sk.cellBelow hCb32 64
  have hCaOff := vkab_bv64_mul_zext32 cPtr sk.cellAbove hCa32 64
  have lKb := vkab_load32_of_eq hm (hCellsRo sk.cellBelow hCbLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have lKa := vkab_load32_of_eq hm (hCellsRo sk.cellAbove hCaLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  rw [← hCbOff] at lKb; rw [← hCaOff] at lKa
  have hGetS : secs.getD (sf + k.toNat) default = sk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]; rfl
  have hGetKb : (cells.getD sk.cellBelow default).keep3d = (cells[sk.cellBelow]'hCbLt).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbLt]; rfl
  have hGetKa : (cells.getD sk.cellAbove default).keep3d = (cells[sk.cellAbove]'hCaLt).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaLt]; rfl
  have hSurv := vkab_surv_step cells secs sf k.toNat
  dsimp only at hSurv; rw [hGetS, hGetKb, hGetKa] at hSurv
  exact ⟨(hCellsRo sk.cellBelow hCbLt).2.2.2.2.2.2.1,
    (hCellsRo sk.cellAbove hCaLt).2.2.2.2.2.2.1, lKb, lKa, hSurv⟩

private theorem vkab_pinch_mod2_eq0 {x : BitVec 64} (h : x &&& 1#64 = 0#64) : x.toNat % 2 = 0 := by
  have := congrArg BitVec.toNat h
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod] at this
  exact this

private theorem vkab_pinch_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega))]; rfl

private theorem vkab_pinch_sub2_toNat {x : BitVec 64} (h : 2 ≤ x.toNat) :
    (x - 2#64).toNat = x.toNat - 2 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 2 ≤ x.toNat; omega))]; rfl

private theorem vkab_pinchTwinArrayAt_append (base : BitVec 64)
    (xs ys : List AtotalPinchTwinModel) :
    VkabAtotalPinchTwinArrayAt base (xs ++ ys) =
      (VkabAtotalPinchTwinArrayAt base xs ⋆
       VkabAtotalPinchTwinArrayAt (base + BitVec.ofNat 64 (32 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      VkabAtotalPinchTwinArrayAt]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    simp only [List.cons_append, List.length_cons, VkabAtotalPinchTwinArrayAt]
    rw [ih (base + 32#64)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private def vkabPinchOfSurv (b firstKb : Nat)
    (surv : List (Nat × AtotalJetSectorModel × Nat × Nat)) : List AtotalPinchTwinModel :=
  (List.range surv.length).map fun p =>
    let (idx, s, kb, _) := surv.getD p (0, default, 0, 0)
    let tw := atotalPairSlot surv.length firstKb p
    let (twIdx, _, _, _) := surv.getD tw (0, default, 0, 0)
    { branchId := b, slotIdx := p, sectorIdx := idx, faceId := s.faceId
      twinSlot := tw, twinSec := twIdx
      shellPair := atotalShellPairIdx surv.length firstKb p
      orient := if kb == 1 then 1 else -1 }

private def VkabPinchPass1Slot (p : BitVec 64) (b pIdx idx faceId : Nat) (ori : Int) :
    Mem 64 → Prop :=
  fun m => b < 2 ^ 32 ∧ pIdx < 2 ^ 32 ∧ idx < 2 ^ 32 ∧ faceId < 2 ^ 32 ∧ vkabInI32 ori ∧
    ∃ w4 w5 w6 : BitVec 32,
      array (t := i32) p
        [ BitVec.ofNat 32 b, BitVec.ofNat 32 pIdx, BitVec.ofNat 32 idx,
          BitVec.ofNat 32 faceId, w4, w5, w6, BitVec.ofInt 32 ori ] m

private def VkabPinchPass1Array (base : BitVec 64) (b : Nat) :
    List (Nat × AtotalJetSectorModel × Nat × Nat) → Nat → Mem 64 → Prop
  | [], _ => emp
  | (idx, s, kb, _) :: rest, off =>
      VkabPinchPass1Slot base b off idx s.faceId (if kb == 1 then 1 else -1) ⋆
      VkabPinchPass1Array (base + 32#64) b rest (off + 1)

private def VkabPinchPass2Buf (base : BitVec 64) (b firstKb done : Nat)
    (surv : List (Nat × AtotalJetSectorModel × Nat × Nat)) : Mem 64 → Prop :=
  VkabAtotalPinchTwinArrayAt base ((vkabPinchOfSurv b firstKb surv).take done) ⋆
  VkabPinchPass1Array (base + BitVec.ofNat 64 (32 * done)) b (surv.drop done) done

private theorem vkab_pinchPass1Array_append (base : BitVec 64) (b off : Nat)
    (xs ys : List (Nat × AtotalJetSectorModel × Nat × Nat)) :
    VkabPinchPass1Array base b (xs ++ ys) off =
      (VkabPinchPass1Array base b xs off ⋆
       VkabPinchPass1Array (base + BitVec.ofNat 64 (32 * xs.length)) b ys (off + xs.length)) := by
  induction xs generalizing base off with
  | nil =>
    simp only [List.nil_append, List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.add_zero,
      VkabPinchPass1Array]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x rest ih =>
    rcases x with ⟨idx, s, kb, ka⟩
    simp only [List.cons_append, List.length_cons, VkabPinchPass1Array]
    rw [ih (base + 32#64) (off + 1)]
    have hptr : base + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        base + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1; wnf_omega
    rw [hptr, show off + 1 + rest.length = off + (rest.length + 1) by omega]
    funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem vkab_pinch_pass1_load_sec {base : BitVec 64} {b off k : Nat}
    {xs : List (Nat × AtotalJetSectorModel × Nat × Nat)} (hk : k < xs.length)
    {P : Mem 64 → Prop} {m : Mem 64} (hm : (VkabPinchPass1Array base b xs off ⋆ P) m) :
    (xs[k]'hk).1 < 2 ^ 32 ∧
    loadVal m i32 (base + BitVec.ofNat 64 (32 * k) + 8#64) =
      some (BitVec.ofNat 32 (xs[k]'hk).1) := by
  have hsp : xs = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by
    calc xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
      _ = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hk]
  rw [hsp, vkab_pinchPass1Array_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabPinchPass1Array] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, _, hIdx32, _, _, w4, w5, w6, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabPinchPass1Slot (base + BitVec.ofNat 64 (32 * k)) _ _ _ _ _ ⋆ _) m)
  refine ⟨hIdx32, ?_⟩
  have hld := vkab_array32_load (i := 2) (by simp) (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  simpa using hld

private theorem vkab_pinchTwin_load_sec {base : BitVec 64} {k : Nat}
    {xs : List AtotalPinchTwinModel} (hk : k < xs.length) {P : Mem 64 → Prop} {m : Mem 64}
    (hm : (VkabAtotalPinchTwinArrayAt base xs ⋆ P) m) :
    (xs[k]'hk).sectorIdx < 2 ^ 32 ∧
    loadVal m i32 (base + BitVec.ofNat 64 (32 * k) + 8#64) =
      some (BitVec.ofNat 32 (xs[k]'hk).sectorIdx) := by
  have hsp : xs = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by
    calc xs = xs.take k ++ xs.drop k := (List.take_append_drop k xs).symm
      _ = xs.take k ++ (xs[k]'hk :: xs.drop (k + 1)) := by rw [List.drop_eq_getElem_cons hk]
  rw [hsp, vkab_pinchTwinArrayAt_append, List.length_take_of_le (by omega)] at hm
  simp only [VkabAtotalPinchTwinArrayAt] at hm
  obtain ⟨m1, m2, hu, hdj, hAt, hRest⟩ := sep_iff.mp
    (fperm% hm : (VkabAtotalPinchTwinAt (base + BitVec.ofNat 64 (32 * k)) (xs[k]'hk) ⋆ _) m)
  refine ⟨hAt.2.2.1, ?_⟩
  have hld := vkab_array32_load (i := 2) (by simp)
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hAt.2.2.2.2.2.2.2.2, hRest⟩)
  simpa using hld

private theorem vkab_pinch_pass2_step {twPtr totTw p3 part spair : BitVec 64}
    {b firstKb : Nat} {surv : List (Nat × AtotalJetSectorModel × Nat × Nat)}
    {P : Mem 64 → Prop} {m : Mem 64}
    (hp3Lt : p3.toNat < surv.length) (hPartLt : part.toNat < surv.length)
    (hPartEq : part.toNat = atotalPairSlot surv.length firstKb p3.toNat)
    (hSpEq : spair.toNat = atotalShellPairIdx surv.length firstKb p3.toNat)
    (hSp32 : spair.toNat < 2 ^ 32) (hTwSum : totTw.toNat + p3.toNat < 2 ^ 64)
    (hPartSum : totTw.toNat + part.toNat < 2 ^ 64) (hPart32 : part.toNat < 2 ^ 32)
    (hm : (VkabPinchPass2Buf (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b firstKb p3.toNat
      surv ⋆ P) m) :
    let q := twPtr + (totTw + p3) * 32#64
    let qp := twPtr + (totTw + part) * 32#64
    let twIdx := (surv.getD part.toNat (0, default, 0, 0)).1
    let m1 := storeMem m i32 (q + 16#64) (BitVec.truncate 32 part)
    let m2 := storeMem m1 i32 (q + 20#64) (BitVec.ofNat 32 twIdx)
    let m3 := storeMem m2 i32 (q + 24#64) (BitVec.truncate 32 spair)
    storeOk m i32 (q + 16#64) ∧ loadVal m1 i32 (qp + 8#64) = some (BitVec.ofNat 32 twIdx) ∧
    storeOk m1 i32 (q + 20#64) ∧ storeOk m2 i32 (q + 24#64) ∧
    (VkabPinchPass2Buf (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b firstKb (p3.toNat + 1)
      surv ⋆ P) m3 := by
  let base := twPtr + BitVec.ofNat 64 (32 * totTw.toNat)
  have hQeq : twPtr + (totTw + p3) * 32#64 = base + BitVec.ofNat 64 (32 * p3.toNat) := by
    rw [vkab_bv64_add_u32_mul _ _ _ _ hTwSum, BitVec.add_assoc]; congr 1; wnf_omega
  have hQPeq : twPtr + (totTw + part) * 32#64 = base + BitVec.ofNat 64 (32 * part.toNat) := by
    rw [vkab_bv64_add_u32_mul _ _ _ _ hPartSum, BitVec.add_assoc]; congr 1; wnf_omega
  have hDrop : surv.drop p3.toNat = surv[p3.toNat]'hp3Lt :: surv.drop (p3.toNat + 1) :=
    List.drop_eq_getElem_cons hp3Lt
  dsimp only [VkabPinchPass2Buf] at hm ⊢
  rw [hDrop] at hm; simp only [VkabPinchPass1Array] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨hb32, hp32, hIdx32, hFc32, hOri32, w4, w5, w6, hArr⟩, hRest⟩ :=
    sep_iff.mp (fperm% hm : (VkabPinchPass1Slot (base + BitVec.ofNat 64 (32 * p3.toNat))
      b p3.toNat (surv[p3.toNat]'hp3Lt).1 (surv[p3.toNat]'hp3Lt).2.1.faceId _ ⋆ _) m)
  obtain ⟨st4, hm1⟩ := vkab_array32_store (i := 4) (by simp) (BitVec.truncate 32 part)
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  have hTwIdxG : (surv.getD part.toNat (0, default, 0, 0)).1 = (surv[part.toNat]'hPartLt).1 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hPartLt]; rfl
  have hLdSec : (surv[part.toNat]'hPartLt).1 < 2 ^ 32 ∧
      loadVal (storeMem m i32 (base + BitVec.ofNat 64 (32 * p3.toNat) + 16#64)
        (BitVec.truncate 32 part)) i32 (base + BitVec.ofNat 64 (32 * part.toNat) + 8#64) =
      some (BitVec.ofNat 32 (surv[part.toNat]'hPartLt).1) := by
    by_cases hLt : part.toNat < p3.toNat
    · have hLenT : ((vkabPinchOfSurv b firstKb surv).take p3.toNat).length = p3.toNat := by
        rw [List.length_take_of_le (by simp [vkabPinchOfSurv]; omega)]
      obtain ⟨h32, hL⟩ := vkab_pinchTwin_load_sec (k := part.toNat) (by omega)
        (fperm% hm1 : (VkabAtotalPinchTwinArrayAt base
          ((vkabPinchOfSurv b firstKb surv).take p3.toNat) ⋆ _) _)
      have hElem : ((vkabPinchOfSurv b firstKb surv).take p3.toNat)[part.toNat]'(by omega) =
          (vkabPinchOfSurv b firstKb surv)[part.toNat]'(by simp [vkabPinchOfSurv]; omega) :=
        List.getElem_take
      rw [hElem] at h32 hL
      simp only [vkabPinchOfSurv, List.getElem_map, List.getElem_range, hTwIdxG] at h32 hL
      exact ⟨h32, hL⟩
    · by_cases hEq : part.toNat = p3.toNat
      · have hPe : part = p3 := BitVec.eq_of_toNat_eq hEq; subst hPe
        refine ⟨hIdx32, ?_⟩
        simpa using vkab_array32_load (i := 2) (by simp) hm1
      · have hGt : p3.toNat + 1 ≤ part.toNat := by omega
        obtain ⟨h32, hL⟩ := vkab_pinch_pass1_load_sec (k := part.toNat - (p3.toNat + 1))
          (by rw [List.length_drop]; omega)
          (fperm% hm1 : (VkabPinchPass1Array
            (base + BitVec.ofNat 64 (32 * p3.toNat) + 32#64) b (surv.drop (p3.toNat + 1))
            (p3.toNat + 1) ⋆ _) _)
        have hAddr : base + BitVec.ofNat 64 (32 * p3.toNat) + 32#64 +
            BitVec.ofNat 64 (32 * (part.toNat - (p3.toNat + 1))) =
            base + BitVec.ofNat 64 (32 * part.toNat) := by
          rw [BitVec.add_assoc, BitVec.add_assoc]; congr 1; wnf_omega
        rw [hAddr] at hL; rw [List.getElem_drop] at h32 hL
        simp only [show p3.toNat + 1 + (part.toNat - (p3.toNat + 1)) = part.toNat by omega] at h32
        simp only [show p3.toNat + 1 + (part.toNat - (p3.toNat + 1)) = part.toNat by omega] at hL
        exact ⟨h32, hL⟩
  obtain ⟨st5, hm2⟩ := vkab_array32_store (i := 5) (by simp)
    (BitVec.ofNat 32 (surv.getD part.toNat (0, default, 0, 0)).1) hm1
  obtain ⟨st6, hm3⟩ := vkab_array32_store (i := 6) (by simp) (BitVec.truncate 32 spair) hm2
  rw [hQeq, hQPeq]
  refine ⟨st4, by rw [hTwIdxG]; exact hLdSec.2, st5, st6, ?_⟩
  have hTakeS : (vkabPinchOfSurv b firstKb surv).take (p3.toNat + 1) =
      (vkabPinchOfSurv b firstKb surv).take p3.toNat ++
      [(vkabPinchOfSurv b firstKb surv)[p3.toNat]'(by simp [vkabPinchOfSurv]; omega)] :=
    List.take_succ_eq_append_getElem (by simp [vkabPinchOfSurv]; omega)
  rw [hTakeS, vkab_pinchTwinArrayAt_append,
      List.length_take_of_le (by simp [vkabPinchOfSurv]; omega)]
  simp only [VkabAtotalPinchTwinArrayAt]
  have hAddrN : base + BitVec.ofNat 64 (32 * p3.toNat) + 32#64 =
      base + BitVec.ofNat 64 (32 * (p3.toNat + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hAddrN] at hm3
  obtain ⟨mA, mB, huA, hdjA, hArr3, hRestA⟩ := sep_iff.mp hm3
  have hTrPart : BitVec.truncate 32 part = BitVec.ofNat 32 part.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hPart32]
  have hTrSp : BitVec.truncate 32 spair = BitVec.ofNat 32 spair.toNat := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hSp32]
  simp only [List.set_cons_succ, List.set_cons_zero, hTrPart, hTrSp] at hArr3
  have hGetP : surv.getD p3.toNat (0, default, 0, 0) = surv[p3.toNat]'hp3Lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp3Lt]; rfl
  have hTwAt : VkabAtotalPinchTwinAt (base + BitVec.ofNat 64 (32 * p3.toNat))
      ((vkabPinchOfSurv b firstKb surv)[p3.toNat]'(by simp [vkabPinchOfSurv]; omega)) mA := by
    simp only [vkabPinchOfSurv, List.getElem_map, List.getElem_range, hGetP, ← hPartEq, ← hSpEq]
    exact ⟨hb32, hp32, hIdx32, hFc32, hPart32, by rw [hTwIdxG]; exact hLdSec.1, hSp32, hOri32,
      hArr3⟩
  have hComb := sep_iff.mpr ⟨mA, mB, huA, hdjA, hTwAt, hRestA⟩; fperm hComb

private theorem vkab_pinch_pass1_store5 {twPtr sPtr totTw p b k2 : BitVec 64}
    {secsNext : List AtotalJetSectorModel} {cells : List AtotalCadCell3Model}
    {sf twCap : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hb32 : b.toNat < 2 ^ 32) (hp32 : p.toNat < 2 ^ 32) (hSf32 : sf < 2 ^ 32)
    (hIdx2Lt : sf + k2.toNat < secsNext.length) (hIdx32 : sf + k2.toNat < 2 ^ 32)
    (hTwSum : totTw.toNat + p.toNat < twCap) (hTwCap64 : twCap < 2 ^ 64)
    (hpEq : p.toNat = (atotalBranchSurviving cells secsNext sf k2.toNat).length)
    (hNeK : (cells.getD (secsNext[sf + k2.toNat]'hIdx2Lt).cellBelow default).keep3d ≠
      (cells.getD (secsNext[sf + k2.toNat]'hIdx2Lt).cellAbove default).keep3d)
    (hm : (VkabPinchPass1Array (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b.toNat
             (atotalBranchSurviving cells secsNext sf k2.toNat) 0 ⋆
           VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat)))
             (twCap - (totTw.toNat + p.toNat)) ⋆
           VkabJetSectorArrayAt sPtr secsNext ⋆ P) m) :
    let q := twPtr + (totTw + p) * 32#64
    let s2 := secsNext[sf + k2.toNat]'hIdx2Lt
    let kb := (cells.getD s2.cellBelow default).keep3d
    let ori : BitVec 32 := if kb = 1 then 1#32 else 0#32 - 1#32
    let m1 := storeMem m i32 q (BitVec.truncate 32 b)
    let m2 := storeMem m1 i32 (q + 4#64) (BitVec.truncate 32 p)
    let m3 := storeMem m2 i32 (q + 8#64)
      (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2))
    let m4 := storeMem m3 i32 (q + 12#64) (BitVec.ofNat 32 s2.faceId)
    let m5 := storeMem m4 i32 (q + 28#64) ori
    storeOk m i32 q ∧ storeOk m1 i32 (q + 4#64) ∧ storeOk m2 i32 (q + 8#64) ∧
    storeOk m3 i32 (q + 12#64) ∧ storeOk m4 i32 (q + 28#64) ∧
    loadVal m3 i32 (sPtr + (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2) * 128#64 + 100#64) =
      some (BitVec.ofNat 32 s2.faceId) ∧
    (VkabPinchPass1Array (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b.toNat
       (atotalBranchSurviving cells secsNext sf (k2.toNat + 1)) 0 ⋆
     VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + (p.toNat + 1))))
       (twCap - (totTw.toNat + (p.toNat + 1))) ⋆
     VkabJetSectorArrayAt sPtr secsNext ⋆ P) m5 := by
  have hSlotOff : twPtr + (totTw + p) * 32#64 =
      twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat)) :=
    vkab_bv64_add_u32_mul twPtr totTw p 32 (by omega)
  have hFc32 : (secsNext[sf + k2.toNat]'hIdx2Lt).faceId < 2 ^ 32 := by
    rcases (vkab_jetSectorArrayAt_to_ro (fperm% hm : (VkabJetSectorArrayAt sPtr secsNext ⋆ _) m)
      hIdx2Lt).2.1 with ⟨_, _, _, _, _, _, _, _, _, hF, _⟩
    exact hF
  rw [show twCap - (totTw.toNat + p.toNat) = 1 + (twCap - (totTw.toNat + (p.toNat + 1))) by omega,
      vkab_u32x8Slots_append] at hm
  simp only [VkabU32x8Slots] at hm
  have hAddrN : twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat)) +
      BitVec.ofNat 64 (32 * 1) = twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + (p.toNat + 1))) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hAddrN] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨ws, hw8, hArr⟩, hRest⟩ := sep_iff.mp
    (fperm% hm : ((fun mx => ∃ ws : List (BitVec 32), ws.length = 8 ∧
      array (t := i32) (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat))) ws mx) ⋆ _) m)
  obtain ⟨st0, h1⟩ := vkab_array32_store (i := 0) (by omega) (BitVec.truncate 32 b)
    (sep_iff.mpr ⟨m1, m2, hu, hdj, hArr, hRest⟩)
  obtain ⟨st1, h2⟩ := vkab_array32_store (i := 1) (by simp [hw8]) (BitVec.truncate 32 p) h1
  obtain ⟨st2, h3⟩ := vkab_array32_store (i := 2) (by simp [hw8])
    (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2)) h2
  obtain ⟨st3, h4⟩ := vkab_array32_store (i := 3) (by simp [hw8])
    (BitVec.ofNat 32 (secsNext[sf + k2.toNat]'hIdx2Lt).faceId) h3
  let kb := (cells.getD (secsNext[sf + k2.toNat]'hIdx2Lt).cellBelow default).keep3d
  obtain ⟨st7, h5⟩ := vkab_array32_store (i := 7) (by simp [hw8])
    (if kb = 1 then 1#32 else 0#32 - 1#32) h4
  have lFace := (vkab_pinch_sec_ro hSf32 hIdx2Lt (by omega)
    (fperm% h3 : (VkabJetSectorArrayAt sPtr secsNext ⋆ _) _)).2.2.2.2
  rw [← hSlotOff] at st0 st1 st2 st3 st7 lFace h5
  simp only [Nat.mul_zero, BitVec.add_zero] at st0 st1 st2 st3 st7 lFace h5
  refine ⟨st0, st1, st2, st3, st7, lFace, ?_⟩
  have hGetS : secsNext.getD (sf + k2.toNat) default = secsNext[sf + k2.toNat]'hIdx2Lt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx2Lt]; rfl
  have hSurvS : atotalBranchSurviving cells secsNext sf (k2.toNat + 1) =
      atotalBranchSurviving cells secsNext sf k2.toNat ++
      [(sf + k2.toNat, secsNext[sf + k2.toNat]'hIdx2Lt, kb,
        (cells.getD (secsNext[sf + k2.toNat]'hIdx2Lt).cellAbove default).keep3d)] := by
    rw [atotalBranchSurviving]; dsimp only; rw [hGetS]
    split; · rfl
    · rename_i hF; exact absurd (bne_iff_ne.mpr hNeK) hF
  rw [hSurvS, vkab_pinchPass1Array_append, ← hpEq, Nat.zero_add]
  simp only [VkabPinchPass1Array]
  have hBaseP : twPtr + BitVec.ofNat 64 (32 * totTw.toNat) + BitVec.ofNat 64 (32 * p.toNat) =
      twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hBaseP]
  obtain ⟨mA, mB, huA, hdjA, hArr5, hRestA⟩ := sep_iff.mp h5
  rw [hSlotOff] at hArr5
  have hWList :
      ((((ws.set 0 (BitVec.truncate 32 b)).set 1 (BitVec.truncate 32 p)).set 2
        (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2))).set 3
        (BitVec.ofNat 32 (secsNext[sf + k2.toNat]'hIdx2Lt).faceId)).set 7
        (if kb = 1 then 1#32 else 0#32 - 1#32) =
      [ BitVec.ofNat 32 b.toNat, BitVec.ofNat 32 p.toNat, BitVec.ofNat 32 (sf + k2.toNat),
        BitVec.ofNat 32 (secsNext[sf + k2.toNat]'hIdx2Lt).faceId,
        ws[4]'(by omega), ws[5]'(by omega), ws[6]'(by omega),
        BitVec.ofInt 32 (if kb == 1 then 1 else -1) ] := by
    rcases ws with
      _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, _ | ⟨a5, _ | ⟨a6, _ | ⟨a7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩
      <;> (try simp at hw8)
    simp only [List.set_cons_zero, List.set_cons_succ, List.getElem_cons_succ,
      List.getElem_cons_zero, List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, trivial, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hb32]
    · apply BitVec.eq_of_toNat_eq
      simp [BitVec.truncate, BitVec.toNat_setWidth, Nat.mod_eq_of_lt hp32]
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_add,
        vkab_bv32_zext64_toNat _ hSf32, BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega : sf + k2.toNat < 2 ^ 64), Nat.mod_eq_of_lt hIdx32]
    · by_cases hkb : kb = 1 <;> simp [hkb]
  rw [hWList] at hArr5
  have hSlot : VkabPinchPass1Slot (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat)))
      b.toNat p.toNat (sf + k2.toNat) (secsNext[sf + k2.toNat]'hIdx2Lt).faceId
      (if kb == 1 then 1 else -1) mA :=
    ⟨hb32, hp32, hIdx32, hFc32, by split <;> (unfold vkabInI32; omega),
     ws[4]'(by omega), ws[5]'(by omega), ws[6]'(by omega), hArr5⟩
  have hComb := sep_iff.mpr ⟨mA, mB, huA, hdjA, hSlot, hRestA⟩; fperm hComb

private theorem vkab_pinch_sort_all_unique_take {secs secsAll pref : List AtotalJetSectorModel}
    {brs : List AtotalBranchModel} {k : Nat}
    (hAll : atotalSortAllBranchesAux secs brs = some secsAll)
    (hPref : atotalSortAllBranchesAux secs (brs.take k) = some pref) :
    secsAll.take pref.length = pref := by
  have hSp : brs = brs.take k ++ brs.drop k := (List.take_append_drop k brs).symm
  rw [hSp, atotalSortAllBranchesAux_append, hPref] at hAll
  cases hD : atotalSortAllBranchesAux secs (brs.drop k) with
  | none => rw [hD] at hAll; cases hAll
  | some r =>
    rw [hD] at hAll; simp only [Option.some.injEq] at hAll
    rw [← hAll, List.take_left]

private theorem vkab_pinch_shr1_toNat (x : BitVec 64) : (x >>> 1#64).toNat = x.toNat / 2 := by
  change (x >>> (1 : Nat)).toNat = x.toNat / 2
  rw [BitVec.toNat_ushiftRight]; exact Nat.shiftRight_eq_div_pow x.toNat 1

private theorem vkab_pinch_post_fail {rc : BitVec 64} (hne : rc ≠ BitVec.ofNat 64 vkabOk)
    {sPtr outPtr twPtr : BitVec 64} {cells : List AtotalCadCell3Model}
    {brs : List AtotalBranchModel} {secs : List AtotalJetSectorModel} {twCap : Nat}
    {R : Mem 64 → Prop} {m' : Mem 64} (hN : ¬ VkabDecomposePinchesValid cells brs secs twCap) :
    VkabDecomposePinchesPost rc sPtr outPtr twPtr cells brs secs twCap R m' :=
  ⟨⟨fun h => absurd h hne, fun hv => absurd hv hN⟩, fun h => absurd h hne⟩

private theorem vkab_pinch_prev_bound {brs : List AtotalBranchModel} {b sf : Nat}
    (hb : b < brs.length) (hSf : sf = atotalBranchSecPrefix brs b)
    (hPrevBr : ∀ (j : Nat) (_ : j < b) (hjL : j < brs.length),
      (brs[j]'hjL).sectorFirst = atotalBranchSecPrefix brs j) :
    ∀ (j : Nat) (hj : j < (brs.take b).length),
      ((brs.take b)[j]'hj).sectorFirst + ((brs.take b)[j]'hj).sectorDeg ≤ sf := fun j hj => by
  rw [List.length_take_of_le (by omega)] at hj; rw [List.getElem_take]
  have h1 := vkab_branch_sec_prefix_mono brs (show j + 1 ≤ b by omega)
  simp only [atotalBranchSecPrefix, List.getElem?_eq_getElem (by omega : j < brs.length)] at h1
  rw [← hPrevBr j hj (by omega)] at h1; omega

private theorem vkab_pinch_elem_all {secs secsNext secsAll : List AtotalJetSectorModel}
    {brs : List AtotalBranchModel} {b sf sd : Nat}
    (hLen : secsNext.length = secs.length) (hBd : sf + sd ≤ secs.length)
    (hAll : atotalSortAllBranchesAux secs brs = some secsAll)
    (hPref : atotalSortAllBranchesAux secs (brs.take (b + 1)) = some (secsNext.take (sf + sd)))
    (j : Nat) (hj : j < sd) :
    ∃ hAllL : sf + j < secsAll.length,
      secsAll[sf + j]'hAllL = secsNext[sf + j]'(by omega) := by
  have hTk := vkab_pinch_sort_all_unique_take hAll hPref
  rw [List.length_take_of_le (by omega)] at hTk
  have hL : sf + j < (secsAll.take (sf + sd)).length := by
    rw [hTk, List.length_take_of_le (by omega)]; omega
  have hAllL : sf + j < secsAll.length := by rw [List.length_take] at hL; omega
  have h1 := congrArg (fun l => l[sf + j]?) hTk
  rw [List.getElem?_eq_getElem hL, List.getElem_take,
      List.getElem?_eq_getElem (by rw [List.length_take_of_le (by omega)]; omega),
      List.getElem_take] at h1
  exact ⟨hAllL, Option.some.inj h1⟩

private theorem vkab_pinch_ring_elem_contra {cells : List AtotalCadCell3Model}
    {brs : List AtotalBranchModel} {secs secsNext : List AtotalJetSectorModel}
    {b sf sd twCap : Nat} {nCells k : BitVec 64} (hb : b < brs.length)
    (hSf : (brs[b]'hb).sectorFirst = sf) (hSd : (brs[b]'hb).sectorDeg = sd)
    (hCLen : nCells.toNat = cells.length) (hNextLen : secsNext.length = secs.length)
    (hSdBd : sf + sd ≤ secs.length)
    (hPref : atotalSortAllBranchesAux secs (brs.take (b + 1)) = some (secsNext.take (sf + sd)))
    (hkLt : k.toNat < sd)
    (hCb32 : (secsNext[sf + k.toNat]'(by omega)).cellBelow < 2 ^ 32)
    (hCa32 : (secsNext[sf + k.toNat]'(by omega)).cellAbove < 2 ^ 32) :
    let sk := secsNext[sf + k.toNat]'(by omega)
    let V := VkabDecomposePinchesValid cells brs secs twCap
    (nCells.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellBelow)).toNat → ¬ V) ∧
    (nCells.toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellAbove)).toNat → ¬ V) ∧
    (BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellBelow) =
      BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellAbove) → ¬ V) ∧
    (∀ (nxtK : BitVec 64) (hNxtLt : nxtK.toNat < sd),
      nxtK.toNat = (if k.toNat + 1 < sd then k.toNat + 1 else 0) →
      (secsNext[sf + nxtK.toNat]'(by omega)).cellBelow < 2 ^ 32 →
      BitVec.setWidth 64 (BitVec.ofNat 32 (secsNext[sf + nxtK.toNat]'(by omega)).cellBelow) ≠
        BitVec.setWidth 64 (BitVec.ofNat 32 sk.cellAbove) → ¬ V) ∧
    (∀ (hCbLt : sk.cellBelow < cells.length),
      (cells[sk.cellBelow]'hCbLt).keep3d < 2 ^ 32 →
      (1#64 : BitVec 64).toNat <
        (BitVec.setWidth 64 (BitVec.ofNat 32 (cells[sk.cellBelow]'hCbLt).keep3d)).toNat → ¬ V) ∧
    (∀ (hCaLt : sk.cellAbove < cells.length),
      (cells[sk.cellAbove]'hCaLt).keep3d < 2 ^ 32 →
      (1#64 : BitVec 64).toNat <
        (BitVec.setWidth 64 (BitVec.ofNat 32 (cells[sk.cellAbove]'hCaLt).keep3d)).toNat → ¬ V) := by
  refine ⟨fun h0 hV => ?_, fun h0 hV => ?_, fun h0 hV => ?_, fun nxtK hNxtLt hNxt hN32 h0 hV => ?_,
    fun hCbLt hKb32 h0 hV => ?_, fun hCaLt hKa32 h0 hV => ?_⟩
  · obtain ⟨secsAll, hAllS, hRings, _⟩ := hV.2.2.2.2.2.2.2.2.2
    have hR := hRings b hb; dsimp only at hR; rw [hSf, hSd] at hR
    obtain ⟨hAL, hEq⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref k.toNat hkLt
    have h1 := (hR.2.2.2.2.2.1 k.toNat hkLt hAL).1; rw [hEq] at h1
    rw [vkab_bv32_zext64_toNat _ hCb32, hCLen] at h0; omega
  · obtain ⟨secsAll, hAllS, hRings, _⟩ := hV.2.2.2.2.2.2.2.2.2
    have hR := hRings b hb; dsimp only at hR; rw [hSf, hSd] at hR
    obtain ⟨hAL, hEq⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref k.toNat hkLt
    have h1 := (hR.2.2.2.2.2.1 k.toNat hkLt hAL).2.1; rw [hEq] at h1
    rw [vkab_bv32_zext64_toNat _ hCa32, hCLen] at h0; omega
  · obtain ⟨secsAll, hAllS, hRings, _⟩ := hV.2.2.2.2.2.2.2.2.2
    have hR := hRings b hb; dsimp only at hR; rw [hSf, hSd] at hR
    obtain ⟨hAL, hEq⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref k.toNat hkLt
    have h1 := (hR.2.2.2.2.2.1 k.toNat hkLt hAL).2.2.1; rw [hEq] at h1
    exact h1 ((vkab_bv32_zext_eq_zext hCb32 hCa32).mp h0)
  · obtain ⟨secsAll, hAllS, hRings, _⟩ := hV.2.2.2.2.2.2.2.2.2
    have hR := hRings b hb; dsimp only at hR; rw [hSf, hSd] at hR
    obtain ⟨hAL, hE1⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref k.toNat hkLt
    obtain ⟨hNL, hE2⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref nxtK.toNat hNxtLt
    apply h0; apply (vkab_bv32_zext_eq_zext hN32 hCa32).mpr
    rw [← hE2, ← hE1]; by_cases hk1L : k.toNat + 1 < sd
    · have hN1 : nxtK.toNat = k.toNat + 1 := by simp [hNxt, hk1L]
      have hC := ((hR.2.2.2.2.2.1 k.toNat hkLt hAL).2.2.2.2.2.2 hk1L
        (by have := hR.2.2.2.1; omega)).2
      simpa [hN1, Nat.add_assoc] using hC.symm
    · have hN0 : nxtK.toNat = 0 := by simp [hNxt, hk1L]
      have hLast := hR.2.2.2.2.2.2 (by have := hR.2.2.2.1; omega) (by have := hR.2.2.2.1; omega)
      have hKe : k.toNat = sd - 1 := by omega
      have hIdxE : sf + (sd - 1) = sf + sd - 1 := by omega
      simpa [hN0, hKe, hIdxE] using hLast.symm
  · obtain ⟨secsAll, hAllS, hRings, _⟩ := hV.2.2.2.2.2.2.2.2.2
    have hR := hRings b hb; dsimp only at hR; rw [hSf, hSd] at hR
    obtain ⟨hAL, hEq⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref k.toNat hkLt
    have h1 := (hR.2.2.2.2.2.1 k.toNat hkLt hAL).2.2.2.1
    rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbLt] at h1
    rw [vkab_bv32_zext64_toNat _ hKb32] at h0; change 1 < _ at h0; dsimp at h1; omega
  · obtain ⟨secsAll, hAllS, hRings, _⟩ := hV.2.2.2.2.2.2.2.2.2
    have hR := hRings b hb; dsimp only at hR; rw [hSf, hSd] at hR
    obtain ⟨hAL, hEq⟩ := vkab_pinch_elem_all hNextLen hSdBd hAllS hPref k.toNat hkLt
    have h1 := (hR.2.2.2.2.2.1 k.toNat hkLt hAL).2.2.2.2.1
    rw [hEq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaLt] at h1
    rw [vkab_bv32_zext64_toNat _ hKa32] at h0; change 1 < _ at h0; dsimp at h1; omega

private theorem vkab_pinch_surv_step_eq {cells : List AtotalCadCell3Model}
    {secsNext : List AtotalJetSectorModel} {sf k : Nat} (hIdx : sf + k < secsNext.length)
    (hCbLt : (secsNext[sf + k]'hIdx).cellBelow < cells.length)
    (hCaLt : (secsNext[sf + k]'hIdx).cellAbove < cells.length) :
    let sk := secsNext[sf + k]'hIdx
    let kb := (cells[sk.cellBelow]'hCbLt).keep3d
    let ka := (cells[sk.cellAbove]'hCaLt).keep3d
    (cells.getD sk.cellBelow default).keep3d = kb ∧
    (cells.getD sk.cellAbove default).keep3d = ka ∧
    (kb ≠ ka → atotalBranchSurviving cells secsNext sf (k + 1) =
      atotalBranchSurviving cells secsNext sf k ++ [(sf + k, sk, kb, ka)]) ∧
    (kb = ka → atotalBranchSurviving cells secsNext sf (k + 1) =
      atotalBranchSurviving cells secsNext sf k) := by
  have hGetS : secsNext.getD (sf + k) default = secsNext[sf + k]'hIdx := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hIdx]; rfl
  have hGetKb : (cells.getD (secsNext[sf + k]'hIdx).cellBelow default).keep3d =
      (cells[(secsNext[sf + k]'hIdx).cellBelow]'hCbLt).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCbLt]; rfl
  have hGetKa : (cells.getD (secsNext[sf + k]'hIdx).cellAbove default).keep3d =
      (cells[(secsNext[sf + k]'hIdx).cellAbove]'hCaLt).keep3d := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hCaLt]; rfl
  refine ⟨hGetKb, hGetKa, fun hNe => ?_, fun hEq => ?_⟩
  · rw [atotalBranchSurviving]; dsimp only; rw [hGetS, hGetKb, hGetKa]
    split; · rfl
    · rename_i hF; exact absurd (bne_iff_ne.mpr hNe) hF
  · rw [atotalBranchSurviving]; dsimp only; rw [hGetS, hGetKb, hGetKa]
    split; · rename_i hT; exact absurd hEq (bne_iff_ne.mp hT)
    · rfl

private theorem vkab_pinch_cap_contra {cells : List AtotalCadCell3Model}
    {brs : List AtotalBranchModel} {secs secsCur secsNext : List AtotalJetSectorModel}
    {b sf sd totTw mCnt twCap : Nat} (hb : b < brs.length)
    (hSf : (brs[b]'hb).sectorFirst = sf) (hSd : (brs[b]'hb).sectorDeg = sd)
    (hSfPref : sf = atotalBranchSecPrefix brs b)
    (hPrevBr : ∀ (j : Nat) (_ : j < b) (hjL : j < brs.length),
      (brs[j]'hjL).sectorFirst = atotalBranchSecPrefix brs j)
    (hLenN : secsNext.length = secs.length) (hBd : sf + sd ≤ secs.length)
    (hTkCur : secsNext.take sf = secsCur.take sf)
    (hPref : atotalSortAllBranchesAux secs (brs.take (b + 1)) = some (secsNext.take (sf + sd)))
    (hTwLen : totTw = (vkabDecomposeAllPinches cells (brs.take b) secsCur).length)
    (hMCnt : mCnt = (atotalBranchSurviving cells secsNext sf sd).length)
    (hGt : twCap < totTw + mCnt) : ¬ VkabDecomposePinchesValid cells brs secs twCap := by
  intro hV; obtain ⟨secsAll, hAllS, _, hTwCapOk⟩ := hV.2.2.2.2.2.2.2.2.2
  have hTk := vkab_pinch_sort_all_unique_take hAllS hPref
  rw [List.length_take_of_le (by omega)] at hTk
  have hEqP := vkab_pinch_all_take_eq cells hTk (brs.take (b + 1)) fun j hj => by
    rw [List.length_take_of_le (by omega)] at hj; rw [List.getElem_take]
    by_cases hjb : j = b
    · subst hjb; rw [hSf, hSd]; omega
    · have h1 := vkab_pinch_prev_bound hb hSfPref hPrevBr j
        (by rw [List.length_take_of_le (by omega)]; omega)
      rw [List.getElem_take] at h1; omega
  have hLe := vkab_pinch_all_take_len_le cells brs secsAll (show b + 1 ≤ brs.length by omega)
  have hP0 := vkab_pinch_all_take_eq cells hTkCur (brs.take b)
    (vkab_pinch_prev_bound hb hSfPref hPrevBr)
  rw [hEqP, vkab_decompose_all_pinches_take_step cells brs secsNext hb, List.length_append,
      hP0, ← hTwLen, hSf, hSd, vkab_decompose_branch_pinch_len, ← hMCnt] at hLe
  omega

private theorem vkab_pinch_pair_branch_ok {m fk p3 : BitVec 64}
    (hEven : m.toNat % 2 = 0) (hp3 : p3.toNat < m.toNat) (hFk : fk.toNat ≤ 1)
    (hM32 : m.toNat < 2 ^ 32) :
    (fk = 0#64 → p3 &&& 1#64 = 0#64 →
      (p3 + 1#64).toNat < m.toNat ∧
      (p3 + 1#64).toNat = atotalPairSlot m.toNat fk.toNat p3.toNat ∧
      (p3 >>> 1#64).toNat = atotalShellPairIdx m.toNat fk.toNat p3.toNat ∧
      (p3 >>> 1#64).toNat < 2 ^ 32) ∧
    (fk = 0#64 → p3 &&& 1#64 ≠ 0#64 →
      (p3 - 1#64).toNat < m.toNat ∧
      (p3 - 1#64).toNat = atotalPairSlot m.toNat fk.toNat p3.toNat ∧
      (p3 >>> 1#64).toNat = atotalShellPairIdx m.toNat fk.toNat p3.toNat ∧
      (p3 >>> 1#64).toNat < 2 ^ 32) ∧
    (fk ≠ 0#64 → p3 = 0#64 →
      (m - 1#64).toNat < m.toNat ∧
      (m - 1#64).toNat = atotalPairSlot m.toNat fk.toNat p3.toNat ∧
      ((m - 2#64) >>> 1#64).toNat = atotalShellPairIdx m.toNat fk.toNat p3.toNat ∧
      ((m - 2#64) >>> 1#64).toNat < 2 ^ 32) ∧
    (fk ≠ 0#64 → p3 ≠ 0#64 → p3 + 1#64 = m →
      (0#64 : BitVec 64).toNat < m.toNat ∧
      (0#64 : BitVec 64).toNat = atotalPairSlot m.toNat fk.toNat p3.toNat ∧
      ((m - 2#64) >>> 1#64).toNat = atotalShellPairIdx m.toNat fk.toNat p3.toNat ∧
      ((m - 2#64) >>> 1#64).toNat < 2 ^ 32) ∧
    (fk ≠ 0#64 → p3 ≠ 0#64 → p3 + 1#64 ≠ m → p3 &&& 1#64 = 1#64 →
      (p3 + 1#64).toNat < m.toNat ∧
      (p3 + 1#64).toNat = atotalPairSlot m.toNat fk.toNat p3.toNat ∧
      ((p3 - 1#64) >>> 1#64).toNat = atotalShellPairIdx m.toNat fk.toNat p3.toNat ∧
      ((p3 - 1#64) >>> 1#64).toNat < 2 ^ 32) ∧
    (fk ≠ 0#64 → p3 ≠ 0#64 → p3 + 1#64 ≠ m → p3 &&& 1#64 ≠ 1#64 →
      (p3 - 1#64).toNat < m.toNat ∧
      (p3 - 1#64).toNat = atotalPairSlot m.toNat fk.toNat p3.toNat ∧
      ((p3 - 2#64) >>> 1#64).toNat = atotalShellPairIdx m.toNat fk.toNat p3.toNat ∧
      ((p3 - 2#64) >>> 1#64).toNat < 2 ^ 32) := by
  have hp1 : (p3 + 1#64).toNat = p3.toNat + 1 := vkab_bv64_add1_toNat (x := p3) (by omega)
  have hAnd : (p3 &&& 1#64).toNat = p3.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
  refine ⟨fun h0 hEv => ?_, fun h0 hOd => ?_, fun h1 hP0 => ?_, fun h1 hPn hL => ?_,
    fun h1 hPn hNl hOd => ?_, fun h1 hPn hNl hEv => ?_⟩
  · have hf0 : fk.toNat = 0 := congrArg BitVec.toNat h0; have hE := vkab_pinch_mod2_eq0 hEv
    rw [hp1, vkab_pinch_shr1_toNat]; simp [atotalPairSlot, atotalShellPairIdx, hf0, hE]; omega
  · have hf0 : fk.toNat = 0 := congrArg BitVec.toNat h0
    have hO : p3.toNat % 2 ≠ 0 := fun h => hOd (BitVec.eq_of_toNat_eq (hAnd.trans h))
    rw [vkab_pinch_sub1_toNat (by omega), vkab_pinch_shr1_toNat]
    simp [atotalPairSlot, atotalShellPairIdx, hf0, hO]; omega
  · have hf1 : fk.toNat = 1 := by
      have : fk.toNat ≠ 0 := fun h => h1 (vkab_bv64_eq_ofNat h); omega
    have hp0 : p3.toNat = 0 := congrArg BitVec.toNat hP0
    rw [vkab_pinch_sub1_toNat (by omega), vkab_pinch_shr1_toNat, vkab_pinch_sub2_toNat (by omega)]
    simp [atotalPairSlot, atotalShellPairIdx, hf1, hp0]; omega
  · have hf1 : fk.toNat = 1 := by
      have : fk.toNat ≠ 0 := fun h => h1 (vkab_bv64_eq_ofNat h); omega
    have hPos : 0 < p3.toNat :=
      Classical.byContradiction fun h => hPn (vkab_bv64_eq_ofNat (by omega))
    have hLast : p3.toNat + 1 = m.toNat := by
      have := congrArg BitVec.toNat hL; rwa [hp1] at this
    rw [vkab_pinch_shr1_toNat, vkab_pinch_sub2_toNat (by omega)]
    simp [atotalPairSlot, atotalShellPairIdx, hf1, show p3.toNat ≠ 0 by omega, hLast]; omega
  · have hf1 : fk.toNat = 1 := by
      have : fk.toNat ≠ 0 := fun h => h1 (vkab_bv64_eq_ofNat h); omega
    have hPos : 0 < p3.toNat :=
      Classical.byContradiction fun h => hPn (vkab_bv64_eq_ofNat (by omega))
    have hNl' : p3.toNat + 1 ≠ m.toNat := fun h => hNl (BitVec.eq_of_toNat_eq (hp1.trans h))
    have hM1 : p3.toNat % 2 = 1 := by have := congrArg BitVec.toNat hOd; rwa [hAnd] at this
    rw [hp1, vkab_pinch_shr1_toNat, vkab_pinch_sub1_toNat hPos]
    simp [atotalPairSlot, atotalShellPairIdx, hf1, show p3.toNat ≠ 0 by omega, hNl', hM1]; omega
  · have hf1 : fk.toNat = 1 := by
      have : fk.toNat ≠ 0 := fun h => h1 (vkab_bv64_eq_ofNat h); omega
    have hPos : 0 < p3.toNat :=
      Classical.byContradiction fun h => hPn (vkab_bv64_eq_ofNat (by omega))
    have hNl' : p3.toNat + 1 ≠ m.toNat := fun h => hNl (BitVec.eq_of_toNat_eq (hp1.trans h))
    have hM0 : p3.toNat % 2 = 0 := by
      have : p3.toNat % 2 ≠ 1 := fun h => hEv (BitVec.eq_of_toNat_eq (hAnd.trans h)); omega
    rw [vkab_pinch_sub1_toNat hPos, vkab_pinch_shr1_toNat, vkab_pinch_sub2_toNat (by omega)]
    simp [atotalPairSlot, atotalShellPairIdx, hf1, show p3.toNat ≠ 0 by omega, hNl', hM0]; omega

private theorem vkab_pinch_branch_outer_step {sPtr twPtr : BitVec 64} {P : Mem 64 → Prop}
    {m3 : Mem 64} {cells : List AtotalCadCell3Model} {brs : List AtotalBranchModel}
    {secs secsCur sortedSlice : List AtotalJetSectorModel} {b totTw mCnt firstKb : BitVec 64}
    {sf sd twCap : Nat} (hbLt : b.toNat < brs.length) (hSf : (brs[b.toNat]'hbLt).sectorFirst = sf)
    (hSd : (brs[b.toNat]'hbLt).sectorDeg = sd) (hScLen : secsCur.length = secs.length)
    (hSdBd : sf + sd ≤ secs.length) (hSortedLen : sortedSlice.length = sd)
    (hSfPref : sf = atotalBranchSecPrefix brs b.toNat)
    (hPrevBr : ∀ (j : Nat) (_ : j < b.toNat) (hjL : j < brs.length),
      (brs[j]'hjL).sectorFirst = atotalBranchSecPrefix brs j)
    (hDropEq : secsCur.drop sf = secs.drop sf)
    (hPrevVal : ∀ (k : Nat) (_ : k < sf) (hkL : k < secs.length), atotalJetValid (secs[k]'hkL))
    (hSliceVal : ∀ (k : Nat) (hk : k < ((secs.drop sf).take sd).length),
      atotalJetValid (((secs.drop sf).take sd)[k]'hk))
    (hPrevRings : ∀ (j : Nat) (_ : j < b.toNat) (hjL : j < brs.length),
      AtotalBranchRingWf cells secsCur (brs[j]'hjL).sectorFirst (brs[j]'hjL).sectorDeg ∧
      AtotalPinchTwinsValid (vkabDecomposeBranchPinch cells secsCur j
        (brs[j]'hjL).sectorFirst (brs[j]'hjL).sectorDeg))
    (hTwLen : totTw.toNat = (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur).length)
    (hmCntEq : mCnt.toNat = (atotalBranchSurviving cells
      (secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)) sf sd).length)
    (hFkEq : firstKb.toNat = (match (atotalBranchSurviving cells
      (secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)) sf sd)[0]? with
      | some (_, _, kb, _) => kb | none => 0))
    (hRingWf : AtotalBranchRingWf cells
      (secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)) sf sd)
    (hSortStep : let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
      secsNext.length = secs.length ∧ secsNext.take sf = secsCur.take sf ∧
      secsNext.take (sf + sd) = secsCur.take sf ++ sortedSlice ∧
      secsNext.drop (sf + sd) = secsCur.drop (sf + sd) ∧
      atotalSortAllBranchesAux secs (brs.take (b.toNat + 1)) = some (secsNext.take (sf + sd)))
    (hMem3 : let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
      (VkabJetSectorArrayAt sPtr secsNext ⋆
       VkabAtotalPinchTwinArrayAt twPtr
         (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
       VkabPinchPass2Buf (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b.toNat
         firstKb.toNat mCnt.toNat (atotalBranchSurviving cells secsNext sf sd) ⋆
       VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + mCnt.toNat)))
         (twCap - (totTw.toNat + mCnt.toNat)) ⋆ P) m3) :
    let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
    (∀ (k : Nat) (_ : k < sf + sd) (hkL : k < secs.length), atotalJetValid (secs[k]'hkL)) ∧
    secsNext.drop (sf + sd) = secs.drop (sf + sd) ∧
    (∀ (j : Nat) (_ : j < b.toNat + 1) (hjL : j < brs.length),
      AtotalBranchRingWf cells secsNext (brs[j]'hjL).sectorFirst (brs[j]'hjL).sectorDeg ∧
      AtotalPinchTwinsValid (vkabDecomposeBranchPinch cells secsNext j
        (brs[j]'hjL).sectorFirst (brs[j]'hjL).sectorDeg)) ∧
    totTw.toNat + mCnt.toNat =
      (vkabDecomposeAllPinches cells (brs.take (b.toNat + 1)) secsNext).length ∧
    (VkabJetSectorArrayAt sPtr secsNext ⋆
     VkabAtotalPinchTwinArrayAt twPtr
       (vkabDecomposeAllPinches cells (brs.take (b.toNat + 1)) secsNext) ⋆
     VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + mCnt.toNat)))
       (twCap - (totTw.toNat + mCnt.toNat)) ⋆ P) m3 := by
  dsimp only at hMem3 ⊢
  let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
  let surv := atotalBranchSurviving cells secsNext sf sd
  have hmCntSurv : mCnt.toNat = surv.length := hmCntEq
  dsimp only [VkabPinchPass2Buf] at hMem3
  have hDropSurv : surv.drop mCnt.toNat = [] := List.drop_eq_nil_of_le (by omega)
  have hTakeSurv : (vkabPinchOfSurv b.toNat firstKb.toNat surv).take mCnt.toNat =
      vkabPinchOfSurv b.toNat firstKb.toNat surv :=
    List.take_of_length_le (by simp [vkabPinchOfSurv]; omega)
  change (VkabJetSectorArrayAt sPtr secsNext ⋆
    VkabAtotalPinchTwinArrayAt twPtr (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
    (VkabAtotalPinchTwinArrayAt (twPtr + BitVec.ofNat 64 (32 * totTw.toNat))
      ((vkabPinchOfSurv b.toNat firstKb.toNat surv).take mCnt.toNat) ⋆
     VkabPinchPass1Array _ b.toNat (surv.drop mCnt.toNat) mCnt.toNat) ⋆ _ ⋆ P) m3 at hMem3
  rw [hDropSurv, hTakeSurv] at hMem3
  simp only [VkabPinchPass1Array] at hMem3
  have hOfSurvEq : vkabPinchOfSurv b.toNat firstKb.toNat surv =
      vkabDecomposeBranchPinch cells secsNext b.toNat sf sd := by
    dsimp only [vkabPinchOfSurv, vkabDecomposeBranchPinch, atotalDecomposeBranchPinch, surv]
    rw [List.map_map]; congr 1; funext p; dsimp only [Function.comp_def]; rw [hFkEq]; rfl
  rw [hOfSurvEq] at hMem3
  have hPrevBd := vkab_pinch_prev_bound hbLt hSfPref hPrevBr
  have hPrevPEq := vkab_pinch_all_take_eq cells hSortStep.2.1.symm (brs.take b.toNat) hPrevBd
  have hStepAll := vkab_decompose_all_pinches_take_step cells brs secsNext hbLt
  rw [hSf, hSd] at hStepAll
  refine ⟨fun k hk hkL => ?_, ?_, fun j hj hjL => ?_,
    by rw [hStepAll, List.length_append, ← hPrevPEq, ← hTwLen,
           vkab_decompose_branch_pinch_len, ← hmCntEq], ?_⟩
  · by_cases hks : k < sf
    · exact hPrevVal k hks hkL
    · have hE : ((secs.drop sf).take sd)[k - sf]'(by simp; omega) = secs[k]'hkL := by
        simp [show sf + (k - sf) = k by omega]
      rw [← hE]; exact hSliceVal (k - sf) (by simp; omega)
  · rw [hSortStep.2.2.2.1, ← List.drop_drop, hDropEq, List.drop_drop]
  · by_cases hjb : j = b.toNat
    · subst hjb; rw [hSf, hSd]
      exact ⟨hRingWf, vkab_decompose_branch_pinch_valid (atotal_pinch_twins_involution hRingWf)⟩
    · obtain ⟨hR0, hP0⟩ := hPrevRings j (by omega) hjL
      have hBJ : (brs[j]'hjL).sectorFirst + (brs[j]'hjL).sectorDeg ≤ sf := by
        have h1 := hPrevBd j (by rw [List.length_take_of_le (by omega)]; omega)
        rwa [List.getElem_take] at h1
      refine ⟨vkab_pinch_ring_wf_transfer (by omega) hSortStep.2.1 hBJ hR0, ?_⟩
      unfold vkabDecomposeBranchPinch atotalDecomposeBranchPinch at hP0 ⊢
      rwa [vkab_surv_take_eq cells hSortStep.2.1 _ hBJ]
  · rw [hStepAll, vkab_pinchTwinArrayAt_append, ← hPrevPEq, ← hTwLen]; fperm hMem3

private theorem vkab_pinch_hdr_contra {cells : List AtotalCadCell3Model}
    {brs : List AtotalBranchModel} {secs : List AtotalJetSectorModel} {twCap : Nat}
    {nCells nBr : BitVec 64} (hCLen : cells.length = nCells.toNat)
    (hBLen : brs.length = nBr.toNat) (hSec64 : secs.length < 2 ^ 64) :
    let V := VkabDecomposePinchesValid cells brs secs twCap
    (nCells = 0#64 → ¬ V) ∧ ((16384#64 : BitVec 64).toNat < nCells.toNat → ¬ V) ∧
    (nBr = 0#64 → ¬ V) ∧ ((4096#64 : BitVec 64).toNat < nBr.toNat → ¬ V) ∧
    ((BitVec.ofNat 64 secs.length).toNat < (2#64 : BitVec 64).toNat → ¬ V) ∧
    ((16384#64 : BitVec 64).toNat < (BitVec.ofNat 64 secs.length).toNat → ¬ V) :=
  ⟨fun h0 hV => by rw [h0] at hCLen; change cells.length = 0 at hCLen; have := hV.1; omega,
   fun h0 hV => by
     have := hV.2.1; unfold atotalMaxCells at this; rw [← hCLen] at h0
     change 16384 < _ at h0; omega,
   fun h0 hV => by rw [h0] at hBLen; change brs.length = 0 at hBLen; have := hV.2.2.1; omega,
   fun h0 hV => by
     have := hV.2.2.2.1; unfold atotalMaxBranches at this; rw [← hBLen] at h0
     change 4096 < _ at h0; omega,
   fun h0 hV => vkab_bv64_lt_contra hSec64 (by decide) h0 hV.2.2.2.2.1,
   fun h0 hV => vkab_bv64_lt_contra (by decide) hSec64 h0
     (by have := hV.2.2.2.2.2.1; unfold atotalMaxSectors at this; exact this)⟩

private theorem vkab_pinch_branch_hdr_norm {secsLen sf sd bid : Nat} {b secSum : BitVec 64}
    (hSec64 : secsLen < 2 ^ 64) (hSsLe : secSum.toNat ≤ secsLen)
    (hBid32 : bid < 2 ^ 32) (hSf32 : sf < 2 ^ 32) (hSd32 : sd < 2 ^ 32)
    (hBidEq : BitVec.setWidth 64 (BitVec.ofNat 32 bid) = b)
    (hSfEq : BitVec.setWidth 64 (BitVec.ofNat 32 sf) = secSum)
    (hSd2 : (2#64 : BitVec 64).toNat ≤ (BitVec.setWidth 64 (BitVec.ofNat 32 sd)).toNat) :
    bid = b.toNat ∧ sf = secSum.toNat ∧ 2 ≤ sd ∧
    (BitVec.ofNat 64 secsLen - BitVec.setWidth 64 (BitVec.ofNat 32 sf)).toNat = secsLen - sf := by
  have hBidE : bid = b.toNat := (vkab_bv32_zext_eq_bv hBid32 b).mp hBidEq
  have hSfE : sf = secSum.toNat := (vkab_bv32_zext_eq_bv hSf32 secSum).mp hSfEq
  have hSdGe2 : 2 ≤ sd := by
    rw [vkab_bv32_zext64_toNat _ hSd32] at hSd2; change 2 ≤ _ at hSd2; exact hSd2
  have hLe : (BitVec.setWidth 64 (BitVec.ofNat 32 sf)).toNat ≤ (BitVec.ofNat 64 secsLen).toNat := by
    rw [vkab_bv32_zext64_toNat _ hSf32, vkab_bv64_ofNat_toNat hSec64]; omega
  refine ⟨hBidE, hSfE, hSdGe2, ?_⟩
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hLe), vkab_bv64_ofNat_toNat hSec64,
      vkab_bv32_zext64_toNat _ hSf32]

private theorem vkab_pinch_make_ring_wf {cells : List AtotalCadCell3Model}
    {secs secsCur sortedSlice : List AtotalJetSectorModel} {sf sd : Nat}
    (hCPos : 0 < cells.length) (hCMax : cells.length ≤ atotalMaxCells)
    (hSdGe2 : 2 ≤ sd) (hScLen : secsCur.length = secs.length)
    (hSdBd : sf + sd ≤ secs.length) (hSMax : secs.length ≤ atotalMaxSectors)
    (hSortedLen : sortedSlice.length = sd)
    (hSortRes : AtotalStrictlySorted sortedSlice ∧
      sortedSlice.length = ((secs.drop sf).take sd).length ∧
      (∀ s, s ∈ sortedSlice ↔ s ∈ (secs.drop sf).take sd))
    (hSliceVal : ∀ (k : Nat) (hk : k < ((secs.drop sf).take sd).length),
      atotalJetValid (((secs.drop sf).take sd)[k]'hk))
    (hPrevCells : let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
      ∀ (j : Nat) (_ : j < sd) (hIdx : sf + j < secsNext.length),
        let s := secsNext[sf + j]'hIdx
        s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧ s.cellBelow ≠ s.cellAbove ∧
        (cells.getD s.cellBelow default).keep3d ≤ 1 ∧
        (cells.getD s.cellAbove default).keep3d ≤ 1 ∧
        (secsNext[sf + (if j + 1 < sd then j + 1 else 0)]'(by
          have : secsNext.length = secs.length := by
            simp [secsNext, hScLen, hSortedLen]; omega
          split <;> omega)).cellBelow = s.cellAbove) :
    AtotalBranchRingWf cells (secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)) sf sd := by
  have hLenN : (secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)).length = secs.length := by
    rw [List.length_append, List.length_append, List.length_take_of_le (by omega), hSortedLen,
        List.length_drop]; omega
  refine vkab_pinch_ring_wf_of_pass0 hCPos hCMax hSdGe2 (hLenN.symm ▸ hSdBd) (hLenN.symm ▸ hSMax)
    hSortedLen (fun j hj => ?_) hSortRes.1 (fun j hj => ?_) hPrevCells
  · have hTkL : (secsCur.take sf).length = sf := List.length_take_of_le (by omega)
    rw [List.getElem_append_left (by rw [List.length_append, hTkL, hSortedLen]; omega),
        List.getElem_append_right (by omega)]
    simp [hTkL]
  · obtain ⟨i, hi, hEq⟩ := List.mem_iff_getElem.mp ((hSortRes.2.2 _).mp (List.getElem_mem hj))
    rw [← hEq]; exact hSliceVal i hi

private theorem vkab_pinch_unpack_mem {sPtr outPtr twPtr : BitVec 64}
    {secs : List AtotalJetSectorModel} {twCap : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hMem : ((VkabJetSectorArrayAt sPtr secs ⋆
      VkabPinchOutRegion outPtr twPtr twCap secs.length) ⋆ R) m) :
    ∃ mR : Mem 64, R mR ∧ twCap < 2 ^ 64 ∧ secs.length < 2 ^ 64 ∧ twPtr ≠ 0#64 ∧
      loadVal m i64 outPtr = some twPtr ∧
      loadVal m i64 (outPtr + 8#64) = some (BitVec.ofNat 64 twCap) ∧
      loadVal m i64 (outPtr + 24#64) = some (BitVec.ofNat 64 secs.length) ∧
      (VkabJetSectorArrayAt sPtr secs ⋆ VkabU32x8Slots twPtr twCap ⋆
       cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
       VkabWord64Slots (outPtr + 16#64) 1 ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆ Eq mR) m := by
  obtain ⟨mWork, mR, huR, hdjR, hWork, hRm⟩ := sep_iff.mp hMem
  obtain ⟨mSec, mOut, hu0, hdj0, hSecM, htwCap64, hSec64, htwNe, hOutM⟩ := sep_iff.mp hWork
  have hMem0 : (VkabJetSectorArrayAt sPtr secs ⋆ VkabU32x8Slots twPtr twCap ⋆
      cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
      VkabWord64Slots (outPtr + 16#64) 1 ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆ Eq mR) m := by
    have h1 := sep_iff.mpr ⟨mWork, mR, huR, hdjR,
      sep_iff.mpr ⟨mSec, mOut, hu0, hdj0, hSecM, hOutM⟩, rfl⟩; fperm h1
  exact ⟨mR, hRm, htwCap64, hSec64, htwNe, loadVal_cell64 (fperm% hMem0),
    loadVal_cell64 (fperm% hMem0), loadVal_cell64 (fperm% hMem0), hMem0⟩

private theorem vkab_pinch_slice_split {sPtr : BitVec 64}
    {secs secsCur : List AtotalJetSectorModel} {sf sd : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (hLen : secsCur.length = secs.length) (hSdBd : sf + sd ≤ secs.length)
    (hDrop : secsCur.drop sf = secs.drop sf)
    (hm : (VkabJetSectorArrayAt sPtr secsCur ⋆ P) m) :
    (VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * sf)) ((secs.drop sf).take sd) ⋆
     VkabJetSectorArrayAt sPtr (secsCur.take sf) ⋆
     VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * (sf + sd)))
       (secsCur.drop (sf + sd)) ⋆ P) m := by
  have hDecomp : secsCur = secsCur.take sf ++ (secs.drop sf).take sd ++ secsCur.drop (sf + sd) := by
    calc secsCur = secsCur.take sf ++ secsCur.drop sf := (List.take_append_drop sf secsCur).symm
      _ = secsCur.take sf ++ (secs.drop sf).take sd ++ secsCur.drop (sf + sd) := by
        rw [← List.take_append_drop sd (secsCur.drop sf), List.drop_drop, List.append_assoc]
        congr 2; rw [hDrop]
  have hSliceLen : ((secs.drop sf).take sd).length = sd := by simp; omega
  rw [hDecomp, vkab_jetSectorArrayAt_append, vkab_jetSectorArrayAt_append,
      List.length_append, List.length_take_of_le (by omega), hSliceLen] at hm; fperm hm

private theorem vkab_pinch_slice_merge {sPtr : BitVec 64}
    {secs secsCur sortedSlice : List AtotalJetSectorModel} {sf sd : Nat}
    {P : Mem 64 → Prop} {m : Mem 64} (hLen : secsCur.length = secs.length)
    (hSdBd : sf + sd ≤ secs.length) (hSLen : sortedSlice.length = sd)
    (hm : (VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * sf)) sortedSlice ⋆
           VkabJetSectorArrayAt sPtr (secsCur.take sf) ⋆
           VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * (sf + sd)))
             (secsCur.drop (sf + sd)) ⋆ P) m) :
    (VkabJetSectorArrayAt sPtr
      (secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)) ⋆ P) m := by
  rw [vkab_jetSectorArrayAt_append, vkab_jetSectorArrayAt_append,
      List.length_append, List.length_take_of_le (by omega), hSLen]; fperm hm

private theorem vkab_pinch_sort_fail_contra {cells : List AtotalCadCell3Model}
    {brs : List AtotalBranchModel} {secs : List AtotalJetSectorModel} {b sf sd twCap : Nat}
    {rcS : BitVec 64} (hbLt : b < brs.length)
    (hSf : (brs[b]'hbLt).sectorFirst = sf) (hSd : (brs[b]'hbLt).sectorDeg = sd)
    (hSdGe2 : 2 ≤ sd) (hSdBd : sf + sd ≤ secs.length) (hSMax : secs.length ≤ 16384)
    (hNe1S : rcS ≠ 1#64)
    (hIffS : rcS = BitVec.ofNat 64 vkabOk ↔
      2 ≤ ((secs.drop sf).take sd).length ∧
      ((secs.drop sf).take sd).length ≤ atotalMaxSectors ∧
      (∀ (k : Nat) (hk : k < ((secs.drop sf).take sd).length),
        atotalJetValid (((secs.drop sf).take sd)[k]'hk)) ∧
      (atotalSortJetSectors ((secs.drop sf).take sd)).isSome = true) :
    ¬ VkabDecomposePinchesValid cells brs secs twCap := fun hV => by
  have hLen : ((secs.drop sf).take sd).length = sd := by simp; omega
  refine hNe1S (hIffS.mpr ⟨by omega, by unfold atotalMaxSectors; omega, fun k hk => ?_, ?_⟩)
  · have hE : ((secs.drop sf).take sd)[k]'hk = secs[sf + k]'(by omega) := by simp
    rw [hE]; exact hV.2.2.2.2.2.2.2.2.1 (sf + k) (by omega)
  · obtain ⟨secsAll, hAllS, _, _⟩ := hV.2.2.2.2.2.2.2.2.2
    cases hS : atotalSortJetSectors ((secs.drop sf).take sd) with
    | some _ => rfl
    | none =>
      have hNone := atotalSortAllBranchesAux_none_of_elem_none secs brs b hbLt
        (by rw [hSf, hSd]; exact hS)
      rw [hNone] at hAllS; cases hAllS

private theorem vkab_pinch_outer_arith {brs : List AtotalBranchModel}
    {b totTw mCnt secSum : BitVec 64} {sf sd twCap secsLen : Nat} (hbLt : b.toNat < brs.length)
    (hSd : (brs[b.toNat]'hbLt).sectorDeg = sd) (hSd32 : sd < 2 ^ 32)
    (hSfE : sf = secSum.toNat) (hSsPref : secSum.toNat = atotalBranchSecPrefix brs b.toNat)
    (hTwNextLe : totTw.toNat + mCnt.toNat ≤ twCap) (htwCap64 : twCap < 2 ^ 64)
    (hSdBd : sf + sd ≤ secsLen) (hSec64 : secsLen < 2 ^ 64) :
    (totTw + mCnt).toNat = totTw.toNat + mCnt.toNat ∧
    (secSum + BitVec.setWidth 64 (BitVec.ofNat 32 sd)).toNat = sf + sd ∧
    sf + sd = atotalBranchSecPrefix brs (b.toNat + 1) := by
  refine ⟨by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)],
    by rw [BitVec.toNat_add, vkab_bv32_zext64_toNat _ hSd32, ← hSfE,
           Nat.mod_eq_of_lt (by omega)], ?_⟩
  simp only [atotalBranchSecPrefix, List.getElem?_eq_getElem hbLt, hSd, ← hSsPref, ← hSfE]

private theorem vkab_pinch_finish_ok {sPtr outPtr twPtr totTw : BitVec 64}
    {cells : List AtotalCadCell3Model} {brs : List AtotalBranchModel}
    {secs secsCur : List AtotalJetSectorModel} {twCap : Nat}
    {R : Mem 64 → Prop} {mR ml : Mem 64} (hRm : R mR)
    (hValid : VkabDecomposePinchesValid cells brs secs twCap)
    (hSortPrev : atotalSortAllBranchesAux secs brs = some secsCur)
    (hTwLe : totTw.toNat ≤ twCap)
    (hTwLen : totTw.toNat = (vkabDecomposeAllPinches cells brs secsCur).length)
    (hRings : ∀ (j : Nat) (hj : j < brs.length), AtotalPinchTwinsValid
      (vkabDecomposeBranchPinch cells secsCur j (brs[j]'hj).sectorFirst (brs[j]'hj).sectorDeg))
    (hMem : (VkabJetSectorArrayAt sPtr secsCur ⋆
       VkabAtotalPinchTwinArrayAt twPtr (vkabDecomposeAllPinches cells brs secsCur) ⋆
       VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) (twCap - totTw.toNat) ⋆
       cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
       VkabWord64Slots (outPtr + 16#64) 1 ⋆
       cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆ Eq mR) ml) :
    storeOk ml i64 (outPtr + 16#64) ∧
    VkabDecomposePinchesPost 1#64 sPtr outPtr twPtr cells brs secs twCap R
      (storeMem ml i64 (outPtr + 16#64) totTw) := by
  obtain ⟨stTw, hmFin⟩ := vkab_word64Slots_one_store totTw
    (fperm% hMem : (VkabWord64Slots (outPtr + 16#64) 1 ⋆ _) ml)
  have hTotBv := vkab_bv64_eq_ofNat hTwLen
  have hThaw := vkab_thaw_eq hRm (fperm% hmFin :
    ((VkabJetSectorArrayAt sPtr secsCur ⋆
      cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
      cell64 (outPtr + 16#64) totTw ⋆
      cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length) ⋆
      VkabAtotalPinchTwinArrayAt twPtr (vkabDecomposeAllPinches cells brs secsCur) ⋆
      VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) (twCap - totTw.toNat)) ⋆
     Eq mR) _)
  exact ⟨stTw, ⟨fun _ => hValid, fun _ => rfl⟩, fun _ =>
    ⟨secsCur, hSortPrev, by omega, hRings, by rw [← hTotBv, ← hTwLen]; fperm hThaw⟩⟩

/-- 17. `brep_vkab_decompose_branch_pinches`: sort branch rings & emit `2k`-sheet manifold twins. -/
public theorem vkab_decompose_branch_pinches_wp (Γ : Env)
    (hSort : Γ.Has "brep_vkab_sort_jet8_sectors" vkabSortJet8SectorsSpec) :
    ∀ xs m Q X, vkabDecomposeBranchPinchesSpec xs m Q X →
      Func.wp Γ brep_vkab_decompose_branch_pinches.body xs m Q X := by
  dsimp [brep_vkab_decompose_branch_pinches, vkabDecomposeBranchPinchesSpec]
  rintro ⟨cPtr, nCells, bPtr, nBr, sPtr, outPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hCNe, hBNe, hSNe, hONe, cells, brs, secs, twPtr, twCap, R,
      hCLen, hBLen, hMem, hRoR, hQ⟩)
  · rcases hNull with rfl | rfl | rfl | rfl <;>
      (unfold Func.wp brep_vkab_decompose_branch_pinches_body; sym => fsteps_nogrp)
  dsimp only at hCNe hBNe hSNe hONe hCLen hBLen
  have hHold : VkabHold (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 1#64 ∨ rc = 5#64 ∨ rc = 6#64) →
      VkabDecomposePinchesPost rc sPtr outPtr twPtr cells brs secs twCap R m' →
      Q (rc, ()) m') := ⟨hQ⟩; clear hQ
  have hF5 := fun m' hN => hHold.val 5#64 m' (.inr (.inl rfl)) (vkab_pinch_post_fail (by decide) hN)
  have hF6 := fun m' hN => hHold.val 6#64 m' (.inr (.inr rfl)) (vkab_pinch_post_fail (by decide) hN)
  obtain ⟨mR, hRm, htwCap64, hSec64, htwNe, lOutTw, lOutCap, lOutSec, hMem0⟩ :=
    vkab_pinch_unpack_mem hMem
  obtain ⟨hCellsRo, hBrsRo⟩ := hRoR mR hRm; clear hMem hRoR
  let RestOut := cell64 outPtr twPtr ⋆ cell64 (outPtr + 8#64) (BitVec.ofNat 64 twCap) ⋆
    VkabWord64Slots (outPtr + 16#64) 1 ⋆ cell64 (outPtr + 24#64) (BitVec.ofNat 64 secs.length)
  unfold Func.wp brep_vkab_decompose_branch_pinches_body
  have hHC := vkab_pinch_hdr_contra (twCap := twCap) hCLen hBLen hSec64
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; fguard => _ _; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutTw; fsteps_straight; fguard => _ _
  fsteps_straight; apply vkab_wp_load64 lOutSec
  fsteps_straight; fguard => h0 hCNz; · exact hF6 m (hHC.1 h0)
  fsteps_straight; fguard => h0 hCMax; · exact hF6 m (hHC.2.1 h0)
  fsteps_straight; fguard => h0 hBNz; · exact hF6 m (hHC.2.2.1 h0)
  fsteps_straight; fguard => h0 hBMax; · exact hF6 m (hHC.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hSMin; · exact hF6 m (hHC.2.2.2.2.1 h0)
  fsteps_straight; fguard => h0 hSMax; · exact hF6 m (hHC.2.2.2.2.2 h0)
  clear hHC; rw [vkab_bv64_ofNat_toNat hSec64] at hSMin hSMax
  change 2 ≤ secs.length at hSMin; change secs.length ≤ 16384 at hSMax
  change nCells.toNat ≤ 16384 at hCMax; change nBr.toNat ≤ 4096 at hBMax
  rw [← hCLen] at hCMax; rw [← hBLen] at hBMax
  have hCPos : 0 < cells.length := Classical.byContradiction fun h =>
    hCNz (BitVec.eq_of_toNat_eq (by change nCells.toNat = 0; omega))
  have hBPos : 0 < brs.length := Classical.byContradiction fun h =>
    hBNz (BitVec.eq_of_toNat_eq (by change nBr.toNat = 0; omega))
  fsteps_straight; apply vkab_wp_load64 lOutTw; fsteps_straight
  apply vkab_wp_load64 lOutCap; fsteps_straight
  floop_inv
    (inv := fun (totTw, secSum, b, ()) ml =>
      b.toNat ≤ brs.length ∧ secSum.toNat ≤ secs.length ∧ totTw.toNat ≤ twCap ∧
      secSum.toNat = atotalBranchSecPrefix brs b.toNat ∧
      (∀ (j : Nat) (_ : j < b.toNat) (hjL : j < brs.length),
        let br := brs[j]'hjL
        br.branchId = j ∧ br.sectorFirst = atotalBranchSecPrefix brs j ∧
        2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ secs.length) ∧
      (∀ (k : Nat) (_ : k < secSum.toNat) (hkL : k < secs.length), atotalJetValid (secs[k]'hkL)) ∧
      ∃ secsCur : List AtotalJetSectorModel,
        secsCur.length = secs.length ∧
        atotalSortAllBranchesAux secs (brs.take b.toNat) = some (secsCur.take secSum.toNat) ∧
        secsCur.drop secSum.toNat = secs.drop secSum.toNat ∧
        (∀ (j : Nat) (_ : j < b.toNat) (hjL : j < brs.length),
          let br := brs[j]'hjL
          AtotalBranchRingWf cells secsCur br.sectorFirst br.sectorDeg ∧
          AtotalPinchTwinsValid
            (vkabDecomposeBranchPinch cells secsCur j br.sectorFirst br.sectorDeg)) ∧
        totTw.toNat = (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur).length ∧
        (VkabJetSectorArrayAt sPtr secsCur ⋆
         VkabAtotalPinchTwinArrayAt twPtr
           (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
         VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) (twCap - totTw.toNat) ⋆
         RestOut ⋆ Eq mR) ml)
    (μ := fun (_, _, b, ()) => brs.length - b.toNat)
  · fjump
    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, rfl, fun _ hj _ => by simp at hj,
      fun _ hk _ => by simp at hk, secs, rfl, by simp [atotalSortAllBranchesAux], rfl,
      fun _ hj _ => by simp at hj, by simp [vkabDecomposeAllPinches], ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, vkabDecomposeAllPinches,
      List.length_nil, List.range_zero, List.flatMap_nil, VkabAtotalPinchTwinArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]; fperm hMem0
  · rename_i ml ihB hbLe hSsLe hTwLe hSsPref hPrevBr hPrevVal secsCur hScLen hSortPrev hDropEq
      hPrevRings hTwLen hMemB
    fsteps_straight; fguard => hb hbF
    · rw [← hBLen] at hb; have hbLt : b.toNat < brs.length := hb
      have hb1 : (b + 1#64).toNat = b.toNat + 1 := vkab_bv64_add1_toNat (by omega)
      let sf := (brs[b.toNat]'hbLt).sectorFirst; let sd := (brs[b.toNat]'hbLt).sectorDeg
      rcases hBrsRo b.toNat hbLt with ⟨hBid32, hSf32, hSd32, lBid, lSf, lSd⟩
      rw [← vkab_bv64_mul_off bPtr b 32] at lBid lSf lSd
      fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lSf)
      fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lSd)
      fsteps_straight; apply vkab_wp_load32 (vkab_load32_of_eq (fperm% hMemB) lBid)
      fsteps_straight; fguard => h0 hBidEq
      · exact hF6 ml fun hV =>
          h0 ((vkab_bv32_zext_eq_bv hBid32 b).mpr (hV.2.2.2.2.2.2.2.1 b.toNat hbLt).1)
      fsteps_straight; fguard => h0 hSfEq
      · exact hF6 ml fun hV => h0 ((vkab_bv32_zext_eq_bv hSf32 secSum).mpr
          ((hV.2.2.2.2.2.2.2.1 b.toNat hbLt).2.1.trans hSsPref.symm))
      fsteps_straight; fguard => h0 hSd2
      · exact hF6 ml fun hV => by
          rw [vkab_bv32_zext64_toNat _ hSd32] at h0; change _ < 2 at h0
          have := (hV.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1; omega
      obtain ⟨hBidE, hSfE, hSdGe2, hSubS⟩ :=
        vkab_pinch_branch_hdr_norm hSec64 hSsLe hBid32 hSf32 hSd32 hBidEq hSfEq hSd2
      fsteps_straight; fguard => h0 hSdMax
      · exact hF6 ml fun hV => by
          have := (hV.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2
          rw [vkab_bv32_zext64_toNat _ hSd32, hSubS] at h0; omega
      have hSdBd : sf + sd ≤ secs.length := by
        rw [vkab_bv32_zext64_toNat _ hSd32, hSubS] at hSdMax; omega
      let slice := (secs.drop sf).take sd
      have hSliceLen : slice.length = sd := by simp [slice]; omega
      have hMemSp := vkab_pinch_slice_split hScLen hSdBd
        (by dsimp only [sf]; rw [hSfE]; exact hDropEq) (fperm% hMemB)
      have hSecOff : sPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sf) * 128 =
          sPtr + BitVec.ofNat 64 (128 * sf) := vkab_bv64_mul_zext32 sPtr sf hSf32 128
      let PBranch := VkabAtotalPinchTwinArrayAt twPtr
          (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
        VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) (twCap - totTw.toNat) ⋆
        RestOut ⋆ Eq mR
      fsteps_straight; apply wp_call_of_spec; apply hSort
      dsimp only [vals, Arg.val, vkabSortJet8SectorsSpec]; right
      have hHeadNe : sPtr + BitVec.setWidth 64 (BitVec.ofNat 32 sf) * 128 ≠ 0#64 := by
        rw [hSecOff]; exact vkab_jetSectorArrayAt_head_ne (by omega)
          (fperm% hMemSp : (VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * sf)) slice ⋆ _) ml)
      refine ⟨hHeadNe, slice, VkabJetSectorArrayAt sPtr (secsCur.take sf) ⋆
        VkabJetSectorArrayAt (sPtr + BitVec.ofNat 64 (128 * (sf + sd))) (secsCur.drop (sf + sd)) ⋆
        PBranch,
        by rw [vkab_bv32_zext64_toNat _ hSd32]; exact hSliceLen, by rw [hSecOff]; fperm hMemSp, ?_⟩
      intro rcS mS _ hIffS hOkS _
      fsteps_straight; fguard => hNe1S hEq1S
      · exact hF6 mS (vkab_pinch_sort_fail_contra hbLt rfl rfl hSdGe2 hSdBd hSMax hNe1S hIffS)
      obtain ⟨sortedSlice, hSortEq, hMemS⟩ := hOkS hEq1S
      have hSliceVal := (hIffS.mp hEq1S).2.2.1
      have hSortRes := atotal_sort_jet_sectors_sorted_perm hSliceVal hSortEq
      have hSortedLen : sortedSlice.length = sd := hSortRes.2.1.trans hSliceLen
      let secsNext := secsCur.take sf ++ sortedSlice ++ secsCur.drop (sf + sd)
      have hSortStep := vkab_sort_all_step hbLt rfl rfl hScLen hSdBd
        (by rw [← hSfE] at hSortPrev; exact hSortPrev) hSortEq hSortedLen
      have hNextLen : secsNext.length = secs.length := hSortStep.1
      have hMemSNext := vkab_pinch_slice_merge (P := PBranch) (m := mS) hScLen hSdBd hSortedLen
        (by rw [hSecOff] at hMemS; fperm hMemS)
      fsteps_straight
      floop_inv
        (inv := fun (mCnt, firstKb, k, ()) m1 =>
          mS = m1 ∧ k.toNat ≤ sd ∧
          mCnt.toNat = (atotalBranchSurviving cells secsNext sf k.toNat).length ∧
          mCnt.toNat ≤ k.toNat ∧ firstKb.toNat ≤ 1 ∧
          firstKb.toNat = (match (atotalBranchSurviving cells secsNext sf k.toNat)[0]? with
            | some (_, _, kb, _) => kb | none => 0) ∧
          ∀ (j : Nat) (_ : j < k.toNat) (hIdx : sf + j < secsNext.length),
            let s := secsNext[sf + j]'hIdx
            s.cellBelow < cells.length ∧ s.cellAbove < cells.length ∧ s.cellBelow ≠ s.cellAbove ∧
            (cells.getD s.cellBelow default).keep3d ≤ 1 ∧
            (cells.getD s.cellAbove default).keep3d ≤ 1 ∧
            (secsNext[sf + (if j + 1 < sd then j + 1 else 0)]'(by split <;> omega)).cellBelow =
              s.cellAbove)
        (μ := fun (_, _, k, ()) => sd - k.toNat)
      · fjump; exact ⟨rfl, Nat.zero_le _, by simp [atotalBranchSurviving], Nat.le_refl 0,
          by decide, rfl, fun _ hj _ => by simp at hj⟩
      · rename_i ihK1 hkLe hmCntEq hmLeK hFk1 hFkEq hPrevCells
        fsteps_straight; fguard => hk hkF
        · rw [vkab_bv32_zext64_toNat _ hSd32] at hk
          have hkLt : k.toNat < sd := hk
          have hk1 : (k + 1#64).toNat = k.toNat + 1 := vkab_bv64_add1_toNat (by omega)
          have hIdxLt : sf + k.toNat < secsNext.length := by omega
          let sk := secsNext[sf + k.toNat]'hIdxLt
          obtain ⟨hCb32, hCa32, lCb, lCa, _⟩ :=
            vkab_pinch_sec_ro hSf32 hIdxLt (by omega) (fperm% hMemSNext)
          have hRC := vkab_pinch_ring_elem_contra (cells := cells) (twCap := twCap) hbLt rfl rfl
            hCLen.symm hNextLen hSdBd hSortStep.2.2.2.2 hkLt hCb32 hCa32
          fsteps_straight; apply vkab_wp_load32 lCb; fsteps_straight; apply vkab_wp_load32 lCa
          fsteps_straight; fguard => h0 hCbLt; · exact hF6 mS (hRC.1 h0)
          fsteps_straight; fguard => h0 hCaLt; · exact hF6 mS (hRC.2.1 h0)
          fsteps_straight; fguard => h0 hCbNeCa; · exact hF6 mS (hRC.2.2.1 h0)
          rw [vkab_bv32_zext64_toNat _ hCb32, ← hCLen] at hCbLt
          rw [vkab_bv32_zext64_toNat _ hCa32, ← hCLen] at hCaLt
          have hCbNe : sk.cellBelow ≠ sk.cellAbove :=
            fun h => hCbNeCa ((vkab_bv32_zext_eq_zext hCb32 hCa32).mpr h)
          apply wp_join_group (ts := [i64]) (P := fun (nxtK, ()) mN =>
              mS = mN ∧ nxtK.toNat = (if k.toNat + 1 < sd then k.toNat + 1 else 0))
          · rintro _Jn ⟨nxtK, ⟨⟩⟩ _ ⟨rfl, hNxtEq⟩
            have hNxtLt : nxtK.toNat < sd := by rw [hNxtEq]; split <;> omega
            obtain ⟨hNxtCb32, _, lNxtCb, _, _⟩ := vkab_pinch_sec_ro hSf32 (k := nxtK)
              (by change _ < secsNext.length; rw [hNextLen]; omega) (by omega) (fperm% hMemSNext)
            fsteps_straight; apply vkab_wp_load32 lNxtCb; fsteps_straight; fguard => h0 hNxtCbEq
            · exact hF6 mS (hRC.2.2.2.1 nxtK hNxtLt hNxtEq hNxtCb32 h0)
            have hNxtEqA : (secsNext[sf + (if k.toNat + 1 < sd then k.toNat + 1 else 0)]'(by
                rw [hNextLen]; split <;> omega)).cellBelow = sk.cellAbove := by
              have h := (vkab_bv32_zext_eq_zext hNxtCb32 hCa32).mp hNxtCbEq
              simp only [hNxtEq] at h; exact h
            obtain ⟨hKb32, hKa32, lKb, lKa, _⟩ :=
              vkab_pinch_keep_ro hIdxLt hCbLt hCaLt hCb32 hCa32 hCellsRo (fperm% hMemSNext)
            fsteps_straight; apply vkab_wp_load32 lKb; fsteps_straight; apply vkab_wp_load32 lKa
            fsteps_straight; fguard => h0 hKb1; · exact hF6 mS (hRC.2.2.2.2.1 hCbLt hKb32 h0)
            fsteps_straight; fguard => h0 hKa1; · exact hF6 mS (hRC.2.2.2.2.2 hCaLt hKa32 h0)
            rw [vkab_bv32_zext64_toNat _ hKb32] at hKb1; rw [vkab_bv32_zext64_toNat _ hKa32] at hKa1
            obtain ⟨hGetKb, hGetKa, hSurvNe, hSurvEq⟩ :=
              vkab_pinch_surv_step_eq hIdxLt hCbLt hCaLt
            apply wp_join_group (ts := [i64, i64])
              (P := fun (m', fk', ()) mJ => mS = mJ ∧
                m'.toNat = (atotalBranchSurviving cells secsNext sf (k.toNat + 1)).length ∧
                m'.toNat ≤ k.toNat + 1 ∧ fk'.toNat ≤ 1 ∧
                fk'.toNat = (match (atotalBranchSurviving cells secsNext sf (k.toNat + 1))[0]? with
                  | some (_, _, kb, _) => kb | none => 0))
            · rintro _Jm ⟨m', fk', ⟨⟩⟩ _ ⟨rfl, hm'Eq, hm'Le, hfk'Le, hfk'Eq⟩
              have hCellKOk : sk.cellBelow < cells.length ∧ sk.cellAbove < cells.length ∧
                  sk.cellBelow ≠ sk.cellAbove ∧ (cells.getD sk.cellBelow default).keep3d ≤ 1 ∧
                  (cells.getD sk.cellAbove default).keep3d ≤ 1 ∧
                  (secsNext[sf + (if k.toNat + 1 < sd then k.toNat + 1 else 0)]'(by
                    rw [hNextLen]; split <;> omega)).cellBelow = sk.cellAbove :=
                ⟨hCbLt, hCaLt, hCbNe, by rw [hGetKb]; exact hKb1, by rw [hGetKa]; exact hKa1,
                 hNxtEqA⟩
              fsteps_straight; fjump
              · rw [show (k + 1).toNat = k.toNat + 1 from hk1]; omega
              · rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                refine ⟨rfl, by omega, hm'Eq, hm'Le, hfk'Le, hfk'Eq, fun j hj hIdxJ => by
                  by_cases hjk : j = k.toNat
                  · subst hjk; exact hCellKOk
                  · exact hPrevCells j (by omega) hIdxJ⟩
            · intro _Jm _hJm; fsteps_straight; fguard => hDiff hSame
              · have hNeK : (cells[sk.cellBelow]'hCbLt).keep3d ≠
                    (cells[sk.cellAbove]'hCaLt).keep3d :=
                  fun h => hDiff ((vkab_bv32_zext_eq_zext hKb32 hKa32).mpr h)
                have hm1 := vkab_bv64_add1_toNat (x := mCnt) (by omega)
                have hSurvL := hSurvNe hNeK
                have hS1 : (atotalBranchSurviving cells secsNext sf (k.toNat + 1)).length =
                    (atotalBranchSurviving cells secsNext sf k.toNat).length + 1 := by
                  rw [hSurvL, List.length_append, List.length_singleton]
                fsteps_straight; fguard => hM0 hMne0
                · have hNil : atotalBranchSurviving cells secsNext sf k.toNat = [] :=
                    List.eq_nil_of_length_eq_zero (by
                      have := congrArg BitVec.toNat hM0; change mCnt.toNat = 0 at this; omega)
                  fsteps_straight; fjump
                  refine ⟨rfl, by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1, hS1,
                    hmCntEq], by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1]; omega,
                    by rw [vkab_bv32_zext64_toNat _ hKb32]; exact hKb1, ?_⟩
                  rw [hSurvL, hNil, List.nil_append, vkab_bv32_zext64_toNat _ hKb32]; rfl
                · have hPosM : 0 < (atotalBranchSurviving cells secsNext sf k.toNat).length :=
                    Classical.byContradiction fun h =>
                      hMne0 (BitVec.eq_of_toNat_eq (by change mCnt.toNat = 0; omega))
                  fsteps_straight; fjump
                  refine ⟨rfl, by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1, hS1,
                    hmCntEq], by rw [show (mCnt + 1).toNat = mCnt.toNat + 1 from hm1]; omega, hFk1,
                    by rw [hSurvL, List.getElem?_append_left hPosM]; exact hFkEq⟩
              · have hSurvSame := hSurvEq ((vkab_bv32_zext_eq_zext hKb32 hKa32).mp hSame)
                fsteps_straight; fjump
                exact ⟨rfl, by rw [hSurvSame]; exact hmCntEq, by omega, hFk1,
                  by rw [hSurvSame]; exact hFkEq⟩
          · intro _Jn _hJn; fsteps_straight; fguard => hK1Lt hK1Ge
            · rw [hk1, vkab_bv32_zext64_toNat _ hSd32] at hK1Lt; fsteps_straight; fjump
              exact ⟨rfl, by rw [show (k + 1).toNat = k.toNat + 1 from hk1]
                             dsimp only [sd]; simp only [hK1Lt, ↓reduceIte]⟩
            · rw [hk1, vkab_bv32_zext64_toNat _ hSd32] at hK1Ge; fsteps_straight; fjump
              exact ⟨rfl, by rw [show (0 : BitVec 64).toNat = 0 from rfl]
                             simp only [show ¬ k.toNat + 1 < sd by omega, ↓reduceIte]⟩
        · rw [vkab_bv32_zext64_toNat _ hSd32] at hkF
          have hkEq : k.toNat = sd := Nat.le_antisymm hkLe hkF
          rw [hkEq] at hmCntEq hmLeK hFkEq hPrevCells
          have hRingWf : AtotalBranchRingWf cells secsNext sf sd :=
            vkab_pinch_make_ring_wf hCPos hCMax hSdGe2 hScLen hSdBd hSMax hSortedLen
              ⟨hSortRes.2.2, hSortRes.2.1, fun s => hSortRes.1.mem_iff.symm⟩ hSliceVal hPrevCells
          have hEvenM : mCnt.toNat % 2 = 0 := by
            rw [hmCntEq]; exact (atotal_branch_even_parity hRingWf).1
          fsteps_straight; fguard => hOdd _
          · exfalso; apply hOdd; apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.and_one_is_mod]
            exact hEvenM
          have hSubC : (BitVec.ofNat 64 twCap - totTw).toNat = twCap - totTw.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                  (by rw [vkab_bv64_ofNat_toNat htwCap64]; omega)),
                vkab_bv64_ofNat_toNat htwCap64]
          fsteps_straight; fguard => hCapFail hCapOk
          · rw [hSubC] at hCapFail
            exact hF5 mS (vkab_pinch_cap_contra hbLt rfl rfl (hSfE.trans hSsPref)
              (fun j hj hjL => (hPrevBr j hj hjL).2.1) hNextLen hSdBd hSortStep.2.1
              hSortStep.2.2.2.2 hTwLen hmCntEq (by omega))
          have hTwNextLe : totTw.toNat + mCnt.toNat ≤ twCap := by rw [hSubC] at hCapOk; omega
          fsteps_straight
          floop_inv
            (inv := fun (k2, p, ()) m2 =>
              k2.toNat ≤ sd ∧ p.toNat = (atotalBranchSurviving cells secsNext sf k2.toNat).length ∧
              p.toNat ≤ mCnt.toNat ∧
              (VkabJetSectorArrayAt sPtr secsNext ⋆
               VkabAtotalPinchTwinArrayAt twPtr
                 (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
               VkabPinchPass1Array (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b.toNat
                 (atotalBranchSurviving cells secsNext sf k2.toNat) 0 ⋆
               VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p.toNat)))
                 (twCap - (totTw.toNat + p.toNat)) ⋆
               RestOut ⋆ Eq mR) m2)
            (μ := fun (k2, _, ()) => sd - k2.toNat)
          · fjump; refine ⟨Nat.zero_le _, by simp [atotalBranchSurviving], Nat.zero_le _, ?_⟩
            simp only [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero,
              atotalBranchSurviving, VkabPinchPass1Array]; fperm hMemSNext
          · rename_i m2 ihK2 hk2Le hpEq hpLeM hMem2
            fsteps_straight; fguard => hk2 hk2F
            · rw [vkab_bv32_zext64_toNat _ hSd32] at hk2
              have hk2Lt : k2.toNat < sd := hk2
              have hk21 := vkab_bv64_add1_toNat (x := k2) (by omega)
              have hIdx2Lt : sf + k2.toNat < secsNext.length := by omega
              let s2 := secsNext[sf + k2.toNat]'hIdx2Lt
              obtain ⟨hCb2Lt, hCa2Lt, _⟩ := hPrevCells k2.toNat hk2Lt hIdx2Lt
              obtain ⟨hCb232, hCa232, lCb2, lCa2, _⟩ :=
                vkab_pinch_sec_ro hSf32 hIdx2Lt (by omega) (fperm% hMem2)
              obtain ⟨hKb232, hKa232, lKb2, lKa2, hSurv2⟩ :=
                vkab_pinch_keep_ro hIdx2Lt hCb2Lt hCa2Lt hCb232 hCa232 hCellsRo (fperm% hMem2)
              fsteps_straight; apply vkab_wp_load32 lCb2; fsteps_straight; apply vkab_wp_load32 lKb2
              fsteps_straight; apply vkab_wp_load32 lCa2; fsteps_straight; apply vkab_wp_load32 lKa2
              apply wp_join_group (ts := [i64])
                (P := fun (p', ()) mJ =>
                  p'.toNat = (atotalBranchSurviving cells secsNext sf (k2.toNat + 1)).length ∧
                  p'.toNat ≤ mCnt.toNat ∧
                  (VkabJetSectorArrayAt sPtr secsNext ⋆
                   VkabAtotalPinchTwinArrayAt twPtr
                     (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
                   VkabPinchPass1Array (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b.toNat
                     (atotalBranchSurviving cells secsNext sf (k2.toNat + 1)) 0 ⋆
                   VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + p'.toNat)))
                     (twCap - (totTw.toNat + p'.toNat)) ⋆ RestOut ⋆ Eq mR) mJ)
              · rintro _Jp ⟨p', ⟨⟩⟩ mJ ⟨hp'Eq, hp'Le, hMJ⟩; fsteps_straight; fjump
                · rw [show (k2 + 1).toNat = k2.toNat + 1 from hk21]; omega
                · rw [show (k2 + 1).toNat = k2.toNat + 1 from hk21]
                  exact ⟨by omega, hp'Eq, hp'Le, hMJ⟩
              · intro _Jp _hJp
                obtain ⟨hGetKb2, hGetKa2, _, hSurvEq2⟩ :=
                  vkab_pinch_surv_step_eq hIdx2Lt hCb2Lt hCa2Lt
                fsteps_straight; fguard => hD2 hS2
                · have hNe2 : (cells[s2.cellBelow]'hCb2Lt).keep3d ≠
                      (cells[s2.cellAbove]'hCa2Lt).keep3d :=
                    fun h => hD2 ((vkab_bv32_zext_eq_zext hKb232 hKa232).mpr h)
                  have hSurv2a : (atotalBranchSurviving cells secsNext sf (k2.toNat + 1)).length =
                      (atotalBranchSurviving cells secsNext sf k2.toNat).length + 1 := by
                    rw [hSurv2]; split; rfl; rename_i hF; exact absurd hNe2 hF
                  have hMono := vkab_surv_mono cells secsNext sf (by omega : k2.toNat + 1 ≤ sd)
                  have hp1 := vkab_bv64_add1_toNat (x := p) (by omega)
                  obtain ⟨st0, st1, st2, st3, st7, lFace, hTw5⟩ := vkab_pinch_pass1_store5
                    (by omega) (by omega) hSf32 hIdx2Lt (by omega) (by omega) htwCap64 hpEq
                    (by rw [hGetKb2, hGetKa2]; exact hNe2) (fperm% hMem2)
                  fsteps_straight; apply vkab_wp_store32 st0; fsteps_straight
                  apply vkab_wp_store32 st1; fsteps_straight; apply vkab_wp_store32 st2
                  fsteps_straight; apply vkab_wp_load32 lFace
                  fsteps_straight; apply vkab_wp_store32 st3
                  apply wp_join_group (ts := [i32]) (P := fun (oriV, ()) mO =>
                    oriV = (if (cells.getD s2.cellBelow default).keep3d = 1 then
                      1#32 else 0#32 - 1#32) ∧
                    mO = storeMem (storeMem (storeMem (storeMem m2 i32 (twPtr + (totTw + p) * 32#64)
                      (BitVec.truncate 32 b)) i32 (twPtr + (totTw + p) * 32#64 + 4#64)
                      (BitVec.truncate 32 p)) i32 (twPtr + (totTw + p) * 32#64 + 8#64)
                      (BitVec.truncate 32 (BitVec.setWidth 64 (BitVec.ofNat 32 sf) + k2)))
                      i32 (twPtr + (totTw + p) * 32#64 + 12#64) (BitVec.ofNat 32 s2.faceId))
                  · rintro _Jo ⟨oriV, ⟨⟩⟩ _ ⟨rfl, rfl⟩
                    fsteps_straight; apply vkab_wp_store32 st7; fsteps_straight; fjump
                    rw [show (p + 1).toNat = p.toNat + 1 from hp1]
                    exact ⟨by rw [hSurv2a, hpEq], by omega, by fperm hTw5⟩
                  · intro _Jo _hJo; fsteps_straight; fguard => hKbEq1 hKbNe1
                    · have h1 : (cells.getD s2.cellBelow default).keep3d = 1 := by
                        rw [hGetKb2]; have := congrArg BitVec.toNat hKbEq1
                        rwa [vkab_bv32_zext64_toNat _ hKb232] at this
                      fsteps_straight; fjump; exact ⟨by simp only [h1, ↓reduceIte]; rfl, rfl⟩
                    · have h0 : (cells.getD s2.cellBelow default).keep3d ≠ 1 :=
                        fun h => hKbNe1 (by rw [← hGetKb2, h]; rfl)
                      fsteps_straight; fjump; exact ⟨by simp only [h0, ↓reduceIte]; rfl, rfl⟩
                · have hSurvSame := hSurvEq2 ((vkab_bv32_zext_eq_zext hKb232 hKa232).mp hS2)
                  fsteps_straight; fjump
                  exact ⟨by rw [hSurvSame]; exact hpEq, hpLeM, by rw [hSurvSame]; exact hMem2⟩
            · rw [vkab_bv32_zext64_toNat _ hSd32] at hk2F
              have hk2Eq : k2.toNat = sd := Nat.le_antisymm hk2Le hk2F
              rw [hk2Eq] at hpEq hMem2; rw [← hmCntEq] at hpEq
              let surv := atotalBranchSurviving cells secsNext sf sd
              fsteps_straight
              floop_inv (inv := fun (p3, ()) m3 => p3.toNat ≤ mCnt.toNat ∧
                  (VkabJetSectorArrayAt sPtr secsNext ⋆
                   VkabAtotalPinchTwinArrayAt twPtr
                     (vkabDecomposeAllPinches cells (brs.take b.toNat) secsCur) ⋆
                   VkabPinchPass2Buf (twPtr + BitVec.ofNat 64 (32 * totTw.toNat)) b.toNat
                     firstKb.toNat p3.toNat surv ⋆
                   VkabU32x8Slots (twPtr + BitVec.ofNat 64 (32 * (totTw.toNat + mCnt.toNat)))
                     (twCap - (totTw.toNat + mCnt.toNat)) ⋆ RestOut ⋆ Eq mR) m3)
                (μ := fun (p3, ()) => mCnt.toNat - p3.toNat)
              · fjump; refine ⟨Nat.zero_le _, ?_⟩
                simp only [show (0 : BitVec 64).toNat = 0 from rfl, VkabPinchPass2Buf,
                  List.take_zero, List.drop_zero, VkabAtotalPinchTwinArrayAt, Nat.mul_zero,
                  BitVec.add_zero, hpEq] at hMem2 ⊢; fperm hMem2
              · rename_i m3 ihP3 hp3Le hMem3
                fsteps_straight; fguard => hp3 hp3F
                · have hp3Lt : p3.toNat < mCnt.toNat := hp3
                  have hp31 : (p3 + 1#64).toNat = p3.toNat + 1 := vkab_bv64_add1_toNat (by omega)
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (part, spair, ()) mP => m3 = mP ∧ part.toNat < mCnt.toNat ∧
                      part.toNat = atotalPairSlot mCnt.toNat firstKb.toNat p3.toNat ∧
                      spair.toNat = atotalShellPairIdx mCnt.toNat firstKb.toNat p3.toNat ∧
                      spair.toNat < 2 ^ 32)
                  · rintro _Jpt ⟨part, spair, ⟨⟩⟩ _ ⟨rfl, hPartLt, hPartEq, hSpEq, hSp32⟩
                    obtain ⟨st4, lSec, st5, st6, hM3'⟩ := vkab_pinch_pass2_step
                      (hmCntEq ▸ hp3Lt) (hmCntEq ▸ hPartLt) (hmCntEq ▸ hPartEq) (hmCntEq ▸ hSpEq)
                      hSp32 (by omega) (by omega) (by omega) (fperm% hMem3)
                    fsteps_straight; apply vkab_wp_store32 st4; fsteps_straight
                    apply vkab_wp_load32 lSec; fsteps_straight; apply vkab_wp_store32 st5
                    fsteps_straight; apply vkab_wp_store32 st6; fsteps_straight; fjump
                    · rw [show (p3 + 1).toNat = p3.toNat + 1 from hp31]; omega
                    · rw [show (p3 + 1).toNat = p3.toNat + 1 from hp31]
                      exact ⟨by omega, by fperm hM3'⟩
                  · intro _Jpt _hJpt
                    have hPr := vkab_pinch_pair_branch_ok hEvenM hp3Lt hFk1 (by omega)
                    fsteps_straight; fguard => hFk0 hFkNe0
                    · fsteps_straight; fguard => hEvP hOdP
                      · fsteps_straight; fjump; exact ⟨rfl, hPr.1 hFk0 hEvP⟩
                      · fsteps_straight; fjump; exact ⟨rfl, hPr.2.1 hFk0 hOdP⟩
                    · fsteps_straight; fguard => hP0 hPNe0
                      · fsteps_straight; fjump; exact ⟨rfl, hPr.2.2.1 hFkNe0 hP0⟩
                      · fsteps_straight; fguard => hP1EqM hP1NeM
                        · fsteps_straight; fjump; exact ⟨rfl, hPr.2.2.2.1 hFkNe0 hPNe0 hP1EqM⟩
                        · fsteps_straight; fguard => hOdP hEvP
                          · fsteps_straight; fjump
                            exact ⟨rfl, hPr.2.2.2.2.1 hFkNe0 hPNe0 hP1NeM hOdP⟩
                          · fsteps_straight; fjump
                            exact ⟨rfl, hPr.2.2.2.2.2 hFkNe0 hPNe0 hP1NeM hEvP⟩
                · have hp3Eq : p3.toNat = mCnt.toNat := by omega
                  rw [hp3Eq] at hMem3
                  obtain ⟨hValNext, hDropNext, hRingsNext, hTwNextEq, hMemNext⟩ :=
                    vkab_pinch_branch_outer_step (sPtr := sPtr) (twPtr := twPtr) (twCap := twCap)
                      (m3 := m3) (P := RestOut ⋆ Eq mR) hbLt rfl rfl hScLen hSdBd hSortedLen
                      (hSfE.trans hSsPref) (fun j hj hjL => (hPrevBr j hj hjL).2.1)
                      (by rw [← hSfE] at hDropEq; exact hDropEq)
                      (by rw [← hSfE] at hPrevVal; exact hPrevVal) hSliceVal hPrevRings
                      hTwLen hmCntEq hFkEq hRingWf hSortStep (by dsimp only; fperm hMem3)
                  obtain ⟨hTotAdd, hSecAdd, hPrefNext⟩ := vkab_pinch_outer_arith hbLt rfl hSd32
                    hSfE hSsPref hTwNextLe htwCap64 hSdBd hSec64
                  fsteps_straight; fjump
                  · rw [show (b + 1).toNat = b.toNat + 1 from hb1]; omega
                  · rw [show (b + 1).toNat = b.toNat + 1 from hb1, hTotAdd, hSecAdd]
                    exact ⟨by omega, hSdBd, hTwNextLe, hPrefNext, fun j hj hjL => by
                      by_cases hjb : j = b.toNat
                      · subst hjb; exact ⟨hBidE, hSfE.trans hSsPref, hSdGe2, hSdBd⟩
                      · exact hPrevBr j (by omega) hjL, hValNext, secsNext, hSortStep.1,
                      hSortStep.2.2.2.2, hDropNext, hRingsNext, hTwNextEq, by fperm hMemNext⟩
    · rw [← hBLen] at hbF; have hbEq : b.toNat = brs.length := by omega
      fsteps_straight; fguard => h0 hSsEq
      · exact hF6 ml fun hV => h0 (by
          rw [hbEq] at hSsPref; exact vkab_bv64_eq_ofNat (hSsPref.trans hV.2.2.2.2.2.2.1))
      have hSsEnd : secSum.toNat = secs.length := by
        have := congrArg BitVec.toNat hSsEq; rwa [vkab_bv64_ofNat_toNat hSec64] at this
      rw [hbEq] at hSsPref
      rw [hbEq, List.take_of_length_le (Nat.le_refl _)] at hSortPrev hTwLen hMemB
      rw [hSsEnd, List.take_of_length_le (by omega)] at hSortPrev
      obtain ⟨stTw, hPostOk⟩ := vkab_pinch_finish_ok hRm
        ⟨hCPos, hCMax, hBPos, hBMax, hSMin, hSMax, hSsPref.symm.trans hSsEnd,
         fun j hj => hPrevBr j (by omega) hj, fun k hk => hPrevVal k (by omega) hk,
         secsCur, hSortPrev, fun j hj => (hPrevRings j (by omega) hj).1, by omega⟩
        hSortPrev hTwLe hTwLen (fun j hj => (hPrevRings j (by omega) hj).2) (fperm% hMemB)
      fsteps_straight; apply vkab_wp_store64 stTw; fsteps_straight
      exact hHold.val 1#64 _ (Or.inl rfl) hPostOk

#assert_std3 vkab_decompose_branch_pinches_wp

end LeanQbe.T.Examples.BRep.Proofs
