/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreMath
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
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
# FrameCalc V2.10 Stage-2 Base Complex WP Proof (`10`, 100% Tier-1)
  (`BRep/Proofs/VKernelCad3DBaseWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`, all decls `<= 400` lines, `<= 100` cols):
10. `vkCad3d_build_base_2d_wp`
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
open LeanQbe.T.Examples.BRep.Src.VKernelCad3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable `BaseCell2D` & `BaseSample2D` Write Helpers -/

private theorem b2_arr32_six_eq (p : BitVec 64) (w0 w1 w2 w3 w4 w5 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3, w4, w5] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5) := by
  simp only [array]
  rw [show BitVec.ofNat 64 i32.bytes = 4#64 from rfl,
      show p + 4#64 + 4#64 = p + 8#64 by rw [BitVec.add_assoc]; rfl,
      show p + 8#64 + 4#64 = p + 12#64 by rw [BitVec.add_assoc]; rfl,
      show p + 12#64 + 4#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 4#64 = p + 20#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem b2_list_len6 {α : Type} {ws : List α} (h : ws.length = 6) :
    ∃ w0 w1 w2 w3 w4 w5, ws = [w0, w1, w2, w3, w4, w5] := by
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, _ | ⟨w5, _ | _⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨w0, w1, w2, w3, w4, w5, rfl⟩

private theorem b2_word6_eq (p : BitVec 64) :
    VkCad3dWord64Slots p 6 =
      ((fun m => ∃ w : BitVec 64, cell64 p w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 8#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 16#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 24#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 32#64) w m) ⋆
       (fun m => ∃ w : BitVec 64, cell64 (p + 40#64) w m)) := by
  simp only [VkCad3dWord64Slots]
  rw [show p + 8#64 + 8#64 = p + 16#64 by rw [BitVec.add_assoc]; rfl,
      show p + 16#64 + 8#64 = p + 24#64 by rw [BitVec.add_assoc]; rfl,
      show p + 24#64 + 8#64 = p + 32#64 by rw [BitVec.add_assoc]; rfl,
      show p + 32#64 + 8#64 = p + 40#64 by rw [BitVec.add_assoc]; rfl]
  funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem b2_baseCell_write_at {bPtr bBv : BitVec 64} {acc : List AtotalBaseCell2DModel}
    {cap : Nat} (bc : AtotalBaseCell2DModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hB : bBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : bc.baseId < 2 ^ 32 ∧ bc.dim2 < 2 ^ 32 ∧ bc.stackFirst < 2 ^ 32 ∧
           bc.stackLen < 2 ^ 32 ∧ bc.cad2dCell < 2 ^ 32 ∧ bc.pad < 2 ^ 64)
    (hm : (VkCad3dBaseCell2DArrayAt bPtr acc ⋆
      VkCad3dBaseCell2DSlots (bPtr + BitVec.ofNat 64 (32 * acc.length)) (cap - acc.length) ⋆ R) m) :
    let p := bPtr + bBv * 32#64
    let m0 := storeMem m  i32 p           (BitVec.ofNat 32 bc.baseId)
    let m1 := storeMem m0 i32 (p + 4#64)  (BitVec.ofNat 32 bc.dim2)
    let m2 := storeMem m1 i32 (p + 8#64)  (BitVec.ofNat 32 bc.stackFirst)
    let m3 := storeMem m2 i32 (p + 12#64) (BitVec.ofNat 32 bc.stackLen)
    let m4 := storeMem m3 i32 (p + 16#64) (BitVec.ofNat 32 bc.cad2dCell)
    let m5 := storeMem m4 i32 (p + 20#64) bc.flags
    let m6 := storeMem m5 i64 (p + 24#64) (BitVec.ofNat 64 bc.pad)
    storeOk m i32 p ∧ storeOk m0 i32 (p + 4#64) ∧ storeOk m1 i32 (p + 8#64) ∧
    storeOk m2 i32 (p + 12#64) ∧ storeOk m3 i32 (p + 16#64) ∧ storeOk m4 i32 (p + 20#64) ∧
    storeOk m5 i64 (p + 24#64) ∧
    (VkCad3dBaseCell2DArrayAt bPtr (acc ++ [bc]) ⋆
     VkCad3dBaseCell2DSlots (bPtr + BitVec.ofNat 64 (32 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m6 := by
  have hUn := vkCad3d_gen_slots_uncons (base := bPtr) (s := 32)
    (Sl := fun p => (fun m => ∃ ws : List (BitVec 32), ws.length = 6 ∧ array (t := i32) p ws m) ⋆
      VkCad3dWord64Slots (p + 24#64) 1)
    (S := VkCad3dBaseCell2DSlots) (fun _ _ => rfl) hLt
  rw [hUn] at hm
  have hP : bPtr + bBv * 32#64 = bPtr + BitVec.ofNat 64 (32 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hB]
  rw [← hP] at hm
  obtain ⟨mA, mRest, hu, hdj, ⟨ws, hwsL, hwsA⟩, hRest⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ ws : List (BitVec 32), ws.length = 6 ∧
      array (t := i32) (bPtr + bBv * 32#64) ws mx) ⋆ _) m)
  rcases b2_list_len6 hwsL with ⟨_, _, _, _, _, _, rfl⟩
  rw [b2_arr32_six_eq] at hwsA
  have hFull := sep_iff.mpr ⟨mA, mRest, hu, hdj, hwsA, hRest⟩
  obtain ⟨s0, h0⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bc.baseId)
    (fperm% hFull : (cell (t := i32) (bPtr + bBv * 32#64) _ ⋆ _) m)
  obtain ⟨s1, h1⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bc.dim2)
    (fperm% h0 : (cell (t := i32) (bPtr + bBv * 32#64 + 4#64) _ ⋆ _) _)
  obtain ⟨s2, h2⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bc.stackFirst)
    (fperm% h1 : (cell (t := i32) (bPtr + bBv * 32#64 + 8#64) _ ⋆ _) _)
  obtain ⟨s3, h3⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bc.stackLen)
    (fperm% h2 : (cell (t := i32) (bPtr + bBv * 32#64 + 12#64) _ ⋆ _) _)
  obtain ⟨s4, h4⟩ := vkCad3d_store_cell32 (BitVec.ofNat 32 bc.cad2dCell)
    (fperm% h3 : (cell (t := i32) (bPtr + bBv * 32#64 + 16#64) _ ⋆ _) _)
  obtain ⟨s5, h5⟩ := vkCad3d_store_cell32 bc.flags
    (fperm% h4 : (cell (t := i32) (bPtr + bBv * 32#64 + 20#64) _ ⋆ _) _)
  obtain ⟨s6, h6⟩ := vkCad3d_word64Slots_one_store (BitVec.ofNat 64 bc.pad)
    (fperm% h5 : (VkCad3dWord64Slots (bPtr + bBv * 32#64 + 24#64) 1 ⋆ _) _)
  refine ⟨s0, s1, s2, s3, s4, s5, s6, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dBaseCell2DAt) (F := VkCad3dBaseCell2DArrayAt) (s := 32)
    (fun _ => rfl) (fun _ _ _ => rfl), ← hP]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% h6 :
    (((cell (t := i32) (bPtr + bBv * 32#64) _ ⋆ cell (t := i32) (bPtr + bBv * 32#64 + 4#64) _ ⋆
       cell (t := i32) (bPtr + bBv * 32#64 + 8#64) _ ⋆
       cell (t := i32) (bPtr + bBv * 32#64 + 12#64) _ ⋆
       cell (t := i32) (bPtr + bBv * 32#64 + 16#64) _ ⋆
       cell (t := i32) (bPtr + bBv * 32#64 + 20#64) _) ⋆
      cell64 (bPtr + bBv * 32#64 + 24#64) _) ⋆ _) _)
  rw [← b2_arr32_six_eq] at hCa
  have hAt : VkCad3dBaseCell2DAt (bPtr + bBv * 32#64) bc ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem b2_samp_write_at {sPtr bBv : BitVec 64} {acc : List VkCad3dBaseSample2DModel}
    {cap : Nat} (sm : VkCad3dBaseSample2DModel) {R : Mem 64 → Prop} {m : Mem 64}
    (hB : bBv.toNat = acc.length) (hLt : acc.length < cap)
    (hRg : vkCad3dInI64 sm.sxQ ∧ vkCad3dInI64 sm.syQ ∧ sm.q < 2 ^ 64 ∧
           sm.fiberIdx < 2 ^ 64 ∧ sm.yPos < 2 ^ 64 ∧ sm.dim2 < 2 ^ 64)
    (hm : (VkCad3dBaseSample2DArrayAt sPtr acc ⋆
      VkCad3dBaseSample2DSlots (sPtr + BitVec.ofNat 64 (48 * acc.length))
        (cap - acc.length) ⋆ R) m) :
    let p := sPtr + bBv * 48#64
    let m0 := storeMem m  i64 p           (BitVec.ofInt 64 sm.sxQ)
    let m1 := storeMem m0 i64 (p + 8#64)  (BitVec.ofInt 64 sm.syQ)
    let m2 := storeMem m1 i64 (p + 16#64) (BitVec.ofNat 64 sm.q)
    let m3 := storeMem m2 i64 (p + 24#64) (BitVec.ofNat 64 sm.fiberIdx)
    let m4 := storeMem m3 i64 (p + 32#64) (BitVec.ofNat 64 sm.yPos)
    let m5 := storeMem m4 i64 (p + 40#64) (BitVec.ofNat 64 sm.dim2)
    storeOk m i64 p ∧ storeOk m0 i64 (p + 8#64) ∧ storeOk m1 i64 (p + 16#64) ∧
    storeOk m2 i64 (p + 24#64) ∧ storeOk m3 i64 (p + 32#64) ∧ storeOk m4 i64 (p + 40#64) ∧
    (VkCad3dBaseSample2DArrayAt sPtr (acc ++ [sm]) ⋆
     VkCad3dBaseSample2DSlots (sPtr + BitVec.ofNat 64 (48 * (acc.length + 1)))
       (cap - (acc.length + 1)) ⋆ R) m5 := by
  rw [vkCad3d_gen_slots_uncons (s := 48) (Sl := fun p => VkCad3dWord64Slots p 6)
    (S := VkCad3dBaseSample2DSlots) (fun _ _ => rfl) hLt] at hm
  have hP : sPtr + bBv * 48#64 = sPtr + BitVec.ofNat 64 (48 * acc.length) := by
    rw [vkCad3d_bv64_mul_off, hB]
  rw [← hP, b2_word6_eq] at hm
  obtain ⟨m1, m2, hu, hdj, ⟨_, h0⟩, hR0⟩ := sep_iff.mp (fperm% hm :
    ((fun mx => ∃ w, cell64 (sPtr + bBv * 48#64) w mx) ⋆ _) m)
  obtain ⟨s0, hm0⟩ := store_cell64 (BitVec.ofInt 64 sm.sxQ) (sep_iff.mpr ⟨m1, m2, hu, hdj, h0, hR0⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h1⟩, hR1⟩ := sep_iff.mp (fperm% hm0 :
    ((fun mx => ∃ w, cell64 (sPtr + bBv * 48#64 + 8#64) w mx) ⋆ _) _)
  obtain ⟨s1, hm1⟩ := store_cell64 (BitVec.ofInt 64 sm.syQ) (sep_iff.mpr ⟨m1, m2, hu, hdj, h1, hR1⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h2⟩, hR2⟩ := sep_iff.mp (fperm% hm1 :
    ((fun mx => ∃ w, cell64 (sPtr + bBv * 48#64 + 16#64) w mx) ⋆ _) _)
  obtain ⟨s2, hm2⟩ := store_cell64 (BitVec.ofNat 64 sm.q) (sep_iff.mpr ⟨m1, m2, hu, hdj, h2, hR2⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h3⟩, hR3⟩ := sep_iff.mp (fperm% hm2 :
    ((fun mx => ∃ w, cell64 (sPtr + bBv * 48#64 + 24#64) w mx) ⋆ _) _)
  obtain ⟨s3, hm3⟩ := store_cell64 (BitVec.ofNat 64 sm.fiberIdx)
    (sep_iff.mpr ⟨m1, m2, hu, hdj, h3, hR3⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h4⟩, hR4⟩ := sep_iff.mp (fperm% hm3 :
    ((fun mx => ∃ w, cell64 (sPtr + bBv * 48#64 + 32#64) w mx) ⋆ _) _)
  obtain ⟨s4, hm4⟩ := store_cell64 (BitVec.ofNat 64 sm.yPos)
    (sep_iff.mpr ⟨m1, m2, hu, hdj, h4, hR4⟩)
  obtain ⟨m1, m2, hu, hdj, ⟨_, h5⟩, hR5⟩ := sep_iff.mp (fperm% hm4 :
    ((fun mx => ∃ w, cell64 (sPtr + bBv * 48#64 + 40#64) w mx) ⋆ _) _)
  obtain ⟨s5, hm5⟩ := store_cell64 (BitVec.ofNat 64 sm.dim2)
    (sep_iff.mpr ⟨m1, m2, hu, hdj, h5, hR5⟩)
  refine ⟨s0, s1, s2, s3, s4, s5, ?_⟩
  rw [vkCad3d_gen_arr_snoc (A := VkCad3dBaseSample2DAt) (F := VkCad3dBaseSample2DArrayAt) (s := 48)
    (fun _ => rfl) (fun _ _ _ => rfl), ← hP]
  obtain ⟨ma, mb, hua, hdja, hCa, hRb⟩ := sep_iff.mp (fperm% hm5 :
    ((cell64 (sPtr + bBv * 48#64) _ ⋆ cell64 (sPtr + bBv * 48#64 + 8#64) _ ⋆
      cell64 (sPtr + bBv * 48#64 + 16#64) _ ⋆ cell64 (sPtr + bBv * 48#64 + 24#64) _ ⋆
      cell64 (sPtr + bBv * 48#64 + 32#64) _ ⋆ cell64 (sPtr + bBv * 48#64 + 40#64) _) ⋆ _) _)
  have hAt : VkCad3dBaseSample2DAt (sPtr + bBv * 48#64) sm ma :=
    ⟨hRg.1, hRg.2.1, hRg.2.2.1, hRg.2.2.2.1, hRg.2.2.2.2.1, hRg.2.2.2.2.2, hCa⟩
  have hOut := sep_iff.mpr ⟨ma, mb, hua, hdja, hAt, hRb⟩; fperm hOut

private theorem b2_foldl_base_add (ls : List VkCad3dFiber2DInModel) (init : Nat) :
    ls.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) init =
      init + ls.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0 := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
      simp only [List.foldl_cons, Nat.zero_add]
      rw [ih (init + (2 * x.yVals.length + 1)), ih (2 * x.yVals.length + 1), Nat.add_assoc]

private theorem b2_foldl_take_le (fs : List VkCad3dFiber2DInModel) (k : Nat) :
    (fs.take k).foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0 ≤
      fs.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0 := by
  have h1 := congrArg (List.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0)
    (List.take_append_drop k fs)
  rw [List.foldl_append, b2_foldl_base_add] at h1; omega

private theorem b2_aux_append (fs1 fs2 : List VkCad3dFiber2DInModel) (f0 b0 : Nat) :
    let r1 := vkCad3dBuildBase2DAux fs1 f0 b0
    let r2 := vkCad3dBuildBase2DAux fs2 (f0 + fs1.length) (b0 + r1.1.length)
    vkCad3dBuildBase2DAux (fs1 ++ fs2) f0 b0 = (r1.1 ++ r2.1, r1.2 ++ r2.2) := by
  induction fs1 generalizing f0 b0 with
  | nil => simp [vkCad3dBuildBase2DAux]
  | cons fi rest ih =>
      simp only [List.cons_append, vkCad3dBuildBase2DAux, List.length_cons, List.length_append,
        List.length_map, List.length_range]
      have h := ih (f0 + 1) (b0 + (2 * fi.yVals.length + 1))
      dsimp only at h ⊢
      rw [show f0 + 1 + rest.length = f0 + (rest.length + 1) by omega,
          show b0 + (2 * fi.yVals.length + 1) +
            (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).1.length =
            b0 + (2 * fi.yVals.length + 1 +
              (vkCad3dBuildBase2DAux rest (f0 + 1) (b0 + (2 * fi.yVals.length + 1))).1.length)
            by omega] at h
      rw [h]; simp [List.append_assoc]

private theorem b2_aux_len (fs : List VkCad3dFiber2DInModel) (f0 b0 : Nat) :
    (vkCad3dBuildBase2DAux fs f0 b0).1.length =
      fs.foldl (fun acc x => acc + (2 * x.yVals.length + 1)) 0 ∧
    (vkCad3dBuildBase2DAux fs f0 b0).2.length = (vkCad3dBuildBase2DAux fs f0 b0).1.length := by
  induction fs generalizing f0 b0 with
  | nil => simp [vkCad3dBuildBase2DAux]
  | cons fi rest ih =>
      have h := ih (f0 + 1) (b0 + (2 * fi.yVals.length + 1))
      simp only [vkCad3dBuildBase2DAux, List.length_append, List.length_map, List.length_range,
        List.foldl_cons, Nat.zero_add]
      rw [b2_foldl_base_add rest (2 * fi.yVals.length + 1), h.2, h.1]; exact ⟨rfl, rfl⟩

private theorem b2_sampleY_inI64 (yVals : List Int) (j : Nat)
    (hY : ∀ k (hk : k < yVals.length), vkCad3dInZRoot (yVals[k]'hk)) :
    vkCad3dInI64 (vkCad3dFiberSampleY yVals j) := by
  have hG : ∀ t (ht : t < yVals.length), -16383 ≤ yVals.getD t 0 ∧ yVals.getD t 0 ≤ 16383 :=
    fun t ht => by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; exact hY t ht
  unfold vkCad3dFiberSampleY vkCad3dInI64
  by_cases h0 : yVals.length = 0
  · simp only [h0, ↓reduceIte]; omega
  · simp only [h0, ↓reduceIte]
    split
    · have := hG 0 (by omega); omega
    · split
      · have := hG (yVals.length - 1) (by omega); omega
      · split
        · by_cases hlt : j / 2 < yVals.length
          · have := hG (j / 2) hlt; omega
          · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; dsimp; omega
        · by_cases hlt : j / 2 < yVals.length
          · have := hG (j / 2 - 1) (by omega); have := hG (j / 2) hlt; omega
          · by_cases hlt0 : j / 2 - 1 < yVals.length
            · have := hG (j / 2 - 1) hlt0
              rw [List.getD_eq_getElem?_getD (l := yVals) (i := j / 2),
                List.getElem?_eq_none (by omega)]; dsimp; omega
            · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega),
                List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; dsimp; omega

private theorem b2_bv64_and1_eq (x : BitVec 64) :
    (x &&& 1#64) = BitVec.ofNat 64 (x.toNat % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 2 ^ 1 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt x.toNat (by decide)) (by decide))).symm

private theorem b2_bv64_shr1_toNat (x : BitVec 64) : (x >>> (1 : Nat)).toNat = x.toNat / 2 := by
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

private theorem b2_getD_int_eq {xs : List Int} {k : Nat} (hk : k < xs.length) :
    xs.getD k 0 = xs[k]'hk := by
  simp only [List.getD, List.getElem?_eq_getElem hk, Option.getD]

/-! ## 2. Function `10`: `vkCad3d_build_base_2d_wp` -/

private theorem b2_dim_bv (j : BitVec 64) :
    1#64 - (j &&& 1#64) = BitVec.ofNat 64 (1 - j.toNat % 2) := by
  rw [b2_bv64_and1_eq]; apply BitVec.eq_of_toNat_eq
  have h1N : (1#64 : BitVec 64).toNat = 1 := rfl
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [vkCad3d_bv64_ofNat_toNat (by omega), h1N]; omega)),
    vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega)]
  exact (vkCad3d_bv64_ofNat_toNat (by omega)).symm

private theorem b2_d2_bv {dx : Nat} (hdx : dx ≤ 1) (j : BitVec 64) :
    BitVec.ofNat 64 dx + ((1 : BitVec 64) - (j &&& (1 : BitVec 64))) =
      BitVec.ofNat 64 (dx + (1 - j.toNat % 2)) := by
  rw [show (1 : BitVec 64) = 1#64 from rfl, b2_dim_bv]; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, vkCad3d_bv64_ofNat_toNat (by omega), vkCad3d_bv64_ofNat_toNat (by omega),
    vkCad3d_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem b2_fold_step_facts {fibers : List VkCad3dFiber2DInModel} {f tot : BitVec 64}
    (hfLt : f.toNat < fibers.length)
    (hTot : tot.toNat = (fibers.take f.toNat).foldl (fun a x => a + (2 * x.yVals.length + 1)) 0)
    (hTotMax : tot.toNat ≤ vkCad3dMaxBase)
    (hNyMax : (fibers[f.toNat]'hfLt).yVals.length ≤ vkCad3dMaxYPerFiber) :
    let ny := (fibers[f.toNat]'hfLt).yVals.length
    (fibers.take (f.toNat + 1)).foldl (fun a x => a + (2 * x.yVals.length + 1)) 0 =
      tot.toNat + (2 * ny + 1) ∧
    (2 ^ 64 - tot.toNat + 4096) % 2 ^ 64 = vkCad3dMaxBase - tot.toNat ∧
    (2 * (ny % 2 ^ 64) + 1) % 2 ^ 64 = 2 * ny + 1 ∧
    (2 * BitVec.ofNat 64 ny + 1).toNat = 2 * ny + 1 := by
  have hny64 : (fibers[f.toNat]'hfLt).yVals.length < 2 ^ 64 := by
    unfold vkCad3dMaxYPerFiber at hNyMax; omega
  have hnyN := vkCad3d_bv64_ofNat_toNat hny64
  refine ⟨by rw [List.take_succ_eq_append_getElem hfLt, List.foldl_append,
               List.foldl_cons, List.foldl_nil, hTot],
    by unfold vkCad3dMaxBase at hTotMax ⊢
       have h1 : 2 ^ 64 - tot.toNat + 4096 = 2 ^ 64 + (4096 - tot.toNat) := by omega
       rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)],
    by rw [Nat.mod_eq_of_lt hny64]; unfold vkCad3dMaxYPerFiber at hNyMax; omega,
    by rw [BitVec.toNat_add, BitVec.toNat_mul, hnyN,
         show (2 : BitVec 64).toNat = 2 from rfl, show (1 : BitVec 64).toNat = 1 from rfl,
         Nat.mod_eq_of_lt (by unfold vkCad3dMaxYPerFiber at hNyMax; omega),
         Nat.mod_eq_of_lt (by unfold vkCad3dMaxYPerFiber at hNyMax; omega)]⟩

private theorem b2_npos_facts {ny : Nat} (hNyM : ny ≤ 256) :
    ((2 : BitVec 64).toNat * (ny % 2 ^ 64) + (1 : BitVec 64).toNat) % 2 ^ 64 = 2 * ny + 1 ∧
    (2#64 * BitVec.ofNat 64 ny + 1#64).toNat = 2 * ny + 1 := by
  have hnyN := vkCad3d_bv64_ofNat_toNat (by omega : ny < 2 ^ 64)
  exact ⟨by rw [show (2 : BitVec 64).toNat = 2 from rfl,
              show (1 : BitVec 64).toNat = 1 from rfl]; omega,
    by rw [BitVec.toNat_add, BitVec.toNat_mul, hnyN, show (2#64 : BitVec 64).toNat = 2 from rfl,
         show (1#64 : BitVec 64).toNat = 1 from rfl,
         Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]⟩

private theorem b2_sub1_off {p x : BitVec 64} (hPos : 0 < x.toNat) (stride : Nat) :
    p + (x - 1#64) * BitVec.ofNat 64 stride = p + BitVec.ofNat 64 (stride * (x.toNat - 1)) := by
  have hm : (x - 1#64).toNat = x.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ x.toNat; omega))]; rfl
  rw [vkCad3d_bv64_mul_off, hm]

private theorem b2_shr1_sub1_offs {yPtr j : BitVec 64} (hGe : 2 ≤ j.toNat) :
    yPtr + ((j >>> (1 : Nat)) - 1#64) * 8#64 = yPtr + BitVec.ofNat 64 (8 * (j.toNat / 2 - 1)) ∧
    yPtr + (((j >>> (1 : Nat)) - 1#64) + 1#64) * 8#64 =
      yPtr + BitVec.ofNat 64 (8 * (j.toNat / 2)) := by
  have h1N : (1#64 : BitVec 64).toNat = 1 := rfl
  have hIdxN : ((j >>> (1 : Nat)) - 1#64).toNat = j.toNat / 2 - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [b2_bv64_shr1_toNat, h1N]; omega)),
      b2_bv64_shr1_toNat, h1N]
  have hIdxP1 : (((j >>> (1 : Nat)) - 1#64) + 1#64).toNat = j.toNat / 2 := by
    rw [BitVec.toNat_add, hIdxN, h1N, Nat.mod_eq_of_lt (by have := j.isLt; omega)]; omega
  exact ⟨by rw [vkCad3d_bv64_mul_off, hIdxN], by rw [vkCad3d_bv64_mul_off, hIdxP1]⟩

private theorem b2_sy_eval_eqs {ys : List Int} {j : Nat} (hNyPos : 0 < ys.length) :
    (j = 0 → (2 : BitVec 64) * BitVec.ofInt 64 (ys[0]'hNyPos) - (2 : BitVec 64) =
      BitVec.ofInt 64 (vkCad3dFiberSampleY ys j)) ∧
    (j ≠ 0 → j + 1 = 2 * ys.length + 1 →
      (2 : BitVec 64) * BitVec.ofInt 64 (ys[ys.length - 1]'(by omega)) + (2 : BitVec 64) =
      BitVec.ofInt 64 (vkCad3dFiberSampleY ys j)) ∧
    (j ≠ 0 → j + 1 ≠ 2 * ys.length + 1 → j % 2 = 1 → (hH : j / 2 < ys.length) →
      (2 : BitVec 64) * BitVec.ofInt 64 (ys[j / 2]'hH) =
      BitVec.ofInt 64 (vkCad3dFiberSampleY ys j)) ∧
    (j ≠ 0 → j + 1 ≠ 2 * ys.length + 1 → j % 2 ≠ 1 →
      (h0 : j / 2 - 1 < ys.length) → (h1 : j / 2 < ys.length) →
      BitVec.ofInt 64 (ys[j / 2 - 1]'h0) + BitVec.ofInt 64 (ys[j / 2]'h1) =
      BitVec.ofInt 64 (vkCad3dFiberSampleY ys j)) := by
  have hNe0 : ys.length ≠ 0 := by omega
  have h2 : (2 : BitVec 64) = BitVec.ofInt 64 2 := rfl
  refine ⟨fun hj0 => by
      unfold vkCad3dFiberSampleY; simp only [hNe0, hj0, ↓reduceIte, b2_getD_int_eq hNyPos]
      rw [h2, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_sub],
    fun hjN hjE => by
      unfold vkCad3dFiberSampleY
      simp only [hNe0, hjN, hjE, ↓reduceIte, b2_getD_int_eq (by omega : ys.length - 1 < ys.length)]
      rw [h2, vkCad3d_bv64_ofInt_mul, vkCad3d_bv64_ofInt_add],
    fun hjN hjE hjO hH => by
      unfold vkCad3dFiberSampleY; simp only [hNe0, hjN, hjE, hjO, ↓reduceIte, b2_getD_int_eq hH]
      rw [h2, vkCad3d_bv64_ofInt_mul],
    fun hjN hjE hjEv h0 h1 => by
      unfold vkCad3dFiberSampleY
      simp only [hNe0, hjN, hjE, hjEv, ↓reduceIte, b2_getD_int_eq h0, b2_getD_int_eq h1]
      rw [vkCad3d_bv64_ofInt_add]⟩

private theorem b2_loop2_next {fibers : List VkCad3dFiber2DInModel} {f2 : Nat}
    (hf2Lt : f2 < fibers.length) :
    let fi := fibers[f2]'hf2Lt; let nPos := 2 * fi.yVals.length + 1
    let pre := vkCad3dBuildBase2DAux (fibers.take f2) 0 0
    let mkB (j : Nat) : AtotalBaseCell2DModel :=
      { baseId := pre.1.length + j, dim2 := fi.dimX + (1 - j % 2), stackFirst := 0,
        stackLen := 1, cad2dCell := pre.1.length + j, flags := atotalFlagActive, pad := 0 }
    let mkS (j : Nat) : VkCad3dBaseSample2DModel :=
      { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals j, q := 2,
        fiberIdx := f2, yPos := j, dim2 := fi.dimX + (1 - j % 2) }
    (vkCad3dBuildBase2DAux (fibers.take (f2 + 1)) 0 0).1 = pre.1 ++ (List.range nPos).map mkB ∧
    (vkCad3dBuildBase2DAux (fibers.take (f2 + 1)) 0 0).2 = pre.2 ++ (List.range nPos).map mkS ∧
    pre.1.length + nPos ≤ (vkCad3dBuildBase2D fibers).1.length := by
  have hStep := b2_aux_append (fibers.take f2) [fibers[f2]'hf2Lt] 0 0
  rw [← List.take_succ_eq_append_getElem hf2Lt] at hStep
  have hPreL := b2_aux_len (fibers.take f2) 0 0; have hResL := b2_aux_len fibers 0 0
  refine ⟨by rw [hStep]; dsimp only [vkCad3dBuildBase2DAux]
             simp only [List.append_nil, Nat.zero_add],
    by rw [hStep]; dsimp only [vkCad3dBuildBase2DAux]
       simp only [List.append_nil, Nat.zero_add, List.length_take_of_le (Nat.le_of_lt hf2Lt)],
    by have h1 := b2_foldl_take_le fibers (f2 + 1)
       rw [← hResL.1, List.take_succ_eq_append_getElem hf2Lt, List.foldl_append,
         List.foldl_cons, List.foldl_nil, ← hPreL.1] at h1; exact h1⟩

private theorem b2_write_prep {bJ f2 j : BitVec 64}
    {pre : List AtotalBaseCell2DModel × List VkCad3dBaseSample2DModel}
    {fi : VkCad3dFiber2DInModel}
    (hBJeq : bJ.toNat = pre.1.length + j.toNat) (hDx : fi.dimX ≤ 1) :
    let mkB (k : Nat) : AtotalBaseCell2DModel :=
      { baseId := pre.1.length + k, dim2 := fi.dimX + (1 - k % 2), stackFirst := 0,
        stackLen := 1, cad2dCell := pre.1.length + k, flags := atotalFlagActive, pad := 0 }
    let mkS (k : Nat) : VkCad3dBaseSample2DModel :=
      { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals k, q := 2,
        fiberIdx := f2.toNat, yPos := k, dim2 := fi.dimX + (1 - k % 2) }
    BitVec.setWidth 32 bJ = BitVec.ofNat 32 (pre.1.length + j.toNat) ∧
    BitVec.setWidth 32 (BitVec.ofNat 64 fi.dimX + ((1 : BitVec 64) - (j &&& (1 : BitVec 64)))) =
      BitVec.ofNat 32 (fi.dimX + (1 - j.toNat % 2)) ∧
    BitVec.ofNat 64 f2.toNat = f2 ∧ BitVec.ofNat 64 j.toNat = j ∧
    (pre.1 ++ (List.range j.toNat).map mkB).length = pre.1.length + j.toNat ∧
    (pre.2 ++ (List.range j.toNat).map mkS).length = pre.2.length + j.toNat := by
  refine ⟨BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_setWidth, hBJeq, BitVec.toNat_ofNat]),
    by rw [b2_d2_bv hDx j]; apply BitVec.eq_of_toNat_eq
       simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
       rw [Nat.mod_eq_of_lt (by omega : fi.dimX + (1 - j.toNat % 2) < 2 ^ 64)],
    BitVec.eq_of_toNat_eq (vkCad3d_bv64_ofNat_toNat f2.isLt),
    BitVec.eq_of_toNat_eq (vkCad3d_bv64_ofNat_toNat j.isLt), by simp, by simp⟩

/-- 10. `brep_vkcad3d_build_base_2d`: exact `1D → 2D` base complex & `q = 2` samples. -/
public theorem vkCad3d_build_base_2d_wp (Γ : Env) :
    ∀ xs m Q X, vkCad3dBuildBase2DSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_build_base_2d.body xs m Q X := by
  dsimp [brep_vkcad3d_build_base_2d, vkCad3dBuildBase2DSpec]
  rintro ⟨fPtr, nFBv, bOutPtr, sOutPtr, capBv, nOutPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨hFNe, hBNe, hSNe, hONe, fibers, R, hNF, hCap58, hMem, hRo, hQ⟩)
  · dsimp only at hNull; unfold Func.wp brep_vkcad3d_build_base_2d_body
    c0_hfast_nogrp <;> first | exact hQ0 |
      (rcases hNull with h | h | h | h <;> first | exact absurd h ‹_› | omega)
  · dsimp only at hFNe hBNe hSNe hONe hNF hCap58 hMem hRo hQ
    let res := vkCad3dBuildBase2D fibers
    let ok := VkCad3dFibersValid fibers ∧ capBv.toNat ≤ vkCad3dMaxBase ∧
      res.1.length ≤ capBv.toNat
    have hHold : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) → (rc = 1#64 ↔ ok) →
        (rc = 1#64 →
          (VkCad3dBaseCell2DArrayAt bOutPtr res.1 ⋆
           VkCad3dBaseCell2DSlots (bOutPtr + BitVec.ofNat 64 (32 * res.1.length))
             (capBv.toNat - res.1.length) ⋆
           VkCad3dBaseSample2DArrayAt sOutPtr res.2 ⋆
           VkCad3dBaseSample2DSlots (sOutPtr + BitVec.ofNat 64 (48 * res.2.length))
             (capBv.toNat - res.2.length) ⋆
           cell64 nOutPtr (BitVec.ofNat 64 res.1.length) ⋆ R) m') →
        (rc ≠ 1#64 → m' = m) → Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    have hF3 : VkCad3dHold (¬ ok → Q (3#64, ()) m) := ⟨fun hN => hHold.val 3#64 m
      (Or.inr (Or.inl rfl)) (vkCad3d_fail_iff (k := 3) (by decide) (by decide) hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)⟩
    have hF5 : VkCad3dHold (¬ ok → Q (5#64, ()) m) := ⟨fun hN => hHold.val 5#64 m
      (Or.inr (Or.inr rfl)) (vkCad3d_fail_iff (k := 5) (by decide) (by decide) hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)⟩
    obtain ⟨mW, mR, huW, hdjW, hWm, hRm⟩ := sep_iff.mp (fperm% hMem :
      ((VkCad3dBaseCell2DSlots bOutPtr capBv.toNat ⋆
        VkCad3dBaseSample2DSlots sOutPtr capBv.toNat ⋆ VkCad3dWord64Slots nOutPtr 1) ⋆ R) m)
    have hMemEq : (VkCad3dBaseCell2DSlots bOutPtr capBv.toNat ⋆
        VkCad3dBaseSample2DSlots sOutPtr capBv.toNat ⋆ VkCad3dWord64Slots nOutPtr 1 ⋆ Eq mR) m := by
      have h1 := sep_iff.mpr ⟨mW, mR, huW, hdjW, hWm, rfl⟩; fperm h1
    have hFibRoR := hRo mR emp (by fperm hRm); have hMfr := (fperm% hMemEq : (Eq mR ⋆ _) m)
    have hResLen := b2_aux_len fibers 0 0; have h0N : (0 : BitVec 64).toNat = 0 := rfl
    unfold Func.wp brep_vkcad3d_build_base_2d_body
    c0_hfast_nogrp
    · exact absurd hc hFNe
    · exact absurd hc hBNe
    · exact absurd hc hSNe
    · exact absurd hc hONe
    · exact hF3.val fun h => by have := h.1.1; rw [← hNF, hc, h0N] at this; omega
    · exact hF3.val fun h => by
        have := h.1.2.1; unfold vkCad3dMaxFibers at this
        have : (2048 : BitVec 64).toNat = 2048 := rfl; omega
    · rw [show (1 : BitVec 64) = 1#64 from rfl, b2_bv64_and1_eq] at hc
      have hEv : fibers.length % 2 = 0 := by
        have := congrArg BitVec.toNat hc
        rw [vkCad3d_bv64_ofNat_toNat (by omega), hNF, h0N] at this; exact this
      exact hF3.val fun h => by have := h.1.2.2.1; omega
    · exact hF3.val fun h => by
        have := h.2.1; unfold vkCad3dMaxBase at this
        have : (4096 : BitVec 64).toNat = 4096 := rfl; omega
    rename_i _ _ _ _ hNFne0 hNFle0 hNFodd0
    have h2k : (2048 : BitVec 64).toNat = 2048 := rfl
    have h4k : (4096 : BitVec 64).toNat = 4096 := rfl
    have hNFpos : 1 ≤ fibers.length := by
      have hne : fibers.length ≠ 0 := fun h0 => hNFne0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hNFmax : fibers.length ≤ vkCad3dMaxFibers := by unfold vkCad3dMaxFibers; omega
    have hNFodd : fibers.length % 2 = 1 := by
      rw [show (1 : BitVec 64) = 1#64 from rfl, b2_bv64_and1_eq] at hNFodd0
      have hne : fibers.length % 2 ≠ 0 := fun h0 => hNFodd0 (by rw [hNF, h0]; rfl); omega
    have hCapMax : capBv.toNat ≤ vkCad3dMaxBase := by unfold vkCad3dMaxBase; omega
    -- Loop 1: validate fibers & compute `tot`
    floop_inv
      (inv := fun (tot, f, ()) ml => ml = m ∧ f.toNat ≤ fibers.length ∧
        tot.toNat = (fibers.take f.toNat).foldl (fun a x => a + (2 * x.yVals.length + 1)) 0 ∧
        tot.toNat ≤ vkCad3dMaxBase ∧
        ∀ (k : Nat) (hk : k < f.toNat) (hkL : k < fibers.length),
          let fi := fibers[k]'hkL
          (-32768 : Int) ≤ fi.sxQ ∧ fi.sxQ ≤ 32768 ∧ fi.dimX = 1 - k % 2 ∧
          (∀ hp : 0 < k, (fibers[k - 1]'(by omega)).sxQ < fi.sxQ) ∧
          fi.yVals.length ≤ vkCad3dMaxYPerFiber ∧
          ∀ (j : Nat) (hj : j < fi.yVals.length),
            vkCad3dInZRoot (fi.yVals[j]'hj) ∧
            ∀ hjp : 0 < j, fi.yVals[j - 1]'(by omega) < fi.yVals[j]'hj)
      (μ := fun (_, f, ()) => fibers.length - f.toNat)
    · fjump; exact ⟨rfl, Nat.zero_le _, by simp, Nat.zero_le _, fun _ hk => by simp at hk⟩
    · rename_i ih1 hfLe hTot hTotMax hFprev; c0_hfast_nogrp
      · have hfLt : f.toNat < fibers.length := by omega
        have hf1 := vkCad3d_bv64_add1_toNat (x := f) (by unfold vkCad3dMaxFibers at hNFmax; omega)
        obtain ⟨yPtr, hsxR, hdx64, hny60, hyNe, lsx, ldx, lyP, lny, hyAt⟩ := hFibRoR f.toNat hfLt
        have hFaddr := vkCad3d_bv64_mul_off fPtr f 32
        rw [← hFaddr] at lsx ldx lyP lny
        have lsxM := loadVal_frame hMfr lsx; have ldxM := loadVal_frame hMfr ldx
        have lyPM := loadVal_frame hMfr lyP; have lnyM := loadVal_frame hMfr lny
        let fi := fibers[f.toNat]'hfLt
        have hdxN := vkCad3d_bv64_ofNat_toNat hdx64
        have hnyN := vkCad3d_bv64_ofNat_toNat (by dsimp only [fi]; omega : fi.yVals.length < 2 ^ 64)
        have hnyN' : fi.yVals.length % 2 ^ 64 = fi.yVals.length :=
          Nat.mod_eq_of_lt (by dsimp only [fi]; omega)
        have hDexp := b2_dim_bv f
        apply vkCad3d_wp_load64 lsxM; c0_hfast_nogrp; apply vkCad3d_wp_load64 ldxM; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lnyM; c0_hfast_nogrp; apply vkCad3d_wp_load64 lyPM; c0_hfast_nogrp
        · exact hF3.val fun h =>
            let hf := h.1.2.2.2.2 f.toNat hfLt
            vkCad3d_bv64_shift_fail hsxR (B := 32768) (by decide) hc ⟨hf.1, hf.2.1⟩
        · rw [show (1 : BitVec 64) - (f &&& (1 : BitVec 64)) =
            BitVec.ofNat 64 (1 - f.toNat % 2) from hDexp] at hc
          exact hF3.val fun h => hc (by rw [(h.1.2.2.2.2 f.toNat hfLt).2.2.1])
        rename_i hsxO
        have hsxB := vkCad3d_bv64_shift_ok hsxR (B := 32768) (by decide) hsxO
        have hdxOk : fi.dimX = 1 - f.toNat % 2 := by
          rw [show (1 : BitVec 64) - (f &&& (1 : BitVec 64)) =
            BitVec.ofNat 64 (1 - f.toNat % 2) from hDexp] at hc
          have := congrArg BitVec.toNat hc
          rw [hdxN, vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this
        -- Join after `if (f > 0 && fibers[f-1].sx_q >= sx)`
        apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
          ∀ hp : 0 < f.toNat, (fibers[f.toNat - 1]'(by omega)).sxQ < fi.sxQ)
        · rintro _Jfx ⟨⟩ _ ⟨rfl, hSxInc⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
          · have h256 : (256 : BitVec 64).toNat = 256 := rfl
            exact hF3.val fun h => by
              have := (h.1.2.2.2.2 f.toNat hfLt).2.2.2.2.1
              unfold vkCad3dMaxYPerFiber at this; dsimp only [fi] at hnyN' ⊢; omega
          have h256 : (256 : BitVec 64).toNat = 256 := rfl
          have hNyMax : fi.yVals.length ≤ vkCad3dMaxYPerFiber := by
            unfold vkCad3dMaxYPerFiber; dsimp only [fi] at hnyN' ⊢; omega
          -- Join after `if (ny > 0 && yv == 0)`
          apply wp_join_group (ts := []) (P := fun () ml => m = ml)
          · rintro _Jny ⟨⟩ _ rfl; dsimp only [Blocks.get_here]; c0_hfast_nogrp
            -- Inner loop validating `y_vals[0..ny-1]`
            floop_inv
              (inv := fun (k, ()) ml => ml = m ∧ k.toNat ≤ fi.yVals.length ∧
                ∀ (j : Nat) (hj : j < k.toNat) (hjL : j < fi.yVals.length),
                  vkCad3dInZRoot (fi.yVals[j]'hjL) ∧
                  ∀ hjp : 0 < j, fi.yVals[j - 1]'(by omega) < fi.yVals[j]'hjL)
              (μ := fun (k, ()) => fi.yVals.length - k.toNat)
            · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hj => by simp at hj⟩
            · rename_i ihY hkLe hYprev; c0_hfast_nogrp
              · have hkLt : k.toNat < fi.yVals.length := by dsimp only [fi] at hnyN' ⊢; omega
                have hk1 := vkCad3d_bv64_add1_toNat (x := k)
                  (by unfold vkCad3dMaxYPerFiber at hNyMax; omega)
                obtain ⟨hykR, lyk⟩ := hyAt k.toNat hkLt
                rw [← vkCad3d_bv64_mul_off yPtr k 8] at lyk
                have lykM := loadVal_frame hMfr lyk
                apply vkCad3d_wp_load64 lykM; c0_hfast_nogrp
                · exact hF3.val fun h =>
                    vkCad3d_bv64_shift_fail hykR (B := 16383) (by decide) hc
                      ((h.1.2.2.2.2 f.toNat hfLt).2.2.2.2.2 k.toNat hkLt).1
                have hykB : vkCad3dInZRoot (fi.yVals[k.toNat]'hkLt) :=
                  vkCad3d_bv64_shift_ok hykR (B := 16383) (by decide) hc
                apply wp_join_group (ts := []) (P := fun () ml => m = ml ∧
                  ∀ hkp : 0 < k.toNat, fi.yVals[k.toNat - 1]'(by omega) < fi.yVals[k.toNat]'hkLt)
                · rintro _Jyk ⟨⟩ _ ⟨rfl, hYkInc⟩; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply ihY _ _ (by dsimp only; omega); dsimp only
                  refine ⟨rfl, by omega, fun j hj hjL => ?_⟩
                  by_cases hjk : j = k.toNat
                  · subst hjk; exact ⟨hykB, hYkInc⟩
                  · exact hYprev j (by omega) hjL
                · intro _Jyk hJyk; c0_hfast_nogrp
                  · have hkPos : 0 < k.toNat := by omega
                    obtain ⟨hypR, lyp⟩ := hyAt (k.toNat - 1) (by omega)
                    rw [← b2_sub1_off hkPos 8] at lyp
                    apply vkCad3d_wp_load64 (loadVal_frame hMfr lyp); c0_hfast_nogrp
                    · have hGe := (vkCad3d_bv64_sle_iff hykR hypR).mp hc
                      exact hF3.val fun h => by
                        have := ((h.1.2.2.2.2 f.toNat hfLt).2.2.2.2.2 k.toNat hkLt).2 hkPos; omega
                    · apply hJyk; refine ⟨rfl, fun _ => ?_⟩
                      have := mt (vkCad3d_bv64_sle_iff hykR hypR).mpr (by rw [hc]; decide)
                      dsimp only [fi]; omega
                  · apply hJyk; refine ⟨rfl, fun hkp => by rw [h0N] at hc; omega⟩
              · rename_i hKdone
                obtain ⟨hFoldStep, hSubMax, h2ny, _⟩ := b2_fold_step_facts hfLt hTot hTotMax hNyMax
                exact hF5.val fun h => by
                  have hLe := b2_foldl_take_le fibers (f.toNat + 1)
                  have hBd := h.1.2.2.2.1; rw [hFoldStep] at hLe
                  dsimp only [fi] at hnyN' hNyMax hFoldStep hLe h2ny ⊢
                  rw [h4k, hSubMax, show (2 : BitVec 64).toNat = 2 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl, h2ny] at hc
                  unfold vkCad3dMaxBase vkCad3dMaxYPerFiber at *; omega
              · rename_i hKdone
                have hkEq : k.toNat = fi.yVals.length := by dsimp only [fi] at hkLe hnyN' ⊢; omega
                obtain ⟨hFoldStep, hSubMax, h2ny, hCellsF⟩ :=
                  b2_fold_step_facts hfLt hTot hTotMax hNyMax
                have hTotLeM : tot.toNat + (2 * fi.yVals.length + 1) ≤ vkCad3dMaxBase := by
                  dsimp only [fi] at hnyN' hNyMax h2ny ⊢
                  rw [h4k, hSubMax, show (2 : BitVec 64).toNat = 2 from rfl,
                    show (1 : BitVec 64).toNat = 1 from rfl, h2ny] at hc
                  unfold vkCad3dMaxBase vkCad3dMaxYPerFiber at *; omega
                have hTotAdd : (tot + (2 * BitVec.ofNat 64 fi.yVals.length + 1)).toNat =
                    tot.toNat + (2 * fi.yVals.length + 1) := by
                  rw [BitVec.toNat_add, hCellsF,
                    Nat.mod_eq_of_lt (by unfold vkCad3dMaxBase at *; omega)]
                apply ih1 _ _ (by dsimp only; omega); dsimp only
                refine ⟨rfl, by omega, by rw [hf1, hFoldStep]; exact hTotAdd,
                  by dsimp only [fi] at hTotAdd ⊢; rw [hTotAdd]; exact hTotLeM,
                  fun j hj hjL => ?_⟩
                by_cases hjf : j = f.toNat
                · subst hjf; exact ⟨hsxB.1, hsxB.2, hdxOk, hSxInc, hNyMax,
                    fun t ht => hYprev t (by omega) ht⟩
                · exact hFprev j (by omega) hjL
          · intro _Jny hJny; c0_hfast_nogrp
            · have hGt0 : 0 < fi.yVals.length := by dsimp only [fi] at hnyN' ⊢; omega
              exact absurd hc (hyNe hGt0)
            · exact hJny _ _ rfl
            · exact hJny _ _ rfl
        · intro _Jfx hJfx; c0_hfast_nogrp
          · have hfPos : 0 < f.toNat := by omega
            obtain ⟨_, hpsxR, _, _, _, lpsx, _, _, _, _⟩ := hFibRoR (f.toNat - 1) (by omega)
            rw [← b2_sub1_off hfPos 32] at lpsx
            apply vkCad3d_wp_load64 (loadVal_frame hMfr lpsx); c0_hfast_nogrp
            · have hGe := (vkCad3d_bv64_sle_iff hsxR hpsxR).mp hc
              exact hF3.val fun h => by
                have := (h.1.2.2.2.2 f.toNat hfLt).2.2.2.1 hfPos; omega
            · apply hJfx; refine ⟨rfl, fun _ => ?_⟩
              have := mt (vkCad3d_bv64_sle_iff hsxR hpsxR).mpr (by rw [hc]; decide)
              dsimp only [fi]; omega
          · apply hJfx; exact ⟨rfl, fun hfp => by omega⟩
      · rename_i hFdone
        have hfEq : f.toNat = fibers.length := by omega
        have hTk : fibers.take f.toNat = fibers := List.take_of_length_le (by omega)
        rw [hTk] at hTot
        have hTotRes : tot.toNat = res.1.length := by
          dsimp only [res, vkCad3dBuildBase2D]; rw [hTot, hResLen.1]
        exact hF5.val fun h => by have := h.2.2; omega
      · -- End of Loop 1: all fibers valid, `tot.toNat = res.1.length ≤ cap`
        rename_i hFdone; have hfEq : f.toNat = fibers.length := by omega
        have hTk : fibers.take f.toNat = fibers := List.take_of_length_le (by omega)
        rw [hTk] at hTot
        have hTotRes : tot.toNat = res.1.length := by
          dsimp only [res, vkCad3dBuildBase2D]; rw [hTot, hResLen.1]
        have hFibVal : VkCad3dFibersValid fibers := ⟨hNFpos, hNFmax, hNFodd,
          by rw [← hTot]; exact hTotMax, fun k hk => hFprev k (by omega) hk⟩
        have hResFit : res.1.length ≤ capBv.toNat := by omega
        -- Loop 2: construct `base_out` & `samp_out`
        floop_inv
          (inv := fun (f2, b, ()) ml => f2.toNat ≤ fibers.length ∧
            let pre := vkCad3dBuildBase2DAux (fibers.take f2.toNat) 0 0
            b.toNat = pre.1.length ∧ pre.1.length ≤ res.1.length ∧
            (VkCad3dBaseCell2DArrayAt bOutPtr pre.1 ⋆
             VkCad3dBaseCell2DSlots (bOutPtr + BitVec.ofNat 64 (32 * pre.1.length))
               (capBv.toNat - pre.1.length) ⋆
             VkCad3dBaseSample2DArrayAt sOutPtr pre.2 ⋆
             VkCad3dBaseSample2DSlots (sOutPtr + BitVec.ofNat 64 (48 * pre.2.length))
               (capBv.toNat - pre.2.length) ⋆
             VkCad3dWord64Slots nOutPtr 1 ⋆ Eq mR) ml)
          (μ := fun (f2, _, ()) => fibers.length - f2.toNat)
        · fjump
          refine ⟨Nat.zero_le _, rfl, Nat.zero_le _, ?_⟩
          rw [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, vkCad3dBuildBase2DAux,
            VkCad3dBaseCell2DArrayAt, VkCad3dBaseSample2DArrayAt]
          dsimp only [List.length_nil]
          simp only [Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
          fperm hMemEq
        · rename_i ml2 ih2 hf2Le hB2Eq hB2Le hm2; c0_hfast_nogrp
          · have hf2Lt : f2.toNat < fibers.length := by omega
            have hf21 := vkCad3d_bv64_add1_toNat (x := f2)
              (by unfold vkCad3dMaxFibers at hNFmax; omega)
            obtain ⟨yPtr, hsxR, hdx64, hny60, _, lsx, ldx, lyP, lny, hyAt⟩ :=
              hFibRoR f2.toNat hf2Lt
            have hFaddr := vkCad3d_bv64_mul_off fPtr f2 32
            rw [← hFaddr] at lsx ldx lyP lny
            have hFr2 := (fperm% hm2 : (Eq mR ⋆ _) ml2)
            let fi := fibers[f2.toNat]'hf2Lt
            have hFiV := hFibVal.2.2.2.2 f2.toNat hf2Lt
            have hNyM : fi.yVals.length ≤ 256 := hFiV.2.2.2.2.1
            have hDxLe1 : fi.dimX ≤ 1 := by have h := hFiV.2.2.1; dsimp only [fi] at h ⊢; omega
            have hnyMod : fi.yVals.length % 2 ^ 64 = fi.yVals.length := Nat.mod_eq_of_lt (by omega)
            let nPos := 2 * fi.yVals.length + 1
            obtain ⟨hNposMod, hNposBv⟩ := b2_npos_facts hNyM
            let pre := vkCad3dBuildBase2DAux (fibers.take f2.toNat) 0 0
            have hPreLen := b2_aux_len (fibers.take f2.toNat) 0 0
            obtain ⟨hNextB, hNextS, hStepLe⟩ := b2_loop2_next hf2Lt
            apply vkCad3d_wp_load64 (loadVal_frame hFr2 lsx); c0_hfast_nogrp
            apply vkCad3d_wp_load64 (loadVal_frame hFr2 ldx); c0_hfast_nogrp
            apply vkCad3d_wp_load64 (loadVal_frame hFr2 lny); c0_hfast_nogrp
            apply vkCad3d_wp_load64 (loadVal_frame hFr2 lyP); c0_hfast_nogrp
            let mkB (j : Nat) : AtotalBaseCell2DModel :=
              { baseId := pre.1.length + j, dim2 := fi.dimX + (1 - j % 2), stackFirst := 0,
                stackLen := 1, cad2dCell := pre.1.length + j, flags := atotalFlagActive, pad := 0 }
            let mkS (j : Nat) : VkCad3dBaseSample2DModel :=
              { sxQ := fi.sxQ, syQ := vkCad3dFiberSampleY fi.yVals j, q := 2,
                fiberIdx := f2.toNat, yPos := j, dim2 := fi.dimX + (1 - j % 2) }
            floop_inv
              (inv := fun (bJ, j, ()) mlJ => j.toNat ≤ nPos ∧ bJ.toNat = pre.1.length + j.toNat ∧
                (VkCad3dBaseCell2DArrayAt bOutPtr (pre.1 ++ (List.range j.toNat).map mkB) ⋆
                 VkCad3dBaseCell2DSlots
                   (bOutPtr + BitVec.ofNat 64 (32 * (pre.1.length + j.toNat)))
                   (capBv.toNat - (pre.1.length + j.toNat)) ⋆
                 VkCad3dBaseSample2DArrayAt sOutPtr (pre.2 ++ (List.range j.toNat).map mkS) ⋆
                 VkCad3dBaseSample2DSlots
                   (sOutPtr + BitVec.ofNat 64 (48 * (pre.2.length + j.toNat)))
                   (capBv.toNat - (pre.2.length + j.toNat)) ⋆
                 VkCad3dWord64Slots nOutPtr 1 ⋆ Eq mR) mlJ)
              (μ := fun (_, j, ()) => nPos - j.toNat)
            · fjump
              refine ⟨Nat.zero_le _,
                (by rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]; exact hB2Eq), ?_⟩
              simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.range_zero, List.map_nil,
                List.append_nil, Nat.add_zero]
              exact hm2
            · rename_i mlJ ihJ hjLe hBJeq hmJ; c0_hfast_nogrp
              · have hjLt : j.toNat < nPos := by
                  dsimp only [fi] at hNposMod ⊢; rw [hNposMod] at hc; omega
                have hj1 := vkCad3d_bv64_add1_toNat (x := j) (by dsimp only [nPos] at hjLt; omega)
                have hBJ1 := vkCad3d_bv64_add1_toNat (x := bJ) (by
                  have := hStepLe; have := hResFit
                  unfold vkCad3dMaxBase at hCapMax; dsimp only [pre, nPos] at *; omega)
                have hFrJ := (fperm% hmJ : (Eq mR ⋆ _) mlJ)
                have hD2Bv := b2_d2_bv hDxLe1 j
                -- Join after computing `sy`
                apply wp_join_group (ts := [i64]) (P := fun (syBv, ()) mlS => mlJ = mlS ∧
                  syBv = BitVec.ofInt 64 (vkCad3dFiberSampleY fi.yVals j.toNat))
                · rintro _Jsy ⟨_, ⟨⟩⟩ _ ⟨rfl, rfl⟩; dsimp only [Blocks.get_here]
                  obtain ⟨hTrB, hTrD, hf2Bv, hjBv, hLenB, hLenS⟩ :=
                    b2_write_prep (pre := pre) (fi := fi) (f2 := f2) hBJeq hDxLe1
                  have hFitJ : pre.1.length + j.toNat < capBv.toNat := by
                    have := hStepLe; have := hResFit; dsimp only [res, pre, nPos, fi] at *; omega
                  have hCap4k : capBv.toNat ≤ 4096 := hCapMax
                  have hWB := b2_baseCell_write_at (bPtr := bOutPtr) (bBv := bJ)
                    (acc := pre.1 ++ (List.range j.toNat).map mkB) (cap := capBv.toNat)
                    (mkB j.toNat) (by rw [hLenB]; exact hBJeq) (by rw [hLenB]; exact hFitJ)
                    (by dsimp only [mkB]; refine ⟨by omega, by omega, by decide, by decide,
                          by omega, by decide⟩) (by rw [hLenB]; fperm hmJ)
                  have hWS := b2_samp_write_at (sPtr := sOutPtr) (bBv := bJ)
                    (acc := pre.2 ++ (List.range j.toNat).map mkS) (cap := capBv.toNat)
                    (mkS j.toNat) (by rw [hLenS, hPreLen.2]; exact hBJeq)
                    (by rw [hLenS, hPreLen.2]; exact hFitJ)
                    (by dsimp only [mkS]; refine ⟨hsxR,
                          b2_sampleY_inI64 fi.yVals j.toNat (fun t ht => (hFiV.2.2.2.2.2 t ht).1),
                          by decide, f2.isLt, j.isLt, by omega⟩)
                    (by rw [hLenS]; fperm hWB.2.2.2.2.2.2.2)
                  have hWS' := hWS
                  rw [show (mkS j.toNat).fiberIdx = f2.toNat from rfl,
                    show (mkS j.toNat).yPos = j.toNat from rfl, hf2Bv, hjBv] at hWS'
                  c0_hfast_nogrp
                  rw [hTrB]; apply vkCad3d_wp_store32 hWB.1; c0_hfast_nogrp
                  rw [hTrD]; apply vkCad3d_wp_store32 hWB.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store32_arg hWB.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store32_arg hWB.2.2.2.1; c0_hfast_nogrp
                  rw [hTrB]; apply vkCad3d_wp_store32 hWB.2.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store32_arg hWB.2.2.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store64_arg hWB.2.2.2.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store64 hWS'.1; c0_hfast_nogrp; apply vkCad3d_wp_store64 hWS'.2.1
                  c0_hfast_nogrp; apply vkCad3d_wp_store64_arg hWS'.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store64 hWS'.2.2.2.1; c0_hfast_nogrp
                  apply vkCad3d_wp_store64 hWS'.2.2.2.2.1; c0_hfast_nogrp; rw [hD2Bv]
                  apply vkCad3d_wp_store64 hWS'.2.2.2.2.2.1; c0_hfast_nogrp
                  apply ihJ _ _ (by dsimp only; omega); dsimp only; refine ⟨by omega, by omega, ?_⟩
                  rw [hj1, List.range_succ]; have hOut := hWS'.2.2.2.2.2.2
                  rw [hLenB, hLenS, show pre.1.length + j.toNat + 1 = pre.1.length + (j.toNat + 1)
                    by omega, show pre.2.length + j.toNat + 1 = pre.2.length + (j.toNat + 1)
                    by omega] at hOut
                  simp only [List.map_append, List.map_singleton, List.append_assoc] at hOut ⊢
                  fperm hOut
                · intro _Jsy hJsy; c0_hfast_nogrp
                  · have hNyPos : 0 < fi.yVals.length := by dsimp only [fi] at hnyMod ⊢; omega
                    have hSyE := b2_sy_eval_eqs (j := j.toNat) hNyPos
                    apply wp_join_group (ts := [i64]) (P := fun (syBv, ()) mlS => mlJ = mlS ∧
                      syBv = BitVec.ofInt 64 (vkCad3dFiberSampleY fi.yVals j.toNat))
                    · rintro _Jsy1 ⟨_, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      exact hJsy _ _ hP
                    · intro _Jsy1 hJsy1; c0_hfast_nogrp
                      · have hj0 : j.toNat = 0 := by rw [hc]; rfl
                        obtain ⟨_, ly0⟩ := hyAt 0 hNyPos
                        rw [show yPtr + BitVec.ofNat 64 (8 * 0) = yPtr + (0 : BitVec 64) * 8
                          from rfl] at ly0
                        apply vkCad3d_wp_load64 (loadVal_frame hFrJ ly0); c0_hfast_nogrp
                        exact hJsy1 _ _ ⟨rfl, hSyE.1 hj0⟩
                      · have hjNe0 : j.toNat ≠ 0 := fun h0 => hc (BitVec.eq_of_toNat_eq (by omega))
                        apply wp_join_group (ts := [i64]) (P := fun (syBv, ()) mlS => mlJ = mlS ∧
                          syBv = BitVec.ofInt 64 (vkCad3dFiberSampleY fi.yVals j.toNat))
                        · rintro _Jsy2 ⟨_, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]; c0_hfast_nogrp
                          exact hJsy1 _ _ hP
                        · intro _Jsy2 hJsy2; c0_hfast_nogrp
                          · have hjEnd : j.toNat + 1 = 2 * fi.yVals.length + 1 := by
                              have := congrArg BitVec.toNat hc
                              rw [hj1, show (2 : BitVec 64) * BitVec.ofNat 64 fi.yVals.length + 1 =
                                2#64 * BitVec.ofNat 64 fi.yVals.length + 1#64 from rfl,
                                hNposBv] at this; exact this
                            obtain ⟨_, lyL⟩ :=
                              hyAt (fi.yVals.length - 1) (by dsimp only [fi]; omega)
                            have hPosB : 0 < (BitVec.ofNat 64 fi.yVals.length).toNat := by
                              rw [vkCad3d_bv64_ofNat_toNat (by omega)]; exact hNyPos
                            have hSubB := b2_sub1_off (p := yPtr) hPosB 8
                            rw [vkCad3d_bv64_ofNat_toNat (by omega)] at hSubB; rw [← hSubB] at lyL
                            apply vkCad3d_wp_load64 (loadVal_frame hFrJ lyL); c0_hfast_nogrp
                            exact hJsy2 _ _ ⟨rfl, hSyE.2.1 hjNe0 hjEnd⟩
                          · have hjNotEnd : j.toNat + 1 ≠ 2 * fi.yVals.length + 1 := fun hE =>
                              hc (BitVec.eq_of_toNat_eq (by
                                rw [hj1, show (2 : BitVec 64) * BitVec.ofNat 64 fi.yVals.length + 1
                                  = 2#64 * BitVec.ofNat 64 fi.yVals.length + 1#64 from rfl,
                                  hNposBv]; exact hE))
                            apply wp_join_group (ts := [i64]) (P := fun (syBv, ()) mlS =>
                              mlJ = mlS ∧
                              syBv = BitVec.ofInt 64 (vkCad3dFiberSampleY fi.yVals j.toNat))
                            · rintro _Jsy3 ⟨_, ⟨⟩⟩ _ hP; dsimp only [Blocks.get_here]
                              c0_hfast_nogrp; exact hJsy2 _ _ hP
                            · intro _Jsy3 hJsy3; c0_hfast_nogrp
                              · rw [show (1 : BitVec 64) = 1#64 from rfl, b2_bv64_and1_eq] at hc
                                have hjOdd : j.toNat % 2 = 1 := by
                                  have := congrArg BitVec.toNat hc
                                  rw [vkCad3d_bv64_ofNat_toNat (by omega)] at this; exact this
                                have hHalf : j.toNat / 2 < fi.yVals.length := by
                                  dsimp only [nPos] at hjLt; omega
                                obtain ⟨_, lyH⟩ := hyAt (j.toNat / 2) hHalf
                                rw [show yPtr + BitVec.ofNat 64 (8 * (j.toNat / 2)) =
                                  yPtr + (j >>> (1 : Nat)) * 8#64 by
                                    rw [vkCad3d_bv64_mul_off, b2_bv64_shr1_toNat]] at lyH
                                apply vkCad3d_wp_load64 (loadVal_frame hFrJ lyH); c0_hfast_nogrp
                                exact hJsy3 _ _ ⟨rfl, hSyE.2.2.1 hjNe0 hjNotEnd hjOdd hHalf⟩
                              · rw [show (1 : BitVec 64) = 1#64 from rfl, b2_bv64_and1_eq] at hc
                                have hjEv : j.toNat % 2 ≠ 1 := fun h1 => hc (by rw [h1])
                                have hIdx1 : j.toNat / 2 < fi.yVals.length := by
                                  dsimp only [nPos] at hjLt; omega
                                have hIdx0 : j.toNat / 2 - 1 < fi.yVals.length := by omega
                                obtain ⟨hAddr0, hAddr1⟩ := b2_shr1_sub1_offs (yPtr := yPtr)
                                  (j := j) (by omega)
                                obtain ⟨_, ly0⟩ := hyAt (j.toNat / 2 - 1) hIdx0
                                obtain ⟨_, ly1⟩ := hyAt (j.toNat / 2) hIdx1
                                rw [← hAddr0] at ly0; rw [← hAddr1] at ly1
                                apply vkCad3d_wp_load64 (loadVal_frame hFrJ ly0); c0_hfast_nogrp
                                apply vkCad3d_wp_load64 (loadVal_frame hFrJ ly1); c0_hfast_nogrp
                                exact hJsy3 _ _ ⟨rfl, hSyE.2.2.2 hjNe0 hjNotEnd hjEv hIdx0 hIdx1⟩
                  · have hNy0 : fi.yVals.length = 0 := by dsimp only [fi] at hnyMod ⊢; omega
                    exact hJsy _ _ ⟨rfl, by
                      unfold vkCad3dFiberSampleY; simp only [hNy0, ↓reduceIte]; rfl⟩
              · have hjEq : j.toNat = nPos := by
                  dsimp only [nPos, fi] at hjLe hNposMod ⊢; rw [hNposMod] at hc; omega
                apply ih2 _ _ (by dsimp only; omega); dsimp only
                rw [hf21, hNextB, hNextS, show (pre.1 ++ (List.range nPos).map mkB).length =
                  pre.1.length + nPos by simp,
                  show (pre.2 ++ (List.range nPos).map mkS).length = pre.2.length + nPos by simp]
                rw [hjEq] at hBJeq hmJ; exact ⟨by omega, hBJeq, hStepLe, hmJ⟩
          · -- End of Loop 2: write `*out_n_base = b` and return 1
            have hf2Eq : f2.toNat = fibers.length := by omega
            rw [hf2Eq, List.take_length] at hB2Eq hm2
            have hBres : b = BitVec.ofNat 64 res.1.length := BitVec.eq_of_toNat_eq (by
              rw [hB2Eq, vkCad3d_bv64_ofNat_toNat
                (by unfold vkCad3dMaxBase at hCapMax; dsimp only [res] at hResFit ⊢; omega)]; rfl)
            obtain ⟨stN, hmOut⟩ := vkCad3d_word64Slots_one_store b
              (fperm% hm2 : (VkCad3dWord64Slots nOutPtr 1 ⋆ _) ml2)
            apply vkCad3d_wp_store64 stN; c0_hfast_nogrp; rw [hBres] at hmOut
            have hmFin := vkCad3d_sep_eq_weaken (fperm% hmOut :
              ((VkCad3dBaseCell2DArrayAt bOutPtr res.1 ⋆
                VkCad3dBaseCell2DSlots (bOutPtr + BitVec.ofNat 64 (32 * res.1.length))
                  (capBv.toNat - res.1.length) ⋆ VkCad3dBaseSample2DArrayAt sOutPtr res.2 ⋆
                VkCad3dBaseSample2DSlots (sOutPtr + BitVec.ofNat 64 (48 * res.2.length))
                  (capBv.toNat - res.2.length) ⋆
                cell64 nOutPtr (BitVec.ofNat 64 res.1.length)) ⋆ Eq mR) _) hRm
            dsimp only; rw [hBres]
            exact hHold.val 1#64 _ (Or.inl rfl) ⟨fun _ => ⟨hFibVal, hCapMax, hResFit⟩, fun _ => rfl⟩
              (fun _ => by fperm hmFin) (fun h => absurd rfl h)

#assert_std3 vkCad3d_build_base_2d_wp

end LeanQbe.T.Examples.BRep.Proofs
