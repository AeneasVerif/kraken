/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Spec.VKernelCad3D
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.VKernelCad3DAutonomousCoreWp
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
# VKernelCad3DAutonomousZStackWp — Tier-1 WP Proof for Function `29` (`solve_z_stack_autonomous`)

100% Tier-1 full functional `Γ`-parametric FrameCalc V2.10 (`framecalc.check true`,
`framecalc.foldPk true`, `<= std3`, `0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`)
total-correctness WP proof for `brep_vkcad3d_solve_z_stack_autonomous`, including fail-closed
`BREP_ERR_DEGENERATE (3)` rejection of tori & tilted cones (`dim2 >= 2`).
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

/-! ## 1. Pure List & Separation-Logic Helpers for `solve_z_stack_autonomous` -/

private theorem zs_insertDown_len (xs : List VkCad3dZRootModel) (j : Nat) :
    (vkCad3dInsertDownZRoot xs j).length = xs.length := by
  induction j generalizing xs with
  | zero => rfl
  | succ k ih =>
    unfold vkCad3dInsertDownZRoot; dsimp only; split
    · rw [ih, List.length_set, List.length_set]
    · rfl

private theorem zs_sortZAux_len (xs : List VkCad3dZRootModel) (i rem : Nat) :
    (vkCad3dSortZRootsAux xs i rem).length = xs.length := by
  induction rem generalizing xs i with
  | zero => rfl
  | succ r ih => unfold vkCad3dSortZRootsAux; rw [ih, zs_insertDown_len]

private theorem zs_sortZ_len (xs : List VkCad3dZRootModel) :
    (vkCad3dSortZRoots xs).length = xs.length := by
  unfold vkCad3dSortZRoots; split
  · rfl
  · exact zs_sortZAux_len xs 1 (xs.length - 1)

private theorem zs_insertDown_swap (xs : List VkCad3dZRootModel) (j : Nat)
    (hpos : 0 < j) (hlt : j < xs.length)
    (hval : (xs[j]'hlt).zVal < (xs[j - 1]'(by omega)).zVal) :
    vkCad3dInsertDownZRoot xs j =
      vkCad3dInsertDownZRoot ((xs.set (j - 1) (xs[j]'hlt)).set j (xs[j - 1]'(by omega)))
        (j - 1) := by
  have hEq : j = (j - 1) + 1 := by omega
  have hUnf : vkCad3dInsertDownZRoot xs ((j - 1) + 1) =
      if (xs.getD ((j - 1) + 1) default).zVal < (xs.getD (j - 1) default).zVal then
        vkCad3dInsertDownZRoot
          ((xs.set (j - 1) (xs.getD ((j - 1) + 1) default)).set ((j - 1) + 1)
            (xs.getD (j - 1) default))
          (j - 1)
      else xs := rfl
  conv => lhs; rw [hEq]
  rw [hUnf]
  rw [← hEq]
  have hG1 : xs.getD (j - 1) default = xs[j - 1]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have hG2 : xs.getD j default = xs[j]'hlt := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl
  rw [hG1, hG2]; simp only [hval, ↓reduceIte]

private theorem zs_insertDown_done (curJ : List VkCad3dZRootModel) (j : Nat)
    (hjPos : 0 < j) (hjLt : j < curJ.length)
    (hNotLt : ¬ (curJ[j]'hjLt).zVal < (curJ[j - 1]'(by omega)).zVal) :
    vkCad3dInsertDownZRoot curJ j = curJ := by
  have hEqJ : j = (j - 1) + 1 := by omega
  have hUnf : vkCad3dInsertDownZRoot curJ ((j - 1) + 1) =
      if (curJ.getD ((j - 1) + 1) default).zVal < (curJ.getD (j - 1) default).zVal then
        vkCad3dInsertDownZRoot
          ((curJ.set (j - 1) (curJ.getD ((j - 1) + 1) default)).set ((j - 1) + 1)
            (curJ.getD (j - 1) default))
          (j - 1)
      else curJ := rfl
  rw [hEqJ, hUnf, ← hEqJ]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega : j - 1 < curJ.length),
    List.getElem?_eq_getElem hjLt, Option.getD_some, hNotLt, ↓reduceIte]

private theorem zs_swap_load_cs {zOutPtr jBv : BitVec 64} {curJ : List VkCad3dZRootModel}
    {R : Mem 64 → Prop} {mI : Mem 64}
    (hjPos : 0 < jBv.toNat) (hjLt : jBv.toNat < curJ.length)
    (hjSub1 : (jBv - 1#64).toNat = jBv.toNat - 1)
    (hmI : (VkCad3dZRootArrayAt zOutPtr curJ ⋆ R) mI) :
    loadVal (storeMem mI i64 (zOutPtr + (jBv - 1#64) * 16#64)
        (BitVec.ofInt 64 (curJ[jBv.toNat]'hjLt).zVal)) i64
      (zOutPtr + jBv * 16#64 + 8#64) =
      some (BitVec.ofNat 64 (curJ[jBv.toNat]'hjLt).surfId) := by
  have hP1 : zOutPtr + (jBv - 1#64) * 16#64 = zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat - 1)) := by
    rw [vkCad3d_bv64_mul_off, hjSub1]
  have hP2 : zOutPtr + jBv * 16#64 = zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) :=
    vkCad3d_bv64_mul_off zOutPtr jBv 16
  rw [vkCad3d_zArr_focus hjLt] at hmI
  have hEqTake : jBv.toNat - 1 < (curJ.take jBv.toNat).length := by simp; omega
  rw [vkCad3d_zArr_focus hEqTake] at hmI
  obtain ⟨mA, mB, uA, dA, ⟨_, _, hCP⟩, hRestP⟩ := sep_iff.mp (fperm% hmI :
    (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat - 1))) _ ⋆ _) mI)
  obtain ⟨_, hSt0'⟩ := store_cell64 (BitVec.ofInt 64 (curJ[jBv.toNat]'hjLt).zVal)
    (fperm% (sep_iff.mpr ⟨mA, mB, uA, dA, hCP, hRestP⟩) :
      (cell64 (zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat - 1))) _ ⋆ _) mI)
  rw [hP1, hP2]
  obtain ⟨mC, mD, uC, dC, ⟨_, _, hCC⟩, hRestC⟩ := sep_iff.mp (fperm% hSt0' :
    (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat))
      (curJ[jBv.toNat]'hjLt) ⋆ _) _)
  exact loadVal_cell64 (fperm% (sep_iff.mpr ⟨mC, mD, uC, dC, hCC, hRestC⟩) :
    (cell64 (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) + 8#64) _ ⋆ _) _)

private theorem zs_dedup_gap_mem {zOutPtr : BitVec 64} {acc rest : List VkCad3dZRootModel}
    {cur : VkCad3dZRootModel} {w j : Nat} {R : Mem 64 → Prop} {mD : Mem 64}
    (hwLe : w ≤ j)
    (hmD : (VkCad3dZRootArrayAt zOutPtr acc ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * w)) (j - w) ⋆
      (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * j)) cur ⋆
       VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * (j + 1))) rest) ⋆ R) mD) :
    (VkCad3dZRootArrayAt zOutPtr acc ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * w)) (j + 1 - w) ⋆
      VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * (j + 1))) rest ⋆ R) mD := by
  obtain ⟨m1, m2, hu, hdj, hAtCur, hRestCur⟩ := sep_iff.mp (fperm% hmD :
    (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * j)) cur ⋆ _) mD)
  have hSlot1 : VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * j)) 1 m1 := by
    simp only [VkCad3dZRootSlots]; have hSl := vkCad3d_zroot_to_slot _ _ _ hAtCur; fperm hSl
  have h1 : (VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * j)) 1 ⋆
      (VkCad3dZRootArrayAt zOutPtr acc ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * w)) (j - w) ⋆
       VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * (j + 1))) rest ⋆ R)) mD := by
    have := sep_iff.mpr ⟨m1, m2, hu, hdj, hSlot1, hRestCur⟩; fperm this
  have hJoin := vkCad3d_zSlots_add (zOutPtr + BitVec.ofNat 64 (16 * w)) (j - w) 1
  have hPtrJ : zOutPtr + BitVec.ofNat 64 (16 * w) + BitVec.ofNat 64 (16 * (j - w)) =
      zOutPtr + BitVec.ofNat 64 (16 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le hwLe]
  rw [hPtrJ, show j - w + 1 = j + 1 - w by omega] at hJoin
  rw [hJoin]; fperm h1

private theorem zs_dedup_load_cs {zOutPtr wBv jBv : BitVec 64}
    {acc rest : List VkCad3dZRootModel} {cur : VkCad3dZRootModel}
    {R : Mem 64 → Prop} {mD : Mem 64} (hwLe : wBv.toNat ≤ jBv.toNat)
    (hmD : (VkCad3dZRootArrayAt zOutPtr acc ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * wBv.toNat)) (jBv.toNat - wBv.toNat) ⋆
      (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat)) cur ⋆
       VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat + 1))) rest) ⋆ R) mD) :
    loadVal (storeMem mD i64 (zOutPtr + wBv * 16#64) (BitVec.ofInt 64 cur.zVal)) i64
      (zOutPtr + jBv * 16#64 + 8#64) = some (BitVec.ofNat 64 cur.surfId) := by
  have hPCur : zOutPtr + jBv * 16#64 = zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) :=
    vkCad3d_bv64_mul_off zOutPtr jBv 16
  by_cases hwEqJ : wBv.toNat = jBv.toNat
  · have hSame : zOutPtr + wBv * 16#64 = zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) := by
      rw [vkCad3d_bv64_mul_off, hwEqJ]
    obtain ⟨m1, m2, hu, hdj, ⟨_, _, hCCur⟩, hRestCur⟩ := sep_iff.mp (fperm% hmD :
      (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat)) cur ⋆ _) mD)
    rw [hSame, hPCur]
    obtain ⟨_, hSt0⟩ := store_cell64 (BitVec.ofInt 64 cur.zVal)
      (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hCCur, hRestCur⟩) :
        (cell64 (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat)) _ ⋆ _) mD)
    exact loadVal_cell64 (fperm% hSt0 :
      (cell64 (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) + 8#64) _ ⋆ _) _)
  · have hRem : jBv.toNat - wBv.toNat = (jBv.toNat - wBv.toNat - 1) + 1 := by omega
    have hP2' : zOutPtr + wBv * 16#64 = zOutPtr + BitVec.ofNat 64 (16 * wBv.toNat) :=
      vkCad3d_bv64_mul_off zOutPtr wBv 16
    rw [hRem] at hmD
    simp only [VkCad3dZRootSlots, VkCad3dWord64Slots] at hmD
    obtain ⟨ma, mb, ua, da, ⟨_, hCa⟩, hRestA⟩ := sep_iff.mp (fperm% hmD :
      ((fun mx => ∃ v, cell64 (zOutPtr + BitVec.ofNat 64 (16 * wBv.toNat)) v mx) ⋆ _) mD)
    obtain ⟨_, hSt0⟩ := store_cell64 (BitVec.ofInt 64 cur.zVal)
      (sep_iff.mpr ⟨ma, mb, ua, da, hCa, hRestA⟩)
    rw [hP2', hPCur]
    obtain ⟨mc, md, uc, dc, ⟨_, _, hCc⟩, hRestC⟩ := sep_iff.mp (fperm% hSt0 :
      (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat)) cur ⋆ _) _)
    exact loadVal_cell64 (fperm% (sep_iff.mpr ⟨mc, md, uc, dc, hCc, hRestC⟩) :
      (cell64 (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) + 8#64) _ ⋆ _) _)

private theorem zs_dedup_step_ne (acc rest : List VkCad3dZRootModel) (cur last : VkCad3dZRootModel)
    (hLast : acc.getLast? = some last) (hNe : last.zVal ≠ cur.zVal) :
    vkCad3dDedupZRootsAux acc (cur :: rest) = vkCad3dDedupZRootsAux (acc ++ [cur]) rest := by
  change (match acc.getLast? with
    | none => vkCad3dDedupZRootsAux [cur] rest
    | some l => if l.zVal = cur.zVal then vkCad3dDedupZRootsAux acc rest
      else vkCad3dDedupZRootsAux (acc ++ [cur]) rest) = _
  rw [hLast]; dsimp only; simp only [hNe, ↓reduceIte]

private theorem zs_dedup_step_eq (acc rest : List VkCad3dZRootModel) (cur last : VkCad3dZRootModel)
    (hLast : acc.getLast? = some last) (hEq : last.zVal = cur.zVal) :
    vkCad3dDedupZRootsAux acc (cur :: rest) = vkCad3dDedupZRootsAux acc rest := by
  change (match acc.getLast? with
    | none => vkCad3dDedupZRootsAux [cur] rest
    | some l => if l.zVal = cur.zVal then vkCad3dDedupZRootsAux acc rest
      else vkCad3dDedupZRootsAux (acc ++ [cur]) rest) = _
  rw [hLast]; dsimp only; simp only [hEq, ↓reduceIte]

private theorem zs_dedup_merge_slots {zOutPtr outNrPtr : BitVec 64}
    {acc : List VkCad3dZRootModel} {nAll zCap : Nat} {R : Mem 64 → Prop} {mD : Mem 64}
    (hwLe : acc.length ≤ nAll) (hnLe : nAll ≤ zCap)
    (hmD : (VkCad3dZRootArrayAt zOutPtr acc ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length)) (nAll - acc.length) ⋆
      VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * nAll)) [] ⋆
      (VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * nAll)) (zCap - nAll) ⋆
       VkCad3dWord64Slots outNrPtr 1 ⋆ R)) mD) :
    (VkCad3dZRootArrayAt zOutPtr acc ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length)) (zCap - acc.length) ⋆
      (VkCad3dWord64Slots outNrPtr 1 ⋆ R)) mD := by
  simp only [VkCad3dZRootArrayAt] at hmD
  have hJoin := vkCad3d_zSlots_add
    (zOutPtr + BitVec.ofNat 64 (16 * acc.length)) (nAll - acc.length) (zCap - nAll)
  have hPtrA : zOutPtr + BitVec.ofNat 64 (16 * acc.length) +
      BitVec.ofNat 64 (16 * (nAll - acc.length)) = zOutPtr + BitVec.ofNat 64 (16 * nAll) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, ← Nat.mul_add, Nat.add_sub_of_le hwLe]
  rw [hPtrA, show nAll - acc.length + (zCap - nAll) = zCap - acc.length by omega] at hJoin
  have hm1' : (VkCad3dZRootArrayAt zOutPtr acc ⋆
      (VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * acc.length)) (nAll - acc.length) ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * nAll)) (zCap - nAll)) ⋆
      (VkCad3dWord64Slots outNrPtr 1 ⋆ R)) mD := by fperm hmD
  rw [← hJoin] at hm1'; exact hm1'

private theorem zs_col_spec {solPtr zOutPtr zCapBv outNrPtr curNBv : BitVec 64}
    {sol : VkabSolidDescModel} {pref : List VkCad3dZRootModel} {sx sy : Int}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hNsM : sol.surfs.length ≤ vkCad3dMaxSurfsProj) (hNnM : sol.nodes.length ≤ vkabMaxNodes)
    (hSurfs : ∀ s ∈ sol.surfs, VkabSurfValid s ∧ s.surfId < 2 ^ 32)
    (hSlabs : ∀ nd ∈ sol.nodes, nd.op = vkabCsgLeaf → nd.hasSlab = 1 →
      vkCad3dInSlab nd.zLo ∧ vkCad3dInSlab nd.zHi)
    (hSxRg : vkCad3dInI64 sx) (hSyRg : vkCad3dInI64 sy)
    (hSxLo : -(32768 : Int) ≤ sx) (hSxHi : sx ≤ 32768)
    (hSyLo : -(32768 : Int) ≤ sy) (hSyHi : sy ≤ 32768)
    (hCur : curNBv.toNat = pref.length) (hPrefLe : pref.length ≤ zCapBv.toNat)
    (hCap59 : zCapBv.toNat < 2 ^ 59)
    (hm : (VkCad3dZRootArrayAt zOutPtr pref ⋆
      VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * pref.length))
        (zCapBv.toNat - pref.length) ⋆ VkCad3dWord64Slots outNrPtr 1 ⋆ R) m)
    (hRo : ∀ mx P, (P ⋆ R) mx → VkCad3dSolidDescRoAt solPtr sol mx) :
    let supp := vkCad3dAutoSolidSupported sol = true
    let zs := vkCad3dCollectCellZ sol sx sy
    vkCad3dCollectCellZSpec
      (solPtr, BitVec.ofInt 64 sx, BitVec.ofInt 64 sy, zOutPtr, zCapBv, curNBv, ()) m
      (fun (rc, ()) m1 =>
        (¬ supp → rc = 18446744073709551614#64 ∧ m1 = m) ∧
        (supp → pref.length + zs.length ≤ zCapBv.toNat →
          rc = BitVec.ofNat 64 (pref.length + zs.length) ∧
          (VkCad3dZRootArrayAt zOutPtr (pref ++ zs) ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * (pref.length + zs.length)))
             (zCapBv.toNat - (pref.length + zs.length)) ⋆
           VkCad3dWord64Slots outNrPtr 1 ⋆ R) m1) ∧
        (supp → zCapBv.toNat < pref.length + zs.length →
          rc = 18446744073709551615#64 ∧
          (VkCad3dZRootSlots zOutPtr zCapBv.toNat ⋆
           VkCad3dWord64Slots outNrPtr 1 ⋆ R) m1))
      (fun _ _ _ _ => False) := by
  refine ⟨sol, pref, VkCad3dWord64Slots outNrPtr 1 ⋆ R, hNsM, hNnM, hSurfs, hSlabs,
    by rw [vkCad3d_bv64_ofInt_toInt hSxRg]; exact hSxLo,
    by rw [vkCad3d_bv64_ofInt_toInt hSxRg]; exact hSxHi,
    by rw [vkCad3d_bv64_ofInt_toInt hSyRg]; exact hSyLo,
    by rw [vkCad3d_bv64_ofInt_toInt hSyRg]; exact hSyHi,
    hCur, hPrefLe, hCap59, by fperm hm,
    fun mx P hP => hRo mx (P ⋆ VkCad3dWord64Slots outNrPtr 1) (by fperm hP), fun rc m1 => ?_⟩
  rw [vkCad3d_bv64_ofInt_toInt hSxRg, vkCad3d_bv64_ofInt_toInt hSyRg]
  exact ⟨fun hns hrc hm1 => ⟨fun _ => ⟨hrc, hm1⟩, fun hs _ => absurd hs hns,
      fun hs _ => absurd hs hns⟩,
    fun hs hle hrc hm1 => ⟨fun hns => absurd hs hns, fun _ _ => ⟨hrc, by fperm hm1⟩,
      fun _ hgt => by omega⟩,
    fun hs hgt hrc hm1 => ⟨fun hns => absurd hs hns, fun _ hle => by omega,
      fun _ _ => ⟨hrc, by fperm hm1⟩⟩⟩

private theorem zs_not_sentinels {n cap : Nat} (hCap59 : cap < 2 ^ 59) (hle : n ≤ cap) :
    BitVec.ofNat 64 n ≠ 18446744073709551614#64 ∧
    BitVec.ofNat 64 n ≠ 18446744073709551615#64 := by
  have h14 : (18446744073709551614#64 : BitVec 64).toNat = 18446744073709551614 := rfl
  have h15 : (18446744073709551615#64 : BitVec 64).toNat = 18446744073709551615 := rfl
  constructor <;> intro h <;> have h1 := congrArg BitVec.toNat h <;>
    rw [vkCad3d_bv64_ofNat_toNat (by omega : n < 2 ^ 64)] at h1 <;> omega

private theorem zs_ne0_of_pos {n : Nat} (h0 : 0 < n) (h64 : n < 2 ^ 64)
    (hc : BitVec.ofNat 64 n = 0#64) : False :=
  Nat.ne_of_gt h0 (by have := congrArg BitVec.toNat hc; rwa [vkCad3d_bv64_ofNat_toNat h64] at this)

private theorem zs_not_gt_of_le {n b : Nat} (hle : n ≤ b) (h64 : n < 2 ^ 64)
    (hc : b < n % 2 ^ 64) : False := by
  rw [Nat.mod_eq_of_lt h64] at hc; omega

private theorem zs_dedup_init {zOutPtr : BitVec 64} {sorted resRoots : List VkCad3dZRootModel}
    {RRem : Mem 64 → Prop} {mO : Mem 64}
    (hPos : 0 < sorted.length) (hRes : resRoots = vkCad3dDedupZRootsAux [] sorted)
    (hmO : (VkCad3dZRootArrayAt zOutPtr sorted ⋆ RRem) mO) :
    ∃ s0 : VkCad3dZRootModel,
      vkCad3dDedupZRootsAux [s0] (sorted.drop 1) = resRoots ∧
      (VkCad3dZRootArrayAt zOutPtr [s0] ⋆
       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * 1)) 0 ⋆
       VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * 1)) (sorted.drop 1) ⋆ RRem) mO := by
  cases hs : sorted with
  | nil => rw [hs] at hPos; simp at hPos
  | cons s0 st =>
    refine ⟨s0, by rw [hRes, hs]; rfl, ?_⟩
    rw [hs] at hmO; simp only [List.drop_succ_cons, List.drop_zero, VkCad3dZRootArrayAt,
      VkCad3dZRootSlots] at hmO ⊢; fperm hmO

private theorem zs_dedup_load_cur {zOutPtr jBv : BitVec 64} {cur : VkCad3dZRootModel}
    {R : Mem 64 → Prop} {mD : Mem 64}
    (hm : (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat)) cur ⋆ R) mD) :
    vkCad3dInI64 cur.zVal ∧ cur.surfId < 2 ^ 64 ∧
    loadVal mD i64 (zOutPtr + jBv * 16#64) = some (BitVec.ofInt 64 cur.zVal) := by
  obtain ⟨m1, m2, hu, hdj, ⟨hZ, hS, hC⟩, hR⟩ := sep_iff.mp hm
  refine ⟨hZ, hS, ?_⟩
  rw [vkCad3d_bv64_mul_off]
  exact loadVal_cell64 (fperm% (sep_iff.mpr ⟨m1, m2, hu, hdj, hC, hR⟩) :
    (cell64 (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat)) _ ⋆ _) mD)

private theorem zs_decode_col {rc : BitVec 64} {n cap : Nat} {supp : Prop} {P1 P2 P3 : Prop}
    (hCap59 : cap < 2 ^ 59)
    (hU : ¬ supp → rc = 18446744073709551614#64 ∧ P1)
    (hO : supp → n ≤ cap → rc = BitVec.ofNat 64 n ∧ P2)
    (hV : supp → cap < n → rc = 18446744073709551615#64 ∧ P3) :
    (rc = 18446744073709551614#64 → ¬ supp ∧ P1) ∧
    (rc = 18446744073709551615#64 → supp ∧ cap < n ∧ P3) ∧
    (rc ≠ 18446744073709551614#64 → rc ≠ 18446744073709551615#64 →
      supp ∧ n ≤ cap ∧ rc = BitVec.ofNat 64 n ∧ P2) := by
  refine ⟨fun h14 => ?_, fun h15 => ?_, fun hne14 hne15 => ?_⟩
  · have hns : ¬ supp := fun hs => by
      by_cases hle : n ≤ cap
      · exact (zs_not_sentinels hCap59 hle).1 ((hO hs hle).1 ▸ h14)
      · have h := (hV hs (by omega)).1; rw [h] at h14; cases h14
    exact ⟨hns, (hU hns).2⟩
  · have hs : supp := Classical.byContradiction fun hns => by
      have h := (hU hns).1; rw [h] at h15; cases h15
    have hgt : cap < n := Classical.byContradiction fun hle =>
      (zs_not_sentinels hCap59 (by omega)).2 ((hO hs (by omega)).1 ▸ h15)
    exact ⟨hs, hgt, (hV hs hgt).2⟩
  · have hs : supp := Classical.byContradiction fun hns => hne14 (hU hns).1
    have hle : n ≤ cap := Classical.byContradiction fun hgt => hne15 (hV hs (by omega)).1
    exact ⟨hs, hle, (hO hs hle).1, (hO hs hle).2⟩

/-! ## 2. Function `29`: `vkCad3d_solve_z_stack_autonomous_wp` -/

/-- 29. `brep_vkcad3d_solve_z_stack_autonomous`: total-correctness Stage-3 z-stack solver
(fail-closed `BREP_ERR_DEGENERATE (3)` on tori & tilted cones for `dim2 >= 2`). -/
public theorem vkCad3d_solve_z_stack_autonomous_wp (Γ : Env)
    (hColZ : Γ.Has "brep_vkcad3d_collect_cell_z" vkCad3dCollectCellZSpec) :
    ∀ xs m Q X, vkCad3dSolveZStackAutoSpec xs m Q X →
      Func.wp Γ brep_vkcad3d_solve_z_stack_autonomous.body xs m Q X := by
  dsimp only [brep_vkcad3d_solve_z_stack_autonomous, vkCad3dSolveZStackAutoSpec]
  rintro ⟨saPtr, sbPtr, sampPtr, zOutPtr, zCapBv, outNrPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ3⟩ |
     ⟨hSaNe, hSbNe, hSmNe, hOutNe, solA, solB, sm, R, hZPtrNe, hCap59,
      hNsA0, hNsAM, hNsB0, hNsBM, hNnA0, hNnAM, hNnB0, hNnBM, hSurfsA, hSurfsB,
      hSlabsA, hSlabsB, hQ2, hSxLo, hSxHi, hSyLo, hSyHi, hm0, hRo, hQ⟩)
  · dsimp only at hNull hQ3
    unfold Func.wp brep_vkcad3d_solve_z_stack_autonomous_body; c0_hfast_nogrp
    · exact hQ3
    · exact hQ3
    · exact hQ3
    · exact hQ3
    · rcases hNull with rfl | rfl | rfl | rfl <;> exact absurd rfl ‹_›
  · dsimp only at *
    let zCap := zCapBv.toNat
    let supp := vkCad3dAutoSolidSupported solA = true ∧ vkCad3dAutoSolidSupported solB = true
    let rawZ := if sm.dim2 < 2 then []
      else vkCad3dCollectCellZ solA sm.sxQ sm.syQ ++ vkCad3dCollectCellZ solB sm.sxQ sm.syQ
    let res := vkCad3dSolveZStackAuto solA solB sm
    have hQ' : VkCad3dHold (∀ (rc : BitVec 64) (m' : Mem 64),
        (rc = 1#64 ∨ rc = 3#64 ∨ rc = 5#64) →
        (rc = 1#64 ↔ (sm.dim2 < 2 ∨ supp) ∧ rawZ.length ≤ zCap ∧
          res.roots.length ≤ vkCad3dMaxZRoots) →
        (¬ (sm.dim2 < 2) → ¬ supp →
          (vkCad3dAutoSolidSupported solA = true →
            (vkCad3dCollectCellZ solA sm.sxQ sm.syQ).length ≤ zCap) → rc = 3#64) →
        (rc = 1#64 →
          (VkCad3dZRootArrayAt zOutPtr res.roots ⋆
           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * res.roots.length))
             (zCap - res.roots.length) ⋆
           cell64 outNrPtr (BitVec.ofNat 64 res.roots.length) ⋆ R) m') →
        (rc ≠ 1#64 →
          (VkCad3dZRootSlots zOutPtr zCap ⋆ VkCad3dWord64Slots outNrPtr 1 ⋆ R) m') →
        Q (rc, ()) m') := ⟨hQ⟩
    clear hQ
    obtain ⟨hRoA, hRoB, hRoSm⟩ := hRo m _ (fperm% hm0 : (_ ⋆ R) m)
    obtain ⟨sPA, nPA, hsPANe, hnPANe, _, _, lSPA, lNsA, lNPA, lNnA, _, _⟩ := hRoA
    obtain ⟨sPB, nPB, hsPBNe, hnPBNe, _, _, lSPB, lNsB, lNPB, lNnB, _, _⟩ := hRoB
    obtain ⟨hSxRg, hSyRg, _, _, _, hDim64, lSx, lSy, lSq, _, _, lDim⟩ := hRoSm
    have hSxShift : ((BitVec.ofInt 64 sm.sxQ).toNat + 32768) % 2 ^ 64 ≤ 65536 :=
      (vkCad3d_bv64_shift_le_iff hSxRg (B := 32768) (by decide)).mpr ⟨hSxLo, hSxHi⟩
    have hSyShift : ((BitVec.ofInt 64 sm.syQ).toNat + 32768) % 2 ^ 64 ≤ 65536 :=
      (vkCad3d_bv64_shift_le_iff hSyRg (B := 32768) (by decide)).mpr ⟨hSyLo, hSyHi⟩
    unfold Func.wp brep_vkcad3d_solve_z_stack_autonomous_body; c0_hfast_nogrp
    · exact absurd hc hSaNe
    · exact absurd hc hSbNe
    · exact absurd hc hSmNe
    · exact absurd hc hOutNe
    apply vkCad3d_wp_load64 lSPA; c0_hfast_nogrp; · exact absurd hc hsPANe
    apply vkCad3d_wp_load64 lNPA; c0_hfast_nogrp; · exact absurd hc hnPANe
    apply vkCad3d_wp_load64 lSPB; c0_hfast_nogrp; · exact absurd hc hsPBNe
    apply vkCad3d_wp_load64 lNPB; c0_hfast_nogrp; · exact absurd hc hnPBNe
    apply wp_join_group (ts := []) (P := fun () m1 => m = m1)
    · rintro _Jcap ⟨⟩ m1 rfl; dsimp only [Blocks.get_here]
      have h64N : (64 : BitVec 64).toNat = 64 := rfl
      have h256N : (256 : BitVec 64).toNat = 256 := rfl
      have h2N : (2 : BitVec 64).toNat = 2 := rfl
      have h32kN : (32768 : BitVec 64).toNat = 32768 := rfl
      have h64kN : (65536 : BitVec 64).toNat = 65536 := rfl
      apply vkCad3d_wp_load64 lNsA; c0_hfast_nogrp; · exact (zs_ne0_of_pos hNsA0 (by omega) hc).elim
      apply vkCad3d_wp_load64 lNsA; c0_hfast_nogrp
      · exact (zs_not_gt_of_le (b := 64) hNsAM (by omega) hc).elim
      apply vkCad3d_wp_load64 lNsB; c0_hfast_nogrp; · exact (zs_ne0_of_pos hNsB0 (by omega) hc).elim
      apply vkCad3d_wp_load64 lNsB; c0_hfast_nogrp
      · exact (zs_not_gt_of_le (b := 64) hNsBM (by omega) hc).elim
      apply vkCad3d_wp_load64 lNnA; c0_hfast_nogrp; · exact (zs_ne0_of_pos hNnA0 (by omega) hc).elim
      apply vkCad3d_wp_load64 lNnA; c0_hfast_nogrp
      · exact (zs_not_gt_of_le (b := 256) hNnAM (by omega) hc).elim
      apply vkCad3d_wp_load64 lNnB; c0_hfast_nogrp; · exact (zs_ne0_of_pos hNnB0 (by omega) hc).elim
      apply vkCad3d_wp_load64 lNnB; c0_hfast_nogrp
      · exact (zs_not_gt_of_le (b := 256) hNnBM (by omega) hc).elim
      apply vkCad3d_wp_load64 lSq; c0_hfast_nogrp; · rw [hQ2] at hc; exact absurd rfl hc
      apply vkCad3d_wp_load64 lSx; c0_hfast_nogrp; · change _ at hSxShift; omega
      apply vkCad3d_wp_load64 lSy; c0_hfast_nogrp; · change _ at hSyShift; omega
      apply vkCad3d_wp_load64 lDim; c0_hfast_nogrp
      · -- `dim2 < 2`: `*out_n_roots = 0; return BREP_OK`
        have hDimLt2 : sm.dim2 < 2 := by rw [Nat.mod_eq_of_lt hDim64] at hc; omega
        have hRaw0 : rawZ = [] := by simp [rawZ, hDimLt2]
        have hRes0 : res.roots = [] := by unfold res vkCad3dSolveZStackAuto; simp [hDimLt2]
        obtain ⟨sOut, hm1⟩ := vkCad3d_word64Slots_one_store 0#64
          (fperm% hm0 : (VkCad3dWord64Slots outNrPtr 1 ⋆ _) m)
        apply vkCad3d_wp_store64 sOut; c0_hfast_nogrp
        refine hQ'.val 1#64 _ (Or.inl rfl)
          ⟨fun _ => ⟨Or.inl hDimLt2, by simp [hRaw0], by simp [hRes0]⟩, fun _ => rfl⟩
          (fun hnd => absurd hDimLt2 hnd) (fun _ => ?_) (fun hne => absurd rfl hne)
        rw [hRes0]; simp only [VkCad3dZRootArrayAt, List.length_nil, Nat.mul_zero,
          BitVec.add_zero, Nat.sub_zero]; fperm hm1
      · -- `dim2 >= 2`: collect from `solA`, then `solB`, then sort & dedup!
        have hDimGe2 : ¬ sm.dim2 < 2 := by rw [Nat.mod_eq_of_lt hDim64] at hc; omega
        let zsA := vkCad3dCollectCellZ solA sm.sxQ sm.syQ
        let zsB := vkCad3dCollectCellZ solB sm.sxQ sm.syQ
        have hRawEq : rawZ = zsA ++ zsB := by simp [rawZ, hDimGe2, zsA, zsB]
        have hResEq : res.roots = vkCad3dSortDedupZRoots (zsA ++ zsB) := by
          unfold res vkCad3dSolveZStackAuto; simp [hDimGe2, zsA, zsB]
        apply vkCad3d_wp_load64 lSx; c0_hfast_nogrp
        apply vkCad3d_wp_load64 lSy; c0_hfast_nogrp
        have hCol1 := zs_col_spec (pref := []) (curNBv := 0#64) (zOutPtr := zOutPtr)
          (zCapBv := zCapBv) (outNrPtr := outNrPtr) hNsAM hNnAM hSurfsA hSlabsA
          hSxRg hSyRg hSxLo hSxHi hSyLo hSyHi rfl (Nat.zero_le _) hCap59
          (by simp only [VkCad3dZRootArrayAt, List.length_nil, Nat.mul_zero,
                BitVec.add_zero, Nat.sub_zero]; fperm hm0)
          (fun mx P hP => (hRo mx P hP).1)
        refine ⟨_, (fun _ _ _ _ => False),
          hColZ _ _ _ _ (by dsimp only [vals, Arg.val]; exact hCol1),
          ?_, fun _ _ _ _ h => h.elim⟩
        rintro ⟨c1, ⟨⟩⟩ m1 ⟨hUnsup1, hOk1, hOvf1⟩
        simp only [List.length_nil, Nat.zero_add, List.nil_append] at hOk1 hOvf1
        have hD1 := zs_decode_col hCap59 hUnsup1 hOk1 hOvf1
        c0_hfast_nogrp
        · obtain ⟨hNotSuppA, hm1Eq⟩ := hD1.1 hc
          exact hQ'.val 3#64 m1 (Or.inr (Or.inl rfl))
            (vkCad3d_fail_iff (by decide) (by decide)
              (fun h => h.1.elim hDimGe2 (fun hs => hNotSuppA hs.1)))
            (fun _ _ _ => rfl) (fun h => absurd h (by decide)) (fun _ => hm1Eq ▸ hm0)
        · obtain ⟨hSuppA, hOvfA, hm1F⟩ := hD1.2.1 hc
          exact hQ'.val 5#64 m1 (Or.inr (Or.inr rfl))
            (vkCad3d_fail_iff (by decide) (by decide)
              (fun h => by rw [hRawEq] at h; simp [zCap, zsA] at h; omega))
            (fun _ _ hFit => absurd (hFit hSuppA) (by omega))
            (fun h => absurd h (by decide)) (fun _ => hm1F)
        · rename_i hcNe2
          obtain ⟨hSuppA, hLeA, hc1Eq, hm1⟩ := hD1.2.2 hcNe2 hc
          obtain ⟨_, _, _, _, _, _, lSx1, lSy1, _, _, _, _⟩ :=
            (hRo m1 _ (fperm% hm1 : (_ ⋆ R) m1)).2.2
          apply vkCad3d_wp_load64 lSx1; c0_hfast_nogrp
          apply vkCad3d_wp_load64 lSy1; c0_hfast_nogrp
          have hCol2 := zs_col_spec (pref := zsA) (curNBv := c1) (zOutPtr := zOutPtr)
            (zCapBv := zCapBv) (outNrPtr := outNrPtr) hNsBM hNnBM hSurfsB hSlabsB
            hSxRg hSyRg hSxLo hSxHi hSyLo hSyHi
            (by rw [hc1Eq, vkCad3d_bv64_ofNat_toNat
                  (by have : zCap < 2 ^ 59 := hCap59; dsimp only [zCap] at this; omega)])
            hLeA hCap59 hm1 (fun mx P hP => (hRo mx P hP).2.1)
          refine ⟨_, (fun _ _ _ _ => False),
            hColZ _ _ _ _ (by dsimp only [vals, Arg.val]; exact hCol2),
            ?_, fun _ _ _ _ h => h.elim⟩
          rintro ⟨totBv, ⟨⟩⟩ m2 ⟨hUnsup2, hOk2, hOvf2⟩
          have hD2 := zs_decode_col hCap59 hUnsup2 hOk2 hOvf2
          c0_hfast_nogrp
          · obtain ⟨hNotSuppB, hm2Eq⟩ := hD2.1 hc
            have hmFail := vkCad3d_zArr_slots_join (fperm% (hm2Eq ▸ hm1) :
              (VkCad3dZRootArrayAt zOutPtr zsA ⋆
               VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * zsA.length))
                 (zCapBv.toNat - zsA.length) ⋆ _) m2)
            rw [Nat.add_sub_of_le hLeA] at hmFail
            exact hQ'.val 3#64 m2 (Or.inr (Or.inl rfl))
              (vkCad3d_fail_iff (by decide) (by decide)
                (fun h => h.1.elim hDimGe2 (fun hs => hNotSuppB hs.2)))
              (fun _ _ _ => rfl) (fun h => absurd h (by decide)) (fun _ => by fperm hmFail)
          · obtain ⟨hSuppB, hOvfAB, hm2F⟩ := hD2.2.1 hc
            exact hQ'.val 5#64 m2 (Or.inr (Or.inr rfl))
              (vkCad3d_fail_iff (by decide) (by decide)
                (fun h => by
                  have hLe := h.2.1
                  rw [hRawEq, List.length_append] at hLe
                  exact absurd hLe (Nat.not_le.mpr hOvfAB)))
              (fun _ hns _ => absurd ⟨hSuppA, hSuppB⟩ hns)
              (fun h => absurd h (by decide)) (fun _ => hm2F)
          · rename_i hcB2 hcB1
            obtain ⟨hSuppB, hLeAB, hTotEq, hm2⟩ := hD2.2.2 hcB2 hcB1
            let allZ := zsA ++ zsB
            have hAllLen : allZ.length = zsA.length + zsB.length := List.length_append
            have hTotToNat : totBv.toNat = allZ.length := by
              rw [hTotEq, vkCad3d_bv64_ofNat_toNat (by omega), hAllLen]
            have hAllNil : allZ = [] :=
              List.eq_nil_of_length_eq_zero (by rw [← hTotToNat, hc]; rfl)
            have hResNil : res.roots = [] := by
              rw [hResEq]; change vkCad3dSortDedupZRoots allZ = []; rw [hAllNil]; rfl
            obtain ⟨sOut, hm3⟩ := vkCad3d_word64Slots_one_store 0#64
              (fperm% hm2 : (VkCad3dWord64Slots outNrPtr 1 ⋆ _) m2)
            apply vkCad3d_wp_store64 sOut; c0_hfast_nogrp
            refine hQ'.val 1#64 _ (Or.inl rfl)
              ⟨fun _ => ⟨Or.inr ⟨hSuppA, hSuppB⟩, by rw [hRawEq]; exact hAllLen ▸ hLeAB,
                by simp [hResNil]⟩, fun _ => rfl⟩
              (fun _ hns _ => absurd ⟨hSuppA, hSuppB⟩ hns)
              (fun _ => ?_) (fun hne => absurd rfl hne)
            have hLen0 : zsA.length + zsB.length = 0 := by rw [← hAllLen, hAllNil]; rfl
            rw [show zsA ++ zsB = [] from hAllNil, hLen0] at hm3; rw [hResNil]
            simp only [VkCad3dZRootArrayAt, List.length_nil, Nat.mul_zero,
              BitVec.add_zero, Nat.sub_zero] at hm3 ⊢; fperm hm3
          · rename_i hcB2 hcB1
            obtain ⟨hSuppB, hLeAB, hTotEq, hm2⟩ := hD2.2.2 hcB2 hcB1
            let allZ := zsA ++ zsB
            have hAllLen : allZ.length = zsA.length + zsB.length := List.length_append
            have hTotToNat : totBv.toNat = allZ.length := by
              rw [hTotEq, vkCad3d_bv64_ofNat_toNat (by omega), hAllLen]
            have hAllPos : 0 < allZ.length := Nat.pos_of_ne_zero fun h0 =>
              hc (BitVec.eq_of_toNat_eq (by rw [hTotToNat, h0]; rfl))
            let sorted := vkCad3dSortZRoots allZ
            have hSortedLen : sorted.length = allZ.length := zs_sortZ_len allZ
            let RRem := VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * allZ.length))
              (zCap - allZ.length) ⋆ VkCad3dWord64Slots outNrPtr 1 ⋆ R
            have hm2R : (VkCad3dZRootArrayAt zOutPtr allZ ⋆ RRem) m2 := by
              dsimp only [RRem]; rw [← hAllLen] at hm2; fperm hm2
            have hInitSort : vkCad3dSortZRootsAux allZ 1 (allZ.length - 1) = sorted := by
              unfold sorted vkCad3dSortZRoots; by_cases h1 : allZ.length ≤ 1
              · have h0 : allZ.length - 1 = 0 := by omega
                simp [h1, h0, vkCad3dSortZRootsAux]
              · simp [h1]
            floop_inv
              (inv := fun (iBv, ()) mO =>
                1 ≤ iBv.toNat ∧ iBv.toNat ≤ allZ.length ∧
                VkCad3dHold (∃ cur : List VkCad3dZRootModel, cur.length = allZ.length ∧
                  vkCad3dSortZRootsAux cur iBv.toNat (allZ.length - iBv.toNat) = sorted ∧
                  (VkCad3dZRootArrayAt zOutPtr cur ⋆ RRem) mO))
              (μ := fun (iBv, ()) => allZ.length - iBv.toNat)
            · fjump; exact ⟨by decide, by change 1 ≤ allZ.length; omega,
                ⟨allZ, rfl, hInitSort, hm2R⟩⟩
            · rename_i mO ihO hi1 hiLe hHoldO
              rcases hHoldO.val with ⟨cur, hCurLen, hSortEq, hmO⟩; c0_hfast_nogrp
              · have hiLt : iBv.toNat < allZ.length := by rw [hTotToNat] at hc; exact hc
                have hi1ToNat := vkCad3d_bv64_add1_toNat (x := iBv) (by omega)
                floop_inv
                  (inv := fun (jBv, ()) mI =>
                    jBv.toNat ≤ iBv.toNat ∧
                    VkCad3dHold (∃ curJ : List VkCad3dZRootModel, curJ.length = allZ.length ∧
                      vkCad3dInsertDownZRoot curJ jBv.toNat =
                        vkCad3dInsertDownZRoot cur iBv.toNat ∧
                      (VkCad3dZRootArrayAt zOutPtr curJ ⋆ RRem) mI))
                  (μ := fun (jBv, ()) => jBv.toNat)
                · fjump; exact ⟨Nat.le_refl _, ⟨cur, hCurLen, rfl, hmO⟩⟩
                · rename_i mI ihI hjLe hHoldI
                  rcases hHoldI.val with ⟨curJ, hCurJLen, hInsEq, hmI⟩; c0_hfast_nogrp
                  · have hjPos : 0 < jBv.toNat := by omega
                    have hjSub1 : (jBv - 1#64).toNat = jBv.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le
                        (BitVec.le_def.mpr (by change 1 ≤ jBv.toNat; omega))]; rfl
                    have hjLt : jBv.toNat < curJ.length := by omega
                    have hjmLt : jBv.toNat - 1 < curJ.length := by omega
                    have hP1 : zOutPtr + (jBv - 1#64) * 16#64 =
                        zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat - 1)) := by
                      rw [vkCad3d_bv64_mul_off, hjSub1]
                    have hP2 : zOutPtr + jBv * 16#64 =
                        zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) :=
                      vkCad3d_bv64_mul_off zOutPtr jBv 16
                    obtain ⟨hRgPZ, hRgPS, lPZ, lPS⟩ := vkCad3d_zArr_load hjmLt hmI
                    obtain ⟨hRgCZ, hRgCS, lCZ, lCS⟩ := vkCad3d_zArr_load hjLt hmI
                    rw [← hP1] at lPZ lPS; rw [← hP2] at lCZ lCS
                    apply wp_join_group (ts := [i64])
                      (P := fun (j', ()) m' =>
                        j'.toNat < jBv.toNat ∧ j'.toNat ≤ iBv.toNat ∧
                        VkCad3dHold (∃ curJ' : List VkCad3dZRootModel, curJ'.length = allZ.length ∧
                          vkCad3dInsertDownZRoot curJ' j'.toNat =
                            vkCad3dInsertDownZRoot cur iBv.toNat ∧
                          (VkCad3dZRootArrayAt zOutPtr curJ' ⋆ RRem) m'))
                    · rintro _Ji ⟨j', ⟨⟩⟩ m' ⟨hDec, hLe', hH'⟩
                      dsimp only [Blocks.get_here]; c0_hfast_nogrp; exact ihI _ _ hDec ⟨hLe', hH'⟩
                    · intro _Ji hJi; c0_hfast_nogrp
                      apply vkCad3d_wp_load64 lPZ; c0_hfast_nogrp
                      apply vkCad3d_wp_load64 lCZ; c0_hfast_nogrp
                      · have hLtV : (curJ[jBv.toNat]'hjLt).zVal <
                            (curJ[jBv.toNat - 1]'hjmLt).zVal :=
                          (vkCad3d_bv64_slt_iff hRgCZ hRgPZ).mp hc
                        apply vkCad3d_wp_load64 lPZ; apply vkCad3d_wp_load64 lPS; c0_hfast_nogrp
                        apply vkCad3d_wp_load64 lCZ
                        obtain ⟨s1a, s1b, hm1a⟩ := vkCad3d_zArr_store_at (curJ[jBv.toNat]'hjLt)
                          hjSub1 hjmLt ⟨hRgCZ, hRgCS⟩ hmI
                        apply vkCad3d_wp_store64 s1a; c0_hfast_nogrp
                        apply vkCad3d_wp_load64 (zs_swap_load_cs hjPos hjLt hjSub1 hmI)
                        c0_hfast_nogrp; apply vkCad3d_wp_store64 s1b; c0_hfast_nogrp
                        obtain ⟨s2a, s2b, hm2a⟩ := vkCad3d_zArr_store_at
                          (curJ[jBv.toNat - 1]'hjmLt) rfl
                          (by rw [List.length_set]; exact hjLt) ⟨hRgPZ, hRgPS⟩ hm1a
                        apply vkCad3d_wp_store64 s2a; c0_hfast_nogrp
                        apply vkCad3d_wp_store64 s2b; c0_hfast_nogrp
                        have hjSub1' : (jBv - 1).toNat = jBv.toNat - 1 := hjSub1
                        refine hJi _ _ ⟨by rw [hjSub1']; omega, by rw [hjSub1']; omega,
                          ⟨_, by simp [hCurJLen], ?_, hm2a⟩⟩
                        rw [hjSub1', ← zs_insertDown_swap curJ jBv.toNat hjPos hjLt hLtV]
                        exact hInsEq
                      · have hNotLt := vkCad3d_bv64_slt_false hRgCZ hRgPZ hc
                        refine hJi _ mI ⟨by change 0 < jBv.toNat; exact hjPos, Nat.zero_le _,
                          ⟨curJ, hCurJLen, ?_, hmI⟩⟩
                        change curJ = vkCad3dInsertDownZRoot cur iBv.toNat
                        rw [← zs_insertDown_done curJ jBv.toNat hjPos hjLt hNotLt]; exact hInsEq
                  · have hj0 : jBv.toNat = 0 := by have : ¬ 0 < jBv.toNat := hc; omega
                    have hCurJEq : curJ = vkCad3dInsertDownZRoot cur iBv.toNat := by
                      rw [hj0] at hInsEq; exact hInsEq
                    apply ihO _ _ (by dsimp only; rw [hi1ToNat]; omega); dsimp only; rw [hi1ToNat]
                    refine ⟨by omega, by omega, ⟨curJ, hCurJLen, ?_, hmI⟩⟩
                    have hRem : allZ.length - iBv.toNat = (allZ.length - (iBv.toNat + 1)) + 1 := by
                      omega
                    rw [hRem] at hSortEq; unfold vkCad3dSortZRootsAux at hSortEq
                    rw [hCurJEq]; exact hSortEq
              · have hiEq : iBv.toNat = allZ.length := by rw [hTotToNat] at hc; omega
                have hCurSorted : cur = sorted := by
                  rw [hiEq, Nat.sub_self] at hSortEq; exact hSortEq
                subst hCurSorted
                obtain ⟨s0, hDedupInit, hmDedup0⟩ :=
                  zs_dedup_init (by rw [hSortedLen]; exact hAllPos) hResEq hmO
                floop_inv
                  (inv := fun (jBv, wBv, ()) mD =>
                    1 ≤ wBv.toNat ∧ wBv.toNat ≤ jBv.toNat ∧ jBv.toNat ≤ sorted.length ∧
                    VkCad3dHold (∃ acc : List VkCad3dZRootModel, acc.length = wBv.toNat ∧
                      vkCad3dDedupZRootsAux acc (sorted.drop jBv.toNat) = res.roots ∧
                      (VkCad3dZRootArrayAt zOutPtr acc ⋆
                       VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * wBv.toNat))
                         (jBv.toNat - wBv.toNat) ⋆
                       VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat))
                         (sorted.drop jBv.toNat) ⋆ RRem) mD))
                  (μ := fun (jBv, _, ()) => sorted.length - jBv.toNat)
                · fjump; exact ⟨by decide, by decide, by change 1 ≤ sorted.length; omega,
                    ⟨[s0], rfl, hDedupInit, hmDedup0⟩⟩
                · rename_i mD ihD hw1 hwLe hjLe hHoldD
                  rcases hHoldD.val with ⟨acc, hAccLen, hDedupEq, hmD⟩; c0_hfast_nogrp
                  · have hjLt : jBv.toNat < sorted.length := by
                      rw [hTotToNat, ← hSortedLen] at hc; exact hc
                    have hj1 := vkCad3d_bv64_add1_toNat (x := jBv) (by omega)
                    have hwSub1 : (wBv - 1#64).toNat = wBv.toNat - 1 := by
                      rw [BitVec.toNat_sub_of_le
                        (BitVec.le_def.mpr (by change 1 ≤ wBv.toNat; omega))]; rfl
                    have hwmLt : wBv.toNat - 1 < acc.length := by omega
                    have hDropCons : sorted.drop jBv.toNat =
                        sorted[jBv.toNat]'hjLt :: sorted.drop (jBv.toNat + 1) :=
                      List.drop_eq_getElem_cons hjLt
                    rw [hDropCons] at hmD hDedupEq; simp only [VkCad3dZRootArrayAt] at hmD
                    have hPtrNext : zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat) + 16#64 =
                        zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat + 1)) := by
                      rw [BitVec.add_assoc]; congr 1; wnf_omega
                    rw [hPtrNext] at hmD
                    have hPPrev : zOutPtr + (wBv - 1#64) * 16#64 =
                        zOutPtr + BitVec.ofNat 64 (16 * (wBv.toNat - 1)) := by
                      rw [vkCad3d_bv64_mul_off, hwSub1]
                    obtain ⟨hRgLZ, _, lLZ, _⟩ := vkCad3d_zArr_load hwmLt
                      (fperm% hmD : (VkCad3dZRootArrayAt zOutPtr acc ⋆ _) mD)
                    obtain ⟨hRgCZ, hRgCS, lCZ⟩ := zs_dedup_load_cur (fperm% hmD :
                      (VkCad3dZRootAt (zOutPtr + BitVec.ofNat 64 (16 * jBv.toNat))
                        (sorted[jBv.toNat]'hjLt) ⋆ _) mD)
                    rw [← hPPrev] at lLZ
                    have hLastOpt : acc.getLast? = some (acc[wBv.toNat - 1]'hwmLt) := by
                      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
                      simp only [hAccLen]
                    have hmGap := zs_dedup_gap_mem hwLe hmD
                    apply wp_join_group (ts := [i64])
                      (P := fun (w', ()) m' =>
                        1 ≤ w'.toNat ∧ w'.toNat ≤ jBv.toNat + 1 ∧
                        VkCad3dHold (∃ acc' : List VkCad3dZRootModel, acc'.length = w'.toNat ∧
                          vkCad3dDedupZRootsAux acc' (sorted.drop (jBv.toNat + 1)) = res.roots ∧
                          (VkCad3dZRootArrayAt zOutPtr acc' ⋆
                           VkCad3dZRootSlots (zOutPtr + BitVec.ofNat 64 (16 * w'.toNat))
                             (jBv.toNat + 1 - w'.toNat) ⋆
                           VkCad3dZRootArrayAt (zOutPtr + BitVec.ofNat 64 (16 * (jBv.toNat + 1)))
                             (sorted.drop (jBv.toNat + 1)) ⋆ RRem) m'))
                    · rintro _Jd ⟨w', ⟨⟩⟩ m' ⟨hw1', hwLe', hH'⟩
                      dsimp only [Blocks.get_here]; c0_hfast_nogrp
                      apply ihD _ _ (by dsimp only; rw [hj1]; omega); dsimp only
                      rw [hj1]; exact ⟨hw1', hwLe', by omega, hH'⟩
                    · intro _Jd hJd; c0_hfast_nogrp
                      apply vkCad3d_wp_load64 lLZ; c0_hfast_nogrp
                      apply vkCad3d_wp_load64 lCZ; c0_hfast_nogrp
                      · have hNeq : (acc[wBv.toNat - 1]'hwmLt).zVal ≠
                            (sorted[jBv.toNat]'hjLt).zVal :=
                          fun heq => hc (congrArg (BitVec.ofInt 64) heq)
                        have hw1ToNat := vkCad3d_bv64_add1_toNat (x := wBv) (by omega)
                        apply vkCad3d_wp_load64 lCZ
                        obtain ⟨sWa, sWb, _, hmW⟩ := vkCad3d_zArr_push_slot (cap := jBv.toNat + 1)
                          (sorted[jBv.toNat]'hjLt) hAccLen.symm (by omega) ⟨hRgCZ, hRgCS⟩
                          (by rw [hAccLen]; fperm hmGap)
                        apply vkCad3d_wp_store64 sWa; c0_hfast_nogrp
                        apply vkCad3d_wp_load64 (zs_dedup_load_cs hwLe hmD); c0_hfast_nogrp
                        apply vkCad3d_wp_store64 sWb; c0_hfast_nogrp
                        have hw1ToNat' : (wBv + 1).toNat = wBv.toNat + 1 := hw1ToNat
                        refine hJd _ _ ⟨by rw [hw1ToNat']; omega, by rw [hw1ToNat']; omega,
                          ⟨acc ++ [sorted[jBv.toNat]'hjLt],
                            by rw [List.length_append, List.length_singleton, hAccLen, hw1ToNat'],
                            ?_, by rw [hw1ToNat', ← hAccLen]; fperm hmW⟩⟩
                        rw [← zs_dedup_step_ne _ _ _ _ hLastOpt hNeq]; exact hDedupEq
                      · have hEqV := (vkCad3d_bv64_ofInt_eq_iff hRgLZ hRgCZ).mp hc
                        refine hJd _ mD ⟨hw1, by omega, ⟨acc, hAccLen, ?_, hmGap⟩⟩
                        rw [← zs_dedup_step_eq _ _ _ _ hLastOpt hEqV]; exact hDedupEq
                  · rename_i hcJ
                    have hjEq : jBv.toNat = sorted.length := by
                      rw [hTotToNat, ← hSortedLen] at hcJ; omega
                    rw [hjEq, List.drop_length] at hDedupEq hmD
                    have hAccEq : acc = res.roots := hDedupEq
                    have hWLen : wBv.toNat = res.roots.length := by rw [← hAccLen, hAccEq]
                    have hGtMax : vkCad3dMaxZRoots < res.roots.length := by
                      rw [hWLen] at hc; unfold vkCad3dMaxZRoots; exact hc
                    have hmMerged := zs_dedup_merge_slots (nAll := allZ.length) (zCap := zCap)
                      (by rw [hAccLen, ← hSortedLen]; omega) (by rw [hAllLen]; exact hLeAB)
                      (by rw [← hAccLen, hSortedLen] at hmD; exact hmD)
                    have hmFail := vkCad3d_zArr_slots_join hmMerged
                    have hAccLeCap : acc.length ≤ zCap := by
                      calc acc.length = wBv.toNat := hAccLen
                        _ ≤ jBv.toNat := hwLe
                        _ = sorted.length := hjEq
                        _ = allZ.length := hSortedLen
                        _ = zsA.length + zsB.length := hAllLen
                        _ ≤ zCap := hLeAB
                    rw [Nat.add_sub_of_le hAccLeCap] at hmFail
                    exact hQ'.val 5#64 mD (Or.inr (Or.inr rfl))
                      (vkCad3d_fail_iff (by decide) (by decide) (fun h => by omega))
                      (fun _ hns _ => absurd ⟨hSuppA, hSuppB⟩ hns)
                      (fun h => absurd h (by decide)) (fun _ => by fperm hmFail)
                  · rename_i hcJ
                    have hjEq : jBv.toNat = sorted.length := by
                      rw [hTotToNat, ← hSortedLen] at hcJ; omega
                    rw [hjEq, List.drop_length] at hDedupEq hmD
                    have hAccEq : acc = res.roots := hDedupEq
                    have hWLen : wBv.toNat = res.roots.length := by rw [← hAccLen, hAccEq]
                    have hLeMax : res.roots.length ≤ vkCad3dMaxZRoots := by
                      rw [hWLen] at hc; unfold vkCad3dMaxZRoots; omega
                    have hmMerged := zs_dedup_merge_slots (nAll := allZ.length) (zCap := zCap)
                      (by rw [hAccLen, ← hSortedLen]; omega) (by rw [hAllLen]; exact hLeAB)
                      (by rw [← hAccLen, hSortedLen] at hmD; exact hmD)
                    rw [hAccEq] at hmMerged
                    have hWbv : wBv = BitVec.ofNat 64 res.roots.length :=
                      BitVec.eq_of_toNat_eq (by rw [hWLen, vkCad3d_bv64_ofNat_toNat (by omega)])
                    obtain ⟨sOut, hmFin⟩ := vkCad3d_word64Slots_one_store
                      (BitVec.ofNat 64 res.roots.length)
                      (fperm% hmMerged : (VkCad3dWord64Slots outNrPtr 1 ⋆ _) mD)
                    rw [hWbv]; apply vkCad3d_wp_store64 sOut; c0_hfast_nogrp
                    exact hQ'.val 1#64 _ (Or.inl rfl)
                      ⟨fun _ => ⟨Or.inr ⟨hSuppA, hSuppB⟩, by rw [hRawEq]; exact hAllLen ▸ hLeAB,
                        hLeMax⟩, fun _ => rfl⟩
                      (fun _ hns _ => absurd ⟨hSuppA, hSuppB⟩ hns)
                      (fun _ => by fperm hmFin) (fun hne => absurd rfl hne)
    · intro _Jcap hJcap; c0_hfast_nogrp
      · exact absurd hc (hZPtrNe (by have h0N : (0 : BitVec 64).toNat = 0 := rfl; omega))
      · exact hJcap () m rfl
      · exact hJcap () m rfl

#assert_std3 vkCad3d_solve_z_stack_autonomous_wp

end LeanQbe.T.Examples.BRep.Proofs
