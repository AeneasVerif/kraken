/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Bsp3D
public import LeanQbe.T.Examples.BRep.Spec.Bsp3D
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DCoreWp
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
import LeanQbe.T.Examples.BRep.Proofs.Tier0BaseWp

/-!
# FrameCalc V2.10 Merge & Polygon-Classification WP Proofs (`BRep/Proofs/Bsp3DMergeWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for:
* `brep_bsp3d_graft_part_b_wp` (`6a`)
* `brep_bsp3d_boolean_merge_wp` (`6`)
* `brep_bsp3d_classify_poly_wp` (`7`)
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
open LeanQbe.T.Examples.BRep.Src.Bsp3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Proofs.Tier0BaseKit (bv64_add_ofNat)

/-! ## 1. Buffer, Slot-Append, & Arithmetic Helpers -/

private theorem bsp3dMaxCount_lt_pow64 : bsp3dMaxCount < 2 ^ 64 := by decide

private theorem bsp3d_lt_pow64_of_le_max {n : Nat} (h : n ≤ bsp3dMaxCount) : n < 2 ^ 64 :=
  Nat.lt_of_le_of_lt h bsp3dMaxCount_lt_pow64

private theorem bsp3d_lt_pow64_of_lt_pow57 {n : Nat} (h : n < 2 ^ 57) : n < 2 ^ 64 :=
  Nat.lt_trans h (by decide)

private theorem bsp3d_i64_range_0 : bsp3dInI64Range 0 := by unfold bsp3dInI64Range; decide

private theorem bsp3d_i64_range_2 : bsp3dInI64Range 2 := by unfold bsp3dInI64Range; decide

private theorem bsp3d_i64_range_sgn (z : Int) : bsp3dInI64Range (bspIntSign z) := by
  unfold bspIntSign bsp3dInI64Range; split
  · decide
  · split <;> decide

private theorem bv64_sub_mod_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (hle : b ≤ a) :
    (2 ^ 64 - b % 2 ^ 64 + a) % 2 ^ 64 = a - b := by
  have h : (BitVec.ofNat 64 a - BitVec.ofNat 64 b).toNat = a - b := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
      (by rw [bv64_ofNat_toNat_b3 ha, bv64_ofNat_toNat_b3 hb]; exact hle)),
      bv64_ofNat_toNat_b3 ha, bv64_ofNat_toNat_b3 hb]
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.add_mod_mod] at h
  exact h

private theorem bsp3d_lt_of_le_succ_ne {j k : Nat} (hj : j < k + 1) (hne : j ≠ k) : j < k :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne

private theorem bsp3d_sub_split_eq {a b cap : Nat} (hFit : a + b ≤ cap) :
    cap - a = b + (cap - (a + b)) := by
  have h1 : a + (cap - a) = a + (b + (cap - (a + b))) := by
    rw [Nat.add_sub_of_le (Nat.le_trans (Nat.le_add_right a b) hFit),
      ← Nat.add_assoc, Nat.add_sub_of_le hFit]
  exact Nat.add_left_cancel h1

private theorem bsp3d_child_add_lt_pow64 {nA c bLen : Nat}
    (hSum : nA + bLen < 2 ^ 64) (hc : c = 0 ∨ c < bLen) : nA + c < 2 ^ 64 := by
  rcases hc with rfl | hlt
  · exact Nat.lt_of_le_of_lt (Nat.le_add_right nA bLen) hSum
  · exact Nat.lt_trans (Nat.add_lt_add_left hlt nA) hSum

private theorem bsp3d_wf_childNeg_lt {b : List Bsp3DNodeModel} {j : Nat}
    (hWfB : Bsp3DFlatWf b) (hj : j < b.length) :
    (b[j]'hj).childNeg = 0 ∨ (b[j]'hj).childNeg < b.length := by
  rcases hWfB.2.2 j hj with ⟨_, _, h0, _⟩ | ⟨_, _, _, hlt, _⟩
  · exact Or.inl h0
  · exact Or.inr hlt

private theorem bsp3d_wf_childPos_lt {b : List Bsp3DNodeModel} {j : Nat}
    (hWfB : Bsp3DFlatWf b) (hj : j < b.length) :
    (b[j]'hj).childPos = 0 ∨ (b[j]'hj).childPos < b.length := by
  rcases hWfB.2.2 j hj with ⟨_, _, _, h0⟩ | ⟨_, _, _, _, _, hlt, _⟩
  · exact Or.inl h0
  · exact Or.inr hlt

private theorem bsp3dBufAt_loads {p dstPtr : BitVec 64} {cap count pad : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bsp3DBufAt p dstPtr cap count pad ⋆ R) m) :
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ pad < 2 ^ 64 ∧
    loadVal m i64 p = some dstPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hc, hcnt, hpd, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count,
      BitVec.ofNat 64 pad] ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  refine ⟨hc, hcnt, hpd, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) hA
  · simpa using loadVal_array64 (i := 1) (by simp) hA

private theorem bsp3dBufAt_store_count {p dstPtr : BitVec 64} {cap count pad : Nat}
    (count' : Nat) (hc' : count' < 2 ^ 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bsp3DBufAt p dstPtr cap count pad ⋆ R) m) :
    storeOk m i64 (p + 16#64) ∧
    (Bsp3DBufAt p dstPtr cap count' pad ⋆ R)
      (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count')) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hc, _, hpd, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_four_eq_b3] at harr
  have h0 : ((cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 pad)) ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok, m1⟩ := store_cell64 (BitVec.ofNat 64 count')
    (fperm% h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆ _) m)
  refine ⟨ok, ?_⟩
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count',
      BitVec.ofNat 64 pad] ⋆ R) (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count')) := by
    rw [array64_four_eq_b3]; exact fperm% m1
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hc, hc', hpd, hA'⟩, hB'⟩

private theorem bsp3dNodeSlots_split_add {p : BitVec 64} (m n : Nat) :
    Bsp3DNodeSlots p (m + n) =
      (Bsp3DNodeSlots p m ⋆ Bsp3DNodeSlots (p + BitVec.ofNat 64 (64 * m)) n) := by
  induction m generalizing p with
  | zero =>
    funext mem
    simp only [Nat.zero_add, Bsp3DNodeSlots, Nat.mul_zero, BitVec.add_zero]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | succ k ih =>
    funext mem
    have h1 : k + 1 + n = (k + n) + 1 := Nat.succ_add k n
    have hPtr : p + 64#64 + BitVec.ofNat 64 (64 * k) =
        p + BitVec.ofNat 64 (64 * (k + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_succ, Nat.add_comm]
    rw [h1]
    simp only [Bsp3DNodeSlots]
    rw [ih (p := p + 64#64), hPtr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem bsp3dNodeSlots_append_one {base : BitVec 64} {xs : List Bsp3DNodeModel}
    {rem : Nat} (hrem : 0 < rem) (nd : Bsp3DNodeModel)
    (ha : bsp3dInI64Range nd.a) (hb : bsp3dInI64Range nd.b)
    (hc : bsp3dInI64Range nd.c) (hd : bsp3dInI64Range nd.d)
    (hl : nd.isLeaf < 2 ^ 64) (hs : nd.solid < 2 ^ 64)
    (hcn : nd.childNeg < 2 ^ 64) (hcp : nd.childPos < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bsp3DNodeArrayAt base xs ⋆
      Bsp3DNodeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 nd.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 nd.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 nd.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 nd.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 nd.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (Bsp3DNodeArrayAt base (xs ++ [nd]) ⋆
      Bsp3DNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  dsimp only
  rw [bsp3dNodeSlots_split_head hrem] at hm
  have hSl : (Bsp3DNodeSlot (base + BitVec.ofNat 64 (64 * xs.length)) ⋆
      (Bsp3DNodeArrayAt base xs ⋆
       Bsp3DNodeSlots (base + BitVec.ofNat 64 (64 * xs.length) + 64#64) (rem - 1) ⋆ R)) m := by
    fperm hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    bsp3dNodeSlot_store nd ha hb hc hd hl hs hcn hcp hSl
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  rw [bsp3dNodeArrayAt_snoc]
  have hPtr : base + BitVec.ofNat 64 (64 * xs.length) + 64#64 =
      base + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
    rw [BitVec.add_assoc]; congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_succ]
  rw [← hPtr]; fperm hm8

private theorem bsp3dShiftNodeB_range {nA op : Nat} {nd : Bsp3DNodeModel}
    (ha : bsp3dInI64Range nd.a) (hb : bsp3dInI64Range nd.b)
    (hc : bsp3dInI64Range nd.c) (hd : bsp3dInI64Range nd.d)
    (hl : nd.isLeaf < 2 ^ 64) (hs : nd.solid < 2 ^ 64)
    (hcn : nA + nd.childNeg < 2 ^ 64) (hcp : nA + nd.childPos < 2 ^ 64) :
    let s := bsp3dShiftNodeB nA op nd
    bsp3dInI64Range s.a ∧ bsp3dInI64Range s.b ∧ bsp3dInI64Range s.c ∧ bsp3dInI64Range s.d ∧
    s.isLeaf < 2 ^ 64 ∧ s.solid < 2 ^ 64 ∧ s.childNeg < 2 ^ 64 ∧ s.childPos < 2 ^ 64 := by
  unfold bsp3dShiftNodeB
  split
  · refine ⟨ha, hb, hc, hd, hl, ?_, by dsimp only; decide, by dsimp only; decide⟩
    dsimp only; split
    · exact Nat.lt_of_le_of_lt (Nat.sub_le 1 nd.solid) (by decide)
    · exact hs
  · exact ⟨ha, hb, hc, hd, hl, hs, hcn, hcp⟩

private theorem bsp3dShiftNodeB_fields (nA op : Nat) (nd : Bsp3DNodeModel) :
    let s := bsp3dShiftNodeB nA op nd
    s.a = nd.a ∧ s.b = nd.b ∧ s.c = nd.c ∧ s.d = nd.d ∧ s.isLeaf = nd.isLeaf := by
  unfold bsp3dShiftNodeB; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

private theorem bv64_sub1_ofNat_b3 {s : Nat} (hs : s ≤ 1) :
    (1 : BitVec 64) - BitVec.ofNat 64 s = BitVec.ofNat 64 (1 - s) := by
  have hs64 : s < 2 ^ 64 := Nat.lt_of_le_of_lt hs (by decide)
  have h1s64 : 1 - s < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.sub_le 1 s) (by decide)
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
        rw [show BitVec.toNat (1 : BitVec 64) = 1 from rfl, bv64_ofNat_toNat_b3 hs64]; exact hs)),
      show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
      bv64_ofNat_toNat_b3 hs64, bv64_ofNat_toNat_b3 h1s64]

private theorem classifyPolyAux_iff_exists (verts : List Bsp3DVertModel) (vStart : Nat)
    (pl : Plane3D) :
    ∀ (n : Nat) (hn hp : Bool),
      ((classifyPolyAux verts vStart pl n hn hp).1 = true ↔
        hn = true ∨ ∃ j, j < n ∧ evalPlaneInt (verts.getD (vStart + j) default).pt pl < 0) ∧
      ((classifyPolyAux verts vStart pl n hn hp).2 = true ↔
        hp = true ∨ ∃ j, j < n ∧ 0 < evalPlaneInt (verts.getD (vStart + j) default).pt pl)
  | 0, hn, hp => by simp [classifyPolyAux]
  | k + 1, hn, hp => by
      simp only [classifyPolyAux]
      have ih := classifyPolyAux_iff_exists verts vStart pl k
        (hn || decide (evalPlaneInt (verts.getD (vStart + k) default).pt pl < 0))
        (hp || decide (0 < evalPlaneInt (verts.getD (vStart + k) default).pt pl))
      constructor
      · rw [ih.1, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | ⟨j, hj, hlt⟩)
          · exact Or.inl h
          · exact Or.inr ⟨k, Nat.lt_succ_self k, h⟩
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hlt⟩
        · rintro (h | ⟨j, hj, hlt⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hjk : j = k
            · subst hjk; exact Or.inl (Or.inr hlt)
            · exact Or.inr ⟨j, bsp3d_lt_of_le_succ_ne hj hjk, hlt⟩
      · rw [ih.2, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ((h | h) | ⟨j, hj, hgt⟩)
          · exact Or.inl h
          · exact Or.inr ⟨k, Nat.lt_succ_self k, h⟩
          · exact Or.inr ⟨j, Nat.lt_succ_of_lt hj, hgt⟩
        · rintro (h | ⟨j, hj, hgt⟩)
          · exact Or.inl (Or.inl h)
          · by_cases hjk : j = k
            · subst hjk; exact Or.inl (Or.inr hgt)
            · exact Or.inr ⟨j, bsp3d_lt_of_le_succ_ne hj hjk, hgt⟩

/-! ## 2. `brep_bsp3d_graft_part_b_wp` (`6a`) -/

public theorem brep_bsp3d_graft_part_b_wp (Γ : Env) :
    ∀ xs m Q X, brepBsp3DGraftPartBSpec xs m Q X →
      Func.wp Γ brep_bsp3d_graft_part_b.body xs m Q X := by
  dsimp [brep_bsp3d_graft_part_b]
  rintro ⟨bPtr, nBBv, nABv, opBv, dstPtr, ⟨⟩⟩ m Q X
    ⟨b, R, rfl, hWfB, hSumMax, hOpLe, hm0, hRro, hQ⟩
  have hSum64 : nABv.toNat + b.length < 2 ^ 64 := bsp3d_lt_pow64_of_le_max hSumMax
  have hLenB64 := bv64_ofNat_toNat_b3 (n := b.length) (bsp3d_lt_pow64_of_le_max hWfB.2.1)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  let baseB : BitVec 64 := dstPtr + BitVec.ofNat 64 (64 * nABv.toNat)
  let partB : List Bsp3DNodeModel := b.map (bsp3dShiftNodeB nABv.toNat opBv.toNat)
  have hPartBLen : partB.length = b.length := List.length_map _
  dsimp only [Func.wp, brep_bsp3d_graft_part_b_body]
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (j, ()) ml =>
          j.toNat ≤ b.length ∧
          (Bsp3DNodeArrayAt baseB (partB.take j.toNat) ⋆
           Bsp3DNodeSlots (baseB + BitVec.ofNat 64 (64 * j.toNat)) (b.length - j.toNat) ⋆ R) ml)
        (μ := fun (j, ()) => b.length - j.toNat)
      · fjump
        refine ⟨Nat.zero_le _, ?_⟩
        rw [h0N]
        simp only [List.take_zero, Bsp3DNodeArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
        fperm hm0
      · rename_i ml ih hjLe hInv
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hjLt : j.toNat < b.length := by rw [← hLenB64]; assumption
              have hj1Nat := bv64_add1_toNat_b3 (x := j)
                (bsp3d_lt_pow64_of_le_max (Nat.le_trans (Nat.succ_le_of_lt hjLt) hWfB.2.1))
              have hRoB := bsp3dNodeRoArrayAt_frame
                (fperm% hInv : ((Bsp3DNodeArrayAt baseB (partB.take j.toNat) ⋆
                  Bsp3DNodeSlots (baseB + BitVec.ofNat 64 (64 * j.toNat))
                    (b.length - j.toNat)) ⋆ R) ml) hRro
              have hNdB := nodeRoArr_at_bv hRoB j hjLt
              let nb := b[j.toNat]'hjLt
              let nbS := bsp3dShiftNodeB nABv.toNat opBv.toNat nb
              rcases hNdB with ⟨hbaR, hbbR, hbcR, hbdR, hbL64, hbS64, hbCn64, hbCp64,
                lba, lbb, lbc, lbd, lbL, lbS, lbCn, lbCp⟩
              have hbLtoN := bv64_ofNat_toNat_b3 hbL64
              have hPtrDst : dstPtr + (nABv + j) * (64 : BitVec 64) =
                  baseB + BitVec.ofNat 64 (64 * j.toNat) := by
                dsimp only [baseB]; rw [BitVec.add_assoc]; congr 1
                apply BitVec.eq_of_toNat_eq; c0_grind
              have hCnB : nABv.toNat + nb.childNeg < 2 ^ 64 :=
                bsp3d_child_add_lt_pow64 hSum64 (bsp3d_wf_childNeg_lt hWfB hjLt)
              have hCpB : nABv.toNat + nb.childPos < 2 ^ 64 :=
                bsp3d_child_add_lt_pow64 hSum64 (bsp3d_wf_childPos_lt hWfB hjLt)
              have hNbSR :=
                bsp3dShiftNodeB_range (op := opBv.toNat) hbaR hbbR hbcR hbdR hbL64 hbS64 hCnB hCpB
              have hTakeLen : (partB.take j.toNat).length = j.toNat :=
                List.length_take_of_le (hPartBLen.symm ▸ hjLe)
              have hTakeSucc : partB.take (j.toNat + 1) = partB.take j.toNat ++ [nbS] := by
                rw [List.take_succ_eq_append_getElem (hPartBLen.symm ▸ hjLt)]
                simp [partB, nbS, nb]
              have hStep := bsp3dNodeSlots_append_one (base := baseB) (xs := partB.take j.toNat)
                (rem := b.length - j.toNat) (Nat.sub_pos_of_lt hjLt) nbS hNbSR.1 hNbSR.2.1
                hNbSR.2.2.1 hNbSR.2.2.2.1 hNbSR.2.2.2.2.1 hNbSR.2.2.2.2.2.1 hNbSR.2.2.2.2.2.2.1
                hNbSR.2.2.2.2.2.2.2 (by rw [hTakeLen]; fperm hInv)
              rw [hTakeLen] at hStep
              obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
              rw [← hPtrDst] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNext
              have hFlds := bsp3dShiftNodeB_fields nABv.toNat opBv.toNat nb
              sym =>
                ftactic => apply wp_load64_b3 lba
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lbb
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lbc
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lbd
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lbL
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lbS
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64, i64, i64])
                    (P := fun (sv, cnv, cpv, ()) m1 =>
                      ml = m1 ∧ sv = BitVec.ofNat 64 nbS.solid ∧
                      cnv = BitVec.ofNat 64 nbS.childNeg ∧ cpv = BitVec.ofNat 64 nbS.childPos)
                  · rintro _Jnb ⟨sv, cnv, cpv, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rw [← hFlds.1, ← hFlds.2.1, ← hFlds.2.2.1, ← hFlds.2.2.2.1,
                            ← hFlds.2.2.2.2]
                        apply wp_store64_b3 ok0
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok1
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok2
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok3
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok4
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok5
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok6
                        sym => fsteps_nogrp; ftactic =>
                        apply wp_store64_b3 ok7
                        have hJ1 : (j + (1 : BitVec 64)).toNat = j.toNat + 1 := hj1Nat
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change b.length - (j + 1).toNat < b.length - j.toNat
                              rw [hJ1]
                              exact Nat.sub_lt_sub_left hjLt (Nat.lt_succ_self _)
                          · ftactic =>
                              refine ⟨hJ1 ▸ Nat.succ_le_of_lt hjLt, ?_⟩
                              rw [hJ1, hTakeSucc, ← Nat.sub_sub]
                              fperm hNext
                  · intro Jnb hJnb
                    sym =>
                      fsteps
                      · ftactic =>
                          have hL1 : nb.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nb.isLeaf = 1)
                            rwa [hbLtoN, h1N] at h
                          have hOp2 : opBv.toNat = 2 := by
                            have h := congrArg BitVec.toNat (by assumption : opBv = 2)
                            rwa [h2N] at h
                          have hSolLe : nb.solid ≤ 1 := by
                            rcases hWfB.2.2 j.toNat hjLt with ⟨_, hs, _, _⟩ | ⟨h0, _⟩
                            · exact hs
                            · exact absurd (h0.symm.trans hL1) (by decide)
                          exact ⟨rfl,
                            by unfold nbS bsp3dShiftNodeB; simp [hL1, hOp2]
                               exact bv64_sub1_ofNat_b3 hSolLe,
                            by unfold nbS bsp3dShiftNodeB; simp [hL1],
                            by unfold nbS bsp3dShiftNodeB; simp [hL1]⟩
                      · ftactic =>
                          have hL1 : nb.isLeaf = 1 := by
                            have h := congrArg BitVec.toNat
                              (by assumption : BitVec.ofNat 64 nb.isLeaf = 1)
                            rwa [hbLtoN, h1N] at h
                          have hOpNe2 : opBv.toNat ≠ 2 := fun h =>
                            (by assumption : opBv ≠ 2) (BitVec.eq_of_toNat_eq (by rw [h, h2N]))
                          exact ⟨rfl,
                            by unfold nbS bsp3dShiftNodeB; simp [hL1, beq_false_of_ne hOpNe2]; rfl,
                            by unfold nbS bsp3dShiftNodeB; simp [hL1],
                            by unfold nbS bsp3dShiftNodeB; simp [hL1]⟩
                      · ftactic =>
                          have hLNe1 : nb.isLeaf ≠ 1 := fun h =>
                            (by assumption : BitVec.ofNat 64 nb.isLeaf ≠ 1) (by simp [h])
                          have hAddCn : nABv + BitVec.ofNat 64 nb.childNeg =
                              BitVec.ofNat 64 (nABv.toNat + nb.childNeg) :=
                            BitVec.eq_of_toNat_eq (by
                              rw [BitVec.toNat_add, bv64_ofNat_toNat_b3 hbCn64,
                                  bv64_ofNat_toNat_b3 hCnB, Nat.mod_eq_of_lt hCnB])
                          have hAddCp : nABv + BitVec.ofNat 64 nb.childPos =
                              BitVec.ofNat 64 (nABv.toNat + nb.childPos) :=
                            BitVec.eq_of_toNat_eq (by
                              rw [BitVec.toNat_add, bv64_ofNat_toNat_b3 hbCp64,
                                  bv64_ofNat_toNat_b3 hCpB, Nat.mod_eq_of_lt hCpB])
                          sym =>
                            ftactic => apply wp_load64_b3 lbCn
                            fsteps_nogrp
                            ftactic => apply wp_load64_b3 lbCp
                            fsteps_nogrp
                            ftactic =>
                              exact ⟨rfl,
                                by unfold nbS bsp3dShiftNodeB; simp [beq_false_of_ne hLNe1]; rfl,
                                by unfold nbS bsp3dShiftNodeB; simp [beq_false_of_ne hLNe1]
                                   exact hAddCn,
                                by unfold nbS bsp3dShiftNodeB; simp [beq_false_of_ne hLNe1]
                                   exact hAddCp⟩
          · ftactic =>
              have hjEnd : j.toNat = b.length :=
                Nat.le_antisymm hjLe (Nat.le_of_not_lt (by rw [← hLenB64]; assumption))
              rw [hjEnd, ← hPartBLen, List.take_length, hPartBLen, Nat.sub_self] at hInv
              simp only [Bsp3DNodeSlots] at hInv
              fperm hInv

#assert_std3 brep_bsp3d_graft_part_b_wp

/-! ## 3. `brep_bsp3d_boolean_merge_wp` (`6`) -/

private theorem bv64_ofNat_eq_nat_b3 {n : Nat} (k : Nat) (hn : n < 2 ^ 64) (hk : k < 2 ^ 64)
    (h : BitVec.ofNat 64 n = BitVec.ofNat 64 k) : n = k := by
  have h1 := congrArg BitVec.toNat h
  rwa [bv64_ofNat_toNat_b3 hn, bv64_ofNat_toNat_b3 hk] at h1

private theorem bv64_eq_nat_b3 {v : BitVec 64} (k : Nat) (hk : k < 2 ^ 64)
    (h : v = BitVec.ofNat 64 k) : v.toNat = k := by
  rw [h, bv64_ofNat_toNat_b3 hk]

private theorem bsp3d_ptr_mul64_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (64 * a) + BitVec.ofNat 64 (64 * b) =
      p + BitVec.ofNat 64 (64 * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_add]

private theorem bsp3d_cond_eq_true {c : Bool} (h : BitVec.ofNat 64 (if c then 1 else 0) = 1#64) :
    c = true := by
  cases c with
  | true => rfl
  | false => exact absurd h (by decide)

private theorem bsp3d_cond_eq_false {c : Bool} (h : BitVec.ofNat 64 (if c then 1 else 0) ≠ 1#64) :
    c = false := by
  cases c with
  | true => exact absurd rfl h
  | false => rfl

private theorem fail5_iff_b3 {P : Prop} (h : ¬ P) : ((5 : BitVec 64) = 1#64 ↔ P) :=
  ⟨fun h5 => absurd h5 (by decide), fun hp => False.elim (h hp)⟩

private theorem bsp3dShiftNodeB_wf0_range {a b : List Bsp3DNodeModel} {op : Nat}
    (haLen : a.length < 2 ^ 57) (hWfB : Bsp3DFlatWf b) (hb0Lt : 0 < b.length)
    (hRo : bsp3dInI64Range (b[0]'hb0Lt).a ∧ bsp3dInI64Range (b[0]'hb0Lt).b ∧
      bsp3dInI64Range (b[0]'hb0Lt).c ∧ bsp3dInI64Range (b[0]'hb0Lt).d ∧
      (b[0]'hb0Lt).isLeaf < 2 ^ 64 ∧ (b[0]'hb0Lt).solid < 2 ^ 64) :
    let b0S := bsp3dShiftNodeB a.length op (b[0]'hb0Lt)
    bsp3dInI64Range b0S.a ∧ bsp3dInI64Range b0S.b ∧ bsp3dInI64Range b0S.c ∧
    bsp3dInI64Range b0S.d ∧ b0S.isLeaf < 2 ^ 64 ∧ b0S.solid < 2 ^ 64 ∧
    b0S.childNeg < 2 ^ 64 ∧ b0S.childPos < 2 ^ 64 := by
  have hSum64 : a.length + b.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add haLen
      (Nat.lt_of_le_of_lt hWfB.2.1 (show bsp3dMaxCount < 2 ^ 57 by decide))) (by decide)
  have hCnB : a.length + (b[0]'hb0Lt).childNeg < 2 ^ 64 :=
    bsp3d_child_add_lt_pow64 hSum64 (bsp3d_wf_childNeg_lt hWfB hb0Lt)
  have hCpB : a.length + (b[0]'hb0Lt).childPos < 2 ^ 64 :=
    bsp3d_child_add_lt_pow64 hSum64 (bsp3d_wf_childPos_lt hWfB hb0Lt)
  exact bsp3dShiftNodeB_range hRo.1 hRo.2.1 hRo.2.2.1 hRo.2.2.2.1 hRo.2.2.2.2.1 hRo.2.2.2.2.2
    hCnB hCpB

private theorem bsp3dNodeSlots_append_one_r {base : BitVec 64} {xs : List Bsp3DNodeModel}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64} (hRem : 0 < rem) (nd : Bsp3DNodeModel)
    (hR : bsp3dInI64Range nd.a ∧ bsp3dInI64Range nd.b ∧ bsp3dInI64Range nd.c ∧
      bsp3dInI64Range nd.d ∧ nd.isLeaf < 2 ^ 64 ∧ nd.solid < 2 ^ 64 ∧
      nd.childNeg < 2 ^ 64 ∧ nd.childPos < 2 ^ 64)
    (hm : (Bsp3DNodeArrayAt base xs ⋆
      Bsp3DNodeSlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 nd.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 nd.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 nd.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 nd.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 nd.isLeaf)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 nd.solid)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 nd.childNeg)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 nd.childPos)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (Bsp3DNodeArrayAt base (xs ++ [nd]) ⋆
      Bsp3DNodeSlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 :=
  bsp3dNodeSlots_append_one hRem nd hR.1 hR.2.1 hR.2.2.1 hR.2.2.2.1
    hR.2.2.2.2.1 hR.2.2.2.2.2.1 hR.2.2.2.2.2.2.1 hR.2.2.2.2.2.2.2 hm

public theorem brep_bsp3d_boolean_merge_wp (Γ : Env)
    (hWf : Γ.Has "brep_bsp3d_check_tree_wf" brepBsp3DCheckTreeWfSpec)
    (hPartB : Γ.Has "brep_bsp3d_graft_part_b" brepBsp3DGraftPartBSpec)
    (hPrune : Γ.Has "brep_bsp3d_prune_inplace" brepBsp3DPruneInplaceSpec) :
    ∀ xs m Q X, brepBsp3DBooleanMergeSpec xs m Q X →
      Func.wp Γ brep_bsp3d_boolean_merge.body xs m Q X := by
  dsimp [brep_bsp3d_boolean_merge]
  rintro ⟨aPtr, nABv, bPtr, nBBv, opBv, outPtr, ⟨⟩⟩ m Q X
    ⟨a, b, dstPtr, cap, count0, pad, R, rfl, rfl, haLen, hbLen, hCapLt, hm0, hRro, hQ⟩
  have hLenA64 := bv64_ofNat_toNat_b3 (n := a.length) (bsp3d_lt_pow64_of_lt_pow57 haLen)
  have hLenB64 := bv64_ofNat_toNat_b3 (n := b.length) (bsp3d_lt_pow64_of_lt_pow57 hbLen)
  have hSum64 : a.length + b.length < 2 ^ 64 :=
    Nat.lt_trans (Nat.add_lt_add haLen hbLen) (by decide)
  have hSumBv := bv64_add_ofNat (a := a.length) (b := b.length) hSum64
  have hSumToN : (BitVec.ofNat 64 a.length + BitVec.ofNat 64 b.length).toNat =
      a.length + b.length := by rw [hSumBv, bv64_ofNat_toNat_b3 hSum64]
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxN : BitVec.toNat (0x0FFFFFFF : BitVec 64) = bsp3dMaxCount := rfl
  have hmSp : ((Bsp3DBufAt outPtr dstPtr cap count0 pad ⋆ Bsp3DNodeSlots dstPtr cap) ⋆ R) m := by
    fperm hm0
  have hRoA0 := bsp3dNodeRoArrayAt_frame hmSp (fun mR h => (hRro mR h).1)
  have hRoB0 := bsp3dNodeRoArrayAt_frame hmSp (fun mR h => (hRro mR h).2)
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    bsp3dBufAt_loads (fperm% hm0 : (Bsp3DBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hCap64N := bv64_ofNat_toNat_b3 hCap64
  dsimp only [Func.wp, brep_bsp3d_boolean_merge_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr (Or.inr rfl)
    · ftactic => exact fail6_iff_b3 fun h => Nat.not_le_of_gt (by assumption) h.1
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic => intro _; rfl
    ftactic =>
      have hOpLe : opBv.toNat ≤ 2 := Nat.le_of_not_lt (by assumption)
      apply wp_call_of_spec; apply hWf
      dsimp only [vals, Arg.val, brepBsp3DCheckTreeWfSpec]
      refine ⟨a, rfl, hRoA0, fun rcA _ hWfAIff => ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr (Or.inr rfl)
        · ftactic => exact fail6_iff_b3 fun h =>
            (by assumption : rcA ≠ (1 : BitVec 64)) (hWfAIff.mpr h.2.1)
        · ftactic => intro h; exact absurd h (by decide)
        · ftactic => intro _; rfl
        ftactic =>
          have hWfA : Bsp3DFlatWf a := hWfAIff.mp (by assumption)
          apply wp_call_of_spec; apply hWf
          dsimp only [vals, Arg.val, brepBsp3DCheckTreeWfSpec]
          refine ⟨b, rfl, hRoB0, fun rcB _ hWfBIff => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inr (Or.inr rfl)
            · ftactic => exact fail6_iff_b3 fun h =>
                (by assumption : rcB ≠ (1 : BitVec 64)) (hWfBIff.mpr h.2.2.1)
            · ftactic => intro h; exact absurd h (by decide)
            · ftactic => intro _; rfl
            · ftactic => exact Or.inr (Or.inl rfl)
            · ftactic =>
                refine fail5_iff_b3 fun h => ?_
                have hGt : bsp3dMaxCount < a.length + b.length := by
                  rw [← hMaxN, ← Nat.mod_eq_of_lt hSum64]; assumption
                exact Nat.not_le_of_gt hGt h.2.2.2.1
            · ftactic => intro h; exact absurd h (by decide)
            · ftactic => intro _; rfl
            ftactic =>
              have hWfB : Bsp3DFlatWf b := hWfBIff.mp (by assumption)
              have hSumLeMax : a.length + b.length ≤ bsp3dMaxCount :=
                Nat.le_of_not_lt (by rw [← hMaxN, ← Nat.mod_eq_of_lt hSum64]; assumption)
              sym =>
                ftactic => apply wp_load64_b3 lDst
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lCap
                fsteps_nogrp
                · ftactic => exact Or.inr (Or.inl rfl)
                · ftactic =>
                    refine fail5_iff_b3 fun h => ?_
                    have hGt : cap < a.length + b.length := by
                      rw [← hCap64N, ← Nat.mod_eq_of_lt hSum64]; assumption
                    exact Nat.not_le_of_gt hGt h.2.2.2.2
                · ftactic => intro h; exact absurd h (by decide)
                · ftactic => intro _; rfl
                ftactic =>
                  have hSumLeCap : a.length + b.length ≤ cap :=
                    Nat.le_of_not_lt (by rw [← hCap64N, ← Nat.mod_eq_of_lt hSum64]; assumption)
                  have hb0Lt : 0 < b.length := hWfB.1
                  let b0 := b[0]'hb0Lt
                  let b0S := bsp3dShiftNodeB a.length opBv.toNat b0
                  have hGetB0 : b.getD 0 default = b0 := by
                    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb0Lt]; rfl
                  have hPtrB0 : bPtr + (0 : BitVec 64) * (64 : BitVec 64) =
                      bPtr + BitVec.ofNat 64 (64 * 0) := by congr 1
                  rcases hRoB0.2 0 hb0Lt with ⟨hb0aR, hb0bR, hb0cR, hb0dR, hb0L64, hb0S64, _, _,
                    lb0a, lb0b, lb0c, lb0d, lb0L, lb0S, lb0Cn, lb0Cp⟩
                  rw [← hPtrB0] at lb0a lb0b lb0c lb0d lb0L lb0S lb0Cn lb0Cp
                  have hb0Flds := bsp3dShiftNodeB_fields a.length opBv.toNat b0
                  have hb0SR := bsp3dShiftNodeB_wf0_range (op := opBv.toNat) haLen hWfB hb0Lt
                    ⟨hb0aR, hb0bR, hb0cR, hb0dR, hb0L64, hb0S64⟩
                  sym =>
                    ftactic => apply wp_load64_b3 lb0a
                    fsteps_nogrp
                    ftactic => apply wp_load64_b3 lb0b
                    fsteps_nogrp
                    ftactic => apply wp_load64_b3 lb0c
                    fsteps_nogrp
                    ftactic => apply wp_load64_b3 lb0d
                    fsteps_nogrp
                    ftactic => apply wp_load64_b3 lb0L
                    fsteps_nogrp
                    ftactic => apply wp_load64_b3 lb0S
                    fsteps_nogrp
                    ftactic =>
                      apply wp_join_group (ts := [i64, i64, i64])
                        (P := fun (solV, cnV, cpV, ()) m1 =>
                          m = m1 ∧ solV = BitVec.ofNat 64 b0S.solid ∧
                          cnV = BitVec.ofNat 64 b0S.childNeg ∧
                          cpV = BitVec.ofNat 64 b0S.childPos)
                      · rintro _Jb0 ⟨solV, cnV, cpV, ⟨⟩⟩ m1 ⟨rfl, rfl, rfl, rfl⟩
                        let partA : List Bsp3DNodeModel := a.map fun nd =>
                          if nd.isLeaf == 1 && bsp3dShouldGraftB opBv.toNat nd.solid then b0S
                          else nd
                        let partB : List Bsp3DNodeModel :=
                          b.map (bsp3dShiftNodeB a.length opBv.toNat)
                        have hPartALen : partA.length = a.length := List.length_map _
                        have hGraftEq : partA ++ partB = bsp3dGraftNodes a b opBv.toNat := by
                          unfold bsp3dGraftNodes; dsimp only [partA, partB, b0S, b0]
                          rw [hGetB0]
                        sym =>
                          fsteps_nogrp
                          ftactic =>
                            floop_inv
                              (inv := fun (i, ()) ml =>
                                i.toNat ≤ a.length ∧
                                (Bsp3DBufAt outPtr dstPtr cap count0 pad ⋆
                                 Bsp3DNodeArrayAt dstPtr (partA.take i.toNat) ⋆
                                 Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat))
                                   (cap - i.toNat) ⋆ R) ml)
                              (μ := fun (i, ()) => a.length - i.toNat)
                            · fjump
                              refine ⟨Nat.zero_le _, ?_⟩
                              rw [h0N]
                              simp only [List.take_zero, Bsp3DNodeArrayAt, Nat.mul_zero,
                                BitVec.add_zero, Nat.sub_zero]
                              fperm hm0
                            · rename_i ml ih hiLe hInvA
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    have hiLt : i.toNat < a.length := by rw [← hLenA64]; assumption
                                    have hi1Nat := bv64_add1_toNat_b3 (x := i)
                                      (bsp3d_lt_pow64_of_le_max
                                        (Nat.le_trans (Nat.succ_le_of_lt hiLt) hWfA.2.1))
                                    have hRoA := bsp3dNodeRoArrayAt_frame
                                      (fperm% hInvA : ((Bsp3DBufAt outPtr dstPtr cap count0 pad
                                        ⋆ Bsp3DNodeArrayAt dstPtr (partA.take i.toNat) ⋆
                                        Bsp3DNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat))
                                          (cap - i.toNat)) ⋆ R) ml)
                                      (fun mR h => (hRro mR h).1)
                                    rcases nodeRoArr_at_bv hRoA i hiLt with ⟨haR, hbR, hcR, hdR,
                                      hL64, hS64, hCn64, hCp64, la, lb, lc, ld, lL, lS, lCn, lCp⟩
                                    let nd := a[i.toNat]'hiLt
                                    let outNd : Bsp3DNodeModel :=
                                      if nd.isLeaf == 1 &&
                                          bsp3dShouldGraftB opBv.toNat nd.solid then b0S else nd
                                    have hTakeLen : (partA.take i.toNat).length = i.toNat :=
                                      List.length_take_of_le (hPartALen.symm ▸ hiLe)
                                    have hTakeSucc : partA.take (i.toNat + 1) =
                                        partA.take i.toNat ++ [outNd] := by
                                      rw [List.take_succ_eq_append_getElem (hPartALen.symm ▸ hiLt)]
                                      simp [partA, outNd, nd]
                                    have hiLtCap : i.toNat < cap :=
                                      Nat.lt_of_lt_of_le hiLt
                                        (Nat.le_trans (Nat.le_add_right _ _) hSumLeCap)
                                    have hStepM := bsp3dNodeSlots_append_one_r (base := dstPtr)
                                      (xs := partA.take i.toNat) (rem := cap - i.toNat)
                                      (Nat.sub_pos_of_lt hiLtCap)
                                      outNd (by
                                        dsimp only [outNd]; split
                                        · exact hb0SR
                                        · exact ⟨haR, hbR, hcR, hdR, hL64, hS64, hCn64, hCp64⟩)
                                      (by rw [hTakeLen]; fperm hInvA)
                                    rw [hTakeLen, ← bv64_mul64_b3 dstPtr i] at hStepM
                                    obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNextA⟩ :=
                                      hStepM
                                    sym =>
                                      ftactic => apply wp_load64_b3 la
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lb
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lc
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 ld
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lL
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lS
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lCn
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lCp
                                      fsteps_nogrp
                                      ftactic =>
                                        let gFlag : Nat :=
                                          if nd.isLeaf == 1 &&
                                              bsp3dShouldGraftB opBv.toNat nd.solid then 1
                                          else 0
                                        apply wp_join_group (ts := [i64])
                                          (P := fun (gv, ()) m2 =>
                                            ml = m2 ∧ gv = BitVec.ofNat 64 gFlag)
                                        · rintro _Jg ⟨gv, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
                                          sym =>
                                            fsteps_nogrp
                                            ftactic =>
                                              apply wp_join_group
                                                (ts := [i64, i64, i64, i64, i64, i64, i64, i64])
                                                (P := fun (va, vb, vc, vd, vl, vs, vcn, vcp, ())
                                                  m3 => ml = m3 ∧
                                                  va = BitVec.ofInt 64 outNd.a ∧
                                                  vb = BitVec.ofInt 64 outNd.b ∧
                                                  vc = BitVec.ofInt 64 outNd.c ∧
                                                  vd = BitVec.ofInt 64 outNd.d ∧
                                                  vl = BitVec.ofNat 64 outNd.isLeaf ∧
                                                  vs = BitVec.ofNat 64 outNd.solid ∧
                                                  vcn = BitVec.ofNat 64 outNd.childNeg ∧
                                                  vcp = BitVec.ofNat 64 outNd.childPos)
                                              · rintro _Jo ⟨va, vb, vc, vd, vl, vs, vcn, vcp, ⟨⟩⟩
                                                  m3 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    apply wp_store64_b3 ok0
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok1
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok2
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok3
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok4
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok5
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok6
                                                    sym => fsteps_nogrp; ftactic =>
                                                    apply wp_store64_b3 ok7
                                                    have hI1 : (i + (1 : BitVec 64)).toNat =
                                                        i.toNat + 1 := hi1Nat
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                          change a.length - (i + 1).toNat <
                                                            a.length - i.toNat
                                                          rw [hI1]
                                                          exact Nat.sub_lt_sub_left hiLt
                                                            (Nat.lt_succ_self _)
                                                      · ftactic =>
                                                          refine ⟨hI1 ▸ Nat.succ_le_of_lt hiLt, ?_⟩
                                                          rw [hI1, hTakeSucc, ← Nat.sub_sub]
                                                          fperm hNextA
                                              · intro Jo hJo
                                                sym =>
                                                  fsteps
                                                  · ftactic =>
                                                      have hCt := bsp3d_cond_eq_true
                                                        (by assumption :
                                                          BitVec.ofNat 64 gFlag = 1#64)
                                                      have hOutEq : outNd = b0S := by
                                                        dsimp only [outNd]; simp [hCt]
                                                      rw [hOutEq]
                                                      exact ⟨rfl, hb0Flds.1.symm ▸ rfl,
                                                        hb0Flds.2.1.symm ▸ rfl,
                                                        hb0Flds.2.2.1.symm ▸ rfl,
                                                        hb0Flds.2.2.2.1.symm ▸ rfl,
                                                        hb0Flds.2.2.2.2.symm ▸ rfl, rfl, rfl, rfl⟩
                                                  · ftactic =>
                                                      have hCf := bsp3d_cond_eq_false
                                                        (by assumption :
                                                          BitVec.ofNat 64 gFlag ≠ 1#64)
                                                      have hOutEq : outNd = nd := by
                                                        dsimp only [outNd]; simp [hCf]
                                                      rw [hOutEq]
                                                      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl,
                                                        rfl, rfl⟩
                                        · intro Jg hJg
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                have hL1 := bv64_ofNat_eq_nat_b3 1 hL64
                                                  (by decide) (by assumption)
                                                have hOp0 := bv64_eq_nat_b3 0 (by decide)
                                                  (by assumption : opBv = 0)
                                                have hS0 := bv64_ofNat_eq_nat_b3 0 hS64
                                                  (by decide) (by assumption)
                                                exact ⟨rfl, by
                                                  dsimp only [gFlag, bsp3dShouldGraftB, nd]
                                                  simp [hL1, hOp0, hS0]⟩
                                            · ftactic =>
                                                have hL1 := bv64_ofNat_eq_nat_b3 1 hL64
                                                  (by decide) (by assumption)
                                                have hOp0 := bv64_eq_nat_b3 0 (by decide)
                                                  (by assumption : opBv = 0)
                                                have hSNe0 : (a[i.toNat]'hiLt).solid ≠ 0 := fun h =>
                                                  (by assumption : BitVec.ofNat 64 nd.solid ≠ 0)
                                                    (by simp [nd, h])
                                                exact ⟨rfl, by
                                                  dsimp only [gFlag, bsp3dShouldGraftB, nd]
                                                  simp [hL1, hOp0, beq_false_of_ne hSNe0]⟩
                                            · ftactic =>
                                                have hL1 := bv64_ofNat_eq_nat_b3 1 hL64
                                                  (by decide) (by assumption)
                                                have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                                                  (by assumption : opBv ≠ 0)
                                                    (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                                                have hS1 := bv64_ofNat_eq_nat_b3 1 hS64
                                                  (by decide) (by assumption)
                                                exact ⟨rfl, by
                                                  dsimp only [gFlag, bsp3dShouldGraftB, nd]
                                                  simp [hL1, beq_false_of_ne hOpNe0, hS1]⟩
                                            · ftactic =>
                                                have hL1 := bv64_ofNat_eq_nat_b3 1 hL64
                                                  (by decide) (by assumption)
                                                have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                                                  (by assumption : opBv ≠ 0)
                                                    (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                                                have hSNe1 : (a[i.toNat]'hiLt).solid ≠ 1 := fun h =>
                                                  (by assumption : BitVec.ofNat 64 nd.solid ≠ 1)
                                                    (by simp [nd, h])
                                                exact ⟨rfl, by
                                                  dsimp only [gFlag, bsp3dShouldGraftB, nd]
                                                  simp [hL1, beq_false_of_ne hOpNe0,
                                                    beq_false_of_ne hSNe1]⟩
                                            · ftactic =>
                                                have hLNe1 : nd.isLeaf ≠ 1 := fun h =>
                                                  (by assumption : BitVec.ofNat 64 nd.isLeaf ≠ 1)
                                                    (by simp [h])
                                                exact ⟨rfl, by
                                                  dsimp only [gFlag]
                                                  simp [beq_false_of_ne hLNe1]⟩
                                · ftactic =>
                                    have hiEnd : i.toNat = a.length :=
                                      Nat.le_antisymm hiLe
                                        (Nat.le_of_not_lt (by rw [← hLenA64]; assumption))
                                    rw [hiEnd, ← hPartALen, List.take_length, hPartALen] at hInvA
                                    rw [bsp3d_sub_split_eq hSumLeCap,
                                      bsp3dNodeSlots_split_add, bsp3d_ptr_mul64_add] at hInvA
                                    let buf0 := Bsp3DBufAt outPtr dstPtr cap count0 pad
                                    let tSl := Bsp3DNodeSlots
                                      (dstPtr + BitVec.ofNat 64 (64 * (a.length + b.length)))
                                      (cap - (a.length + b.length))
                                    apply wp_call_of_spec; apply hPartB
                                    dsimp only [vals, Arg.val, brepBsp3DGraftPartBSpec]
                                    refine ⟨b, (buf0 ⋆ Bsp3DNodeArrayAt dstPtr partA ⋆ tSl ⋆ R),
                                      rfl, hWfB, by rw [hLenA64]; exact hSumLeMax, hOpLe,
                                      by rw [hLenA64]; fperm hInvA,
                                      fun mR h => bsp3dNodeRoArrayAt_frame
                                        (fperm% h :
                                          ((buf0 ⋆ Bsp3DNodeArrayAt dstPtr partA ⋆ tSl) ⋆ R) mR)
                                        (fun m0 h0 => (hRro m0 h0).2),
                                      fun mB hmB => ?_⟩
                                    rw [hLenA64] at hmB
                                    have hmG : (Bsp3DNodeArrayAt dstPtr
                                        (bsp3dGraftNodes a b opBv.toNat) ⋆
                                        (buf0 ⋆ tSl ⋆ R)) mB := by
                                      rw [← hGraftEq, bsp3dNodeArrayAt_append, hPartALen]
                                      fperm hmB
                                    have hWfG := bsp3dGraftNodes_wf hWfA hWfB hOpLe hSumLeMax
                                    have hGLen : (bsp3dGraftNodes a b opBv.toNat).length =
                                        a.length + b.length := by simp [bsp3dGraftNodes]
                                    have hGNE : (bsp3dGraftNodes a b opBv.toNat).isEmpty = false :=
                                      by have hP := hWfG.1
                                         cases h : bsp3dGraftNodes a b opBv.toNat with
                                         | nil => rw [h] at hP; simp at hP
                                         | cons _ _ => rfl
                                    apply wp_call_of_spec; apply hPrune
                                    dsimp only [vals, Arg.val, brepBsp3DPruneInplaceSpec]
                                    refine ⟨bsp3dGraftNodes a b opBv.toNat, _,
                                      by rw [hSumBv, hGLen], Or.inr hWfG, hmG, fun mPr _ hP => ?_⟩
                                    have hmPr := hP hWfG
                                    simp only [hGNE, Bool.false_eq_true, ↓reduceIte]
                                    have hCntLt : bsp3dPrunedCount
                                        (bsp3dGraftNodes a b opBv.toNat) < 2 ^ 64 := by
                                      unfold bsp3dPrunedCount; dsimp only; split
                                      · decide
                                      · exact bsp3d_lt_pow64_of_le_max
                                          (bsp3dPruneNodes_wf hWfG).2.1
                                    obtain ⟨okCnt, hmFin⟩ := bsp3dBufAt_store_count
                                      (bsp3dPrunedCount (bsp3dGraftNodes a b opBv.toNat)) hCntLt
                                      (fperm% hmPr : (buf0 ⋆ _) mPr)
                                    sym => fsteps_nogrp; ftactic =>
                                      apply wp_store64_b3 okCnt
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inl rfl
                                        · ftactic => exact ⟨fun _ => ⟨hOpLe, hWfA, hWfB,
                                            hSumLeMax, hSumLeCap⟩, fun _ => rfl⟩
                                        · ftactic => intro _; fperm hmFin
                                        · ftactic => intro h; exact False.elim (h rfl)
                      · intro Jb0 hJb0
                        sym =>
                          fsteps
                          · ftactic =>
                              have hL1 : b0.isLeaf = 1 :=
                                bv64_ofNat_eq_nat_b3 1 hb0L64 (by decide) (by assumption)
                              have hOp2 : opBv.toNat = 2 :=
                                bv64_eq_nat_b3 2 (by decide) (by assumption : opBv = 2)
                              have hSolLe : b0.solid ≤ 1 := by
                                rcases hWfB.2.2 0 hb0Lt with ⟨_, hs, _, _⟩ | ⟨h0, _⟩
                                · exact hs
                                · exact absurd (h0.symm.trans hL1) (by decide)
                              exact ⟨rfl,
                                by unfold b0S bsp3dShiftNodeB; simp [hL1, hOp2]
                                   exact bv64_sub1_ofNat_b3 hSolLe,
                                by unfold b0S bsp3dShiftNodeB; simp [hL1],
                                by unfold b0S bsp3dShiftNodeB; simp [hL1]⟩
                          · ftactic =>
                              have hL1 : b0.isLeaf = 1 :=
                                bv64_ofNat_eq_nat_b3 1 hb0L64 (by decide) (by assumption)
                              have hOpNe2 : opBv.toNat ≠ 2 := fun h =>
                                (by assumption : opBv ≠ 2)
                                  (BitVec.eq_of_toNat_eq (by rw [h, h2N]))
                              exact ⟨rfl,
                                by unfold b0S bsp3dShiftNodeB
                                   simp [hL1, beq_false_of_ne hOpNe2]; rfl,
                                by unfold b0S bsp3dShiftNodeB; simp [hL1],
                                by unfold b0S bsp3dShiftNodeB; simp [hL1]⟩
                          · ftactic =>
                              have hLNe1 : b0.isLeaf ≠ 1 := fun h =>
                                (by assumption : BitVec.ofNat 64 b0.isLeaf ≠ 1) (by simp [h])
                              have hCnB : a.length + b0.childNeg < 2 ^ 64 :=
                                bsp3d_child_add_lt_pow64 hSum64 (bsp3d_wf_childNeg_lt hWfB hb0Lt)
                              have hCpB : a.length + b0.childPos < 2 ^ 64 :=
                                bsp3d_child_add_lt_pow64 hSum64 (bsp3d_wf_childPos_lt hWfB hb0Lt)
                              sym =>
                                ftactic => apply wp_load64_b3 lb0Cn
                                fsteps_nogrp
                                ftactic => apply wp_load64_b3 lb0Cp
                                fsteps_nogrp
                                ftactic =>
                                  exact ⟨rfl,
                                    by unfold b0S bsp3dShiftNodeB
                                       simp [beq_false_of_ne hLNe1]; rfl,
                                    by unfold b0S bsp3dShiftNodeB; simp [beq_false_of_ne hLNe1]
                                       exact bv64_add_ofNat hCnB,
                                    by unfold b0S bsp3dShiftNodeB; simp [beq_false_of_ne hLNe1]
                                       exact bv64_add_ofNat hCpB⟩

#assert_std3 brep_bsp3d_boolean_merge_wp

/-! ## 4. `brep_bsp3d_classify_poly_wp` (`7`) -/

private theorem planeBounded_of_checks {pl : Plane3D}
    (haR : bsp3dInI64Range pl.a) (hbR : bsp3dInI64Range pl.b)
    (hcR : bsp3dInI64Range pl.c) (hdR : bsp3dInI64Range pl.d)
    (ha : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 pl.a).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hb : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 pl.b).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hc : ¬ BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 pl.c).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64)
    (hnz : ((BitVec.ofInt 64 pl.a ||| BitVec.ofInt 64 pl.b) ||| BitVec.ofInt 64 pl.c) ≠ 0#64)
    (hd : ¬ BitVec.toNat (549755813888 : BitVec 64) <
      ((BitVec.ofInt 64 pl.d).toNat + BitVec.toNat (274877906944 : BitVec 64)) % 2 ^ 64) :
    pl.Bounded := by
  have hA := bv64_coord_ok_b3 haR ha
  have hB := bv64_coord_ok_b3 hbR hb
  have hC := bv64_coord_ok_b3 hcR hc
  have hD := bv64_planeD_ok_b3 hdR hd
  refine ⟨hA.1, hA.2, hB.1, hB.2, hC.1, hC.2, hD.1, hD.2, ?_⟩
  apply Classical.byContradiction; intro hAll
  have haZ : pl.a = 0 := Classical.byContradiction fun h => hAll (Or.inl h)
  have hbZ : pl.b = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inl h))
  have hcZ : pl.c = 0 := Classical.byContradiction fun h => hAll (Or.inr (Or.inr h))
  exact hnz ((bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 pl.a) (BitVec.ofInt 64 pl.b)
    (BitVec.ofInt 64 pl.c)).mpr
    ⟨(bv64_ofInt_eq_zero_iff_b3 haR).mpr haZ,
     (bv64_ofInt_eq_zero_iff_b3 hbR).mpr hbZ,
     (bv64_ofInt_eq_zero_iff_b3 hcR).mpr hcZ⟩)

public theorem brep_bsp3d_classify_poly_wp (Γ : Env)
    (hEv : Γ.Has "brep_bsp3d_eval_plane" brepBsp3DEvalPlaneSpec) :
    ∀ xs m Q X, brepBsp3DClassifyPolySpec xs m Q X →
      Func.wp Γ brep_bsp3d_classify_poly.body xs m Q X := by
  dsimp [brep_bsp3d_classify_poly]
  rintro ⟨polyPtr, vertsPtr, nVertsBv, planePtr, ⟨⟩⟩ m Q X
    ⟨poly, verts, plNd, rfl, hPoly, hVerts, hPl, hQ⟩
  have hVLen := hVerts.1
  have hVLen64 := bv64_ofNat_toNat_b3 (n := verts.length) (Nat.lt_trans hVLen (by decide))
  have hMaxN : BitVec.toNat (0x0FFFFFFF : BitVec 64) = bsp3dMaxCount := rfl
  rcases hPoly with ⟨hpaR, hpbR, hpcR, hpdR, hvs64, hvc64, _, _,
    lpa, lpb, lpc, lpd, lvs, lvc, _, _⟩
  have ⟨hqaR, hqbR, hqcR, hqdR, _, _, _, _, lqa, lqb, lqc, lqd, _, _, _, _⟩ := hPl
  have hvsN := bv64_ofNat_toNat_b3 hvs64
  have hvcN := bv64_ofNat_toNat_b3 hvc64
  dsimp only [Func.wp, brep_bsp3d_classify_poly_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rintro ⟨hPWf, _⟩
        have hGt : bsp3dMaxCount < verts.length := by rw [← hMaxN, ← hVLen64]; assumption
        exact False.elim (Nat.not_le_of_gt hGt hPWf.1)
    · ftactic => intro _; rfl
    ftactic =>
      have hVLeMax : verts.length ≤ bsp3dMaxCount :=
        Nat.le_of_not_lt (by rw [← hMaxN, ← hVLen64]; assumption)
      sym =>
        ftactic => apply wp_load64_b3 lvs
        fsteps_nogrp
        ftactic => apply wp_load64_b3 lvc
        fsteps_nogrp
        · ftactic =>
            rintro ⟨hPWf, _⟩
            have hLt : poly.vCount < 3 := by rw [← hvcN]; assumption
            exact False.elim (Nat.not_le_of_gt hLt hPWf.2.1)
        · ftactic => intro _; rfl
        · ftactic =>
            rintro ⟨hPWf, _⟩
            have hGt : verts.length < poly.vStart := by rw [← hVLen64, ← hvsN]; assumption
            exact False.elim (Nat.not_le_of_gt hGt hPWf.2.2.1)
        · ftactic => intro _; rfl
        · ftactic =>
            have hVsLe : poly.vStart ≤ verts.length :=
              Nat.le_of_not_lt (by rw [← hVLen64, ← hvsN]; assumption)
            have hSubM := bv64_sub_mod_eq (Nat.lt_trans hVLen (by decide)) hvs64 hVsLe
            rintro ⟨hPWf, _⟩
            have hGt : verts.length - poly.vStart < poly.vCount := by
              rw [← hSubM, ← hvcN]; assumption
            exact False.elim (Nat.not_le_of_gt hGt hPWf.2.2.2.1)
        · ftactic => intro _; rfl
        ftactic =>
          have hVcGe3 : 3 ≤ poly.vCount := Nat.le_of_not_lt (by rw [← hvcN]; assumption)
          have hVsLe : poly.vStart ≤ verts.length :=
            Nat.le_of_not_lt (by rw [← hVLen64, ← hvsN]; assumption)
          have hSubM := bv64_sub_mod_eq (Nat.lt_trans hVLen (by decide)) hvs64 hVsLe
          have hVcLe : poly.vCount ≤ verts.length - poly.vStart :=
            Nat.le_of_not_lt (by rw [← hSubM, ← hvcN]; assumption)
          sym =>
            ftactic => apply wp_load64_b3 lpa
            fsteps_nogrp
            ftactic => apply wp_load64_b3 lpb
            fsteps_nogrp
            ftactic => apply wp_load64_b3 lpc
            fsteps_nogrp
            ftactic => apply wp_load64_b3 lpd
            fsteps_nogrp
            · ftactic =>
                have hBad := bv64_coord_fail_b3 hpaR (by assumption)
                rintro ⟨hPWf, _⟩; exact False.elim (hBad ⟨hPWf.2.2.2.2.1.1, hPWf.2.2.2.2.1.2.1⟩)
            · ftactic => intro _; rfl
            · ftactic =>
                have hBad := bv64_coord_fail_b3 hpbR (by assumption)
                rintro ⟨hPWf, _⟩
                exact False.elim (hBad ⟨hPWf.2.2.2.2.1.2.2.1, hPWf.2.2.2.2.1.2.2.2.1⟩)
            · ftactic => intro _; rfl
            · ftactic =>
                have hBad := bv64_coord_fail_b3 hpcR (by assumption)
                rintro ⟨hPWf, _⟩
                exact False.elim (hBad ⟨hPWf.2.2.2.2.1.2.2.2.2.1, hPWf.2.2.2.2.1.2.2.2.2.2.1⟩)
            · ftactic => intro _; rfl
            · ftactic =>
                have ⟨ha0, hb0, hc0⟩ := (bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 poly.a)
                  (BitVec.ofInt 64 poly.b) (BitVec.ofInt 64 poly.c)).mp (by assumption)
                have haZ := (bv64_ofInt_eq_zero_iff_b3 hpaR).mp ha0
                have hbZ := (bv64_ofInt_eq_zero_iff_b3 hpbR).mp hb0
                have hcZ := (bv64_ofInt_eq_zero_iff_b3 hpcR).mp hc0
                rintro ⟨hPWf, _⟩
                rcases hPWf.2.2.2.2.1.2.2.2.2.2.2.2.2 with h | h | h
                · exact False.elim (h haZ)
                · exact False.elim (h hbZ)
                · exact False.elim (h hcZ)
            · ftactic => intro _; rfl
            · ftactic =>
                have hBad := bv64_planeD_fail_b3 hpdR (by assumption)
                rintro ⟨hPWf, _⟩
                exact False.elim (hBad ⟨hPWf.2.2.2.2.1.2.2.2.2.2.2.1,
                  hPWf.2.2.2.2.1.2.2.2.2.2.2.2.1⟩)
            · ftactic => intro _; rfl
            ftactic =>
              rename_i hPaOk hPbOk hPcOk hPNzBv
              have hPolyPlBnd : poly.plane.Bounded :=
                planeBounded_of_checks hpaR hpbR hpcR hpdR hPaOk hPbOk hPcOk hPNzBv (by assumption)
              sym =>
                ftactic => apply wp_load64_b3 lqa
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lqb
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lqc
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lqd
                fsteps_nogrp
                · ftactic =>
                    have hBad := bv64_coord_fail_b3 hqaR (by assumption)
                    rintro ⟨_, hPlB⟩; exact False.elim (hBad ⟨hPlB.1, hPlB.2.1⟩)
                · ftactic => intro _; rfl
                · ftactic =>
                    have hBad := bv64_coord_fail_b3 hqbR (by assumption)
                    rintro ⟨_, hPlB⟩; exact False.elim (hBad ⟨hPlB.2.2.1, hPlB.2.2.2.1⟩)
                · ftactic => intro _; rfl
                · ftactic =>
                    have hBad := bv64_coord_fail_b3 hqcR (by assumption)
                    rintro ⟨_, hPlB⟩
                    exact False.elim (hBad ⟨hPlB.2.2.2.2.1, hPlB.2.2.2.2.2.1⟩)
                · ftactic => intro _; rfl
                · ftactic =>
                    have ⟨ha0, hb0, hc0⟩ := (bv64_or3_eq_zero_iff_b3 (BitVec.ofInt 64 plNd.a)
                      (BitVec.ofInt 64 plNd.b) (BitVec.ofInt 64 plNd.c)).mp (by assumption)
                    have haZ := (bv64_ofInt_eq_zero_iff_b3 hqaR).mp ha0
                    have hbZ := (bv64_ofInt_eq_zero_iff_b3 hqbR).mp hb0
                    have hcZ := (bv64_ofInt_eq_zero_iff_b3 hqcR).mp hc0
                    rintro ⟨_, hPlB⟩
                    rcases hPlB.2.2.2.2.2.2.2.2 with h | h | h
                    · exact False.elim (h haZ)
                    · exact False.elim (h hbZ)
                    · exact False.elim (h hcZ)
                · ftactic => intro _; rfl
                · ftactic =>
                    have hBad := bv64_planeD_fail_b3 hqdR (by assumption)
                    rintro ⟨_, hPlB⟩
                    exact False.elim (hBad ⟨hPlB.2.2.2.2.2.2.1, hPlB.2.2.2.2.2.2.2.1⟩)
                · ftactic => intro _; rfl
                ftactic =>
                  rename_i hQaOk hQbOk hQcOk hQNzBv
                  have hPlNdBnd : plNd.plane.Bounded :=
                    planeBounded_of_checks hqaR hqbR hqcR hqdR hQaOk hQbOk hQcOk hQNzBv
                      (by assumption)
                  floop_inv
                    (inv := fun (hasNeg, hasPos, k, ()) ml =>
                      ml = m ∧ k.toNat ≤ poly.vCount ∧
                      (∀ j, j < k.toNat → (verts.getD (poly.vStart + j) default).pt.Bounded) ∧
                      (hasNeg = 0#64 ∨ hasNeg = 1#64) ∧
                      (hasPos = 0#64 ∨ hasPos = 1#64) ∧
                      (hasNeg = 1#64 ↔ ∃ j, j < k.toNat ∧
                        evalPlaneInt (verts.getD (poly.vStart + j) default).pt plNd.plane < 0) ∧
                      (hasPos = 1#64 ↔ ∃ j, j < k.toNat ∧
                        0 < evalPlaneInt (verts.getD (poly.vStart + j) default).pt plNd.plane))
                    (μ := fun (_, _, k, ()) => poly.vCount - k.toNat)
                  · fjump
                    refine ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _),
                      Or.inl rfl, Or.inl rfl,
                      ⟨fun h => absurd h (by decide),
                        fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩,
                      ⟨fun h => absurd h (by decide),
                        fun ⟨_, hj, _⟩ => absurd hj (Nat.not_lt_zero _)⟩⟩
                  · rename_i ih hkLe hPrevB hNegB hPosB hNegIff hPosIff
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hkLt : k.toNat < poly.vCount := by rw [← hvcN]; assumption
                          have hVcMax : poly.vCount ≤ bsp3dMaxCount :=
                            Nat.le_trans hVcLe (Nat.le_trans (Nat.sub_le _ _) hVLeMax)
                          have hk1Nat := bv64_add1_toNat_b3 (x := k)
                            (bsp3d_lt_pow64_of_le_max
                              (Nat.le_trans (Nat.succ_le_of_lt hkLt) hVcMax))
                          have hviLt : poly.vStart + k.toNat < verts.length :=
                            Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hkLt hVcLe)
                              poly.vStart) (by rw [Nat.add_sub_cancel' hVsLe]; exact Nat.le_refl _)
                          have hvi64 : poly.vStart + k.toNat < 2 ^ 64 :=
                            bsp3d_lt_pow64_of_le_max (Nat.le_trans (Nat.le_of_lt hviLt) hVLeMax)
                          have hviBv : BitVec.ofNat 64 poly.vStart + k =
                              BitVec.ofNat 64 (poly.vStart + k.toNat) := by
                            apply BitVec.eq_of_toNat_eq
                            rw [BitVec.toNat_add, hvsN, bv64_ofNat_toNat_b3 hvi64,
                                Nat.mod_eq_of_lt hvi64]
                          have hVRo := hVerts.2 (poly.vStart + k.toNat) hviLt
                          let vt := verts[poly.vStart + k.toNat]'hviLt
                          have hGetV : verts.getD (poly.vStart + k.toNat) default = vt := by
                            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hviLt]; rfl
                          have hPtrV : vertsPtr + (BitVec.ofNat 64 poly.vStart + k) *
                              (32 : BitVec 64) =
                              vertsPtr + BitVec.ofNat 64 (32 * (poly.vStart + k.toNat)) := by
                            rw [hviBv, bv64_mul32_b3, bv64_ofNat_toNat_b3 hvi64]
                          rcases hVRo with ⟨hvxR, hvyR, hvzR, _, lvx, lvy, lvz, _⟩
                          rw [← hPtrV] at lvx lvy lvz
                          sym =>
                            ftactic => apply wp_load64_b3 lvx
                            fsteps_nogrp
                            ftactic => apply wp_load64_b3 lvy
                            fsteps_nogrp
                            ftactic => apply wp_load64_b3 lvz
                            fsteps_nogrp
                            ftactic =>
                              apply wp_call_of_spec
                              apply hEv; dsimp only [vals, Arg.val, brepBsp3DEvalPlaneSpec]
                              refine ⟨plNd, hPl, fun s hSGood hSBad => ?_⟩
                              have hPtEq : (⟨(BitVec.ofInt 64 vt.x).toInt,
                                  (BitVec.ofInt 64 vt.y).toInt,
                                  (BitVec.ofInt 64 vt.z).toInt⟩ : Pt3Int) = vt.pt := by
                                unfold Bsp3DVertModel.pt
                                rw [bv64_ofInt_toInt_b3 hvxR, bv64_ofInt_toInt_b3 hvyR,
                                    bv64_ofInt_toInt_b3 hvzR]
                              rw [hPtEq] at hSGood hSBad
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rintro ⟨hPWf, _⟩
                                    have hVB : vt.pt.Bounded := by
                                      rw [← hGetV]; exact hPWf.2.2.2.2.2 k.toNat hkLt
                                    have hSEq := hSGood ⟨hPlNdBnd, hVB⟩
                                    have hS2 : s = (2 : BitVec 64) := by assumption
                                    rw [hSEq] at hS2
                                    have hEq2 := (bv64_ofInt_eq_iff_b3
                                      (bsp3d_i64_range_sgn _) bsp3d_i64_range_2).mp hS2
                                    unfold bspIntSign at hEq2
                                    split at hEq2
                                    · exact absurd hEq2 (by decide)
                                    · split at hEq2 <;> exact absurd hEq2 (by decide)
                                · ftactic => intro _; rfl
                                ftactic =>
                                  have hVB : vt.pt.Bounded := Classical.byContradiction fun hnb =>
                                    (by assumption : s ≠ (2 : BitVec 64))
                                      (hSBad fun ⟨_, hb⟩ => hnb hb)
                                  have hSEq := hSGood ⟨hPlNdBnd, hVB⟩
                                  have hSgnR := bsp3d_i64_range_sgn (evalPlaneInt vt.pt plNd.plane)
                                  have h0R := bsp3d_i64_range_0
                                  have hPrevB' : ∀ j, j < k.toNat + 1 →
                                      (verts.getD (poly.vStart + j) default).pt.Bounded := by
                                    intro j hj
                                    by_cases hjk : j = k.toNat
                                    · subst hjk; rw [hGetV]; exact hVB
                                    · exact hPrevB j (bsp3d_lt_of_le_succ_ne hj hjk)
                                  have hK1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := hk1Nat
                                  apply wp_join_group (ts := [i64, i64])
                                    (P := fun (hn', hp', ()) ml' =>
                                      m = ml' ∧ (hn' = 0#64 ∨ hn' = 1#64) ∧
                                      (hp' = 0#64 ∨ hp' = 1#64) ∧
                                      (hn' = 1#64 ↔ ∃ j, j < k.toNat + 1 ∧
                                        evalPlaneInt (verts.getD (poly.vStart + j) default).pt
                                          plNd.plane < 0) ∧
                                      (hp' = 1#64 ↔ ∃ j, j < k.toNat + 1 ∧
                                        0 < evalPlaneInt (verts.getD (poly.vStart + j) default).pt
                                          plNd.plane))
                                  · rintro _Jk ⟨hn', hp', ⟨⟩⟩ ml' ⟨rfl, hnb', hpb', hni', hpi'⟩
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          change poly.vCount - (k + 1).toNat <
                                            poly.vCount - k.toNat
                                          rw [hK1]
                                          exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
                                      · ftactic =>
                                          exact ⟨rfl, hK1 ▸ Nat.succ_le_of_lt hkLt,
                                            by rw [hK1]; exact hPrevB', hnb',
                                            hpb', by rw [hK1]; exact hni', by rw [hK1]; exact hpi'⟩
                                  · intro Jk hJk
                                    sym =>
                                      fsteps
                                      · ftactic =>
                                          have hSlt : s.slt 0#64 = true := by assumption
                                          rw [hSEq] at hSlt
                                          have hNeg :=
                                            (bv64_ofInt_slt_true_iff_b3 hSgnR h0R).mp hSlt
                                          have hEvNeg : evalPlaneInt vt.pt plNd.plane < 0 := by
                                            unfold bspIntSign at hNeg; split at hNeg
                                            · assumption
                                            · split at hNeg <;> exact absurd hNeg (by decide)
                                          refine ⟨rfl, Or.inr rfl, hPosB,
                                            ⟨fun _ => ⟨k.toNat, Nat.lt_succ_self _,
                                              by rwa [hGetV]⟩,
                                             fun _ => rfl⟩, ?_⟩
                                          rw [hPosIff]
                                          exact ⟨fun ⟨j, hj, hgt⟩ => ⟨j, Nat.lt_succ_of_lt hj, hgt⟩,
                                            fun ⟨j, hj, hgt⟩ => by
                                              by_cases hjk : j = k.toNat
                                              · subst hjk; rw [hGetV] at hgt
                                                exact absurd (Int.lt_trans hgt hEvNeg)
                                                  (Int.lt_irrefl _)
                                              · exact ⟨j, bsp3d_lt_of_le_succ_ne hj hjk, hgt⟩⟩
                                      · ftactic =>
                                          have hSge : s.slt 0#64 = false := by assumption
                                          have hSgt : (0#64 : BitVec 64).slt s = true := by
                                            assumption
                                          rw [hSEq] at hSge hSgt
                                          have hPos :=
                                            (bv64_ofInt_slt_true_iff_b3 h0R hSgnR).mp hSgt
                                          have hEvPos : 0 < evalPlaneInt vt.pt plNd.plane := by
                                            unfold bspIntSign at hPos; split at hPos
                                            · exact absurd hPos (by decide)
                                            · split at hPos
                                              · assumption
                                              · exact absurd hPos (by decide)
                                          refine ⟨rfl, hNegB, Or.inr rfl, ?_,
                                            ⟨fun _ => ⟨k.toNat, Nat.lt_succ_self _,
                                              by rwa [hGetV]⟩,
                                             fun _ => rfl⟩⟩
                                          rw [hNegIff]
                                          exact ⟨fun ⟨j, hj, hlt⟩ => ⟨j, Nat.lt_succ_of_lt hj, hlt⟩,
                                            fun ⟨j, hj, hlt⟩ => by
                                              by_cases hjk : j = k.toNat
                                              · subst hjk; rw [hGetV] at hlt
                                                exact absurd (Int.lt_trans hEvPos hlt)
                                                  (Int.lt_irrefl _)
                                              · exact ⟨j, bsp3d_lt_of_le_succ_ne hj hjk, hlt⟩⟩
                                      · ftactic =>
                                          have hSge : s.slt 0#64 = false := by assumption
                                          have hSle : (0#64 : BitVec 64).slt s = false := by
                                            assumption
                                          rw [hSEq] at hSge hSle
                                          have hGe :=
                                            (bv64_ofInt_slt_false_iff_b3 hSgnR h0R).mp hSge
                                          have hLe :=
                                            (bv64_ofInt_slt_false_iff_b3 h0R hSgnR).mp hSle
                                          have hEv0 : evalPlaneInt vt.pt plNd.plane = 0 := by
                                            by_cases h1 : evalPlaneInt vt.pt plNd.plane < 0
                                            · simp [bspIntSign, h1] at hGe
                                            · by_cases h2 : 0 < evalPlaneInt vt.pt plNd.plane
                                              · simp [bspIntSign, h1, h2] at hLe
                                              · exact Int.le_antisymm (Int.not_lt.mp h2)
                                                  (Int.not_lt.mp h1)
                                          refine ⟨rfl, hNegB, hPosB, ?_, ?_⟩
                                          · rw [hNegIff]
                                            exact ⟨fun ⟨j, hj, hlt⟩ =>
                                                ⟨j, Nat.lt_succ_of_lt hj, hlt⟩,
                                              fun ⟨j, hj, hlt⟩ => by
                                                by_cases hjk : j = k.toNat
                                                · subst hjk; rw [hGetV, hEv0] at hlt
                                                  exact absurd hlt (Int.lt_irrefl _)
                                                · exact ⟨j, bsp3d_lt_of_le_succ_ne hj hjk, hlt⟩⟩
                                          · rw [hPosIff]
                                            exact ⟨fun ⟨j, hj, hgt⟩ =>
                                                ⟨j, Nat.lt_succ_of_lt hj, hgt⟩,
                                              fun ⟨j, hj, hgt⟩ => by
                                                by_cases hjk : j = k.toNat
                                                · subst hjk; rw [hGetV, hEv0] at hgt
                                                  exact absurd hgt (Int.lt_irrefl _)
                                                · exact ⟨j, bsp3d_lt_of_le_succ_ne hj hjk, hgt⟩⟩
                      · ftactic =>
                          have hkEnd : k.toNat = poly.vCount :=
                            Nat.le_antisymm hkLe (Nat.le_of_not_lt (by rw [← hvcN]; assumption))
                          have hPolyWf : Bsp3DPolyWf verts poly :=
                            ⟨hVLeMax, hVcGe3, hVsLe, hVcLe, hPolyPlBnd,
                              by rw [← hkEnd]; exact hPrevB⟩
                          have hAux := classifyPolyAux_iff_exists verts poly.vStart plNd.plane
                            poly.vCount false false
                          have hHN : (classifyPolyAux verts poly.vStart plNd.plane poly.vCount
                              false false).1 = true ↔ hasNeg = 1#64 := by
                            rw [hAux.1, hNegIff, hkEnd]; simp
                          have hHP : (classifyPolyAux verts poly.vStart plNd.plane poly.vCount
                              false false).2 = true ↔ hasPos = 1#64 := by
                            rw [hAux.2, hPosIff, hkEnd]; simp
                          have hDotBnd := planeNormalDot_in_i64 hPolyPlBnd hPlNdBnd
                          have hDotR : bsp3dInI64Range (planeNormalDot poly.plane plNd.plane) :=
                            ⟨hDotBnd.2.2.2.2.2.2.2.2.2.2.1, hDotBnd.2.2.2.2.2.2.2.2.2.2.2⟩
                          have hDotEq : BitVec.ofInt 64 poly.a * BitVec.ofInt 64 plNd.a +
                              BitVec.ofInt 64 poly.b * BitVec.ofInt 64 plNd.b +
                              BitVec.ofInt 64 poly.c * BitVec.ofInt 64 plNd.c =
                              BitVec.ofInt 64 (planeNormalDot poly.plane plNd.plane) := by
                            rw [bv64_ofInt_mul_b3, bv64_ofInt_mul_b3, bv64_ofInt_mul_b3,
                                bv64_ofInt_add_b3, bv64_ofInt_add_b3]; rfl
                          have h0R := bsp3d_i64_range_0
                          have mkN0 : hasNeg ≠ 1 → (classifyPolyAux verts poly.vStart plNd.plane
                              poly.vCount false false).1 = false := fun h =>
                            Bool.eq_false_iff.mpr fun ht => h (hHN.mp ht)
                          have mkP0 : hasPos ≠ 1 → (classifyPolyAux verts poly.vStart plNd.plane
                              poly.vCount false false).2 = false := fun h =>
                            Bool.eq_false_iff.mpr fun ht => h (hHP.mp ht)
                          sym =>
                            fsteps
                            · ftactic =>
                                intro _; unfold classifyPoly
                                simp [hHN.mpr (by assumption), hHP.mpr (by assumption),
                                  PlaneSide.toNat]
                            · ftactic => intro hn; exact False.elim (hn ⟨hPolyWf, hPlNdBnd⟩)
                            · ftactic =>
                                intro _; unfold classifyPoly
                                simp [hHN.mpr (by assumption), mkP0 (by assumption),
                                  PlaneSide.toNat]
                            · ftactic => intro hn; exact False.elim (hn ⟨hPolyWf, hPlNdBnd⟩)
                            · ftactic =>
                                intro _; unfold classifyPoly
                                simp [mkN0 (by assumption), hHP.mpr (by assumption),
                                  PlaneSide.toNat]
                            · ftactic => intro hn; exact False.elim (hn ⟨hPolyWf, hPlNdBnd⟩)
                            · ftactic =>
                                intro _
                                have hSgt : (0#64 : BitVec 64).slt
                                    (BitVec.ofInt 64 poly.a * BitVec.ofInt 64 plNd.a +
                                     BitVec.ofInt 64 poly.b * BitVec.ofInt 64 plNd.b +
                                     BitVec.ofInt 64 poly.c * BitVec.ofInt 64 plNd.c) = true := by
                                  assumption
                                rw [hDotEq] at hSgt
                                have hDPos := (bv64_ofInt_slt_true_iff_b3 h0R hDotR).mp hSgt
                                unfold classifyPoly
                                simp [mkN0 (by assumption), mkP0 (by assumption), hDPos,
                                  PlaneSide.toNat]
                            · ftactic => intro hn; exact False.elim (hn ⟨hPolyWf, hPlNdBnd⟩)
                            · ftactic =>
                                intro _
                                have hSlt : (BitVec.ofInt 64 poly.a * BitVec.ofInt 64 plNd.a +
                                     BitVec.ofInt 64 poly.b * BitVec.ofInt 64 plNd.b +
                                     BitVec.ofInt 64 poly.c * BitVec.ofInt 64 plNd.c).slt 0#64
                                     = true := by assumption
                                rw [hDotEq] at hSlt
                                have hDNeg := (bv64_ofInt_slt_true_iff_b3 hDotR h0R).mp hSlt
                                unfold classifyPoly
                                simp [mkN0 (by assumption), mkP0 (by assumption), hDNeg,
                                      show ¬ 0 < planeNormalDot poly.plane plNd.plane from
                                        fun h => Int.lt_irrefl _ (Int.lt_trans h hDNeg),
                                      PlaneSide.toNat]
                            · ftactic => intro hn; exact False.elim (hn ⟨hPolyWf, hPlNdBnd⟩)
                            · ftactic =>
                                intro _
                                have h1 : (0#64 : BitVec 64).slt
                                    (BitVec.ofInt 64 poly.a * BitVec.ofInt 64 plNd.a +
                                     BitVec.ofInt 64 poly.b * BitVec.ofInt 64 plNd.b +
                                     BitVec.ofInt 64 poly.c * BitVec.ofInt 64 plNd.c) = false := by
                                  assumption
                                have h2 : (BitVec.ofInt 64 poly.a * BitVec.ofInt 64 plNd.a +
                                     BitVec.ofInt 64 poly.b * BitVec.ofInt 64 plNd.b +
                                     BitVec.ofInt 64 poly.c * BitVec.ofInt 64 plNd.c).slt 0#64
                                     = false := by assumption
                                rw [hDotEq] at h1 h2
                                have hLe := (bv64_ofInt_slt_false_iff_b3 h0R hDotR).mp h1
                                have hGe := (bv64_ofInt_slt_false_iff_b3 hDotR h0R).mp h2
                                have hD0 : planeNormalDot poly.plane plNd.plane = 0 :=
                                  Int.le_antisymm hLe hGe
                                unfold classifyPoly
                                simp [mkN0 (by assumption), mkP0 (by assumption), hD0,
                                  PlaneSide.toNat]
                            · ftactic => intro hn; exact False.elim (hn ⟨hPolyWf, hPlNdBnd⟩)

#assert_std3 brep_bsp3d_classify_poly_wp

/-! ## 5. `brep_bsp3d_check_poly_wf_wp` (`7b`) -/

public theorem brep_bsp3d_check_poly_wf_wp (Γ : Env) :
    ∀ xs m Q X, brepBsp3DCheckPolyWfSpec xs m Q X →
      Func.wp Γ brep_bsp3d_check_poly_wf.body xs m Q X := by
  dsimp [brep_bsp3d_check_poly_wf]
  rintro ⟨polyPtr, vertsPtr, nVertsBv, ⟨⟩⟩ m Q X ⟨poly, verts, rfl, hPoly, hVerts, hQ⟩
  have hVLen := hVerts.1
  have hVLen64 := bv64_ofNat_toNat_b3 (n := verts.length) (Nat.lt_trans hVLen (by decide))
  have hMaxN : BitVec.toNat (0x0FFFFFFF : BitVec 64) = bsp3dMaxCount := rfl
  rcases hPoly with ⟨hpaR, hpbR, hpcR, hpdR, hvs64, hvc64, _, _,
    lpa, lpb, lpc, lpd, lvs, lvc, _, _⟩
  have hvsN := bv64_ofNat_toNat_b3 hvs64
  have hvcN := bv64_ofNat_toNat_b3 hvc64
  dsimp only [Func.wp, brep_bsp3d_check_poly_wf_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        refine fail6_iff_b3 fun h => ?_
        have hGt : bsp3dMaxCount < verts.length := by rw [← hMaxN, ← hVLen64]; assumption
        exact Nat.not_le_of_gt hGt h.1
    ftactic =>
      have hVLeMax : verts.length ≤ bsp3dMaxCount :=
        Nat.le_of_not_lt (by rw [← hMaxN, ← hVLen64]; assumption)
      sym =>
        ftactic => apply wp_load64_b3 lvc
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            refine fail6_iff_b3 fun h => ?_
            have hLt : poly.vCount < 3 := by rw [← hvcN]; assumption
            exact Nat.not_le_of_gt hLt h.2.1
        ftactic =>
          have hVcGe3 : 3 ≤ poly.vCount := Nat.le_of_not_lt (by rw [← hvcN]; assumption)
          sym =>
            ftactic => apply wp_load64_b3 lvs
            fsteps_nogrp
            · ftactic => exact Or.inr rfl
            · ftactic =>
                refine fail6_iff_b3 fun h => ?_
                have hGt : verts.length < poly.vStart := by rw [← hVLen64, ← hvsN]; assumption
                exact Nat.not_le_of_gt hGt h.2.2.1
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hVsLe : poly.vStart ≤ verts.length :=
                  Nat.le_of_not_lt (by rw [← hVLen64, ← hvsN]; assumption)
                have hSubM := bv64_sub_mod_eq (Nat.lt_trans hVLen (by decide)) hvs64 hVsLe
                refine fail6_iff_b3 fun h => ?_
                have hGt : verts.length - poly.vStart < poly.vCount := by
                  rw [← hSubM, ← hvcN]; assumption
                exact Nat.not_le_of_gt hGt h.2.2.2.1
            ftactic =>
              have hVsLe : poly.vStart ≤ verts.length :=
                Nat.le_of_not_lt (by rw [← hVLen64, ← hvsN]; assumption)
              have hSubM := bv64_sub_mod_eq (Nat.lt_trans hVLen (by decide)) hvs64 hVsLe
              have hVcLe : poly.vCount ≤ verts.length - poly.vStart :=
                Nat.le_of_not_lt (by rw [← hSubM, ← hvcN]; assumption)
              sym =>
                ftactic => apply wp_load64_b3 lpa
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lpb
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lpc
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lpd
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hBad := bv64_coord_fail_b3 hpaR (by assumption)
                    exact fail6_iff_b3 fun h => hBad ⟨h.2.2.2.2.1.1, h.2.2.2.2.1.2.1⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hBad := bv64_coord_fail_b3 hpbR (by assumption)
                    exact fail6_iff_b3 fun h => hBad ⟨h.2.2.2.2.1.2.2.1, h.2.2.2.2.1.2.2.2.1⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hBad := bv64_coord_fail_b3 hpcR (by assumption)
                    exact fail6_iff_b3 fun h =>
                      hBad ⟨h.2.2.2.2.1.2.2.2.2.1, h.2.2.2.2.1.2.2.2.2.2.1⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hBad := bv64_planeD_fail_b3 hpdR (by assumption)
                    exact fail6_iff_b3 fun h =>
                      hBad ⟨h.2.2.2.2.1.2.2.2.2.2.2.1, h.2.2.2.2.1.2.2.2.2.2.2.2.1⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have ⟨hza, hzb, hzc⟩ := (bv64_or3_eq_zero_iff_b3
                      (BitVec.ofInt 64 poly.a) (BitVec.ofInt 64 poly.b)
                      (BitVec.ofInt 64 poly.c)).mp (by assumption)
                    have ha0 := (bv64_ofInt_eq_zero_iff_b3 hpaR).mp hza
                    have hb0 := (bv64_ofInt_eq_zero_iff_b3 hpbR).mp hzb
                    have hc0 := (bv64_ofInt_eq_zero_iff_b3 hpcR).mp hzc
                    exact fail6_iff_b3 fun h => by
                      have hnz := h.2.2.2.2.1.2.2.2.2.2.2.2.2
                      rcases hnz with h1 | h1 | h1
                      · exact h1 ha0
                      · exact h1 hb0
                      · exact h1 hc0
                ftactic =>
                  rename_i hpaOk hpbOk hpcOk hpdOk
                  have hPolyPlBnd : poly.plane.Bounded :=
                    planeBounded_of_checks (pl := poly.plane) hpaR hpbR hpcR hpdR
                      hpaOk hpbOk hpcOk (by assumption) hpdOk
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      floop_inv
                        (inv := fun (k, ()) ml =>
                          ml = m ∧ k.toNat ≤ poly.vCount ∧
                          ∀ j, j < k.toNat → (verts.getD (poly.vStart + j) default).pt.Bounded)
                        (μ := fun (k, ()) => poly.vCount - k.toNat)
                      · fjump
                        exact ⟨rfl, Nat.zero_le _, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
                      · rename_i ih hkLe hPrevB
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hkLt : k.toNat < poly.vCount := by rw [← hvcN]; assumption
                              have hVcMax : poly.vCount ≤ bsp3dMaxCount :=
                                Nat.le_trans hVcLe (Nat.le_trans (Nat.sub_le _ _) hVLeMax)
                              have hK1Nat := bv64_add1_toNat_b3 (x := k)
                                (bsp3d_lt_pow64_of_le_max
                                  (Nat.le_trans (Nat.succ_le_of_lt hkLt) hVcMax))
                              have hViLt : poly.vStart + k.toNat < verts.length :=
                                Nat.lt_of_lt_of_le
                                  (Nat.add_lt_add_left (Nat.lt_of_lt_of_le hkLt hVcLe) poly.vStart)
                                  (by rw [Nat.add_sub_cancel' hVsLe]; exact Nat.le_refl _)
                              have hVi64 : poly.vStart + k.toNat < 2 ^ 64 :=
                                bsp3d_lt_pow64_of_le_max
                                  (Nat.le_trans (Nat.le_of_lt hViLt) hVLeMax)
                              have hViBv : BitVec.ofNat 64 poly.vStart + k =
                                  BitVec.ofNat 64 (poly.vStart + k.toNat) := by
                                apply BitVec.eq_of_toNat_eq
                                rw [BitVec.toNat_add, hvsN,
                                    bv64_ofNat_toNat_b3 hVi64, Nat.mod_eq_of_lt hVi64]
                              have hViN : (BitVec.ofNat 64 poly.vStart + k).toNat =
                                  poly.vStart + k.toNat := by
                                rw [hViBv, bv64_ofNat_toNat_b3 hVi64]
                              have hVRo := hVerts.2 (poly.vStart + k.toNat) hViLt
                              let vt := verts[poly.vStart + k.toNat]'hViLt
                              have hGetV : verts.getD (poly.vStart + k.toNat) default = vt := by
                                rw [List.getD_eq_getElem?_getD,
                                    List.getElem?_eq_getElem hViLt]; rfl
                              have hPtrV : vertsPtr +
                                  (BitVec.ofNat 64 poly.vStart + k) * (32 : BitVec 64) =
                                  vertsPtr + BitVec.ofNat 64 (32 * (poly.vStart + k.toNat)) := by
                                rw [bv64_mul32_b3, hViN]
                              rcases hVRo with ⟨hvxR, hvyR, hvzR, _, lvx, lvy, lvz, _⟩
                              rw [← hPtrV] at lvx lvy lvz
                              sym =>
                                ftactic => apply wp_load64_b3 lvx
                                fsteps_nogrp
                                ftactic => apply wp_load64_b3 lvy
                                fsteps_nogrp
                                ftactic => apply wp_load64_b3 lvz
                                fsteps_nogrp
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    have hBad := bv64_coord_fail_b3 hvxR (by assumption)
                                    exact fail6_iff_b3 fun h => by
                                      have hB := h.2.2.2.2.2 k.toNat hkLt
                                      rw [hGetV] at hB
                                      exact hBad ⟨hB.1, hB.2.1⟩
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    have hBad := bv64_coord_fail_b3 hvyR (by assumption)
                                    exact fail6_iff_b3 fun h => by
                                      have hB := h.2.2.2.2.2 k.toNat hkLt
                                      rw [hGetV] at hB
                                      exact hBad ⟨hB.2.2.1, hB.2.2.2.1⟩
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    have hBad := bv64_coord_fail_b3 hvzR (by assumption)
                                    exact fail6_iff_b3 fun h => by
                                      have hB := h.2.2.2.2.2 k.toNat hkLt
                                      rw [hGetV] at hB
                                      exact hBad ⟨hB.2.2.2.2.1, hB.2.2.2.2.2⟩
                                · ftactic =>
                                    have hK1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := hK1Nat
                                    change poly.vCount - (k + 1).toNat < poly.vCount - k.toNat
                                    rw [hK1]
                                    exact Nat.sub_lt_sub_left hkLt (Nat.lt_succ_self _)
                                · ftactic =>
                                    rename_i hvxOk hvyOk
                                    have hvxB := bv64_coord_ok_b3 hvxR hvxOk
                                    have hvyB := bv64_coord_ok_b3 hvyR hvyOk
                                    have hvzB := bv64_coord_ok_b3 hvzR (by assumption)
                                    have hK1 : (k + (1 : BitVec 64)).toNat = k.toNat + 1 := hK1Nat
                                    refine ⟨rfl, hK1 ▸ Nat.succ_le_of_lt hkLt, fun j hj => ?_⟩
                                    rw [hK1] at hj
                                    by_cases hjk : j = k.toNat
                                    · subst hjk; rw [hGetV]
                                      exact ⟨hvxB.1, hvxB.2, hvyB.1, hvyB.2, hvzB.1, hvzB.2⟩
                                    · exact hPrevB j (bsp3d_lt_of_le_succ_ne hj hjk)
                          · ftactic => exact Or.inl rfl
                          · ftactic =>
                              have hkEnd : k.toNat = poly.vCount :=
                                Nat.le_antisymm hkLe
                                  (Nat.le_of_not_lt (by rw [← hvcN]; assumption))
                              exact ⟨fun _ => ⟨hVLeMax, hVcGe3, hVsLe, hVcLe, hPolyPlBnd,
                                by rw [← hkEnd]; exact hPrevB⟩, fun _ => rfl⟩

#assert_std3 brep_bsp3d_check_poly_wf_wp

end LeanQbe.T.Examples.BRep.Proofs
