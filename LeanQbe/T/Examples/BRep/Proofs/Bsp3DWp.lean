/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.Bsp3D
public import LeanQbe.T.Examples.BRep.Spec.Bsp3D
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DCoreWp
public import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMergeWp
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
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

/-!
# FrameCalc V2.10 Face-Filter WP Proofs, `ModuleOk`, & Closed `QbeUnit` (`BRep/Proofs/Bsp3DWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `8`–`10`
of `BRep/Src/Bsp3D.lean`:
* `brep_bsp3d_classify_poly_sided_wp` (`8`)
* `brep_bsp3d_classify_poly_in_tree_wp` (`9`)
* `brep_bsp3d_filter_faces_wp` (`10`)
plus closed `brepBsp3DEnv`, `brepBsp3DSegCert`, `brepBsp3DMod_checkAcyclic`,
`brepBsp3D_allFns_wf`, `brepBsp3DSpecs_sigs`, `brepBsp3DMod_ok : ModuleOk`, and
`brepBsp3DUnit : QbeUnit` (`12` pure-GPR fns, dual-arch `Amd64` + `Arm64` `byteSem`-ready!).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.Bsp3D
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Polygon-Buffer & Classification Helpers -/

private theorem bsp3d_mul64_succ_w (k : Nat) :
    64#64 + BitVec.ofNat 64 (64 * k) = BitVec.ofNat 64 (64 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_succ, Nat.add_comm]

private theorem bsp3d_mul64_succ_r_w (k : Nat) :
    BitVec.ofNat 64 (64 * k) + 64#64 = BitVec.ofNat 64 (64 * (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.mul_succ]

private theorem bsp3d_depth_step_w {n idx c d : Nat}
    (hi : idx < n) (hgt : idx < c) (hd : n - idx ≤ d + 1) : n - c ≤ d :=
  Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left hi hgt) hd)

private theorem bsp3d_sub_le_pred_len_w {n k idx c : Nat}
    (hk : n = k + 1) (hgt : idx < c) : n - c ≤ k := by
  have hpos : 0 < n := hk ▸ Nat.zero_lt_succ k
  have hlt : n - c < k + 1 := hk ▸ Nat.sub_lt hpos (Nat.lt_of_le_of_lt (Nat.zero_le idx) hgt)
  exact Nat.le_of_lt_succ hlt

private theorem bsp3d_eq_one_of_le1_ne0 {n : Nat} (hle : n ≤ 1) (h0 : n ≠ 0) : n = 1 := by
  match n with
  | 0 => exact absurd rfl h0
  | 1 => rfl
  | _ + 2 => exact absurd (Nat.le_of_succ_le_succ hle) (Nat.not_succ_le_zero _)

private theorem bsp3d_eq_two_of_le2_ne {n : Nat} (hle : n ≤ 2) (h0 : n ≠ 0) (h1 : n ≠ 1) :
    n = 2 := by
  match n with
  | 0 => exact absurd rfl h0
  | 1 => exact absurd rfl h1
  | 2 => rfl
  | _ + 3 =>
    exact absurd (Nat.le_of_succ_le_succ (Nat.le_of_succ_le_succ hle)) (Nat.not_succ_le_zero _)

private theorem bsp3d_lt_of_le_succ_ne_w {j i : Nat} (hj : j < i + 1) (hne : j ≠ i) : j < i :=
  Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hj) hne

private theorem bsp3d_neg_in_i64_of_le {x B : Int} (hlo : -B ≤ x) (hhi : x ≤ B)
    (hB1 : -(2 ^ 63 : Int) ≤ -B) (hB2 : B < (2 ^ 63 : Int)) :
    bsp3dInI64Range (-x) :=
  ⟨Int.le_trans hB1 (Int.neg_le_neg hhi),
   Int.lt_of_le_of_lt (Int.neg_neg B ▸ Int.neg_le_neg hlo) hB2⟩

private theorem bsp3dPolySlot_store {p : BitVec 64} (poly : Bsp3DPolyModel)
    (ha : bsp3dInI64Range poly.a) (hb : bsp3dInI64Range poly.b)
    (hc : bsp3dInI64Range poly.c) (hd : bsp3dInI64Range poly.d)
    (hvs : poly.vStart < 2 ^ 64) (hvc : poly.vCount < 2 ^ 64)
    (hss : poly.srcSolid < 2 ^ 64) (hfi : poly.faceId < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (Bsp3DPolySlot p ⋆ R) m) :
    let m1 := storeMem m i64 p (BitVec.ofInt 64 poly.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 poly.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 poly.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 poly.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 poly.vStart)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 poly.vCount)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 poly.srcSolid)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 poly.faceId)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (Bsp3DPolyAt p poly ⋆ R) m8 := by
  obtain ⟨ma, mb, hu, hdj, ⟨ws, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  match ws, hlen, harr with
  | [w0, w1, w2, w3, w4, w5, w6, w7], _, harr =>
    rw [array64_eight_eq_b3] at harr
    have h0 : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
        cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
        cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) ⋆ R) m :=
      sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
    obtain ⟨ok0, m1⟩ := store_cell64 (BitVec.ofInt 64 poly.a) (fperm% h0 : (cell64 p w0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 (BitVec.ofInt 64 poly.b)
      (fperm% m1 : (cell64 (p + 8#64) w1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 (BitVec.ofInt 64 poly.c)
      (fperm% m2 : (cell64 (p + 16#64) w2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 (BitVec.ofInt 64 poly.d)
      (fperm% m3 : (cell64 (p + 24#64) w3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 (BitVec.ofNat 64 poly.vStart)
      (fperm% m4 : (cell64 (p + 32#64) w4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 (BitVec.ofNat 64 poly.vCount)
      (fperm% m5 : (cell64 (p + 40#64) w5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 (BitVec.ofNat 64 poly.srcSolid)
      (fperm% m6 : (cell64 (p + 48#64) w6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 (BitVec.ofNat 64 poly.faceId)
      (fperm% m7 : (cell64 (p + 56#64) w7 ⋆ _) _)
    refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
    have hmArr : (array64 p
        [ BitVec.ofInt 64 poly.a, BitVec.ofInt 64 poly.b
        , BitVec.ofInt 64 poly.c, BitVec.ofInt 64 poly.d
        , BitVec.ofNat 64 poly.vStart, BitVec.ofNat 64 poly.vCount
        , BitVec.ofNat 64 poly.srcSolid, BitVec.ofNat 64 poly.faceId ] ⋆ R)
        (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem (storeMem
          (storeMem m i64 p (BitVec.ofInt 64 poly.a))
          i64 (p + 8#64) (BitVec.ofInt 64 poly.b))
          i64 (p + 16#64) (BitVec.ofInt 64 poly.c))
          i64 (p + 24#64) (BitVec.ofInt 64 poly.d))
          i64 (p + 32#64) (BitVec.ofNat 64 poly.vStart))
          i64 (p + 40#64) (BitVec.ofNat 64 poly.vCount))
          i64 (p + 48#64) (BitVec.ofNat 64 poly.srcSolid))
          i64 (p + 56#64) (BitVec.ofNat 64 poly.faceId)) := by
      rw [array64_eight_eq_b3]; exact fperm% m8
    obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hmArr
    exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨ha, hb, hc, hd, hvs, hvc, hss, hfi, hA'⟩, hB'⟩

private theorem bsp3dPolyAt_to_slot {p : BitVec 64} {poly : Bsp3DPolyModel} {m : Mem 64}
    (h : Bsp3DPolyAt p poly m) : Bsp3DPolySlot p m :=
  ⟨[ BitVec.ofInt 64 poly.a, BitVec.ofInt 64 poly.b, BitVec.ofInt 64 poly.c,
     BitVec.ofInt 64 poly.d, BitVec.ofNat 64 poly.vStart, BitVec.ofNat 64 poly.vCount,
     BitVec.ofNat 64 poly.srcSolid, BitVec.ofNat 64 poly.faceId ], rfl, h.2.2.2.2.2.2.2.2⟩

private theorem bsp3dPolyArrayAt_slots_join :
    ∀ {p : BitVec 64} (xs : List Bsp3DPolyModel) (rem : Nat) {R : Mem 64 → Prop} {m : Mem 64},
      (Bsp3DPolyArrayAt p xs ⋆
       Bsp3DPolySlots (p + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m →
      (Bsp3DPolySlots p (xs.length + rem) ⋆ R) m
  | p, [], rem, R, m, hm => by
      simp only [Bsp3DPolyArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
        Nat.zero_add] at hm ⊢
      fperm hm
  | p, x :: xs, rem, R, m, hm => by
      simp only [Bsp3DPolyArrayAt, List.length_cons] at hm ⊢
      rw [Nat.succ_add xs.length rem]
      simp only [Bsp3DPolySlots]
      have hPtr : p + BitVec.ofNat 64 (64 * (xs.length + 1)) =
          p + 64#64 + BitVec.ofNat 64 (64 * xs.length) := by
        rw [BitVec.add_assoc, bsp3d_mul64_succ_w]
      rw [hPtr] at hm
      obtain ⟨m1, m2, hu, hdj, hx, hrest⟩ := sep_iff.mp
        (fperm% hm : (Bsp3DPolyAt p x ⋆
          (Bsp3DPolyArrayAt (p + 64#64) xs ⋆
           Bsp3DPolySlots (p + 64#64 + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R)) m)
      have hTail := bsp3dPolyArrayAt_slots_join xs rem hrest
      have hAll : (Bsp3DPolySlot p ⋆ (Bsp3DPolySlots (p + 64#64) (xs.length + rem) ⋆ R)) m :=
        sep_iff.mpr ⟨m1, m2, hu, hdj, bsp3dPolyAt_to_slot hx, hTail⟩
      fperm hAll

private theorem bsp3dPolyArrayAt_append {p : BitVec 64} (xs ys : List Bsp3DPolyModel) :
    Bsp3DPolyArrayAt p (xs ++ ys) =
      (Bsp3DPolyArrayAt p xs ⋆ Bsp3DPolyArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil => funext m; simp only [List.nil_append, Bsp3DPolyArrayAt, List.length_nil, Nat.mul_zero,
      BitVec.add_zero]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
    funext m
    have hptr : p + 64#64 + BitVec.ofNat 64 (64 * xs.length) =
        p + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
      rw [BitVec.add_assoc, bsp3d_mul64_succ_w]
    simp only [List.cons_append, Bsp3DPolyArrayAt, List.length_cons]
    rw [ih (p := p + 64#64), hptr]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem bsp3dPolySlots_append_one {base : BitVec 64} {xs : List Bsp3DPolyModel}
    {rem : Nat} (hrem : 0 < rem) (poly : Bsp3DPolyModel)
    (ha : bsp3dInI64Range poly.a) (hb : bsp3dInI64Range poly.b)
    (hc : bsp3dInI64Range poly.c) (hd : bsp3dInI64Range poly.d)
    (hvs : poly.vStart < 2 ^ 64) (hvc : poly.vCount < 2 ^ 64)
    (hss : poly.srcSolid < 2 ^ 64) (hfi : poly.faceId < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bsp3DPolyArrayAt base xs ⋆
      Bsp3DPolySlots (base + BitVec.ofNat 64 (64 * xs.length)) rem ⋆ R) m) :
    let p := base + BitVec.ofNat 64 (64 * xs.length)
    let m1 := storeMem m i64 p (BitVec.ofInt 64 poly.a)
    let m2 := storeMem m1 i64 (p + 8#64) (BitVec.ofInt 64 poly.b)
    let m3 := storeMem m2 i64 (p + 16#64) (BitVec.ofInt 64 poly.c)
    let m4 := storeMem m3 i64 (p + 24#64) (BitVec.ofInt 64 poly.d)
    let m5 := storeMem m4 i64 (p + 32#64) (BitVec.ofNat 64 poly.vStart)
    let m6 := storeMem m5 i64 (p + 40#64) (BitVec.ofNat 64 poly.vCount)
    let m7 := storeMem m6 i64 (p + 48#64) (BitVec.ofNat 64 poly.srcSolid)
    let m8 := storeMem m7 i64 (p + 56#64) (BitVec.ofNat 64 poly.faceId)
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (Bsp3DPolyArrayAt base (xs ++ [poly]) ⋆
      Bsp3DPolySlots (base + BitVec.ofNat 64 (64 * (xs.length + 1))) (rem - 1) ⋆ R) m8 := by
  dsimp only
  obtain ⟨k, hk⟩ : ∃ k, rem = k + 1 := ⟨rem - 1, (Nat.sub_add_cancel hrem).symm⟩
  rw [hk] at hm; simp only [Bsp3DPolySlots] at hm
  have hSl : (Bsp3DPolySlot (base + BitVec.ofNat 64 (64 * xs.length)) ⋆
      (Bsp3DPolyArrayAt base xs ⋆
       Bsp3DPolySlots (base + BitVec.ofNat 64 (64 * xs.length) + 64#64) k ⋆ R)) m := by
    fperm hm
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hm8⟩ :=
    bsp3dPolySlot_store poly ha hb hc hd hvs hvc hss hfi hSl
  refine ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ?_⟩
  rw [bsp3dPolyArrayAt_append]; simp only [Bsp3DPolyArrayAt]
  have hPtr : base + BitVec.ofNat 64 (64 * xs.length) + 64#64 =
      base + BitVec.ofNat 64 (64 * (xs.length + 1)) := by
    rw [BitVec.add_assoc, bsp3d_mul64_succ_r_w]
  have hkEq : rem - 1 = k := by rw [hk, Nat.add_sub_cancel]
  rw [← hPtr, hkEq]; fperm hm8

private theorem bsp3dPolyBufAt_loads {p dstPtr : BitVec 64} {cap count splits : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bsp3DPolyBufAt p dstPtr cap count splits ⋆ R) m) :
    cap < 2 ^ 64 ∧ count < 2 ^ 64 ∧ splits < 2 ^ 64 ∧
    loadVal m i64 p = some dstPtr ∧
    loadVal m i64 (p + 8#64) = some (BitVec.ofNat 64 cap) := by
  obtain ⟨ma, mb, hu, hdj, ⟨hc, hcnt, hsp, harr⟩, hmb⟩ := sep_iff.mp hm
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count,
      BitVec.ofNat 64 splits] ⋆ R) m := sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  refine ⟨hc, hcnt, hsp, ?_, ?_⟩
  · simpa using loadVal_array64 (i := 0) (by simp) hA
  · simpa using loadVal_array64 (i := 1) (by simp) hA

private theorem bsp3dPolyBufAt_store_counts {p dstPtr : BitVec 64} {cap count splits : Nat}
    (count' splits' : Nat) (hc' : count' < 2 ^ 64) (hs' : splits' < 2 ^ 64)
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Bsp3DPolyBufAt p dstPtr cap count splits ⋆ R) m) :
    let m1 := storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count')
    let m2 := storeMem m1 i64 (p + 24#64) (BitVec.ofNat 64 splits')
    storeOk m i64 (p + 16#64) ∧ storeOk m1 i64 (p + 24#64) ∧
    (Bsp3DPolyBufAt p dstPtr cap count' splits' ⋆ R) m2 := by
  obtain ⟨ma, mb, hu, hdj, ⟨hc, _, _, harr⟩, hmb⟩ := sep_iff.mp hm
  rw [array64_four_eq_b3] at harr
  have h0 : ((cell64 p dstPtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 cap) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆
      cell64 (p + 24#64) (BitVec.ofNat 64 splits)) ⋆ R) m :=
    sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩
  obtain ⟨ok1, m1⟩ := store_cell64 (BitVec.ofNat 64 count')
    (fperm% h0 : (cell64 (p + 16#64) (BitVec.ofNat 64 count) ⋆ _) m)
  obtain ⟨ok2, m2⟩ := store_cell64 (BitVec.ofNat 64 splits')
    (fperm% m1 : (cell64 (p + 24#64) (BitVec.ofNat 64 splits) ⋆ _) _)
  refine ⟨ok1, ok2, ?_⟩
  have hA : (array64 p [dstPtr, BitVec.ofNat 64 cap, BitVec.ofNat 64 count',
      BitVec.ofNat 64 splits'] ⋆ R)
      (storeMem (storeMem m i64 (p + 16#64) (BitVec.ofNat 64 count'))
        i64 (p + 24#64) (BitVec.ofNat 64 splits')) := by
    rw [array64_four_eq_b3]; exact fperm% m2
  obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp hA
  exact sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hc, hc', hs', hA'⟩, hB'⟩

private theorem lift_polyArr_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {polys : List Bsp3DPolyModel}
    (hm : (P ⋆ Eq mR) m) (hA : Bsp3DPolyRoArrayAt p polys mR) :
    Bsp3DPolyRoArrayAt p polys m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  refine ⟨hA.1, fun i hi => ?_⟩
  rcases hA.2 i hi with ⟨h0, h1, h2, h3, h4, h5, h6, h7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨h0, h1, h2, h3, h4, h5, h6, h7,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7⟩

private theorem lift_vertArr_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {verts : List Bsp3DVertModel}
    (hm : (P ⋆ Eq mR) m) (hA : Bsp3DVertRoArrayAt p verts mR) :
    Bsp3DVertRoArrayAt p verts m := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  refine ⟨hA.1, fun i hi => ?_⟩
  rcases hA.2 i hi with ⟨h0, h1, h2, h3, l0, l1, l2, l3⟩
  exact ⟨h0, h1, h2, h3,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3⟩

private theorem lift_nodeArr_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {nodes : List Bsp3DNodeModel}
    (hm : (P ⋆ Eq mR) m) (hA : Bsp3DNodeRoArrayAt p nodes mR) :
    Bsp3DNodeRoArrayAt p nodes m :=
  bsp3dNodeRoArrayAt_frame hm (fun _ h => h ▸ hA)

private theorem sep_eq_to_pred {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, h1, rfl⟩ := sep_iff.mp hm
  exact sep_iff.mpr ⟨m1, mR, hu, hdj, h1, hRm⟩

private theorem classifyPolySidedAux_fuel_indep (poly : Bsp3DPolyModel)
    (verts : List Bsp3DVertModel) {tree : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf tree)
    (probeSign : Nat) :
    ∀ (d idx f1 f2 : Nat),
      idx < tree.length → tree.length - idx ≤ d → d ≤ f1 → d ≤ f2 →
      classifyPolySidedAux poly verts tree probeSign f1 idx =
        classifyPolySidedAux poly verts tree probeSign f2 idx
  | 0, _, _, _, hi, hd, _, _ =>
      absurd (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hi) hd) (Nat.lt_irrefl 0)
  | d + 1, idx, f1, f2, hi, hd, hf1, hf2 => by
      obtain ⟨k1, rfl⟩ : ∃ k, f1 = k + 1 :=
        ⟨f1 - 1, (Nat.sub_add_cancel (Nat.lt_of_lt_of_le (Nat.zero_lt_succ d) hf1)).symm⟩
      obtain ⟨k2, rfl⟩ : ∃ k, f2 = k + 1 :=
        ⟨f2 - 1, (Nat.sub_add_cancel (Nat.lt_of_lt_of_le (Nat.zero_lt_succ d) hf2)).symm⟩
      have hk1 := Nat.le_of_succ_le_succ hf1
      have hk2 := Nat.le_of_succ_le_succ hf2
      have hGet : tree.getD idx default = tree[idx]'hi := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
      simp only [classifyPolySidedAux, hGet]
      rcases hwf.2.2 idx hi with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · simp [hL]
      · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        cases classifyPoly poly verts (tree[idx]'hi).plane
        · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign d _ k1 k2 hcnLt
            (bsp3d_depth_step_w hi hcnGt hd) hk1 hk2
        · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign d _ k1 k2 hcpLt
            (bsp3d_depth_step_w hi hcpGt hd) hk1 hk2
        · by_cases hp : (probeSign == 0) = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
          · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign d _ k1 k2 hcnLt
              (bsp3d_depth_step_w hi hcnGt hd) hk1 hk2
          · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign d _ k1 k2 hcpLt
              (bsp3d_depth_step_w hi hcpGt hd) hk1 hk2
        · by_cases hp : (probeSign == 0) = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
          · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign d _ k1 k2 hcpLt
              (bsp3d_depth_step_w hi hcpGt hd) hk1 hk2
          · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign d _ k1 k2 hcnLt
              (bsp3d_depth_step_w hi hcnGt hd) hk1 hk2
        · rfl
        · rfl

private theorem classifyPolySided_unfold (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    {tree : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf tree) (probeSign : Nat)
    {idx : Nat} (hi : idx < tree.length) :
    let nd := tree[idx]'hi
    classifyPolySidedAux poly verts tree probeSign tree.length idx =
      if nd.isLeaf == 1 then nd.solid
      else
        match classifyPoly poly verts nd.plane with
        | .back => classifyPolySidedAux poly verts tree probeSign tree.length nd.childNeg
        | .front => classifyPolySidedAux poly verts tree probeSign tree.length nd.childPos
        | .coplanarSame =>
            let nxt := if probeSign == 0 then nd.childNeg else nd.childPos
            classifyPolySidedAux poly verts tree probeSign tree.length nxt
        | .coplanarOpp =>
            let nxt := if probeSign == 0 then nd.childPos else nd.childNeg
            classifyPolySidedAux poly verts tree probeSign tree.length nxt
        | .spanning => 2
        | .invalid => 6 := by
  dsimp only
  have hpos := hwf.1
  obtain ⟨k, hk⟩ : ∃ k, tree.length = k + 1 := ⟨tree.length - 1, (Nat.sub_add_cancel hpos).symm⟩
  have hUnf : classifyPolySidedAux poly verts tree probeSign tree.length idx =
      classifyPolySidedAux poly verts tree probeSign (k + 1) idx := by rw [hk]
  rw [hUnf]
  have hGet : tree.getD idx default = tree[idx]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  simp only [classifyPolySidedAux, hGet]
  rcases hwf.2.2 idx hi with ⟨hL, _, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
  · simp [hL]
  · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
    cases classifyPoly poly verts (tree[idx]'hi).plane
    · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign
        (tree.length - (tree[idx]'hi).childNeg) _ k tree.length hcnLt (Nat.le_refl _)
        (bsp3d_sub_le_pred_len_w hk hcnGt) (Nat.sub_le _ _)
    · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign
        (tree.length - (tree[idx]'hi).childPos) _ k tree.length hcpLt (Nat.le_refl _)
        (bsp3d_sub_le_pred_len_w hk hcpGt) (Nat.sub_le _ _)
    · by_cases hp : (probeSign == 0) = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
      · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign
          (tree.length - (tree[idx]'hi).childNeg) _ k tree.length hcnLt (Nat.le_refl _)
          (bsp3d_sub_le_pred_len_w hk hcnGt) (Nat.sub_le _ _)
      · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign
          (tree.length - (tree[idx]'hi).childPos) _ k tree.length hcpLt (Nat.le_refl _)
          (bsp3d_sub_le_pred_len_w hk hcpGt) (Nat.sub_le _ _)
    · by_cases hp : (probeSign == 0) = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
      · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign
          (tree.length - (tree[idx]'hi).childPos) _ k tree.length hcpLt (Nat.le_refl _)
          (bsp3d_sub_le_pred_len_w hk hcpGt) (Nat.sub_le _ _)
      · exact classifyPolySidedAux_fuel_indep poly verts hwf probeSign
          (tree.length - (tree[idx]'hi).childNeg) _ k tree.length hcnLt (Nat.le_refl _)
          (bsp3d_sub_le_pred_len_w hk hcnGt) (Nat.sub_le _ _)
    · rfl
    · rfl

private theorem classifyPolySided_vals (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    {tree : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf tree) (probeSign : Nat) :
    ∀ (d idx : Nat), idx < tree.length → tree.length - idx ≤ d →
      let r := classifyPolySidedAux poly verts tree probeSign tree.length idx
      r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6
  | 0, _, hi, hd =>
      absurd (Nat.lt_of_lt_of_le (Nat.sub_pos_of_lt hi) hd) (Nat.lt_irrefl 0)
  | d + 1, idx, hi, hd => by
      dsimp only
      rw [classifyPolySided_unfold poly verts hwf probeSign hi]
      rcases hwf.2.2 idx hi with ⟨hL, hS, _, _⟩ | ⟨hL, _, hcnGt, hcnLt, hcpGt, hcpLt, _⟩
      · simp only [hL, beq_self_eq_true, ↓reduceIte]
        cases h : (tree[idx]'hi).solid with
        | zero => exact Or.inl rfl
        | succ m =>
          cases m with
          | zero => exact Or.inr (Or.inl rfl)
          | succ _ =>
            rw [h] at hS
            exact absurd (Nat.le_of_succ_le_succ hS) (Nat.not_succ_le_zero _)
      · simp only [hL, show ((0 : Nat) == 1) = false by decide, Bool.false_eq_true, ↓reduceIte]
        cases classifyPoly poly verts (tree[idx]'hi).plane
        · exact classifyPolySided_vals poly verts hwf probeSign d _ hcnLt
            (bsp3d_depth_step_w hi hcnGt hd)
        · exact classifyPolySided_vals poly verts hwf probeSign d _ hcpLt
            (bsp3d_depth_step_w hi hcpGt hd)
        · by_cases hp : (probeSign == 0) = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
          · exact classifyPolySided_vals poly verts hwf probeSign d _ hcnLt
              (bsp3d_depth_step_w hi hcnGt hd)
          · exact classifyPolySided_vals poly verts hwf probeSign d _ hcpLt
              (bsp3d_depth_step_w hi hcpGt hd)
        · by_cases hp : (probeSign == 0) = true <;> simp only [hp, ↓reduceIte, Bool.false_eq_true]
          · exact classifyPolySided_vals poly verts hwf probeSign d _ hcpLt
              (bsp3d_depth_step_w hi hcpGt hd)
          · exact classifyPolySided_vals poly verts hwf probeSign d _ hcnLt
              (bsp3d_depth_step_w hi hcnGt hd)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))

private theorem classifyPolyInTree_lt8 (poly : Bsp3DPolyModel) (verts : List Bsp3DVertModel)
    {tree : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf tree) (op : Nat) :
    classifyPolyInTree poly verts tree op < 8 := by
  have h0 := classifyPolySided_vals poly verts hwf 0 tree.length 0 hwf.1 (Nat.sub_le _ _)
  have h1 := classifyPolySided_vals poly verts hwf 1 tree.length 0 hwf.1 (Nat.sub_le _ _)
  have h0Lt : classifyPolySidedAux poly verts tree 0 tree.length 0 < 8 := by
    dsimp only at h0; rcases h0 with h | h | h | h <;> rw [h] <;> decide
  have h1Lt : classifyPolySidedAux poly verts tree 1 tree.length 0 < 8 := by
    dsimp only at h1; rcases h1 with h | h | h | h <;> rw [h] <;> decide
  unfold classifyPolyInTree classifyPolySided
  dsimp only
  split
  · split
    · split
      · decide
      · split <;> first | decide | exact h1Lt
    · split
      · split
        · decide
        · split <;> first | decide | exact h0Lt
      · split
        · decide
        · split <;> first | decide | exact h0Lt
  · split
    · exact h0Lt
    · split
      · exact h1Lt
      · split
        · split <;> decide
        · split <;> decide

private theorem bsp3dFilterKeptPolys_take_succ (polys : List Bsp3DPolyModel)
    (verts : List Bsp3DVertModel) (tree : List Bsp3DNodeModel) (op i : Nat)
    (hi : i < polys.length) :
    bsp3dFilterKeptPolys (polys.take (i + 1)) verts tree op =
      let p := polys[i]'hi
      if classifyPolyInTree p verts tree op == 1 then
        bsp3dFilterKeptPolys (polys.take i) verts tree op ++
          [if op == 2 && p.srcSolid == 1 then p.flipPlane else p]
      else bsp3dFilterKeptPolys (polys.take i) verts tree op := by
  unfold bsp3dFilterKeptPolys
  rw [List.take_succ_eq_append_getElem hi, List.filterMap_append]
  by_cases hc : classifyPolyInTree (polys[i]'hi) verts tree op = 1 <;> simp [hc]

private theorem bsp3dFilterSplitCount_take_succ (polys : List Bsp3DPolyModel)
    (verts : List Bsp3DVertModel) (tree : List Bsp3DNodeModel) (op i : Nat)
    (hi : i < polys.length) :
    bsp3dFilterSplitCount (polys.take (i + 1)) verts tree op =
      bsp3dFilterSplitCount (polys.take i) verts tree op +
        if classifyPolyInTree (polys[i]'hi) verts tree op == 2 then 1 else 0 := by
  unfold bsp3dFilterSplitCount
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  split <;> simp [*]

private theorem bsp3dFilterKeptPolys_take_le (polys : List Bsp3DPolyModel)
    (verts : List Bsp3DVertModel) (tree : List Bsp3DNodeModel) (op k : Nat) :
    (bsp3dFilterKeptPolys (polys.take k) verts tree op).length ≤
      (bsp3dFilterKeptPolys polys verts tree op).length := by
  unfold bsp3dFilterKeptPolys
  have hApp : polys = polys.take k ++ polys.drop k := (List.take_append_drop k polys).symm
  have hLen : (polys.filterMap fun p =>
      if (classifyPolyInTree p verts tree op == 1) = true then
        some (if (op == 2 && p.srcSolid == 1) = true then p.flipPlane else p)
      else none).length =
      ((polys.take k ++ polys.drop k).filterMap fun p =>
      if (classifyPolyInTree p verts tree op == 1) = true then
        some (if (op == 2 && p.srcSolid == 1) = true then p.flipPlane else p)
      else none).length := by rw [← hApp]
  rw [hLen, List.filterMap_append, List.length_append]; exact Nat.le_add_right _ _

/-! ## 2. `brep_bsp3d_classify_poly_sided_wp` (`8`) -/

public theorem brep_bsp3d_classify_poly_sided_wp (Γ : Env)
    (hCls : Γ.Has "brep_bsp3d_classify_poly" brepBsp3DClassifyPolySpec)
    (hPolyWf : Γ.Has "brep_bsp3d_check_poly_wf" brepBsp3DCheckPolyWfSpec) :
    ∀ xs m Q X, brepBsp3DClassifyPolySidedSpec xs m Q X →
      Func.wp Γ brep_bsp3d_classify_poly_sided.body xs m Q X := by
  dsimp [brep_bsp3d_classify_poly_sided]
  rintro ⟨polyPtr, vertsPtr, nVertsBv, treePtr, nNodesBv, probeBv, ⟨⟩⟩ m Q X
    ⟨poly, verts, tree, rfl, rfl, hTreeWf, hPoly, hVerts, hTree, hQ⟩
  have hTLen := hTree.1
  have hTLen64 := bv64_ofNat_toNat_b3 (n := tree.length) (Nat.lt_trans hTLen (by decide))
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  dsimp only [Func.wp, brep_bsp3d_classify_poly_sided_body]
  apply wp_call_of_spec
  apply hPolyWf; dsimp only [vals, Arg.val, brepBsp3DCheckPolyWfSpec]
  refine ⟨poly, verts, rfl, hPoly, hVerts, fun rcP _ hPIff => ?_⟩
  sym =>
    fsteps_nogrp
    · ftactic => intro hPWf; exact False.elim ((by assumption : rcP ≠ 1) (hPIff.mpr hPWf))
    · ftactic => intro _; rfl
    ftactic =>
      have hPWf : Bsp3DPolyWf verts poly := hPIff.mp (by assumption)
      floop_inv
        (inv := fun (idx, ()) ml =>
          ml = m ∧ idx.toNat < tree.length ∧
          classifyPolySidedAux poly verts tree probeBv.toNat tree.length idx.toNat =
            classifyPolySided poly verts tree probeBv.toNat)
        (μ := fun (idx, ()) => tree.length - idx.toNat)
      · fjump
        exact ⟨rfl, by rw [h0N]; exact hTreeWf.1, by rw [h0N]; rfl⟩
      · rename_i ih hIdxLt hSidedEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hNd := nodeRoArr_at_bv hTree idx hIdxLt
              let nd := tree[idx.toNat]'hIdxLt
              rcases hNd with ⟨_, _, _, _, hL64, hS64, hCn64, hCp64,
                _, _, _, _, lL, lS, lCn, lCp⟩
              have hLtoN := bv64_ofNat_toNat_b3 hL64
              have hCntoN := bv64_ofNat_toNat_b3 hCn64
              have hCptoN := bv64_ofNat_toNat_b3 hCp64
              sym =>
                ftactic => apply wp_load64_b3 lL
                fsteps_nogrp
                · ftactic =>
                    have hL1 : nd.isLeaf = 1 := by
                      have h := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 nd.isLeaf = 1)
                      rwa [hLtoN, h1N] at h
                    sym =>
                      ftactic => apply wp_load64_b3 lS
                      fsteps_nogrp
                      · ftactic =>
                          intro _
                          rw [← hSidedEq, classifyPolySided_unfold poly verts hTreeWf _ hIdxLt]
                          dsimp only [nd] at hL1; simp [hL1]
                      · ftactic => intro hNot; exact False.elim (hNot hPWf)
                · ftactic =>
                    have hLNe1 : nd.isLeaf ≠ 1 := fun h =>
                      (by assumption : BitVec.ofNat 64 nd.isLeaf ≠ 1) (by simp [h])
                    have hIntWf : nd.isLeaf = 0 ∧ nd.solid = 0 ∧
                        idx.toNat < nd.childNeg ∧ nd.childNeg < tree.length ∧
                        idx.toNat < nd.childPos ∧ nd.childPos < tree.length ∧
                        nd.plane.Bounded := by
                      rcases hTreeWf.2.2 idx.toNat hIdxLt with ⟨h1, _⟩ | hInt
                      · exact False.elim (hLNe1 h1)
                      · exact hInt
                    have hPlBnd := hIntWf.2.2.2.2.2.2
                    apply wp_call_of_spec
                    apply hCls; dsimp only [vals, Arg.val, brepBsp3DClassifyPolySpec]
                    refine ⟨poly, verts, nd, rfl, hPoly, hVerts, nodeRoArr_at_bv hTree idx hIdxLt,
                      fun side hSGood _ => ?_⟩
                    have hSideEq := hSGood ⟨hPWf, hPlBnd⟩
                    have hUnf :
                        classifyPolySided poly verts tree probeBv.toNat =
                          match classifyPoly poly verts nd.plane with
                          | .back => classifyPolySidedAux poly verts tree probeBv.toNat
                              tree.length nd.childNeg
                          | .front => classifyPolySidedAux poly verts tree probeBv.toNat
                              tree.length nd.childPos
                          | .coplanarSame =>
                              let nxt := if probeBv.toNat == 0 then nd.childNeg else nd.childPos
                              classifyPolySidedAux poly verts tree probeBv.toNat tree.length nxt
                          | .coplanarOpp =>
                              let nxt := if probeBv.toNat == 0 then nd.childPos else nd.childNeg
                              classifyPolySidedAux poly verts tree probeBv.toNat tree.length nxt
                          | .spanning => 2
                          | .invalid => 6 := by
                      rw [← hSidedEq, classifyPolySided_unfold poly verts hTreeWf _ hIdxLt]
                      have hL0 := hIntWf.1; dsimp only [nd] at hL0 ⊢
                      simp [hL0]
                    sym =>
                      fsteps
                      · ftactic =>
                          have hSide0 : side = (0 : BitVec 64) := by assumption
                          sym =>
                            ftactic => apply wp_load64_b3 lCn
                            fsteps_nogrp
                            · ftactic =>
                                change tree.length - (BitVec.ofNat 64 nd.childNeg).toNat <
                                  tree.length - idx.toNat
                                rw [hCntoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.1
                            · ftactic =>
                                dsimp only [nd] at hIntWf
                                refine ⟨rfl, by rw [hCntoN]; exact hIntWf.2.2.2.1, ?_⟩
                                rw [hSide0] at hSideEq; rw [hUnf, hCntoN]
                                cases hC : classifyPoly poly verts nd.plane <;>
                                  simp [hC, PlaneSide.toNat] at hSideEq ⊢
                                rfl
                      · ftactic =>
                          have hSide1 : side = (1 : BitVec 64) := by assumption
                          sym =>
                            ftactic => apply wp_load64_b3 lCp
                            fsteps_nogrp
                            · ftactic =>
                                change tree.length - (BitVec.ofNat 64 nd.childPos).toNat <
                                  tree.length - idx.toNat
                                rw [hCptoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.2.2.1
                            · ftactic =>
                                dsimp only [nd] at hIntWf
                                refine ⟨rfl, by rw [hCptoN]; exact hIntWf.2.2.2.2.2.1, ?_⟩
                                rw [hSide1] at hSideEq; rw [hUnf, hCptoN]
                                cases hC : classifyPoly poly verts nd.plane <;>
                                  simp [hC, PlaneSide.toNat] at hSideEq ⊢
                                rfl
                      · ftactic =>
                          have hSide2 : side = (2 : BitVec 64) := by assumption
                          have hPr0 : probeBv.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : probeBv = 0)
                            rwa [h0N] at h
                          sym =>
                            ftactic => apply wp_load64_b3 lCn
                            fsteps_nogrp
                            · ftactic =>
                                change tree.length - (BitVec.ofNat 64 nd.childNeg).toNat <
                                  tree.length - idx.toNat
                                rw [hCntoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.1
                            · ftactic =>
                                dsimp only [nd] at hIntWf
                                refine ⟨rfl, by rw [hCntoN]; exact hIntWf.2.2.2.1, ?_⟩
                                rw [hSide2] at hSideEq; rw [hUnf, hCntoN]
                                cases hC : classifyPoly poly verts nd.plane <;>
                                  simp [hC, PlaneSide.toNat, hPr0] at hSideEq ⊢
                                rfl
                      · ftactic =>
                          have hSide2 : side = (2 : BitVec 64) := by assumption
                          have hPrNe0 : probeBv.toNat ≠ 0 := fun h =>
                            (by assumption : probeBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          sym =>
                            ftactic => apply wp_load64_b3 lCp
                            fsteps_nogrp
                            · ftactic =>
                                change tree.length - (BitVec.ofNat 64 nd.childPos).toNat <
                                  tree.length - idx.toNat
                                rw [hCptoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.2.2.1
                            · ftactic =>
                                dsimp only [nd] at hIntWf
                                refine ⟨rfl, by rw [hCptoN]; exact hIntWf.2.2.2.2.2.1, ?_⟩
                                rw [hSide2] at hSideEq; rw [hUnf, hCptoN]
                                cases hC : classifyPoly poly verts nd.plane <;>
                                  simp [hC, PlaneSide.toNat, beq_false_of_ne hPrNe0] at hSideEq ⊢
                                rfl
                      · ftactic =>
                          have hSide3 : side = (3 : BitVec 64) := by assumption
                          have hPr0 : probeBv.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : probeBv = 0)
                            rwa [h0N] at h
                          sym =>
                            ftactic => apply wp_load64_b3 lCp
                            fsteps_nogrp
                            · ftactic =>
                                change tree.length - (BitVec.ofNat 64 nd.childPos).toNat <
                                  tree.length - idx.toNat
                                rw [hCptoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.2.2.1
                            · ftactic =>
                                dsimp only [nd] at hIntWf
                                refine ⟨rfl, by rw [hCptoN]; exact hIntWf.2.2.2.2.2.1, ?_⟩
                                rw [hSide3] at hSideEq; rw [hUnf, hCptoN]
                                cases hC : classifyPoly poly verts nd.plane <;>
                                  simp [hC, PlaneSide.toNat, hPr0] at hSideEq ⊢
                                rfl
                      · ftactic =>
                          have hSide3 : side = (3 : BitVec 64) := by assumption
                          have hPrNe0 : probeBv.toNat ≠ 0 := fun h =>
                            (by assumption : probeBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          sym =>
                            ftactic => apply wp_load64_b3 lCn
                            fsteps_nogrp
                            · ftactic =>
                                change tree.length - (BitVec.ofNat 64 nd.childNeg).toNat <
                                  tree.length - idx.toNat
                                rw [hCntoN]; exact Nat.sub_lt_sub_left hIdxLt hIntWf.2.2.1
                            · ftactic =>
                                dsimp only [nd] at hIntWf
                                refine ⟨rfl, by rw [hCntoN]; exact hIntWf.2.2.2.1, ?_⟩
                                rw [hSide3] at hSideEq; rw [hUnf, hCntoN]
                                cases hC : classifyPoly poly verts nd.plane <;>
                                  simp [hC, PlaneSide.toNat, beq_false_of_ne hPrNe0] at hSideEq ⊢
                                rfl
                      · ftactic =>
                          intro _
                          have hSide4 : side = (4 : BitVec 64) := by assumption
                          rw [hSide4] at hSideEq; rw [hUnf]
                          cases hC : classifyPoly poly verts nd.plane <;>
                            simp [hC, PlaneSide.toNat] at hSideEq ⊢
                      · ftactic => intro hNot; exact False.elim (hNot hPWf)
                      · ftactic =>
                          intro _
                          rw [hUnf]
                          cases hC : classifyPoly poly verts nd.plane <;>
                            simp [hC, PlaneSide.toNat] at hSideEq ⊢
                          · exact absurd hSideEq (by assumption : side ≠ 0)
                          · exact absurd hSideEq (by assumption : side ≠ 1)
                          · exact absurd hSideEq (by assumption : side ≠ 2)
                          · exact absurd hSideEq (by assumption : side ≠ 3)
                          · exact absurd hSideEq (by assumption : side ≠ 4)
                      · ftactic => intro _; rfl

#assert_std3 brep_bsp3d_classify_poly_sided_wp

/-! ## 3. `brep_bsp3d_classify_poly_in_tree_wp` (`9`) -/

private theorem sided_bv_vals {poly : Bsp3DPolyModel} {verts : List Bsp3DVertModel}
    {tree : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf tree) (pr : Nat) {s : BitVec 64}
    (hGood : Bsp3DPolyWf verts poly → s = BitVec.ofNat 64 (classifyPolySided poly verts tree pr))
    (hBad : ¬ Bsp3DPolyWf verts poly → s = 6#64) :
    s = 0#64 ∨ s = 1#64 ∨ s = 2#64 ∨ s = 6#64 := by
  by_cases hPWf : Bsp3DPolyWf verts poly
  · have hS := hGood hPWf
    have hv := classifyPolySided_vals poly verts hwf pr tree.length 0 hwf.1 (Nat.sub_le _ _)
    dsimp only at hv; unfold classifyPolySided at hS
    rcases hv with h | h | h | h <;> rw [h] at hS
    · exact Or.inl hS
    · exact Or.inr (Or.inl hS)
    · exact Or.inr (Or.inr (Or.inl hS))
    · exact Or.inr (Or.inr (Or.inr hS))
  · exact Or.inr (Or.inr (Or.inr (hBad hPWf)))

private theorem polyWf_of_sided_ne6 {poly : Bsp3DPolyModel} {verts : List Bsp3DVertModel}
    {s : BitVec 64} (hBad : ¬ Bsp3DPolyWf verts poly → s = 6#64) (hne : s ≠ 6#64) :
    Bsp3DPolyWf verts poly :=
  Classical.byContradiction fun hn => hne (hBad hn)

private theorem sided_eq_of_bv {poly : Bsp3DPolyModel} {verts : List Bsp3DVertModel}
    {tree : List Bsp3DNodeModel} (hwf : Bsp3DFlatWf tree) (pr : Nat) {k : Nat} (hk : k < 8)
    (hEq : BitVec.ofNat 64 k = BitVec.ofNat 64 (classifyPolySided poly verts tree pr)) :
    classifyPolySided poly verts tree pr = k := by
  have hv := classifyPolySided_vals poly verts hwf pr tree.length 0 hwf.1 (Nat.sub_le _ _)
  dsimp only at hv; unfold classifyPolySided at hEq ⊢
  have hv64 : classifyPolySidedAux poly verts tree pr tree.length 0 < 2 ^ 64 := by
    rcases hv with h | h | h | h <;> rw [h] <;> decide
  have hN := congrArg BitVec.toNat hEq
  rw [bv64_ofNat_toNat_b3 (Nat.lt_trans hk (by decide)), bv64_ofNat_toNat_b3 hv64] at hN
  exact hN.symm

public theorem brep_bsp3d_classify_poly_in_tree_wp (Γ : Env)
    (hWf : Γ.Has "brep_bsp3d_check_tree_wf" brepBsp3DCheckTreeWfSpec)
    (hSid : Γ.Has "brep_bsp3d_classify_poly_sided" brepBsp3DClassifyPolySidedSpec) :
    ∀ xs m Q X, brepBsp3DClassifyPolyInTreeSpec xs m Q X →
      Func.wp Γ brep_bsp3d_classify_poly_in_tree.body xs m Q X := by
  dsimp [brep_bsp3d_classify_poly_in_tree]
  rintro ⟨polyPtr, vertsPtr, nVertsBv, treePtr, nNodesBv, opBv, ⟨⟩⟩ m Q X
    ⟨poly, verts, tree, rfl, rfl, hPoly, hVerts, hTree, hQ⟩
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hSrc64 := hPoly.2.2.2.2.2.2.1
  have hSrcN := bv64_ofNat_toNat_b3 hSrc64
  have lSrc := hPoly.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  dsimp only [Func.wp, brep_bsp3d_classify_poly_in_tree_body]
  sym =>
    fsteps_nogrp
    · ftactic => rintro ⟨hOp, _⟩; exact False.elim (Nat.not_le_of_gt (by assumption) hOp)
    · ftactic => intro _; rfl
    · ftactic => exact Or.inr (Or.inr (Or.inr rfl))
    ftactic =>
      have hOpLe : opBv.toNat ≤ 2 := Nat.le_of_not_lt (by assumption)
      sym =>
        ftactic => apply wp_load64_b3 lSrc
        fsteps_nogrp
        · ftactic =>
            rintro ⟨_, hS, _⟩
            exact False.elim (Nat.not_le_of_gt (by rw [← hSrcN]; assumption) hS)
        · ftactic => intro _; rfl
        · ftactic => exact Or.inr (Or.inr (Or.inr rfl))
        ftactic =>
          have hSrcLe : poly.srcSolid ≤ 1 := Nat.le_of_not_lt (by rw [← hSrcN]; assumption)
          apply wp_call_of_spec
          apply hWf; dsimp only [vals, Arg.val, brepBsp3DCheckTreeWfSpec]
          refine ⟨tree, rfl, hTree, fun rcWf _ hWfIff => ?_⟩
          sym =>
            fsteps_nogrp
            · ftactic =>
                rintro ⟨_, _, hTWf, _⟩
                exact False.elim ((by assumption : rcWf ≠ 1) (hWfIff.mpr hTWf))
            · ftactic => intro _; rfl
            · ftactic => exact Or.inr (Or.inr (Or.inr rfl))
            · ftactic =>
                have hTreeWf : Bsp3DFlatWf tree := hWfIff.mp (by assumption)
                have hSidV : ∀ pr, let r := classifyPolySided poly verts tree pr
                    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6 := fun pr =>
                  classifyPolySided_vals poly verts hTreeWf pr tree.length 0 hTreeWf.1
                    (Nat.sub_le _ _)
                have hSrc0 : poly.srcSolid = 0 := by
                  have h := congrArg BitVec.toNat
                    (by assumption : BitVec.ofNat 64 poly.srcSolid = 0)
                  rwa [hSrcN, h0N] at h
                have hOp0 : opBv.toNat = 0 := by
                  have h := congrArg BitVec.toNat (by assumption : opBv = 0)
                  rwa [h0N] at h
                apply wp_call_of_spec
                apply hSid; dsimp only [vals, Arg.val, brepBsp3DClassifyPolySidedSpec]
                refine ⟨poly, verts, tree, rfl, rfl, hTreeWf, hPoly, hVerts, hTree,
                  fun sp hSpGood hSpBad => ?_⟩
                rw [h1N] at hSpGood
                have hSpVals := sided_bv_vals hTreeWf 1 hSpGood hSpBad
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hEq0 := sided_eq_of_bv hTreeWf 1 (k := 0) (by decide)
                        ((by assumption : sp = 0) ▸ hSpGood hPWf)
                      unfold classifyPolyInTree; simp [hSrc0, hOp0, hEq0]
                  · ftactic =>
                      intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf,
                        polyWf_of_sided_ne6 hSpBad (by rw [(by assumption : sp = 0)]; decide)⟩)
                  · ftactic => exact Or.inr (Or.inl rfl)
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hEq1 := sided_eq_of_bv hTreeWf 1 (k := 1) (by decide)
                        ((by assumption : sp = 1) ▸ hSpGood hPWf)
                      unfold classifyPolyInTree; simp [hSrc0, hOp0, hEq1]
                  · ftactic =>
                      intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf,
                        polyWf_of_sided_ne6 hSpBad (by rw [(by assumption : sp = 1)]; decide)⟩)
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hS := hSpGood hPWf
                      have hNe0 : sp ≠ 0 := by assumption
                      have hNe1 : sp ≠ 1 := by assumption
                      unfold classifyPolyInTree
                      simp only [hSrc0, hOp0, beq_self_eq_true, ↓reduceIte]
                      have hv := hSidV 1; dsimp only at hv
                      rcases hv with h | h | h | h <;> rw [h] at hS ⊢
                      · exact absurd hS hNe0
                      · exact absurd hS hNe1
                      · exact hS
                      · exact hS
                  · ftactic => intro hn; exact hSpBad fun hp => hn ⟨hOpLe, hSrcLe, hTreeWf, hp⟩
                  · ftactic => exact hSpVals
            · ftactic =>
                have hTreeWf : Bsp3DFlatWf tree := hWfIff.mp (by assumption)
                have hSidV : ∀ pr, let r := classifyPolySided poly verts tree pr
                    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6 := fun pr =>
                  classifyPolySided_vals poly verts hTreeWf pr tree.length 0 hTreeWf.1
                    (Nat.sub_le _ _)
                have hSrc0 : poly.srcSolid = 0 := by
                  have h := congrArg BitVec.toNat
                    (by assumption : BitVec.ofNat 64 poly.srcSolid = 0)
                  rwa [hSrcN, h0N] at h
                have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                  (by assumption : opBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                apply wp_call_of_spec
                apply hSid; dsimp only [vals, Arg.val, brepBsp3DClassifyPolySidedSpec]
                refine ⟨poly, verts, tree, rfl, rfl, hTreeWf, hPoly, hVerts, hTree,
                  fun sn hSnGood hSnBad => ?_⟩
                rw [h0N] at hSnGood
                have hSnVals := sided_bv_vals hTreeWf 0 hSnGood hSnBad
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hOp1 : opBv.toNat = 1 := by
                        have h := congrArg BitVec.toNat (by assumption : opBv = 1)
                        rwa [h1N] at h
                      have hEq1 := sided_eq_of_bv hTreeWf 0 (k := 1) (by decide)
                        ((by assumption : sn = 1) ▸ hSnGood hPWf)
                      unfold classifyPolyInTree; simp [hSrc0, hOp1, hEq1]
                  · ftactic =>
                      intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf,
                        polyWf_of_sided_ne6 hSnBad (by rw [(by assumption : sn = 1)]; decide)⟩)
                  · ftactic => exact Or.inr (Or.inl rfl)
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hOp1 : opBv.toNat = 1 := by
                        have h := congrArg BitVec.toNat (by assumption : opBv = 1)
                        rwa [h1N] at h
                      have hEq0 := sided_eq_of_bv hTreeWf 0 (k := 0) (by decide)
                        ((by assumption : sn = 0) ▸ hSnGood hPWf)
                      unfold classifyPolyInTree; simp [hSrc0, hOp1, hEq0]
                  · ftactic =>
                      intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf,
                        polyWf_of_sided_ne6 hSnBad (by rw [(by assumption : sn = 0)]; decide)⟩)
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hOp1 : opBv.toNat = 1 := by
                        have h := congrArg BitVec.toNat (by assumption : opBv = 1)
                        rwa [h1N] at h
                      have hS := hSnGood hPWf
                      have hNe1 : sn ≠ 1 := by assumption
                      have hNe0 : sn ≠ 0 := by assumption
                      unfold classifyPolyInTree; simp only [hSrc0, hOp1,
                        show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true,
                        beq_self_eq_true, ↓reduceIte]
                      have hv := hSidV 0; dsimp only at hv
                      rcases hv with h | h | h | h <;> rw [h] at hS ⊢
                      · exact absurd hS hNe0
                      · exact absurd hS hNe1
                      · exact hS
                      · exact hS
                  · ftactic => intro hn; exact hSnBad fun hp => hn ⟨hOpLe, hSrcLe, hTreeWf, hp⟩
                  · ftactic => exact hSnVals
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hOp2 : opBv.toNat = 2 :=
                        bsp3d_eq_two_of_le2_ne hOpLe hOpNe0 fun h =>
                          (by assumption : opBv ≠ 1) (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
                      have hEq0 := sided_eq_of_bv hTreeWf 0 (k := 0) (by decide)
                        ((by assumption : sn = 0) ▸ hSnGood hPWf)
                      unfold classifyPolyInTree; simp [hSrc0, hOp2, hEq0]
                  · ftactic =>
                      intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf,
                        polyWf_of_sided_ne6 hSnBad (by rw [(by assumption : sn = 0)]; decide)⟩)
                  · ftactic => exact Or.inr (Or.inl rfl)
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hOp2 : opBv.toNat = 2 :=
                        bsp3d_eq_two_of_le2_ne hOpLe hOpNe0 fun h =>
                          (by assumption : opBv ≠ 1) (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
                      have hEq1 := sided_eq_of_bv hTreeWf 0 (k := 1) (by decide)
                        ((by assumption : sn = 1) ▸ hSnGood hPWf)
                      unfold classifyPolyInTree; simp [hSrc0, hOp2, hEq1]
                  · ftactic =>
                      intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf,
                        polyWf_of_sided_ne6 hSnBad (by rw [(by assumption : sn = 1)]; decide)⟩)
                  · ftactic => exact Or.inl rfl
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hOp2 : opBv.toNat = 2 :=
                        bsp3d_eq_two_of_le2_ne hOpLe hOpNe0 fun h =>
                          (by assumption : opBv ≠ 1) (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
                      have hS := hSnGood hPWf
                      have hNe0 : sn ≠ 0 := by assumption
                      have hNe1 : sn ≠ 1 := by assumption
                      unfold classifyPolyInTree; simp only [hSrc0, hOp2,
                        show ((2 : Nat) == 0) = false by decide,
                        show ((2 : Nat) == 1) = false by decide,
                        Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
                      have hv := hSidV 0; dsimp only at hv
                      rcases hv with h | h | h | h <;> rw [h] at hS ⊢
                      · exact absurd hS hNe0
                      · exact absurd hS hNe1
                      · exact hS
                      · exact hS
                  · ftactic => intro hn; exact hSnBad fun hp => hn ⟨hOpLe, hSrcLe, hTreeWf, hp⟩
                  · ftactic => exact hSnVals
            · ftactic =>
                have hTreeWf : Bsp3DFlatWf tree := hWfIff.mp (by assumption)
                have hSidV : ∀ pr, let r := classifyPolySided poly verts tree pr
                    r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 6 := fun pr =>
                  classifyPolySided_vals poly verts hTreeWf pr tree.length 0 hTreeWf.1
                    (Nat.sub_le _ _)
                have hSrc1 : poly.srcSolid = 1 :=
                  bsp3d_eq_one_of_le1_ne0 hSrcLe fun h =>
                    (by assumption : BitVec.ofNat 64 poly.srcSolid ≠ 0) (by simp [h])
                apply wp_call_of_spec
                apply hSid; dsimp only [vals, Arg.val, brepBsp3DClassifyPolySidedSpec]
                refine ⟨poly, verts, tree, rfl, rfl, hTreeWf, hPoly, hVerts, hTree,
                  fun sn hSnGood hSnBad => ?_⟩
                rw [h0N] at hSnGood
                have hSnVals := sided_bv_vals hTreeWf 0 hSnGood hSnBad
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      rintro ⟨_, _, _, hPWf⟩
                      have hS := hSnGood hPWf; have hGe2 : 2 ≤ sn.toNat := by assumption
                      unfold classifyPolyInTree; simp only [hSrc1,
                        show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true, ↓reduceIte]
                      have hv := hSidV 0; dsimp only at hv
                      rcases hv with h | h | h | h <;> rw [h] at hS ⊢
                      · rw [hS] at hGe2; exact absurd hGe2 (by decide)
                      · rw [hS] at hGe2; exact absurd hGe2 (by decide)
                      · exact hS
                      · exact hS
                  · ftactic => intro hn; exact hSnBad fun hp => hn ⟨hOpLe, hSrcLe, hTreeWf, hp⟩
                  · ftactic => exact hSnVals
                  ftactic =>
                    have hSnLt2 : sn.toNat < 2 := Nat.lt_of_not_le (by assumption)
                    have hPWf : Bsp3DPolyWf verts poly := polyWf_of_sided_ne6 hSnBad fun h => by
                      rw [h] at hSnLt2; exact absurd hSnLt2 (by decide)
                    apply wp_call_of_spec
                    apply hSid; dsimp only [vals, Arg.val, brepBsp3DClassifyPolySidedSpec]
                    refine ⟨poly, verts, tree, rfl, rfl, hTreeWf, hPoly, hVerts, hTree,
                      fun sp hSpGood hSpBad => ?_⟩
                    rw [h1N] at hSpGood
                    have hSpVals := sided_bv_vals hTreeWf 1 hSpGood hSpBad
                    have hSnEq : classifyPolySided poly verts tree 0 = sn.toNat :=
                      sided_eq_of_bv hTreeWf 0 (Nat.lt_trans hSnLt2 (by decide))
                        (by rw [BitVec.ofNat_toNat]; exact hSnGood hPWf)
                    sym =>
                      fsteps
                      · ftactic =>
                          intro _
                          have hS := hSpGood hPWf; have hGe2 : 2 ≤ sp.toNat := by assumption
                          unfold classifyPolyInTree; simp only [hSrc1,
                            show ((1 : Nat) == 0) = false by decide, Bool.false_eq_true,
                            ↓reduceIte, hSnEq, Nat.not_le_of_gt hSnLt2]
                          have hv := hSidV 1; dsimp only at hv
                          rcases hv with h | h | h | h <;> rw [h] at hS ⊢
                          · rw [hS] at hGe2; exact absurd hGe2 (by decide)
                          · rw [hS] at hGe2; exact absurd hGe2 (by decide)
                          · exact hS
                          · exact hS
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact hSpVals
                      · ftactic =>
                          intro _
                          have hOp0 : opBv.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : opBv = 0)
                            rwa [h0N] at h
                          have hSn0 : sn.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : sn = 0)
                            rwa [h0N] at h
                          have hSp0 : sp.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : sp = 0)
                            rwa [h0N] at h
                          have hSpEq : classifyPolySided poly verts tree 1 = sp.toNat :=
                            sided_eq_of_bv hTreeWf 1 (hSp0 ▸ (by decide))
                              (by rw [BitVec.ofNat_toNat]; exact hSpGood hPWf)
                          unfold classifyPolyInTree
                          simp [hSrc1, hOp0, hSnEq, hSpEq, hSn0, hSp0]
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact Or.inr (Or.inl rfl)
                      · ftactic =>
                          intro _
                          have hOp0 : opBv.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : opBv = 0)
                            rwa [h0N] at h
                          have hSpLt2 : sp.toNat < 2 := Nat.lt_of_not_le (by assumption)
                          have hSpNe0 : sp.toNat ≠ 0 := fun h =>
                            (by assumption : sp ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          have hSpEq : classifyPolySided poly verts tree 1 = sp.toNat :=
                            sided_eq_of_bv hTreeWf 1 (Nat.lt_trans hSpLt2 (by decide))
                              (by rw [BitVec.ofNat_toNat]; exact hSpGood hPWf)
                          unfold classifyPolyInTree
                          simp [hSrc1, hOp0, hSnEq, hSpEq, Nat.not_le_of_gt hSnLt2,
                                Nat.not_le_of_gt hSpLt2, beq_false_of_ne hSpNe0]
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact Or.inl rfl
                      · ftactic =>
                          intro _
                          have hOp0 : opBv.toNat = 0 := by
                            have h := congrArg BitVec.toNat (by assumption : opBv = 0)
                            rwa [h0N] at h
                          have hSpLt2 : sp.toNat < 2 := Nat.lt_of_not_le (by assumption)
                          have hSnNe0 : sn.toNat ≠ 0 := fun h =>
                            (by assumption : sn ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          have hSpEq : classifyPolySided poly verts tree 1 = sp.toNat :=
                            sided_eq_of_bv hTreeWf 1 (Nat.lt_trans hSpLt2 (by decide))
                              (by rw [BitVec.ofNat_toNat]; exact hSpGood hPWf)
                          unfold classifyPolyInTree
                          simp [hSrc1, hOp0, hSnEq, hSpEq, Nat.not_le_of_gt hSnLt2,
                                Nat.not_le_of_gt hSpLt2, beq_false_of_ne hSnNe0]
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact Or.inl rfl
                      · ftactic =>
                          intro _
                          have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                            (by assumption : opBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          have hSn1 : sn.toNat = 1 := by
                            have h := congrArg BitVec.toNat (by assumption : sn = 1)
                            rwa [h1N] at h
                          have hSp1 : sp.toNat = 1 := by
                            have h := congrArg BitVec.toNat (by assumption : sp = 1)
                            rwa [h1N] at h
                          have hSpEq : classifyPolySided poly verts tree 1 = sp.toNat :=
                            sided_eq_of_bv hTreeWf 1 (hSp1 ▸ (by decide))
                              (by rw [BitVec.ofNat_toNat]; exact hSpGood hPWf)
                          unfold classifyPolyInTree
                          simp [hSrc1, beq_false_of_ne hOpNe0, hSnEq, hSpEq, hSn1, hSp1]
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact Or.inr (Or.inl rfl)
                      · ftactic =>
                          intro _
                          have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                            (by assumption : opBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          have hSpLt2 : sp.toNat < 2 := Nat.lt_of_not_le (by assumption)
                          have hSpNe1 : sp.toNat ≠ 1 := fun h =>
                            (by assumption : sp ≠ 1) (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
                          have hSpEq : classifyPolySided poly verts tree 1 = sp.toNat :=
                            sided_eq_of_bv hTreeWf 1 (Nat.lt_trans hSpLt2 (by decide))
                              (by rw [BitVec.ofNat_toNat]; exact hSpGood hPWf)
                          unfold classifyPolyInTree
                          simp [hSrc1, beq_false_of_ne hOpNe0, hSnEq, hSpEq,
                                Nat.not_le_of_gt hSnLt2, Nat.not_le_of_gt hSpLt2,
                                beq_false_of_ne hSpNe1]
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact Or.inl rfl
                      · ftactic =>
                          intro _
                          have hOpNe0 : opBv.toNat ≠ 0 := fun h =>
                            (by assumption : opBv ≠ 0) (BitVec.eq_of_toNat_eq (by rw [h, h0N]))
                          have hSpLt2 : sp.toNat < 2 := Nat.lt_of_not_le (by assumption)
                          have hSnNe1 : sn.toNat ≠ 1 := fun h =>
                            (by assumption : sn ≠ 1) (BitVec.eq_of_toNat_eq (by rw [h, h1N]))
                          have hSpEq : classifyPolySided poly verts tree 1 = sp.toNat :=
                            sided_eq_of_bv hTreeWf 1 (Nat.lt_trans hSpLt2 (by decide))
                              (by rw [BitVec.ofNat_toNat]; exact hSpGood hPWf)
                          unfold classifyPolyInTree
                          simp [hSrc1, beq_false_of_ne hOpNe0, hSnEq, hSpEq,
                                Nat.not_le_of_gt hSnLt2, Nat.not_le_of_gt hSpLt2,
                                beq_false_of_ne hSnNe1]
                      · ftactic => intro hn; exact False.elim (hn ⟨hOpLe, hSrcLe, hTreeWf, hPWf⟩)
                      · ftactic => exact Or.inl rfl

#assert_std3 brep_bsp3d_classify_poly_in_tree_wp

/-! ## 4. `brep_bsp3d_filter_faces_wp` (`10`) -/

private theorem outPoly_roundtrip_eq {curP : Bsp3DPolyModel} {op : Nat}
    (hpaR : bsp3dInI64Range curP.a) (hpbR : bsp3dInI64Range curP.b)
    (hpcR : bsp3dInI64Range curP.c) (hpdR : bsp3dInI64Range curP.d)
    (hPB : curP.plane.Bounded) :
    let outP := if op == 2 && curP.srcSolid == 1 then curP.flipPlane else curP
    ({ a := (BitVec.ofInt 64 outP.a).toInt, b := (BitVec.ofInt 64 outP.b).toInt
     , c := (BitVec.ofInt 64 outP.c).toInt, d := (BitVec.ofInt 64 outP.d).toInt
     , vStart := curP.vStart, vCount := curP.vCount
     , srcSolid := curP.srcSolid, faceId := curP.faceId } : Bsp3DPolyModel) = outP := by
  dsimp only
  have hR : ∀ (outP : Bsp3DPolyModel),
      outP = (if op == 2 && curP.srcSolid == 1 then curP.flipPlane else curP) →
      bsp3dInI64Range outP.a ∧ bsp3dInI64Range outP.b ∧
      bsp3dInI64Range outP.c ∧ bsp3dInI64Range outP.d ∧
      outP.vStart = curP.vStart ∧ outP.vCount = curP.vCount ∧
      outP.srcSolid = curP.srcSolid ∧ outP.faceId = curP.faceId := by
    intro outP hEq; subst hEq; split
    · unfold Bsp3DPolyModel.flipPlane
      exact ⟨bsp3d_neg_in_i64_of_le hPB.1 hPB.2.1 (by decide) (by decide),
             bsp3d_neg_in_i64_of_le hPB.2.2.1 hPB.2.2.2.1 (by decide) (by decide),
             bsp3d_neg_in_i64_of_le hPB.2.2.2.2.1 hPB.2.2.2.2.2.1 (by decide) (by decide),
             bsp3d_neg_in_i64_of_le hPB.2.2.2.2.2.2.1 hPB.2.2.2.2.2.2.2.1 (by decide) (by decide),
             rfl, rfl, rfl, rfl⟩
    · exact ⟨hpaR, hpbR, hpcR, hpdR, rfl, rfl, rfl, rfl⟩
  generalize hO : (if op == 2 && curP.srcSolid == 1 then curP.flipPlane else curP) = outP
  obtain ⟨ra, rb, rc, rd, r1, r2, r3, r4⟩ := hR outP hO.symm
  cases outP
  rw [bv64_ofInt_toInt_b3 ra, bv64_ofInt_toInt_b3 rb,
      bv64_ofInt_toInt_b3 rc, bv64_ofInt_toInt_b3 rd]
  simp only at r1 r2 r3 r4; rw [r1, r2, r3, r4]

private theorem filter_errOwn {outPtr dstPtr : BitVec 64} {cap count0 splits0 k : Nat}
    {acc : List Bsp3DPolyModel} {R : Mem 64 → Prop} {mR ml : Mem 64}
    (hRm : R mR) (hAccLen : acc.length = k) (hKLeCap : k ≤ cap)
    (hInvM : (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ Bsp3DPolyArrayAt dstPtr acc ⋆
      Bsp3DPolySlots (dstPtr + BitVec.ofNat 64 (64 * k)) (cap - k) ⋆ Eq mR) ml) :
    (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ Bsp3DPolySlots dstPtr cap ⋆ R) ml := by
  have hJoin := bsp3dPolyArrayAt_slots_join acc (cap - k)
    (by rw [hAccLen]; fperm hInvM : (Bsp3DPolyArrayAt dstPtr acc ⋆
      Bsp3DPolySlots (dstPtr + BitVec.ofNat 64 (64 * acc.length)) (cap - k) ⋆
      (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ Eq mR)) ml)
  rw [hAccLen, Nat.add_sub_cancel' hKLeCap] at hJoin
  have hJoinR := sep_eq_to_pred hRm (fperm% hJoin :
    ((Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ Bsp3DPolySlots dstPtr cap) ⋆ Eq mR) ml)
  fperm hJoinR

private theorem classify_eq_of_bv_w {cls : BitVec 64} {c k : Nat}
    (hc : c < 8) (hk : k < 8) (h1 : cls = BitVec.ofNat 64 k) (h2 : cls = BitVec.ofNat 64 c) :
    c = k := by
  have hN := congrArg BitVec.toNat (h1.symm.trans h2)
  rw [bv64_ofNat_toNat_b3 (Nat.lt_trans hk (by decide)),
    bv64_ofNat_toNat_b3 (Nat.lt_trans hc (by decide))] at hN
  exact hN.symm

public theorem brep_bsp3d_filter_faces_wp (Γ : Env)
    (hWf : Γ.Has "brep_bsp3d_check_tree_wf" brepBsp3DCheckTreeWfSpec)
    (hInTree : Γ.Has "brep_bsp3d_classify_poly_in_tree" brepBsp3DClassifyPolyInTreeSpec) :
    ∀ xs m Q X, brepBsp3DFilterFacesSpec xs m Q X →
      Func.wp Γ brep_bsp3d_filter_faces.body xs m Q X := by
  dsimp [brep_bsp3d_filter_faces]
  rintro ⟨srcPtr, treePtr, nNodesBv, opBv, outPtr, ⟨⟩⟩ m Q X
    ⟨polys, verts, tree, dstPtr, cap, count0, splits0, R, rfl, hCapLt, hm0, hRro, hQ⟩
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxN : BitVec.toNat (0x0FFFFFFF : BitVec 64) = bsp3dMaxCount := rfl
  have hMaxV : bsp3dMaxCount = 0x0FFFFFFF := rfl
  obtain ⟨mBuf, mR, hu0, hdj0, hBuf0, hRm⟩ := sep_iff.mp
    (fperm% hm0 : ((Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆
      Bsp3DPolySlots dstPtr cap) ⋆ R) m)
  have hmEq0 : ((Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆
      Bsp3DPolySlots dstPtr cap) ⋆ Eq mR) m := sep_iff.mpr ⟨mBuf, mR, hu0, hdj0, hBuf0, rfl⟩
  have hR0 := hRro mR hRm
  obtain ⟨polysPtr, vertsPtr, lpR, lnpR, lvR, lnvR, hPAR, hVAR⟩ := hR0.1
  have hTreeR := hR0.2
  have hEqFrame0 : (Eq mR ⋆ (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆
      Bsp3DPolySlots dstPtr cap)) m := by fperm hmEq0
  have lpPtr := loadVal_frame hEqFrame0 lpR
  have lnp := loadVal_frame hEqFrame0 lnpR
  have lvPtr := loadVal_frame hEqFrame0 lvR
  have lnv := loadVal_frame hEqFrame0 lnvR
  have hTreeRo0 := lift_nodeArr_eq hmEq0 hTreeR
  have hPLenLt := hPAR.1; have hVLenLt := hVAR.1
  have hPLen64 := bv64_ofNat_toNat_b3 (n := polys.length) (Nat.lt_trans hPLenLt (by decide))
  have hVLen64 := bv64_ofNat_toNat_b3 (n := verts.length) (Nat.lt_trans hVLenLt (by decide))
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    bsp3dPolyBufAt_loads (fperm% hm0 : (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ _) m)
  have hCap64N := bv64_ofNat_toNat_b3 hCap64
  dsimp only [Func.wp, brep_bsp3d_filter_faces_body]
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr (Or.inr rfl)
    · ftactic => exact fail6_iff_b3 fun h => Nat.not_le_of_gt (by assumption) h.1
    · ftactic => intro h; exact absurd h (by decide)
    · ftactic => intro _; exact hm0
    · ftactic => intro _; exact ⟨rfl, rfl⟩
    ftactic =>
      have hOpLe : opBv.toNat ≤ 2 := Nat.le_of_not_lt (by assumption)
      apply wp_call_of_spec
      apply hWf; dsimp only [vals, Arg.val, brepBsp3DCheckTreeWfSpec]
      refine ⟨tree, rfl, hTreeRo0, fun rcWf _ hWfIff => ?_⟩
      sym =>
        fsteps_nogrp
        · ftactic => exact Or.inr (Or.inr rfl)
        · ftactic => exact fail6_iff_b3 fun h =>
            (by assumption : rcWf ≠ 1) (hWfIff.mpr h.2.1)
        · ftactic => intro h; exact absurd h (by decide)
        · ftactic => intro _; exact hm0
        · ftactic => intro _; exact ⟨rfl, rfl⟩
        ftactic =>
          have hTreeWf : Bsp3DFlatWf tree := hWfIff.mp (by assumption)
          sym =>
            ftactic => apply wp_load64_b3 lpPtr
            fsteps_nogrp
            ftactic => apply wp_load64_b3 lnp
            fsteps_nogrp
            ftactic => apply wp_load64_b3 lvPtr
            fsteps_nogrp
            ftactic => apply wp_load64_b3 lnv
            fsteps_nogrp
            · ftactic => exact Or.inr (Or.inr rfl)
            · ftactic =>
                refine fail6_iff_b3 fun h => ?_
                have hGt : bsp3dMaxCount < polys.length := by
                  rw [← hMaxN, ← hPLen64]; assumption
                exact Nat.not_le_of_gt hGt h.2.2.1
            · ftactic => intro h; exact absurd h (by decide)
            · ftactic => intro _; exact hm0
            · ftactic => intro _; exact ⟨rfl, rfl⟩
            · ftactic => exact Or.inr (Or.inr rfl)
            · ftactic =>
                refine fail6_iff_b3 fun h => ?_
                have hGt : bsp3dMaxCount < verts.length := by
                  rw [← hMaxN, ← hVLen64]; assumption
                exact Nat.not_le_of_gt hGt h.2.2.2.1
            · ftactic => intro h; exact absurd h (by decide)
            · ftactic => intro _; exact hm0
            · ftactic => intro _; exact ⟨rfl, rfl⟩
            ftactic =>
              have hPLeMax : polys.length ≤ bsp3dMaxCount :=
                Nat.le_of_not_lt (by rw [← hMaxN, ← hPLen64]; assumption)
              have hVLeMax : verts.length ≤ bsp3dMaxCount :=
                Nat.le_of_not_lt (by rw [← hMaxN, ← hVLen64]; assumption)
              sym =>
                ftactic => apply wp_load64_b3 lDst
                fsteps_nogrp
                ftactic => apply wp_load64_b3 lCap
                fsteps_nogrp
                ftactic =>
                  floop_inv
                    (inv := fun (kept, splits, i, ()) ml =>
                      i.toNat ≤ polys.length ∧
                      kept.toNat ≤ cap ∧ kept.toNat ≤ i.toNat ∧ splits.toNat ≤ i.toNat ∧
                      (∀ j, j < i.toNat → ∀ (hjl : j < polys.length),
                        let p := polys[j]'hjl
                        p.srcSolid ≤ 1 ∧ Bsp3DPolyWf verts p ∧
                        classifyPolyInTree p verts tree opBv.toNat ≠ 6) ∧
                      ∃ (acc : List Bsp3DPolyModel),
                        acc.length = kept.toNat ∧
                        acc = bsp3dFilterKeptPolys (polys.take i.toNat) verts tree opBv.toNat ∧
                        splits.toNat =
                          bsp3dFilterSplitCount (polys.take i.toNat) verts tree opBv.toNat ∧
                        (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆
                         Bsp3DPolyArrayAt dstPtr acc ⋆
                         Bsp3DPolySlots (dstPtr + BitVec.ofNat 64 (64 * kept.toNat))
                           (cap - kept.toNat) ⋆ Eq mR) ml)
                    (μ := fun (_, _, i, ()) => polys.length - i.toNat)
                  · fjump
                    refine ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _,
                      fun _ hj _ => absurd hj (Nat.not_lt_zero _),
                      [], by simp, by rw [h0N]; simp [bsp3dFilterKeptPolys],
                      by rw [h0N]; simp [bsp3dFilterSplitCount], ?_⟩
                    rw [h0N]
                    simp only [Bsp3DPolyArrayAt, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
                    fperm hmEq0
                  · rename_i ml ih hiLe hKLeCap hKLeI hSLeI hPreValid acc hAccLen hAccEq hSpEq hInvM
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hiLt : i.toNat < polys.length := by rw [← hPLen64]; assumption
                          have hi1Lt64 : i.toNat + 1 < 2 ^ 64 :=
                            Nat.lt_of_le_of_lt (Nat.le_trans (Nat.succ_le_of_lt hiLt) hPLeMax)
                              (by decide)
                          have hi1Nat := bv64_add1_toNat_b3 (x := i) hi1Lt64
                          have hInvSp : ((Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆
                              Bsp3DPolyArrayAt dstPtr acc ⋆
                              Bsp3DPolySlots (dstPtr + BitVec.ofNat 64 (64 * kept.toNat))
                                (cap - kept.toNat)) ⋆ Eq mR) ml := by fperm hInvM
                          have hErrOwn := filter_errOwn hRm hAccLen hKLeCap hInvM
                          have hPA := lift_polyArr_eq hInvSp hPAR
                          have hVA := lift_vertArr_eq hInvSp hVAR
                          have hTreeRo := lift_nodeArr_eq hInvSp hTreeR
                          let curP := polys[i.toNat]'hiLt
                          have hPRo : Bsp3DPolyRoAt (polysPtr + i * (64 : BitVec 64)) curP ml := by
                            rw [bv64_mul64_b3]; exact hPA.2 i.toNat hiLt
                          apply wp_call_of_spec
                          apply hInTree; dsimp only [vals, Arg.val, brepBsp3DClassifyPolyInTreeSpec]
                          refine ⟨curP, verts, tree, rfl, rfl, hPRo, hVA, hTreeRo,
                            fun cls hClsGood hClsBad _ => ?_⟩
                          have hMemI : curP ∈ polys := List.getElem_mem hiLt
                          have hCLt8 := classifyPolyInTree_lt8 curP verts hTreeWf opBv.toNat
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr (Or.inr rfl)
                            · ftactic =>
                                exact fail6_iff_b3 fun h => by
                                  obtain ⟨hS1, hPWf, hNe6⟩ := h.2.2.2.2.1 curP hMemI
                                  have hC := hClsGood ⟨hOpLe, hS1, hTreeWf, hPWf⟩
                                  rw [(by assumption : cls = (6 : BitVec 64))] at hC
                                  have hN := congrArg BitVec.toNat hC
                                  rw [show BitVec.toNat (6 : BitVec 64) = 6 from rfl,
                                      bv64_ofNat_toNat_b3 (Nat.lt_trans hCLt8 (by decide))] at hN
                                  exact hNe6 hN.symm
                            · ftactic => intro h; exact absurd h (by decide)
                            · ftactic => intro _; exact hErrOwn
                            · ftactic =>
                                intro hNot
                                exact False.elim (hNot ⟨hOpLe, hTreeWf, hPLeMax, hVLeMax⟩)
                            ftactic =>
                              have hClsNe6 : cls ≠ (6 : BitVec 64) := by assumption
                              have hCurOk : curP.srcSolid ≤ 1 ∧ Bsp3DPolyWf verts curP :=
                                Classical.byContradiction fun hn =>
                                  hClsNe6 (hClsBad fun h => hn ⟨h.2.1, h.2.2.2⟩)
                              have hClsEq : cls = BitVec.ofNat 64
                                  (classifyPolyInTree curP verts tree opBv.toNat) :=
                                hClsGood ⟨hOpLe, hCurOk.1, hTreeWf, hCurOk.2⟩
                              have hCurNe6 : classifyPolyInTree curP verts tree opBv.toNat ≠ 6 :=
                                fun h6 => hClsNe6 (by rw [hClsEq, h6]; rfl)
                              have hNextValid : ∀ j, j < i.toNat + 1 →
                                  ∀ (hjl : j < polys.length),
                                  let p := polys[j]'hjl
                                  p.srcSolid ≤ 1 ∧ Bsp3DPolyWf verts p ∧
                                  classifyPolyInTree p verts tree opBv.toNat ≠ 6 := by
                                intro j hj hjl
                                by_cases hji : j = i.toNat
                                · subst hji; exact ⟨hCurOk.1, hCurOk.2, hCurNe6⟩
                                · exact hPreValid j (bsp3d_lt_of_le_succ_ne_w hj hji) hjl
                              sym =>
                                fsteps
                                · ftactic => exact Or.inr (Or.inl rfl)
                                · ftactic =>
                                    have hCls1 : cls = (1 : BitVec 64) := by assumption
                                    exact ⟨fun h => absurd h (by decide), fun h => by
                                      have hLenLe : (bsp3dFilterKeptPolys
                                          (polys.take (i.toNat + 1)) verts tree
                                            opBv.toNat).length ≤ cap :=
                                        Nat.le_trans (bsp3dFilterKeptPolys_take_le polys verts
                                          tree opBv.toNat (i.toNat + 1)) h.2.2.2.2.2
                                      have hC1 := classify_eq_of_bv_w hCLt8 (k := 1) (by decide)
                                        hCls1 hClsEq
                                      rw [bsp3dFilterKeptPolys_take_succ polys verts tree
                                          opBv.toNat i.toNat hiLt] at hLenLe
                                      simp only [curP] at hC1
                                      simp only [hC1, beq_self_eq_true, ↓reduceIte,
                                        List.length_append, List.length_singleton, ← hAccEq,
                                        hAccLen] at hLenLe
                                      have hCapLeK : cap ≤ kept.toNat := by
                                        rw [← hCap64N]; assumption
                                      exact absurd (Nat.lt_of_lt_of_le (Nat.lt_succ_self _)
                                        (Nat.le_trans hLenLe hCapLeK)) (Nat.lt_irrefl _)⟩
                                · ftactic => intro h; exact absurd h (by decide)
                                · ftactic => intro _; exact hErrOwn
                                · ftactic =>
                                    intro hNot
                                    exact False.elim (hNot ⟨hOpLe, hTreeWf, hPLeMax, hVLeMax⟩)
                                · ftactic =>
                                    have hCls1 : cls = (1 : BitVec 64) := by assumption
                                    have hKLtCap : kept.toNat < cap :=
                                      Nat.lt_of_not_le (by rw [← hCap64N]; assumption)
                                    have hK1Nat := bv64_add1_toNat_b3 (x := kept)
                                      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hKLeI 1) hi1Lt64)
                                    rcases hPRo with ⟨hpaR, hpbR, hpcR, hpdR, hvs64, hvc64,
                                      hss64, hfi64, lpa, lpb, lpc, lpd, lvs, lvc, lss, lfi⟩
                                    have hssN := bv64_ofNat_toNat_b3 hss64
                                    let outP : Bsp3DPolyModel :=
                                      if opBv.toNat == 2 && curP.srcSolid == 1 then
                                        curP.flipPlane
                                      else curP
                                    have hPtrDst : dstPtr + kept * (64 : BitVec 64) =
                                        dstPtr + BitVec.ofNat 64 (64 * kept.toNat) :=
                                      bv64_mul64_b3 dstPtr kept
                                    sym =>
                                      ftactic => apply wp_load64_b3 lpa
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lpb
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lpc
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lpd
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lvs
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lvc
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lss
                                      fsteps_nogrp
                                      ftactic => apply wp_load64_b3 lfi
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_join_group (ts := [i64, i64, i64, i64])
                                          (P := fun (va, vb, vc, vd, ()) m1 =>
                                            ml = m1 ∧ va = BitVec.ofInt 64 outP.a ∧
                                            vb = BitVec.ofInt 64 outP.b ∧
                                            vc = BitVec.ofInt 64 outP.c ∧
                                            vd = BitVec.ofInt 64 outP.d)
                                        · rintro _Jfl ⟨va, vb, vc, vd, ⟨⟩⟩ m1
                                            ⟨rfl, rfl, rfl, rfl, rfl⟩
                                          let outP' : Bsp3DPolyModel :=
                                            { a := (BitVec.ofInt 64 outP.a).toInt
                                            , b := (BitVec.ofInt 64 outP.b).toInt
                                            , c := (BitVec.ofInt 64 outP.c).toInt
                                            , d := (BitVec.ofInt 64 outP.d).toInt
                                            , vStart := curP.vStart, vCount := curP.vCount
                                            , srcSolid := curP.srcSolid, faceId := curP.faceId }
                                          have hOutEq : outP' = outP :=
                                            outPoly_roundtrip_eq hpaR hpbR hpcR hpdR
                                              hCurOk.2.2.2.2.2.1
                                          have hStepP := bsp3dPolySlots_append_one
                                            (base := dstPtr) (xs := acc)
                                            (rem := cap - kept.toNat) (Nat.sub_pos_of_lt hKLtCap)
                                            outP'
                                            (bv64_toInt_inRange_b3 _) (bv64_toInt_inRange_b3 _)
                                            (bv64_toInt_inRange_b3 _) (bv64_toInt_inRange_b3 _)
                                            hvs64 hvc64 hss64 hfi64
                                            (by rw [hAccLen]; fperm hInvM)
                                          rw [hAccLen] at hStepP
                                          obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7,
                                            hNextP⟩ := hStepP
                                          simp only [outP', BitVec.ofInt_toInt] at ok0 ok1 ok2 ok3
                                          simp only [outP', BitVec.ofInt_toInt] at ok4 ok5 ok6 ok7
                                          simp only [outP', BitVec.ofInt_toInt] at hNextP
                                          rw [← hPtrDst] at ok0 ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNextP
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
                                              have hK1 : (kept + (1 : BitVec 64)).toNat =
                                                  kept.toNat + 1 := hK1Nat
                                              sym =>
                                                fsteps
                                                · ftactic =>
                                                    change polys.length - (i + 1).toNat <
                                                      polys.length - i.toNat
                                                    rw [hI1]
                                                    exact Nat.sub_lt_sub_left hiLt
                                                      (Nat.lt_succ_self _)
                                                · ftactic =>
                                                    have hC1 := classify_eq_of_bv_w hCLt8 (k := 1)
                                                      (by decide) hCls1 hClsEq
                                                    refine ⟨hI1 ▸ Nat.succ_le_of_lt hiLt,
                                                      hK1 ▸ Nat.succ_le_of_lt hKLtCap,
                                                      hK1 ▸ hI1 ▸ Nat.add_le_add_right hKLeI 1,
                                                      hI1 ▸ Nat.le_trans hSLeI (Nat.le_succ _),
                                                      by rw [hI1]; exact hNextValid, acc ++ [outP'],
                                                      by rw [List.length_append,
                                                        List.length_singleton, hAccLen, hK1],
                                                      ?_, ?_, ?_⟩
                                                    · rw [hI1, hOutEq,
                                                        bsp3dFilterKeptPolys_take_succ polys
                                                          verts tree opBv.toNat i.toNat hiLt]
                                                      simp only [curP] at hC1
                                                      simp [hC1, hAccEq, outP, curP]
                                                    · rw [hI1, bsp3dFilterSplitCount_take_succ polys
                                                        verts tree opBv.toNat i.toNat hiLt]
                                                      simp only [curP] at hC1; simp [hC1, hSpEq]
                                                    · rw [hK1, ← Nat.sub_sub]
                                                      fperm hNextP
                                        · intro Jfl hJfl
                                          sym =>
                                            fsteps
                                            · ftactic =>
                                                have hOp2 : opBv.toNat = 2 := by
                                                  rw [(by assumption : opBv = 2)]; rfl
                                                have hS1 : curP.srcSolid = 1 := by
                                                  have h := congrArg BitVec.toNat
                                                    (by assumption :
                                                      BitVec.ofNat 64 curP.srcSolid = 1)
                                                  rwa [hssN, h1N] at h
                                                refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
                                                  (dsimp only [outP]; simp [hOp2, hS1,
                                                    Bsp3DPolyModel.flipPlane, BitVec.ofInt_neg])
                                            · ftactic =>
                                                have hSNe1 : curP.srcSolid ≠ 1 := fun h =>
                                                  (by assumption :
                                                    BitVec.ofNat 64 curP.srcSolid ≠ 1) (by simp [h])
                                                refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
                                                  (dsimp only [outP]; simp [beq_false_of_ne hSNe1])
                                            · ftactic =>
                                                have hOpNe2 : opBv.toNat ≠ 2 := fun h =>
                                                  (by assumption : opBv ≠ 2)
                                                    (BitVec.eq_of_toNat_eq (by rw [h, h2N]))
                                                refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
                                                  (dsimp only [outP]; simp [beq_false_of_ne hOpNe2])
                                · ftactic =>
                                    have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
                                    change polys.length - (i + 1).toNat < polys.length - i.toNat
                                    rw [hI1]
                                    exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _)
                                · ftactic =>
                                    have hCls2 : cls = (2 : BitVec 64) := by assumption
                                    have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
                                    have hS1 : (splits + (1 : BitVec 64)).toNat =
                                        splits.toNat + 1 := bv64_add1_toNat_b3 (x := splits)
                                      (Nat.lt_of_le_of_lt (Nat.add_le_add_right hSLeI 1) hi1Lt64)
                                    have hC2 := classify_eq_of_bv_w hCLt8 (k := 2) (by decide)
                                      hCls2 hClsEq
                                    refine ⟨hI1 ▸ Nat.succ_le_of_lt hiLt, hKLeCap,
                                      hI1 ▸ Nat.le_trans hKLeI (Nat.le_succ _),
                                      hS1 ▸ hI1 ▸ Nat.add_le_add_right hSLeI 1,
                                      by rw [hI1]; exact hNextValid, acc, hAccLen, ?_, ?_, hInvM⟩
                                    · rw [hI1, bsp3dFilterKeptPolys_take_succ polys verts tree
                                        opBv.toNat i.toNat hiLt]
                                      simp only [curP] at hC2; simp [hC2, hAccEq]
                                    · rw [hI1, hS1, bsp3dFilterSplitCount_take_succ polys verts
                                        tree opBv.toNat i.toNat hiLt]
                                      simp only [curP] at hC2; simp [hC2, hSpEq]
                                · ftactic =>
                                    have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
                                    change polys.length - (i + 1).toNat < polys.length - i.toNat
                                    rw [hI1]
                                    exact Nat.sub_lt_sub_left hiLt (Nat.lt_succ_self _)
                                · ftactic =>
                                    have hClsNe1 : cls ≠ (1 : BitVec 64) := by assumption
                                    have hClsNe2 : cls ≠ (2 : BitVec 64) := by assumption
                                    have hI1 : (i + (1 : BitVec 64)).toNat = i.toNat + 1 := hi1Nat
                                    have hCNe1 : classifyPolyInTree curP verts tree
                                        opBv.toNat ≠ 1 := fun h => hClsNe1 (hClsEq.trans (by
                                          rw [h]; rfl))
                                    have hCNe2 : classifyPolyInTree curP verts tree
                                        opBv.toNat ≠ 2 := fun h => hClsNe2 (hClsEq.trans (by
                                          rw [h]; rfl))
                                    refine ⟨hI1 ▸ Nat.succ_le_of_lt hiLt, hKLeCap,
                                      hI1 ▸ Nat.le_trans hKLeI (Nat.le_succ _),
                                      hI1 ▸ Nat.le_trans hSLeI (Nat.le_succ _),
                                      by rw [hI1]; exact hNextValid, acc, hAccLen, ?_, ?_, hInvM⟩
                                    · rw [hI1, bsp3dFilterKeptPolys_take_succ polys verts tree
                                        opBv.toNat i.toNat hiLt]
                                      simp only [curP] at hCNe1
                                      simp [beq_false_of_ne hCNe1, hAccEq]
                                    · rw [hI1, bsp3dFilterSplitCount_take_succ polys verts tree
                                        opBv.toNat i.toNat hiLt]
                                      simp only [curP] at hCNe2
                                      simp [beq_false_of_ne hCNe2, hSpEq]
                      · ftactic =>
                          have hiEnd : i.toNat = polys.length :=
                            Nat.le_antisymm hiLe
                              (Nat.le_of_not_lt (by rw [← hPLen64]; assumption))
                          rw [hiEnd, List.take_length] at hAccEq hSpEq
                          obtain ⟨okC, okS, hmFin⟩ := bsp3dPolyBufAt_store_counts kept.toNat
                            splits.toNat kept.isLt splits.isLt
                            (fperm% hInvM :
                              (Bsp3DPolyBufAt outPtr dstPtr cap count0 splits0 ⋆ _) ml)
                          simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq] at okC okS hmFin
                          apply wp_store64_b3 okC
                          sym => fsteps_nogrp; ftactic =>
                          apply wp_store64_b3 okS
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inl rfl
                            · ftactic =>
                                refine ⟨fun _ => ⟨hOpLe, hTreeWf, hPLeMax, hVLeMax, ?_, ?_⟩,
                                  fun _ => rfl⟩
                                · intro p hp
                                  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hp
                                  exact hPreValid j (hiEnd ▸ hj) hj
                                · rw [← hAccEq, hAccLen]; exact hKLeCap
                            · ftactic =>
                                intro _
                                have hmR' := sep_eq_to_pred hRm
                                  (fperm% hmFin : ((Bsp3DPolyBufAt outPtr dstPtr cap kept.toNat
                                    splits.toNat ⋆ Bsp3DPolyArrayAt dstPtr acc ⋆
                                    Bsp3DPolySlots (dstPtr + BitVec.ofNat 64 (64 * kept.toNat))
                                      (cap - kept.toNat)) ⋆ Eq mR) _)
                                rw [← hAccEq, ← hSpEq, hAccLen]
                                fperm hmR'
                            · ftactic => intro h; exact False.elim (h rfl)
                            · ftactic =>
                                intro hNot
                                exact False.elim (hNot ⟨hOpLe, hTreeWf, hPLeMax, hVLeMax⟩)

#assert_std3 brep_bsp3d_filter_faces_wp

/-! ## 5. Closed `ModuleOk` & `QbeUnit` (`brepBsp3DUnit`, `100%` `#assert_std3`) -/

/-- Canonical arch-free environment for the 12-function Phase-5a 3D BSP/Nef producer module. -/
@[expose] public def brepBsp3DEnv : Env :=
  Env.ofTable brepBsp3DSpecs

/-- `Γ`-parametric segment certificate closing all 12 functions of `brepBsp3DMod`. -/
public theorem brepBsp3DSegCert :
    SegCert [] brepBsp3D_fns brepBsp3DSpecs := by
  intro Γ _ hOwn
  have hEv : Γ.Has "brep_bsp3d_eval_plane" brepBsp3DEvalPlaneSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_eval_plane", [i64, i64, i64, i64], [i64],
      brepBsp3DEvalPlaneSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hWf : Γ.Has "brep_bsp3d_check_tree_wf" brepBsp3DCheckTreeWfSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_check_tree_wf", [i64, i64], [i64],
      brepBsp3DCheckTreeWfSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hPr : Γ.Has "brep_bsp3d_prune_inplace" brepBsp3DPruneInplaceSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_prune_inplace", [i64, i64], [i64],
      brepBsp3DPruneInplaceSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hPB : Γ.Has "brep_bsp3d_graft_part_b" brepBsp3DGraftPartBSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_graft_part_b", [i64, i64, i64, i64, i64], [i64],
      brepBsp3DGraftPartBSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hCl : Γ.Has "brep_bsp3d_classify_poly" brepBsp3DClassifyPolySpec :=
    hOwn.has (e := ⟨"brep_bsp3d_classify_poly", [i64, i64, i64, i64], [i64],
      brepBsp3DClassifyPolySpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hPW : Γ.Has "brep_bsp3d_check_poly_wf" brepBsp3DCheckPolyWfSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_check_poly_wf", [i64, i64, i64], [i64],
      brepBsp3DCheckPolyWfSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hSd : Γ.Has "brep_bsp3d_classify_poly_sided" brepBsp3DClassifyPolySidedSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_classify_poly_sided", [i64, i64, i64, i64, i64, i64], [i64],
      brepBsp3DClassifyPolySidedSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  have hIn : Γ.Has "brep_bsp3d_classify_poly_in_tree" brepBsp3DClassifyPolyInTreeSpec :=
    hOwn.has (e := ⟨"brep_bsp3d_classify_poly_in_tree", [i64, i64, i64, i64, i64, i64], [i64],
      brepBsp3DClassifyPolyInTreeSpec, false⟩) (by simp [brepBsp3DSpecs]) (by xfree)
  simp only [TableImpl, brepBsp3D_fns, brepBsp3DSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_eval_plane_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_check_tree_wf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_point_in_tree_wp Γ hWf hEv⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_complement_wp Γ hWf⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_prune_inplace_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_graft_part_b_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_boolean_merge_wp Γ hWf hPB hPr⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_classify_poly_wp Γ hEv⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_check_poly_wf_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_classify_poly_sided_wp Γ hCl hPW⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_classify_poly_in_tree_wp Γ hWf hSd⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_bsp3d_filter_faces_wp Γ hWf hIn⟩,
    trivial⟩

public theorem brepBsp3DMod_checkAcyclic : brepBsp3DMod.checkAcyclic = true := by
  decide +kernel

public theorem brepBsp3D_allFns_wf : AllFns Fn.Wf brepBsp3DMod.fns := by
  simp only [AllFns, brepBsp3DMod, brepBsp3D_fns]
  exact ⟨brep_bsp3d_eval_plane_wf, brep_bsp3d_check_tree_wf_wf,
    brep_bsp3d_point_in_tree_wf, brep_bsp3d_complement_wf,
    brep_bsp3d_prune_inplace_wf, brep_bsp3d_graft_part_b_wf,
    brep_bsp3d_boolean_merge_wf, brep_bsp3d_classify_poly_wf,
    brep_bsp3d_check_poly_wf_wf, brep_bsp3d_classify_poly_sided_wf,
    brep_bsp3d_classify_poly_in_tree_wf, brep_bsp3d_filter_faces_wf, trivial⟩

public theorem brepBsp3DSpecs_sigs :
    brepBsp3DSpecs.map SpecEntry.sig = brepBsp3DMod.fns.map Fn.sig := by
  rfl

public theorem brepBsp3DMod_ok :
    ModuleOk brepBsp3DEnv brepBsp3DMod :=
  ModuleOk.ofCanonicalSigs brepBsp3DMod_checkAcyclic brepBsp3D_allFns_wf
    brepBsp3DSpecs_sigs fun Γ hSat => brepBsp3DSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepBsp3DUnit : QbeUnit :=
  ⟨brepBsp3DMod, brepBsp3DEnv, brepBsp3DMod_ok⟩

#assert_std3 brepBsp3DEnv
#assert_std3 brepBsp3DSegCert
#assert_std3 brepBsp3DMod_checkAcyclic
#assert_std3 brepBsp3D_allFns_wf
#assert_std3 brepBsp3DSpecs_sigs
#assert_std3 brepBsp3DMod_ok
#assert_std3 brepBsp3DUnit

end LeanQbe.T.Examples.BRep.Proofs
