/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Spec.MinkowskiProd
public import LeanQbe.T.Examples.BRep.Proofs.MinkowskiProdMath
public import LeanQbe.T.Examples.BRep.Proofs.MinkowskiProdCoreWp
import LeanQbe.T.Examples.BRep.Proofs.Bsp3DMath
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation

/-!
# FrameCalc V2.10 WP Proofs (`7`–`14`), `ModuleOk`, & Closed `QbeUnit` (`MinkowskiProdWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100%` `#assert_std3`) WP proofs for functions `7`–`14`, plus
closed `brepMinkowskiProdEnv`, `brepMinkowskiProdSegCert`, `brepMinkowskiProdMod_ok`, and
`brepMinkowskiProdUnit` (`17` pure-GPR fns: `14` exported + `3` internal helpers, dual-arch).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.MinkowskiProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ### Compact `private` Branch, Loop, & Bound Micro-Helpers -/

private theorem planeD_inRange_wp {pl : Plane3D} (hB : pl.Bounded) : minkpInI64Range pl.d :=
  ⟨Int.le_trans (by decide) hB.2.2.2.2.2.2.1, Int.lt_of_le_of_lt hB.2.2.2.2.2.2.2.1 (by decide)⟩
private theorem bv64_slt_lo_fail_wp {x : BitVec 64} (lo : BitVec 64) (h : x.slt lo = true)
    (hle : lo.toInt ≤ x.toInt) : False := Int.not_lt.mpr hle (BitVec.slt_iff_toInt_lt.mp h)
private theorem bv64_slt_hi_fail_wp {x : BitVec 64} (hi : BitVec 64) (h : hi.slt x = true)
    (hle : x.toInt ≤ hi.toInt) : False := Int.not_lt.mpr hle (BitVec.slt_iff_toInt_lt.mp h)
private theorem bv64_validRadius_of_slt_false_wp (x : BitVec 64)
    (hlo : x.slt 1 = false) (hhi : (262144 : BitVec 64).slt x = false) : minkpValidRadius x.toInt :=
  ⟨bv64_slt_false_iff_mp.mp hlo, bv64_slt_false_iff_mp.mp hhi⟩
private theorem bv64_validSetback_of_slt_false_wp (x : BitVec 64)
    (hlo : x.slt 1 = false) (hhi : (274877906944 : BitVec 64).slt x = false) :
    minkpValidSetback x.toInt := ⟨bv64_slt_false_iff_mp.mp hlo, bv64_slt_false_iff_mp.mp hhi⟩
private theorem roArr_len_lt64_wp {base : BitVec 64} {planes : List Plane3D} {m : Mem 64}
    (h : MinkPlaneRoArrayAt base planes m) : planes.length < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h.1 (by decide)
private theorem vertArr_len_lt64_wp {base : BitVec 64} {verts : List Bsp3DVertModel} {m : Mem 64}
    (h : MinkpVertRoArrayAt base verts m) : verts.length < 2 ^ 64 :=
  Nat.lt_of_lt_of_le h.1 (by decide)
private theorem ofNat64_eq0_fail_wp {n : Nat} (hLen64 : (BitVec.ofNat 64 n).toNat = n)
    (h0 : BitVec.ofNat 64 n = 0) (hpos : 0 < n) : False :=
  Nat.ne_of_gt hpos (hLen64 ▸ congrArg BitVec.toNat h0)
private theorem ofNat64_pos_of_ne0_wp {n : Nat} (h : BitVec.ofNat 64 n ≠ 0) : 0 < n :=
  Nat.pos_of_ne_zero fun hz => h (hz ▸ rfl)
private theorem loop_step_toNat_wp {i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (hn : n < 2 ^ 64) : (i + (1 : BitVec 64)).toNat = i.toNat + 1 :=
  bv64_add1_toNat_mp (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hi) hn)
private theorem loop_measure_dec_wp {i : BitVec 64} {n : Nat} (hi : i.toNat < n)
    (hn : n < 2 ^ 64) : n - (i + (1 : BitVec 64)).toNat < n - i.toNat :=
  loop_step_toNat_wp hi hn ▸ Nat.sub_succ_lt_self n i.toNat hi
private theorem loop_inv_step_wp {i : BitVec 64} {n : Nat} {P : (k : Nat) → k < n → Prop}
    (hi : i.toNat < n) (hn : n < 2 ^ 64)
    (hPre : ∀ (k : Nat) (_ : k < i.toNat) (hkL : k < n), P k hkL) (hCur : P i.toNat hi) :
    (i + (1 : BitVec 64)).toNat ≤ n ∧
      ∀ (k : Nat) (_ : k < (i + (1 : BitVec 64)).toNat) (hkL : k < n), P k hkL := by
  rw [loop_step_toNat_wp hi hn]; refine ⟨Nat.succ_le_of_lt hi, fun k hk hkL => ?_⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
  · exact hPre k hlt hkL
  · exact hCur
private theorem loop_exit_eq_wp {i : BitVec 64} {n : Nat} (hiLe : i.toNat ≤ n)
    (hLen64 : (BitVec.ofNat 64 n).toNat = n) (hNotLt : ¬ i.toNat < (BitVec.ofNat 64 n).toNat) :
    i.toNat = n := Nat.le_antisymm hiLe (Nat.le_of_not_lt (hLen64 ▸ hNotLt))
private theorem bv64_add_toNat_of_lt {a b : Nat} (hab : a + b < 2 ^ 64) :
    (BitVec.ofNat 64 a + BitVec.ofNat 64 b).toNat = a + b := by
  rw [BitVec.toNat_add, bv64_ofNat_toNat_mp (Nat.lt_of_le_of_lt (Nat.le_add_right a b) hab),
      bv64_ofNat_toNat_mp (Nat.lt_of_le_of_lt (Nat.le_add_left b a) hab), Nat.mod_eq_of_lt hab]
private theorem bv64_add_eq_of_lt {a b : Nat} (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.eq_of_toNat_eq (by rw [bv64_add_toNat_of_lt hab, bv64_ofNat_toNat_mp hab])
private theorem cap_ult_fail_wp {n c cap : Nat} (hCap64 : cap < 2 ^ 64)
    (hnc64 : n + c < 2 ^ 64) (hlt : cap % 2 ^ 64 < (n + c) % 2 ^ 64) (hle : n + c ≤ cap) : False :=
  Nat.not_lt.mpr hle (by rwa [Nat.mod_eq_of_lt hCap64, Nat.mod_eq_of_lt hnc64] at hlt)
private theorem cap_ult_ok_wp {n c cap : Nat} (hCap64 : cap < 2 ^ 64)
    (hnc64 : n + c < 2 ^ 64) (hnlt : ¬ cap % 2 ^ 64 < (n + c) % 2 ^ 64) : n + c ≤ cap :=
  Nat.le_of_not_lt (by rwa [Nat.mod_eq_of_lt hCap64, Nat.mod_eq_of_lt hnc64] at hnlt)
private theorem cap_sub_pos_of_lt_wp {i n cap : Nat} (hi : i < n) (hCap : n + 2 ≤ cap) :
    0 < cap - i :=
  Nat.sub_pos_of_lt
    (Nat.lt_of_lt_of_le (Nat.lt_trans hi (Nat.lt_add_of_pos_right (by decide))) hCap)
private theorem cap_sub_n_pos_wp {n cap : Nat} (hCap : n + 2 ≤ cap) : 0 < cap - n :=
  Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hCap)
private theorem cap_sub_n1_pos_wp {n cap : Nat} (hCap : n + 2 ≤ cap) : 0 < cap - n - 1 := by
  rw [Nat.sub_sub]; exact Nat.sub_pos_of_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self (n + 1)) hCap)
private theorem nat_eq0_of_le1_ne1 {s : Nat} (hs64 : s < 2 ^ 64) (hle : s ≤ 1)
    (hne : BitVec.ofNat 64 s ≠ 1#64) : s = 0 := by
  match s, hle with
  | 0, _ => rfl
  | 1, _ => exact False.elim (hne (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_mp hs64])))

/-! ## 0. `brep_minkp_produce_dilate_box_bsp_wp` (`7`) -/

private theorem minkp_slots_split_box (dstPtr : BitVec 64) {cap : Nat} (hCap : 8 ≤ cap) :
    MinkpNodeSlots dstPtr cap =
      (MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 0)) 2 ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 2)) 2 ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 4)) 2 ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 6)) (cap - 6)) := by
  have h6 : 6 ≤ cap := Nat.le_trans (by decide) hCap
  obtain ⟨rem, rfl⟩ : ∃ rem, cap = rem + 6 := ⟨cap - 6, (Nat.sub_add_cancel h6).symm⟩
  simp only [Nat.add_sub_cancel, Nat.mul_zero, BitVec.add_zero]
  have h2 : ∀ (p : BitVec 64) (k : Nat),
      MinkpNodeSlots p (k + 2) =
        (MinkpNodeSlots p 2 ⋆ MinkpNodeSlots (p + BitVec.ofNat 64 (64 * 2)) k) := by
    intro p k; funext mm; simp only [MinkpNodeSlots]
    have hp : p + 64#64 + 64#64 = p + BitVec.ofNat 64 (64 * 2) := by rw [BitVec.add_assoc]; congr 1
    rw [hp]; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  rw [h2 dstPtr (rem + 4), h2 _ (rem + 2), h2 _ rem]
  have hp4 : dstPtr + BitVec.ofNat 64 (64 * 2) + BitVec.ofNat 64 (64 * 2) =
      dstPtr + BitVec.ofNat 64 (64 * 4) := by rw [BitVec.add_assoc]; congr 1
  have hp6 : dstPtr + BitVec.ofNat 64 (64 * 4) + BitVec.ofNat 64 (64 * 2) =
      dstPtr + BitVec.ofNat 64 (64 * 6) := by rw [BitVec.add_assoc]; congr 1
  rw [hp4, hp6]; funext mm; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem minkp_arr_join_box (dstPtr : BitVec 64) (db : MinkBoxModel) :
    MinkpNodeArrayAt dstPtr
      [ minkpInternalNode ⟨-1, 0, 0, db.x0⟩ 1 7, minkpInternalNode ⟨1, 0, 0, -db.x1⟩ 2 7
      , minkpInternalNode ⟨0, -1, 0, db.y0⟩ 3 7, minkpInternalNode ⟨0, 1, 0, -db.y1⟩ 4 7
      , minkpInternalNode ⟨0, 0, -1, db.z0⟩ 5 7, minkpInternalNode ⟨0, 0, 1, -db.z1⟩ 6 7 ] =
    (MinkpNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * 0))
       [minkpInternalNode ⟨-1, 0, 0, db.x0⟩ 1 7, minkpInternalNode ⟨1, 0, 0, -db.x1⟩ 2 7] ⋆
     MinkpNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * 2))
       [minkpInternalNode ⟨0, -1, 0, db.y0⟩ 3 7, minkpInternalNode ⟨0, 1, 0, -db.y1⟩ 4 7] ⋆
     MinkpNodeArrayAt (dstPtr + BitVec.ofNat 64 (64 * 4))
       [minkpInternalNode ⟨0, 0, -1, db.z0⟩ 5 7, minkpInternalNode ⟨0, 0, 1, -db.z1⟩ 6 7]) := by
  let a := [minkpInternalNode ⟨-1, 0, 0, db.x0⟩ 1 7, minkpInternalNode ⟨1, 0, 0, -db.x1⟩ 2 7]
  let b := [minkpInternalNode ⟨0, -1, 0, db.y0⟩ 3 7, minkpInternalNode ⟨0, 1, 0, -db.y1⟩ 4 7]
  let c := [minkpInternalNode ⟨0, 0, -1, db.z0⟩ 5 7, minkpInternalNode ⟨0, 0, 1, -db.z1⟩ 6 7]
  change MinkpNodeArrayAt dstPtr (a ++ (b ++ c)) = _
  rw [minkpNodeArrayAt_append, minkpNodeArrayAt_append]
  have hp4 : dstPtr + BitVec.ofNat 64 (64 * a.length) + BitVec.ofNat 64 (64 * b.length) =
      dstPtr + BitVec.ofNat 64 (64 * 4) := by
    simp only [a, b, List.length_cons, List.length_nil]; rw [BitVec.add_assoc]; congr 1
  rw [hp4]; simp only [a, List.length_cons, List.length_nil, Nat.mul_zero, BitVec.add_zero]
  funext mm; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem brep_minkp_produce_dilate_box_bsp_wp (Γ : Env)
    (hAxis : Γ.Has "brep_minkp_check_axis_dilate" brepMinkpCheckAxisDilateSpec)
    (hSlab : Γ.Has "brep_minkp_write_axis_slab" brepMinkpWriteAxisSlabSpec) :
    ∀ xs m Q X, brepMinkpProduceDilateBoxBspSpec xs m Q X →
      Func.wp Γ brep_minkp_produce_dilate_box_bsp.body xs m Q X := by
  dsimp only [brep_minkp_produce_dilate_box_bsp]
  rintro ⟨boxPtr, rBv, outPtr, ⟨⟩⟩ m Q X ⟨box, dstPtr, cap, count0, pad, R, hCap57, hm0, hRro, hQ⟩
  have hBoxRo := minkpBoxRoAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  rcases hBoxRo with ⟨hx0R, hx1R, hy0R, hy1R, hz0R, hz1R, lx0, lx1, ly0, ly1, lz0, lz1⟩
  let P := box.DilateOk rBv.toInt ∧ 8 ≤ cap
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN =>
    hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_mp hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m := fun hN =>
    hQ 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_mp hN) (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkpBufAt outPtr dstPtr cap 8 pad ⋆
      MinkpNodeArrayAt dstPtr (minkpBuildHspaceNodes (box.dilated rBv.toInt).planes) ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 8)) (cap - 8) ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_produce_dilate_box_bsp_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun ⟨h, _⟩ => bv64_slt_lo_fail_wp 1 (by assumption) h.2.1.1
  · ftactic => exact hFail6 fun ⟨h, _⟩ => bv64_slt_hi_fail_wp 262144 (by assumption) h.2.1.2
  ftactic =>
  have hrOk : minkpValidRadius rBv.toInt :=
    bv64_validRadius_of_slt_false_wp rBv (by assumption) (by assumption)
  let db := box.dilated rBv.toInt
  have hdx0Eq : BitVec.ofInt 64 box.x0 - rBv = BitVec.ofInt 64 db.x0 := by
    rw [← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_sub_mp]; rfl
  have hdx1Eq : BitVec.ofInt 64 box.x1 + rBv = BitVec.ofInt 64 db.x1 := by
    rw [← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_add_mp]; rfl
  have hdy0Eq : BitVec.ofInt 64 box.y0 - rBv = BitVec.ofInt 64 db.y0 := by
    rw [← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_sub_mp]; rfl
  have hdy1Eq : BitVec.ofInt 64 box.y1 + rBv = BitVec.ofInt 64 db.y1 := by
    rw [← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_add_mp]; rfl
  have hdz0Eq : BitVec.ofInt 64 box.z0 - rBv = BitVec.ofInt 64 db.z0 := by
    rw [← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_sub_mp]; rfl
  have hdz1Eq : BitVec.ofInt 64 box.z1 + rBv = BitVec.ofInt 64 db.z1 := by
    rw [← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_add_mp]; rfl
  sym =>
  ftactic => apply wp_load64_mp lx0
  fsteps_nogrp; ftactic => apply wp_load64_mp lx1
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, brepMinkpCheckAxisDilateSpec]
  refine ⟨hrOk, fun rcX _ hIffX => ?_⟩
  rw [bv64_ofInt_toInt_mp hx0R, bv64_ofInt_toInt_mp hx1R] at hIffX
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun ⟨hb, _⟩ => (by assumption : rcX ≠ 1#64) (hIffX.mpr
        ⟨hb.1.1, hb.1.2.1, hb.1.2.2.1, hb.1.2.2.2.1, hb.1.2.2.2.2.2.2.2.2.2.2.2.2.1,
         hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1⟩)
  ftactic =>
  have hxOk := hIffX.mp (by assumption)
  sym =>
  ftactic => apply wp_load64_mp ly0
  fsteps_nogrp; ftactic => apply wp_load64_mp ly1
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, brepMinkpCheckAxisDilateSpec]
  refine ⟨hrOk, fun rcY _ hIffY => ?_⟩
  rw [bv64_ofInt_toInt_mp hy0R, bv64_ofInt_toInt_mp hy1R] at hIffY
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun ⟨hb, _⟩ => (by assumption : rcY ≠ 1#64) (hIffY.mpr
        ⟨hb.1.2.2.2.2.1, hb.1.2.2.2.2.2.1, hb.1.2.2.2.2.2.2.1, hb.1.2.2.2.2.2.2.2.1,
         hb.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
         hb.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.1⟩)
  ftactic =>
  have hyOk := hIffY.mp (by assumption)
  sym =>
  ftactic => apply wp_load64_mp lz0
  fsteps_nogrp; ftactic => apply wp_load64_mp lz1
  fsteps_nogrp; ftactic =>
  apply wp_call_of_spec; apply hAxis; dsimp only [vals, Arg.val, brepMinkpCheckAxisDilateSpec]
  refine ⟨hrOk, fun rcZ _ hIffZ => ?_⟩
  rw [bv64_ofInt_toInt_mp hz0R, bv64_ofInt_toInt_mp hz1R] at hIffZ
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun ⟨hb, _⟩ => (by assumption : rcZ ≠ 1#64) (hIffZ.mpr
        ⟨hb.1.2.2.2.2.2.2.2.2.1, hb.1.2.2.2.2.2.2.2.2.2.1, hb.1.2.2.2.2.2.2.2.2.2.2.1,
         hb.1.2.2.2.2.2.2.2.2.2.2.2.1, hb.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
         hb.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.1,
         hb.2.2.2.2.2.2.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩)
  ftactic =>
  have hzOk := hIffZ.mp (by assumption)
  have hBoxWf : box.Wf := ⟨hxOk.1, hxOk.2.1, hxOk.2.2.1, hxOk.2.2.2.1,
    hyOk.1, hyOk.2.1, hyOk.2.2.1, hyOk.2.2.2.1, hzOk.1, hzOk.2.1, hzOk.2.2.1, hzOk.2.2.2.1,
    hxOk.2.2.2.2.1, hyOk.2.2.2.2.1, hzOk.2.2.2.2.1⟩
  have hDbB := minkpBoxDilate_in_i64 hBoxWf hrOk
  have hdx0R : minkpInI64Range db.x0 := hDbB.1
  have hdx1R : minkpInI64Range db.x1 := hDbB.2.1
  have hdy0R : minkpInI64Range db.y0 := hDbB.2.2.1
  have hdy1R : minkpInI64Range db.y1 := hDbB.2.2.2.1
  have hdz0R : minkpInI64Range db.z0 := hDbB.2.2.2.2.1
  have hdz1R : minkpInI64Range db.z1 := hDbB.2.2.2.2.2.1
  have hDilOk : box.DilateOk rBv.toInt :=
    ⟨hBoxWf, hrOk, ⟨hxOk.2.2.2.2.2.1, hxOk.2.2.2.2.2.2.1, hxOk.2.2.2.2.2.2.2.1,
      hxOk.2.2.2.2.2.2.2.2, hyOk.2.2.2.2.2.1, hyOk.2.2.2.2.2.2.1, hyOk.2.2.2.2.2.2.2.1,
      hyOk.2.2.2.2.2.2.2.2, hzOk.2.2.2.2.2.1, hzOk.2.2.2.2.2.2.1, hzOk.2.2.2.2.2.2.2.1,
      hzOk.2.2.2.2.2.2.2.2, hDbB.2.2.2.2.2.2.1, hDbB.2.2.2.2.2.2.2.1, hDbB.2.2.2.2.2.2.2.2⟩⟩
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  sym =>
  ftactic => apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic =>
      exact hFail5 fun ⟨_, hc⟩ =>
        Nat.not_lt.mpr hc (Nat.mod_eq_of_lt hCap64 ▸ (by assumption : cap % 2 ^ 64 < _))
  ftactic =>
  have hCapOk : 8 ≤ cap :=
    Nat.le_of_not_lt (Nat.mod_eq_of_lt hCap64 ▸ (by assumption : ¬ cap % 2 ^ 64 < _))
  rw [minkp_slots_split_box dstPtr hCapOk] at hm0
  rw [hdx0Eq, hdx1Eq]
  apply wp_call_of_spec; apply hSlab; dsimp only [vals, Arg.val, brepMinkpWriteAxisSlabSpec]
  refine ⟨_, by decide, by decide,
    by rw [bv64_ofInt_toInt_mp hdx0R]; exact hxOk.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdx0R]; exact hxOk.2.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdx1R]; exact hxOk.2.2.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdx1R]; exact hxOk.2.2.2.2.2.2.2.2,
    by fperm hm0, fun m1 hm1 => ?_⟩
  simp only [bv64_ofInt_toInt_mp hdx0R, bv64_ofInt_toInt_mp hdx1R,
    show BitVec.toNat (0 : BitVec 64) = 0 from rfl, beq_self_eq_true, Nat.reduceBEq,
    Bool.false_eq_true, ↓reduceIte, Nat.zero_add, Int.neg_zero] at hm1
  sym =>
  fsteps_nogrp; ftactic =>
  rw [hdy0Eq, hdy1Eq]
  apply wp_call_of_spec; apply hSlab; dsimp only [vals, Arg.val, brepMinkpWriteAxisSlabSpec]
  refine ⟨_, by decide, by decide,
    by rw [bv64_ofInt_toInt_mp hdy0R]; exact hyOk.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdy0R]; exact hyOk.2.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdy1R]; exact hyOk.2.2.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdy1R]; exact hyOk.2.2.2.2.2.2.2.2,
    by fperm hm1, fun m2 hm2 => ?_⟩
  simp only [bv64_ofInt_toInt_mp hdy0R, bv64_ofInt_toInt_mp hdy1R,
    show BitVec.toNat (2 : BitVec 64) = 2 from rfl, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
    beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Int.neg_zero] at hm2
  sym =>
  fsteps_nogrp; ftactic =>
  rw [hdz0Eq, hdz1Eq]
  apply wp_call_of_spec; apply hSlab; dsimp only [vals, Arg.val, brepMinkpWriteAxisSlabSpec]
  refine ⟨_, by decide, by decide,
    by rw [bv64_ofInt_toInt_mp hdz0R]; exact hzOk.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdz0R]; exact hzOk.2.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdz1R]; exact hzOk.2.2.2.2.2.2.2.1,
    by rw [bv64_ofInt_toInt_mp hdz1R]; exact hzOk.2.2.2.2.2.2.2.2,
    by fperm hm2, fun m3 hm3 => ?_⟩
  simp only [bv64_ofInt_toInt_mp hdz0R, bv64_ofInt_toInt_mp hdz1R,
    show BitVec.toNat (4 : BitVec 64) = 4 from rfl, show BitVec.toNat (2 : BitVec 64) = 2 from rfl,
    beq_self_eq_true, Nat.reduceBEq, Bool.false_eq_true, ↓reduceIte, Int.neg_zero] at hm3
  let xs6 : List Bsp3DNodeModel :=
    [ minkpInternalNode ⟨-1, 0, 0, db.x0⟩ 1 7, minkpInternalNode ⟨1, 0, 0, -db.x1⟩ 2 7
    , minkpInternalNode ⟨0, -1, 0, db.y0⟩ 3 7, minkpInternalNode ⟨0, 1, 0, -db.y1⟩ 4 7
    , minkpInternalNode ⟨0, 0, -1, db.z0⟩ 5 7, minkpInternalNode ⟨0, 0, 1, -db.z1⟩ 6 7 ]
  have hJoin6 : (MinkpNodeArrayAt dstPtr xs6 ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * 6)) (cap - 6) ⋆
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ R)) m3 := by
    rw [minkp_arr_join_box]; fperm hm3
  have hS6 := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := xs6) (rem := cap - 6)
    (cap_sub_n_pos_wp (n := 6) hCapOk) hJoin6
  simp only [xs6, List.length_cons, List.length_nil] at hS6
  obtain ⟨g0, g1, g2, g3, g4, g5, g6, g7, hm7⟩ := hS6
  have hS7 := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := xs6 ++ [minkpLeafIn])
    (rem := cap - 6 - 1) (cap_sub_n1_pos_wp (n := 6) hCapOk) (by simp [xs6] at hm7 ⊢; fperm hm7)
  simp only [xs6, List.length_append, List.length_cons, List.length_nil] at hS7
  obtain ⟨k0, k1, k2, k3, k4, k5, k6, k7, hm8⟩ := hS7
  obtain ⟨okCnt, hmFin⟩ := minkpBufAt_store_count_rhs 8 (by decide) hm8
  sym =>
  fsteps_nogrp; ftactic => apply wp_store64_mp g0
  fsteps_nogrp; ftactic => apply wp_store64_mp g1
  fsteps_nogrp; ftactic => apply wp_store64_mp g2
  fsteps_nogrp; ftactic => apply wp_store64_mp g3
  fsteps_nogrp; ftactic => apply wp_store64_mp g4
  fsteps_nogrp; ftactic => apply wp_store64_mp g5
  fsteps_nogrp; ftactic => apply wp_store64_mp g6
  fsteps_nogrp; ftactic => apply wp_store64_mp g7
  fsteps_nogrp; ftactic => apply wp_store64_mp k0
  fsteps_nogrp; ftactic => apply wp_store64_mp k1
  fsteps_nogrp; ftactic => apply wp_store64_mp k2
  fsteps_nogrp; ftactic => apply wp_store64_mp k3
  fsteps_nogrp; ftactic => apply wp_store64_mp k4
  fsteps_nogrp; ftactic => apply wp_store64_mp k5
  fsteps_nogrp; ftactic => apply wp_store64_mp k6
  fsteps_nogrp; ftactic => apply wp_store64_mp k7
  fsteps_nogrp; ftactic => apply wp_store64_mp okCnt
  fsteps_nogrp; ftactic =>
  apply hOkRet _ ⟨hDilOk, hCapOk⟩
  have hOutEq : (xs6 ++ [minkpLeafIn]) ++ [minkpLeafOut] = minkpBuildHspaceNodes db.planes := rfl
  rw [hOutEq, Nat.sub_sub, Nat.sub_sub] at hmFin; fperm hmFin

/-! ## 1. `brep_minkp_produce_dilate_conv_bsp_wp` (`8`) -/

private theorem minkp_dilate_internals_take_succ (planes : List Plane3D) (r : Int)
    (mk : Nat) {i : Nat} (hi : i < planes.length) :
    let dilated := minkpMaskedPlanes planes r mk 1 0
    let internals := (List.range dilated.length).map fun k =>
      minkpInternalNode (dilated.getD k default) (k + 1) (dilated.length + 1)
    internals.take (i + 1) =
      internals.take i ++
        [minkpInternalNode (minkpOffsetPlane (planes[i]'hi) r mk 1)
          (i + 1) (planes.length + 1)] := by
  dsimp only
  have hDL : (minkpMaskedPlanes planes r mk 1 0).length = planes.length := by
    unfold minkpMaskedPlanes; simp
  have hOpen0 : minkpIsOpenFace 0 i = false := by
    unfold minkpIsOpenFace; simp [Nat.zero_testBit]
  rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_range, hDL]; exact hi)]
  simp [minkpMaskedPlanes, minkpMaskedPlane, hOpen0, List.getD_eq_getElem?_getD, hi]

public theorem brep_minkp_produce_dilate_conv_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hChk : Γ.Has "brep_minkp_check_offset_planes" brepMinkpCheckOffsetPlanesSpec) :
    ∀ xs m Q X, brepMinkpProduceDilateConvBspSpec xs m Q X →
      Func.wp Γ brep_minkp_produce_dilate_conv_bsp.body xs m Q X := by
  dsimp only [brep_minkp_produce_dilate_conv_bsp]
  rintro ⟨planesPtr, nBv, rBv, mkBv, outPtr, ⟨⟩⟩ m Q X ⟨planes, dstPtr, cap, count0, pad, R,
    rfl, hCap57, hm0, hRro, hQ⟩
  have hArr0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  have hLenLt64 := roArr_len_lt64_wp hArr0
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  let dilated := minkpMaskedPlanes planes rBv.toInt mkBv.toNat 1 0
  let P := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 1 0 ∧ planes.length + 2 ≤ cap
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m :=
    fun hN => hQ 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkpBufAt outPtr dstPtr cap (planes.length + 2) pad ⋆
      MinkpNodeArrayAt dstPtr (minkpBuildHspaceNodes dilated) ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + 2)))
        (cap - (planes.length + 2)) ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_produce_dilate_conv_bsp_body]
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, brepMinkpCheckOffsetPlanesSpec]
  refine ⟨planes, rfl, hArr0, fun rcChk _ hIffChk => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun ⟨h, _⟩ => (by assumption : rcChk ≠ 1#64) (hIffChk.mpr h)
  ftactic =>
  have hOk : minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 1 0 := hIffChk.mp (by assumption)
  have hLenMax := hOk.2.1; have hMkLe := hOk.2.2.2.1
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hN1Lt64 : planes.length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hLenMax 1) (by decide)
  have hN2Lt64 : planes.length + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hLenMax 2) (by decide)
  have hOutLeafToN : (BitVec.ofNat 64 planes.length + (1 : BitVec 64)).toNat =
      planes.length + 1 := bv64_add_toNat_of_lt hN1Lt64
  have hCpEq : BitVec.ofNat 64 planes.length + (1 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 1) := bv64_add_eq_of_lt hN1Lt64
  have hTotEq : BitVec.ofNat 64 planes.length + (2 : BitVec 64) =
      BitVec.ofNat 64 (planes.length + 2) := bv64_add_eq_of_lt hN2Lt64
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => exact hFail5 fun ⟨_, hc⟩ => cap_ult_fail_wp hCap64 hN2Lt64 (by assumption) hc
  ftactic =>
  have hCapOk : planes.length + 2 ≤ cap := cap_ult_ok_wp hCap64 hN2Lt64 (by assumption)
  have hDLen : dilated.length = planes.length := by
    dsimp only [dilated]; unfold minkpMaskedPlanes; simp
  let internals := (List.range dilated.length).map fun idx =>
    minkpInternalNode (dilated.getD idx default) (idx + 1) (dilated.length + 1)
  have hIntLen : internals.length = planes.length := by simp [internals, hDLen]
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ planes.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat) ⋆ R) ml)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, MinkpNodeArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i ml2 ih2 hiLe2 hInv2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hi1Lt64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hiLt) hN1Lt64
      have hi1Nat := bv64_add1_toNat_mp hi1Lt64
      have hArrCur := minkpPlaneRoArrayAt_frame
        (fperm% hInv2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) ml2) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrCur i hiLt
      let curPl := planes[i.toNat]'hiLt
      have hCurBnd := (hOk.2.2.2.2.2 i.toNat hiLt).1
      have hOpen0 : minkpIsOpenFace 0 i.toNat = false := by
        unfold minkpIsOpenFace; simp [Nat.zero_testBit]
      let effPl := minkpOffsetPlane curPl rBv.toInt mkBv.toNat 1
      have hEffBnd : effPl.Bounded := by
        have hM := (hOk.2.2.2.2.2 i.toNat hiLt).2; unfold minkpMaskedPlane at hM
        simpa [hOpen0] using hM
      have hEffDR := planeD_inRange_wp hEffBnd
      let nd := minkpInternalNode effPl (i.toNat + 1) (planes.length + 1)
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup _ => ?_⟩
      have hEqH := hOkSup ⟨hCurBnd, hMkLe⟩
      rcases hPlRo with ⟨haR, hbR, hcR, _, la, lb, lc, ld⟩
      have hTakeLen : (internals.take i.toNat).length = i.toNat :=
        List.length_take_of_le (hIntLen.symm ▸ Nat.le_of_lt hiLt)
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := internals.take i.toNat)
        (rem := cap - i.toNat) (cap_sub_pos_of_lt_wp hiLt hCapOk) nd haR hbR hcR hEffDR
        (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide) hi1Lt64 hN1Lt64
        (by rw [hTakeLen]; fperm hInv2)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hDEq : BitVec.ofInt 64 curPl.d - rBv * hBv = BitVec.ofInt 64 effPl.d := by
        rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_sub_mp]
        dsimp only [effPl]; unfold minkpOffsetPlane; simp
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp hi1Lt64])
      sym =>
      fsteps_nogrp; ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic => apply wp_store64_mp ok0
      fsteps_nogrp; ftactic => apply wp_store64_mp ok1
      fsteps_nogrp; ftactic => apply wp_store64_mp ok2
      fsteps_nogrp; ftactic => rw [hDEq]; apply wp_store64_mp ok3
      fsteps_nogrp; ftactic => apply wp_store64_mp ok4
      fsteps_nogrp; ftactic => apply wp_store64_mp ok5
      fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
      fsteps_nogrp; ftactic => rw [hCpEq]; apply wp_store64_mp ok7
      fsteps_nogrp
      · ftactic => exact loop_measure_dec_wp hiLt hLenLt64
      ftactic =>
      rw [hi1Nat]
      refine ⟨Nat.succ_le_of_lt hiLt, ?_⟩
      rw [minkp_dilate_internals_take_succ planes rBv.toInt mkBv.toNat hiLt, ← Nat.sub_sub]
      rw [show BitVec.ofNat 64 nd.childPos = BitVec.ofNat 64 (planes.length + 1) from rfl] at hNext
      fperm hNext
  ftactic =>
  have hiEnd := loop_exit_eq_wp hiLe2 hLen64 (by assumption)
  rw [hiEnd, show internals.take planes.length = internals by rw [← hIntLen, List.take_length]]
    at hInv2
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := internals)
    (rem := cap - planes.length) (cap_sub_n_pos_wp hCapOk) (by rw [hIntLen]; fperm hInv2)
  rw [hIntLen] at hStepIn
  have hPtrN : dstPtr + BitVec.ofNat 64 planes.length * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * planes.length) := by rw [bv64_mul64_mp, hLen64]
  rw [← hPtrN] at hStepIn
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmIn⟩ := hStepIn
  have hInLen : (internals ++ [minkpLeafIn]).length = planes.length + 1 := by simp [hIntLen]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := internals ++ [minkpLeafIn])
    (rem := cap - planes.length - 1) (cap_sub_n1_pos_wp hCapOk) (by rw [hInLen]; fperm hmIn)
  rw [hInLen] at hStepOut
  have hPtrN1 : dstPtr + (BitVec.ofNat 64 planes.length + (1 : BitVec 64)) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (planes.length + 1)) := by rw [bv64_mul64_mp, hOutLeafToN]
  rw [← hPtrN1] at hStepOut
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOut⟩ := hStepOut
  obtain ⟨okCnt, hmFin⟩ :=
    minkpBufAt_store_count_rhs (planes.length + 2) (Nat.lt_of_le_of_lt hCapOk hCap64) hmOut
  sym =>
  ftactic => apply wp_store64_mp ok0
  fsteps_nogrp; ftactic => apply wp_store64_mp ok1
  fsteps_nogrp; ftactic => apply wp_store64_mp ok2
  fsteps_nogrp; ftactic => apply wp_store64_mp ok3
  fsteps_nogrp; ftactic => apply wp_store64_mp ok4
  fsteps_nogrp; ftactic => apply wp_store64_mp ok5
  fsteps_nogrp; ftactic => apply wp_store64_mp ok6
  fsteps_nogrp; ftactic => apply wp_store64_mp ok7
  fsteps_nogrp; ftactic => apply wp_store64_mp p0
  fsteps_nogrp; ftactic => apply wp_store64_mp p1
  fsteps_nogrp; ftactic => apply wp_store64_mp p2
  fsteps_nogrp; ftactic => apply wp_store64_mp p3
  fsteps_nogrp; ftactic => apply wp_store64_mp p4
  fsteps_nogrp; ftactic => apply wp_store64_mp p5
  fsteps_nogrp; ftactic => apply wp_store64_mp p6
  fsteps_nogrp; ftactic => apply wp_store64_mp p7
  fsteps_nogrp; ftactic => rw [hTotEq]; apply wp_store64_mp okCnt
  fsteps_nogrp; ftactic =>
  apply hOkRet _ ⟨hOk, hCapOk⟩
  have hBuildEq : (internals ++ [minkpLeafIn]) ++ [minkpLeafOut] =
      minkpBuildHspaceNodes dilated := by simp [internals, minkpBuildHspaceNodes]
  rw [hBuildEq, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc] at hmFin
  fperm hmFin

/-! ## 2. `brep_minkp_store_checked_plane_wp` (`8b`) & `brep_minkp_make_edge_chamfer_plane_wp`
  (`9`) -/

public theorem brep_minkp_store_checked_plane_wp (Γ : Env) :
    ∀ xs m Q X, brepMinkpStoreCheckedPlaneSpec xs m Q X →
      Func.wp Γ brep_minkp_store_checked_plane.body xs m Q X := by
  dsimp only [brep_minkp_store_checked_plane]
  rintro ⟨aBv, bBv, cBv, dBv, outPtr, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  let pl : Plane3D := ⟨aBv.toInt, bBv.toInt, cBv.toInt, dBv.toInt⟩
  have hFail6 : ¬ pl.Bounded → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr rfl) (fail6_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', pl.Bounded → (MinkPlaneAt outPtr pl ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_store_checked_plane_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        apply hFail6
        have hEq : aBv.toNat = (BitVec.ofInt 64 pl.a).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp aBv) (by rw [← hEq]; assumption)
        exact fun hp => h ⟨hp.1, hp.2.1⟩
    · ftactic =>
        apply hFail6
        have hEq : bBv.toNat = (BitVec.ofInt 64 pl.b).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp bBv) (by rw [← hEq]; assumption)
        exact fun hp => h ⟨hp.2.2.1, hp.2.2.2.1⟩
    · ftactic =>
        apply hFail6
        have hEq : cBv.toNat = (BitVec.ofInt 64 pl.c).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_coord_fail_mp (bv64_toInt_inRange_mp cBv) (by rw [← hEq]; assumption)
        exact fun hp => h ⟨hp.2.2.2.2.1, hp.2.2.2.2.2.1⟩
    · ftactic =>
        apply hFail6
        have h := minkp_not_nonzero_of_or_eq (pl := pl) (bv64_toInt_inRange_mp aBv)
          (bv64_toInt_inRange_mp bBv) (bv64_toInt_inRange_mp cBv)
          (by
            dsimp only [pl]
            rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt]; assumption)
        exact fun hp => h hp.2.2.2.2.2.2.2.2
    · ftactic =>
        apply hFail6
        have hEq : dBv.toNat = (BitVec.ofInt 64 pl.d).toNat := by rw [BitVec.ofInt_toInt]
        have h := bv64_planeD_fail_mp (bv64_toInt_inRange_mp dBv) (by rw [← hEq]; assumption)
        exact fun hp => h ⟨hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1⟩
    · ftactic =>
        rename_i hga hgb hgc hgnz
        have haEq : aBv.toNat = (BitVec.ofInt 64 pl.a).toNat := by rw [BitVec.ofInt_toInt]
        have hbEq : bBv.toNat = (BitVec.ofInt 64 pl.b).toNat := by rw [BitVec.ofInt_toInt]
        have hcEq : cBv.toNat = (BitVec.ofInt 64 pl.c).toNat := by rw [BitVec.ofInt_toInt]
        have hdEq : dBv.toNat = (BitVec.ofInt 64 pl.d).toNat := by rw [BitVec.ofInt_toInt]
        rw [haEq] at hga; rw [hbEq] at hgb; rw [hcEq] at hgc
        have haB := bv64_coord_ok_mp (bv64_toInt_inRange_mp aBv) hga
        have hbB := bv64_coord_ok_mp (bv64_toInt_inRange_mp bBv) hgb
        have hcB := bv64_coord_ok_mp (bv64_toInt_inRange_mp cBv) hgc
        have hdB := bv64_planeD_ok_mp (bv64_toInt_inRange_mp dBv) (by rw [← hdEq]; assumption)
        have hNz := minkp_nonzero_of_or_ne (pl := pl)
          (by
            dsimp only [pl]
            rw [BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt]; exact hgnz)
        have hPlBnd : pl.Bounded := ⟨haB.1, haB.2, hbB.1, hbB.2, hcB.1, hcB.2, hdB.1, hdB.2, hNz⟩
        obtain ⟨ok0, ok1, ok2, ok3, hm4⟩ := minkpPlaneSlot_store pl
          (bv64_toInt_inRange_mp aBv) (bv64_toInt_inRange_mp bBv)
          (bv64_toInt_inRange_mp cBv) (bv64_toInt_inRange_mp dBv) hm0
        dsimp only [pl] at ok1 ok2 ok3 hm4
        simp only [BitVec.ofInt_toInt] at ok1 ok2 ok3 hm4
        sym =>
          ftactic => apply wp_store64_mp ok0
          fsteps_nogrp; ftactic => apply wp_store64_mp ok1
          fsteps_nogrp; ftactic => apply wp_store64_mp ok2
          fsteps_nogrp; ftactic => apply wp_store64_mp ok3
          fsteps_nogrp; ftactic => exact hOkRet _ hPlBnd hm4

public theorem brep_minkp_make_edge_chamfer_plane_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hStore : Γ.Has "brep_minkp_store_checked_plane" brepMinkpStoreCheckedPlaneSpec) :
    ∀ xs m Q X, brepMinkpMakeEdgeChamferPlaneSpec xs m Q X →
      Func.wp Γ brep_minkp_make_edge_chamfer_plane.body xs m Q X := by
  dsimp only [brep_minkp_make_edge_chamfer_plane]
  rintro ⟨p1Ptr, p2Ptr, s1Bv, s2Bv, sbBv, outPtr, ⟨⟩⟩ m Q X ⟨p1, p2, R, hm0, hRro, hQ⟩
  have hP1Ro := minkpPlaneRoAt_frame hm0 (fun mR h => (hRro mR h).1)
  have hP2Ro := minkpPlaneRoAt_frame hm0 (fun mR h => (hRro mR h).2)
  let ch := minkpEdgeChamferPlane p1 p2 s1Bv.toInt s2Bv.toInt sbBv.toInt
  let P := minkpEdgeChamferOk p1 p2 s1Bv.toInt s2Bv.toInt sbBv.toInt
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr rfl) (fail6_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkPlaneAt outPtr ch ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_make_edge_chamfer_plane_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun hp => bv64_slt_lo_fail_wp 1 (by assumption) hp.2.2.1.1
  · ftactic => exact hFail6 fun hp => bv64_slt_hi_fail_wp 262144 (by assumption) hp.2.2.1.2
  · ftactic => exact hFail6 fun hp => bv64_slt_lo_fail_wp 1 (by assumption) hp.2.2.2.1.1
  · ftactic => exact hFail6 fun hp => bv64_slt_hi_fail_wp 262144 (by assumption) hp.2.2.2.1.2
  · ftactic => exact hFail6 fun hp => bv64_slt_lo_fail_wp 1 (by assumption) hp.2.2.2.2.1.1
  · ftactic =>
      exact hFail6 fun hp => bv64_slt_hi_fail_wp 274877906944 (by assumption) hp.2.2.2.2.1.2
  ftactic =>
  have hs1Ok : minkpValidWeight s1Bv.toInt :=
    bv64_validRadius_of_slt_false_wp s1Bv (by assumption) (by assumption)
  have hs2Ok : minkpValidWeight s2Bv.toInt :=
    bv64_validRadius_of_slt_false_wp s2Bv (by assumption) (by assumption)
  have hsbOk : minkpValidSetback sbBv.toInt :=
    bv64_validSetback_of_slt_false_wp sbBv (by assumption) (by assumption)
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨p1, hP1Ro, fun h1Bv h1Ok h1Fail => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) h1Ok h.1
  ftactic =>
  have hP1Bnd : p1.Bounded :=
    (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) h1Fail).1
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨p2, hP2Ro, fun h2Bv h2Ok h2Fail => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) h2Ok h.2.1
  ftactic =>
  have hP2Bnd : p2.Bounded :=
    (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) h2Fail).1
  rcases hP1Ro with ⟨_, _, _, _, l1a, l1b, l1c, l1d⟩
  rcases hP2Ro with ⟨_, _, _, _, l2a, l2b, l2c, l2d⟩
  have hChB := minkpEdgeChamfer_in_i64 hP1Bnd hP2Bnd hs1Ok hs2Ok hsbOk
  have hcaR : minkpInI64Range ch.a := hChB.2.2.1
  have hcbR : minkpInI64Range ch.b := hChB.2.2.2.2.2.1
  have hccR : minkpInI64Range ch.c := hChB.2.2.2.2.2.2.2.2.1
  have hcdR : minkpInI64Range ch.d := hChB.2.2.2.2.2.2.2.2.2.2.2.2
  sym =>
  ftactic => apply wp_load64_mp l1a
  fsteps_nogrp; ftactic => apply wp_load64_mp l2a
  fsteps_nogrp; ftactic => apply wp_load64_mp l1b
  fsteps_nogrp; ftactic => apply wp_load64_mp l2b
  fsteps_nogrp; ftactic => apply wp_load64_mp l1c
  fsteps_nogrp; ftactic => apply wp_load64_mp l2c
  fsteps_nogrp; ftactic => apply wp_load64_mp l1d
  fsteps_nogrp; ftactic => apply wp_load64_mp l2d
  fsteps_nogrp; ftactic =>
  have hChA : s1Bv * BitVec.ofInt 64 p1.a + s2Bv * BitVec.ofInt 64 p2.a = BitVec.ofInt 64 ch.a := by
    dsimp only [ch, minkpEdgeChamferPlane]
    rw [← bv64_ofInt_add_mp, ← bv64_ofInt_mul_mp, ← bv64_ofInt_mul_mp,
        BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hChB' : s1Bv * BitVec.ofInt 64 p1.b + s2Bv * BitVec.ofInt 64 p2.b =
      BitVec.ofInt 64 ch.b := by
    dsimp only [ch, minkpEdgeChamferPlane]
    rw [← bv64_ofInt_add_mp, ← bv64_ofInt_mul_mp, ← bv64_ofInt_mul_mp,
        BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hChC : s1Bv * BitVec.ofInt 64 p1.c + s2Bv * BitVec.ofInt 64 p2.c = BitVec.ofInt 64 ch.c := by
    dsimp only [ch, minkpEdgeChamferPlane]
    rw [← bv64_ofInt_add_mp, ← bv64_ofInt_mul_mp, ← bv64_ofInt_mul_mp,
        BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hChD : s1Bv * BitVec.ofInt 64 p1.d + s2Bv * BitVec.ofInt 64 p2.d + sbBv =
      BitVec.ofInt 64 ch.d := by
    dsimp only [ch, minkpEdgeChamferPlane]
    rw [← bv64_ofInt_add_mp, ← bv64_ofInt_add_mp, ← bv64_ofInt_mul_mp, ← bv64_ofInt_mul_mp,
        BitVec.ofInt_toInt, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  rw [hChA, hChB', hChC, hChD]
  apply wp_call_of_spec; apply hStore; dsimp only [vals, Arg.val, brepMinkpStoreCheckedPlaneSpec]
  refine ⟨R, hm0, fun rc m' hRc hIff hOkM hFailM => ?_⟩
  rw [bv64_ofInt_toInt_mp hcaR, bv64_ofInt_toInt_mp hcbR,
      bv64_ofInt_toInt_mp hccR, bv64_ofInt_toInt_mp hcdR] at hIff hOkM
  rcases hRc with rfl | rfl
  · have hBnd : ch.Bounded := hIff.mp rfl
    sym =>
    fsteps_nogrp; ftactic => exact hOkRet m' ⟨hP1Bnd, hP2Bnd, hs1Ok, hs2Ok, hsbOk, hBnd⟩ (hOkM rfl)
  · have hNotB : ¬ ch.Bounded := fun hb => absurd (hIff.mpr hb) (by decide)
    have hEqM : m' = m := hFailM (by decide); subst hEqM
    sym =>
    fsteps_nogrp; ftactic => exact hFail6 (fun hp => hNotB hp.2.2.2.2.2)

/-! ## 3. `brep_minkp_make_corner_chamfer_plane_wp` (`10`) -/

public theorem brep_minkp_make_corner_chamfer_plane_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hStore : Γ.Has "brep_minkp_store_checked_plane" brepMinkpStoreCheckedPlaneSpec) :
    ∀ xs m Q X, brepMinkpMakeCornerChamferPlaneSpec xs m Q X →
      Func.wp Γ brep_minkp_make_corner_chamfer_plane.body xs m Q X := by
  dsimp only [brep_minkp_make_corner_chamfer_plane]
  rintro ⟨p1Ptr, p2Ptr, p3Ptr, sbBv, outPtr, ⟨⟩⟩ m Q X ⟨p1, p2, p3, R, hm0, hRro, hQ⟩
  have hP1Ro := minkpPlaneRoAt_frame hm0 (fun mR h => (hRro mR h).1)
  have hP2Ro := minkpPlaneRoAt_frame hm0 (fun mR h => (hRro mR h).2.1)
  have hP3Ro := minkpPlaneRoAt_frame hm0 (fun mR h => (hRro mR h).2.2)
  let ch := minkpCornerChamferPlane p1 p2 p3 sbBv.toInt
  let P := minkpCornerChamferOk p1 p2 p3 sbBv.toInt
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr rfl) (fail6_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkPlaneAt outPtr ch ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_make_corner_chamfer_plane_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun hp => bv64_slt_lo_fail_wp 1 (by assumption) hp.2.2.2.1.1
  · ftactic => exact hFail6 fun hp => bv64_slt_hi_fail_wp 274877906944 (by assumption) hp.2.2.2.1.2
  ftactic =>
  have hsbOk : minkpValidSetback sbBv.toInt :=
    bv64_validSetback_of_slt_false_wp sbBv (by assumption) (by assumption)
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨p1, hP1Ro, fun h1Bv h1Ok h1Fail => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) h1Ok h.1
  ftactic =>
  have hP1Bnd : p1.Bounded :=
    (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) h1Fail).1
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨p2, hP2Ro, fun h2Bv h2Ok h2Fail => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) h2Ok h.2.1
  ftactic =>
  have hP2Bnd : p2.Bounded :=
    (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) h2Fail).1
  apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
  refine ⟨p3, hP3Ro, fun h3Bv h3Ok h3Fail => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) h3Ok h.2.2.1
  ftactic =>
  have hP3Bnd : p3.Bounded :=
    (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) h3Fail).1
  rcases hP1Ro with ⟨_, _, _, _, l1a, l1b, l1c, l1d⟩
  rcases hP2Ro with ⟨_, _, _, _, l2a, l2b, l2c, l2d⟩
  rcases hP3Ro with ⟨_, _, _, _, l3a, l3b, l3c, l3d⟩
  have hChB := minkpCornerChamfer_in_i64 hP1Bnd hP2Bnd hP3Bnd hsbOk
  have hcaR : minkpInI64Range ch.a := hChB.2.1
  have hcbR : minkpInI64Range ch.b := hChB.2.2.2.1
  have hccR : minkpInI64Range ch.c := hChB.2.2.2.2.2.1
  have hcdR : minkpInI64Range ch.d := hChB.2.2.2.2.2.2.2.2
  sym =>
  ftactic => apply wp_load64_mp l1a
  fsteps_nogrp; ftactic => apply wp_load64_mp l2a
  fsteps_nogrp; ftactic => apply wp_load64_mp l3a
  fsteps_nogrp; ftactic => apply wp_load64_mp l1b
  fsteps_nogrp; ftactic => apply wp_load64_mp l2b
  fsteps_nogrp; ftactic => apply wp_load64_mp l3b
  fsteps_nogrp; ftactic => apply wp_load64_mp l1c
  fsteps_nogrp; ftactic => apply wp_load64_mp l2c
  fsteps_nogrp; ftactic => apply wp_load64_mp l3c
  fsteps_nogrp; ftactic => apply wp_load64_mp l1d
  fsteps_nogrp; ftactic => apply wp_load64_mp l2d
  fsteps_nogrp; ftactic => apply wp_load64_mp l3d
  fsteps_nogrp; ftactic =>
  have hChA : BitVec.ofInt 64 p1.a + BitVec.ofInt 64 p2.a + BitVec.ofInt 64 p3.a =
      BitVec.ofInt 64 ch.a := by rw [bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
  have hChB' : BitVec.ofInt 64 p1.b + BitVec.ofInt 64 p2.b + BitVec.ofInt 64 p3.b =
      BitVec.ofInt 64 ch.b := by rw [bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
  have hChC : BitVec.ofInt 64 p1.c + BitVec.ofInt 64 p2.c + BitVec.ofInt 64 p3.c =
      BitVec.ofInt 64 ch.c := by rw [bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
  have hChD : BitVec.ofInt 64 p1.d + BitVec.ofInt 64 p2.d + BitVec.ofInt 64 p3.d + sbBv =
      BitVec.ofInt 64 ch.d := by
    dsimp only [ch, minkpCornerChamferPlane]
    rw [← bv64_ofInt_add_mp, ← bv64_ofInt_add_mp, ← bv64_ofInt_add_mp, BitVec.ofInt_toInt]
  rw [hChA, hChB', hChC, hChD]
  apply wp_call_of_spec; apply hStore; dsimp only [vals, Arg.val, brepMinkpStoreCheckedPlaneSpec]
  refine ⟨R, hm0, fun rc m' hRc hIff hOkM hFailM => ?_⟩
  rw [bv64_ofInt_toInt_mp hcaR, bv64_ofInt_toInt_mp hcbR,
      bv64_ofInt_toInt_mp hccR, bv64_ofInt_toInt_mp hcdR] at hIff hOkM
  rcases hRc with rfl | rfl
  · have hBnd : ch.Bounded := hIff.mp rfl
    sym =>
    fsteps_nogrp; ftactic => exact hOkRet m' ⟨hP1Bnd, hP2Bnd, hP3Bnd, hsbOk, hBnd⟩ (hOkM rfl)
  · have hNotB : ¬ ch.Bounded := fun hb => absurd (hIff.mpr hb) (by decide)
    have hEqM : m' = m := hFailM (by decide); subst hEqM
    sym =>
    fsteps_nogrp; ftactic => exact hFail6 (fun hp => hNotB hp.2.2.2.2)

/-! ## 4. `brep_minkp_produce_chamfer_bsp_wp` (`11`) -/

private theorem minkp_chamfer_internals_take_base (base ch : List Plane3D) {i : Nat}
    (hi : i < base.length) :
    let all := base ++ ch
    let internals := (List.range all.length).map fun k =>
      minkpInternalNode (all.getD k default) (k + 1) (all.length + 1)
    internals.take (i + 1) =
      internals.take i ++ [minkpInternalNode (base[i]'hi) (i + 1) (base.length + ch.length + 1)] :=
        by
  dsimp only
  have hAL : (base ++ ch).length = base.length + ch.length := List.length_append
  rw [List.take_succ_eq_append_getElem (by
    rw [List.length_map, List.length_range, hAL]
    exact Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
  simp [hAL, List.getD_eq_getElem?_getD, List.getElem?_append_left hi, hi]

private theorem minkp_chamfer_internals_take_ch (base ch : List Plane3D) {j : Nat}
    (hj : j < ch.length) :
    let all := base ++ ch
    let internals := (List.range all.length).map fun k =>
      minkpInternalNode (all.getD k default) (k + 1) (all.length + 1)
    internals.take (base.length + j + 1) =
      internals.take (base.length + j) ++
        [minkpInternalNode (ch[j]'hj) (base.length + j + 1) (base.length + ch.length + 1)] := by
  dsimp only
  have hAL : (base ++ ch).length = base.length + ch.length := List.length_append
  rw [List.take_succ_eq_append_getElem (by
    rw [List.length_map, List.length_range, hAL]
    exact Nat.add_lt_add_left hj base.length)]
  have hApp : (base ++ ch).getD (base.length + j) default = ch[j]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, List.getElem?_eq_getElem hj]; rfl
  simp only [List.getElem_map, List.getElem_range, hApp, hAL]

public theorem brep_minkp_produce_chamfer_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec) :
    ∀ xs m Q X, brepMinkpProduceChamferBspSpec xs m Q X →
      Func.wp Γ brep_minkp_produce_chamfer_bsp.body xs m Q X := by
  dsimp only [brep_minkp_produce_chamfer_bsp]
  rintro ⟨basePtr, nBaseBv, chPtr, nChBv, outPtr, ⟨⟩⟩ m Q X ⟨base, ch, dstPtr, cap, count0, pad, R,
    rfl, rfl, hCap57, hm0, hRro, hQ⟩
  have hArrB0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
    (fun mR h => (hRro mR h).1)
  have hArrC0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
    (fun mR h => (hRro mR h).2)
  have hLenBLt64 := roArr_len_lt64_wp hArrB0
  have hLenCLt64 := roArr_len_lt64_wp hArrC0
  have hLenB64 := bv64_ofNat_toNat_mp hLenBLt64
  have hLenC64 := bv64_ofNat_toNat_mp hLenCLt64
  let nAll := base.length + ch.length
  let P := (0 < base.length ∧ nAll ≤ minkpMaxPlanes ∧
    (∀ (i : Nat) (hi : i < base.length), (base[i]'hi).Bounded) ∧
    (∀ (j : Nat) (hj : j < ch.length), (ch[j]'hj).Bounded)) ∧ nAll + 2 ≤ cap
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m :=
    fun hN => hQ 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkpBufAt outPtr dstPtr cap (nAll + 2) pad ⋆
      MinkpNodeArrayAt dstPtr (minkpBuildHspaceNodes (base ++ ch)) ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (nAll + 2)))
        (cap - (nAll + 2)) ⋆ R) m' → Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_produce_chamfer_bsp_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun ⟨h, _⟩ => ofNat64_eq0_fail_wp hLenB64 (by assumption) h.1
  · ftactic =>
      exact hFail6 fun ⟨h, _⟩ =>
        Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_right _ _) h.2.1) (hLenB64 ▸ by assumption)
  · ftactic =>
      exact hFail6 fun ⟨h, _⟩ =>
        Nat.not_lt.mpr (Nat.le_trans (Nat.le_add_left _ _) h.2.1) (hLenC64 ▸ by assumption)
  · ftactic =>
      have hBM : base.length ≤ minkpMaxPlanes :=
        Nat.le_of_not_lt (hLenB64 ▸ (by assumption : ¬ _ < base.length % _))
      have hCM : ch.length ≤ minkpMaxPlanes :=
        Nat.le_of_not_lt (hLenC64 ▸ (by assumption : ¬ _ < ch.length % _))
      have hAllLt64 : nAll < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hBM hCM) (by decide)
      exact hFail6 fun ⟨h, _⟩ =>
        Nat.not_lt.mpr h.2.1 (Nat.mod_eq_of_lt hAllLt64 ▸ (by assumption : _ < _ % _))
  ftactic =>
  have hBPos : 0 < base.length := ofNat64_pos_of_ne0_wp (by assumption)
  have hBM : base.length ≤ minkpMaxPlanes :=
    Nat.le_of_not_lt (hLenB64 ▸ (by assumption : ¬ _ < base.length % _))
  have hCM : ch.length ≤ minkpMaxPlanes :=
    Nat.le_of_not_lt (hLenC64 ▸ (by assumption : ¬ _ < ch.length % _))
  have hAllLt64 : nAll < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.add_le_add hBM hCM) (by decide)
  have hAllMax : nAll ≤ minkpMaxPlanes :=
    Nat.le_of_not_lt (Nat.mod_eq_of_lt hAllLt64 ▸ (by assumption : ¬ _ < _ % _))
  floop_inv
    (inv := fun (k, ()) ml =>
      ml = m ∧ k.toNat ≤ base.length ∧
      ∀ (i : Nat) (hi : i < k.toNat) (hiL : i < base.length), (base[i]'hiL).Bounded)
    (μ := fun (k, ()) => base.length - k.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hi _ => False.elim (Nat.not_lt_zero _ hi)⟩
  rename_i ih hkLe hPreB
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hkLt : k.toNat < base.length := hLenB64 ▸ by assumption
      have hPlRo := minkpPlaneRoArr_at_bv hArrB0 k hkLt
      let curPl := base[k.toNat]'hkLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail6 fun ⟨h, _⟩ =>
            minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) hOkSup
              (h.2.2.1 k.toNat hkLt)
      · ftactic => exact loop_measure_dec_wp hkLt hLenBLt64
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      exact ⟨rfl, loop_inv_step_wp hkLt hLenBLt64 hPreB hCurBnd⟩
  ftactic =>
  have hkEnd := loop_exit_eq_wp hkLe hLenB64 (by assumption)
  have hBaseBnd : ∀ (i : Nat) (hi : i < base.length), (base[i]'hi).Bounded :=
    fun i hi => hPreB i (hkEnd ▸ hi) hi
  floop_inv
    (inv := fun (mi, ()) ml =>
      ml = m ∧ mi.toNat ≤ ch.length ∧
      ∀ (j : Nat) (hj : j < mi.toNat) (hjL : j < ch.length), (ch[j]'hjL).Bounded)
    (μ := fun (mi, ()) => ch.length - mi.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hj _ => False.elim (Nat.not_lt_zero _ hj)⟩
  rename_i ihC hmLe hPreC
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hmLt : mi.toNat < ch.length := hLenC64 ▸ by assumption
      have hPlRo := minkpPlaneRoArr_at_bv hArrC0 mi hmLt
      let curPl := ch[mi.toNat]'hmLt
      apply wp_call_of_spec; apply hSup; dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
      refine ⟨curPl, hPlRo, fun hBv hOkSup hFailSup => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail6 fun ⟨h, _⟩ =>
            minkp_sup_le0_implies_not_bnd (by decide) (bv64_sle0_mp (by assumption)) hOkSup
              (h.2.2.2 mi.toNat hmLt)
      · ftactic => exact loop_measure_dec_wp hmLt hLenCLt64
      ftactic =>
      have hCurBnd : curPl.Bounded :=
        (minkp_sup_gt0_implies_bnd (bv64_sgt0_mp (by assumption)) hFailSup).1
      exact ⟨rfl, loop_inv_step_wp hmLt hLenCLt64 hPreC hCurBnd⟩
  ftactic =>
  have hmEnd := loop_exit_eq_wp hmLe hLenC64 (by assumption)
  have hChBnd : ∀ (j : Nat) (hj : j < ch.length), (ch[j]'hj).Bounded :=
    fun j hj => hPreC j (hmEnd ▸ hj) hj
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have hAllEq : BitVec.ofNat 64 base.length + BitVec.ofNat 64 ch.length = BitVec.ofNat 64 nAll :=
    bv64_add_eq_of_lt hAllLt64
  have hNAll1Lt64 : nAll + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hAllMax 1) (by decide)
  have hNAll2Lt64 : nAll + 2 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right hAllMax 2) (by decide)
  rw [hAllEq]
  clear hBM hCM hArrB0 hArrC0 hAllEq hkEnd hmEnd hPreB hPreC hkLe hmLe ih ihC
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => exact hFail5 fun ⟨_, hc⟩ => cap_ult_fail_wp hCap64 hNAll2Lt64 (by assumption) hc
  ftactic =>
  have hCapOk : nAll + 2 ≤ cap := cap_ult_ok_wp hCap64 hNAll2Lt64 (by assumption)
  clear lDst lCap
  let all := base ++ ch
  have hALen : all.length = nAll := List.length_append
  let internals := (List.range all.length).map fun idx =>
    minkpInternalNode (all.getD idx default) (idx + 1) (all.length + 1)
  have hIntLen : internals.length = nAll := by simp [internals, hALen]
  have hCpEq : BitVec.ofNat 64 nAll + (1 : BitVec 64) = BitVec.ofNat 64 (nAll + 1) :=
    bv64_add_eq_of_lt hNAll1Lt64
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ base.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat) ⋆ R) ml)
    (μ := fun (i, ()) => base.length - i.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, MinkpNodeArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i mlW1 ihW1 hiLe1 hInvW1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < base.length := hLenB64 ▸ by assumption
      have hiAll : i.toNat < nAll := Nat.lt_of_lt_of_le hiLt (Nat.le_add_right _ _)
      have hi1Lt64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hiAll) hNAll1Lt64
      have hi1Nat := bv64_add1_toNat_mp hi1Lt64
      have hArrBC := minkpPlaneRoArrayAt_frame
        (fperm% hInvW1 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) mlW1)
        (fun mR h => (hRro mR h).1)
      have hPlRo := minkpPlaneRoArr_at_bv hArrBC i hiLt
      rcases hPlRo with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
      let nd := minkpInternalNode (base[i.toNat]'hiLt) (i.toNat + 1) (nAll + 1)
      have hTakeLen : (internals.take i.toNat).length = i.toNat :=
        List.length_take_of_le (hIntLen.symm ▸ Nat.le_of_lt hiAll)
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := internals.take i.toNat)
        (rem := cap - i.toNat) (cap_sub_pos_of_lt_wp hiAll hCapOk) nd haR hbR hcR hdR
        (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide) hi1Lt64 hNAll1Lt64
        (by rw [hTakeLen]; fperm hInvW1)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp hi1Lt64])
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic => apply wp_store64_mp ok0
      fsteps_nogrp; ftactic => apply wp_store64_mp ok1
      fsteps_nogrp; ftactic => apply wp_store64_mp ok2
      fsteps_nogrp; ftactic => apply wp_store64_mp ok3
      fsteps_nogrp; ftactic => apply wp_store64_mp ok4
      fsteps_nogrp; ftactic => apply wp_store64_mp ok5
      fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
      fsteps_nogrp; ftactic => rw [hCpEq]; apply wp_store64_mp ok7
      fsteps_nogrp
      · ftactic => exact loop_measure_dec_wp hiLt hLenBLt64
      ftactic =>
      rw [hi1Nat]
      refine ⟨Nat.succ_le_of_lt hiLt, ?_⟩
      rw [minkp_chamfer_internals_take_base base ch hiLt, ← Nat.sub_sub]
      rw [show BitVec.ofNat 64 nd.childPos = BitVec.ofNat 64 (nAll + 1) from rfl] at hNext
      fperm hNext
  ftactic =>
  have hiEnd1 := loop_exit_eq_wp hiLe1 hLenB64 (by assumption)
  rw [hiEnd1] at hInvW1
  clear hiEnd1 hiLe1 ihW1
  floop_inv
    (inv := fun (j, ()) ml =>
      j.toNat ≤ ch.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (internals.take (base.length + j.toNat)) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (base.length + j.toNat)))
         (cap - (base.length + j.toNat)) ⋆ R) ml)
    (μ := fun (j, ()) => ch.length - j.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]; fperm hInvW1
  rename_i mlW2 ihW2 hjLe2 hInvW2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hjLt : j.toNat < ch.length := hLenC64 ▸ by assumption
      have hjAll : base.length + j.toNat < nAll := Nat.add_lt_add_left hjLt base.length
      have hjAll1Lt64 : base.length + j.toNat + 1 < 2 ^ 64 :=
        Nat.lt_trans (Nat.succ_lt_succ hjAll) hNAll1Lt64
      have hj1Nat := loop_step_toNat_wp hjLt hLenCLt64
      have hArrCC := minkpPlaneRoArrayAt_frame
        (fperm% hInvW2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (internals.take (base.length + j.toNat)) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (base.length + j.toNat)))
            (cap - (base.length + j.toNat))) ⋆ R) mlW2)
        (fun mR h => (hRro mR h).2)
      have hPlRo := minkpPlaneRoArr_at_bv hArrCC j hjLt
      rcases hPlRo with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
      let nd := minkpInternalNode (ch[j.toNat]'hjLt) (base.length + j.toNat + 1) (nAll + 1)
      have hTakeLen : (internals.take (base.length + j.toNat)).length = base.length + j.toNat :=
        List.length_take_of_le (hIntLen.symm ▸ Nat.le_of_lt hjAll)
      have hIdxToN : (BitVec.ofNat 64 base.length + j).toNat = base.length + j.toNat := by
        rw [BitVec.toNat_add, hLenB64, Nat.mod_eq_of_lt (Nat.lt_trans hjAll hAllLt64)]
      have hPtrIdx : dstPtr + (BitVec.ofNat 64 base.length + j) * (64 : BitVec 64) =
          dstPtr + BitVec.ofNat 64 (64 * (base.length + j.toNat)) := by rw [bv64_mul64_mp, hIdxToN]
      have hStep := minkpNodeSlots_append_one (base := dstPtr)
        (xs := internals.take (base.length + j.toNat))
        (rem := cap - (base.length + j.toNat)) (cap_sub_pos_of_lt_wp hjAll hCapOk) nd
        haR hbR hcR hdR (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide)
        hjAll1Lt64 hNAll1Lt64 (by rw [hTakeLen]; fperm hInvW2)
      rw [hTakeLen, ← hPtrIdx] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : (BitVec.ofNat 64 base.length + j) + (1 : BitVec 64) =
          BitVec.ofNat 64 (base.length + j.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hIdxToN, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
              Nat.mod_eq_of_lt hjAll1Lt64, bv64_ofNat_toNat_mp hjAll1Lt64])
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic => apply wp_store64_mp ok0
      fsteps_nogrp; ftactic => apply wp_store64_mp ok1
      fsteps_nogrp; ftactic => apply wp_store64_mp ok2
      fsteps_nogrp; ftactic => apply wp_store64_mp ok3
      fsteps_nogrp; ftactic => apply wp_store64_mp ok4
      fsteps_nogrp; ftactic => apply wp_store64_mp ok5
      fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
      fsteps_nogrp; ftactic => rw [hCpEq]; apply wp_store64_mp ok7
      fsteps_nogrp
      · ftactic => exact loop_measure_dec_wp hjLt hLenCLt64
      ftactic =>
      rw [hj1Nat]
      refine ⟨Nat.succ_le_of_lt hjLt, ?_⟩
      rw [← Nat.add_assoc, minkp_chamfer_internals_take_ch base ch hjLt, ← Nat.sub_sub]
      rw [show BitVec.ofNat 64 nd.childPos = BitVec.ofNat 64 (nAll + 1) from rfl] at hNext
      fperm hNext
  ftactic =>
  have hjEnd := loop_exit_eq_wp hjLe2 hLenC64 (by assumption)
  rw [hjEnd, show base.length + ch.length = nAll from rfl,
      show internals.take nAll = internals by rw [← hIntLen, List.take_length]] at hInvW2
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr) (xs := internals)
    (rem := cap - nAll) (cap_sub_n_pos_wp hCapOk) (by rw [hIntLen]; fperm hInvW2)
  rw [hIntLen] at hStepIn
  have hPtrN : dstPtr + BitVec.ofNat 64 nAll * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * nAll) := by rw [bv64_mul64_mp, bv64_ofNat_toNat_mp hAllLt64]
  rw [← hPtrN] at hStepIn
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmIn⟩ := hStepIn
  have hInLen : (internals ++ [minkpLeafIn]).length = nAll + 1 := by simp [hIntLen]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := internals ++ [minkpLeafIn])
    (rem := cap - nAll - 1) (cap_sub_n1_pos_wp hCapOk) (by rw [hInLen]; fperm hmIn)
  rw [hInLen] at hStepOut
  have hPtrN1 : dstPtr + (BitVec.ofNat 64 nAll + (1 : BitVec 64)) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (nAll + 1)) := by
    rw [hCpEq, bv64_mul64_mp, bv64_ofNat_toNat_mp hNAll1Lt64]
  rw [← hPtrN1] at hStepOut
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmOut⟩ := hStepOut
  have hTotEq : BitVec.ofNat 64 nAll + (2 : BitVec 64) = BitVec.ofNat 64 (nAll + 2) :=
    bv64_add_eq_of_lt hNAll2Lt64
  obtain ⟨okCnt, hmFin⟩ :=
    minkpBufAt_store_count_rhs (nAll + 2) (Nat.lt_of_le_of_lt hCapOk hCap64) hmOut
  sym =>
  ftactic => apply wp_store64_mp ok0
  fsteps_nogrp; ftactic => apply wp_store64_mp ok1
  fsteps_nogrp; ftactic => apply wp_store64_mp ok2
  fsteps_nogrp; ftactic => apply wp_store64_mp ok3
  fsteps_nogrp; ftactic => apply wp_store64_mp ok4
  fsteps_nogrp; ftactic => apply wp_store64_mp ok5
  fsteps_nogrp; ftactic => apply wp_store64_mp ok6
  fsteps_nogrp; ftactic => apply wp_store64_mp ok7
  fsteps_nogrp; ftactic => apply wp_store64_mp p0
  fsteps_nogrp; ftactic => apply wp_store64_mp p1
  fsteps_nogrp; ftactic => apply wp_store64_mp p2
  fsteps_nogrp; ftactic => apply wp_store64_mp p3
  fsteps_nogrp; ftactic => apply wp_store64_mp p4
  fsteps_nogrp; ftactic => apply wp_store64_mp p5
  fsteps_nogrp; ftactic => apply wp_store64_mp p6
  fsteps_nogrp; ftactic => apply wp_store64_mp p7
  fsteps_nogrp; ftactic => rw [hTotEq]; apply wp_store64_mp okCnt
  fsteps_nogrp; ftactic =>
  apply hOkRet _ ⟨⟨hBPos, hAllMax, hBaseBnd, hChBnd⟩, hCapOk⟩
  have hBuildEq : (internals ++ [minkpLeafIn]) ++ [minkpLeafOut] =
      minkpBuildHspaceNodes (base ++ ch) := by simp [internals, all, minkpBuildHspaceNodes]
  rw [hBuildEq, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc] at hmFin; fperm hmFin

/-! ## 5. `brep_minkp_produce_shell_bsp_wp` (`12`) -/

private theorem minkp_shell_outer_take_succ (planes : List Plane3D) {i : Nat}
    (hi : i < planes.length) :
    let outer := (List.range planes.length).map fun k =>
      minkpInternalNode (planes.getD k default) (k + 1) (2 * planes.length)
    outer.take (i + 1) =
      outer.take i ++ [minkpInternalNode (planes[i]'hi) (i + 1) (2 * planes.length)] := by
  dsimp only
  rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_range]; exact hi)]
  simp [List.getD_eq_getElem?_getD, hi]

private theorem minkp_shell_inner_take_succ (planes : List Plane3D) (r : Int) (mk om : Nat)
    {j : Nat} (hj : j < planes.length) :
    let inner := (List.range planes.length).map fun k =>
      minkpInternalNode (minkpMaskedPlane (planes.getD k default) r mk 0 om k)
        (planes.length + k + 1) (2 * planes.length + 1)
    inner.take (j + 1) =
      inner.take j ++
        [minkpInternalNode (minkpMaskedPlane (planes[j]'hj) r mk 0 om j)
          (planes.length + j + 1) (2 * planes.length + 1)] := by
  dsimp only
  rw [List.take_succ_eq_append_getElem (by rw [List.length_map, List.length_range]; exact hj)]
  simp [List.getD_eq_getElem?_getD, hj]

public theorem brep_minkp_produce_shell_bsp_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hChk : Γ.Has "brep_minkp_check_offset_planes" brepMinkpCheckOffsetPlanesSpec) :
    ∀ xs m Q X, brepMinkpProduceShellBspSpec xs m Q X →
      Func.wp Γ brep_minkp_produce_shell_bsp.body xs m Q X := by
  dsimp only [brep_minkp_produce_shell_bsp]
  rintro ⟨planesPtr, nBv, rBv, mkBv, omBv, outPtr, ⟨⟩⟩ m Q X ⟨planes, dstPtr, cap, count0, pad, R,
    rfl, hCap57, hm0, hRro, hQ⟩
  have hArr0 := minkpPlaneRoArrayAt_frame
    (fperm% hm0 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆ MinkpNodeSlots dstPtr cap) ⋆ R) m)
      hRro
  have hLenLt64 := roArr_len_lt64_wp hArr0
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  let total := 2 * planes.length + 2
  let outNodes := minkpBuildShellNodes planes rBv.toInt mkBv.toNat omBv.toNat
  let P := minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat ∧ total ≤ cap
  have hFail6 : ¬ P → Q (6#64, ()) m :=
    fun hN => hQ 6#64 m (Or.inr (Or.inr rfl)) (fail6_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hFail5 : ¬ P → Q (5#64, ()) m :=
    fun hN => hQ 5#64 m (Or.inr (Or.inl rfl)) (fail5_iff_mp hN)
      (fun h => absurd h (by decide)) (fun _ => rfl)
  have hOkRet : ∀ m', P → (MinkpBufAt outPtr dstPtr cap total pad ⋆
      MinkpNodeArrayAt dstPtr outNodes ⋆
      MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * total)) (cap - total) ⋆ R) m' →
      Q (1#64, ()) m' :=
    fun m' hP hm' => hQ 1#64 m' (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
      (fun _ => hm') (fun h => absurd rfl h)
  clear hQ
  dsimp only [Func.wp, brep_minkp_produce_shell_bsp_body]
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, brepMinkpCheckOffsetPlanesSpec]
  refine ⟨planes, rfl, hArr0, fun rcChk _ hIffChk => ?_⟩
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun ⟨h, _⟩ => (by assumption : rcChk ≠ 1#64) (hIffChk.mpr h)
  ftactic =>
  have hOk : minkpOffsetPlanesOk planes rBv.toInt mkBv.toNat 0 omBv.toNat :=
    hIffChk.mp (by assumption)
  have hLenMax := hOk.2.1; have hMkLe := hOk.2.2.2.1
  obtain ⟨hCap64, _, _, lDst, lCap⟩ :=
    minkpBufAt_loads (fperm% hm0 : (MinkpBufAt outPtr dstPtr cap count0 pad ⋆ _) m)
  have h2NLt64 : 2 * planes.length < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 2 hLenMax) (by decide)
  have h2N1Lt64 : 2 * planes.length + 1 < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hLenMax) 1) (by decide)
  have hTotLt64 : total < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add_right (Nat.mul_le_mul_left 2 hLenMax) 2) (by decide)
  have hTwoNEq : BitVec.ofNat 64 planes.length + BitVec.ofNat 64 planes.length =
      BitVec.ofNat 64 (2 * planes.length) := by
    rw [Nat.two_mul]; exact bv64_add_eq_of_lt (Nat.two_mul planes.length ▸ h2NLt64)
  have hInLeafToN : (BitVec.ofNat 64 (2 * planes.length) + (1 : BitVec 64)).toNat =
      2 * planes.length + 1 := bv64_add_toNat_of_lt h2N1Lt64
  have hInLeafEq : BitVec.ofNat 64 (2 * planes.length) + (1 : BitVec 64) =
      BitVec.ofNat 64 (2 * planes.length + 1) := bv64_add_eq_of_lt h2N1Lt64
  have hTotEq : BitVec.ofNat 64 (2 * planes.length) + (2 : BitVec 64) = BitVec.ofNat 64 total :=
    bv64_add_eq_of_lt hTotLt64
  rw [hTwoNEq]
  sym =>
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lDst
  fsteps_nogrp; ftactic => dsimp only; apply wp_load64_mp lCap
  fsteps_nogrp
  · ftactic => exact hFail5 fun ⟨_, hc⟩ => cap_ult_fail_wp hCap64 hTotLt64 (by assumption) hc
  ftactic =>
  have hCapOk : total ≤ cap := cap_ult_ok_wp hCap64 hTotLt64 (by assumption)
  let outer := (List.range planes.length).map fun k =>
    minkpInternalNode (planes.getD k default) (k + 1) (2 * planes.length)
  let inner := (List.range planes.length).map fun k =>
    minkpInternalNode (minkpMaskedPlane (planes.getD k default) rBv.toInt mkBv.toNat 0 omBv.toNat k)
      (planes.length + k + 1) (2 * planes.length + 1)
  have hOutLen : outer.length = planes.length := by simp [outer]
  have hInLen0 : inner.length = planes.length := by simp [inner]
  floop_inv
    (inv := fun (i, ()) ml =>
      i.toNat ≤ planes.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (outer.take i.toNat) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat) ⋆ R) ml)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    simp only [show (0 : BitVec 64).toNat = 0 from rfl, List.take_zero, MinkpNodeArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm0
  rename_i ml1 ih1 hiLe1 hInv1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hi2N : i.toNat < 2 * planes.length := by
        rw [Nat.two_mul]; exact Nat.lt_of_lt_of_le hiLt (Nat.le_add_right _ _)
      have hi1Lt64 : i.toNat + 1 < 2 ^ 64 := Nat.lt_trans (Nat.succ_lt_succ hi2N) h2N1Lt64
      have hi1Nat := bv64_add1_toNat_mp hi1Lt64
      have hArrC := minkpPlaneRoArrayAt_frame
        (fperm% hInv1 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (outer.take i.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * i.toNat)) (cap - i.toNat)) ⋆ R) ml1) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrC i hiLt
      rcases hPlRo with ⟨haR, hbR, hcR, hdR, la, lb, lc, ld⟩
      let nd := minkpInternalNode (planes[i.toNat]'hiLt) (i.toNat + 1) (2 * planes.length)
      have hTakeLen : (outer.take i.toNat).length = i.toNat :=
        List.length_take_of_le (hOutLen.symm ▸ Nat.le_of_lt hiLt)
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := outer.take i.toNat)
        (rem := cap - i.toNat) (cap_sub_pos_of_lt_wp hi2N hCapOk) nd haR hbR hcR hdR
        (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide) hi1Lt64 h2NLt64
        (by rw [hTakeLen]; fperm hInv1)
      rw [hTakeLen, ← bv64_mul64_mp dstPtr i] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : i + (1 : BitVec 64) = BitVec.ofNat 64 (i.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by rw [hi1Nat, bv64_ofNat_toNat_mp hi1Lt64])
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic => apply wp_store64_mp ok0
      fsteps_nogrp; ftactic => apply wp_store64_mp ok1
      fsteps_nogrp; ftactic => apply wp_store64_mp ok2
      fsteps_nogrp; ftactic => apply wp_store64_mp ok3
      fsteps_nogrp; ftactic => apply wp_store64_mp ok4
      fsteps_nogrp; ftactic => apply wp_store64_mp ok5
      fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
      fsteps_nogrp; ftactic => apply wp_store64_mp ok7
      fsteps_nogrp
      · ftactic => exact loop_measure_dec_wp hiLt hLenLt64
      ftactic =>
      rw [hi1Nat]
      refine ⟨Nat.succ_le_of_lt hiLt, ?_⟩
      rw [minkp_shell_outer_take_succ planes hiLt, ← Nat.sub_sub]
      rw [show BitVec.ofNat 64 nd.childPos = BitVec.ofNat 64 (2 * planes.length) from rfl] at hNext
      fperm hNext
  ftactic =>
  have hiEnd1 := loop_exit_eq_wp hiLe1 hLen64 (by assumption)
  rw [hiEnd1, show outer.take planes.length = outer by rw [← hOutLen, List.take_length]] at hInv1
  floop_inv
    (inv := fun (j, ()) ml =>
      j.toNat ≤ planes.length ∧
      (MinkpBufAt outPtr dstPtr cap count0 pad ⋆
       MinkpNodeArrayAt dstPtr (outer ++ inner.take j.toNat) ⋆
       MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + j.toNat)))
         (cap - (planes.length + j.toNat)) ⋆ R) ml)
    (μ := fun (j, ()) => planes.length - j.toNat)
  · fjump; refine ⟨Nat.zero_le _, ?_⟩
    rw [show (0 : BitVec 64).toNat = 0 from rfl, Nat.add_zero]
    simp only [List.take_zero, List.append_nil]; fperm hInv1
  rename_i ml2 ih2 hjLe2 hInv2
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hjLt : j.toNat < planes.length := hLen64 ▸ by assumption
      have hj2N : planes.length + j.toNat < 2 * planes.length := by
        rw [Nat.two_mul]; exact Nat.add_lt_add_left hjLt _
      have hj2N1Lt64 : planes.length + j.toNat + 1 < 2 ^ 64 :=
        Nat.lt_trans (Nat.succ_lt_succ hj2N) h2N1Lt64
      have hj1Nat := loop_step_toNat_wp hjLt hLenLt64
      have hArrC := minkpPlaneRoArrayAt_frame
        (fperm% hInv2 : ((MinkpBufAt outPtr dstPtr cap count0 pad ⋆
          MinkpNodeArrayAt dstPtr (outer ++ inner.take j.toNat) ⋆
          MinkpNodeSlots (dstPtr + BitVec.ofNat 64 (64 * (planes.length + j.toNat)))
            (cap - (planes.length + j.toNat))) ⋆ R) ml2) hRro
      have hPlRo := minkpPlaneRoArr_at_bv hArrC j hjLt
      have ⟨haR, hbR, hcR, _, la, lb, lc, ld⟩ := hPlRo
      let curPl := planes[j.toNat]'hjLt
      let effPl := minkpMaskedPlane curPl rBv.toInt mkBv.toNat 0 omBv.toNat j.toNat
      have hCurBnd := (hOk.2.2.2.2.2 j.toNat hjLt).1
      have hEffDR := planeD_inRange_wp (hOk.2.2.2.2.2 j.toNat hjLt).2
      let nd := minkpInternalNode effPl (planes.length + j.toNat + 1) (2 * planes.length + 1)
      have hAccLen : (outer ++ inner.take j.toNat).length = planes.length + j.toNat := by
        rw [List.length_append, hOutLen, List.length_take_of_le (hInLen0.symm ▸ Nat.le_of_lt hjLt)]
      have hIdxToN : (BitVec.ofNat 64 planes.length + j).toNat = planes.length + j.toNat := by
        rw [BitVec.toNat_add, hLen64, Nat.mod_eq_of_lt (Nat.lt_trans hj2N h2NLt64)]
      have hPtrIdx : dstPtr + (BitVec.ofNat 64 planes.length + j) * (64 : BitVec 64) =
          dstPtr + BitVec.ofNat 64 (64 * (planes.length + j.toNat)) := by
        rw [bv64_mul64_mp, hIdxToN]
      have hNdA : nd.a = curPl.a := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hNdB : nd.b = curPl.b := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hNdC : nd.c = curPl.c := by
        dsimp only [nd, effPl, minkpInternalNode, minkpMaskedPlane, minkpOffsetPlane]; split <;> rfl
      have hStep := minkpNodeSlots_append_one (base := dstPtr) (xs := outer ++ inner.take j.toNat)
        (rem := cap - (planes.length + j.toNat)) (cap_sub_pos_of_lt_wp hj2N hCapOk) nd
        (hNdA ▸ haR) (hNdB ▸ hbR) (hNdC ▸ hcR) hEffDR
        (show 0 < 2 ^ 64 by decide) (show 0 < 2 ^ 64 by decide) hj2N1Lt64 h2N1Lt64
        (by rw [hAccLen]; fperm hInv2)
      rw [hAccLen, ← hPtrIdx] at hStep
      obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hNext⟩ := hStep
      have hCnEq : (BitVec.ofNat 64 planes.length + j) + (1 : BitVec 64) =
          BitVec.ofNat 64 (planes.length + j.toNat + 1) :=
        BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_add, hIdxToN, show BitVec.toNat (1 : BitVec 64) = 1 from rfl,
              Nat.mod_eq_of_lt hj2N1Lt64, bv64_ofNat_toNat_mp hj2N1Lt64])
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ov, ()) m1 =>
          ml2 = m1 ∧
            ov = if minkpIsOpenFace omBv.toNat j.toNat then (1 : BitVec 64) else (0 : BitVec 64))
      · rintro _Jo ⟨ov, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64])
          (P := fun (dv, ()) m2 => ml2 = m2 ∧ dv = BitVec.ofInt 64 effPl.d)
        · rintro _Jd ⟨dEffV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          simp only [hNdA, hNdB, hNdC] at ok1 ok2 ok3 ok4 ok5 ok6 ok7 hNext
          sym =>
          fsteps_nogrp; ftactic => apply wp_store64_mp ok0
          fsteps_nogrp; ftactic => apply wp_store64_mp ok1
          fsteps_nogrp; ftactic => apply wp_store64_mp ok2
          fsteps_nogrp; ftactic => apply wp_store64_mp ok3
          fsteps_nogrp; ftactic => apply wp_store64_mp ok4
          fsteps_nogrp; ftactic => apply wp_store64_mp ok5
          fsteps_nogrp; ftactic => rw [hCnEq]; apply wp_store64_mp ok6
          fsteps_nogrp; ftactic => rw [hInLeafEq]; apply wp_store64_mp ok7
          fsteps_nogrp
          · ftactic => exact loop_measure_dec_wp hjLt hLenLt64
          ftactic =>
          rw [hj1Nat]
          refine ⟨Nat.succ_le_of_lt hjLt, ?_⟩
          rw [← Nat.add_assoc,
              minkp_shell_inner_take_succ planes rBv.toInt mkBv.toNat omBv.toNat hjLt,
              ← List.append_assoc, ← Nat.sub_sub]
          rw [show BitVec.ofNat 64 nd.childPos =
            BitVec.ofNat 64 (2 * planes.length + 1) from rfl] at hNext
          fperm hNext
        · intro Jd hJd
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hClosed : minkpIsOpenFace omBv.toNat j.toNat = false :=
                minkp_open_false_of_ite_eq0 (by assumption)
              apply wp_call_of_spec; apply hSup
              dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
              refine ⟨curPl, hPlRo, fun hBv hOkSup _ => ?_⟩
              have hEqH := hOkSup ⟨hCurBnd, hMkLe⟩
              sym =>
              fsteps; ftactic =>
              refine ⟨rfl, ?_⟩
              rw [hEqH, ← BitVec.ofInt_toInt (x := rBv), bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
              dsimp only [effPl]; unfold minkpMaskedPlane minkpOffsetPlane; simp [hClosed]; rfl
          · ftactic =>
              have hOpen : minkpIsOpenFace omBv.toNat j.toNat = true :=
                minkp_open_true_of_ite_ne0 (by assumption)
              sym =>
              fsteps; ftactic =>
              refine ⟨rfl, ?_⟩; dsimp only [effPl]; unfold minkpMaskedPlane; simp [hOpen]; rfl
      · intro Jo hJo
        sym =>
        fsteps
        · ftactic => exact ⟨rfl, bv64_open_mask_bit_mp omBv j (by assumption)⟩
        · ftactic =>
            refine ⟨rfl, ?_⟩; unfold minkpIsOpenFace
            simp [show ¬ j.toNat < 64 from by assumption]
  ftactic =>
  have hjEnd := loop_exit_eq_wp hjLe2 hLen64 (by assumption)
  rw [hjEnd, ← Nat.two_mul,
      show inner.take planes.length = inner by rw [← hInLen0, List.take_length]] at hInv2
  have hOiLen : (outer ++ inner).length = 2 * planes.length := by
    rw [List.length_append, hOutLen, hInLen0, ← Nat.two_mul]
  have hStepOut := minkpNodeSlots_append_leafOut (base := dstPtr) (xs := outer ++ inner)
    (rem := cap - 2 * planes.length) (cap_sub_n_pos_wp hCapOk) (by rw [hOiLen]; fperm hInv2)
  rw [hOiLen] at hStepOut
  have hPtr2N : dstPtr + BitVec.ofNat 64 (2 * planes.length) * (64 : BitVec 64) =
      dstPtr + BitVec.ofNat 64 (64 * (2 * planes.length)) := by
    rw [bv64_mul64_mp, bv64_ofNat_toNat_mp h2NLt64]
  rw [← hPtr2N] at hStepOut
  obtain ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, hmOut⟩ := hStepOut
  have hOiOutLen : ((outer ++ inner) ++ [minkpLeafOut]).length = 2 * planes.length + 1 := by
    rw [List.length_append, hOiLen]; rfl
  have hStepIn := minkpNodeSlots_append_leafIn (base := dstPtr)
    (xs := (outer ++ inner) ++ [minkpLeafOut]) (rem := cap - 2 * planes.length - 1)
    (cap_sub_n1_pos_wp hCapOk) (by rw [hOiOutLen]; fperm hmOut)
  rw [hOiOutLen] at hStepIn
  have hPtr2N1 : dstPtr + (BitVec.ofNat 64 (2 * planes.length) + (1 : BitVec 64)) *
      (64 : BitVec 64) = dstPtr + BitVec.ofNat 64 (64 * (2 * planes.length + 1)) := by
    rw [bv64_mul64_mp, hInLeafToN]
  rw [← hPtr2N1] at hStepIn
  obtain ⟨p0, p1, p2, p3, p4, p5, p6, p7, hmIn⟩ := hStepIn
  obtain ⟨okCnt, hmFin⟩ :=
    minkpBufAt_store_count_rhs total (Nat.lt_of_le_of_lt hCapOk hCap64) hmIn
  sym =>
  ftactic => apply wp_store64_mp ok0
  fsteps_nogrp; ftactic => apply wp_store64_mp ok1
  fsteps_nogrp; ftactic => apply wp_store64_mp ok2
  fsteps_nogrp; ftactic => apply wp_store64_mp ok3
  fsteps_nogrp; ftactic => apply wp_store64_mp ok4
  fsteps_nogrp; ftactic => apply wp_store64_mp ok5
  fsteps_nogrp; ftactic => apply wp_store64_mp ok6
  fsteps_nogrp; ftactic => apply wp_store64_mp ok7
  fsteps_nogrp; ftactic => apply wp_store64_mp p0
  fsteps_nogrp; ftactic => apply wp_store64_mp p1
  fsteps_nogrp; ftactic => apply wp_store64_mp p2
  fsteps_nogrp; ftactic => apply wp_store64_mp p3
  fsteps_nogrp; ftactic => apply wp_store64_mp p4
  fsteps_nogrp; ftactic => apply wp_store64_mp p5
  fsteps_nogrp; ftactic => apply wp_store64_mp p6
  fsteps_nogrp; ftactic => apply wp_store64_mp p7
  fsteps_nogrp; ftactic => rw [hTotEq]; apply wp_store64_mp okCnt
  fsteps_nogrp; ftactic =>
  apply hOkRet _ ⟨hOk, hCapOk⟩
  have hBuildEq : ((outer ++ inner) ++ [minkpLeafOut]) ++ [minkpLeafIn] = outNodes := by
    simp [outer, inner, outNodes, minkpBuildShellNodes]
  rw [hBuildEq, Nat.sub_sub, Nat.sub_sub, Nat.add_assoc] at hmFin; fperm hmFin

/-! ## 6. `brep_minkp_check_pt_in_eroded_wp` (`13`) -/

public theorem brep_minkp_check_pt_in_eroded_wp (Γ : Env)
    (hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec)
    (hChk : Γ.Has "brep_minkp_check_offset_planes" brepMinkpCheckOffsetPlanesSpec) :
    ∀ xs m Q X, brepMinkpCheckPtInErodedSpec xs m Q X →
      Func.wp Γ brep_minkp_check_pt_in_eroded.body xs m Q X := by
  dsimp only [brep_minkp_check_pt_in_eroded]
  rintro ⟨planesPtr, nBv, vPtr, paramsPtr, ⟨⟩⟩ m Q X ⟨planes, v, sp, rfl, hArr, hV, hSp, hQ⟩
  have hLenLt64 := roArr_len_lt64_wp hArr
  have hLen64 := bv64_ofNat_toNat_mp hLenLt64
  rcases hSp with ⟨hrR, hmk64, hom64, hst64, lr, lmk, lom, lst⟩
  rcases hV with ⟨hxR, hyR, hzR, _, lx, ly, lz, _⟩
  have hmkToN := bv64_ofNat_toNat_mp hmk64
  have homToN := bv64_ofNat_toNat_mp hom64
  have hstToN := bv64_ofNat_toNat_mp hst64
  have hrToI := bv64_ofInt_toInt_mp hrR
  have h0R : minkpInI64Range 0 := ⟨by decide, by decide⟩
  let P := MinkpPtInEroded planes v.pt sp
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_minkp_check_pt_in_eroded_body]
  sym =>
  ftactic => apply wp_load64_mp lr
  fsteps_nogrp; ftactic => apply wp_load64_mp lmk
  fsteps_nogrp; ftactic => apply wp_load64_mp lom
  fsteps_nogrp; ftactic => apply wp_load64_mp lst
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun h =>
        Nat.not_lt.mpr h.2.1.2.2.2 (Nat.mod_eq_of_lt hst64 ▸ (by assumption : _ < sp.strict % _))
  ftactic =>
  have hStLe : sp.strict ≤ 1 :=
    Nat.le_of_not_lt (Nat.mod_eq_of_lt hst64 ▸ (by assumption : ¬ _ < sp.strict % _))
  apply wp_call_of_spec; apply hChk; dsimp only [vals, Arg.val, brepMinkpCheckOffsetPlanesSpec]
  refine ⟨planes, rfl, hArr, fun rcChk _ hIffChk => ?_⟩
  rw [hrToI, hmkToN, homToN] at hIffChk
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h => (by assumption : rcChk ≠ 1#64) (hIffChk.mpr h.1)
  ftactic =>
  have hOk : minkpOffsetPlanesOk planes sp.radius sp.metricKind 0 sp.openMask :=
    hIffChk.mp (by assumption)
  have hSpWf : sp.Wf := ⟨hOk.2.2.1, hOk.2.2.2.1, hom64, hStLe⟩
  sym =>
  ftactic => apply wp_load64_mp lx
  fsteps_nogrp; ftactic => apply wp_load64_mp ly
  fsteps_nogrp; ftactic => apply wp_load64_mp lz
  fsteps_nogrp
  · ftactic =>
      exact hFail6 fun hp => bv64_coord_fail_mp hxR (by assumption) ⟨hp.2.2.1.1, hp.2.2.1.2.1⟩
  · ftactic =>
      exact hFail6 fun hp =>
        bv64_coord_fail_mp hyR (by assumption) ⟨hp.2.2.1.2.2.1, hp.2.2.1.2.2.2.1⟩
  · ftactic =>
      exact hFail6 fun hp =>
        bv64_coord_fail_mp hzR (by assumption) ⟨hp.2.2.1.2.2.2.2.1, hp.2.2.1.2.2.2.2.2⟩
  ftactic =>
  rename_i hgx hgy
  have hxB := bv64_coord_ok_mp hxR hgx; have hyB := bv64_coord_ok_mp hyR hgy
  have hzB := bv64_coord_ok_mp hzR (by assumption)
  have hPtBnd : v.pt.Bounded := ⟨hxB.1, hxB.2, hyB.1, hyB.2, hzB.1, hzB.2⟩
  floop_inv
    (inv := fun (i, ()) ml =>
      ml = m ∧ i.toNat ≤ planes.length ∧
      ∀ (k : Nat) (hk : k < i.toNat) (hkL : k < planes.length),
        let pl := minkpMaskedPlane (planes[k]'hkL) sp.radius sp.metricKind 0 sp.openMask k
        if sp.strict = 1 then evalPlaneInt v.pt pl < 0 else evalPlaneInt v.pt pl ≤ 0)
    (μ := fun (i, ()) => planes.length - i.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ih hiLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hiLt : i.toNat < planes.length := hLen64 ▸ by assumption
      have hPlRo := minkpPlaneRoArr_at_bv hArr i hiLt
      let curPl := planes[i.toNat]'hiLt
      let effPl := minkpMaskedPlane curPl sp.radius sp.metricKind 0 sp.openMask i.toNat
      have hCurBnd := (hOk.2.2.2.2.2 i.toNat hiLt).1
      have hEffBnd := (hOk.2.2.2.2.2 i.toNat hiLt).2
      have hEvB := evalPlaneInt_in_i64 hPtBnd hEffBnd
      have hEvR : minkpInI64Range (evalPlaneInt v.pt effPl) :=
        ⟨hEvB.2.2.2.2.2.2.2.2.2.2.2.2.1, hEvB.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
      have hEffA : effPl.a = curPl.a := by
        dsimp only [effPl]; unfold minkpMaskedPlane minkpOffsetPlane; split <;> rfl
      have hEffB : effPl.b = curPl.b := by
        dsimp only [effPl]; unfold minkpMaskedPlane minkpOffsetPlane; split <;> rfl
      have hEffC : effPl.c = curPl.c := by
        dsimp only [effPl]; unfold minkpMaskedPlane minkpOffsetPlane; split <;> rfl
      have ⟨_, _, _, _, la, lb, lc, ld⟩ := hPlRo
      sym =>
      ftactic => apply wp_load64_mp la
      fsteps_nogrp; ftactic => apply wp_load64_mp lb
      fsteps_nogrp; ftactic => apply wp_load64_mp lc
      fsteps_nogrp; ftactic => apply wp_load64_mp ld
      fsteps_nogrp; ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ov, ()) m1 =>
          m = m1 ∧
            ov = if minkpIsOpenFace sp.openMask i.toNat then (1 : BitVec 64) else (0 : BitVec 64))
      · rintro _Jo ⟨ov, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        sym =>
        fsteps_nogrp; ftactic =>
        apply wp_join_group (ts := [i64])
          (P := fun (dv, ()) m2 => m = m2 ∧ dv = BitVec.ofInt 64 effPl.d)
        · rintro _Jd ⟨dEffV, ⟨⟩⟩ m2 ⟨rfl, rfl⟩
          have hValEq : BitVec.ofInt 64 curPl.a * BitVec.ofInt 64 v.x +
              BitVec.ofInt 64 curPl.b * BitVec.ofInt 64 v.y +
              BitVec.ofInt 64 curPl.c * BitVec.ofInt 64 v.z +
              BitVec.ofInt 64 effPl.d = BitVec.ofInt 64 (evalPlaneInt v.pt effPl) := by
            rw [← hEffA, ← hEffB, ← hEffC, bv64_ofInt_mul_mp, bv64_ofInt_mul_mp,
                bv64_ofInt_mul_mp, bv64_ofInt_add_mp, bv64_ofInt_add_mp, bv64_ofInt_add_mp]; rfl
          sym =>
          fsteps_nogrp; ftactic =>
          apply wp_join_group (ts := [])
            (P := fun () m3 =>
              m = m3 ∧
                if sp.strict = 1 then evalPlaneInt v.pt effPl < 0 else evalPlaneInt v.pt effPl ≤ 0)
          · rintro _Jk ⟨⟩ m3 ⟨rfl, hEvOk⟩
            sym =>
            fsteps_nogrp
            · ftactic => exact loop_measure_dec_wp hiLt hLenLt64
            ftactic => exact ⟨rfl, loop_inv_step_wp hiLt hLenLt64 hPre hEvOk⟩
          · intro Jk hJk
            sym =>
            fsteps_nogrp
            · ftactic =>
                apply hFail6
                have hSt1 : sp.strict = 1 := by
                  have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 sp.strict = 1)
                  rwa [hstToN] at h
                have hGe0 : 0 ≤ evalPlaneInt v.pt effPl := by
                  have hT : (0 : BitVec 64).sle (BitVec.ofInt 64 (evalPlaneInt v.pt effPl)) =
                      true := by rw [← hValEq]; assumption
                  have h := bv64_sle_true_iff_mp.mp hT
                  rwa [bv64_ofInt_toInt_mp hEvR] at h
                intro h; have hI := h.2.2.2 i.toNat hiLt; simp only [hSt1, ↓reduceIte] at hI
                exact Int.not_lt.mpr hGe0 hI
            · ftactic =>
                have hSt1 : sp.strict = 1 := by
                  have h := congrArg BitVec.toNat (by assumption : BitVec.ofNat 64 sp.strict = 1)
                  rwa [hstToN] at h
                have hLt0 : evalPlaneInt v.pt effPl < 0 := by
                  have hF : (0 : BitVec 64).sle (BitVec.ofInt 64 (evalPlaneInt v.pt effPl)) =
                      false := by rw [← hValEq]; assumption
                  have h := bv64_sle_false_iff_mp.mp hF
                  rwa [bv64_ofInt_toInt_mp hEvR] at h
                exact ⟨rfl, by simp [hSt1, hLt0]⟩
            · ftactic =>
                apply hFail6
                have hSt0 : sp.strict = 0 := nat_eq0_of_le1_ne1 hst64 hStLe (by assumption)
                have hGt0 := (bv64_ofInt_slt_true_iff_mp h0R hEvR).mp (by rw [← hValEq]; assumption)
                intro h; have hI := h.2.2.2 i.toNat hiLt
                simp only [hSt0, Nat.zero_ne_one, ↓reduceIte] at hI
                exact Int.not_lt.mpr hI hGt0
            · ftactic =>
                have hSt0 : sp.strict = 0 := nat_eq0_of_le1_ne1 hst64 hStLe (by assumption)
                have hLe0 :=
                  (bv64_ofInt_slt_false_iff_mp h0R hEvR).mp (by rw [← hValEq]; assumption)
                exact ⟨rfl, by simp [hSt0, hLe0]⟩
        · intro Jd hJd
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hClosed : minkpIsOpenFace sp.openMask i.toNat = false :=
                minkp_open_false_of_ite_eq0 (by assumption)
              apply wp_call_of_spec; apply hSup
              dsimp only [vals, Arg.val, brepMinkpSupportNormSpec]
              refine ⟨curPl, hPlRo, fun hBv hOkSup _ => ?_⟩
              rw [hmkToN] at hOkSup; have hEqH := hOkSup ⟨hCurBnd, hOk.2.2.2.1⟩
              sym =>
              fsteps; ftactic =>
              refine ⟨rfl, ?_⟩; rw [hEqH, bv64_ofInt_mul_mp, bv64_ofInt_add_mp]
              dsimp only [effPl]; unfold minkpMaskedPlane minkpOffsetPlane; simp [hClosed]; rfl
          · ftactic =>
              have hOpen : minkpIsOpenFace sp.openMask i.toNat = true :=
                minkp_open_true_of_ite_ne0 (by assumption)
              sym =>
              fsteps; ftactic =>
              refine ⟨rfl, ?_⟩; dsimp only [effPl]; unfold minkpMaskedPlane; simp [hOpen]; rfl
      · intro Jo hJo
        sym =>
        fsteps
        · ftactic =>
            have hBit := bv64_open_mask_bit_mp (BitVec.ofNat 64 sp.openMask) i (by assumption)
            rw [homToN] at hBit; exact ⟨rfl, hBit⟩
        · ftactic =>
            refine ⟨rfl, ?_⟩; unfold minkpIsOpenFace
            simp [show ¬ i.toNat < 64 from by assumption]
  ftactic =>
  have hiEnd := loop_exit_eq_wp hiLe hLen64 (by assumption)
  exact hOkRet ⟨hOk, hSpWf, hPtBnd, fun k hk => hPre k (hiEnd ▸ hk) hk⟩

/-! ## 7. `brep_minkp_check_shell_cavity_sep_wp` (`14`) -/

public theorem brep_minkp_check_shell_cavity_sep_wp (Γ : Env)
    (hPt : Γ.Has "brep_minkp_check_pt_in_eroded" brepMinkpCheckPtInErodedSpec) :
    ∀ xs m Q X, brepMinkpCheckShellCavitySepSpec xs m Q X →
      Func.wp Γ brep_minkp_check_shell_cavity_sep.body xs m Q X := by
  dsimp only [brep_minkp_check_shell_cavity_sep]
  rintro ⟨planesPtr, nBv, vertsPtr, nVBv, paramsPtr, ⟨⟩⟩ m Q X
    ⟨planes, verts, sp, rfl, rfl, hArrP, hArrV, hSp, hQ⟩
  have hLenVLt64 := vertArr_len_lt64_wp hArrV
  have hLenV64 := bv64_ofNat_toNat_mp hLenVLt64
  let P := MinkpShellCavitySepOk planes verts sp
  have hFail6 : ¬ P → Q (6#64, ()) m := fun hN => hQ 6#64 (Or.inr rfl) (fail6_iff_mp hN)
  have hOkRet : P → Q (1#64, ()) m := fun hP => hQ 1#64 (Or.inl rfl) ⟨fun _ => hP, fun _ => rfl⟩
  clear hQ
  dsimp only [Func.wp, brep_minkp_check_shell_cavity_sep_body]
  sym =>
  fsteps_nogrp
  · ftactic => exact hFail6 fun h => ofNat64_eq0_fail_wp hLenV64 (by assumption) h.1
  · ftactic => exact hFail6 fun h => Nat.not_lt.mpr h.2.1 (hLenV64 ▸ by assumption)
  ftactic =>
  have hVPos : 0 < verts.length := ofNat64_pos_of_ne0_wp (by assumption)
  have hVMax : verts.length ≤ minkpMaxPlanes := Nat.le_of_not_lt (hLenV64 ▸ by assumption)
  floop_inv
    (inv := fun (j, ()) ml =>
      ml = m ∧ j.toNat ≤ verts.length ∧
      ∀ (k : Nat) (hk : k < j.toNat) (hkL : k < verts.length),
        MinkpPtInEroded planes (verts[k]'hkL).pt sp)
    (μ := fun (j, ()) => verts.length - j.toNat)
  · fjump; exact ⟨rfl, Nat.zero_le _, fun _ hk _ => False.elim (Nat.not_lt_zero _ hk)⟩
  rename_i ih hjLe hPre
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hjLt : j.toNat < verts.length := hLenV64 ▸ by assumption
      have hVRo := minkpVertRoArr_at_bv hArrV j hjLt
      apply wp_call_of_spec; apply hPt; dsimp only [vals, Arg.val, brepMinkpCheckPtInErodedSpec]
      refine ⟨planes, verts[j.toNat]'hjLt, sp, rfl, hArrP, hVRo, hSp, fun rcPt _ hIffPt => ?_⟩
      sym =>
      fsteps_nogrp
      · ftactic =>
          exact hFail6 fun h =>
            (by assumption : rcPt ≠ 1#64) (hIffPt.mpr (h.2.2.2.2 j.toNat hjLt))
      · ftactic => exact loop_measure_dec_wp hjLt hLenVLt64
      ftactic =>
      have hOkPt : MinkpPtInEroded planes (verts[j.toNat]'hjLt).pt sp := hIffPt.mp (by assumption)
      exact ⟨rfl, loop_inv_step_wp hjLt hLenVLt64 hPre hOkPt⟩
  ftactic =>
  have hjEnd := loop_exit_eq_wp hjLe hLenV64 (by assumption)
  have hAllPt : ∀ (k : Nat) (hk : k < verts.length),
      MinkpPtInEroded planes (verts[k]'hk).pt sp := fun k hk => hPre k (hjEnd ▸ hk) hk
  have hPt0 := hAllPt 0 hVPos
  exact hOkRet ⟨hVPos, hVMax, hPt0.1, hPt0.2.1, hAllPt⟩

/-! ## 8. Closed `ModuleOk` & `QbeUnit` (`brepMinkowskiProdUnit`) -/

@[expose] public def brepMinkowskiProdEnv : Env := Env.ofTable brepMinkowskiProdSpecs

public theorem brepMinkowskiProdSegCert :
    SegCert [] brepMinkowskiProd_fns brepMinkowskiProdSpecs := by
  intro Γ _ hOwn
  have hSup : Γ.Has "brep_minkp_support_norm" brepMinkpSupportNormSpec :=
    hOwn.has (e := ⟨"brep_minkp_support_norm", [i64, i64], [i64],
      brepMinkpSupportNormSpec, false⟩) (by simp [brepMinkowskiProdSpecs]) (by xfree)
  have hChk : Γ.Has "brep_minkp_check_offset_planes" brepMinkpCheckOffsetPlanesSpec :=
    hOwn.has (e := ⟨"brep_minkp_check_offset_planes", [i64, i64, i64, i64, i64, i64], [i64],
      brepMinkpCheckOffsetPlanesSpec, false⟩) (by simp [brepMinkowskiProdSpecs]) (by xfree)
  have hAxis : Γ.Has "brep_minkp_check_axis_dilate" brepMinkpCheckAxisDilateSpec :=
    hOwn.has (e := ⟨"brep_minkp_check_axis_dilate", [i64, i64, i64], [i64],
      brepMinkpCheckAxisDilateSpec, false⟩) (by simp [brepMinkowskiProdSpecs]) (by xfree)
  have hSlab : Γ.Has "brep_minkp_write_axis_slab" brepMinkpWriteAxisSlabSpec :=
    hOwn.has (e := ⟨"brep_minkp_write_axis_slab", [i64, i64, i64, i64, i64], [i64],
      brepMinkpWriteAxisSlabSpec, false⟩) (by simp [brepMinkowskiProdSpecs]) (by xfree)
  have hStore : Γ.Has "brep_minkp_store_checked_plane" brepMinkpStoreCheckedPlaneSpec :=
    hOwn.has (e := ⟨"brep_minkp_store_checked_plane", [i64, i64, i64, i64, i64], [i64],
      brepMinkpStoreCheckedPlaneSpec, false⟩) (by simp [brepMinkowskiProdSpecs]) (by xfree)
  have hPt : Γ.Has "brep_minkp_check_pt_in_eroded" brepMinkpCheckPtInErodedSpec :=
    hOwn.has (e := ⟨"brep_minkp_check_pt_in_eroded", [i64, i64, i64, i64], [i64],
      brepMinkpCheckPtInErodedSpec, false⟩) (by simp [brepMinkowskiProdSpecs]) (by xfree)
  simp only [TableImpl, brepMinkowskiProd_fns, brepMinkowskiProdSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_support_norm_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_offset_plane_linf_wp Γ hSup⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_check_offset_planes_wp Γ hSup⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_check_hspace_bounds_wp Γ hSup⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_build_hspace_bsp_wp Γ hSup⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_produce_erode_bsp_wp Γ hSup hChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_check_axis_dilate_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_write_axis_slab_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_produce_dilate_box_bsp_wp Γ hAxis hSlab⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_produce_dilate_conv_bsp_wp Γ hSup hChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_store_checked_plane_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_make_edge_chamfer_plane_wp Γ hSup hStore⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_make_corner_chamfer_plane_wp Γ hSup hStore⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_produce_chamfer_bsp_wp Γ hSup⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_produce_shell_bsp_wp Γ hSup hChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_check_pt_in_eroded_wp Γ hSup hChk⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_minkp_check_shell_cavity_sep_wp Γ hPt⟩,
    trivial⟩

public theorem brepMinkowskiProdMod_checkAcyclic : brepMinkowskiProdMod.checkAcyclic = true := by
  decide +kernel

public theorem brepMinkowskiProd_allFns_wf : AllFns Fn.Wf brepMinkowskiProdMod.fns := by
  simp only [AllFns, brepMinkowskiProdMod, brepMinkowskiProd_fns]
  exact ⟨brep_minkp_support_norm_wf, brep_minkp_offset_plane_linf_wf,
    brep_minkp_check_offset_planes_wf, brep_minkp_check_hspace_bounds_wf,
    brep_minkp_build_hspace_bsp_wf, brep_minkp_produce_erode_bsp_wf,
    brep_minkp_check_axis_dilate_wf, brep_minkp_write_axis_slab_wf,
    brep_minkp_produce_dilate_box_bsp_wf,
    brep_minkp_produce_dilate_conv_bsp_wf, brep_minkp_store_checked_plane_wf,
    brep_minkp_make_edge_chamfer_plane_wf,
    brep_minkp_make_corner_chamfer_plane_wf, brep_minkp_produce_chamfer_bsp_wf,
    brep_minkp_produce_shell_bsp_wf, brep_minkp_check_pt_in_eroded_wf,
    brep_minkp_check_shell_cavity_sep_wf, trivial⟩

public theorem brepMinkowskiProdSpecs_sigs :
    brepMinkowskiProdSpecs.map SpecEntry.sig = brepMinkowskiProdMod.fns.map Fn.sig := by
  rfl

public theorem brepMinkowskiProdMod_ok :
    ModuleOk brepMinkowskiProdEnv brepMinkowskiProdMod :=
  ModuleOk.ofCanonicalSigs brepMinkowskiProdMod_checkAcyclic brepMinkowskiProd_allFns_wf
    brepMinkowskiProdSpecs_sigs fun Γ hSat => brepMinkowskiProdSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepMinkowskiProdUnit : QbeUnit :=
  ⟨brepMinkowskiProdMod, brepMinkowskiProdEnv, brepMinkowskiProdMod_ok⟩

#assert_std3 brep_minkp_produce_dilate_box_bsp_wp
#assert_std3 brep_minkp_produce_dilate_conv_bsp_wp
#assert_std3 brep_minkp_store_checked_plane_wp
#assert_std3 brep_minkp_make_edge_chamfer_plane_wp
#assert_std3 brep_minkp_make_corner_chamfer_plane_wp
#assert_std3 brep_minkp_produce_chamfer_bsp_wp
#assert_std3 brep_minkp_produce_shell_bsp_wp
#assert_std3 brep_minkp_check_pt_in_eroded_wp
#assert_std3 brep_minkp_check_shell_cavity_sep_wp
#assert_std3 brepMinkowskiProdEnv
#assert_std3 brepMinkowskiProdSegCert
#assert_std3 brepMinkowskiProdMod_checkAcyclic
#assert_std3 brepMinkowskiProd_allFns_wf
#assert_std3 brepMinkowskiProdSpecs_sigs
#assert_std3 brepMinkowskiProdMod_ok
#assert_std3 brepMinkowskiProdUnit

end LeanQbe.T.Examples.BRep.Proofs
