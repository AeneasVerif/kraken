/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.HelixSweep
public import LeanQbe.T.Examples.BRep.Spec.HelixSweep
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepMath
public import LeanQbe.T.Examples.BRep.Proofs.HelixSweepCoreWp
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
# FrameCalc V2.10 Sweep, Twist, & Assembly Helper WP Proofs (`10`, `12`, `14`, `15`)
  (`BRep/Proofs/HelixSweepWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) Tier-1 total-correctness
WP proofs for Functions `10`, `12`, `14`, `15`:
10. `hxs_sweep_col_wp`
12. `hxs_twist_pt_wp`
14. `hxs_check_patch_aabb_wp`
15. `hxs_check_seam_wp`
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
open LeanQbe.T.Examples.BRep.Src.HelixSweep
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Reusable Frame & Bounds Helpers -/

private theorem hxs_frame_twistSpec {P R : Mem 64 → Prop} {p : BitVec 64} {t : HxsTwistSpecModel}
  {m : Mem 64} (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → HxsTwistSpecRoAt p t mR) :
  HxsTwistSpecRoAt p t m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have hEq : (Eq m2 ⋆ P) m := by
    have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩; fperm h1
  rcases hR m2 hm2 with ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    l0, l1, l2, l3, l4, l5, l6, l7, l8, l9, l10, l11, l12⟩,
    b1, b2, b3, b4, m0, m1', m2', m3⟩
  exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13,
    loadVal_frame hEq l0, loadVal_frame hEq l1, loadVal_frame hEq l2, loadVal_frame hEq l3,
    loadVal_frame hEq l4, loadVal_frame hEq l5, loadVal_frame hEq l6, loadVal_frame hEq l7,
    loadVal_frame hEq l8, loadVal_frame hEq l9, loadVal_frame hEq l10, loadVal_frame hEq l11,
    loadVal_frame hEq l12⟩,
    b1, b2, b3, b4, loadVal_frame hEq m0, loadVal_frame hEq m1',
    loadVal_frame hEq m2', loadVal_frame hEq m3⟩

private theorem hxs_bv64_and1_wp (q : Nat) :
  BitVec.ofNat 64 q &&& 1#64 = BitVec.ofNat 64 (q % 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  have h2 : (2 ^ 1 : Nat) = 2 := rfl
  have hlt : q % 2 < 2 ^ 64 := Nat.lt_trans (Nat.mod_lt q (by decide : 0 < 2)) (by decide)
  rw [h2, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.mod_eq_of_lt hlt]

private theorem hxs_sweep_pt_mul_in64 {s : HxsSpecModel} (hs : HxsSpecValid s) {q i : Nat}
  (hq : (q : Int) < s.nQuarters) (hi : i < 4) {wr wz wp : Int}
  (hpp : HxsProfPtValid s wr wz wp) :
  let pt := hxsHelixPt s q i wr wz wp
  let m := hxsBasisMul12 q i * hxsWpMul12 wp
  hxsInI64 (pt.wx * m) ∧ hxsInI64 (pt.wy * m) ∧ hxsInI64 (pt.wz * m) := by
  have hpb := hxs_helixPt_inI64 hs hq hi hpp
  have hm1 : -4 ≤ hxsBasisMul12 q i ∧ hxsBasisMul12 q i ≤ 4 := by
    by_cases hev : (q % 2 == 0) = true
    · dsimp only [hxsBasisMul12]; simp only [hev, ↓reduceIte]
      match i, hi with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
    · have hodd : (q % 2 == 0) = false := Bool.eq_false_iff.mpr hev
      dsimp only [hxsBasisMul12]; simp only [hodd, ↓reduceIte, Bool.false_eq_true]
      match i, hi with | 0, _ => decide | 1, _ => decide | 2, _ => decide | 3, _ => decide
  have hm2 : -12 ≤ hxsWpMul12 wp ∧ hxsWpMul12 wp ≤ 12 := by
    rcases hpp.1 with rfl | rfl | rfl | rfl | rfl <;> decide
  have hm := hxs_in_range_prod hm1 hm2
  exact ⟨hxs_in64_of_bound (hxs_in_range_prod hpb.2.2.2.2.1 hm) (by decide),
    hxs_in64_of_bound (hxs_in_range_prod hpb.2.2.2.2.2.1 hm) (by decide),
    hxs_in64_of_bound (hxs_in_range_prod hpb.2.2.2.2.2.2 hm) (by decide)⟩

public theorem hxs_twistPt_inI64 {t : HxsTwistSpecModel} (ht : HxsTwistSpecValid t)
  {k : Nat} (hk : k < 3) {px py : Int} (hpx : hxsInCoordBound px) (hpy : hxsInCoordBound py) :
  let pt := hxsTwistPt t k px py
  let d2 := t.twistDen * t.twistDen
  let d2a2 := d2 + t.twistNum * t.twistNum
  let mul := if k = 2 then d2 else d2a2
  hxsInI64 pt.wx ∧ hxsInI64 pt.wy ∧ hxsInI64 pt.wz ∧ hxsInI64 pt.w ∧
  hxsInI64 (pt.wx * mul) ∧ hxsInI64 (pt.wy * mul) ∧ hxsInI64 (pt.wz * mul) := by
  rcases ht with ⟨⟨hs1, hs2, hox, hoy, hoz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz, _⟩,
    hzb, hh1, hh2, hd1, hd2, ha1, ha2⟩
  have hd2B := hxs_in_range_prod (a := t.twistDen) (b := t.twistDen) (A := 16) (B := 16)
    (by omega) (by omega)
  have ha2B := hxs_in_range_prod (a := t.twistNum) (b := t.twistNum) (A := 16) (B := 16)
    (by omega) (by omega)
  have hdaB := hxs_in_range_prod (a := t.twistDen) (b := t.twistNum) (A := 16) (B := 16)
    (by omega) (by omega)
  have hmulB : -(512 : Int) ≤ (if k = 2 then t.twistDen * t.twistDen
    else t.twistDen * t.twistDen + t.twistNum * t.twistNum) ∧
    (if k = 2 then t.twistDen * t.twistDen
      else t.twistDen * t.twistDen + t.twistNum * t.twistNum) ≤ 512 := by
    split <;> omega
  have hDone : ∀ wk ck sk zfk : Int,
    -1024 ≤ wk ∧ wk ≤ 1024 → -1024 ≤ ck ∧ ck ≤ 1024 →
    -1024 ≤ sk ∧ sk ≤ 1024 → -1024 ≤ zfk ∧ zfk ≤ 1024 →
    let rx := ck * px - sk * py
    let ry := sk * px + ck * py
    let zc := wk * t.zBase + zfk * t.height
    let wOut := wk * t.frame.frameScale
    let bx := wOut * t.frame.ox + rx * t.frame.ux + ry * t.frame.vx + zc * t.frame.wx
    let by_ := wOut * t.frame.oy + rx * t.frame.uy + ry * t.frame.vy + zc * t.frame.wy
    let bz := wOut * t.frame.oz + rx * t.frame.uz + ry * t.frame.vz + zc * t.frame.wz
    let mul := if k = 2 then t.twistDen * t.twistDen
      else t.twistDen * t.twistDen + t.twistNum * t.twistNum
    hxsInI64 bx ∧ hxsInI64 by_ ∧ hxsInI64 bz ∧ hxsInI64 wOut ∧
    hxsInI64 (bx * mul) ∧ hxsInI64 (by_ * mul) ∧ hxsInI64 (bz * mul) := by
    intro wk ck sk zfk hwk hck hsk hzfk
    have hwB := hxs_in_range_prod hwk (b := t.frame.frameScale) (A := 1024) (B := 1024) (by omega)
    have hrxB : -(33554432 : Int) ≤ ck * px - sk * py ∧ ck * px - sk * py ≤ 33554432 := by
      have p1 := hxs_in_range_prod hck hpx; have p2 := hxs_in_range_prod hsk hpy; omega
    have hryB : -(33554432 : Int) ≤ sk * px + ck * py ∧ sk * px + ck * py ≤ 33554432 := by
      have p1 := hxs_in_range_prod hsk hpx; have p2 := hxs_in_range_prod hck hpy; omega
    have hzcB : -(33554432 : Int) ≤ wk * t.zBase + zfk * t.height ∧
      wk * t.zBase + zfk * t.height ≤ 33554432 := by
      have p1 := hxs_in_range_prod hwk hzb
      have p2 := hxs_in_range_prod hzfk (b := t.height) (B := 16384) (by omega); omega
    have hax : ∀ o ux vx wx : Int, hxsInCoordBound o → hxsInAxisBound ux →
      hxsInAxisBound vx → hxsInAxisBound wx →
      -1000000000000 ≤ wk * t.frame.frameScale * o + (ck * px - sk * py) * ux +
        (sk * px + ck * py) * vx + (wk * t.zBase + zfk * t.height) * wx ∧
      wk * t.frame.frameScale * o + (ck * px - sk * py) * ux +
        (sk * px + ck * py) * vx + (wk * t.zBase + zfk * t.height) * wx ≤ 1000000000000 := by
      intro o ux vx wx ho huxB hvxB hwxB
      have t0 := hxs_in_range_prod hwB ho
      have t1 := hxs_in_range_prod hrxB huxB
      have t2 := hxs_in_range_prod hryB hvxB
      have t3 := hxs_in_range_prod hzcB hwxB
      omega
    have hx := hax _ _ _ _ hox hux hvx hwx
    have hy := hax _ _ _ _ hoy huy hvy hwy
    have hz := hax _ _ _ _ hoz huz hvz hwz
    exact ⟨hxs_in64_of_bound hx (by decide), hxs_in64_of_bound hy (by decide),
      hxs_in64_of_bound hz (by decide), hxs_in64_of_bound hwB (by decide),
      hxs_in64_of_bound (hxs_in_range_prod hx hmulB) (by decide),
      hxs_in64_of_bound (hxs_in_range_prod hy hmulB) (by decide),
      hxs_in64_of_bound (hxs_in_range_prod hz hmulB) (by decide)⟩
  have h2d2 : -(1024 : Int) ≤ 2 * (t.twistDen * t.twistDen) ∧
    2 * (t.twistDen * t.twistDen) ≤ 1024 := by omega
  have h2da : -(1024 : Int) ≤ 2 * (t.twistDen * t.twistNum) ∧
    2 * (t.twistDen * t.twistNum) ≤ 1024 := by omega
  have h4da : -(1024 : Int) ≤ 4 * (t.twistDen * t.twistNum) ∧
    4 * (t.twistDen * t.twistNum) ≤ 1024 := by omega
  have h2p : -(1024 : Int) ≤ 2 * (t.twistDen * t.twistDen + t.twistNum * t.twistNum) ∧
    2 * (t.twistDen * t.twistDen + t.twistNum * t.twistNum) ≤ 1024 := by omega
  have h2m : -(1024 : Int) ≤ 2 * (t.twistDen * t.twistDen - t.twistNum * t.twistNum) ∧
    2 * (t.twistDen * t.twistDen - t.twistNum * t.twistNum) ≤ 1024 := by omega
  have h0B : -(1024 : Int) ≤ 0 ∧ (0 : Int) ≤ 1024 := by decide
  have hd2_1024 : -(1024 : Int) ≤ t.twistDen * t.twistDen ∧ t.twistDen * t.twistDen ≤ 1024 := by
    omega
  match k, hk with
  | 0, _ => exact hDone _ _ _ _ h2d2 h2d2 h0B h0B
  | 1, _ => exact hDone _ _ _ _ h2d2 h2d2 h2da hd2_1024
  | 2, _ => exact hDone _ _ _ _ h2p h2m h4da h2p

/-! ## 2. Function 10 (`brep_hxs_sweep_col`) -/

private noncomputable def hxsColBox (s : HxsSpecModel) (q : Nat) (wr wz wp : Int) (isFirst : Bool)
  (b0 : HxsBox3Model) : Nat → HxsBox3Model
  | 0 => b0
  | 1 =>
    let mj := hxsWpMul12 wp
    let p0 := hxsHelixPt s q 0 wr wz wp
    if isFirst then hxsBoxInit p0 (hxsBasisMul12 q 0 * mj) b0.scaleDen
    else hxsBoxStep b0 p0 (hxsBasisMul12 q 0 * mj)
  | k + 1 => hxsBoxStep (hxsColBox s q wr wz wp isFirst b0 k)
    (hxsHelixPt s q k wr wz wp) (hxsBasisMul12 q k * hxsWpMul12 wp)

private noncomputable def hxsColBoxMem (pPtr : BitVec 64) (s : HxsSpecModel) (q : Nat)
  (wr wz wp : Int) (isFirst : Bool) (b0 : HxsBox3Model) : Nat → Mem 64 → Prop
  | 0 => if isFirst then HxsWord64Slots (pPtr + 384#64) 6 else HxsBox3BoundsAt (pPtr + 384#64) b0
  | k => HxsBox3BoundsAt (pPtr + 384#64) (hxsColBox s q wr wz wp isFirst b0 k)

private noncomputable def hxsColLoopMem (pPtr : BitVec 64) (j : Nat) (s : HxsSpecModel) (q : Nat)
  (wr wz wp : Int) (isFirst : Bool) (b0 : HxsBox3Model) (R : Mem 64 → Prop) :
  Nat → Mem 64 → Prop
  | 0 =>
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * j)) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆
    hxsColBoxMem pPtr s q wr wz wp isFirst b0 0 ⋆ R
  | 1 =>
    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆
    hxsColBoxMem pPtr s q wr wz wp isFirst b0 1 ⋆ R
  | 2 =>
    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * (3 + j))) (hxsHelixPt s q 1 wr wz wp) ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆
    hxsColBoxMem pPtr s q wr wz wp isFirst b0 2 ⋆ R
  | 3 =>
    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * (3 + j))) (hxsHelixPt s q 1 wr wz wp) ⋆
    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * (6 + j))) (hxsHelixPt s q 2 wr wz wp) ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆
    hxsColBoxMem pPtr s q wr wz wp isFirst b0 3 ⋆ R
  | _ =>
    HxsColWrittenAt pPtr j s q wr wz wp ⋆
    hxsColBoxMem pPtr s q wr wz wp isFirst b0 4 ⋆ R

private theorem hxs_col_slots_to_init {pPtr : BitVec 64} {j : Nat} {wr wz wp : Int}
  {B R : Mem 64 → Prop} {m : Mem 64}
  (h : ((HxsColSlotsAt pPtr j wr wz wp ⋆ B) ⋆ R) m) :
  hxsInI64 wr ∧ hxsInI64 wz ∧ hxsInI64 wp ∧
  loadVal m i64 (pPtr + BitVec.ofNat 64 (32 * j)) = some (BitVec.ofInt 64 wr) ∧
  loadVal m i64 (pPtr + BitVec.ofNat 64 (32 * j) + 8#64) = some (BitVec.ofInt 64 wz) ∧
  loadVal m i64 (pPtr + BitVec.ofNat 64 (32 * j) + 24#64) = some (BitVec.ofInt 64 wp) ∧
  (HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * j)) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆ B ⋆ R) m := by
  let a0 := pPtr + BitVec.ofNat 64 (32 * j)
  obtain ⟨m12, mR, huR, hdjR, h12, hmR⟩ := sep_iff.mp h
  obtain ⟨m1, mB, huB, hdjB, ⟨hwr, hwz, hwp, hCS⟩, hmB⟩ := sep_iff.mp h12
  have hAll : ((cell64 a0 (BitVec.ofInt 64 wr) ⋆
    cell64 (a0 + 8#64) (BitVec.ofInt 64 wz) ⋆
    (fun m0 => ∃ w0 : BitVec 64, cell64 (a0 + 16#64) w0 m0) ⋆
    cell64 (a0 + 24#64) (BitVec.ofInt 64 wp)) ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆ B ⋆ R) m := by
    have h0 : ((_ ⋆ HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
      HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
      HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4) ⋆ B ⋆ R) m :=
      sep_iff.mpr ⟨m12, mR, huR, hdjR, sep_iff.mpr ⟨m1, mB, huB, hdjB, hCS, hmB⟩, hmR⟩
    fperm h0
  refine ⟨hwr, hwz, hwp,
    loadVal_cell64 (fperm% hAll : (cell64 a0 _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (a0 + 8#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hAll : (cell64 (a0 + 24#64) _ ⋆ _) m), ?_⟩
  have hw0 : ∀ (a v : BitVec 64) (P : Mem 64 → Prop) (mx : Mem 64),
    (cell64 a v ⋆ P) mx → ((fun m0 => ∃ w, cell64 a w m0) ⋆ P) mx :=
    fun _ v _ _ hx => hxs_sep_weaken_l hx fun _ c => ⟨v, c⟩
  have h1 := hw0 _ _ _ _ (fperm% hAll : (cell64 a0 _ ⋆ _) m)
  have h2 := hw0 _ _ _ _ (fperm% h1 : (cell64 (a0 + 8#64) _ ⋆ _) m)
  have h3 := hw0 _ _ _ _ (fperm% h2 : (cell64 (a0 + 24#64) _ ⋆ _) m)
  simp only [HxsWord64Slots, a0, BitVec.add_assoc,
    show (8#64 : BitVec 64) + 8#64 = 16#64 from rfl,
    show (16#64 : BitVec 64) + 8#64 = 24#64 from rfl] at h3 ⊢
  fperm h3

/-- 10. `brep_hxs_sweep_col`: emit one `v`-column (`i = 0..3`) of a degree-`(3, 2)` patch. -/
public theorem hxs_sweep_col_wp (Γ : Env)
  (hWpMul : Γ.Has "brep_hxs_wp_mul12" hxsWpMul12Spec)
  (hHelixPt : Γ.Has "brep_hxs_helix_pt" hxsHelixPtSpec)
  (hMul12 : Γ.Has "brep_hxs_basis_mul12" hxsBasisMul12Spec)
  (hAabb : Γ.Has "brep_hxs_aabb_update" hxsAabbUpdateSpec) :
  ∀ xs m Q X, hxsSweepColSpec xs m Q X → Func.wp Γ brep_hxs_sweep_col.body xs m Q X := by
  dsimp only [brep_hxs_sweep_col, hxsSweepColSpec]
  rintro ⟨sPtr, qBv, jBv, pPtr, ⟨⟩⟩ m Q X
    ⟨s, q, j, wr, wz, wp, R, rfl, rfl, hSpec, hqLt, hjLt, hProf, hRo, hCase⟩
  have hRun : ∀ (isFirst : Bool) (b0 : HxsBox3Model),
    (isFirst = true ↔ j = 0) →
    (isFirst = true → b0.scaleDen = 1) →
    ((HxsColSlotsAt pPtr j wr wz wp ⋆
      hxsColBoxMem pPtr s q wr wz wp isFirst b0 0) ⋆ R) m →
    (∀ m', ((HxsColWrittenAt pPtr j s q wr wz wp ⋆
      HxsBox3BoundsAt (pPtr + 384#64) (hxsBoxAfterCol s q wr wz wp isFirst b0)) ⋆ R) m' →
      Q (1#64, ()) m') →
    Func.wp Γ brep_hxs_sweep_col.body
      (sPtr, BitVec.ofNat 64 q, BitVec.ofNat 64 j, pPtr, ()) m Q X := by
    intro isFirst b0 hFstIff hSd1 hMem hQ
    have hHold : HxsHoldPost (∀ m',
      ((HxsColWrittenAt pPtr j s q wr wz wp ⋆
        HxsBox3BoundsAt (pPtr + 384#64) (hxsBoxAfterCol s q wr wz wp isFirst b0)) ⋆ R) m' →
      Q (1#64, ()) m') := ⟨hQ⟩
    clear hQ
    obtain ⟨hwrR, hwzR, hwpR, lwr, lwz, lwp, hInit⟩ := hxs_col_slots_to_init hMem
    have h32j : BitVec.ofNat 64 j * 32#64 = BitVec.ofNat 64 (32 * j) := by
      apply BitVec.eq_of_toNat_eq; simp; omega
    rw [← h32j] at lwr lwz lwp
    dsimp only [Func.wp, brep_hxs_sweep_col_body]
    sym =>
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lwr
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lwz
      fsteps_nogrp; ftactic => apply hxs_wp_load64 lwp
      fsteps_nogrp
      ftactic =>
        apply wp_call_of_spec; apply hWpMul
        dsimp only [vals, Arg.val, hxsWpMul12Spec]
        refine ⟨wp, hwpR, rfl, ?_⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            floop_inv
              (inv := fun (iBv, ()) ml =>
               iBv.toNat ≤ 4 ∧ hxsColLoopMem pPtr j s q wr wz wp isFirst b0 R iBv.toNat ml)
              (μ := fun (iBv, ()) => 4 - iBv.toNat)
            · fjump; exact ⟨by decide, hInit⟩
            rename_i ml hIH hILe hLoopM
            sym =>
              fsteps_nogrp
              · ftactic =>
                have hiLt : iBv.toNat < 4 := by
                 change iBv.toNat < (4#64 : BitVec 64).toNat at hc
                 have h4 : (4#64 : BitVec 64).toNat = 4 := rfl; omega
                have hPrep : ∃ (iv : Nat) (hi : iv < 4) (slotPtr : BitVec 64)
                 (Rrest : Mem 64 → Prop),
                 iBv = BitVec.ofNat 64 iv ∧
                 pPtr + (iBv * 3#64 + BitVec.ofNat 64 j) * 32#64 = slotPtr ∧
                 (HxsWord64Slots slotPtr 4 ⋆
                  (hxsColBoxMem pPtr s q wr wz wp isFirst b0 iv ⋆ Rrest)) ml ∧
                 (∀ mR, Rrest mR → HxsSpecRoAt sPtr s mR) ∧
                 (∀ m3,
                  (HxsCtrlPtAt slotPtr (hxsHelixPt s q iv wr wz wp) ⋆
                   hxsColBoxMem pPtr s q wr wz wp isFirst b0 (iv + 1) ⋆ Rrest) m3 →
                  hxsColLoopMem pPtr j s q wr wz wp isFirst b0 R (iv + 1) m3) := by
                 have hIdx : ∀ iv : Nat, iv < 4 →
                  (BitVec.ofNat 64 iv * 3#64 + BitVec.ofNat 64 j) * 32#64 =
                   BitVec.ofNat 64 (32 * (3 * iv + j)) := fun iv hiv => by
                  apply BitVec.eq_of_toNat_eq; simp; omega
                 have hICases : iBv.toNat = 0 ∨ iBv.toNat = 1 ∨ iBv.toNat = 2 ∨
                  iBv.toNat = 3 := by omega
                 rcases hICases with hi0 | hi1 | hi2 | hi3
                 · rw [hi0] at hLoopM; simp only [hxsColLoopMem] at hLoopM
                   exact ⟨0, by omega, pPtr + BitVec.ofNat 64 (32 * j),
                    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (3 + j))) 4 ⋆
                    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
                    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆ R,
                    BitVec.eq_of_toNat_eq hi0,
                    by rw [BitVec.eq_of_toNat_eq (x := iBv) (y := 0#64) hi0,
                      hIdx 0 (by omega)]; simp,
                    by fperm hLoopM,
                    fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) hRo,
                    fun m3 h3 => by simp only [hxsColLoopMem]; fperm h3⟩
                 · rw [hi1] at hLoopM; simp only [hxsColLoopMem] at hLoopM
                   exact ⟨1, by omega, pPtr + BitVec.ofNat 64 (32 * (3 + j)),
                    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
                    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (6 + j))) 4 ⋆
                    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆ R,
                    BitVec.eq_of_toNat_eq hi1,
                    by rw [BitVec.eq_of_toNat_eq (x := iBv) (y := 1#64) hi1, hIdx 1 (by omega)],
                    by fperm hLoopM,
                    fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) hRo,
                    fun m3 h3 => by simp only [hxsColLoopMem]; fperm h3⟩
                 · rw [hi2] at hLoopM; simp only [hxsColLoopMem] at hLoopM
                   exact ⟨2, by omega, pPtr + BitVec.ofNat 64 (32 * (6 + j)),
                    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
                    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * (3 +
                      j))) (hxsHelixPt s q 1 wr wz wp) ⋆
                    HxsWord64Slots (pPtr + BitVec.ofNat 64 (32 * (9 + j))) 4 ⋆ R,
                    BitVec.eq_of_toNat_eq hi2,
                    by rw [BitVec.eq_of_toNat_eq (x := iBv) (y := 2#64) hi2, hIdx 2 (by omega)],
                    by fperm hLoopM,
                    fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) hRo,
                    fun m3 h3 => by simp only [hxsColLoopMem]; fperm h3⟩
                 · rw [hi3] at hLoopM; simp only [hxsColLoopMem] at hLoopM
                   exact ⟨3, by omega, pPtr + BitVec.ofNat 64 (32 * (9 + j)),
                    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * j)) (hxsHelixPt s q 0 wr wz wp) ⋆
                    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * (3 +
                      j))) (hxsHelixPt s q 1 wr wz wp) ⋆
                    HxsCtrlPtAt (pPtr + BitVec.ofNat 64 (32 * (6 +
                     j))) (hxsHelixPt s q 2 wr wz wp) ⋆ R,
                    BitVec.eq_of_toNat_eq hi3,
                    by rw [BitVec.eq_of_toNat_eq (x := iBv) (y := 3#64) hi3, hIdx 3 (by omega)],
                    by fperm hLoopM,
                    fun mR hmR => hxs_frame_spec (fperm% hmR : (_ ⋆ R) mR) hRo,
                    fun m3 h3 => by simp only [hxsColLoopMem, HxsColWrittenAt]; fperm h3⟩
                obtain ⟨iv, hi, slotPtr, Rrest, hEqI, hAddr, hSl, hRoR, hClose⟩ := hPrep
                subst hEqI; subst hAddr
                obtain ⟨w0, w1, w2, w3, hCs⟩ := hxs_word64Slots_unpack4 hSl
                sym =>
                 fsteps_nogrp
                 ftactic =>
                  rename_i mSeed hmSeed
                  apply wp_call_of_spec; apply hHelixPt
                  dsimp only [vals, Arg.val, hxsHelixPtSpec]
                  refine ⟨s, q, iv, wr, wz, wp,
                   hxsColBoxMem pPtr s q wr wz wp isFirst b0 iv ⋆ Rrest,
                   rfl, rfl, hSpec, hqLt, hi, hProf, ?_,
                   fun mR hmR => hxs_frame_spec hmR hRoR,
                   fun m2 hAfterPt => ?_⟩
                  · have hC4 : ((cell64 (pPtr + (BitVec.ofNat 64 iv * 3#64 +
                    BitVec.ofNat 64 j) * 32#64)
                    (BitVec.ofInt 64 wr) ⋆
                    cell64 (pPtr + (BitVec.ofNat 64 iv * 3#64 + BitVec.ofNat 64 j) * 32#64 + 8#64)
                     (BitVec.ofInt 64 wz) ⋆
                    cell64 (pPtr + (BitVec.ofNat 64 iv * 3#64 + BitVec.ofNat 64 j) * 32#64 + 16#64)
                     (BitVec.ofInt 64 0) ⋆
                    cell64 (pPtr + (BitVec.ofNat 64 iv * 3#64 + BitVec.ofNat 64 j) * 32#64 + 24#64)
                     (BitVec.ofInt 64 wp)) ⋆
                    (hxsColBoxMem pPtr s q wr wz wp isFirst b0 iv ⋆ Rrest)) mSeed := by
                      fperm hmSeed
                    exact hxs_sep_weaken_l hC4 fun m0 hm0 =>
                     ⟨hwrR, hwzR, by dsimp only; unfold hxsInI64; omega, hwpR, hm0⟩
                  · sym =>
                    fsteps_nogrp
                    ftactic =>
                     apply wp_call_of_spec; apply hMul12
                     dsimp only [vals, Arg.val, hxsBasisMul12Spec]
                     refine ⟨q, iv, hxs_bv64_and1_wp q, rfl, hi, ?_⟩
                     sym =>
                      fsteps_nogrp
                      ftactic =>
                       apply wp_join_state (α := Unit)
                        (proj := fun _ => (if isFirst = true ∧ iv = 0 then 1#64 else 0#64, ()))
                        (Inv := fun _ m' => m2 = m')
                       · rintro _ _ _ rfl
                         sym =>
                          fsteps_nogrp
                          ftactic =>
                           apply wp_call_of_spec; apply hAabb
                           dsimp only [vals, Arg.val, hxsAabbUpdateSpec]
                           have hMbd := hxs_sweep_pt_mul_in64 hSpec hqLt hi hProf
                           refine ⟨hxsHelixPt s q iv wr wz wp,
                            hxsBasisMul12 q iv * hxsWpMul12 wp,
                            HxsCtrlPtAt (pPtr + (BitVec.ofNat 64 iv * 3#64 +
                             BitVec.ofNat 64 j) * 32#64)
                             (hxsHelixPt s q iv wr wz wp) ⋆ Rrest,
                            by rw [hxs_bv64_ofInt_mul], hMbd.1, hMbd.2.1, hMbd.2.2,
                            fun mR hmR => hxs_frame_ctrlPt
                             (fperm% hmR : (Rrest ⋆ HxsCtrlPtAt _ _) mR)
                             (fun _ hpt => hxs_ctrlPtAt_to_ro hpt), ?_⟩
                           have h384 : (384 : BitVec 64) = 384#64 := rfl
                           match iv, hi with
                           | 0, _ =>
                            cases isFirst with
                            | true =>
                             left
                             refine ⟨by decide, by
                               rw [h384]; simp only [hxsColBoxMem, ↓reduceIte] at hAfterPt
                               fperm hAfterPt, fun m3 hBox3 => ?_⟩
                             sym =>
                              fsteps_nogrp
                              · ftactic => decide
                              · ftactic =>
                                rw [h384] at hBox3
                                exact hClose m3 (by
                                 change (HxsCtrlPtAt _ _ ⋆
                                  HxsBox3BoundsAt _ (hxsColBox s q wr wz wp true b0 1) ⋆ Rrest) m3
                                 simp only [hxsColBox, ↓reduceIte, hSd1 rfl]; fperm hBox3)
                            | false =>
                             right
                             refine ⟨b0, by decide, by
                               rw [h384]
                               simp only [hxsColBoxMem, Bool.false_eq_true, ↓reduceIte] at hAfterPt
                               fperm hAfterPt, fun m3 hBox3 => ?_⟩
                             sym =>
                              fsteps_nogrp
                              · ftactic => decide
                              · ftactic =>
                                rw [h384] at hBox3
                                exact hClose m3 (by
                                 change (HxsCtrlPtAt _ _ ⋆
                                  HxsBox3BoundsAt _ (hxsColBox s q wr wz wp false b0 1) ⋆ Rrest) m3
                                 simp only [hxsColBox, Bool.false_eq_true, ↓reduceIte]; fperm hBox3)
                           | 1, _ =>
                            right; refine ⟨hxsColBox s q wr wz wp isFirst b0 1, by simp, by
                             rw [h384]; simp only [hxsColBoxMem] at hAfterPt;
                             fperm hAfterPt, fun m3 hBox3 => ?_⟩
                            sym =>
                             fsteps_nogrp
                             · ftactic => decide
                             · ftactic =>
                               rw [h384] at hBox3
                               exact hClose m3 (by simp only [hxsColBoxMem, hxsColBox]; fperm hBox3)
                           | 2, _ =>
                            right; refine ⟨hxsColBox s q wr wz wp isFirst b0 2, by simp, by
                             rw [h384]; simp only [hxsColBoxMem] at hAfterPt;
                             fperm hAfterPt, fun m3 hBox3 => ?_⟩
                            sym =>
                             fsteps_nogrp
                             · ftactic => decide
                             · ftactic =>
                               rw [h384] at hBox3
                               exact hClose m3 (by simp only [hxsColBoxMem, hxsColBox]; fperm hBox3)
                           | 3, _ =>
                            right; refine ⟨hxsColBox s q wr wz wp isFirst b0 3, by simp, by
                             rw [h384]; simp only [hxsColBoxMem] at hAfterPt;
                             fperm hAfterPt, fun m3 hBox3 => ?_⟩
                            sym =>
                             fsteps_nogrp
                             · ftactic => decide
                             · ftactic =>
                               rw [h384] at hBox3
                               exact hClose m3 (by simp only [hxsColBoxMem, hxsColBox]; fperm hBox3)
                       · intro Jf hJf
                         have hJf' := hJf () m2 rfl
                         have hI0 : iv = 0 ∨ iv = 1 ∨ iv = 2 ∨ iv = 3 := by omega
                         clear hSpec hProf hCs hAfterPt hRo hRoR hClose hIH hLoopM hHold
                         cases isFirst with
                         | true =>
                          have hJz : j = 0 := hFstIff.mp rfl
                          subst hJz
                          rcases hI0 with rfl | rfl | rfl | rfl <;>
                           (sym => fsteps; ftactic => simpa using hJf')
                         | false =>
                          have hJnz : j ≠ 0 := mt hFstIff.mpr (by decide)
                          have hJ12 : j = 1 ∨ j = 2 := by omega
                          rcases hJ12 with rfl | rfl <;>
                           rcases hI0 with rfl | rfl | rfl | rfl <;>
                           (sym => fsteps; ftactic => simpa using hJf')
              · ftactic =>
                have hi4 : iBv.toNat = 4 := by
                 change ¬ iBv.toNat < (4#64 : BitVec 64).toNat at hc
                 have h4 : (4#64 : BitVec 64).toNat = 4 := rfl; omega
                rw [hi4] at hLoopM; simp only [hxsColLoopMem, hxsColBoxMem, hxsColBox] at hLoopM
                exact hHold.val _ (by simp only [hxsBoxAfterCol]; fperm hLoopM)
  rcases hCase with ⟨rfl, hMem, hQ⟩ | ⟨b0, hj12, hMem, hQ⟩
  · exact hRun true
      { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0, scaleDen := 1 }
      ⟨fun _ => rfl, fun _ => rfl⟩ (fun _ => rfl)
      (by simp only [hxsColBoxMem, ↓reduceIte]; exact hMem) hQ
  · exact hRun false b0 ⟨fun h => absurd h (by decide), fun h => by omega⟩
      (fun h => absurd h (by decide))
      (by simp only [hxsColBoxMem, Bool.false_eq_true, ↓reduceIte]; exact hMem) hQ

/-! ## 3. Function 12 (`brep_hxs_twist_pt`) -/

private noncomputable def hxsTwistBasis (t : HxsTwistSpecModel) (k : Nat) :
  Int × Int × Int × Int :=
  let d2 := t.twistDen * t.twistDen
  let a2 := t.twistNum * t.twistNum
  let da := t.twistDen * t.twistNum
  match k with
  | 0 => (2 * d2, 2 * d2, 0, 0)
  | 1 => (2 * d2, 2 * d2, 2 * da, d2)
  | _ => (2 * (d2 + a2), 2 * (d2 - a2), 4 * da, 2 * (d2 + a2))

private theorem hxs_twistPt_eq_of_basis {t : HxsTwistSpecModel} {k : Nat} (hk : k < 3)
  {px py wk ck sk zfk : Int} (htb : hxsTwistBasis t k = (wk, ck, sk, zfk)) :
  hxsTwistPt t k px py =
    let rx := ck * px - sk * py
    let ry := sk * px + ck * py
    let zc := wk * t.zBase + zfk * t.height
    let wOut := wk * t.frame.frameScale
    { wx := wOut * t.frame.ox + rx * t.frame.ux + ry * t.frame.vx + zc * t.frame.wx
      wy := wOut * t.frame.oy + rx * t.frame.uy + ry * t.frame.vy + zc * t.frame.wy
      wz := wOut * t.frame.oz + rx * t.frame.uz + ry * t.frame.vz + zc * t.frame.wz
      w := wOut } := by
  have hK3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
  rcases hK3 with rfl | rfl | rfl <;>
    (unfold hxsTwistBasis at htb; simp only at htb; cases htb; rfl)

/-- 12. `brep_hxs_twist_pt`: exact degree-`(2, 1)` rational `SO(2)` twist control-point emitter. -/
public theorem hxs_twist_pt_wp (Γ : Env) :
  ∀ xs m Q X, hxsTwistPtSpec xs m Q X → Func.wp Γ brep_hxs_twist_pt.body xs m Q X := by
  dsimp only [brep_hxs_twist_pt, hxsTwistPtSpec]
  rintro ⟨tPtr, kBv, pxBv, pyBv, ptPtr, ⟨⟩⟩ m Q X
    ⟨t, k, px, py, R, rfl, rfl, rfl, hTw, hkLt, hpxB, hpyB, hMem, hRo, hQ⟩
  have hHold : HxsHoldPost (∀ m',
    (HxsCtrlPtAt ptPtr (hxsTwistPt t k px py) ⋆ R) m' → Q (1#64, ()) m') := ⟨hQ⟩
  clear hQ
  have hTwM := hxs_frame_twistSpec hMem hRo
  have hPtBdH : HxsHoldPost (hxsInI64 (hxsTwistPt t k px py).wx ∧
    hxsInI64 (hxsTwistPt t k px py).wy ∧ hxsInI64 (hxsTwistPt t k px py).wz ∧
    hxsInI64 (hxsTwistPt t k px py).w) := by
    have h := hxs_twistPt_inI64 hTw hkLt hpxB hpyB
    exact ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩⟩
  have hMemH : HxsHoldPost ((HxsWord64Slots ptPtr 4 ⋆ R) m) := ⟨hMem⟩
  clear hMem
  rcases hTwM with ⟨⟨_, _, _, _, _, _, _, _, _, _, _, _, _,
    lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, ls⟩,
    _, _, _, _, lzb, lh, la, ld⟩
  generalize htb : hxsTwistBasis t k = tbV
  rcases tbV with ⟨wk, ck, sk, zfk⟩
  have hEqPtH : HxsHoldPost (hxsTwistPt t k px py =
    let rx := ck * px - sk * py
    let ry := sk * px + ck * py
    let zc := wk * t.zBase + zfk * t.height
    let wOut := wk * t.frame.frameScale
    { wx := wOut * t.frame.ox + rx * t.frame.ux + ry * t.frame.vx + zc * t.frame.wx
      wy := wOut * t.frame.oy + rx * t.frame.uy + ry * t.frame.vy + zc * t.frame.wy
      wz := wOut * t.frame.oz + rx * t.frame.uz + ry * t.frame.vz + zc * t.frame.wz
      w := wOut }) := ⟨hxs_twistPt_eq_of_basis hkLt htb⟩
  dsimp only [Func.wp, brep_hxs_twist_pt_body]
  sym =>
    fsteps_nogrp; ftactic => apply hxs_wp_load64 ld
    fsteps_nogrp; ftactic => apply hxs_wp_load64 la
    fsteps_nogrp
    ftactic =>
      apply wp_join_state (α := Unit)
        (proj := fun _ => (BitVec.ofInt 64 wk, BitVec.ofInt 64 ck,
          BitVec.ofInt 64 sk, BitVec.ofInt 64 zfk, ()))
        (Inv := fun _ ml => m = ml)
      · rintro _ _ _ rfl
        clear htb hTw hkLt hpxB hpyB loy loz luy luz lvy lvz lwy lwz ld la
        sym =>
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lzb
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lh
          fsteps_nogrp; ftactic => apply hxs_wp_load64 ls
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lox
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lux
          fsteps_nogrp; ftactic => apply hxs_wp_load64 lvx
          fsteps_nogrp
          ftactic =>
            apply hxs_wp_load64 lwx
            obtain ⟨w0, w1, w2, w3, hCells⟩ := hxs_word64Slots_unpack4 hMemH.val
            clear hMemH lzb lh ls lox lux lvx lwx
            sym =>
              fsteps_nogrp
              ftactic =>
               rename_i m0 hm0
               have hT0 := hxs_frame_twistSpec (fperm% hm0 : (_ ⋆ R) m0) hRo
               have loy0 := hT0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               have luy0 := hT0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               have lvy0 := hT0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               have lwy0 := hT0.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
               have hm0H : HxsHoldPost _ := ⟨hm0⟩
               clear hm0 hT0 hCells
               sym =>
                fsteps_nogrp; ftactic => apply hxs_wp_load64 loy0
                fsteps_nogrp; ftactic => apply hxs_wp_load64 luy0
                fsteps_nogrp; ftactic => apply hxs_wp_load64 lvy0
                fsteps_nogrp
                ftactic =>
                 apply hxs_wp_load64 lwy0
                 have hm0 := hm0H.val
                 clear hm0H loy0 luy0 lvy0 lwy0
                 sym =>
                  fsteps_nogrp
                  ftactic =>
                   rename_i m1 hm1
                   have hT1 := hxs_frame_twistSpec (fperm% hm1 : (_ ⋆ R) m1) hRo
                   have loz1 := hT1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                   have luz1 := hT1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                   have lvz1 := hT1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                   have lwz1 := hT1.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                   have hm1H : HxsHoldPost _ := ⟨hm1⟩
                   clear hm1 hT1 hm0
                   sym =>
                    fsteps_nogrp; ftactic => apply hxs_wp_load64 loz1
                    fsteps_nogrp; ftactic => apply hxs_wp_load64 luz1
                    fsteps_nogrp; ftactic => apply hxs_wp_load64 lvz1
                    fsteps_nogrp
                    ftactic =>
                     apply hxs_wp_load64 lwz1
                     have hm1 := hm1H.val
                     clear hm1H loz1 luz1 lvz1 lwz1
                     sym =>
                      fsteps_nogrp
                      ftactic =>
                       rename_i m3 hm3
                       simp only [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add,
                        hxs_bv64_ofInt_sub] at hm3
                       have hC3 : ((cell64 ptPtr (BitVec.ofInt 64 (hxsTwistPt t k px py).wx) ⋆
                        cell64 (ptPtr + 8#64) (BitVec.ofInt 64 (hxsTwistPt t k px py).wy) ⋆
                        cell64 (ptPtr + 16#64) (BitVec.ofInt 64 (hxsTwistPt t k px py).wz) ⋆
                        cell64 (ptPtr + 24#64) (BitVec.ofInt 64 (hxsTwistPt t k px py).w)) ⋆
                        R) m3 := by
                        rw [hEqPtH.val]; fperm hm3
                       exact hHold.val m3 (hxs_sep_weaken_l hC3 fun m0 hm0 =>
                        ⟨hPtBdH.val.1, hPtBdH.val.2.1, hPtBdH.val.2.2.1,
                         hPtBdH.val.2.2.2, hm0⟩)
      · intro J hJ
        have hJ' := hJ () m rfl
        have hK3 : k = 0 ∨ k = 1 ∨ k = 2 := by omega
        clear hTw hkLt hpxB hpyB hPtBdH hEqPtH hMemH hRo hHold
        rcases hK3 with rfl | rfl | rfl <;>
          (unfold hxsTwistBasis at htb; simp only at htb; cases htb;
            sym => fsteps; ftactic =>
              simpa only [show (2 : BitVec 64) = BitVec.ofInt 64 2 from rfl,
               show (4 : BitVec 64) = BitVec.ofInt 64 4 from rfl,
               show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
               hxs_bv64_ofInt_mul, hxs_bv64_ofInt_add, hxs_bv64_ofInt_sub] using hJ')

/-! ## 4. Functions 14 & 15 (`brep_hxs_check_patch_aabb`, `brep_hxs_check_seam`) -/

/-- 14. `brep_hxs_check_patch_aabb`: verify patch AABB bounds, positive weights, & convex hull. -/
public theorem hxs_check_patch_aabb_wp (Γ : Env) :
  ∀ xs m Q X, hxsCheckPatchAabbSpec xs m Q X →
    Func.wp Γ brep_hxs_check_patch_aabb.body xs m Q X := by
  dsimp only [brep_hxs_check_patch_aabb, hxsCheckPatchAabbSpec]
  rintro ⟨pPtr, s0Bv, ⟨⟩⟩ m Q X ⟨tp, scale0, hRo, hs0Lo, hs0Hi, rfl, hQ⟩
  have hHold : HxsHoldPost (∀ rc, (rc = 1#64 ↔ HxsPatchAabbValid tp scale0) → Q (rc, ()) m) :=
    ⟨hQ⟩
  clear hQ
  have hF6 : HxsHoldPost (¬ HxsPatchAabbValid tp scale0 → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (hxs_fail6_iff hN)⟩
  rcases hRo with ⟨hlen12, _, _, _, _, _, hPtsRo,
    ⟨hxloR, hxhiR, hyloR, hyhiR, hzloR, hzhiR, hsdR, lxlo, lxhi, lylo, lyhi, lzlo, lzhi, lsd⟩,
    _, _, _, _, _⟩
  have hs0R : hxsInI64 scale0 := by unfold hxsInI64; omega
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 8#64 = 392#64 from rfl] at lxhi
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 16#64 = 400#64 from rfl] at lylo
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 24#64 = 408#64 from rfl] at lyhi
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 32#64 = 416#64 from rfl] at lzlo
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 40#64 = 424#64 from rfl] at lzhi
  rw [BitVec.add_assoc, show (384#64 : BitVec 64) + 48#64 = 432#64 from rfl] at lsd
  dsimp only [Func.wp, brep_hxs_check_patch_aabb_body]
  sym =>
    fsteps_nogrp; ftactic => apply hxs_wp_load64 lsd
    fsteps_nogrp
    · ftactic => exact hF6.val fun hv => hc (congrArg (BitVec.ofInt 64) hv.2.1)
    · ftactic =>
      have hSdEq : tp.aabb.scaleDen = scale0 := (hxs_bv64_ofInt_eq_iff hsdR hs0R).mp hc
      clear hc
      sym =>
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lxlo
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lxhi
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lylo
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lyhi
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lzlo
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lzhi
        fsteps_nogrp
        · ftactic => exact hF6.val fun hv =>
          hxs_bv64_shift_fail hxloR (B := 17592186044416) (by decide) hc hv.2.2.1
        · ftactic => exact hF6.val fun hv =>
          hxs_bv64_shift_fail hxhiR (B := 17592186044416) (by decide) hc hv.2.2.2.1
        · ftactic => exact hF6.val fun hv =>
          hxs_bv64_shift_fail hyloR (B := 17592186044416) (by decide) hc hv.2.2.2.2.1
        · ftactic => exact hF6.val fun hv =>
          hxs_bv64_shift_fail hyhiR (B := 17592186044416) (by decide) hc hv.2.2.2.2.2.1
        · ftactic => exact hF6.val fun hv =>
          hxs_bv64_shift_fail hzloR (B := 17592186044416) (by decide) hc hv.2.2.2.2.2.2.1
        · ftactic => exact hF6.val fun hv =>
          hxs_bv64_shift_fail hzhiR (B := 17592186044416) (by decide) hc hv.2.2.2.2.2.2.2.1
        · ftactic =>
          have hgt := (hxs_bv64_slt_iff hxhiR hxloR).mp hc
          exact hF6.val fun hv => by have := hv.2.2.2.2.2.2.2.2.1; omega
        · ftactic =>
          have hgt := (hxs_bv64_slt_iff hyhiR hyloR).mp hc
          exact hF6.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic =>
          have hgt := (hxs_bv64_slt_iff hzhiR hzloR).mp hc
          exact hF6.val fun hv => by have := hv.2.2.2.2.2.2.2.2.2.2.1; omega
        · ftactic =>
          rename_i bxlo bxhi bylo byhi bzlo bzhi hleX hleY
          have hXloB := hxs_bv64_shift_ok hxloR (B := 17592186044416) (by decide) bxlo
          have hXhiB := hxs_bv64_shift_ok hxhiR (B := 17592186044416) (by decide) bxhi
          have hYloB := hxs_bv64_shift_ok hyloR (B := 17592186044416) (by decide) bylo
          have hYhiB := hxs_bv64_shift_ok hyhiR (B := 17592186044416) (by decide) byhi
          have hZloB := hxs_bv64_shift_ok hzloR (B := 17592186044416) (by decide) bzlo
          have hZhiB := hxs_bv64_shift_ok hzhiR (B := 17592186044416) (by decide) bzhi
          have hLeX := (hxs_bv64_slt_false_iff hxhiR hxloR).mp hleX
          have hLeY := (hxs_bv64_slt_false_iff hyhiR hyloR).mp hleY
          have hLeZ := (hxs_bv64_slt_false_iff hzhiR hzloR).mp hc
          floop_inv
            (inv := fun (kBv, ()) ml =>
              ml = m ∧ kBv.toNat ≤ 12 ∧
              ∀ (i : Nat), i < kBv.toNat → ∀ (hi : i < tp.pts.length),
               HxsCtrlPtInBox (tp.pts[i]'hi) tp.aabb)
            (μ := fun (kBv, ()) => 12 - kBv.toNat)
          · fjump; exact ⟨rfl, by decide, fun _ hi _ => by simp at hi⟩
          rename_i hIH hKLe hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
              have hkLt : kBv.toNat < 12 := by
               change kBv.toNat < (12#64 : BitVec 64).toNat at hc
               have h12 : (12#64 : BitVec 64).toNat = 12 := rfl; omega
              let kv := kBv.toNat
              have h32k : kBv * 32#64 = BitVec.ofNat 64 (32 * kv) := by
               apply BitVec.eq_of_toNat_eq; simp [kv]; omega
              rcases hPtsRo kv (by omega) with ⟨hwxR, hwyR, hwzR, hwR, lpx, lpy, lpz, lpw⟩
              rw [← h32k] at lpx lpy lpz lpw
              sym =>
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lpx
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lpy
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lpz
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lpw
               fsteps_nogrp
               · ftactic =>
                 have h := (hxs_bv64_slt_imm_iff hwR 1 (by decide)).mp hc
                 exact hF6.val fun hv =>
                   by have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).1; omega
               · ftactic =>
                 have h := (hxs_bv64_imm_slt_iff hwR 147456 (by decide)).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.1; omega
               · ftactic => exact hF6.val fun hv =>
                 hxs_bv64_shift_fail hwxR (B :=
                 137438953472) (by decide) hc (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.1
               · ftactic => exact hF6.val fun hv =>
                 hxs_bv64_shift_fail hwyR (B :=
                 137438953472) (by decide) hc (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.1
               · ftactic => exact hF6.val fun hv =>
                 hxs_bv64_shift_fail hwzR (B :=
                 137438953472) (by decide) hc (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.1
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWxB := hxs_bv64_shift_ok hwxR (B := 137438953472) (by decide) bwx
                 have hWxsR := hxs_in64_of_bound (hxs_in_range_prod hWxB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hXloW := hxs_in64_of_bound (hxs_in_range_prod hXloB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at hc
                 have hgt := (hxs_bv64_slt_iff hWxsR hXloW).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.2.1
                   rw [hSdEq] at this; omega
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz _
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWxB := hxs_bv64_shift_ok hwxR (B := 137438953472) (by decide) bwx
                 have hWxsR := hxs_in64_of_bound (hxs_in_range_prod hWxB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hXhiW := hxs_in64_of_bound (hxs_in_range_prod hXhiB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at hc
                 have hgt := (hxs_bv64_slt_iff hXhiW hWxsR).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.2.2.1
                   rw [hSdEq] at this; omega
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz _ _
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWyB := hxs_bv64_shift_ok hwyR (B := 137438953472) (by decide) bwy
                 have hWysR := hxs_in64_of_bound (hxs_in_range_prod hWyB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hYloW := hxs_in64_of_bound (hxs_in_range_prod hYloB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at hc
                 have hgt := (hxs_bv64_slt_iff hWysR hYloW).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.2.2.2.1
                   rw [hSdEq] at this; omega
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz _ _ _
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWyB := hxs_bv64_shift_ok hwyR (B := 137438953472) (by decide) bwy
                 have hWysR := hxs_in64_of_bound (hxs_in_range_prod hWyB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hYhiW := hxs_in64_of_bound (hxs_in_range_prod hYhiB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at hc
                 have hgt := (hxs_bv64_slt_iff hYhiW hWysR).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.2.2.2.2.1
                   rw [hSdEq] at this; omega
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz _ _ _ _
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWzB := hxs_bv64_shift_ok hwzR (B := 137438953472) (by decide) bwz
                 have hWzsR := hxs_in64_of_bound (hxs_in_range_prod hWzB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hZloW := hxs_in64_of_bound (hxs_in_range_prod hZloB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at hc
                 have hgt := (hxs_bv64_slt_iff hWzsR hZloW).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.2.2.2.2.2.1
                   rw [hSdEq] at this; omega
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz _ _ _ _ _
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWzB := hxs_bv64_shift_ok hwzR (B := 137438953472) (by decide) bwz
                 have hWzsR := hxs_in64_of_bound (hxs_in_range_prod hWzB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hZhiW := hxs_in64_of_bound (hxs_in_range_prod hZhiB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at hc
                 have hgt := (hxs_bv64_slt_iff hZhiW hWzsR).mp hc
                 exact hF6.val fun hv => by
                   have := (hv.2.2.2.2.2.2.2.2.2.2.2 kv (by omega)).2.2.2.2.2.2.2.2.2.2
                   rw [hSdEq] at this; omega
               · ftactic =>
                 have hNext : (kBv + 1#64).toNat = kv + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                   Nat.mod_eq_of_lt (by omega)]
                 rw [show (1 : BitVec 64) = 1#64 from rfl, hNext]; omega
               · ftactic =>
                 rename_i hw1 hw2 bwx bwy bwz cx1 cx2 cy1 cy2 cz1
                 have hW1 := hxs_bv64_slt_imm_false hwR 1 (by decide) hw1
                 have hW2 := hxs_bv64_imm_slt_false hwR 147456 (by decide) hw2
                 have hWxB := hxs_bv64_shift_ok hwxR (B := 137438953472) (by decide) bwx
                 have hWyB := hxs_bv64_shift_ok hwyR (B := 137438953472) (by decide) bwy
                 have hWzB := hxs_bv64_shift_ok hwzR (B := 137438953472) (by decide) bwz
                 have hWxsR := hxs_in64_of_bound (hxs_in_range_prod hWxB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hWysR := hxs_in64_of_bound (hxs_in_range_prod hWyB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hWzsR := hxs_in64_of_bound (hxs_in_range_prod hWzB (b := scale0) (B :=
                  589824) (by omega)) (by decide)
                 have hXloW := hxs_in64_of_bound (hxs_in_range_prod hXloB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 have hXhiW := hxs_in64_of_bound (hxs_in_range_prod hXhiB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 have hYloW := hxs_in64_of_bound (hxs_in_range_prod hYloB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 have hYhiW := hxs_in64_of_bound (hxs_in_range_prod hYhiB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 have hZloW := hxs_in64_of_bound (hxs_in_range_prod hZloB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 have hZhiW := hxs_in64_of_bound (hxs_in_range_prod hZhiB (b :=
                  (tp.pts[kv]'(by omega)).w) (B := 147456) (by omega)) (by decide)
                 rw [hxs_bv64_ofInt_mul, hxs_bv64_ofInt_mul] at cx1 cx2 cy1 cy2 cz1 hc
                 have hCur : HxsCtrlPtInBox (tp.pts[kv]'(by omega)) tp.aabb := by
                  refine ⟨hW1, hW2, hWxB, hWyB, hWzB, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
                   rw [hSdEq]
                  · exact (hxs_bv64_slt_false_iff hWxsR hXloW).mp cx1
                  · exact (hxs_bv64_slt_false_iff hXhiW hWxsR).mp cx2
                  · exact (hxs_bv64_slt_false_iff hWysR hYloW).mp cy1
                  · exact (hxs_bv64_slt_false_iff hYhiW hWysR).mp cy2
                  · exact (hxs_bv64_slt_false_iff hWzsR hZloW).mp cz1
                  · exact (hxs_bv64_slt_false_iff hZhiW hWzsR).mp hc
                 have hNext : (kBv + 1#64).toNat = kv + 1 := by
                  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                   Nat.mod_eq_of_lt (by omega)]
                 refine ⟨rfl, by rw [show (1 : BitVec 64) = 1#64 from rfl, hNext]; omega,
                  fun i hi hiL => by
                   rw [show (1 : BitVec 64) = 1#64 from rfl, hNext] at hi
                   by_cases heqi : i = kv
                   · subst heqi; exact hCur
                   · exact hPrev i (by omega) hiL⟩
            · ftactic =>
              have hk12 : kBv.toNat = 12 := by
               change ¬ kBv.toNat < (12#64 : BitVec 64).toNat at hc
               have h12 : (12#64 : BitVec 64).toNat = 12 := rfl; omega
              exact hHold.val 1#64 ⟨fun _ => ⟨hlen12, hSdEq, hXloB, hXhiB, hYloB, hYhiB,
               hZloB, hZhiB, hLeX, hLeY, hLeZ, fun i hi => hPrev i (by omega) hi⟩,
               fun _ => rfl⟩

/-- 15. `brep_hxs_check_seam`: exact `C⁰` homogeneous seam equality checker. -/
public theorem hxs_check_seam_wp (Γ : Env) :
  ∀ xs m Q X, hxsCheckSeamSpec xs m Q X → Func.wp Γ brep_hxs_check_seam.body xs m Q X := by
  dsimp only [brep_hxs_check_seam, hxsCheckSeamSpec]
  rintro ⟨prevPtr, curPtr, ⟨⟩⟩ m Q X ⟨pa, pb, hPa, hPb, hQ⟩
  have hHold : HxsHoldPost (∀ rc, (rc = 1#64 ↔ HxsSeamEq pa pb) → Q (rc, ()) m) := ⟨hQ⟩
  clear hQ
  have hF6 : HxsHoldPost (¬ HxsSeamEq pa pb → Q (6#64, ()) m) :=
    ⟨fun hN => hHold.val 6#64 (hxs_fail6_iff hN)⟩
  rcases hPa with ⟨hla, _, _, _, _, _, hPtsA, _, _, _, _, _, _⟩
  rcases hPb with ⟨hlb, _, _, _, _, _, hPtsB, _, _, _, _, _, _⟩
  dsimp only [Func.wp, brep_hxs_check_seam_body]
  floop_inv
    (inv := fun (jBv, ()) ml =>
      ml = m ∧ jBv.toNat ≤ 3 ∧ ∀ j, j < jBv.toNat → pa.pts[9 + j]? = pb.pts[j]?)
    (μ := fun (jBv, ()) => 3 - jBv.toNat)
  · fjump; exact ⟨rfl, by decide, fun _ hj => by simp at hj⟩
  rename_i hIH hJLe hPrev
  sym =>
    fsteps_nogrp
    · ftactic =>
      have hjLt : jBv.toNat < 3 := by
        change jBv.toNat < (3#64 : BitVec 64).toNat at hc
        have h3 : (3#64 : BitVec 64).toNat = 3 := rfl; omega
      let jv := jBv.toNat
      have h32a : (9#64 + jBv) * 32#64 = BitVec.ofNat 64 (32 * (9 + jv)) := by
        apply BitVec.eq_of_toNat_eq; simp [jv]; omega
      have h32b : jBv * 32#64 = BitVec.ofNat 64 (32 * jv) := by
        apply BitVec.eq_of_toNat_eq; simp [jv]; omega
      rcases hPtsA (9 + jv) (by omega) with ⟨hax, hay, haz, haw, lax, lay, laz, law⟩
      rcases hPtsB jv (by omega) with ⟨hbx, hby, hbz, hbw, lbx, lby, lbz, lbw⟩
      rw [← h32a] at lax lay laz law
      rw [← h32b] at lbx lby lbz lbw
      have hEqPt : pa.pts[9 + jv]? = pb.pts[jv]? →
        pa.pts[9 + jv]'(by omega) = pb.pts[jv]'(by omega) := fun h => by
        rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at h
        exact Option.some.inj h
      sym =>
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lax
        fsteps_nogrp; ftactic => apply hxs_wp_load64 lbx
        fsteps_nogrp
        · ftactic => exact hF6.val fun hv => hc (congrArg (fun p =>
          BitVec.ofInt 64 p.wx) (hEqPt (hv.2.2 jv hjLt)))
        · ftactic =>
          have hxEq : (pa.pts[9 + jv]'(by omega)).wx = (pb.pts[jv]'(by omega)).wx :=
            (hxs_bv64_ofInt_eq_iff hax hbx).mp hc
          sym =>
            fsteps_nogrp; ftactic => apply hxs_wp_load64 lay
            fsteps_nogrp; ftactic => apply hxs_wp_load64 lby
            fsteps_nogrp
            · ftactic => exact hF6.val fun hv => hc (congrArg (fun p =>
              BitVec.ofInt 64 p.wy) (hEqPt (hv.2.2 jv hjLt)))
            · ftactic =>
              have hyEq : (pa.pts[9 + jv]'(by omega)).wy = (pb.pts[jv]'(by omega)).wy :=
               (hxs_bv64_ofInt_eq_iff hay hby).mp hc
              sym =>
               fsteps_nogrp; ftactic => apply hxs_wp_load64 laz
               fsteps_nogrp; ftactic => apply hxs_wp_load64 lbz
               fsteps_nogrp
               · ftactic => exact hF6.val fun hv => hc (congrArg (fun p =>
                 BitVec.ofInt 64 p.wz) (hEqPt (hv.2.2 jv hjLt)))
               · ftactic =>
                 have hzEq : (pa.pts[9 + jv]'(by omega)).wz = (pb.pts[jv]'(by omega)).wz :=
                  (hxs_bv64_ofInt_eq_iff haz hbz).mp hc
                 sym =>
                  fsteps_nogrp; ftactic => apply hxs_wp_load64 law
                  fsteps_nogrp; ftactic => apply hxs_wp_load64 lbw
                  fsteps_nogrp
                  · ftactic => exact hF6.val fun hv => hc (congrArg (fun p =>
                    BitVec.ofInt 64 p.w) (hEqPt (hv.2.2 jv hjLt)))
                  · ftactic =>
                    have hNext : (jBv + 1#64).toNat = jv + 1 := by
                     rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                    rw [show (1 : BitVec 64) = 1#64 from rfl, hNext]; omega
                  · ftactic =>
                    have hwEq : (pa.pts[9 + jv]'(by omega)).w =
                     (pb.pts[jv]'(by omega)).w :=
                     (hxs_bv64_ofInt_eq_iff haw hbw).mp hc
                    have hCur : pa.pts[9 + jv]? = pb.pts[jv]? := by
                     rw [List.getElem?_eq_getElem (by omega),
                      List.getElem?_eq_getElem (by omega)]
                     congr 1
                     generalize hpA : pa.pts[9 + jv]'(by omega) = pA at hxEq hyEq hzEq hwEq
                     generalize hpB : pb.pts[jv]'(by omega) = pB at hxEq hyEq hzEq hwEq
                     cases pA; cases pB; dsimp only at hxEq hyEq hzEq hwEq
                     subst hxEq hyEq hzEq hwEq; rfl
                    have hNext : (jBv + 1#64).toNat = jv + 1 := by
                     rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                    refine ⟨rfl, by rw [show (1 : BitVec 64) = 1#64 from rfl, hNext]; omega,
                     fun i hi => by
                      rw [show (1 : BitVec 64) = 1#64 from rfl, hNext] at hi
                      by_cases heqi : i = jv
                      · subst heqi; exact hCur
                      · exact hPrev i (by omega)⟩
    · ftactic =>
      have hj3 : jBv.toNat = 3 := by
        change ¬ jBv.toNat < (3#64 : BitVec 64).toNat at hc
        have h3 : (3#64 : BitVec 64).toNat = 3 := rfl; omega
      exact hHold.val 1#64 ⟨fun _ => ⟨hla, hlb, fun j hj => hPrev j (by omega)⟩, fun _ => rfl⟩

#assert_std3 hxs_twistPt_inI64
#assert_std3 hxs_sweep_col_wp
#assert_std3 hxs_twist_pt_wp
#assert_std3 hxs_check_patch_aabb_wp
#assert_std3 hxs_check_seam_wp

end LeanQbe.T.Examples.BRep.Proofs
