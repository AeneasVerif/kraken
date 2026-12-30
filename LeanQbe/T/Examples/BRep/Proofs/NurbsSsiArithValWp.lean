/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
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
# FrameCalc V2.10 WP Proofs: Arithmetic, Validators & Span (`1`–`9`)
  (`BRep/Proofs/NurbsSsiArithValWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) Tier-1 total-correctness WP proofs for
Functions `1`–`9` of `NativeBRepNurbsSsi`:
1. `nurbsSsi_floor_div_wp`
2. `nurbsSsi_ceil_div_wp`
3. `nurbsSsi_iv_mul_wp`
4. `nurbsSsi_min_sq_wp`
5. `nurbsSsi_max_sq_wp`
6. `nurbsSsi_check_curve_wp`
7. `nurbsSsi_check_patch_wp`
8. `nurbsSsi_check_frame_wp`
9. `nurbsSsi_find_span_wp`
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
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

private theorem ns_sle0_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.sle (0 : BitVec 64) (BitVec.ofInt 64 v) = decide (0 ≤ v) := by
  change BitVec.sle (BitVec.ofInt 64 0) (BitVec.ofInt 64 v) = decide (0 ≤ v)
  exact ns_bv64_sle_iff (by unfold NurbsSsiInI64; omega) hv

private theorem ns_slt0_l_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.slt (0 : BitVec 64) (BitVec.ofInt 64 v) = decide (0 < v) := by
  change BitVec.slt (BitVec.ofInt 64 0) (BitVec.ofInt 64 v) = decide (0 < v)
  exact ns_bv64_slt_iff (by unfold NurbsSsiInI64; omega) hv

private theorem ns_slt0_r_iff {v : Int} (hv : NurbsSsiInI64 v) :
    BitVec.slt (BitVec.ofInt 64 v) (0 : BitVec 64) = decide (v < 0) := by
  change BitVec.slt (BitVec.ofInt 64 v) (BitVec.ofInt 64 0) = decide (v < 0)
  exact ns_bv64_slt_iff hv (by unfold NurbsSsiInI64; omega)

/-! ## 1–5. Pure Integer Arithmetic & Interval Helpers -/

/-- 1. `brep_nurbs_floor_div`: exact `floor(v / d)` via unsigned division only. -/
public theorem nurbsSsi_floor_div_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiFloorDivSpec xs m Q X → Func.wp Γ brep_nurbs_floor_div.body xs m Q X := by
  dsimp only [brep_nurbs_floor_div, nurbsSsiFloorDivSpec]
  rintro ⟨vBv, dBv, ⟨⟩⟩ m Q X ⟨v, d, hvSym, hd1, hdLt, rfl, rfl, hQ⟩
  have hvI : NurbsSsiInI64 v := ns_inI64_of_sym hvSym (by decide)
  have hSle := ns_sle0_iff hvI
  dsimp only [Func.wp, brep_nurbs_floor_div_body]
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hvNn : 0 ≤ v := by
        have h := (by assumption : BitVec.sle 0 (BitVec.ofInt 64 v) = true)
        rw [hSle] at h; exact of_decide_eq_true h
      have hvNat : (BitVec.ofInt 64 v).toNat = v.toNat := by
        have : BitVec.ofInt 64 v = BitVec.ofNat 64 v.toNat := by
          rw [← ns_bv64_ofInt_ofNat, Int.toNat_of_nonneg hvNn]
        rw [this, ns_bv64_ofNat_toNat (by unfold nurbsSsiInSym at hvSym; omega)]
      have hRes : BitVec.ofInt 64 v / BitVec.ofNat 64 d =
          BitVec.ofInt 64 (nurbsSsiFloorDiv v d) := by
        have hfl := nurbsSsi_floorDiv_spec (v := v) (d := d) hd1
        have hqEq : nurbsSsiFloorDiv v d = (v.toNat / d : Nat) := by
          have hdm := Nat.div_add_mod v.toNat d
          have hmod := Nat.mod_lt v.toNat hd1
          have hvEq : (v.toNat : Int) = v := Int.toNat_of_nonneg hvNn
          have hqLt :
              ((v.toNat / d : Nat) : Int) * (d : Int) ≤ v ∧
              v < (((v.toNat / d : Nat) : Int) + 1) * (d : Int) := by
            have h1 :
                ((v.toNat / d : Nat) : Int) * (d : Int) + ((v.toNat % d : Nat) : Int) = v := by
              rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, hdm, hvEq]
            have h2 :
                (((v.toNat / d : Nat) : Int) + 1) * (d : Int) =
                ((v.toNat / d : Nat) : Int) * (d : Int) + (d : Int) := by
              rw [Int.add_mul, Int.one_mul]
            have h3 : ((v.toNat % d : Nat) : Int) < (d : Int) := Int.ofNat_lt.mpr hmod
            have h4 : (0 : Int) ≤ ((v.toNat % d : Nat) : Int) := Int.natCast_nonneg _
            omega
          have hne : ∀ a b : Int, a * (d : Int) ≤ v → v < (a + 1) * (d : Int) →
              b * (d : Int) ≤ v → v < (b + 1) * (d : Int) → a = b := fun a b ha1 ha2 hb1 hb2 => by
            refine Classical.byContradiction fun h => ?_
            rcases Int.lt_or_gt_of_ne h with hlt | hgt
            · have : (a + 1) * (d : Int) ≤ b * (d : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
            · have : (b + 1) * (d : Int) ≤ a * (d : Int) :=
                Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
              omega
          exact hne _ _ hfl.1 hfl.2 hqLt.1 hqLt.2
        rw [hqEq, ns_bv64_ofInt_ofNat]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, hvNat, ns_bv64_ofNat_toNat (by omega),
            ns_bv64_ofNat_toNat
              (by have := Nat.div_le_self v.toNat d; unfold nurbsSsiInSym at hvSym; omega)]
      rwa [hRes]
  · ftactic =>
      have hvNeg : v < 0 := by
        have h := (by assumption : BitVec.sle 0 (BitVec.ofInt 64 v) = false)
        rw [hSle] at h; simp at h; omega
      have hAv : (0 - BitVec.ofInt 64 v) = BitVec.ofNat 64 (-v).toNat := by
        rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ns_bv64_ofInt_sub,
            Int.zero_sub, ← ns_bv64_ofInt_ofNat, Int.toNat_of_nonneg (by omega)]
      have havLt : (-v).toNat < 2 ^ 62 := by unfold nurbsSsiInSym at hvSym; omega
      have hq : BitVec.ofNat 64 (-v).toNat / BitVec.ofNat 64 d =
          BitVec.ofNat 64 ((-v).toNat / d) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
            ns_bv64_ofNat_toNat (by have := Nat.div_le_self (-v).toNat d; omega)]
      have hqb : ((-v).toNat / d) * d ≤ (-v).toNat := Nat.div_mul_le_self _ _
      have hr : BitVec.ofNat 64 (-v).toNat - BitVec.ofNat 64 ((-v).toNat / d) * BitVec.ofNat 64 d =
          BitVec.ofNat 64 ((-v).toNat % d) := by
        apply BitVec.eq_of_toNat_eq
        have hmul : (BitVec.ofNat 64 ((-v).toNat / d) * BitVec.ofNat 64 d).toNat =
            ((-v).toNat / d) * d := by
          rw [BitVec.toNat_mul,
              ns_bv64_ofNat_toNat (by have := Nat.div_le_self (-v).toNat d; omega),
              ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [hmul, ns_bv64_ofNat_toNat (by omega)]; exact hqb)),
            hmul, ns_bv64_ofNat_toNat (by omega),
            ns_bv64_ofNat_toNat (by have := Nat.mod_lt (-v).toNat hd1; omega)]
        have hdm := Nat.div_add_mod (-v).toNat d; rw [Nat.mul_comm] at hdm; omega
      have hremNe : ((-v).toNat % d) ≠ 0 := by
        have hne :
            (0 - BitVec.ofInt 64 v) -
              (0 - BitVec.ofInt 64 v) / BitVec.ofNat 64 d * BitVec.ofNat 64 d ≠ 0 := by
          assumption
        rw [hAv, hq, hr] at hne
        intro hz; apply hne; rw [hz]; rfl
      have hRes : 0 - ((0 - BitVec.ofInt 64 v) / BitVec.ofNat 64 d + 1) =
          BitVec.ofInt 64 (nurbsSsiFloorDiv v d) := by
        rw [hAv, hq]
        have hfl := nurbsSsi_floorDiv_spec (v := v) (d := d) hd1
        have hdm := Nat.div_add_mod (-v).toNat d
        have hmod := Nat.mod_lt (-v).toNat hd1
        have hnv : ((-v).toNat : Int) = -v := Int.toNat_of_nonneg (by omega)
        have h1 :
            (((-v).toNat / d : Nat) : Int) * (d : Int) + (((-v).toNat % d : Nat) : Int) = -v := by
          rw [← Int.natCast_mul, ← Int.natCast_add, Nat.mul_comm, hdm, hnv]
        have hqEq : nurbsSsiFloorDiv v d = -((((-v).toNat / d : Nat) : Int) + 1) := by
          have hb1 : -((((-v).toNat / d : Nat) : Int) + 1) * (d : Int) ≤ v := by
            rw [Int.neg_mul, Int.add_mul, Int.one_mul]; omega
          have hb2 : v < (-((((-v).toNat / d : Nat) : Int) + 1) + 1) * (d : Int) := by
            have :
                (-((((-v).toNat / d : Nat) : Int) + 1) + 1) * (d : Int) =
                -(((((-v).toNat / d : Nat) : Int)) * (d : Int)) := by
              rw [show (-((((-v).toNat / d : Nat) : Int) + 1) + 1) =
                    -(((-v).toNat / d : Nat) : Int) by omega, Int.neg_mul]
            rw [this]; omega
          refine Classical.byContradiction fun h => ?_
          rcases Int.lt_or_gt_of_ne h with hlt | hgt
          · have :
                (nurbsSsiFloorDiv v d + 1) * (d : Int) ≤
                (-((((-v).toNat / d : Nat) : Int) + 1)) * (d : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          · have :
                (-((((-v).toNat / d : Nat) : Int) + 1) + 1) * (d : Int) ≤
                nurbsSsiFloorDiv v d * (d : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        rw [hqEq, show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
            show (1 : BitVec 64) = BitVec.ofInt 64 1 from rfl,
            ← ns_bv64_ofInt_ofNat, ns_bv64_ofInt_add, ns_bv64_ofInt_sub, Int.zero_sub]
      rwa [hRes]
  · ftactic =>
      have hvNeg : v < 0 := by
        have h := (by assumption : BitVec.sle 0 (BitVec.ofInt 64 v) = false)
        rw [hSle] at h; simp at h; omega
      have hAv : (0 - BitVec.ofInt 64 v) = BitVec.ofNat 64 (-v).toNat := by
        rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ns_bv64_ofInt_sub,
            Int.zero_sub, ← ns_bv64_ofInt_ofNat, Int.toNat_of_nonneg (by omega)]
      have havLt : (-v).toNat < 2 ^ 62 := by unfold nurbsSsiInSym at hvSym; omega
      have hq : BitVec.ofNat 64 (-v).toNat / BitVec.ofNat 64 d =
          BitVec.ofNat 64 ((-v).toNat / d) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
            ns_bv64_ofNat_toNat (by have := Nat.div_le_self (-v).toNat d; omega)]
      have hqb : ((-v).toNat / d) * d ≤ (-v).toNat := Nat.div_mul_le_self _ _
      have hr : BitVec.ofNat 64 (-v).toNat - BitVec.ofNat 64 ((-v).toNat / d) * BitVec.ofNat 64 d =
          BitVec.ofNat 64 ((-v).toNat % d) := by
        apply BitVec.eq_of_toNat_eq
        have hmul : (BitVec.ofNat 64 ((-v).toNat / d) * BitVec.ofNat 64 d).toNat =
            ((-v).toNat / d) * d := by
          rw [BitVec.toNat_mul,
              ns_bv64_ofNat_toNat (by have := Nat.div_le_self (-v).toNat d; omega),
              ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
              rw [hmul, ns_bv64_ofNat_toNat (by omega)]; exact hqb)),
            hmul, ns_bv64_ofNat_toNat (by omega),
            ns_bv64_ofNat_toNat (by have := Nat.mod_lt (-v).toNat hd1; omega)]
        have hdm := Nat.div_add_mod (-v).toNat d; rw [Nat.mul_comm] at hdm; omega
      have hremEq : ((-v).toNat % d) = 0 := by
        have heq :
            (0 - BitVec.ofInt 64 v) -
              (0 - BitVec.ofInt 64 v) / BitVec.ofNat 64 d * BitVec.ofNat 64 d = 0 := by
          assumption
        rw [hAv, hq, hr] at heq
        have := congrArg BitVec.toNat heq
        rw [ns_bv64_ofNat_toNat (by have := Nat.mod_lt (-v).toNat hd1; omega)] at this
        exact this
      have hRes : 0 - (0 - BitVec.ofInt 64 v) / BitVec.ofNat 64 d =
          BitVec.ofInt 64 (nurbsSsiFloorDiv v d) := by
        rw [hAv, hq]
        have hfl := nurbsSsi_floorDiv_spec (v := v) (d := d) hd1
        have hdm := Nat.div_add_mod (-v).toNat d
        have hnv : ((-v).toNat : Int) = -v := Int.toNat_of_nonneg (by omega)
        have h1 : (((-v).toNat / d : Nat) : Int) * (d : Int) = -v := by
          rw [← Int.natCast_mul, Nat.mul_comm]; omega
        have hqEq : nurbsSsiFloorDiv v d = -(((-v).toNat / d : Nat) : Int) := by
          have hb1 : -(((-v).toNat / d : Nat) : Int) * (d : Int) = v := by rw [Int.neg_mul]; omega
          have hb2 : v < (-(((-v).toNat / d : Nat) : Int) + 1) * (d : Int) := by
            rw [Int.add_mul, Int.one_mul, Int.neg_mul]; omega
          refine Classical.byContradiction fun h => ?_
          rcases Int.lt_or_gt_of_ne h with hlt | hgt
          · have :
                (nurbsSsiFloorDiv v d + 1) * (d : Int) ≤
                (-(((-v).toNat / d : Nat) : Int)) * (d : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
          · have :
                (-(((-v).toNat / d : Nat) : Int) + 1) * (d : Int) ≤
                nurbsSsiFloorDiv v d * (d : Int) :=
              Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
            omega
        rw [hqEq, show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
            ← ns_bv64_ofInt_ofNat, ns_bv64_ofInt_sub, Int.zero_sub]
      rwa [hRes]

/-- 2. `brep_nurbs_ceil_div`: exact `ceil(v / d) = -floor((-v) / d)`. -/
public theorem nurbsSsi_ceil_div_wp (Γ : Env)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec) :
    ∀ xs m Q X, nurbsSsiCeilDivSpec xs m Q X → Func.wp Γ brep_nurbs_ceil_div.body xs m Q X := by
  dsimp only [brep_nurbs_ceil_div, nurbsSsiCeilDivSpec]
  rintro ⟨vBv, dBv, ⟨⟩⟩ m Q X ⟨v, d, hvSym, hd1, hdLt, rfl, rfl, hQ⟩
  dsimp only [Func.wp, brep_nurbs_ceil_div_body]
  sym =>
  fsteps_nogrp
  ftactic =>
  apply wp_call_of_spec; apply hFloor
  refine ⟨-v, d, by unfold nurbsSsiInSym at *; omega, hd1, hdLt, ?_, rfl, ?_⟩
  · dsimp only [vals, Arg.val]
    rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ns_bv64_ofInt_sub, Int.zero_sub]
  · sym =>
    fsteps_nogrp
    ftactic =>
    have hEq : (0 : BitVec 64) - BitVec.ofInt 64 (nurbsSsiFloorDiv (-v) d) =
        BitVec.ofInt 64 (nurbsSsiCeilDiv v d) := by
      unfold nurbsSsiCeilDiv nurbsSsiFloorDiv
      rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from rfl, ns_bv64_ofInt_sub, Int.zero_sub]
    rwa [hEq]

/-- 3. `brep_nurbs_iv_mul`: exact interval product endpoint. -/
public theorem nurbsSsi_iv_mul_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiIvMulSpec xs m Q X → Func.wp Γ brep_nurbs_iv_mul.body xs m Q X := by
  dsimp only [brep_nurbs_iv_mul, nurbsSsiIvMulSpec]
  rintro ⟨aLoBv, aHiBv, bLoBv, bHiBv, imBv, ⟨⟩⟩ m Q X
    ⟨aLo, aHi, bLo, bHi, isMax, _, _, _, _, hp0, hp1, hp2, hp3, rfl, rfl, rfl, rfl, rfl, hQ⟩
  have hm0 : BitVec.ofInt 64 aLo * BitVec.ofInt 64 bLo = BitVec.ofInt 64 (aLo * bLo) :=
    ns_bv64_ofInt_mul _ _
  have hm1 : BitVec.ofInt 64 aLo * BitVec.ofInt 64 bHi = BitVec.ofInt 64 (aLo * bHi) :=
    ns_bv64_ofInt_mul _ _
  have hm2 : BitVec.ofInt 64 aHi * BitVec.ofInt 64 bLo = BitVec.ofInt 64 (aHi * bLo) :=
    ns_bv64_ofInt_mul _ _
  have hm3 : BitVec.ofInt 64 aHi * BitVec.ofInt 64 bHi = BitVec.ofInt 64 (aHi * bHi) :=
    ns_bv64_ofInt_mul _ _
  dsimp only [Func.wp, brep_nurbs_iv_mul_body]
  sym =>
  fsteps_nogrp
  ftactic =>
  rw [hm0, hm1, hm2, hm3]
  apply wp_join_group (ts := [i64]) (P := fun (res, ()) ml =>
    m = ml ∧ res = BitVec.ofInt 64 (nurbsSsiIvMul aLo aHi bLo bHi isMax))
  · rintro _ ⟨res, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hQ
  · intro _ hJ
    cases isMax with
    | false =>
      sym =>
      fsteps_nogrp
      ftactic =>
      let r1 := if aLo * bHi < aLo * bLo then aLo * bHi else aLo * bLo
      let r2 := if aHi * bLo < r1 then aHi * bLo else r1
      have hr1 : NurbsSsiInI64 r1 := by dsimp [r1]; split <;> assumption
      have hr2 : NurbsSsiInI64 r2 := by dsimp [r2]; split <;> assumption
      apply wp_join_group (ts := [i64]) (P := fun (z, ()) ml => m = ml ∧ z = BitVec.ofInt 64 r1)
      · rintro _ ⟨z, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply wp_join_group (ts := [i64]) (P := fun (z2, ()) ml => m = ml ∧ z2 = BitVec.ofInt 64 r2)
        · rintro _ ⟨z2, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          apply wp_join_group (ts := [i64]) (P := fun (z3, ()) ml =>
            m = ml ∧ z3 = BitVec.ofInt 64 (if aHi * bHi < r2 then aHi * bHi else r2))
          · rintro _ ⟨z3, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hJ _ m ⟨rfl, rfl⟩
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic =>
                have h :=
                  (by assumption :
                    BitVec.slt (BitVec.ofInt 64 (aHi * bHi)) (BitVec.ofInt 64 r2) = true)
                rw [ns_bv64_slt_iff hp3 hr2] at h
                exact ⟨rfl, by rw [ite_eq_left (of_decide_eq_true h)]⟩
            · ftactic =>
                have h :=
                  (by assumption :
                    BitVec.slt (BitVec.ofInt 64 (aHi * bHi)) (BitVec.ofInt 64 r2) = false)
                rw [ns_bv64_slt_iff hp3 hr2] at h
                exact ⟨rfl, by rw [ite_eq_right (of_decide_eq_false h)]⟩
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic =>
              have h :=
                (by assumption :
                  BitVec.slt (BitVec.ofInt 64 (aHi * bLo)) (BitVec.ofInt 64 r1) = true)
              rw [ns_bv64_slt_iff hp2 hr1] at h
              exact ⟨rfl, by dsimp [r2]; rw [ite_eq_left (of_decide_eq_true h)]⟩
          · ftactic =>
              have h :=
                (by assumption :
                  BitVec.slt (BitVec.ofInt 64 (aHi * bLo)) (BitVec.ofInt 64 r1) = false)
              rw [ns_bv64_slt_iff hp2 hr1] at h
              exact ⟨rfl, by dsimp [r2]; rw [ite_eq_right (of_decide_eq_false h)]⟩
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic =>
            have h :=
              (by assumption :
                BitVec.slt (BitVec.ofInt 64 (aLo * bHi)) (BitVec.ofInt 64 (aLo * bLo)) = true)
            rw [ns_bv64_slt_iff hp1 hp0] at h
            exact ⟨rfl, by dsimp [r1]; rw [ite_eq_left (of_decide_eq_true h)]⟩
        · ftactic =>
            have h :=
              (by assumption :
                BitVec.slt (BitVec.ofInt 64 (aLo * bHi)) (BitVec.ofInt 64 (aLo * bLo)) = false)
            rw [ns_bv64_slt_iff hp1 hp0] at h
            exact ⟨rfl, by dsimp [r1]; rw [ite_eq_right (of_decide_eq_false h)]⟩
    | true =>
      sym =>
      fsteps_nogrp
      ftactic =>
      let r1 := if aLo * bLo < aLo * bHi then aLo * bHi else aLo * bLo
      let r2 := if r1 < aHi * bLo then aHi * bLo else r1
      have hr1 : NurbsSsiInI64 r1 := by dsimp [r1]; split <;> assumption
      have hr2 : NurbsSsiInI64 r2 := by dsimp [r2]; split <;> assumption
      apply wp_join_group (ts := [i64]) (P := fun (z, ()) ml => m = ml ∧ z = BitVec.ofInt 64 r1)
      · rintro _ ⟨z, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        apply wp_join_group (ts := [i64]) (P := fun (z2, ()) ml => m = ml ∧ z2 = BitVec.ofInt 64 r2)
        · rintro _ ⟨z2, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          apply wp_join_group (ts := [i64]) (P := fun (z3, ()) ml =>
            m = ml ∧ z3 = BitVec.ofInt 64 (if r2 < aHi * bHi then aHi * bHi else r2))
          · rintro _ ⟨z3, ⟨⟩⟩ _ ⟨rfl, rfl⟩; exact hJ _ m ⟨rfl, rfl⟩
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic =>
                have h :=
                  (by assumption :
                    BitVec.slt (BitVec.ofInt 64 r2) (BitVec.ofInt 64 (aHi * bHi)) = true)
                rw [ns_bv64_slt_iff hr2 hp3] at h
                exact ⟨rfl, by rw [ite_eq_left (of_decide_eq_true h)]⟩
            · ftactic =>
                have h :=
                  (by assumption :
                    BitVec.slt (BitVec.ofInt 64 r2) (BitVec.ofInt 64 (aHi * bHi)) = false)
                rw [ns_bv64_slt_iff hr2 hp3] at h
                exact ⟨rfl, by rw [ite_eq_right (of_decide_eq_false h)]⟩
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic =>
              have h :=
                (by assumption :
                  BitVec.slt (BitVec.ofInt 64 r1) (BitVec.ofInt 64 (aHi * bLo)) = true)
              rw [ns_bv64_slt_iff hr1 hp2] at h
              exact ⟨rfl, by dsimp [r2]; rw [ite_eq_left (of_decide_eq_true h)]⟩
          · ftactic =>
              have h :=
                (by assumption :
                  BitVec.slt (BitVec.ofInt 64 r1) (BitVec.ofInt 64 (aHi * bLo)) = false)
              rw [ns_bv64_slt_iff hr1 hp2] at h
              exact ⟨rfl, by dsimp [r2]; rw [ite_eq_right (of_decide_eq_false h)]⟩
      · intro _ _
        sym =>
        fsteps_nogrp
        · ftactic =>
            have h :=
              (by assumption :
                BitVec.slt (BitVec.ofInt 64 (aLo * bLo)) (BitVec.ofInt 64 (aLo * bHi)) = true)
            rw [ns_bv64_slt_iff hp0 hp1] at h
            exact ⟨rfl, by dsimp [r1]; rw [ite_eq_left (of_decide_eq_true h)]⟩
        · ftactic =>
            have h :=
              (by assumption :
                BitVec.slt (BitVec.ofInt 64 (aLo * bLo)) (BitVec.ofInt 64 (aLo * bHi)) = false)
            rw [ns_bv64_slt_iff hp0 hp1] at h
            exact ⟨rfl, by dsimp [r1]; rw [ite_eq_right (of_decide_eq_false h)]⟩

/-- 4. `brep_nurbs_min_sq`: exact `min_{x ∈ [lo, hi]} x²`. -/
public theorem nurbsSsi_min_sq_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiMinSqSpec xs m Q X → Func.wp Γ brep_nurbs_min_sq.body xs m Q X := by
  dsimp only [brep_nurbs_min_sq, nurbsSsiMinSqSpec]
  rintro ⟨loBv, hiBv, ⟨⟩⟩ m Q X ⟨lo, hi, hlo, hhi, rfl, rfl, hQ⟩
  have hloI : NurbsSsiInI64 lo := ns_inI64_of_sym hlo (by decide)
  have hhiI : NurbsSsiInI64 hi := ns_inI64_of_sym hhi (by decide)
  dsimp only [Func.wp, brep_nurbs_min_sq_body]
  sym =>
  fsteps_nogrp
  · ftactic =>
      have hpos : 0 < lo := by
        have h := (by assumption : BitVec.slt 0 (BitVec.ofInt 64 lo) = true)
        rw [ns_slt0_l_iff hloI] at h; exact of_decide_eq_true h
      unfold nurbsSsiMinSq at hQ; simp only [hpos, ↓reduceIte] at hQ
      rwa [ns_bv64_ofInt_mul]
  · ftactic =>
      have hnotPos : ¬(0 < lo) := by
        have h := (by assumption : BitVec.slt 0 (BitVec.ofInt 64 lo) = false)
        rw [ns_slt0_l_iff hloI] at h; simp at h; omega
      have hneg : hi < 0 := by
        have h := (by assumption : BitVec.slt (BitVec.ofInt 64 hi) 0 = true)
        rw [ns_slt0_r_iff hhiI] at h; exact of_decide_eq_true h
      unfold nurbsSsiMinSq at hQ; simp only [hnotPos, hneg, ↓reduceIte] at hQ
      rwa [ns_bv64_ofInt_mul]
  · ftactic =>
      have hnotPos : ¬(0 < lo) := by
        have h := (by assumption : BitVec.slt 0 (BitVec.ofInt 64 lo) = false)
        rw [ns_slt0_l_iff hloI] at h; simp at h; omega
      have hnotNeg : ¬(hi < 0) := by
        have h := (by assumption : BitVec.slt (BitVec.ofInt 64 hi) 0 = false)
        rw [ns_slt0_r_iff hhiI] at h; simp at h; omega
      unfold nurbsSsiMinSq at hQ; simp only [hnotPos, hnotNeg, ↓reduceIte] at hQ
      exact hQ

/-- 5. `brep_nurbs_max_sq`: exact `max_{x ∈ [lo, hi]} x²`. -/
public theorem nurbsSsi_max_sq_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiMaxSqSpec xs m Q X → Func.wp Γ brep_nurbs_max_sq.body xs m Q X := by
  dsimp only [brep_nurbs_max_sq, nurbsSsiMaxSqSpec]
  rintro ⟨loBv, hiBv, ⟨⟩⟩ m Q X ⟨lo, hi, hlo, hhi, rfl, rfl, hQ⟩
  have hSqI {x : Int} (hx : nurbsSsiInSym x (2 ^ 30)) : NurbsSsiInI64 (x * x) := by
    have hle : x.natAbs ≤ 2 ^ 30 := by unfold nurbsSsiInSym at hx; omega
    have hmul : x.natAbs * x.natAbs ≤ 2 ^ 30 * 2 ^ 30 := Nat.mul_le_mul hle hle
    have hEq : x * x = ((x.natAbs * x.natAbs : Nat) : Int) := by
      rw [Int.natCast_mul, ← Int.natAbs_mul_self]; rfl
    unfold NurbsSsiInI64; rw [hEq]; omega
  have hloSqI : NurbsSsiInI64 (lo * lo) := hSqI hlo
  have hhiSqI : NurbsSsiInI64 (hi * hi) := hSqI hhi
  dsimp only [Func.wp, brep_nurbs_max_sq_body]
  sym =>
  fsteps_nogrp
  · ftactic =>
      rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_mul] at *
      have hge : hi * hi ≤ lo * lo := by
        have h :=
          (by assumption :
            BitVec.sle (BitVec.ofInt 64 (hi * hi)) (BitVec.ofInt 64 (lo * lo)) = true)
        rw [ns_bv64_sle_iff hhiSqI hloSqI] at h; exact of_decide_eq_true h
      unfold nurbsSsiMaxSq at hQ; simp only [hge, ↓reduceIte] at hQ; exact hQ
  · ftactic =>
      rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_mul] at *
      have hlt : ¬(hi * hi ≤ lo * lo) := by
        have h :=
          (by assumption :
            BitVec.sle (BitVec.ofInt 64 (hi * hi)) (BitVec.ofInt 64 (lo * lo)) = false)
        rw [ns_bv64_sle_iff hhiSqI hloSqI] at h; simp at h; omega
      unfold nurbsSsiMaxSq at hQ; simp only [hlt, ↓reduceIte] at hQ; exact hQ

/-! ## 6–9. Validators & Active Knot-Span Finder -/

/-- 9. `brep_nurbs_find_span`: exact active knot span `k ∈ [deg, nCtrl - 1]`. -/
public theorem nurbsSsi_find_span_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiFindSpanSpec xs m Q X → Func.wp Γ brep_nurbs_find_span.body xs m Q X := by
  dsimp only [brep_nurbs_find_span, nurbsSsiFindSpanSpec]
  rintro ⟨cPtr, tNumBv, tDenBv, ⟨⟩⟩ m Q X
    ⟨c, maxCtrl, cBnd, wBnd, tNum, tDen, hcv, hmax16, htD1, htD10, htN0, htNLe, rfl, rfl, hRo, hQ⟩
  rcases hcv with ⟨hclen, hklen, hdeg1, hdeg3, hncLo, hncHi, hks1, hks8, hctrl, hknots, hlast⟩
  have htNI : NurbsSsiInI64 tNum := by unfold NurbsSsiInI64; omega
  have htDI : NurbsSsiInI64 tDen := by unfold NurbsSsiInI64; omega
  have hksI : NurbsSsiInI64 c.knotScale := by unfold NurbsSsiInI64; omega
  have htauI : NurbsSsiInI64 (c.knotScale * tNum) := by
    have : 0 ≤ c.knotScale * tNum := Int.mul_nonneg (by omega) htN0
    have : c.knotScale * tNum ≤ 80 := by
      have := Int.mul_le_mul hks8 (by omega : tNum ≤ 10) htN0 (by decide)
      omega
    unfold NurbsSsiInI64; omega
  dsimp only [Func.wp, brep_nurbs_find_span_body]
  apply ns_wp_load64 hRo.2.2.2.2.2.1
  apply ns_wp_load64 hRo.2.2.2.2.2.2.1
  sym =>
  fsteps_nogrp
  · ftactic =>
      have heq : tNum = tDen := (ns_bv64_ofInt_eq_iff htNI htDI).mp (by assumption)
      unfold nurbsSsiFindSpan at hQ; simp only [heq, ↓reduceIte] at hQ
      have hsub : BitVec.ofNat 64 c.nCtrl - 1 = BitVec.ofNat 64 (c.nCtrl - 1) := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
              (by rw [ns_bv64_ofNat_toNat (by omega)]; simp; omega)),
            ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega)]; rfl
      rwa [hsub]
  · ftactic =>
      have hne : tNum ≠ tDen := fun h =>
        (by assumption : BitVec.ofInt 64 tNum ≠ BitVec.ofInt 64 tDen) (by rw [h])
      unfold nurbsSsiFindSpan at hQ; simp only [hne, ↓reduceIte] at hQ
      apply ns_wp_load64 hRo.2.2.2.2.2.2.2.1
      sym =>
      fsteps_nogrp
      ftactic =>
      floop_inv
        (inv := fun (kBv, ()) ml =>
          ml = m ∧ c.deg ≤ kBv.toNat ∧ kBv.toNat < c.nCtrl ∧
          nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl kBv.toNat =
          nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg)
        (μ := fun (kBv, ()) => c.nCtrl - kBv.toNat)
      · fjump
        exact ⟨rfl, by rw [ns_bv64_ofNat_toNat (by omega)]; exact Nat.le_refl _,
          by rw [ns_bv64_ofNat_toNat (by omega)]; omega,
          by rw [ns_bv64_ofNat_toNat (by omega)]⟩
      rename_i hIH hDegLe hKLt hAuxEq
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hKp1Lt : kBv.toNat + 1 < c.nCtrl := by
            have h1 :
                (kBv.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 < c.nCtrl % 2 ^ 64 := by
              assumption
            have h2 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
            rw [h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
          have hAddr : cPtr + 544 + (kBv + 1) * 8 =
              cPtr + BitVec.ofNat 64 (544 + 8 * (kBv.toNat + 1)) := by
            rw [BitVec.add_assoc]; congr 1
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add,
                show (544 : BitVec 64).toNat = 544 from rfl,
                show (1 : BitVec 64).toNat = 1 from rfl,
                show (8 : BitVec 64).toNat = 8 from rfl,
                Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega), ns_bv64_ofNat_toNat (by omega)]
            omega
          have hKnot := hRo.2.2.2.2.2.2.2.2.2 (kBv.toNat + 1) (by omega)
          have hKnotB := hknots (kBv.toNat + 1) (by omega)
          have hprodI : NurbsSsiInI64 (tDen * nurbsSsiKnotAt c.knots (kBv.toNat + 1)) := by
            have : 0 ≤ tDen * nurbsSsiKnotAt c.knots (kBv.toNat + 1) :=
              Int.mul_nonneg (by omega) hKnotB.2.2.1
            have : tDen * nurbsSsiKnotAt c.knots (kBv.toNat + 1) ≤ 80 := by
              have := Int.mul_le_mul htD10
                (by omega : nurbsSsiKnotAt c.knots (kBv.toNat + 1) ≤ 8) hKnotB.2.2.1 (by decide)
              omega
            unfold NurbsSsiInI64; omega
          have hLoad : loadVal m i64 (cPtr + 544 + (kBv + 1) * 8) =
              some (BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kBv.toNat + 1))) := by
            rw [hAddr]; exact hKnot.2
          apply ns_wp_load64 hLoad
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (kBv.toNat + 1) := by
                have h :=
                  (by assumption :
                    BitVec.slt (BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum)
                      (BitVec.ofInt 64 tDen *
                        BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kBv.toNat + 1))) = true)
                rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_mul, ns_bv64_slt_iff htauI hprodI] at h
                exact of_decide_eq_true h
              have hAuxNow :
                  nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl kBv.toNat =
                  kBv.toNat := by
                rw [nurbsSsiFindSpanLtAux, dite_eq_left hKp1Lt, ite_eq_left hlt]
              have hEqBv :
                  kBv = BitVec.ofNat 64
                    (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg) := by
                rw [← hAuxEq, hAuxNow]; simp [BitVec.ofNat_toNat]
              rwa [hEqBv]
          · ftactic =>
              have hK1ToNat : (kBv + 1).toNat = kBv.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
              rw [hK1ToNat]; omega
          · ftactic =>
              have hge : ¬(c.knotScale * tNum < tDen * nurbsSsiKnotAt c.knots (kBv.toNat + 1)) := by
                have h :=
                  (by assumption :
                    BitVec.slt (BitVec.ofInt 64 c.knotScale * BitVec.ofInt 64 tNum)
                      (BitVec.ofInt 64 tDen *
                        BitVec.ofInt 64 (nurbsSsiKnotAt c.knots (kBv.toNat + 1))) = false)
                rw [ns_bv64_ofInt_mul, ns_bv64_ofInt_mul, ns_bv64_slt_iff htauI hprodI] at h
                simp at h; omega
              have hK1ToNat : (kBv + 1).toNat = kBv.toNat + 1 := by
                rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
                    Nat.mod_eq_of_lt (by omega)]
              have hAuxStep :
                  nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl (kBv.toNat + 1) =
                  nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl kBv.toNat := by
                conv => rhs; rw [nurbsSsiFindSpanLtAux, dite_eq_left hKp1Lt, ite_eq_right hge]
              exact ⟨rfl, by rw [hK1ToNat]; omega, by rw [hK1ToNat]; omega,
                by rw [hK1ToNat, hAuxStep, hAuxEq]⟩
      · ftactic =>
          have hNotLt : ¬(kBv.toNat + 1 < c.nCtrl) := by
            have h1 :
                ¬(kBv.toNat + BitVec.toNat (1 : BitVec 64)) % 2 ^ 64 < c.nCtrl % 2 ^ 64 := by
              assumption
            have h2 : BitVec.toNat (1 : BitVec 64) = 1 := rfl
            rw [h2, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at h1; exact h1
          have hAuxEnd : nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl kBv.toNat =
              c.nCtrl - 1 := by
            rw [nurbsSsiFindSpanLtAux, dite_eq_right hNotLt]
          have hsub : BitVec.ofNat 64 c.nCtrl - 1 =
              BitVec.ofNat 64
                (nurbsSsiFindSpanLtAux c.knots (c.knotScale * tNum) tDen c.nCtrl c.deg) := by
            rw [← hAuxEq, hAuxEnd]
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                  (by rw [ns_bv64_ofNat_toNat (by omega)]; simp; omega)),
                ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega)]; rfl
          rwa [hsub]

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_floor_div_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_ceil_div_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_iv_mul_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_min_sq_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_max_sq_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_find_span_wp

end LeanQbe.T.Examples.BRep.Proofs
