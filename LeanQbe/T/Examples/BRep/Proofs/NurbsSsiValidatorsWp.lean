/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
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
# FrameCalc V2.10 WP Proofs: Input Validators (`6`, `7`, `8`, `36`)
  (`BRep/Proofs/NurbsSsiValidatorsWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) Tier-1 total-correctness
two-way WP proofs for the 4 validators of `NativeBRepNurbsSsi`:
1. `nurbsSsi_check_curve_wp` (fn `6`: `brep_nurbs_check_curve`)
2. `nurbsSsi_check_patch_wp` (fn `7`: `brep_nurbs_check_patch`)
3. `nurbsSsi_check_frame_wp` (fn `8`: `brep_nurbs_check_frame`)
4. `nurbsSsi_check_ray_inputs_wp` (fn `36`: `brep_nurbs_check_ray_inputs`)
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

/-! ## 0. Private Validator Arithmetic & Address Helpers -/

private theorem ns_val_ret0 {Q : Cont [i64]} {m : Mem 64} {P : Prop}
    (hHold : NsHoldPost (∀ rc : BitVec 64, (rc = 1#64 ↔ P) → (rc = 0#64 ∨ rc = 1#64) →
      Q (rc, ()) m))
    (hN : ¬ P) : Q (0#64, ()) m :=
  hHold.val 0#64 (ns_fail0_iff hN) (Or.inl rfl)

private theorem ns_val_ret1 {Q : Cont [i64]} {m : Mem 64} {P : Prop}
    (hHold : NsHoldPost (∀ rc : BitVec 64, (rc = 1#64 ↔ P) → (rc = 0#64 ∨ rc = 1#64) →
      Q (rc, ()) m))
    (hOk : P) : Q (1#64, ()) m :=
  hHold.val 1#64 ⟨fun _ => hOk, fun _ => rfl⟩ (Or.inr rfl)

private theorem ns_slt_true {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true) : a < b := by
  rw [ns_bv64_slt_iff ha hb] at h; exact of_decide_eq_true h

private theorem ns_slt_false {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.slt (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : b ≤ a := by
  rw [ns_bv64_slt_iff ha hb] at h; exact Int.not_lt.mp (of_decide_eq_false h)

private theorem ns_sle_true {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = true) : a ≤ b := by
  rw [ns_bv64_sle_iff ha hb] at h; exact of_decide_eq_true h

private theorem ns_sle_false {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : BitVec.sle (BitVec.ofInt 64 a) (BitVec.ofInt 64 b) = false) : b < a := by
  rw [ns_bv64_sle_iff ha hb] at h; exact Int.not_le.mp (of_decide_eq_false h)

private theorem ns_bv64_ofInt_toNat_of_nonneg {v : Int} (hv : NurbsSsiInI64 v) (h0 : 0 ≤ v) :
    (BitVec.ofInt 64 v).toNat = v.toNat := by
  have h1 : BitVec.ofInt 64 v = BitVec.ofNat 64 v.toNat := by
    rw [← ns_bv64_ofInt_ofNat, Int.toNat_of_nonneg h0]
  rw [h1, ns_bv64_ofNat_toNat (by unfold NurbsSsiInI64 at hv; omega)]

private theorem ns_shift_fail_var {v : Int} (hv : NurbsSsiInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : (B + B) % 2 ^ 64 < ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64) :
    ¬ nurbsSsiInSym v (B : Int) := fun hb => by
  have hle := (ns_bv64_shift_le_iff hv hB).mpr hb
  omega

private theorem ns_shift_ok_var {v : Int} (hv : NurbsSsiInI64 v) {B : Nat} (hB : B < 2 ^ 60)
    (h : ¬ (B + B) % 2 ^ 64 < ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64) :
    nurbsSsiInSym v (B : Int) :=
  (ns_bv64_shift_le_iff hv hB).mp (by omega)

private theorem ns_w_gt_fail {w : Int} {wBnd : Nat}
    (hwR : NurbsSsiInI64 w) (hw1 : 1 ≤ w) (hwBnd : wBnd < 2 ^ 60)
    (h : wBnd % 2 ^ 64 < (BitVec.ofInt 64 w).toNat) : ¬ (w ≤ (wBnd : Int)) := by
  rw [ns_bv64_ofInt_toNat_of_nonneg hwR (by omega), Nat.mod_eq_of_lt (by omega)] at h
  intro hle
  have h1 : w.toNat ≤ wBnd := Int.toNat_le.mpr hle
  omega

private theorem ns_add_vi {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.imm b, ())) k) m := h

private theorem ns_add_vv {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a b : BitVec 64} {k : Tup Val [i64] → Expr Val Cont rs}
    (h : wp Γ Q X (k (a + b, ())) m) :
    wp Γ Q X (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var a, Arg.var b, ())) k) m := h

private theorem ns_wp_ugt_shift_jnz {Γ : Env} {Q : Cont [i64]} {X : XPost}
    {m : Mem 64} {v : Int} {B : Nat} {eF : Expr Val Cont [i64]}
    (hv : NurbsSsiInI64 v) (hB : B < 2 ^ 60)
    (hFail : ¬ nurbsSsiInSym v (B : Int) → Q (0#64, ()) m)
    (hOk : nurbsSsiInSym v (B : Int) → wp Γ Q X eF m) :
    wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.cmp CmpOp.ugt i64 Ty.bool rfl)
        (Arg.var (BitVec.ofInt 64 v + BitVec.ofNat 64 B),
         Arg.var (BitVec.ofNat 64 B + BitVec.ofNat 64 B), ()))
        fun c => Expr.jnz (Arg.var c.fst) (Expr.ret (Arg.imm 0#64, ())) eF) m := by
  refine ⟨fun hT => hFail ?_, fun hF => hOk ?_⟩
  · have hlt : (BitVec.ofNat 64 B + BitVec.ofNat 64 B).toNat <
        (BitVec.ofInt 64 v + BitVec.ofNat 64 B).toNat := by
      have h1 : (BitVec.ofNat 64 B + BitVec.ofNat 64 B).ult
          (BitVec.ofInt 64 v + BitVec.ofNat 64 B) = true := hT
      simp only [BitVec.ult, decide_eq_true_eq] at h1; exact h1
    rw [BitVec.toNat_add, BitVec.toNat_add, ns_bv64_ofNat_toNat (by omega)] at hlt
    intro hb; have hle := (ns_bv64_shift_le_iff hv hB).mpr hb; omega
  · have hnlt : ¬ (BitVec.ofNat 64 B + BitVec.ofNat 64 B).toNat <
        (BitVec.ofInt 64 v + BitVec.ofNat 64 B).toNat := by
      have h1 : (BitVec.ofNat 64 B + BitVec.ofNat 64 B).ult
          (BitVec.ofInt 64 v + BitVec.ofNat 64 B) = false := hF
      simp only [BitVec.ult, decide_eq_false_iff_not] at h1; exact h1
    rw [BitVec.toNat_add, BitVec.toNat_add, ns_bv64_ofNat_toNat (by omega)] at hnlt
    exact (ns_bv64_shift_le_iff hv hB).mp (by omega)

private theorem ns_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem ns_curve_ctrl_addr (cPtr iBv : BitVec 64) (hi : iBv.toNat < 16) :
    cPtr + 32 + iBv * 32 = cPtr + BitVec.ofNat 64 (32 + 32 * iBv.toNat) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul,
      show (32 : BitVec 64).toNat = 32 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      ns_bv64_ofNat_toNat (by omega)]
  omega

private theorem ns_curve_knot_addr (cPtr jBv : BitVec 64) (hj : jBv.toNat < 20) :
    cPtr + 544 + jBv * 8 = cPtr + BitVec.ofNat 64 (544 + 8 * jBv.toNat) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul,
      show (544 : BitVec 64).toNat = 544 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      ns_bv64_ofNat_toNat (by omega)]
  omega

private theorem ns_curve_knot_sub1_addr (cPtr jBv : BitVec 64)
    (hjPos : 0 < jBv.toNat) (hj : jBv.toNat < 20) :
    cPtr + 544 + (jBv - 1) * 8 = cPtr + BitVec.ofNat 64 (544 + 8 * (jBv.toNat - 1)) := by
  have hSub : (jBv - 1).toNat = jBv.toNat - 1 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
          rw [show (1 : BitVec 64).toNat = 1 from rfl]; omega)),
        show (1 : BitVec 64).toNat = 1 from rfl]
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, hSub,
      show (544 : BitVec 64).toNat = 544 from rfl,
      show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
      ns_bv64_ofNat_toNat (by omega)]
  omega

private theorem ns_patch_ctrl_addr (pPtr iBv jBv : BitVec 64)
    (hi : iBv.toNat ≤ 3) (hj : jBv.toNat ≤ 3) :
    pPtr + 16#64 + ((iBv <<< 2) + jBv) * 32#64 =
      pPtr + BitVec.ofNat 64 (16 + 32 * (iBv.toNat * 4 + jBv.toNat)) := by
  rw [BitVec.add_assoc]; congr 1
  apply BitVec.eq_of_toNat_eq
  have hShl : (iBv <<< 2).toNat = iBv.toNat * 4 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    have h4 : 2 ^ 2 = 4 := rfl
    rw [h4, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_add, hShl,
      ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
      ns_bv64_ofNat_toNat (by omega)]
  omega

private theorem ns_hint_y_addr (hPtr kBv : BitVec 64) (hk : kBv.toNat < 9) :
    hPtr + kBv * 8 = hPtr + BitVec.ofNat 64 (8 * kBv.toNat) := by
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8 : BitVec 64).toNat = 8 from rfl,
      Nat.mod_eq_of_lt (by omega), ns_bv64_ofNat_toNat (by omega)]
  omega

private theorem ns_in_range_prod {a b A B : Int}
    (ha : -A ≤ a ∧ a ≤ A) (hb : -B ≤ b ∧ b ≤ B) :
    -(A * B) ≤ a * b ∧ a * b ≤ A * B := by
  have := Int.mul_nonneg (a := A - a) (b := B - b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A - a) (b := B + b) (by omega) (by omega)
  have := Int.mul_nonneg (a := A + a) (b := B - b) (by omega) (by omega)
  constructor <;> grind

private theorem ns_check_frame_orth_of_bv {s : VkabSurfModel} {scMax : Nat}
    (hscMax : scMax ≤ 1024) (hscHi : s.frameScale ≤ scMax)
    (huxB : nurbsSsiInSym s.ux (scMax : Int))
    (huyB : nurbsSsiInSym s.uy (scMax : Int))
    (huzB : nurbsSsiInSym s.uz (scMax : Int))
    (hvxB : nurbsSsiInSym s.vx (scMax : Int))
    (hvyB : nurbsSsiInSym s.vy (scMax : Int))
    (hvzB : nurbsSsiInSym s.vz (scMax : Int))
    (hwxB : nurbsSsiInSym s.wx (scMax : Int))
    (hwyB : nurbsSsiInSym s.wy (scMax : Int))
    (hwzB : nurbsSsiInSym s.wz (scMax : Int))
    (huuE : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.ux +
            BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.uy +
            BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.uz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (hvvE : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.vx +
            BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.vy +
            BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.vz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (hwwE : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.wx +
            BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.wy +
            BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.wz =
            BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale)
    (huvE : BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vx +
            BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vy +
            BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vz = 0)
    (hvwE : BitVec.ofInt 64 s.vx * BitVec.ofInt 64 s.wx +
            BitVec.ofInt 64 s.vy * BitVec.ofInt 64 s.wy +
            BitVec.ofInt 64 s.vz * BitVec.ofInt 64 s.wz = 0)
    (hwuE : BitVec.ofInt 64 s.wx * BitVec.ofInt 64 s.ux +
            BitVec.ofInt 64 s.wy * BitVec.ofInt 64 s.uy +
            BitVec.ofInt 64 s.wz * BitVec.ofInt 64 s.uz = 0)
    (hdetE : (BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vz -
              BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vy) * BitVec.ofInt 64 s.wx +
             (BitVec.ofInt 64 s.uz * BitVec.ofInt 64 s.vx -
              BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vz) * BitVec.ofInt 64 s.wy +
             (BitVec.ofInt 64 s.ux * BitVec.ofInt 64 s.vy -
              BitVec.ofInt 64 s.uy * BitVec.ofInt 64 s.vx) * BitVec.ofInt 64 s.wz =
             BitVec.ofNat 64 s.frameScale * BitVec.ofNat 64 s.frameScale *
               BitVec.ofNat 64 s.frameScale) :
    let sc : Int := (s.frameScale : Int)
    s.ux * s.ux + s.uy * s.uy + s.uz * s.uz = sc * sc ∧
    s.vx * s.vx + s.vy * s.vy + s.vz * s.vz = sc * sc ∧
    s.wx * s.wx + s.wy * s.wy + s.wz * s.wz = sc * sc ∧
    s.ux * s.vx + s.uy * s.vy + s.uz * s.vz = 0 ∧
    s.vx * s.wx + s.vy * s.wy + s.vz * s.wz = 0 ∧
    s.wx * s.ux + s.wy * s.uy + s.wz * s.uz = 0 ∧
    (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz = sc * sc * sc := by
  let scI : Int := (s.frameScale : Int)
  have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 scI := rfl
  have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  have hscB : -(1024 : Int) ≤ scI ∧ scI ≤ 1024 := by dsimp only [scI]; omega
  have huxB' : -(1024 : Int) ≤ s.ux ∧ s.ux ≤ 1024 := by unfold nurbsSsiInSym at huxB; omega
  have huyB' : -(1024 : Int) ≤ s.uy ∧ s.uy ≤ 1024 := by unfold nurbsSsiInSym at huyB; omega
  have huzB' : -(1024 : Int) ≤ s.uz ∧ s.uz ≤ 1024 := by unfold nurbsSsiInSym at huzB; omega
  have hvxB' : -(1024 : Int) ≤ s.vx ∧ s.vx ≤ 1024 := by unfold nurbsSsiInSym at hvxB; omega
  have hvyB' : -(1024 : Int) ≤ s.vy ∧ s.vy ≤ 1024 := by unfold nurbsSsiInSym at hvyB; omega
  have hvzB' : -(1024 : Int) ≤ s.vz ∧ s.vz ≤ 1024 := by unfold nurbsSsiInSym at hvzB; omega
  have hwxB' : -(1024 : Int) ≤ s.wx ∧ s.wx ≤ 1024 := by unfold nurbsSsiInSym at hwxB; omega
  have hwyB' : -(1024 : Int) ≤ s.wy ∧ s.wy ≤ 1024 := by unfold nurbsSsiInSym at hwyB; omega
  have hwzB' : -(1024 : Int) ≤ s.wz ∧ s.wz ≤ 1024 := by unfold nurbsSsiInSym at hwzB; omega
  have hs2B := ns_in_range_prod hscB hscB
  have hs3B := ns_in_range_prod hs2B hscB
  have huuB : -(3 * 1048576 : Int) ≤ s.ux * s.ux + s.uy * s.uy + s.uz * s.uz ∧
      s.ux * s.ux + s.uy * s.uy + s.uz * s.uz ≤ 3 * 1048576 := by
    have := ns_in_range_prod huxB' huxB'
    have := ns_in_range_prod huyB' huyB'
    have := ns_in_range_prod huzB' huzB'; omega
  have hvvB : -(3 * 1048576 : Int) ≤ s.vx * s.vx + s.vy * s.vy + s.vz * s.vz ∧
      s.vx * s.vx + s.vy * s.vy + s.vz * s.vz ≤ 3 * 1048576 := by
    have := ns_in_range_prod hvxB' hvxB'
    have := ns_in_range_prod hvyB' hvyB'
    have := ns_in_range_prod hvzB' hvzB'; omega
  have hwwB : -(3 * 1048576 : Int) ≤ s.wx * s.wx + s.wy * s.wy + s.wz * s.wz ∧
      s.wx * s.wx + s.wy * s.wy + s.wz * s.wz ≤ 3 * 1048576 := by
    have := ns_in_range_prod hwxB' hwxB'
    have := ns_in_range_prod hwyB' hwyB'
    have := ns_in_range_prod hwzB' hwzB'; omega
  have huvB : -(3 * 1048576 : Int) ≤ s.ux * s.vx + s.uy * s.vy + s.uz * s.vz ∧
      s.ux * s.vx + s.uy * s.vy + s.uz * s.vz ≤ 3 * 1048576 := by
    have := ns_in_range_prod huxB' hvxB'
    have := ns_in_range_prod huyB' hvyB'
    have := ns_in_range_prod huzB' hvzB'; omega
  have hvwB : -(3 * 1048576 : Int) ≤ s.vx * s.wx + s.vy * s.wy + s.vz * s.wz ∧
      s.vx * s.wx + s.vy * s.wy + s.vz * s.wz ≤ 3 * 1048576 := by
    have := ns_in_range_prod hvxB' hwxB'
    have := ns_in_range_prod hvyB' hwyB'
    have := ns_in_range_prod hvzB' hwzB'; omega
  have hwuB : -(3 * 1048576 : Int) ≤ s.wx * s.ux + s.wy * s.uy + s.wz * s.uz ∧
      s.wx * s.ux + s.wy * s.uy + s.wz * s.uz ≤ 3 * 1048576 := by
    have := ns_in_range_prod hwxB' huxB'
    have := ns_in_range_prod hwyB' huyB'
    have := ns_in_range_prod hwzB' huzB'; omega
  have hdetB : -(6 * 1073741824 : Int) ≤
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ∧
      (s.uy * s.vz - s.uz * s.vy) * s.wx + (s.uz * s.vx - s.ux * s.vz) * s.wy +
      (s.ux * s.vy - s.uy * s.vx) * s.wz ≤ 6 * 1073741824 := by
    have h1 := ns_in_range_prod huyB' hvzB'
    have h2 := ns_in_range_prod huzB' hvyB'
    have h3 := ns_in_range_prod huzB' hvxB'
    have h4 := ns_in_range_prod huxB' hvzB'
    have h5 := ns_in_range_prod huxB' hvyB'
    have h6 := ns_in_range_prod huyB' hvxB'
    have ha := ns_in_range_prod (a := s.uy * s.vz - s.uz * s.vy)
      (A := 2 * 1048576) (by omega) hwxB'
    have hb := ns_in_range_prod (a := s.uz * s.vx - s.ux * s.vz)
      (A := 2 * 1048576) (by omega) hwyB'
    have hc' := ns_in_range_prod (a := s.ux * s.vy - s.uy * s.vx)
      (A := 2 * 1048576) (by omega) hwzB'
    omega
  rw [hscEq] at huuE hvvE hwwE hdetE
  rw [h0Eq] at huvE hvwE hwuE
  simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at huuE hvvE hwwE huvE hvwE hwuE
  simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub] at hdetE
  exact
    ⟨(ns_bv64_ofInt_eq_iff (ns_inI64_of_sym huuB (by decide))
       (ns_inI64_of_sym hs2B (by decide))).mp huuE,
     (ns_bv64_ofInt_eq_iff (ns_inI64_of_sym hvvB (by decide))
       (ns_inI64_of_sym hs2B (by decide))).mp hvvE,
     (ns_bv64_ofInt_eq_iff (ns_inI64_of_sym hwwB (by decide))
       (ns_inI64_of_sym hs2B (by decide))).mp hwwE,
     (ns_bv64_ofInt_eq_iff (ns_inI64_of_sym huvB (by decide))
       ⟨by decide, by decide⟩).mp huvE,
     (ns_bv64_ofInt_eq_iff (ns_inI64_of_sym hvwB (by decide))
       ⟨by decide, by decide⟩).mp hvwE,
     (ns_bv64_ofInt_eq_iff (ns_inI64_of_sym hwuB (by decide))
       ⟨by decide, by decide⟩).mp hwuE,
     (ns_bv64_ofInt_eq_iff (ns_inI64_of_sym hdetB (by decide))
       (ns_inI64_of_sym hs3B (by decide))).mp hdetE⟩

/-! ## 1. `nurbsSsi_check_curve_wp` (Fn 6: `brep_nurbs_check_curve`) -/

/-- 6. `brep_nurbs_check_curve`: two-way validator returning `1#64 ↔ NurbsSsiCurveValid`. -/
public theorem nurbsSsi_check_curve_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiCheckCurveSpec xs m Q X →
      Func.wp Γ brep_nurbs_check_curve.body xs m Q X := by
  dsimp only [brep_nurbs_check_curve, nurbsSsiCheckCurveSpec]
  rintro ⟨cPtr, maxCtrlBv, cBndBv, wBndBv, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ | ⟨c, maxCtrl, cBnd, wBnd, hCNe, hMax16, hcBnd, hwBnd, rfl, rfl, rfl, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_nurbs_check_curve_body]
    sym =>
    fsteps_nogrp
  · have hHold : NsHoldPost (∀ rc : BitVec 64,
        (rc = 1#64 ↔ NurbsSsiCurveValid c maxCtrl cBnd wBnd) →
        (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF0 : NsHoldPost (¬ NurbsSsiCurveValid c maxCtrl cBnd wBnd → Q (0#64, ()) m) :=
      ⟨ns_val_ret0 hHold⟩
    rcases hRo with ⟨hdeg64, hnc64, hksR, hclen, hklen, ldeg, lnc, lks, hCtrlRo, hKnotRo⟩
    have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    have h3N : BitVec.toNat (3 : BitVec 64) = 3 := rfl
    have h0I : NurbsSsiInI64 0 := by unfold NurbsSsiInI64; omega
    have h1I : NurbsSsiInI64 1 := by unfold NurbsSsiInI64; omega
    have h8I : NurbsSsiInI64 8 := by unfold NurbsSsiInI64; omega
    dsimp only [Func.wp, brep_nurbs_check_curve_body]
    sym =>
    fsteps_nogrp
    ftactic => apply ns_wp_load64 ldeg
    fsteps_nogrp
    ftactic => apply ns_wp_load64 lnc
    fsteps_nogrp
    ftactic => apply ns_wp_load64 lks
    fsteps_nogrp
    · ftactic => exact hF0.val fun h => by have := h.2.2.1; omega
    · ftactic => exact hF0.val fun h => by have := h.2.2.2.1; omega
    · ftactic =>
        exact hF0.val fun h => by have := h.2.2.2.1; have := h.2.2.2.2.1; omega
    · ftactic => exact hF0.val fun h => by have := h.2.2.2.2.2.1; omega
    · ftactic =>
        have hlt := ns_slt_true hksR h1I hc
        exact hF0.val fun h => by have := h.2.2.2.2.2.2.1; omega
    · ftactic =>
        have hgt := ns_slt_true h8I hksR hc
        exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.1; omega
    ftactic =>
    rename_i hDegLoB hDegHiB hNcLoB hNcHiB hKsLoB
    have hDeg1 : 1 ≤ c.deg := by omega
    have hDeg3 : c.deg ≤ 3 := by omega
    have hNcLo : c.deg + 1 ≤ c.nCtrl := by omega
    have hNcHi : c.nCtrl ≤ maxCtrl := by omega
    have hKs1 : 1 ≤ c.knotScale := ns_slt_false hksR h1I hKsLoB
    have hKs8 : c.knotScale ≤ 8 := ns_slt_false h8I hksR hc
    clear hDegLoB hDegHiB hNcLoB hNcHiB hKsLoB hc ldeg lnc lks
    floop_inv
      (inv := fun (iBv, ()) ml =>
        ml = m ∧ iBv.toNat ≤ c.nCtrl ∧
        ∀ idx, idx < iBv.toNat →
          let p := nurbsSsiCtrlAt c.ctrl idx
          nurbsSsiInSym p.wx cBnd ∧ nurbsSsiInSym p.wy cBnd ∧
          nurbsSsiInSym p.wz cBnd ∧ 1 ≤ p.w ∧ p.w ≤ wBnd)
      (μ := fun (iBv, ()) => c.nCtrl - iBv.toNat)
    · fjump
      exact ⟨rfl, Nat.zero_le _, fun idx hidx => by omega⟩
    rename_i hIH1 hiLe hCtrlPrev
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hiLt : iBv.toNat < c.nCtrl := by omega
        have hI1 := ns_add1_toNat (x := iBv) (by omega)
        rcases hCtrlRo iBv.toNat (by omega) with ⟨hwxR, hwyR, hwzR, hwR, lwx, lwy, lwz, lw⟩
        rw [← ns_curve_ctrl_addr cPtr iBv (by omega)] at lwx lwy lwz lw
        apply ns_wp_load64 lwx
        sym =>
        fsteps_nogrp
        ftactic => apply ns_wp_load64 lwy
        fsteps_nogrp
        ftactic => apply ns_wp_load64 lwz
        fsteps_nogrp
        ftactic => apply ns_wp_load64 lw
        fsteps_nogrp
        · ftactic =>
            exact hF0.val fun h =>
              ns_shift_fail_var hwxR hcBnd hc (h.2.2.2.2.2.2.2.2.1 iBv.toNat hiLt).1
        · ftactic =>
            exact hF0.val fun h =>
              ns_shift_fail_var hwyR hcBnd hc (h.2.2.2.2.2.2.2.2.1 iBv.toNat hiLt).2.1
        · ftactic =>
            exact hF0.val fun h =>
              ns_shift_fail_var hwzR hcBnd hc (h.2.2.2.2.2.2.2.2.1 iBv.toNat hiLt).2.2.1
        · ftactic =>
            have hwLt := ns_slt_true hwR h1I hc
            exact hF0.val fun h => by
              have := (h.2.2.2.2.2.2.2.2.1 iBv.toNat hiLt).2.2.2.1; omega
        · ftactic =>
            rename_i hwGe1B
            have hw1 : 1 ≤ (nurbsSsiCtrlAt c.ctrl iBv.toNat).w := ns_slt_false hwR h1I hwGe1B
            exact hF0.val fun h =>
              ns_w_gt_fail hwR hw1 hwBnd hc (h.2.2.2.2.2.2.2.2.1 iBv.toNat hiLt).2.2.2.2
        · ftactic =>
            rw [hI1]; omega
        · ftactic =>
            rename_i hWxO hWyO hWzO hWLoO
            have hWxB := ns_shift_ok_var hwxR hcBnd hWxO
            have hWyB := ns_shift_ok_var hwyR hcBnd hWyO
            have hWzB := ns_shift_ok_var hwzR hcBnd hWzO
            have hw1 : 1 ≤ (nurbsSsiCtrlAt c.ctrl iBv.toNat).w := ns_slt_false hwR h1I hWLoO
            rw [ns_bv64_ofInt_toNat_of_nonneg hwR (by omega)] at hc
            have hwLe : (nurbsSsiCtrlAt c.ctrl iBv.toNat).w ≤ wBnd := by omega
            refine ⟨rfl, by rw [hI1]; omega, fun idx hidx => ?_⟩
            rw [hI1] at hidx
            by_cases heq : idx = iBv.toNat
            · subst heq; exact ⟨hWxB, hWyB, hWzB, hw1, hwLe⟩
            · exact hCtrlPrev idx (by omega)
    ftactic =>
    have hiEnd : iBv.toNat = c.nCtrl := by omega
    rw [hiEnd] at hCtrlPrev
    clear hIH1 hiLe hiEnd hc
    floop_inv
      (inv := fun (jBv, ()) ml =>
        ml = m ∧ jBv.toNat ≤ c.nCtrl + c.deg + 1 ∧
        ∀ idx, idx < jBv.toNat →
          let kj := nurbsSsiKnotAt c.knots idx
          (idx ≤ c.deg → kj = 0) ∧
          (c.nCtrl ≤ idx → kj = c.knotScale) ∧
          0 ≤ kj ∧ kj ≤ c.knotScale ∧
          (0 < idx → nurbsSsiKnotAt c.knots (idx - 1) ≤ kj))
      (μ := fun (jBv, ()) => c.nCtrl + c.deg + 1 - jBv.toNat)
    · fjump
      exact ⟨rfl, Nat.zero_le _, fun idx hidx => by omega⟩
    rename_i hIH2 hjLe hKnotPrev
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hjLt : jBv.toNat < c.nCtrl + c.deg + 1 := by omega
        have hJ1 := ns_add1_toNat (x := jBv) (by omega)
        obtain ⟨hkjR, lkj⟩ := hKnotRo jBv.toNat (by omega)
        rw [← ns_curve_knot_addr cPtr jBv (by omega)] at lkj
        apply ns_wp_load64 lkj
        sym =>
        fsteps_nogrp
        ftactic =>
        apply wp_join_group (ts := []) (P := fun () ml =>
          m = ml ∧ (jBv.toNat ≤ c.deg → nurbsSsiKnotAt c.knots jBv.toNat = 0))
        · rintro _ ⟨⟩ _ ⟨rfl, hKj0⟩
          sym =>
          fsteps_nogrp
          ftactic =>
          apply wp_join_group (ts := []) (P := fun () ml =>
            m = ml ∧ (c.nCtrl ≤ jBv.toNat → nurbsSsiKnotAt c.knots jBv.toNat = c.knotScale))
          · rintro _ ⟨⟩ _ ⟨rfl, hKjKs⟩
            sym =>
            fsteps_nogrp
            · ftactic =>
                have hlt := ns_slt_true hkjR h0I hc
                exact hF0.val fun h => by
                  have := (h.2.2.2.2.2.2.2.2.2.1 jBv.toNat hjLt).2.2.1; omega
            · ftactic =>
                have hgt := ns_slt_true hksR hkjR hc
                exact hF0.val fun h => by
                  have := (h.2.2.2.2.2.2.2.2.2.1 jBv.toNat hjLt).2.2.2.1; omega
            ftactic =>
            rename_i hKjGe0B
            have hKjGe0 : 0 ≤ nurbsSsiKnotAt c.knots jBv.toNat := ns_slt_false hkjR h0I hKjGe0B
            have hKjLeKs : nurbsSsiKnotAt c.knots jBv.toNat ≤ c.knotScale :=
              ns_slt_false hksR hkjR hc
            clear hKjGe0B hc
            apply wp_join_group (ts := []) (P := fun () ml =>
              m = ml ∧ (0 < jBv.toNat →
                nurbsSsiKnotAt c.knots (jBv.toNat - 1) ≤ nurbsSsiKnotAt c.knots jBv.toNat))
            · rintro _ ⟨⟩ _ ⟨rfl, hKjMono⟩
              sym =>
              fsteps_nogrp
              · ftactic =>
                  rw [hJ1]; omega
              · ftactic =>
                  refine ⟨rfl, by rw [hJ1]; omega, fun idx hidx => ?_⟩
                  rw [hJ1] at hidx
                  by_cases heq : idx = jBv.toNat
                  · subst heq; exact ⟨hKj0, hKjKs, hKjGe0, hKjLeKs, hKjMono⟩
                  · exact hKnotPrev idx (by omega)
            · intro _ _
              sym =>
              fsteps_nogrp
              · ftactic =>
                  have hjPos : 0 < jBv.toNat := by omega
                  obtain ⟨hkm1R, lkm1⟩ := hKnotRo (jBv.toNat - 1) (by omega)
                  rw [← ns_curve_knot_sub1_addr cPtr jBv hjPos (by omega)] at lkm1
                  apply ns_wp_load64 lkm1
                  sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hgt := ns_slt_true hkjR hkm1R hc
                      exact hF0.val fun h => by
                        have := (h.2.2.2.2.2.2.2.2.2.1 jBv.toNat hjLt).2.2.2.2 hjPos; omega
                  · ftactic =>
                      exact ⟨rfl, fun _ => ns_slt_false hkjR hkm1R hc⟩
              · ftactic =>
                  exact ⟨rfl, fun hpos => by omega⟩
          · intro _ _
            sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hjGeNB
                exact hF0.val fun h =>
                  hc ((ns_bv64_ofInt_eq_iff hkjR hksR).mpr
                    ((h.2.2.2.2.2.2.2.2.2.1 jBv.toNat hjLt).2.1 (by omega)))
            · ftactic =>
                exact ⟨rfl, fun _ => (ns_bv64_ofInt_eq_iff hkjR hksR).mp hc⟩
            · ftactic =>
                exact ⟨rfl, fun hge => by omega⟩
        · intro _ _
          sym =>
          fsteps_nogrp
          · ftactic =>
              rename_i hjLeDegB
              exact hF0.val fun h =>
                hc ((ns_bv64_ofInt_eq_iff hkjR h0I).mpr
                  ((h.2.2.2.2.2.2.2.2.2.1 jBv.toNat hjLt).1 (by omega)))
          · ftactic =>
              exact ⟨rfl, fun _ => (ns_bv64_ofInt_eq_iff hkjR h0I).mp hc⟩
          · ftactic =>
              exact ⟨rfl, fun hle => by omega⟩
    ftactic =>
    have hjEnd : jBv.toNat = c.nCtrl + c.deg + 1 := by omega
    rw [hjEnd] at hKnotPrev
    obtain ⟨hLastR, lLast⟩ := hKnotRo (c.nCtrl - 1) (by omega)
    have hLastAddr : cPtr + 544 + (BitVec.ofNat 64 c.nCtrl - 1) * 8 =
        cPtr + BitVec.ofNat 64 (544 + 8 * (c.nCtrl - 1)) := by
      have hSub := ns_curve_knot_sub1_addr cPtr (BitVec.ofNat 64 c.nCtrl)
        (by rw [ns_bv64_ofNat_toNat (by omega)]; omega)
        (by rw [ns_bv64_ofNat_toNat (by omega)]; omega)
      rwa [ns_bv64_ofNat_toNat (by omega)] at hSub
    rw [← hLastAddr] at lLast
    apply ns_wp_load64 lLast
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hge := ns_sle_true hksR hLastR hc
        exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2; omega
    · ftactic =>
        have hLastLt : nurbsSsiKnotAt c.knots (c.nCtrl - 1) < c.knotScale :=
          ns_sle_false hksR hLastR hc
        exact ns_val_ret1 hHold
          ⟨hclen, hklen, hDeg1, hDeg3, hNcLo, hNcHi, hKs1, hKs8,
           hCtrlPrev, hKnotPrev, hLastLt⟩

/-! ## 2. `nurbsSsi_check_patch_wp` (Fn 7: `brep_nurbs_check_patch`) -/

/-- 7. `brep_nurbs_check_patch`: two-way validator returning `1#64 ↔ NurbsSsiPatchValid`. -/
public theorem nurbsSsi_check_patch_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiCheckPatchSpec xs m Q X →
      Func.wp Γ brep_nurbs_check_patch.body xs m Q X := by
  dsimp only [brep_nurbs_check_patch, nurbsSsiCheckPatchSpec]
  rintro ⟨pPtr, cBndBv, wBndBv, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ | ⟨pm, cBnd, wBnd, hPNe, hcBnd, hwBnd, rfl, rfl, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_nurbs_check_patch_body]
    sym =>
    fsteps_nogrp
  · have hHold : NsHoldPost (∀ rc : BitVec 64,
        (rc = 1#64 ↔ NurbsSsiPatchValid pm cBnd wBnd) →
        (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF0 : NsHoldPost (¬ NurbsSsiPatchValid pm cBnd wBnd → Q (0#64, ()) m) :=
      ⟨ns_val_ret0 hHold⟩
    rcases hRo with ⟨hdu64, hdv64, hclen, ldu, ldv, hCtrlRo⟩
    have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
    have h3N : BitVec.toNat (3 : BitVec 64) = 3 := rfl
    have h1I : NurbsSsiInI64 1 := by unfold NurbsSsiInI64; omega
    dsimp only [Func.wp, brep_nurbs_check_patch_body]
    sym =>
    fsteps_nogrp
    ftactic => apply ns_wp_load64 ldu
    fsteps_nogrp
    ftactic => apply ns_wp_load64 ldv
    fsteps_nogrp
    · ftactic => exact hF0.val fun h => by have := h.2.1; omega
    · ftactic => exact hF0.val fun h => by have := h.2.2.1; omega
    · ftactic => exact hF0.val fun h => by have := h.2.2.2.1; omega
    · ftactic => exact hF0.val fun h => by have := h.2.2.2.2.1; omega
    ftactic =>
    rename_i hDuLoB hDuHiB hDvLoB
    have hDu1 : 1 ≤ pm.degU := by omega
    have hDu3 : pm.degU ≤ 3 := by omega
    have hDv1 : 1 ≤ pm.degV := by omega
    have hDv3 : pm.degV ≤ 3 := by omega
    clear hDuLoB hDuHiB hDvLoB hc ldu ldv
    floop_inv
      (inv := fun (iBv, ()) ml =>
        ml = m ∧ iBv.toNat ≤ pm.degU + 1 ∧
        ∀ ii jj, ii < iBv.toNat → jj ≤ pm.degV →
          let pt := nurbsSsiCtrlAt pm.ctrl (ii * 4 + jj)
          nurbsSsiInSym pt.wx cBnd ∧ nurbsSsiInSym pt.wy cBnd ∧
          nurbsSsiInSym pt.wz cBnd ∧ 1 ≤ pt.w ∧ pt.w ≤ wBnd)
      (μ := fun (iBv, ()) => pm.degU + 1 - iBv.toNat)
    · fjump
      exact ⟨rfl, Nat.zero_le _, fun ii _ hii _ => by omega⟩
    rename_i hIHOuter hiLe hOuterPrev
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hiLeU : iBv.toNat ≤ pm.degU := by omega
        have hI1 := ns_add1_toNat (x := iBv) (by omega)
        clear hc
        floop_inv
          (inv := fun (jBv, ()) ml =>
            ml = m ∧ jBv.toNat ≤ pm.degV + 1 ∧
            ∀ jj, jj < jBv.toNat →
              let pt := nurbsSsiCtrlAt pm.ctrl (iBv.toNat * 4 + jj)
              nurbsSsiInSym pt.wx cBnd ∧ nurbsSsiInSym pt.wy cBnd ∧
              nurbsSsiInSym pt.wz cBnd ∧ 1 ≤ pt.w ∧ pt.w ≤ wBnd)
          (μ := fun (jBv, ()) => pm.degV + 1 - jBv.toNat)
        · fjump
          exact ⟨rfl, Nat.zero_le _, fun jj hjj => by omega⟩
        rename_i hIHInner hjLe hInnerPrev
        sym =>
        fsteps_nogrp
        · ftactic =>
            have hjLeV : jBv.toNat ≤ pm.degV := by omega
            have hJ1 := ns_add1_toNat (x := jBv) (by omega)
            rcases hCtrlRo (iBv.toNat * 4 + jBv.toNat) (by omega) with
              ⟨hwxR, hwyR, hwzR, hwR, lwx, lwy, lwz, lw⟩
            rw [← ns_patch_ctrl_addr pPtr iBv jBv (by omega) (by omega)] at lwx lwy lwz lw
            apply ns_wp_load64 lwx
            sym =>
            fsteps_nogrp
            ftactic => apply ns_wp_load64 lwy
            fsteps_nogrp
            ftactic => apply ns_wp_load64 lwz
            fsteps_nogrp
            ftactic => apply ns_wp_load64 lw
            fsteps_nogrp
            · ftactic =>
                exact hF0.val fun h =>
                  ns_shift_fail_var hwxR hcBnd hc
                    (h.2.2.2.2.2 iBv.toNat jBv.toNat hiLeU hjLeV).1
            · ftactic =>
                exact hF0.val fun h =>
                  ns_shift_fail_var hwyR hcBnd hc
                    (h.2.2.2.2.2 iBv.toNat jBv.toNat hiLeU hjLeV).2.1
            · ftactic =>
                exact hF0.val fun h =>
                  ns_shift_fail_var hwzR hcBnd hc
                    (h.2.2.2.2.2 iBv.toNat jBv.toNat hiLeU hjLeV).2.2.1
            · ftactic =>
                have hwLt := ns_slt_true hwR h1I hc
                exact hF0.val fun h => by
                  have := (h.2.2.2.2.2 iBv.toNat jBv.toNat hiLeU hjLeV).2.2.2.1; omega
            · ftactic =>
                rename_i hwGe1B
                have hw1 : 1 ≤ (nurbsSsiCtrlAt pm.ctrl (iBv.toNat * 4 + jBv.toNat)).w :=
                  ns_slt_false hwR h1I hwGe1B
                exact hF0.val fun h =>
                  ns_w_gt_fail hwR hw1 hwBnd hc
                    (h.2.2.2.2.2 iBv.toNat jBv.toNat hiLeU hjLeV).2.2.2.2
            · ftactic =>
                rw [hJ1]; omega
            · ftactic =>
                rename_i hWxO hWyO hWzO hWLoO
                have hWxB := ns_shift_ok_var hwxR hcBnd hWxO
                have hWyB := ns_shift_ok_var hwyR hcBnd hWyO
                have hWzB := ns_shift_ok_var hwzR hcBnd hWzO
                have hw1 : 1 ≤ (nurbsSsiCtrlAt pm.ctrl (iBv.toNat * 4 + jBv.toNat)).w :=
                  ns_slt_false hwR h1I hWLoO
                rw [ns_bv64_ofInt_toNat_of_nonneg hwR (by omega)] at hc
                have hwLe : (nurbsSsiCtrlAt pm.ctrl (iBv.toNat * 4 + jBv.toNat)).w ≤ wBnd := by
                  omega
                refine ⟨rfl, by rw [hJ1]; omega, fun jj hjj => ?_⟩
                rw [hJ1] at hjj
                by_cases heq : jj = jBv.toNat
                · subst heq; exact ⟨hWxB, hWyB, hWzB, hw1, hwLe⟩
                · exact hInnerPrev jj (by omega)
        · ftactic =>
            rw [hI1]; omega
        · ftactic =>
            have hjEnd : jBv.toNat = pm.degV + 1 := by omega
            refine ⟨rfl, by rw [hI1]; omega, fun ii jj hii hjj => ?_⟩
            rw [hI1] at hii
            by_cases heq : ii = iBv.toNat
            · subst heq; exact hInnerPrev jj (by omega)
            · exact hOuterPrev ii jj (by omega) hjj
    ftactic =>
    have hiEnd : iBv.toNat = pm.degU + 1 := by omega
    exact ns_val_ret1 hHold
      ⟨hclen, hDu1, hDu3, hDv1, hDv3, fun ii jj hii hjj => hOuterPrev ii jj (by omega) hjj⟩

/-! ## 3. `nurbsSsi_check_frame_wp` (Fn 8: `brep_nurbs_check_frame`) -/

/-- 8. `brep_nurbs_check_frame`: two-way validator returning `1#64 ↔ NurbsSsiFrameValid`. -/
public theorem nurbsSsi_check_frame_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiCheckFrameSpec xs m Q X →
      Func.wp Γ brep_nurbs_check_frame.body xs m Q X := by
  dsimp only [brep_nurbs_check_frame, nurbsSsiCheckFrameSpec]
  rintro ⟨fPtr, scMaxBv, cBndBv, ⟨⟩⟩ m Q X
    (⟨rfl, hQ0⟩ | ⟨s, scMax, cBnd, hFNe, hScMax, hcBnd, rfl, rfl, hRo, hQ⟩)
  · dsimp only [Func.wp, brep_nurbs_check_frame_body]
    sym =>
    fsteps_nogrp
  · have hHold : NsHoldPost (∀ rc : BitVec 64,
        (rc = 1#64 ↔ NurbsSsiFrameValid s scMax cBnd) →
        (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF0 : NsHoldPost (¬ NurbsSsiFrameValid s scMax cBnd → Q (0#64, ()) m) :=
      ⟨ns_val_ret0 hHold⟩
    rcases hRo with ⟨_, _, hsc64, hcxR, hcyR, hczR, huxR, huyR, huzR,
      hvxR, hvyR, hvzR, hwxR, hwyR, hwzR, _, _,
      _, _, lsc, lcx, lcy, lcz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, _, _⟩
    have hscN := ns_bv64_ofNat_toNat hsc64
    have hScLt60 : scMax < 2 ^ 60 := by omega
    have hCBndLt60 : cBnd < 2 ^ 60 := by omega
    dsimp only [Func.wp, brep_nurbs_check_frame_body]
    sym =>
    fsteps_nogrp
    ftactic => apply ns_wp_load64 lsc
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => by
          have hsc0 : s.frameScale = 0 := by
            have := congrArg BitVec.toNat hc; rw [hscN] at this; exact this
          have := h.1; omega
    · ftactic =>
        exact hF0.val fun h => by have := h.2.1; omega
    ftactic =>
    rename_i hscNe0
    have hscLo : 1 ≤ s.frameScale := by
      have h0 : s.frameScale ≠ 0 := fun h0 => hscNe0 (by rw [h0]; rfl)
      omega
    have hscHi : s.frameScale ≤ scMax := by omega
    apply ns_wp_load64 lcx
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hcxR hCBndLt60 (fun hN => hF0.val fun h => hN h.2.2.1)
    intro hcxB
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lcy
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hcyR hCBndLt60 (fun hN => hF0.val fun h => hN h.2.2.2.1)
    intro hcyB
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lcz
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hczR hCBndLt60 (fun hN => hF0.val fun h => hN h.2.2.2.2.1)
    intro hczB
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lux
    apply ns_add_vi; dsimp only; apply ns_wp_load64 luy
    apply ns_add_vi; dsimp only; apply ns_wp_load64 luz
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lvx
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lvy
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lvz
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lwx
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lwy
    apply ns_add_vi; dsimp only; apply ns_wp_load64 lwz
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz huxR hScLt60 (fun hN => hF0.val fun h => hN h.2.2.2.2.2.1)
    intro huxB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz huyR hScLt60 (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.1)
    intro huyB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz huzR hScLt60 (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.1)
    intro huzB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hvxR hScLt60 (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.2.1)
    intro hvxB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hvyR hScLt60 (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.2.2.1)
    intro hvyB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hvzR hScLt60
      (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.2.2.2.1)
    intro hvzB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hwxR hScLt60
      (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hwxB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hwyR hScLt60
      (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hwyB
    apply ns_add_vv; dsimp only
    apply ns_wp_ugt_shift_jnz hwzR hScLt60
      (fun hN => hF0.val fun h => hN h.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    intro hwzB
    have hSaved : NsHoldPost (scMax ≤ 1024 ∧ 1 ≤ s.frameScale ∧ s.frameScale ≤ scMax ∧
        nurbsSsiInSym s.cx cBnd ∧ nurbsSsiInSym s.cy cBnd ∧ nurbsSsiInSym s.cz cBnd ∧
        nurbsSsiInSym s.ux scMax ∧ nurbsSsiInSym s.uy scMax ∧ nurbsSsiInSym s.uz scMax ∧
        nurbsSsiInSym s.vx scMax ∧ nurbsSsiInSym s.vy scMax ∧ nurbsSsiInSym s.vz scMax ∧
        nurbsSsiInSym s.wx scMax ∧ nurbsSsiInSym s.wy scMax ∧ nurbsSsiInSym s.wz scMax) :=
      ⟨⟨hScMax, hscLo, hscHi, hcxB, hcyB, hczB,
        huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB⟩⟩
    clear hcxB hcyB hczB huxB huyB huzB hvxB hvyB hvzB hwxB hwyB hwzB
      hscLo hscHi hscNe0 hc hscN hScLt60 hCBndLt60
      lsc lcx lcy lcz lux luy luz lvx lvy lvz lwx lwy lwz
      hcxR hcyR hczR huxR huyR huzR hvxR hvyR hvzR hwxR hwyR hwzR
      hsc64 hcBnd hScMax hFNe
    sym =>
    fsteps_nogrp
    · ftactic =>
        have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
        rw [hscEq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hc
        exact hF0.val fun h => hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
        rw [hscEq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hc
        exact hF0.val fun h => hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
        rw [hscEq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hc
        exact hF0.val fun h =>
          hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
        rw [h0Eq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hc
        exact hF0.val fun h =>
          hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
        rw [h0Eq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hc
        exact hF0.val fun h =>
          hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        have h0Eq : (0 : BitVec 64) = BitVec.ofInt 64 0 := rfl
        rw [h0Eq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add] at hc
        exact hF0.val fun h =>
          hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
    · ftactic =>
        have hscEq : BitVec.ofNat 64 s.frameScale = BitVec.ofInt 64 (s.frameScale : Int) := rfl
        rw [hscEq] at hc
        simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_sub] at hc
        exact hF0.val fun h =>
          hc (congrArg (BitVec.ofInt 64) h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
    ftactic =>
    rename_i huuE hvvE hwwE huvE hvwE hwuE
    rcases hSaved.val with ⟨hScMax, hscLo, hscHi, hcxB, hcyB, hczB,
      huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB⟩
    obtain ⟨huu, hvv, hww, huv, hvw, hwu, hdet⟩ :=
      ns_check_frame_orth_of_bv hScMax hscHi
        huxB huyB huzB hvxB hvyB hvzB hwxB hwyB hwzB
        huuE hvvE hwwE huvE hvwE hwuE hc
    exact ns_val_ret1 hHold
      ⟨hscLo, hscHi, hcxB, hcyB, hczB,
       huxB, huyB, huzB, hvxB, hvyB, hvzB, hwxB, hwyB, hwzB,
       huu, hvv, hww, huv, hvw, hwu, hdet⟩

/-! ## 4. `nurbsSsi_check_ray_inputs_wp` (Fn 36: `brep_nurbs_check_ray_inputs`) -/

/-- 36. `brep_nurbs_check_ray_inputs`: two-way validator returning
`1#64 ↔ NurbsSsiRayInputsValid`. -/
public theorem nurbsSsi_check_ray_inputs_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiCheckRayInputsSpec xs m Q X →
      Func.wp Γ brep_nurbs_check_ray_inputs.body xs m Q X := by
  dsimp only [brep_nurbs_check_ray_inputs, nurbsSsiCheckRayInputsSpec]
  rintro ⟨rPtr, bPtr, hPtr, ⟨⟩⟩ m Q X
    (⟨hNull, hQ0⟩ | ⟨ray, box, hint, hRNe, hBNe, hHNe, hRayRo, hBoxRo, hHintRo, hQ⟩)
  · rcases hNull with rfl | rfl | rfl
    · dsimp only [Func.wp, brep_nurbs_check_ray_inputs_body]
      sym =>
      fsteps_nogrp
    · dsimp only [Func.wp, brep_nurbs_check_ray_inputs_body]
      sym =>
      fsteps_nogrp
    · dsimp only [Func.wp, brep_nurbs_check_ray_inputs_body]
      sym =>
      fsteps_nogrp
  · have hHold : NsHoldPost (∀ rc : BitVec 64,
        (rc = 1#64 ↔ NurbsSsiRayInputsValid ray box hint) →
        (rc = 0#64 ∨ rc = 1#64) → Q (rc, ()) m) := ⟨hQ⟩
    clear hQ
    have hF0 : NsHoldPost (¬ NurbsSsiRayInputsValid ray box hint → Q (0#64, ()) m) :=
      ⟨ns_val_ret0 hHold⟩
    rcases hRayRo with ⟨hoxR, hoyR, hozR, hdxR, hdyR, hdzR, hsdR,
      lox, loy, loz, ldx, ldy, ldz, lsd⟩
    rcases hBoxRo with ⟨huLoR, huHiR, hvLoR, hvHiR, htLoR, htHiR, hbdR,
      luLo, luHi, lvLo, lvHi, ltLo, ltHi, lbd⟩
    rcases hHintRo with ⟨hyLen, hydR, lyd, hyAt⟩
    have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
    have h9N : BitVec.toNat (9 : BitVec 64) = 9 := rfl
    have h0I : NurbsSsiInI64 0 := by unfold NurbsSsiInI64; omega
    have h1I : NurbsSsiInI64 1 := by unfold NurbsSsiInI64; omega
    have h16I : NurbsSsiInI64 16 := by unfold NurbsSsiInI64; omega
    have h1024I : NurbsSsiInI64 1024 := by unfold NurbsSsiInI64; omega
    dsimp only [Func.wp, brep_nurbs_check_ray_inputs_body]
    sym =>
    fsteps_nogrp
    ftactic => apply ns_wp_load64 lsd
    fsteps_nogrp
    · ftactic =>
        have hlt := ns_slt_true hsdR h1I hc
        exact hF0.val fun h => by have := h.1; omega
    ftactic =>
      have hsd1 : 1 ≤ ray.scaleDen := ns_slt_false hsdR h1I hc
      apply ns_wp_load64 lsd
    fsteps_nogrp
    · ftactic =>
        have hgt := ns_slt_true h16I hsdR hc
        exact hF0.val fun h => by have := h.2.1; omega
    ftactic =>
      have hsd16 : ray.scaleDen ≤ 16 := ns_slt_false h16I hsdR hc
      apply ns_wp_load64 lox
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => ns_bv64_shift_fail hoxR (B := 256) (by decide) hc h.2.2.1
    ftactic =>
      have hoxB := ns_bv64_shift_ok hoxR (B := 256) (by decide) hc
      apply ns_wp_load64 loy
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => ns_bv64_shift_fail hoyR (B := 256) (by decide) hc h.2.2.2.1
    ftactic =>
      have hoyB := ns_bv64_shift_ok hoyR (B := 256) (by decide) hc
      apply ns_wp_load64 loz
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => ns_bv64_shift_fail hozR (B := 256) (by decide) hc h.2.2.2.2.1
    ftactic =>
      have hozB := ns_bv64_shift_ok hozR (B := 256) (by decide) hc
      apply ns_wp_load64 ldx
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => ns_bv64_shift_fail hdxR (B := 256) (by decide) hc h.2.2.2.2.2.1
    ftactic =>
      have hdxB := ns_bv64_shift_ok hdxR (B := 256) (by decide) hc
      apply ns_wp_load64 ldy
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h => ns_bv64_shift_fail hdyR (B := 256) (by decide) hc h.2.2.2.2.2.2.1
    ftactic =>
      have hdyB := ns_bv64_shift_ok hdyR (B := 256) (by decide) hc
      apply ns_wp_load64 ldz
    fsteps_nogrp
    · ftactic =>
        exact hF0.val fun h =>
          ns_bv64_shift_fail hdzR (B := 256) (by decide) hc h.2.2.2.2.2.2.2.1
    ftactic =>
    have hdzB := ns_bv64_shift_ok hdzR (B := 256) (by decide) hc
    apply wp_join_group (ts := []) (P := fun () ml =>
      m = ml ∧ (ray.dx ≠ 0 ∨ ray.dy ≠ 0 ∨ ray.dz ≠ 0))
    · rintro _ ⟨⟩ _ ⟨rfl, hdNz⟩
      sym =>
      fsteps_nogrp
      ftactic => apply ns_wp_load64 lbd
      fsteps_nogrp
      · ftactic =>
          have hlt := ns_slt_true hbdR h1I hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.1; omega
      · ftactic =>
          have hgt := ns_slt_true h1024I hbdR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        rename_i hbdLoB
        have hbd1 : 1 ≤ box.boxDen := ns_slt_false hbdR h1I hbdLoB
        have hbd1024 : box.boxDen ≤ 1024 := ns_slt_false h1024I hbdR hc
        apply ns_wp_load64 luLo
      fsteps_nogrp
      · ftactic =>
          have hlt := ns_slt_true huLoR h0I hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have huLo0 : 0 ≤ box.uLo := ns_slt_false huLoR h0I hc
        apply ns_wp_load64 luLo
      fsteps_nogrp
      ftactic => apply ns_wp_load64 luHi
      fsteps_nogrp
      · ftactic =>
          have hge := ns_sle_true huHiR huLoR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have huLt : box.uLo < box.uHi := ns_sle_false huHiR huLoR hc
        apply ns_wp_load64 luHi
      fsteps_nogrp
      · ftactic =>
          have hgt := ns_slt_true hbdR huHiR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have huHiLe : box.uHi ≤ box.boxDen := ns_slt_false hbdR huHiR hc
        apply ns_wp_load64 lvLo
      fsteps_nogrp
      · ftactic =>
          have hlt := ns_slt_true hvLoR h0I hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have hvLo0 : 0 ≤ box.vLo := ns_slt_false hvLoR h0I hc
        apply ns_wp_load64 lvLo
      fsteps_nogrp
      ftactic => apply ns_wp_load64 lvHi
      fsteps_nogrp
      · ftactic =>
          have hge := ns_sle_true hvHiR hvLoR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have hvLt : box.vLo < box.vHi := ns_sle_false hvHiR hvLoR hc
        apply ns_wp_load64 lvHi
      fsteps_nogrp
      · ftactic =>
          have hgt := ns_slt_true hbdR hvHiR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have hvHiLe : box.vHi ≤ box.boxDen := ns_slt_false hbdR hvHiR hc
        apply ns_wp_load64 ltLo
      fsteps_nogrp
      · ftactic =>
          have hle := ns_sle_true htLoR h0I hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have htLoPos : 0 < box.tLo := ns_sle_false htLoR h0I hc
        apply ns_wp_load64 ltLo
      fsteps_nogrp
      ftactic => apply ns_wp_load64 ltHi
      fsteps_nogrp
      · ftactic =>
          have hge := ns_sle_true htHiR htLoR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have htLt : box.tLo < box.tHi := ns_sle_false htHiR htLoR hc
        have h16bdEq : (16 : BitVec 64) * BitVec.ofInt 64 box.boxDen =
            BitVec.ofInt 64 (16 * box.boxDen) := ns_bv64_ofInt_mul 16 box.boxDen
        have h16bdR : NurbsSsiInI64 (16 * box.boxDen) := by unfold NurbsSsiInI64; omega
        apply ns_wp_load64 ltHi
      fsteps_nogrp
      · ftactic =>
          rw [h16bdEq] at hc
          have hgt := ns_slt_true h16bdR htHiR hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        rw [h16bdEq] at hc
        have htHiLe : box.tHi ≤ 16 * box.boxDen := ns_slt_false h16bdR htHiR hc
        apply ns_wp_load64 lyd
      fsteps_nogrp
      · ftactic =>
          have hlt := ns_slt_true hydR h1I hc
          exact hF0.val fun h => by have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
        have hyd1 : 1 ≤ hint.yDen := ns_slt_false hydR h1I hc
        apply ns_wp_load64 lyd
      fsteps_nogrp
      · ftactic =>
          have hgt := ns_slt_true h1024I hydR hc
          exact hF0.val fun h => by
            have := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
      ftactic =>
      have hyd1024 : hint.yDen ≤ 1024 := ns_slt_false h1024I hydR hc
      floop_inv
        (inv := fun (kBv, ()) ml =>
          ml = m ∧ kBv.toNat ≤ 9 ∧
          ∀ idx, idx < kBv.toNat → nurbsSsiInSym (nurbsSsiHintAt hint idx) 4096)
        (μ := fun (kBv, ()) => 9 - kBv.toNat)
      · fjump
        exact ⟨rfl, Nat.zero_le _, fun idx hidx => by omega⟩
      rename_i hIH hkLe hYPrev
      sym =>
      fsteps_nogrp
      · ftactic =>
          have hkLt : kBv.toNat < 9 := by omega
          have hK1 := ns_add1_toNat (x := kBv) (by omega)
          obtain ⟨hykR, lyk⟩ := hyAt kBv.toNat hkLt
          rw [← ns_hint_y_addr hPtr kBv hkLt] at lyk
          apply ns_wp_load64 lyk
          sym =>
          fsteps_nogrp
          · ftactic =>
              exact hF0.val fun h =>
                ns_bv64_shift_fail hykR (B := 4096) (by decide) hc
                  (h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 kBv.toNat hkLt)
          · ftactic =>
              rw [hK1]; omega
          · ftactic =>
              have hykB := ns_bv64_shift_ok hykR (B := 4096) (by decide) hc
              refine ⟨rfl, by rw [hK1]; omega, fun idx hidx => ?_⟩
              rw [hK1] at hidx
              by_cases heq : idx = kBv.toNat
              · subst heq; exact hykB
              · exact hYPrev idx (by omega)
      ftactic =>
      have hkEnd : kBv.toNat = 9 := by omega
      rw [hkEnd] at hYPrev
      exact ns_val_ret1 hHold
        ⟨hsd1, hsd16, hoxB, hoyB, hozB, hdxB, hdyB, hdzB, hdNz,
         hbd1, hbd1024, huLo0, huLt, huHiLe, hvLo0, hvLt, hvHiLe,
         htLoPos, htLt, htHiLe, hyLen, hyd1, hyd1024, hYPrev⟩
    · intro _ _
      sym =>
      fsteps_nogrp
      ftactic => apply ns_wp_load64 ldx
      fsteps_nogrp
      · ftactic =>
          have hdx0 : ray.dx = 0 := (ns_bv64_ofInt_eq_iff hdxR h0I).mp hc
          apply ns_wp_load64 ldy
          sym =>
          fsteps_nogrp
          · ftactic =>
              have hdy0 : ray.dy = 0 := (ns_bv64_ofInt_eq_iff hdyR h0I).mp hc
              apply ns_wp_load64 ldz
              sym =>
              fsteps_nogrp
              · ftactic =>
                  have hdz0 : ray.dz = 0 := (ns_bv64_ofInt_eq_iff hdzR h0I).mp hc
                  exact hF0.val fun h => by
                    rcases h.2.2.2.2.2.2.2.2.1 with h1 | h2 | h3
                    · exact h1 hdx0
                    · exact h2 hdy0
                    · exact h3 hdz0
              · ftactic =>
                  exact ⟨rfl, Or.inr (Or.inr fun h0 => hc (by rw [h0]; rfl))⟩
          · ftactic =>
              exact ⟨rfl, Or.inr (Or.inl fun h0 => hc (by rw [h0]; rfl))⟩
      · ftactic =>
          exact ⟨rfl, Or.inl fun h0 => hc (by rw [h0]; rfl)⟩

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_check_curve_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_check_patch_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_check_frame_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_check_ray_inputs_wp

end LeanQbe.T.Examples.BRep.Proofs
