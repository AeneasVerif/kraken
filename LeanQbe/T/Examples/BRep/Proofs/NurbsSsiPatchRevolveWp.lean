/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.NurbsSsi
public import LeanQbe.T.Examples.BRep.Spec.NurbsSsi
public import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiWpHelpers
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiMath
import LeanQbe.T.Examples.BRep.Proofs.NurbsSsiPatchMath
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
# FrameCalc V2.10 WP Proofs: Patch Subdivision & Revolution (`18`–`23`, Exports 3 & 4)
  (`BRep/Proofs/NurbsSsiPatchRevolveWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `100% #assert_std3`) total-correctness WP proofs for
Functions `18`–`23` of `NativeBRepNurbsSsi`:
18. `nurbsSsi_patch_axis_bound_wp`
19. `nurbsSsi_patch_write_aabb_wp`
20. `nurbsSsi_subdiv_line_wp`
21. `nurbsSsi_subdivide_patch_uv_wp` **[EXPORT 3]**
22. `nurbsSsi_revolve_quad_wp`
23. `nurbsSsi_revolve_curve_patch_wp` **[EXPORT 4]**
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.NurbsSsi
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 0. Shared Load/Store, BitVec, Range & Ctrl-Mask Helpers -/

private theorem ns_wp_load64_eq {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {a' v : BitVec 64}
    {k : BitVec 64 → Expr Val Cont rs}
    (heq : a.val = a') (h : loadVal m i64 a' = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 a k) m := ⟨v, heq ▸ h, hk⟩

private theorem ns_wp_load64_ro_frame {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost}
    {m : Mem 64} {a : Arg Val i64} {a' v : BitVec 64} {P R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs}
    (hm : (P ⋆ R) m) (hR : ∀ mR, R mR → loadVal mR i64 a' = some v)
    (heq : a.val = a') (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 a k) m := by
  obtain ⟨m1, m2, hu, hdj, hP, hm2⟩ := sep_iff.mp hm
  have h1 : (P ⋆ Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, hP, rfl⟩
  have hEq : (Eq m2 ⋆ P) m := by fperm h1
  exact ⟨v, heq ▸ loadVal_frame hEq (hR m2 hm2), hk⟩

private theorem ns_wp_store64_val_eq {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {a v : Arg Val i64} {a' w0 v' : BitVec 64} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs}
    (heqA : a.val = a') (heqV : v.val = v')
    (h : (cell64 a' w0 ⋆ R) m)
    (hk : ∀ m', (cell64 a' v' ⋆ R) m' → wp Γ Q X k m') :
    wp Γ Q X (Expr.store (t := i64) v a k) m := by
  rw [← heqA] at h
  obtain ⟨st, hm'⟩ := store_cell64 v.val h
  exact ⟨st, hk _ (heqA ▸ heqV ▸ hm')⟩

private theorem ns_slt_true {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true) : a < b := by
  rw [ns_bv64_slt_iff ha hb] at h; exact of_decide_eq_true h
private theorem ns_slt_false {a b : Int} (ha : NurbsSsiInI64 a) (hb : NurbsSsiInI64 b)
    (h : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false) : b ≤ a := by
  rw [ns_bv64_slt_iff ha hb] at h; have := of_decide_eq_false h; omega

private theorem ns_bv64_2_mul (a : Int) :
    (2 : BitVec 64) * BitVec.ofInt 64 a = BitVec.ofInt 64 (2 * a) := by
  rw [show (2 : BitVec 64) = BitVec.ofInt 64 2 from by decide, ns_bv64_ofInt_mul]
private theorem ns_bv64_3_mul (a : Int) :
    (3 : BitVec 64) * BitVec.ofInt 64 a = BitVec.ofInt 64 (3 * a) := by
  rw [show (3 : BitVec 64) = BitVec.ofInt 64 3 from by decide, ns_bv64_ofInt_mul]
private theorem ns_bv64_4_mul (a : Int) :
    (4 : BitVec 64) * BitVec.ofInt 64 a = BitVec.ofInt 64 (4 * a) := by
  rw [show (4 : BitVec 64) = BitVec.ofInt 64 4 from by decide, ns_bv64_ofInt_mul]
private theorem ns_bv64_8_mul (a : Int) :
    (8 : BitVec 64) * BitVec.ofInt 64 a = BitVec.ofInt 64 (8 * a) := by
  rw [show (8 : BitVec 64) = BitVec.ofInt 64 8 from by decide, ns_bv64_ofInt_mul]
private theorem ns_bv64_mul_1024 (a : Int) :
    BitVec.ofInt 64 a * (1024 : BitVec 64) = BitVec.ofInt 64 (a * 1024) := by
  rw [show (1024 : BitVec 64) = BitVec.ofInt 64 1024 from by decide, ns_bv64_ofInt_mul]
private theorem ns_bv64_0_sub (a : Int) :
    (0 : BitVec 64) - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  rw [show (0 : BitVec 64) = BitVec.ofInt 64 0 from by decide, ns_bv64_ofInt_sub, Int.zero_sub]
private theorem ns_bv64_2_mul_add (a b : Int) :
    (2 : BitVec 64) * (BitVec.ofInt 64 a + BitVec.ofInt 64 b) =
      BitVec.ofInt 64 (2 * (a + b)) := by rw [ns_bv64_ofInt_add, ns_bv64_2_mul]
private theorem ns_bv64_4_mul_add (a b : Int) :
    (4 : BitVec 64) * (BitVec.ofInt 64 a + BitVec.ofInt 64 b) =
      BitVec.ofInt 64 (4 * (a + b)) := by rw [ns_bv64_ofInt_add, ns_bv64_4_mul]
private theorem ns_bv64_d2_mid (a b c : Int) :
    BitVec.ofInt 64 a + (2 : BitVec 64) * BitVec.ofInt 64 b + BitVec.ofInt 64 c =
      BitVec.ofInt 64 (a + 2 * b + c) := by
  rw [ns_bv64_2_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_add]
private theorem ns_bv64_2_d2_mid (a b c : Int) :
    (2 : BitVec 64) * (BitVec.ofInt 64 a + (2 : BitVec 64) * BitVec.ofInt 64 b +
      BitVec.ofInt 64 c) = BitVec.ofInt 64 (2 * (a + 2 * b + c)) := by
  rw [ns_bv64_d2_mid, ns_bv64_2_mul]
private theorem ns_bv64_d3_mid (a b c d : Int) :
    BitVec.ofInt 64 a + (3 : BitVec 64) * BitVec.ofInt 64 b +
      (3 : BitVec 64) * BitVec.ofInt 64 c + BitVec.ofInt 64 d =
      BitVec.ofInt 64 ((a + 3 * b) + (3 * c + d)) := by
  rw [ns_bv64_3_mul, ns_bv64_3_mul, ns_bv64_ofInt_add, ns_bv64_ofInt_add, ns_bv64_ofInt_add]
  exact congrArg (BitVec.ofInt 64) (by omega)
private theorem ns_bv64_rev_pt0 (sc w c z wz r e0 : Int) :
    BitVec.ofInt 64 sc * BitVec.ofInt 64 w * BitVec.ofInt 64 c +
      BitVec.ofInt 64 z * BitVec.ofInt 64 wz + BitVec.ofInt 64 r * BitVec.ofInt 64 e0 =
      BitVec.ofInt 64 (sc * w * c + z * wz + r * e0) := by
  simp only [ns_bv64_ofInt_mul, ns_bv64_ofInt_add]
private theorem ns_bv64_rev_pt1 (sc w c z wz r e0 e1 : Int) :
    BitVec.ofInt 64 sc * BitVec.ofInt 64 w * BitVec.ofInt 64 c +
      BitVec.ofInt 64 z * BitVec.ofInt 64 wz +
      BitVec.ofInt 64 r * (BitVec.ofInt 64 e0 + BitVec.ofInt 64 e1) =
      BitVec.ofInt 64 (sc * w * c + z * wz + r * (e0 + e1)) := by
  simp only [ns_bv64_ofInt_add, ns_bv64_ofInt_mul]
private theorem ns_bv64_rev_pt2 (sc w c z wz r e1 : Int) :
    (2 : BitVec 64) * (BitVec.ofInt 64 sc * BitVec.ofInt 64 w * BitVec.ofInt 64 c +
      BitVec.ofInt 64 z * BitVec.ofInt 64 wz + BitVec.ofInt 64 r * BitVec.ofInt 64 e1) =
      BitVec.ofInt 64 (2 * (sc * w * c + z * wz + r * e1)) := by
  rw [ns_bv64_rev_pt0, ns_bv64_2_mul]
private theorem ns_bv64_rev_w2 (sc w : Int) :
    (2 : BitVec 64) * (BitVec.ofInt 64 sc * BitVec.ofInt 64 w) =
      BitVec.ofInt 64 (2 * (sc * w)) := by rw [ns_bv64_ofInt_mul, ns_bv64_2_mul]
private theorem ns_bv64_add1_toNat {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem ns_bv64_shl2_add {i j : Nat} (hi : i < 4) (hj : j < 4) :
    (BitVec.ofNat 64 i <<< (2 : Nat)) + BitVec.ofNat 64 j = BitVec.ofNat 64 (i * 4 + j) := by
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj4 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl <;> rcases hj4 with rfl | rfl | rfl | rfl <;> decide
private theorem ns_bv64_shl3_add {d l : Nat} (hd : d ≤ 1) (hl : l < 4) :
    (BitVec.ofNat 64 d <<< (3 : Nat)) + BitVec.ofNat 64 l = BitVec.ofNat 64 (d * 8 + l) := by
  have hd2 : d = 0 ∨ d = 1 := by omega
  have hl4 : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3 := by omega
  rcases hd2 with rfl | rfl <;> rcases hl4 with rfl | rfl | rfl | rfl <;> decide
private theorem ns_bv64_ushr3_lineInfo {d f : Nat} (hd : d ≤ 1) (hf : f ≤ 3) :
    BitVec.ofNat 64 (d * 8 + f) >>> (3 : Nat) = BitVec.ofNat 64 d := by
  have hd2 : d = 0 ∨ d = 1 := by omega
  have hf4 : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases hd2 with rfl | rfl <;> rcases hf4 with rfl | rfl | rfl | rfl <;> decide
private theorem ns_bv64_and7_lineInfo {d f : Nat} (hd : d ≤ 1) (hf : f ≤ 3) :
    BitVec.ofNat 64 (d * 8 + f) &&& (7 : BitVec 64) = BitVec.ofNat 64 f := by
  have hd2 : d = 0 ∨ d = 1 := by omega
  have hf4 : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases hd2 with rfl | rfl <;> rcases hf4 with rfl | rfl | rfl | rfl <;> decide

private theorem ns_patch_ctrl_addr (p idx : BitVec 64) {n : Nat} (hn : n < 16)
    (hidx : idx = BitVec.ofNat 64 n) :
    p + (16 : BitVec 64) + idx * (32 : BitVec 64) = p + BitVec.ofNat 64 (16 + 32 * n) := by
  subst hidx; rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_mul, show (16 : BitVec 64).toNat = 16 from rfl,
      show (32 : BitVec 64).toNat = 32 from rfl, ns_bv64_ofNat_toNat (by omega),
      ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega
private theorem ns_patch_ctrl_addr16 (p idx : BitVec 64) {n : Nat} (hn : n < 16)
    (hidx : idx = BitVec.ofNat 64 n) :
    p + (16 : BitVec 64) + idx * (32 : BitVec 64) =
      (p + 16#64) + BitVec.ofNat 64 (32 * n) := by
  subst hidx; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (32 : BitVec 64).toNat = 32 from rfl,
      ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega)]; omega
private theorem ns_patch_base16_eq (p : BitVec 64) {idx : Nat} (h : idx < 16) :
    p + 16#64 + BitVec.ofNat 64 (32 * idx) = p + BitVec.ofNat 64 (16 + 32 * idx) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, show (16#64 : BitVec 64).toNat = 16 from rfl,
      ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
      Nat.mod_eq_of_lt (by omega)]
private theorem ns_prof_addr (p jBv : BitVec 64) {j : Nat} (hj : j ≤ 3)
    (hjeq : jBv.toNat = j) : p + jBv * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * j) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, hjeq, show (32 : BitVec 64).toNat = 32 from rfl,
      ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem ns_floorDiv_inI64 {v : Int} {d : Nat} (hv : nurbsSsiInSym v (2 ^ 61))
    (hd : 1 ≤ d) : NurbsSsiInI64 (nurbsSsiFloorDiv v d) := by
  have hfl := nurbsSsi_floorDiv_spec (v := v) (d := d) (by omega)
  unfold nurbsSsiInSym at hv; unfold NurbsSsiInI64
  refine ⟨Classical.byContradiction fun hlt => ?_, Classical.byContradiction fun hge => ?_⟩
  · have h1 : (nurbsSsiFloorDiv v d + 1) * (d : Int) ≤ (-(2 ^ 63 : Int) + 1) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (-(2 ^ 63 : Int) + 1) * (d : Int) ≤ (-(2 ^ 63 : Int) + 1) * 1 :=
      Int.mul_le_mul_of_nonpos_left (by omega) (show (1 : Int) ≤ (d : Int) by omega)
    omega
  · have h1 : (2 ^ 63 : Int) * (d : Int) ≤ nurbsSsiFloorDiv v d * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (2 ^ 63 : Int) * 1 ≤ (2 ^ 63 : Int) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
private theorem ns_ceilDiv_inI64 {v : Int} {d : Nat} (hv : nurbsSsiInSym v (2 ^ 61))
    (hd : 1 ≤ d) : NurbsSsiInI64 (nurbsSsiCeilDiv v d) := by
  unfold nurbsSsiCeilDiv
  have hfl := ns_floorDiv_inI64 (v := -v) (d := d) (by unfold nurbsSsiInSym at *; omega) hd
  unfold NurbsSsiInI64 nurbsSsiFloorDiv at *
  have hspec := nurbsSsi_floorDiv_spec (v := -v) (d := d) (by omega)
  unfold nurbsSsiFloorDiv at hspec
  have hge : -(2 ^ 62 : Int) ≤ Int.ediv (-v) (d : Int) := Classical.byContradiction fun hlt => by
    have h1 : (Int.ediv (-v) (d : Int) + 1) * (d : Int) ≤ (-(2 ^ 62 : Int)) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    have h2 : (-(2 ^ 62 : Int)) * (d : Int) ≤ (-(2 ^ 62 : Int)) * 1 :=
      Int.mul_le_mul_of_nonpos_left (by omega) (show (1 : Int) ≤ (d : Int) by omega)
    unfold nurbsSsiInSym at hv; omega
  omega
private theorem ns_mul_sym_bound {a b A B : Int}
    (hB : 0 ≤ B) (ha : nurbsSsiInSym a A) (hb : nurbsSsiInSym b B) :
    nurbsSsiInSym (a * b) (A * B) := by
  unfold nurbsSsiInSym at *
  have hA : 0 ≤ A := by omega
  have hm : a.natAbs * b.natAbs ≤ A.toNat * B.toNat := Nat.mul_le_mul (by omega) (by omega)
  have hEq : (a * b).natAbs = a.natAbs * b.natAbs := Int.natAbs_mul a b
  have hAB : ((A.toNat * B.toNat : Nat) : Int) = A * B := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hA, Int.toNat_of_nonneg hB]
  omega

private theorem ns_pack_ctrlPt_eq {p : BitVec 64} {pt pt' : NurbsSsiCtrlPtModel}
    {R : Mem 64 → Prop} {m : Mem 64} (heq : pt = pt')
    (hI : NurbsSsiInI64 pt'.wx ∧ NurbsSsiInI64 pt'.wy ∧
          NurbsSsiInI64 pt'.wz ∧ NurbsSsiInI64 pt'.w)
    (h : (cell64 p (BitVec.ofInt 64 pt'.wx) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pt'.wy) ⋆
          cell64 (p + 16#64) (BitVec.ofInt 64 pt'.wz) ⋆
          cell64 (p + 24#64) (BitVec.ofInt 64 pt'.w) ⋆ R) m) :
    (NurbsSsiCtrlPtAt p pt ⋆ R) m := by
  subst heq
  have h0 : ((cell64 p (BitVec.ofInt 64 pt.wx) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 pt.wy) ⋆
      cell64 (p + 16#64) (BitVec.ofInt 64 pt.wz) ⋆
      cell64 (p + 24#64) (BitVec.ofInt 64 pt.w)) ⋆ R) m := by fperm h
  exact ns_sep_weaken_l h0 fun _ hc => ⟨hI.1, hI.2.1, hI.2.2.1, hI.2.2.2, hc⟩

/-! ### Compact 4-Word CtrlPt Load/Store Macros -/

private theorem ns_ld_wx {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {b : BitVec 64} {pt : NurbsSsiCtrlPtModel} {P R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (P ⋆ R) m)
    (hPt : ∀ mR, R mR → NurbsSsiCtrlPtRoAt b pt mR) (heq : a.val = b)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 pt.wx)) m) : wp Γ Q X (Expr.load i64 a k) m :=
  ns_wp_load64_ro_frame hm (fun mR h => (hPt mR h).2.2.2.2.1) heq hk
private theorem ns_ld_wy {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {b : BitVec 64} {pt : NurbsSsiCtrlPtModel} {P R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (P ⋆ R) m)
    (hPt : ∀ mR, R mR → NurbsSsiCtrlPtRoAt b pt mR) (heq : a.val = b + 8#64)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 pt.wy)) m) : wp Γ Q X (Expr.load i64 a k) m :=
  ns_wp_load64_ro_frame hm (fun mR h => (hPt mR h).2.2.2.2.2.1) heq hk
private theorem ns_ld_wz {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {b : BitVec 64} {pt : NurbsSsiCtrlPtModel} {P R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (P ⋆ R) m)
    (hPt : ∀ mR, R mR → NurbsSsiCtrlPtRoAt b pt mR) (heq : a.val = b + 16#64)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 pt.wz)) m) : wp Γ Q X (Expr.load i64 a k) m :=
  ns_wp_load64_ro_frame hm (fun mR h => (hPt mR h).2.2.2.2.2.2.1) heq hk
private theorem ns_ld_w {Γ : Env} {rs : List Ty} {Q : Cont rs} {X : XPost} {m : Mem 64}
    {a : Arg Val i64} {b : BitVec 64} {pt : NurbsSsiCtrlPtModel} {P R : Mem 64 → Prop}
    {k : BitVec 64 → Expr Val Cont rs} (hm : (P ⋆ R) m)
    (hPt : ∀ mR, R mR → NurbsSsiCtrlPtRoAt b pt mR) (heq : a.val = b + 24#64)
    (hk : wp Γ Q X (k (BitVec.ofInt 64 pt.w)) m) : wp Γ Q X (Expr.load i64 a k) m :=
  ns_wp_load64_ro_frame hm (fun mR h => (hPt mR h).2.2.2.2.2.2.2) heq hk

local macro "ns_ld_2 " hm:term:arg R:term:arg ld:ident
    hLa:term:arg hIa:term:arg hLb:term:arg hIb:term:arg : tactic =>
  `(tactic| (
    refine $ld (fperm% $hm : (_ ⋆ $R) _) $hLa $hIa ?_; fsteps_straight
    refine $ld (fperm% $hm : (_ ⋆ $R) _) $hLb $hIb ?_; fsteps_straight))

local macro "ns_ld_3 " hm:term:arg R:term:arg ld:ident
    hLa:term:arg hIa:term:arg hLb:term:arg hIb:term:arg hLc:term:arg hIc:term:arg : tactic =>
  `(tactic| (
    ns_ld_2 $hm $R $ld $hLa $hIa $hLb $hIb
    refine $ld (fperm% $hm : (_ ⋆ $R) _) $hLc $hIc ?_; fsteps_straight))

local macro "ns_ld_4 " hm:term:arg R:term:arg ld:ident
    hLa:term:arg hIa:term:arg hLb:term:arg hIb:term:arg
    hLc:term:arg hIc:term:arg hLd:term:arg hId:term:arg : tactic =>
  `(tactic| (
    ns_ld_3 $hm $R $ld $hLa $hIa $hLb $hIb $hLc $hIc
    refine $ld (fperm% $hm : (_ ⋆ $R) _) $hLd $hId ?_; fsteps_straight))

local macro "ns_st1 " hD:term:arg hV:term:arg a:ident hM:ident mN:ident hN:ident : tactic =>
  `(tactic| (
    refine ns_wp_store64_val_eq $hD $hV (fperm% $hM : (cell64 _ $a ⋆ _) _) fun $mN $hN => ?_
    fsteps_straight))

local macro "ns_st1_end " hD:term:arg hV:term:arg a:ident hM:ident mN:ident hN:ident : tactic =>
  `(tactic| (
    refine ns_wp_store64_val_eq $hD $hV (fperm% $hM : (cell64 _ $a ⋆ _) _) fun $mN $hN => ?_))

local macro "ns_ld1_o " hM:ident R:term:arg ld:ident hL:term:arg hI:term:arg o:term:arg : tactic =>
  `(tactic| (
    refine $ld (fperm% $hM : (_ ⋆ $R) _) $hL (congrArg (· + $o) $hI) ?_; fsteps_straight))

local macro "ns_ld2_o " hM:ident R:term:arg ld:ident
    hLa:term:arg hIa:term:arg hLb:term:arg hIb:term:arg o:term:arg : tactic =>
  `(tactic| ns_ld_2 $hM $R $ld $hLa (congrArg (· + $o) $hIa) $hLb (congrArg (· + $o) $hIb))

local macro "ns_ld3_o " hM:ident R:term:arg ld:ident hLa:term:arg hIa:term:arg
    hLb:term:arg hIb:term:arg hLc:term:arg hIc:term:arg o:term:arg : tactic =>
  `(tactic| ns_ld_3 $hM $R $ld $hLa (congrArg (· + $o) $hIa)
      $hLb (congrArg (· + $o) $hIb) $hLc (congrArg (· + $o) $hIc))

local macro "ns_ld4_o " hM:ident R:term:arg ld:ident hLa:term:arg hIa:term:arg hLb:term:arg
    hIb:term:arg hLc:term:arg hIc:term:arg hLd:term:arg hId:term:arg o:term:arg : tactic =>
  `(tactic| ns_ld_4 $hM $R $ld $hLa (congrArg (· + $o) $hIa) $hLb (congrArg (· + $o) $hIb)
      $hLc (congrArg (· + $o) $hIc) $hLd (congrArg (· + $o) $hId))

local macro "ns_store4_plain " hmIn:term:arg dst:term:arg hDst:term:arg
    v0:term:arg v1:term:arg v2:term:arg v3:term:arg
    hI:term:arg hEq:term:arg " => " mOut:ident hmOut:ident : tactic =>
  `(tactic| (
    obtain ⟨a0, a1, a2, a3, hA⟩ :=
      ns_word64Slots_unpack4 (fperm% $hmIn : (NurbsSsiCtrlPtSlot $dst ⋆ _) _)
    ns_st1 $hDst $v0 a0 hA m1 hm1
    ns_st1 (congrArg (· + 8#64) $hDst) $v1 a1 hm1 m2 hm2
    ns_st1 (congrArg (· + 16#64) $hDst) $v2 a2 hm2 m3 hm3
    ns_st1_end (congrArg (· + 24#64) $hDst) $v3 a3 hm3 $mOut hm4
    have $hmOut := ns_pack_ctrlPt_eq $hEq $hI (by fperm hm4)))

local macro "ns_c1_o " hM:ident R:term:arg ld:ident hL:term:arg hI:term:arg o:term:arg
    hD:term:arg hV:term:arg a:ident mN:ident hN:ident : tactic =>
  `(tactic| (ns_ld1_o $hM $R $ld $hL $hI $o; ns_st1 (congrArg (· + $o) $hD) $hV $a $hM $mN $hN))

local macro "ns_c2_o " hM:ident R:term:arg ld:ident hLa:term:arg hIa:term:arg hLb:term:arg
    hIb:term:arg o:term:arg hD:term:arg hV:term:arg a:ident mN:ident hN:ident : tactic =>
  `(tactic| (ns_ld2_o $hM $R $ld $hLa $hIa $hLb $hIb $o
             ns_st1 (congrArg (· + $o) $hD) $hV $a $hM $mN $hN))

local macro "ns_c3_o " hM:ident R:term:arg ld:ident hLa:term:arg hIa:term:arg hLb:term:arg
    hIb:term:arg hLc:term:arg hIc:term:arg o:term:arg
    hD:term:arg hV:term:arg a:ident mN:ident hN:ident : tactic =>
  `(tactic| (ns_ld3_o $hM $R $ld $hLa $hIa $hLb $hIb $hLc $hIc $o
             ns_st1 (congrArg (· + $o) $hD) $hV $a $hM $mN $hN))

local macro "ns_unp4 " hm:term:arg d:term:arg a0:ident a1:ident a2:ident a3:ident
    hA:ident : tactic =>
  `(tactic| obtain ⟨$a0, $a1, $a2, $a3, $hA⟩ :=
    ns_word64Slots_unpack4 (fperm% $hm : (NurbsSsiCtrlPtSlot $d ⋆ _) _))

local macro "ns_fin4 " hD:term:arg hV:term:arg hI:term:arg hE:term:arg
    a3:ident h3:ident mO:ident hO:ident : tactic =>
  `(tactic| (ns_st1_end (congrArg (· + 24#64) $hD) $hV $a3 $h3 $mO hm4
             have $hO := ns_pack_ctrlPt_eq $hE $hI (by fperm hm4)))

local macro "ns_copy1_scale " hm:term:arg R:term:arg l:term:arg i:term:arg d:term:arg
    hd:term:arg v:term:arg hi:term:arg he:term:arg " => " mO:ident hO:ident : tactic =>
  `(tactic| (
    ns_unp4 $hm $d a0 a1 a2 a3 hA
    refine ns_ld_wx (fperm% hA : (_ ⋆ $R) _) $l $i ?_; fsteps_straight
    ns_st1 $hd $v a0 hA m1 hm1; ns_c1_o hm1 $R ns_ld_wy $l $i 8#64 $hd $v a1 m2 hm2
    ns_c1_o hm2 $R ns_ld_wz $l $i 16#64 $hd $v a2 m3 hm3
    ns_ld1_o hm3 $R ns_ld_w $l $i 24#64; ns_fin4 $hd $v $hi $he a3 hm3 $mO $hO))

local macro "ns_copy2_comb " hm:term:arg R:term:arg la:term:arg ia:term:arg lb:term:arg ib:term:arg
    d:term:arg hd:term:arg v:term:arg hi:term:arg he:term:arg " => " mO:ident hO:ident : tactic =>
  `(tactic| (
    ns_unp4 $hm $d a0 a1 a2 a3 hA; ns_ld_2 hA $R ns_ld_wx $la $ia $lb $ib
    ns_st1 $hd $v a0 hA m1 hm1; ns_c2_o hm1 $R ns_ld_wy $la $ia $lb $ib 8#64 $hd $v a1 m2 hm2
    ns_c2_o hm2 $R ns_ld_wz $la $ia $lb $ib 16#64 $hd $v a2 m3 hm3
    ns_ld2_o hm3 $R ns_ld_w $la $ia $lb $ib 24#64; ns_fin4 $hd $v $hi $he a3 hm3 $mO $hO))

local macro "ns_copy3_comb " hm:term:arg R:term:arg la:term:arg ia:term:arg lb:term:arg ib:term:arg
    lc:term:arg ic:term:arg d:term:arg hd:term:arg v:term:arg hi:term:arg he:term:arg
    " => " mO:ident hO:ident : tactic =>
  `(tactic| (
    ns_unp4 $hm $d a0 a1 a2 a3 hA; ns_ld_3 hA $R ns_ld_wx $la $ia $lb $ib $lc $ic
    ns_st1 $hd $v a0 hA m1 hm1
    ns_c3_o hm1 $R ns_ld_wy $la $ia $lb $ib $lc $ic 8#64 $hd $v a1 m2 hm2
    ns_c3_o hm2 $R ns_ld_wz $la $ia $lb $ib $lc $ic 16#64 $hd $v a2 m3 hm3
    ns_ld3_o hm3 $R ns_ld_w $la $ia $lb $ib $lc $ic 24#64; ns_fin4 $hd $v $hi $he a3 hm3 $mO $hO))

local macro "ns_load2_mid " hm:ident R:term:arg
    hL0:term:arg hIn0:term:arg hL1:term:arg hIn1:term:arg : tactic =>
  `(tactic| (
    ns_ld_2 $hm $R ns_ld_wx $hL0 $hIn0 $hL1 $hIn1
    ns_ld2_o $hm $R ns_ld_wy $hL0 $hIn0 $hL1 $hIn1 8#64
    ns_ld2_o $hm $R ns_ld_wz $hL0 $hIn0 $hL1 $hIn1 16#64
    ns_ld2_o $hm $R ns_ld_w $hL0 $hIn0 $hL1 $hIn1 24#64))

local macro "ns_load3_mid " hm:ident R:term:arg
    hL0:term:arg hIn0:term:arg hL1:term:arg hIn1:term:arg hL2:term:arg hIn2:term:arg : tactic =>
  `(tactic| (
    ns_ld_3 $hm $R ns_ld_wx $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2
    ns_ld3_o $hm $R ns_ld_wy $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 8#64
    ns_ld3_o $hm $R ns_ld_wz $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 16#64
    ns_ld3_o $hm $R ns_ld_w $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 24#64))

local macro "ns_load4_mid " hm:ident R:term:arg hL0:term:arg hIn0:term:arg
    hL1:term:arg hIn1:term:arg hL2:term:arg hIn2:term:arg hL3:term:arg hIn3:term:arg : tactic =>
  `(tactic| (
    ns_ld_4 $hm $R ns_ld_wx $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 $hL3 $hIn3
    ns_ld4_o $hm $R ns_ld_wy $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 $hL3 $hIn3 8#64
    ns_ld4_o $hm $R ns_ld_wz $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 $hL3 $hIn3 16#64
    ns_ld4_o $hm $R ns_ld_w $hL0 $hIn0 $hL1 $hIn1 $hL2 $hIn2 $hL3 $hIn3 24#64))

/-! ### Masked `NurbsSsiCtrlRangeAt` Carve/Put Infrastructure -/

private def nsCtrlCell (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active mask : Nat → Bool) (idx : Nat) (m : Mem 64) : Prop :=
  if mask idx then
    if active idx then NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * idx))
      (nurbsSsiCtrlAt pts idx) m
    else NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) m
  else emp m

private def nsCtrlRangeMask (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active mask : Nat → Bool) : Nat → Nat → Mem 64 → Prop
  | _, 0 => emp
  | idx, rem + 1 =>
    nsCtrlCell base pts active mask idx ⋆ nsCtrlRangeMask base pts active mask (idx + 1) rem

private theorem ns_slotArray_to_ctrlRange (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel) :
    ∀ rem start m,
      NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * start)) rem m →
      NurbsSsiCtrlRangeAt base pts (fun _ => false) start rem m
  | 0, _, _, h => h
  | rem + 1, start, m, h => by
    unfold NurbsSsiSlotArray at h; unfold NurbsSsiCtrlRangeAt
    have hNext : base + BitVec.ofNat 64 (32 * start) + BitVec.ofNat 64 32 =
        base + BitVec.ofNat 64 (32 * (start + 1)) := by
      rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
      simp [BitVec.toNat_add, Nat.mul_add]
    rw [hNext] at h
    exact ns_sep_weaken_r h fun m' hm' =>
      ns_slotArray_to_ctrlRange base pts rem (start + 1) m' hm'
private theorem ns_slotArray16_to_ctrlRange {base : BitVec 64} {pts : List NurbsSsiCtrlPtModel}
    {m : Mem 64} (h : NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot base 16 m) :
    NurbsSsiCtrlRangeAt base pts (fun _ => false) 0 16 m := by
  rw [show base = base + BitVec.ofNat 64 (32 * 0) by simp] at h
  exact ns_slotArray_to_ctrlRange base pts 16 0 m h
private theorem ns_ctrlRange_to_mask (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active : Nat → Bool) : ∀ rem start m, NurbsSsiCtrlRangeAt base pts active start rem m →
      nsCtrlRangeMask base pts active (fun _ => true) start rem m
  | 0, _, _, h => h
  | rem + 1, start, m, h => by
    unfold NurbsSsiCtrlRangeAt at h; unfold nsCtrlRangeMask nsCtrlCell
    exact ns_sep_weaken_r h fun m' hm' =>
      ns_ctrlRange_to_mask base pts active rem (start + 1) m' hm'
private theorem ns_ctrlRange_of_mask (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active : Nat → Bool) : ∀ rem start m,
      nsCtrlRangeMask base pts active (fun _ => true) start rem m →
      NurbsSsiCtrlRangeAt base pts active start rem m
  | 0, _, _, h => h
  | rem + 1, start, m, h => by
    unfold nsCtrlRangeMask nsCtrlCell at h; unfold NurbsSsiCtrlRangeAt
    exact ns_sep_weaken_r h fun m' hm' =>
      ns_ctrlRange_of_mask base pts active rem (start + 1) m' hm'
private theorem ns_ctrlRangeMask_ext (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    {a1 a2 m1 m2 : Nat → Bool} : ∀ rem start m,
      (∀ k, start ≤ k → k < start + rem → a1 k = a2 k ∧ m1 k = m2 k) →
      nsCtrlRangeMask base pts a1 m1 start rem m → nsCtrlRangeMask base pts a2 m2 start rem m
  | 0, _, _, _, h => h
  | rem + 1, start, m, hEq, h => by
    unfold nsCtrlRangeMask at h ⊢; have h0 := hEq start (Nat.le_refl _) (by omega)
    have h1 : (nsCtrlCell base pts a2 m2 start ⋆
        nsCtrlRangeMask base pts a1 m1 (start + 1) rem) m :=
      ns_sep_weaken_l h fun mx hmx => by unfold nsCtrlCell at hmx ⊢; rwa [← h0.1, ← h0.2]
    exact ns_sep_weaken_r h1 fun mx hmx =>
      ns_ctrlRangeMask_ext base pts rem (start + 1) mx
        (fun k hk1 hk2 => hEq k (by omega) (by omega)) hmx

private theorem ns_ctrlRangeMask_carve (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active mask : Nat → Bool) (idx : Nat) :
    ∀ rem start (R : Mem 64 → Prop) m,
      start ≤ idx → idx < start + rem → mask idx = true → active idx = false →
      (nsCtrlRangeMask base pts active mask start rem ⋆ R) m →
      (NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆
       nsCtrlRangeMask base pts active (fun k => if k = idx then false else mask k) start rem ⋆
       R) m
  | 0, _, _, _, _, hhi, _, _, _ => by omega
  | rem + 1, start, R, m, hlo, hhi, hmk, hact, h => by
    unfold nsCtrlRangeMask at h ⊢
    by_cases heq : start = idx
    · subst heq
      have hhd : (NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * start)) ⋆
        (nsCtrlRangeMask base pts active mask (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_l (fperm% h : (nsCtrlCell base pts active mask start ⋆ _) m) fun _ hx => by
          unfold nsCtrlCell at hx; simp only [hmk, hact, ↓reduceIte, Bool.false_eq_true] at hx
          exact hx
      have htl : (NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * start)) ⋆
        (nsCtrlRangeMask base pts active (fun k => if k = start then false else mask k)
          (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_r hhd fun _ hx =>
          ns_sep_weaken_l hx fun mx hmx =>
            ns_ctrlRangeMask_ext base pts rem (start + 1) mx
              (fun k hk1 _ => ⟨rfl, by rw [ite_eq_right (by omega)]⟩) hmx
      have hRes : (nsCtrlCell base pts active (fun k => if k = start then false else mask k) start ⋆
          (NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * start)) ⋆
          nsCtrlRangeMask base pts active (fun k => if k = start then false else mask k)
            (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_l (by fperm htl : (emp ⋆ _) m) fun _ hx => by
          unfold nsCtrlCell; simp only [↓reduceIte, Bool.false_eq_true]; exact hx
      fperm hRes
    · have hrec := ns_ctrlRangeMask_carve base pts active mask idx rem (start + 1)
        (nsCtrlCell base pts active mask start ⋆ R) m (by omega) (by omega) hmk hact (by fperm h)
      have hhd0 : (nsCtrlCell base pts active mask start ⋆
          (NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆
           nsCtrlRangeMask base pts active (fun k => if k = idx then false else mask k)
             (start + 1) rem ⋆ R)) m := by fperm hrec
      have hhd : (nsCtrlCell base pts active (fun k => if k = idx then false else mask k) start ⋆
        (NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (32 * idx)) ⋆
         nsCtrlRangeMask base pts active (fun k => if k = idx then false else mask k)
           (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_l hhd0 fun _ hx => by
          unfold nsCtrlCell at hx ⊢; simp only [heq, ↓reduceIte]; exact hx
      fperm hhd

private theorem ns_ctrlRangeMask_put (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (active mask : Nat → Bool) (idx : Nat) :
    ∀ rem start (R : Mem 64 → Prop) m,
      start ≤ idx → idx < start + rem → mask idx = false →
      (NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * idx)) (nurbsSsiCtrlAt pts idx) ⋆
       nsCtrlRangeMask base pts active mask start rem ⋆ R) m →
      (nsCtrlRangeMask base pts
        (fun k => if k = idx then true else active k)
        (fun k => if k = idx then true else mask k) start rem ⋆ R) m
  | 0, _, _, _, _, hhi, _, _ => by omega
  | rem + 1, start, R, m, hlo, hhi, hmk, h => by
    unfold nsCtrlRangeMask at h ⊢
    by_cases heq : start = idx
    · subst heq
      have h0 : (nsCtrlCell base pts active mask start ⋆
          (NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * start)) (nurbsSsiCtrlAt pts start) ⋆
           nsCtrlRangeMask base pts active mask (start + 1) rem ⋆ R)) m := by fperm h
      have h1 : (emp ⋆ (NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (32 * start))
          (nurbsSsiCtrlAt pts start) ⋆
          nsCtrlRangeMask base pts active mask (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_l h0 fun _ hx => by
          unfold nsCtrlCell at hx; simp only [hmk, Bool.false_eq_true, ↓reduceIte] at hx; exact hx
      have h2 : (nsCtrlCell base pts (fun k => if k = start then true else active k)
          (fun k => if k = start then true else mask k) start ⋆
          (nsCtrlRangeMask base pts active mask (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_l (by fperm h1 : (NurbsSsiCtrlPtAt _ _ ⋆ _) m)
          fun _ hx => by unfold nsCtrlCell; simp only [↓reduceIte]; exact hx
      have h3 : (nsCtrlCell base pts (fun k => if k = start then true else active k)
          (fun k => if k = start then true else mask k) start ⋆
          (nsCtrlRangeMask base pts (fun k => if k = start then true else active k)
            (fun k => if k = start then true else mask k) (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_r h2 fun _ hx =>
          ns_sep_weaken_l hx fun mx hmx =>
            ns_ctrlRangeMask_ext base pts rem (start + 1) mx
              (fun k hk1 _ => ⟨by rw [ite_eq_right (by omega)], by rw [ite_eq_right (by omega)]⟩)
              hmx
      fperm h3
    · have hrec := ns_ctrlRangeMask_put base pts active mask idx rem (start + 1)
        (nsCtrlCell base pts active mask start ⋆ R) m (by omega) (by omega) hmk (by fperm h)
      have hhd0 : (nsCtrlCell base pts active mask start ⋆
          (nsCtrlRangeMask base pts (fun k => if k = idx then true else active k)
            (fun k => if k = idx then true else mask k) (start + 1) rem ⋆ R)) m := by fperm hrec
      have hhd : (nsCtrlCell base pts (fun k => if k = idx then true else active k)
          (fun k => if k = idx then true else mask k) start ⋆
          (nsCtrlRangeMask base pts (fun k => if k = idx then true else active k)
            (fun k => if k = idx then true else mask k) (start + 1) rem ⋆ R)) m :=
        ns_sep_weaken_l hhd0 fun _ hx => by
          unfold nsCtrlCell at hx ⊢; simp only [heq, ↓reduceIte]; exact hx
      fperm hhd

private theorem ns_slot16_to_false_range {base : BitVec 64} {pts : List NurbsSsiCtrlPtModel}
    {active : Nat → Bool} {R : Mem 64 → Prop} {m : Mem 64}
    (hF : ∀ i, i < 16 → active i = false)
    (h : (NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot base 16 ⋆ R) m) :
    (NurbsSsiCtrlRangeAt base pts active 0 16 ⋆ R) m :=
  ns_sep_weaken_l h fun mx hmx => ns_ctrlRange_of_mask _ _ _ 16 0 mx
    (ns_ctrlRangeMask_ext _ _ 16 0 mx (fun i _ hi => ⟨(hF i hi).symm, rfl⟩)
      (ns_ctrlRange_to_mask _ _ _ 16 0 mx (ns_slotArray16_to_ctrlRange hmx)))

private theorem ns_pack_patchWritten {p : BitVec 64} {pm : NurbsSsiPatchModel}
    {active : Nat → Bool} {R : Mem 64 → Prop} {m : Mem 64}
    (hdu : pm.degU < 2 ^ 64) (hdv : pm.degV < 2 ^ 64)
    (hAct : ∀ i, i < 16 → active i = decide (i / 4 ≤ pm.degU ∧ i % 4 ≤ pm.degV))
    (h : (cell64 p (BitVec.ofNat 64 pm.degU) ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
          NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl active 0 16 ⋆ R) m) :
    (NurbsSsiPatchWrittenAt p pm ⋆ R) m := by
  have h1 : (NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl
      (fun i => decide (i / 4 ≤ pm.degU ∧ i % 4 ≤ pm.degV)) 0 16 ⋆ _) m :=
    ns_sep_weaken_l (fperm% h : (NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl active 0 16 ⋆ _) m)
      fun mx hmx => ns_ctrlRange_of_mask _ _ _ 16 0 mx (ns_ctrlRangeMask_ext _ _ 16 0 mx
        (fun i _ hi => ⟨hAct i hi, rfl⟩) (ns_ctrlRange_to_mask _ _ _ 16 0 mx hmx))
  exact ns_sep_weaken_l (by fperm h1 : ((cell64 p _ ⋆ cell64 (p + 8#64) _ ⋆
      NurbsSsiCtrlRangeAt (p + 16#64) pm.ctrl _ 0 16) ⋆ R) m)
    fun _ hc => ⟨hdu, hdv, hc⟩

/-! ### Axis-Bound Fold Helpers -/

private def nsAxisCellVal (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool)
    (i j : Nat) : Int :=
  let pt := nurbsSsiCtrlAt pm.ctrl (i * 4 + j)
  let num := nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale
  if !isMax then nurbsSsiFloorDiv num pt.w.toNat else nurbsSsiCeilDiv num pt.w.toNat
private def nsAxisStep (isMax : Bool) (acc v : Int) : Int :=
  if !isMax then (if v < acc then v else acc) else (if acc < v then v else acc)
private def nsAxisFoldOpt (isMax : Bool) : Option Int → List Int → Option Int
  | st, [] => st
  | none, v :: vs => nsAxisFoldOpt isMax (some v) vs
  | some acc, v :: vs => nsAxisFoldOpt isMax (some (nsAxisStep isMax acc v)) vs
private theorem ns_axisFoldOpt_some (isMax : Bool) (acc : Int) :
    ∀ vs, nsAxisFoldOpt isMax (some acc) vs = some (vs.foldl (nsAxisStep isMax) acc)
  | [] => rfl
  | v :: vs => ns_axisFoldOpt_some isMax (nsAxisStep isMax acc v) vs
private theorem ns_axisFoldOpt_append (isMax : Bool) :
    ∀ xs ys st, nsAxisFoldOpt isMax st (xs ++ ys) =
      nsAxisFoldOpt isMax (nsAxisFoldOpt isMax st xs) ys
  | [], _, _ => rfl
  | x :: xs, ys, none => ns_axisFoldOpt_append isMax xs ys (some x)
  | x :: xs, ys, some a => ns_axisFoldOpt_append isMax xs ys (some (nsAxisStep isMax a x))
private def nsAxisRowVals (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool)
    (i n : Nat) : List Int := (List.range n).map fun j => nsAxisCellVal pm axis isMax i j
private def nsAxisPrefixVals (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool)
    (n : Nat) : List Int :=
  (List.range n).flatMap fun i => nsAxisRowVals pm axis isMax i (pm.degV + 1)
private theorem ns_axisRowVals_succ (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool)
    (i n : Nat) : nsAxisRowVals pm axis isMax i (n + 1) =
      nsAxisRowVals pm axis isMax i n ++ [nsAxisCellVal pm axis isMax i n] := by
  simp [nsAxisRowVals, List.range_succ]
private theorem ns_axisPrefixVals_succ (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool)
    (n : Nat) : nsAxisPrefixVals pm axis isMax (n + 1) =
      nsAxisPrefixVals pm axis isMax n ++ nsAxisRowVals pm axis isMax n (pm.degV + 1) := by
  simp [nsAxisPrefixVals, List.range_succ]
private theorem ns_patchAxisBound_eq_fold (pm : NurbsSsiPatchModel) (axis : Nat) (isMax : Bool) :
    nsAxisFoldOpt isMax none (nsAxisPrefixVals pm axis isMax (pm.degU + 1)) =
      some (nurbsSsiPatchAxisBound pm axis isMax) := by
  have hEq : nsAxisPrefixVals pm axis isMax (pm.degU + 1) =
      (nurbsSsiPatchIndices pm.degU pm.degV).map fun (i, j) => nsAxisCellVal pm axis isMax i j := by
    simp only [nsAxisPrefixVals, nsAxisRowVals, nurbsSsiPatchIndices, List.map_flatMap,
      List.map_map]; rfl
  rw [hEq]
  have hNe : nurbsSsiPatchIndices pm.degU pm.degV ≠ [] := fun hE => by
    have hM : (0, 0) ∈ nurbsSsiPatchIndices pm.degU pm.degV := List.mem_flatMap.mpr
      ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _),
        List.mem_map.mpr ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), rfl⟩⟩
    rw [hE] at hM; exact List.not_mem_nil hM
  unfold nurbsSsiPatchAxisBound
  change nsAxisFoldOpt isMax none
      ((nurbsSsiPatchIndices pm.degU pm.degV).map fun (i, j) => nsAxisCellVal pm axis isMax i j) =
    some (match (nurbsSsiPatchIndices pm.degU pm.degV).map
        (fun (i, j) => nsAxisCellVal pm axis isMax i j) with
      | [] => 0 | v0 :: vs => vs.foldl (nsAxisStep isMax) v0)
  cases hL : (nurbsSsiPatchIndices pm.degU pm.degV).map
      (fun (i, j) => nsAxisCellVal pm axis isMax i j) with
  | nil => exact absurd (List.map_eq_nil_iff.mp hL) hNe
  | cons v0 vs => exact ns_axisFoldOpt_some isMax v0 vs
private theorem ns_axisCellVal_inI64 {pm : NurbsSsiPatchModel} {cb wb : Int}
    (hpv : NurbsSsiPatchValid pm cb wb) (hcb : cb ≤ 2 ^ 30) (_hwb : wb ≤ 2 ^ 30)
    {axis i j : Nat} (hax : axis < 3) (hi : i ≤ pm.degU) (hj : j ≤ pm.degV) (isMax : Bool) :
    NurbsSsiInI64 (nsAxisCellVal pm axis isMax i j) := by
  have hpt := hpv.2.2.2.2.2 i j hi hj
  have hComp : nurbsSsiInSym (nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis) cb := by
    unfold nurbsSsiCtrlComp
    have hax3 : axis = 0 ∨ axis = 1 ∨ axis = 2 := by omega
    rcases hax3 with rfl | rfl | rfl
    · simpa using hpt.1
    · simpa using hpt.2.1
    · simpa using hpt.2.2.1
  let num := nurbsSsiCtrlComp (nurbsSsiCtrlAt pm.ctrl (i * 4 + j)) axis * nurbsSsiAabbScale
  have hNum : nurbsSsiInSym num (2 ^ 61) := by
    dsimp [num]; unfold nurbsSsiInSym nurbsSsiAabbScale at *; omega
  unfold nsAxisCellVal; cases isMax
  · exact ns_floorDiv_inI64 hNum (by omega)
  · exact ns_ceilDiv_inI64 hNum (by omega)
private theorem ns_foldl_axisStep_inI64 (isMax : Bool) :
    ∀ (vs : List Int) (acc : Int), NurbsSsiInI64 acc → (∀ v ∈ vs, NurbsSsiInI64 v) →
      NurbsSsiInI64 (vs.foldl (nsAxisStep isMax) acc)
  | [], _, ha, _ => ha
  | v :: vs, acc, ha, hvs =>
    ns_foldl_axisStep_inI64 isMax vs (nsAxisStep isMax acc v)
      (by unfold nsAxisStep; cases isMax
          · simp only [Bool.not_false, ↓reduceIte]; split
            · exact hvs v List.mem_cons_self
            · exact ha
          · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; split
            · exact hvs v List.mem_cons_self
            · exact ha)
      (fun u hu => hvs u (List.mem_cons_of_mem v hu))
private theorem ns_patchAxisBound_inI64 {pm : NurbsSsiPatchModel} {cb wb : Int}
    (hpv : NurbsSsiPatchValid pm cb wb) (hcb : cb ≤ 2 ^ 30) (hwb : wb ≤ 2 ^ 30)
    {axis : Nat} (hax : axis < 3) (isMax : Bool) :
    NurbsSsiInI64 (nurbsSsiPatchAxisBound pm axis isMax) := by
  unfold nurbsSsiPatchAxisBound
  have hAll : ∀ v ∈ (nurbsSsiPatchIndices pm.degU pm.degV).map
      (fun (i, j) => nsAxisCellVal pm axis isMax i j), NurbsSsiInI64 v := by
    intro v hv; rcases List.mem_map.mp hv with ⟨⟨i, j⟩, hij, rfl⟩
    unfold nurbsSsiPatchIndices at hij
    rcases List.mem_flatMap.mp hij with ⟨i', hi', hjm⟩
    rcases List.mem_map.mp hjm with ⟨j', hj', hpair⟩; cases hpair
    exact ns_axisCellVal_inI64 hpv hcb hwb hax (Nat.lt_succ_iff.mp (List.mem_range.mp hi'))
      (Nat.lt_succ_iff.mp (List.mem_range.mp hj')) isMax
  change NurbsSsiInI64 (match (nurbsSsiPatchIndices pm.degU pm.degV).map
      (fun (i, j) => nsAxisCellVal pm axis isMax i j) with
    | [] => 0 | v0 :: vs => vs.foldl (nsAxisStep isMax) v0)
  cases hL : (nurbsSsiPatchIndices pm.degU pm.degV).map
      (fun (i, j) => nsAxisCellVal pm axis isMax i j) with
  | nil => dsimp only; unfold NurbsSsiInI64; omega
  | cons v0 vs =>
    rw [hL] at hAll
    exact ns_foldl_axisStep_inI64 isMax vs v0 (hAll v0 List.mem_cons_self)
      (fun u hu => hAll u (List.mem_cons_of_mem v0 hu))
private def nsAxisAccRel (st : Option Int) (accBv firstBv : BitVec 64) : Prop :=
  match st with
  | none => firstBv = 1#64
  | some acc => firstBv = 0#64 ∧ NurbsSsiInI64 acc ∧ accBv = BitVec.ofInt 64 acc

/-! ## 18. `brep_nurbs_patch_axis_bound` -/

/-- 18. `brep_nurbs_patch_axis_bound`: exact convex-hull AABB axis bound (scale 1024). -/
public theorem nurbsSsi_patch_axis_bound_wp (Γ : Env)
    (hFloor : Γ.Has "brep_nurbs_floor_div" nurbsSsiFloorDivSpec)
    (hCeil : Γ.Has "brep_nurbs_ceil_div" nurbsSsiCeilDivSpec) :
    ∀ xs m Q X, nurbsSsiPatchAxisBoundSpec xs m Q X →
      Func.wp Γ brep_nurbs_patch_axis_bound.body xs m Q X := by
  dsimp only [brep_nurbs_patch_axis_bound, nurbsSsiPatchAxisBoundSpec]
  rintro ⟨pPtr, axBv, imBv, ⟨⟩⟩ m Q X
    ⟨pm, cb, wb, axis, isMax, hpv, hcb, hwb, hax, rfl, rfl, hRo, hQ⟩
  rcases hpv with ⟨hlen, hdu1, hdu3, hdv1, hdv3, hpts⟩
  have hpv' : NurbsSsiPatchValid pm cb wb := ⟨hlen, hdu1, hdu3, hdv1, hdv3, hpts⟩
  dsimp only at hRo hQ
  unfold Func.wp brep_nurbs_patch_axis_bound_body
  fsteps_straight
  refine ns_wp_load64_eq rfl hRo.2.2.2.1 ?_; fsteps_straight
  refine ns_wp_load64_eq rfl hRo.2.2.2.2.1 ?_; fsteps_straight
  apply wp_loop_inv_mu (ts := [i64, i64, i64])
    (Inv := fun (accBv, firstBv, iBv, ()) ml =>
      m = ml ∧ iBv.toNat ≤ pm.degU + 1 ∧
      nsAxisAccRel (nsAxisFoldOpt isMax none (nsAxisPrefixVals pm axis isMax iBv.toNat))
        accBv firstBv)
    (μ := fun (_, _, iBv, ()) => pm.degU + 1 - iBv.toNat)
  · intro J hJ; apply hJ; dsimp only [vals, Arg.val]; exact ⟨rfl, Nat.zero_le _, rfl⟩
  rintro J_out ⟨accBv, firstBv, iBv, ⟨⟩⟩ ml ⟨rfl, hiLe, hAccOut⟩ hIH_out
  fguard => hILe hIGt
  · have hiLeDu : iBv.toNat ≤ pm.degU := by
      rw [ns_bv64_ofNat_toNat (by omega)] at hILe; exact hILe
    have hiBvEq : iBv = BitVec.ofNat 64 iBv.toNat := by simp
    fsteps_straight
    apply wp_loop_inv_mu (ts := [i64, i64, i64])
      (Inv := fun (accJ, firstJ, jBv, ()) ml' =>
        m = ml' ∧ jBv.toNat ≤ pm.degV + 1 ∧
        nsAxisAccRel
          (nsAxisFoldOpt isMax none
            (nsAxisPrefixVals pm axis isMax iBv.toNat ++
             nsAxisRowVals pm axis isMax iBv.toNat jBv.toNat))
          accJ firstJ)
      (μ := fun (_, _, jBv, ()) => pm.degV + 1 - jBv.toNat)
    · intro J hJ; apply hJ; dsimp only [vals, Arg.val]
      exact ⟨rfl, Nat.zero_le _, by simpa [nsAxisRowVals] using hAccOut⟩
    rintro J_in ⟨accJ, firstJ, jBv, ⟨⟩⟩ ml' ⟨rfl, hjLe, hAccIn⟩ hIH_in
    fguard => hJLe hJGt
    · have hjLeDv : jBv.toNat ≤ pm.degV := by
        rw [ns_bv64_ofNat_toNat (by omega)] at hJLe; exact hJLe
      have hjBvEq : jBv = BitVec.ofNat 64 jBv.toNat := by simp
      have hIdx : (iBv <<< (2 : Nat)) + jBv = BitVec.ofNat 64 (iBv.toNat * 4 + jBv.toNat) := by
        have h0 := ns_bv64_shl2_add (i := iBv.toNat) (j := jBv.toNat) (by omega) (by omega)
        rwa [← hiBvEq, ← hjBvEq] at h0
      have hPtRo := hRo.2.2.2.2.2 iBv.toNat jBv.toNat hiLeDu hjLeDv
      have hPtB := hpts iBv.toNat jBv.toNat hiLeDu hjLeDv
      let pt := nurbsSsiCtrlAt pm.ctrl (iBv.toNat * 4 + jBv.toNat)
      have hAddr0 := ns_patch_ctrl_addr pPtr ((iBv <<< (2 : Nat)) + jBv) (by omega) hIdx
      fsteps_straight
      apply wp_join_group (ts := [i64]) (P := fun (coordBv, ()) ml =>
        m = ml ∧ coordBv = BitVec.ofInt 64 (nurbsSsiCtrlComp pt axis))
      · rintro _ ⟨coordBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
        fsteps_straight
        refine ns_wp_load64_eq (congrArg (· + 24#64) hAddr0) hPtRo.2.2.2.2.2.2.2 ?_
        fsteps_straight
        let cellV := nsAxisCellVal pm axis isMax iBv.toNat jBv.toNat
        have hCompSym : nurbsSsiInSym (nurbsSsiCtrlComp pt axis) cb := by
          unfold nurbsSsiCtrlComp
          have hax3 : axis = 0 ∨ axis = 1 ∨ axis = 2 := by omega
          rcases hax3 with rfl | rfl | rfl
          · exact hPtB.1
          · exact hPtB.2.1
          · exact hPtB.2.2.1
        have hNumSym : nurbsSsiInSym (nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale) (2 ^ 61) := by
          unfold nurbsSsiInSym nurbsSsiAabbScale at *; omega
        have hw1 : 1 ≤ pt.w.toNat := by dsimp [pt]; have := hPtB.2.2.2.1; omega
        have hwLt : pt.w.toNat < 2 ^ 62 := by dsimp [pt]; have := hPtB.2.2.2.2; omega
        have hwBv : BitVec.ofInt 64 pt.w = BitVec.ofNat 64 pt.w.toNat := by
          rw [← ns_bv64_ofInt_ofNat,
            Int.toNat_of_nonneg (by dsimp [pt]; have := hPtB.2.2.2.1; omega)]
        apply wp_join_group (ts := [i64]) (P := fun (vBv, ()) ml =>
          m = ml ∧ vBv = BitVec.ofInt 64 cellV)
        · rintro _ ⟨vBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩
          fsteps_straight
          have hCellI : NurbsSsiInI64 cellV :=
            ns_axisCellVal_inI64 hpv' hcb hwb hax hiLeDu hjLeDv isMax
          let nextSt := nsAxisFoldOpt isMax none
            (nsAxisPrefixVals pm axis isMax iBv.toNat ++
             nsAxisRowVals pm axis isMax iBv.toNat (jBv.toNat + 1))
          have hStepSt : nextSt = nsAxisFoldOpt isMax
              (nsAxisFoldOpt isMax none
                (nsAxisPrefixVals pm axis isMax iBv.toNat ++
                 nsAxisRowVals pm axis isMax iBv.toNat jBv.toNat)) [cellV] := by
            dsimp only [nextSt]
            rw [ns_axisRowVals_succ, ← List.append_assoc, ns_axisFoldOpt_append]
          apply wp_join_group (ts := [i64, i64]) (P := fun (accN, firstN, ()) ml =>
            m = ml ∧ nsAxisAccRel nextSt accN firstN)
          · rintro _ ⟨accN, firstN, ⟨⟩⟩ _ ⟨rfl, hRelN⟩
            fsteps_straight; apply hIH_in
            · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; omega
            · dsimp only; rw [ns_bv64_add1_toNat (by omega)]
              exact ⟨rfl, by omega, hRelN⟩
          · intro J_if hJ_if
            fguard => hFirstNe hFirstEq
            · fsteps_straight; apply hJ_if; refine ⟨rfl, ?_⟩; rw [hStepSt]
              cases hSt : nsAxisFoldOpt isMax none
                  (nsAxisPrefixVals pm axis isMax iBv.toNat ++
                   nsAxisRowVals pm axis isMax iBv.toNat jBv.toNat) with
              | none => exact ⟨rfl, hCellI, rfl⟩
              | some _ => rw [hSt] at hAccIn; exact absurd hAccIn.1 hFirstNe
            · cases hSt : nsAxisFoldOpt isMax none
                  (nsAxisPrefixVals pm axis isMax iBv.toNat ++
                   nsAxisRowVals pm axis isMax iBv.toNat jBv.toNat) with
              | none =>
                rw [hSt] at hAccIn; exact absurd (hAccIn.symm.trans hFirstEq) (by decide)
              | some acc =>
                rw [hSt] at hAccIn; rcases hAccIn with ⟨hF0, hAccI, rfl⟩
                have hNextEq : nextSt = some (nsAxisStep isMax acc cellV) := by
                  rw [hStepSt, hSt]; rfl
                cases isMax with
                | false =>
                  fguard; fguard => hLt hGe
                  · have hLt' := ns_slt_true hCellI hAccI hLt
                    fsteps_straight; apply hJ_if; refine ⟨rfl, ?_⟩; rw [hNextEq]
                    exact ⟨hF0, by unfold nsAxisStep; simp [hLt']; exact hCellI,
                      by unfold nsAxisStep; simp [hLt']⟩
                  · have hGe' := ns_slt_false hCellI hAccI hGe
                    fsteps_straight; apply hJ_if; refine ⟨rfl, ?_⟩; rw [hNextEq]
                    have hN : ¬(cellV < acc) := by omega
                    exact ⟨hF0, by unfold nsAxisStep; simp [hN]; exact hAccI,
                      by unfold nsAxisStep; simp [hN]⟩
                | true =>
                  fguard; fguard => hGt hLe
                  · have hGt' := ns_slt_true hAccI hCellI hGt
                    fsteps_straight; apply hJ_if; refine ⟨rfl, ?_⟩; rw [hNextEq]
                    exact ⟨hF0, by unfold nsAxisStep; simp [hGt']; exact hCellI,
                      by unfold nsAxisStep; simp [hGt']⟩
                  · have hLe' := ns_slt_false hAccI hCellI hLe
                    fsteps_straight; apply hJ_if; refine ⟨rfl, ?_⟩; rw [hNextEq]
                    have hN : ¬(acc < cellV) := by omega
                    exact ⟨hF0, by unfold nsAxisStep; simp [hN]; exact hAccI,
                      by unfold nsAxisStep; simp [hN]⟩
        · intro J_v hJ_v
          cases isMax with
          | false =>
            fguard; fsteps_straight; apply wp_call_of_spec; apply hFloor
            exact ⟨nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale, pt.w.toNat, hNumSym, hw1, hwLt,
              by dsimp only [vals, Arg.val]; exact ns_bv64_mul_1024 _,
              by dsimp only [vals, Arg.val]; exact hwBv,
              by fsteps_straight; exact hJ_v _ _ ⟨rfl, rfl⟩⟩
          | true =>
            fguard; fsteps_straight; apply wp_call_of_spec; apply hCeil
            exact ⟨nurbsSsiCtrlComp pt axis * nurbsSsiAabbScale, pt.w.toNat, hNumSym, hw1, hwLt,
              by dsimp only [vals, Arg.val]; exact ns_bv64_mul_1024 _,
              by dsimp only [vals, Arg.val]; exact hwBv,
              by fsteps_straight; exact hJ_v _ _ ⟨rfl, rfl⟩⟩
      · intro J_c hJ_c
        have hax3 : axis = 0 ∨ axis = 1 ∨ axis = 2 := by omega
        rcases hax3 with rfl | rfl | rfl
        · fguard; fsteps_straight
          refine ns_wp_load64_eq hAddr0 hPtRo.2.2.2.2.1 ?_; fsteps_straight
          exact hJ_c _ _ ⟨rfl, rfl⟩
        · fguard; fguard; fsteps_straight
          refine ns_wp_load64_eq (congrArg (· + 8#64) hAddr0) hPtRo.2.2.2.2.2.1 ?_
          fsteps_straight; exact hJ_c _ _ ⟨rfl, rfl⟩
        · fguard; fguard; fsteps_straight
          refine ns_wp_load64_eq (congrArg (· + 16#64) hAddr0) hPtRo.2.2.2.2.2.2.1 ?_
          fsteps_straight; exact hJ_c _ _ ⟨rfl, rfl⟩
    · have hjEq : jBv.toNat = pm.degV + 1 := by
        rw [ns_bv64_ofNat_toNat (by omega)] at hJGt; omega
      fsteps_straight; apply hIH_out
      · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; omega
      · dsimp only; rw [ns_bv64_add1_toNat (by omega), ns_axisPrefixVals_succ]
        rw [hjEq] at hAccIn; exact ⟨rfl, by omega, hAccIn⟩
  · have hiEq : iBv.toNat = pm.degU + 1 := by
      rw [ns_bv64_ofNat_toNat (by omega)] at hIGt; omega
    rw [hiEq, ns_patchAxisBound_eq_fold] at hAccOut
    rcases hAccOut with ⟨_, _, rfl⟩
    fsteps_straight; exact hQ

/-! ## 19. `brep_nurbs_patch_write_aabb` -/

private theorem ns_aabb_call_spec {pPtr : BitVec 64} (pm : NurbsSsiPatchModel)
    (cb wb : Int) (ax : Nat) (im : Bool) {m : Mem 64} {Q : Cont [i64]} {X : XPost}
    (hpv : NurbsSsiPatchValid pm cb wb) (hcb : cb ≤ 2 ^ 30) (hwb : wb ≤ 2 ^ 30)
    (hax : ax < 3) (hRo : NurbsSsiPatchActiveRoAt pPtr pm m)
    (hQ : Q (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm ax im), ()) m) :
    nurbsSsiPatchAxisBoundSpec (pPtr, BitVec.ofNat 64 ax, if im then 1#64 else 0#64, ()) m Q X :=
  ⟨pm, cb, wb, ax, im, hpv, hcb, hwb, hax, rfl, rfl, hRo, hQ⟩

local macro "ns_aabb_step " h:term:arg p:term:arg c:term:arg b:term:arg ax:term:arg im:term:arg
    hp:term:arg hc:term:arg hb:term:arg hr:term:arg hm:term:arg R:term:arg a:term:arg w:term:arg
    " => " mO:ident hO:ident : tactic =>
  `(tactic| (
    fsteps_straight; apply wp_call_of_spec; apply $h
    refine ns_aabb_call_spec $p $c $b $ax $im $hp $hc $hb (by omega)
      (ns_frame_patchActive (fperm% $hm : (_ ⋆ $R) _) $hr) ?_
    fsteps_straight
    refine ns_wp_store64_val_eq (rfl : _ = $a) (rfl : _ = _)
      (fperm% $hm : (cell64 $a $w ⋆ _) _) fun $mO $hO => ?_))

/-- 19. `brep_nurbs_patch_write_aabb`: exact tight convex-hull 3D AABB writer. -/
public theorem nurbsSsi_patch_write_aabb_wp (Γ : Env)
    (hAxisBnd : Γ.Has "brep_nurbs_patch_axis_bound" nurbsSsiPatchAxisBoundSpec) :
    ∀ xs m Q X, nurbsSsiPatchWriteAabbSpec xs m Q X →
      Func.wp Γ brep_nurbs_patch_write_aabb.body xs m Q X := by
  dsimp only [brep_nurbs_patch_write_aabb, nurbsSsiPatchWriteAabbSpec]
  rintro ⟨pPtr, boxPtr, ⟨⟩⟩ m Q X ⟨pm, cb, wb, R, hpv, hcb, hwb, hm, hRo, hQ⟩
  dsimp only at hm hRo hQ
  obtain ⟨w0, w1, w2, w3, w4, w5, w6, w7, hm0⟩ := ns_word64Slots_unpack8 hm
  unfold Func.wp brep_nurbs_patch_write_aabb_body
  ns_aabb_step hAxisBnd pm cb wb 0 false hpv hcb hwb hRo hm0 R boxPtr w0 => m1 hm1
  ns_aabb_step hAxisBnd pm cb wb 0 true hpv hcb hwb hRo hm1 R (boxPtr + 8#64) w1 => m2 hm2
  ns_aabb_step hAxisBnd pm cb wb 1 false hpv hcb hwb hRo hm2 R (boxPtr + 16#64) w2 => m3 hm3
  ns_aabb_step hAxisBnd pm cb wb 1 true hpv hcb hwb hRo hm3 R (boxPtr + 24#64) w3 => m4 hm4
  ns_aabb_step hAxisBnd pm cb wb 2 false hpv hcb hwb hRo hm4 R (boxPtr + 32#64) w4 => m5 hm5
  ns_aabb_step hAxisBnd pm cb wb 2 true hpv hcb hwb hRo hm5 R (boxPtr + 40#64) w5 => m6 hm6
  fsteps_straight
  refine ns_wp_store64_val_eq (rfl : _ = boxPtr + 48#64)
    (show (1024 : BitVec 64) = BitVec.ofInt 64 1024 from by decide)
    (fperm% hm6 : (cell64 (boxPtr + 48#64) w6 ⋆ _) m6) fun m7 hm7 => ?_
  fsteps_straight
  refine ns_wp_store64_val_eq (rfl : _ = boxPtr + 56#64) (rfl : (0 : BitVec 64) = 0#64)
    (fperm% hm7 : (cell64 (boxPtr + 56#64) w7 ⋆ _) m7) fun m8 hm8 => ?_
  fsteps_straight; apply hQ m8
  have h8 : ((cell64 boxPtr (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm 0 false)) ⋆
      cell64 (boxPtr + 8#64) (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm 0 true)) ⋆
      cell64 (boxPtr + 16#64) (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm 1 false)) ⋆
      cell64 (boxPtr + 24#64) (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm 1 true)) ⋆
      cell64 (boxPtr + 32#64) (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm 2 false)) ⋆
      cell64 (boxPtr + 40#64) (BitVec.ofInt 64 (nurbsSsiPatchAxisBound pm 2 true)) ⋆
      cell64 (boxPtr + 48#64) (BitVec.ofInt 64 1024) ⋆
      cell64 (boxPtr + 56#64) 0#64) ⋆ R) m8 := by fperm hm8
  exact ns_sep_weaken_l h8 fun _ hc =>
    ⟨ns_patchAxisBound_inI64 hpv hcb hwb (axis := 0) (by omega) false,
     ns_patchAxisBound_inI64 hpv hcb hwb (axis := 0) (by omega) true,
     ns_patchAxisBound_inI64 hpv hcb hwb (axis := 1) (by omega) false,
     ns_patchAxisBound_inI64 hpv hcb hwb (axis := 1) (by omega) true,
     ns_patchAxisBound_inI64 hpv hcb hwb (axis := 2) (by omega) false,
     ns_patchAxisBound_inI64 hpv hcb hwb (axis := 2) (by omega) true,
     by unfold NurbsSsiInI64 nurbsSsiPatchAABB nurbsSsiAabbScale; dsimp only; omega, hc⟩

/-! ## 20. `brep_nurbs_subdiv_line` -/

private theorem ns_bv64_shl2 {f : Nat} (hf : f ≤ 3) :
    BitVec.ofNat 64 f <<< (2 : Nat) = BitVec.ofNat 64 (f * 4) := by
  have hf4 : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
  rcases hf4 with rfl | rfl | rfl | rfl <;> decide
private theorem ns_idxAt_step {sd f t : Nat} (hsd : sd ≤ 1) (hf : f ≤ 3) (ht : t < 3) :
    BitVec.ofNat 64 (if sd = 0 then t * 4 + f else f * 4 + t) +
      BitVec.ofNat 64 (if sd = 0 then 4 else 1) =
    BitVec.ofNat 64 (if sd = 0 then (t + 1) * 4 + f else f * 4 + (t + 1)) := by
  have hsd2 : sd = 0 ∨ sd = 1 := by omega
  rcases hsd2 with rfl | rfl <;>
  · simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
        ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega
private theorem ns_subdivHalf_ctrlAt {pm : NurbsSsiPatchModel} {sd fixed t : Nat}
    (hdu : pm.degU ≤ 3) (hdv : pm.degV ≤ 3) (hsd : sd ≤ 1)
    (hfix : fixed ≤ (if sd = 0 then pm.degV else pm.degU))
    (ht : t ≤ (if sd = 0 then pm.degU else pm.degV)) (isHi : Bool) :
    let idxAt (k : Nat) : Nat := if sd = 0 then k * 4 + fixed else fixed * 4 + k
    nurbsSsiCtrlAt (nurbsSsiSubdivideHalf pm sd isHi).ctrl (idxAt t) =
      nurbsSsiSubdiv1D (if sd = 0 then pm.degU else pm.degV)
        (nurbsSsiCtrlAt pm.ctrl (idxAt 0)) (nurbsSsiCtrlAt pm.ctrl (idxAt 1))
        (nurbsSsiCtrlAt pm.ctrl (idxAt 2)) (nurbsSsiCtrlAt pm.ctrl (idxAt 3)) t isHi := by
  have hsd2 : sd = 0 ∨ sd = 1 := by omega
  rcases hsd2 with rfl | rfl
  · simp only [↓reduceIte] at hfix ht ⊢
    have hidx : t * 4 + fixed < 16 := by omega
    have hdiv : (t * 4 + fixed) / 4 = t := by omega
    have hmod : (t * 4 + fixed) % 4 = fixed := by omega
    simp only [nurbsSsiSubdivideHalf, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some, hdiv, hmod, ht, hfix, and_self,
      ↓reduceIte, Nat.zero_mul, Nat.zero_add, Nat.one_mul,
      show 2 * 4 = 8 from rfl, show 3 * 4 = 12 from rfl]
  · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hfix ht ⊢
    have hidx : fixed * 4 + t < 16 := by omega
    have hdiv : (fixed * 4 + t) / 4 = fixed := by omega
    have hmod : (fixed * 4 + t) % 4 = t := by omega
    simp only [nurbsSsiSubdivideHalf, nurbsSsiCtrlAt, List.getD_eq_getElem?_getD,
      List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some, hdiv, hmod, ht, hfix, and_self,
      show (1 : Nat) ≠ 0 by decide, ↓reduceIte, Nat.add_zero]
private theorem ns_subdivHalf_pt_inI64 {pm : NurbsSsiPatchModel} {sd fixed t : Nat}
    (hpv : NurbsSsiPatchValid pm 1048576 65536) (hsd : sd ≤ 1)
    (hfix : fixed ≤ (if sd = 0 then pm.degV else pm.degU))
    (ht : t ≤ (if sd = 0 then pm.degU else pm.degV)) (isHi : Bool) :
    let idx := if sd = 0 then t * 4 + fixed else fixed * 4 + t
    let pt := nurbsSsiCtrlAt (nurbsSsiSubdivideHalf pm sd isHi).ctrl idx
    NurbsSsiInI64 pt.wx ∧ NurbsSsiInI64 pt.wy ∧ NurbsSsiInI64 pt.wz ∧ NurbsSsiInI64 pt.w := by
  have hSub := nurbs_subdivide_patch_exact_and_hull hpv hsd
  have hV : NurbsSsiPatchValid (nurbsSsiSubdivideHalf pm sd isHi) (8 * 1048576) (8 * 65536) :=
    match isHi with | false => hSub.1 | true => hSub.2.1
  have hsd2 : sd = 0 ∨ sd = 1 := by omega
  rcases hsd2 with rfl | rfl
  · simp only [↓reduceIte] at hfix ht ⊢
    have hpt := hV.2.2.2.2.2 t fixed ht hfix
    exact ⟨ns_inI64_of_sym hpt.1 (by decide), ns_inI64_of_sym hpt.2.1 (by decide),
      ns_inI64_of_sym hpt.2.2.1 (by decide), by unfold NurbsSsiInI64; omega⟩
  · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hfix ht ⊢
    have hpt := hV.2.2.2.2.2 fixed t hfix ht
    exact ⟨ns_inI64_of_sym hpt.1 (by decide), ns_inI64_of_sym hpt.2.1 (by decide),
      ns_inI64_of_sym hpt.2.2.1 (by decide), by unfold NurbsSsiInI64; omega⟩

/-- 20. `brep_nurbs_subdiv_line`: exact 1D midpoint de Casteljau subdivision on one line. -/
public theorem nurbsSsi_subdiv_line_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiSubdivLineSpec xs m Q X →
      Func.wp Γ brep_nurbs_subdiv_line.body xs m Q X := by
  dsimp only [brep_nurbs_subdiv_line, nurbsSsiSubdivLineSpec]
  rintro ⟨inPtr, liBv, loPtr, hiPtr, ⟨⟩⟩ m Q X
    ⟨pm, sd, fixed, R, hpv, hsd, hfix, rfl, hm, hRo, hQ⟩
  dsimp only at hm hRo hQ
  rcases hpv with ⟨hlen, hdu1, hdu3, hdv1, hdv3, hpts⟩
  have hpv' : NurbsSsiPatchValid pm 1048576 65536 := ⟨hlen, hdu1, hdu3, hdv1, hdv3, hpts⟩
  have hfix3 : fixed ≤ 3 := by split at hfix <;> omega
  let lineDeg := if sd = 0 then pm.degU else pm.degV
  let idxAt (t : Nat) : Nat := if sd = 0 then t * 4 + fixed else fixed * 4 + t
  let loP := nurbsSsiSubdivideHalf pm sd false
  let hiP := nurbsSsiSubdivideHalf pm sd true
  have hld1 : 1 ≤ lineDeg := by dsimp [lineDeg]; split <;> omega
  have hld3 : lineDeg ≤ 3 := by dsimp [lineDeg]; split <;> omega
  have hPtRo (t : Nat) (ht : t ≤ lineDeg) :
      ∀ mR, R mR → NurbsSsiCtrlPtRoAt (inPtr + BitVec.ofNat 64 (16 + 32 * idxAt t))
        (nurbsSsiCtrlAt pm.ctrl (idxAt t)) mR := by
    intro mR hmR; have hr := hRo mR hmR
    have hsd2 : sd = 0 ∨ sd = 1 := by omega
    rcases hsd2 with rfl | rfl
    · simp only [idxAt, lineDeg, ↓reduceIte] at hfix ht ⊢; exact hr.2.2.2.2.2 t fixed ht hfix
    · simp only [idxAt, lineDeg, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hfix ht ⊢
      exact hr.2.2.2.2.2 fixed t hfix ht
  change wp Γ Q X (brep_nurbs_subdiv_line_body Val Cont
    (inPtr, BitVec.ofNat 64 (sd * 8 + fixed), loPtr, hiPtr, ())) m
  refine FC.Head.head_wp_lshr_imm (c := 3) rfl rfl ?_
  fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (degBv, ()) ml =>
    m = ml ∧ degBv = BitVec.ofNat 64 lineDeg)
  · rintro _ ⟨degBv, ⟨⟩⟩ _ ⟨rfl, hDegEq⟩; fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun (i0Bv, ()) ml =>
      m = ml ∧ i0Bv = BitVec.ofNat 64 (idxAt 0))
    · rintro _ ⟨i0Bv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
      apply wp_join_group (ts := [i64]) (P := fun (stepBv, ()) ml =>
        m = ml ∧ stepBv = BitVec.ofNat 64 (if sd = 0 then 4 else 1))
      · rintro _ ⟨stepBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
        have hIdxLt (t : Nat) (ht : t ≤ 3) : idxAt t < 16 := by dsimp [idxAt]; split <;> omega
        let i0v := BitVec.ofNat 64 (idxAt 0)
        let stv := BitVec.ofNat 64 (if sd = 0 then 4 else 1)
        have hi1 : i0v + stv = BitVec.ofNat 64 (idxAt 1) :=
          ns_idxAt_step hsd hfix3 (t := 0) (by omega)
        have hi2 : i0v + stv + stv = BitVec.ofNat 64 (idxAt 2) := by
          rw [hi1]; exact ns_idxAt_step hsd hfix3 (t := 1) (by omega)
        have hi3 : i0v + stv + stv + stv = BitVec.ofNat 64 (idxAt 3) := by
          rw [hi2]; exact ns_idxAt_step hsd hfix3 (t := 2) (by omega)
        let p0 := nurbsSsiCtrlAt pm.ctrl (idxAt 0); let p1 := nurbsSsiCtrlAt pm.ctrl (idxAt 1)
        let p2 := nurbsSsiCtrlAt pm.ctrl (idxAt 2); let p3 := nurbsSsiCtrlAt pm.ctrl (idxAt 3)
        let aLo (t : Nat) := loPtr + BitVec.ofNat 64 (16 + 32 * idxAt t)
        let aHi (t : Nat) := hiPtr + BitVec.ofNat 64 (16 + 32 * idxAt t)
        have hIn0 := ns_patch_ctrl_addr inPtr i0v (hIdxLt 0 (by omega)) rfl
        have hIn1 := ns_patch_ctrl_addr inPtr (i0v + stv) (hIdxLt 1 (by omega)) hi1
        have hIn2 := ns_patch_ctrl_addr inPtr (i0v + stv + stv) (hIdxLt 2 (by omega)) hi2
        have hIn3 := ns_patch_ctrl_addr inPtr (i0v + stv + stv + stv) (hIdxLt 3 (by omega)) hi3
        have hLo0 : loPtr + (16 : BitVec 64) + i0v * (32 : BitVec 64) = aLo 0 :=
          ns_patch_ctrl_addr loPtr i0v (hIdxLt 0 (by omega)) rfl
        have hLo1 : loPtr + (16 : BitVec 64) + (i0v + stv) * (32 : BitVec 64) = aLo 1 :=
          ns_patch_ctrl_addr loPtr (i0v + stv) (hIdxLt 1 (by omega)) hi1
        have hLo2 : loPtr + (16 : BitVec 64) + (i0v + stv + stv) * (32 : BitVec 64) = aLo 2 :=
          ns_patch_ctrl_addr loPtr (i0v + stv + stv) (hIdxLt 2 (by omega)) hi2
        have hLo3 :
            loPtr + (16 : BitVec 64) + (i0v + stv + stv + stv) * (32 : BitVec 64) = aLo 3 :=
          ns_patch_ctrl_addr loPtr (i0v + stv + stv + stv) (hIdxLt 3 (by omega)) hi3
        have hHi0 : hiPtr + (16 : BitVec 64) + i0v * (32 : BitVec 64) = aHi 0 :=
          ns_patch_ctrl_addr hiPtr i0v (hIdxLt 0 (by omega)) rfl
        have hHi1 : hiPtr + (16 : BitVec 64) + (i0v + stv) * (32 : BitVec 64) = aHi 1 :=
          ns_patch_ctrl_addr hiPtr (i0v + stv) (hIdxLt 1 (by omega)) hi1
        have hHi2 : hiPtr + (16 : BitVec 64) + (i0v + stv + stv) * (32 : BitVec 64) = aHi 2 :=
          ns_patch_ctrl_addr hiPtr (i0v + stv + stv) (hIdxLt 2 (by omega)) hi2
        have hHi3 :
            hiPtr + (16 : BitVec 64) + (i0v + stv + stv + stv) * (32 : BitVec 64) = aHi 3 :=
          ns_patch_ctrl_addr hiPtr (i0v + stv + stv + stv) (hIdxLt 3 (by omega)) hi3
        have hL0 : ∀ mR, R mR →
            NurbsSsiCtrlPtRoAt (inPtr + BitVec.ofNat 64 (16 + 32 * idxAt 0)) p0 mR :=
          hPtRo 0 (by omega)
        have hL1 : ∀ mR, R mR →
            NurbsSsiCtrlPtRoAt (inPtr + BitVec.ofNat 64 (16 + 32 * idxAt 1)) p1 mR :=
          hPtRo 1 (by omega)
        have hAt (isHi : Bool) (t : Nat) (ht : t ≤ lineDeg) :=
          ns_subdivHalf_ctrlAt hdu3 hdv3 hsd hfix ht isHi
        have hIAt (isHi : Bool) (t : Nat) (ht : t ≤ lineDeg) :=
          ns_subdivHalf_pt_inI64 hpv' hsd hfix ht isHi
        have hD3 : lineDeg = 1 ∨ lineDeg = 2 ∨ lineDeg = 3 := by omega
        rcases hD3 with hDeg1 | hDeg2 | hDeg3
        · -- `deg == 1`
          have hDegBv : degBv = 1#64 := by rw [hDegEq, hDeg1]
          fguard; fsteps_straight
          have hlo0 : nurbsSsiCtrlAt loP.ctrl (idxAt 0) =
              ⟨2 * p0.wx, 2 * p0.wy, 2 * p0.wz, 2 * p0.w⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg1, nurbsSsiSubdiv1D, nurbsSsiCtrlScale, p0] using
              hAt false 0 (by omega)
          have hlo1 : nurbsSsiCtrlAt loP.ctrl (idxAt 1) =
              ⟨p0.wx + p1.wx, p0.wy + p1.wy, p0.wz + p1.wz, p0.w + p1.w⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg1, nurbsSsiSubdiv1D, nurbsSsiCtrlAdd, p0, p1] using
              hAt false 1 (by omega)
          have hhi0 : nurbsSsiCtrlAt hiP.ctrl (idxAt 0) =
              ⟨p0.wx + p1.wx, p0.wy + p1.wy, p0.wz + p1.wz, p0.w + p1.w⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg1, nurbsSsiSubdiv1D, nurbsSsiCtrlAdd, p0, p1] using
              hAt true 0 (by omega)
          have hhi1 : nurbsSsiCtrlAt hiP.ctrl (idxAt 1) =
              ⟨2 * p1.wx, 2 * p1.wy, 2 * p1.wz, 2 * p1.w⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg1, nurbsSsiSubdiv1D, nurbsSsiCtrlScale, p1] using
              hAt true 1 (by omega)
          change ((Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (aLo t) ⋆ acc) (lineDeg + 1) ⋆
            Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (aHi t) ⋆ acc) (lineDeg + 1)) ⋆ R) m at hm
          rw [hDeg1] at hm
          change (((NurbsSsiCtrlPtSlot (aLo 1) ⋆ (NurbsSsiCtrlPtSlot (aLo 0) ⋆ emp)) ⋆
            (NurbsSsiCtrlPtSlot (aHi 1) ⋆ (NurbsSsiCtrlPtSlot (aHi 0) ⋆ emp))) ⋆ R) m at hm
          ns_copy1_scale hm R hL0 hIn0 (aLo 0) hLo0 (ns_bv64_2_mul _)
            (hlo0 ▸ hIAt false 0 (by omega)) hlo0 => m1 hm1; fsteps_straight
          ns_load2_mid hm1 R hL0 hIn0 hL1 hIn1
          ns_store4_plain hm1 (aLo 1) hLo1 (ns_bv64_ofInt_add _ _)
            (ns_bv64_ofInt_add _ _) (ns_bv64_ofInt_add _ _) (ns_bv64_ofInt_add _ _)
            (hlo1 ▸ hIAt false 1 (by omega)) hlo1 => m2 hm2; fsteps_straight
          ns_store4_plain hm2 (aHi 0) hHi0 (ns_bv64_ofInt_add _ _)
            (ns_bv64_ofInt_add _ _) (ns_bv64_ofInt_add _ _) (ns_bv64_ofInt_add _ _)
            (hhi0 ▸ hIAt true 0 (by omega)) hhi0 => m3 hm3; fsteps_straight
          ns_copy1_scale hm3 R hL1 hIn1 (aHi 1) hHi1 (ns_bv64_2_mul _)
            (hhi1 ▸ hIAt true 1 (by omega)) hhi1 => m4 hm4; fsteps_straight; apply hQ m4
          change ((Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (aLo t)
            (nurbsSsiCtrlAt loP.ctrl (idxAt t)) ⋆ acc) (lineDeg + 1) ⋆
            Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (aHi t)
            (nurbsSsiCtrlAt hiP.ctrl (idxAt t)) ⋆ acc) (lineDeg + 1)) ⋆ R) m4
          rw [hDeg1]
          change (((NurbsSsiCtrlPtAt (aLo 1) (nurbsSsiCtrlAt loP.ctrl (idxAt 1)) ⋆
            (NurbsSsiCtrlPtAt (aLo 0) (nurbsSsiCtrlAt loP.ctrl (idxAt 0)) ⋆ emp)) ⋆
            (NurbsSsiCtrlPtAt (aHi 1) (nurbsSsiCtrlAt hiP.ctrl (idxAt 1)) ⋆
            (NurbsSsiCtrlPtAt (aHi 0) (nurbsSsiCtrlAt hiP.ctrl (idxAt 0)) ⋆ emp))) ⋆ R) m4
          fperm hm4
        · -- `deg == 2`
          have hDegBv : degBv = 2#64 := by rw [hDegEq, hDeg2]
          fguard => hT1 hF1
          · rw [hDegBv] at hT1; exact absurd hT1 (by decide)
          fguard => hT2 hF2
          fsteps_straight
          have hL2 : ∀ mR, R mR →
              NurbsSsiCtrlPtRoAt (inPtr + BitVec.ofNat 64 (16 + 32 * idxAt 2)) p2 mR :=
            hPtRo 2 (by omega)
          have hlo0 : nurbsSsiCtrlAt loP.ctrl (idxAt 0) =
              ⟨4 * p0.wx, 4 * p0.wy, 4 * p0.wz, 4 * p0.w⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg2, nurbsSsiSubdiv1D, nurbsSsiCtrlScale, p0] using
              hAt false 0 (by omega)
          have hlo1 : nurbsSsiCtrlAt loP.ctrl (idxAt 1) =
              ⟨2 * (p0.wx + p1.wx), 2 * (p0.wy + p1.wy),
               2 * (p0.wz + p1.wz), 2 * (p0.w + p1.w)⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg2, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1] using hAt false 1 (by omega)
          have hlo2 : nurbsSsiCtrlAt loP.ctrl (idxAt 2) =
              ⟨p0.wx + 2 * p1.wx + p2.wx, p0.wy + 2 * p1.wy + p2.wy,
               p0.wz + 2 * p1.wz + p2.wz, p0.w + 2 * p1.w + p2.w⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg2, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1, p2] using hAt false 2 (by omega)
          have hhi0 : nurbsSsiCtrlAt hiP.ctrl (idxAt 0) =
              ⟨p0.wx + 2 * p1.wx + p2.wx, p0.wy + 2 * p1.wy + p2.wy,
               p0.wz + 2 * p1.wz + p2.wz, p0.w + 2 * p1.w + p2.w⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg2, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1, p2] using hAt true 0 (by omega)
          have hhi1 : nurbsSsiCtrlAt hiP.ctrl (idxAt 1) =
              ⟨2 * (p1.wx + p2.wx), 2 * (p1.wy + p2.wy),
               2 * (p1.wz + p2.wz), 2 * (p1.w + p2.w)⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg2, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p1, p2] using hAt true 1 (by omega)
          have hhi2 : nurbsSsiCtrlAt hiP.ctrl (idxAt 2) =
              ⟨4 * p2.wx, 4 * p2.wy, 4 * p2.wz, 4 * p2.w⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg2, nurbsSsiSubdiv1D, nurbsSsiCtrlScale, p2] using
              hAt true 2 (by omega)
          change ((Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (aLo t) ⋆ acc) (lineDeg + 1) ⋆
            Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (aHi t) ⋆ acc) (lineDeg + 1)) ⋆ R) m at hm
          rw [hDeg2] at hm
          change (((NurbsSsiCtrlPtSlot (aLo 2) ⋆ (NurbsSsiCtrlPtSlot (aLo 1) ⋆
            (NurbsSsiCtrlPtSlot (aLo 0) ⋆ emp))) ⋆ (NurbsSsiCtrlPtSlot (aHi 2) ⋆
            (NurbsSsiCtrlPtSlot (aHi 1) ⋆ (NurbsSsiCtrlPtSlot (aHi 0) ⋆ emp)))) ⋆ R) m at hm
          ns_copy1_scale hm R hL0 hIn0 (aLo 0) hLo0 (ns_bv64_4_mul _)
            (hlo0 ▸ hIAt false 0 (by omega)) hlo0 => m1 hm1; fsteps_straight
          ns_copy2_comb hm1 R hL0 hIn0 hL1 hIn1 (aLo 1)
            hLo1 (ns_bv64_2_mul_add _ _) (hlo1 ▸ hIAt false 1 (by omega)) hlo1 =>
            m2 hm2; fsteps_straight
          ns_load3_mid hm2 R hL0 hIn0 hL1 hIn1 hL2 hIn2
          ns_store4_plain hm2 (aLo 2) hLo2 (ns_bv64_d2_mid _ _ _)
            (ns_bv64_d2_mid _ _ _) (ns_bv64_d2_mid _ _ _) (ns_bv64_d2_mid _ _ _)
            (hlo2 ▸ hIAt false 2 (by omega)) hlo2 => m3 hm3; fsteps_straight
          ns_store4_plain hm3 (aHi 0) hHi0 (ns_bv64_d2_mid _ _ _)
            (ns_bv64_d2_mid _ _ _) (ns_bv64_d2_mid _ _ _) (ns_bv64_d2_mid _ _ _)
            (hhi0 ▸ hIAt true 0 (by omega)) hhi0 => m4 hm4; fsteps_straight
          ns_copy2_comb hm4 R hL1 hIn1 hL2 hIn2 (aHi 1)
            hHi1 (ns_bv64_2_mul_add _ _) (hhi1 ▸ hIAt true 1 (by omega)) hhi1 =>
            m5 hm5; fsteps_straight
          ns_copy1_scale hm5 R hL2 hIn2 (aHi 2) hHi2 (ns_bv64_4_mul _)
            (hhi2 ▸ hIAt true 2 (by omega)) hhi2 => m6 hm6; fsteps_straight; apply hQ m6
          change ((Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (aLo t)
            (nurbsSsiCtrlAt loP.ctrl (idxAt t)) ⋆ acc) (lineDeg + 1) ⋆
            Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (aHi t)
            (nurbsSsiCtrlAt hiP.ctrl (idxAt t)) ⋆ acc) (lineDeg + 1)) ⋆ R) m6
          rw [hDeg2]
          change (((NurbsSsiCtrlPtAt (aLo 2) (nurbsSsiCtrlAt loP.ctrl (idxAt 2)) ⋆
            (NurbsSsiCtrlPtAt (aLo 1) (nurbsSsiCtrlAt loP.ctrl (idxAt 1)) ⋆
            (NurbsSsiCtrlPtAt (aLo 0) (nurbsSsiCtrlAt loP.ctrl (idxAt 0)) ⋆ emp))) ⋆
            (NurbsSsiCtrlPtAt (aHi 2) (nurbsSsiCtrlAt hiP.ctrl (idxAt 2)) ⋆
            (NurbsSsiCtrlPtAt (aHi 1) (nurbsSsiCtrlAt hiP.ctrl (idxAt 1)) ⋆
            (NurbsSsiCtrlPtAt (aHi 0) (nurbsSsiCtrlAt hiP.ctrl (idxAt 0)) ⋆ emp)))) ⋆ R) m6
          fperm hm6
        · -- `deg == 3`
          have hDegBv : degBv = 3#64 := by rw [hDegEq, hDeg3]
          fguard => hT1 hF1
          · rw [hDegBv] at hT1; exact absurd hT1 (by decide)
          fguard => hT2 hF2
          · rw [hDegBv] at hT2; exact absurd hT2 (by decide)
          fsteps_straight
          have hL2 : ∀ mR, R mR →
              NurbsSsiCtrlPtRoAt (inPtr + BitVec.ofNat 64 (16 + 32 * idxAt 2)) p2 mR :=
            hPtRo 2 (by omega)
          have hL3 : ∀ mR, R mR →
              NurbsSsiCtrlPtRoAt (inPtr + BitVec.ofNat 64 (16 + 32 * idxAt 3)) p3 mR :=
            hPtRo 3 (by omega)
          have hlo0 : nurbsSsiCtrlAt loP.ctrl (idxAt 0) =
              ⟨8 * p0.wx, 8 * p0.wy, 8 * p0.wz, 8 * p0.w⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale, p0] using
              hAt false 0 (by omega)
          have hlo1 : nurbsSsiCtrlAt loP.ctrl (idxAt 1) =
              ⟨4 * (p0.wx + p1.wx), 4 * (p0.wy + p1.wy),
               4 * (p0.wz + p1.wz), 4 * (p0.w + p1.w)⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1] using hAt false 1 (by omega)
          have hlo2 : nurbsSsiCtrlAt loP.ctrl (idxAt 2) =
              ⟨2 * (p0.wx + 2 * p1.wx + p2.wx), 2 * (p0.wy + 2 * p1.wy + p2.wy),
               2 * (p0.wz + 2 * p1.wz + p2.wz), 2 * (p0.w + 2 * p1.w + p2.w)⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1, p2] using hAt false 2 (by omega)
          have hlo3 : nurbsSsiCtrlAt loP.ctrl (idxAt 3) =
              ⟨(p0.wx + 3 * p1.wx) + (3 * p2.wx + p3.wx),
               (p0.wy + 3 * p1.wy) + (3 * p2.wy + p3.wy),
               (p0.wz + 3 * p1.wz) + (3 * p2.wz + p3.wz),
               (p0.w + 3 * p1.w) + (3 * p2.w + p3.w)⟩ := by
            simpa [loP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1, p2, p3] using hAt false 3 (by omega)
          have hhi0 : nurbsSsiCtrlAt hiP.ctrl (idxAt 0) =
              ⟨(p0.wx + 3 * p1.wx) + (3 * p2.wx + p3.wx),
               (p0.wy + 3 * p1.wy) + (3 * p2.wy + p3.wy),
               (p0.wz + 3 * p1.wz) + (3 * p2.wz + p3.wz),
               (p0.w + 3 * p1.w) + (3 * p2.w + p3.w)⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p0, p1, p2, p3] using hAt true 0 (by omega)
          have hhi1 : nurbsSsiCtrlAt hiP.ctrl (idxAt 1) =
              ⟨2 * (p1.wx + 2 * p2.wx + p3.wx), 2 * (p1.wy + 2 * p2.wy + p3.wy),
               2 * (p1.wz + 2 * p2.wz + p3.wz), 2 * (p1.w + 2 * p2.w + p3.w)⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p1, p2, p3] using hAt true 1 (by omega)
          have hhi2 : nurbsSsiCtrlAt hiP.ctrl (idxAt 2) =
              ⟨4 * (p2.wx + p3.wx), 4 * (p2.wy + p3.wy),
               4 * (p2.wz + p3.wz), 4 * (p2.w + p3.w)⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale,
              nurbsSsiCtrlAdd, p2, p3] using hAt true 2 (by omega)
          have hhi3 : nurbsSsiCtrlAt hiP.ctrl (idxAt 3) =
              ⟨8 * p3.wx, 8 * p3.wy, 8 * p3.wz, 8 * p3.w⟩ := by
            simpa [hiP, idxAt, lineDeg, hDeg3, nurbsSsiSubdiv1D, nurbsSsiCtrlScale, p3] using
              hAt true 3 (by omega)
          change ((Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (aLo t) ⋆ acc) (lineDeg + 1) ⋆
            Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (aHi t) ⋆ acc) (lineDeg + 1)) ⋆ R) m at hm
          rw [hDeg3] at hm
          change (((NurbsSsiCtrlPtSlot (aLo 3) ⋆ (NurbsSsiCtrlPtSlot (aLo 2) ⋆
            (NurbsSsiCtrlPtSlot (aLo 1) ⋆ (NurbsSsiCtrlPtSlot (aLo 0) ⋆ emp)))) ⋆
            (NurbsSsiCtrlPtSlot (aHi 3) ⋆ (NurbsSsiCtrlPtSlot (aHi 2) ⋆
            (NurbsSsiCtrlPtSlot (aHi 1) ⋆ (NurbsSsiCtrlPtSlot (aHi 0) ⋆ emp))))) ⋆ R) m at hm
          ns_copy1_scale hm R hL0 hIn0 (aLo 0) hLo0 (ns_bv64_8_mul _)
            (hlo0 ▸ hIAt false 0 (by omega)) hlo0 => m1 hm1; fsteps_straight
          ns_copy2_comb hm1 R hL0 hIn0 hL1 hIn1 (aLo 1)
            hLo1 (ns_bv64_4_mul_add _ _) (hlo1 ▸ hIAt false 1 (by omega)) hlo1 =>
            m2 hm2; fsteps_straight
          ns_copy3_comb hm2 R hL0 hIn0 hL1 hIn1 hL2 hIn2
            (aLo 2) hLo2 (ns_bv64_2_d2_mid _ _ _)
            (hlo2 ▸ hIAt false 2 (by omega)) hlo2 => m3 hm3; fsteps_straight
          ns_load4_mid hm3 R hL0 hIn0 hL1 hIn1 hL2 hIn2 hL3 hIn3
          ns_store4_plain hm3 (aLo 3) hLo3 (ns_bv64_d3_mid _ _ _ _)
            (ns_bv64_d3_mid _ _ _ _) (ns_bv64_d3_mid _ _ _ _) (ns_bv64_d3_mid _ _ _ _)
            (hlo3 ▸ hIAt false 3 (by omega)) hlo3 => m4 hm4; fsteps_straight
          ns_store4_plain hm4 (aHi 0) hHi0 (ns_bv64_d3_mid _ _ _ _)
            (ns_bv64_d3_mid _ _ _ _) (ns_bv64_d3_mid _ _ _ _) (ns_bv64_d3_mid _ _ _ _)
            (hhi0 ▸ hIAt true 0 (by omega)) hhi0 => m5 hm5; fsteps_straight
          ns_copy3_comb hm5 R hL1 hIn1 hL2 hIn2 hL3 hIn3
            (aHi 1) hHi1 (ns_bv64_2_d2_mid _ _ _)
            (hhi1 ▸ hIAt true 1 (by omega)) hhi1 => m6 hm6; fsteps_straight
          ns_copy2_comb hm6 R hL2 hIn2 hL3 hIn3 (aHi 2)
            hHi2 (ns_bv64_4_mul_add _ _) (hhi2 ▸ hIAt true 2 (by omega)) hhi2 =>
            m7 hm7; fsteps_straight
          ns_copy1_scale hm7 R hL3 hIn3 (aHi 3) hHi3 (ns_bv64_8_mul _)
            (hhi3 ▸ hIAt true 3 (by omega)) hhi3 => m8 hm8; fsteps_straight; apply hQ m8
          change ((Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (aLo t)
            (nurbsSsiCtrlAt loP.ctrl (idxAt t)) ⋆ acc) (lineDeg + 1) ⋆
            Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (aHi t)
            (nurbsSsiCtrlAt hiP.ctrl (idxAt t)) ⋆ acc) (lineDeg + 1)) ⋆ R) m8
          rw [hDeg3]
          change (((NurbsSsiCtrlPtAt (aLo 3) (nurbsSsiCtrlAt loP.ctrl (idxAt 3)) ⋆
            (NurbsSsiCtrlPtAt (aLo 2) (nurbsSsiCtrlAt loP.ctrl (idxAt 2)) ⋆
            (NurbsSsiCtrlPtAt (aLo 1) (nurbsSsiCtrlAt loP.ctrl (idxAt 1)) ⋆
            (NurbsSsiCtrlPtAt (aLo 0) (nurbsSsiCtrlAt loP.ctrl (idxAt 0)) ⋆ emp)))) ⋆
            (NurbsSsiCtrlPtAt (aHi 3) (nurbsSsiCtrlAt hiP.ctrl (idxAt 3)) ⋆
            (NurbsSsiCtrlPtAt (aHi 2) (nurbsSsiCtrlAt hiP.ctrl (idxAt 2)) ⋆
            (NurbsSsiCtrlPtAt (aHi 1) (nurbsSsiCtrlAt hiP.ctrl (idxAt 1)) ⋆
            (NurbsSsiCtrlPtAt (aHi 0) (nurbsSsiCtrlAt hiP.ctrl (idxAt 0)) ⋆ emp))))) ⋆ R) m8
          fperm hm8
      · intro J_s hJ_s
        dsimp only [Arg.val]; rw [ns_bv64_ushr3_lineInfo hsd hfix3]
        have hsd2 : sd = 0 ∨ sd = 1 := by omega
        rcases hsd2 with rfl | rfl <;> (fguard; fsteps_straight; exact hJ_s _ _ ⟨rfl, rfl⟩)
    · intro J_i hJ_i
      dsimp only [Arg.val]
      rw [ns_bv64_ushr3_lineInfo hsd hfix3, ns_bv64_and7_lineInfo hsd hfix3]
      have hsd2 : sd = 0 ∨ sd = 1 := by omega
      rcases hsd2 with rfl | rfl
      · fguard; fsteps_straight; exact hJ_i _ _ ⟨rfl, by simp [idxAt]⟩
      · fguard; fsteps_straight
        exact hJ_i _ _ ⟨rfl, by
          simp only [idxAt, show (1 : Nat) ≠ 0 by omega, ↓reduceIte, Nat.add_zero]
          exact ns_bv64_shl2 hfix3⟩
  · intro J_d hJ_d
    dsimp only [Arg.val]; rw [ns_bv64_ushr3_lineInfo hsd hfix3]
    have hRoM := ns_frame_patchActive hm hRo
    have hsd2 : sd = 0 ∨ sd = 1 := by omega
    rcases hsd2 with rfl | rfl
    · fguard; fsteps_straight
      refine ns_wp_load64_eq rfl hRoM.2.2.2.1 ?_; fsteps_straight; exact hJ_d _ _ ⟨rfl, rfl⟩
    · fguard; fsteps_straight
      refine ns_wp_load64_eq rfl hRoM.2.2.2.2.1 ?_; fsteps_straight; exact hJ_d _ _ ⟨rfl, rfl⟩

/-! ## 21. `brep_nurbs_subdivide_patch_uv` [EXPORT 3] -/

private def nsSubdivActive (du dv sd done idx : Nat) : Bool :=
  decide (idx / 4 ≤ du ∧ idx % 4 ≤ dv ∧ (if sd = 0 then idx % 4 < done else idx / 4 < done))

private def nsInLinePrefix (sd fixed k idx : Nat) : Bool :=
  decide (if sd = 0 then idx % 4 = fixed ∧ idx / 4 < k else idx / 4 = fixed ∧ idx % 4 < k)

private theorem ns_subdiv_carve_line (base : BitVec 64) (pts : List NurbsSsiCtrlPtModel)
    (du dv sd fixed : Nat) (hdu : du ≤ 3) (hdv : dv ≤ 3) (hsd : sd ≤ 1)
    (hfix : fixed ≤ (if sd = 0 then dv else du)) :
    ∀ k (R : Mem 64 → Prop) m, k ≤ (if sd = 0 then du else dv) + 1 →
      (nsCtrlRangeMask (base + 16#64) pts (nsSubdivActive du dv sd fixed)
        (fun _ => true) 0 16 ⋆ R) m →
      (Nat.rec emp (fun t acc =>
        NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (16 + 32 *
          (if sd = 0 then t * 4 + fixed else fixed * 4 + t))) ⋆ acc) k ⋆
       nsCtrlRangeMask (base + 16#64) pts (nsSubdivActive du dv sd fixed)
        (fun i => !nsInLinePrefix sd fixed k i) 0 16 ⋆ R) m
  | 0, R, m, _, h => by
    have h0 : (nsCtrlRangeMask (base + 16#64) pts (nsSubdivActive du dv sd fixed)
        (fun i => !nsInLinePrefix sd fixed 0 i) 0 16 ⋆ R) m :=
      ns_sep_weaken_l h fun mx hmx =>
        ns_ctrlRangeMask_ext (base + 16#64) pts 16 0 mx
          (fun i _ _ => ⟨rfl, by unfold nsInLinePrefix; split <;> simp⟩) hmx
    change ((emp ⋆ _) ⋆ R) m; fperm h0
  | k + 1, R, m, hk, h => by
    have hIH := ns_subdiv_carve_line base pts du dv sd fixed hdu hdv hsd hfix k R m (by omega) h
    have hsd2 : sd = 0 ∨ sd = 1 := by omega
    have hfix3 : fixed ≤ 3 := by rcases hsd2 with rfl | rfl <;> simp at hfix <;> omega
    have hk3 : k ≤ 3 := by rcases hsd2 with rfl | rfl <;> simp at hk <;> omega
    let idx := if sd = 0 then k * 4 + fixed else fixed * 4 + k
    have hIdxLt : idx < 16 := by dsimp [idx]; rcases hsd2 with rfl | rfl <;> simp <;> omega
    have hMaskTrue : (!nsInLinePrefix sd fixed k idx) = true := by
      dsimp [idx, nsInLinePrefix]; rcases hsd2 with rfl | rfl <;> simp <;> omega
    have hActFalse : nsSubdivActive du dv sd fixed idx = false := by
      dsimp [idx, nsSubdivActive]; rcases hsd2 with rfl | rfl <;> simp <;> omega
    have hC := ns_ctrlRangeMask_carve (base + 16#64) pts (nsSubdivActive du dv sd fixed)
      (fun i => !nsInLinePrefix sd fixed k i) idx 16 0 _ m (Nat.zero_le _) hIdxLt
      hMaskTrue hActFalse
      (fperm% hIH : (nsCtrlRangeMask (base + 16#64) pts _ _ 0 16 ⋆ _) m)
    rw [ns_patch_base16_eq base hIdxLt] at hC
    have hExt : (nsCtrlRangeMask (base + 16#64) pts (nsSubdivActive du dv sd fixed)
        (fun i => !nsInLinePrefix sd fixed (k + 1) i) 0 16 ⋆ _) m :=
      ns_sep_weaken_l (fperm% hC : (nsCtrlRangeMask (base + 16#64) pts _ _ 0 16 ⋆ _) m)
        fun mx hmx => ns_ctrlRangeMask_ext (base + 16#64) pts 16 0 mx (fun i _ hi => by
          refine ⟨rfl, ?_⟩
          apply Bool.eq_iff_iff.mpr
          dsimp [idx, nsInLinePrefix]
          rcases hsd2 with rfl | rfl
          · simp only [↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]
            by_cases he : i = k * 4 + fixed
            · subst he; simp; omega
            · simp only [he, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]; omega
          · simp only [show (1 : Nat) ≠ 0 by omega, ↓reduceIte, Bool.not_eq_true',
              decide_eq_false_iff_not]
            by_cases he : i = fixed * 4 + k
            · subst he; simp; omega
            · simp only [he, ↓reduceIte, Bool.not_eq_true', decide_eq_false_iff_not]; omega) hmx
    change (((NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (16 + 32 * idx)) ⋆
      Nat.rec emp (fun t acc => NurbsSsiCtrlPtSlot (base + BitVec.ofNat 64 (16 + 32 *
        (if sd = 0 then t * 4 + fixed else fixed * 4 + t))) ⋆ acc) k) ⋆ _) ⋆ R) m
    fperm hExt

private theorem ns_subdiv_put_line (base : BitVec 64) (q : NurbsSsiPatchModel)
    (sd fixed : Nat) (hsd : sd ≤ 1) (hfix : fixed ≤ 3) :
    ∀ k (active mask : Nat → Bool) (R : Mem 64 → Prop) m, k ≤ 4 →
      (∀ t, t < k → mask (if sd = 0 then t * 4 + fixed else fixed * 4 + t) = false) →
      (Nat.rec emp (fun t acc =>
        NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (16 + 32 *
          (if sd = 0 then t * 4 + fixed else fixed * 4 + t)))
          (nurbsSsiCtrlAt q.ctrl (if sd = 0 then t * 4 + fixed else fixed * 4 + t)) ⋆ acc) k ⋆
       nsCtrlRangeMask (base + 16#64) q.ctrl active mask 0 16 ⋆ R) m →
      (nsCtrlRangeMask (base + 16#64) q.ctrl
        (fun i => active i || nsInLinePrefix sd fixed k i)
        (fun i => mask i || nsInLinePrefix sd fixed k i) 0 16 ⋆ R) m
  | 0, active, mask, R, m, _, _, h => by
    change ((emp ⋆ _) ⋆ R) m at h
    have h0 : (nsCtrlRangeMask (base + 16#64) q.ctrl active mask 0 16 ⋆ R) m := by fperm h
    exact ns_sep_weaken_l h0 fun mx hmx =>
      ns_ctrlRangeMask_ext (base + 16#64) q.ctrl 16 0 mx
        (fun i _ _ => by unfold nsInLinePrefix; split <;> simp) hmx
  | k + 1, active, mask, R, m, hk, hM, h => by
    let idx := if sd = 0 then k * 4 + fixed else fixed * 4 + k
    have hIdxLt : idx < 16 := by dsimp [idx]; split <;> omega
    change ((NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (16 + 32 * idx)) (nurbsSsiCtrlAt q.ctrl idx) ⋆
      Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (16 + 32 *
        (if sd = 0 then t * 4 + fixed else fixed * 4 + t)))
        (nurbsSsiCtrlAt q.ctrl (if sd = 0 then t * 4 + fixed else fixed * 4 + t)) ⋆ acc) k) ⋆
      nsCtrlRangeMask (base + 16#64) q.ctrl active mask 0 16 ⋆ R) m at h
    have hHead : (NurbsSsiCtrlPtAt (base + 16#64 + BitVec.ofNat 64 (32 * idx))
        (nurbsSsiCtrlAt q.ctrl idx) ⋆
        nsCtrlRangeMask (base + 16#64) q.ctrl active mask 0 16 ⋆
        (Nat.rec emp (fun t acc => NurbsSsiCtrlPtAt (base + BitVec.ofNat 64 (16 + 32 *
          (if sd = 0 then t * 4 + fixed else fixed * 4 + t)))
          (nurbsSsiCtrlAt q.ctrl (if sd = 0 then t * 4 + fixed else fixed * 4 + t)) ⋆ acc) k ⋆
         R)) m := by rw [ns_patch_base16_eq base hIdxLt]; fperm h
    have hPut := ns_ctrlRangeMask_put (base + 16#64) q.ctrl active mask idx 16 0 _ m
      (Nat.zero_le _) hIdxLt (hM k (Nat.lt_succ_self k)) hHead
    have hIH := ns_subdiv_put_line base q sd fixed hsd hfix k
      (fun i => if i = idx then true else active i)
      (fun i => if i = idx then true else mask i)
      R m (by omega)
      (fun t ht => by
        have hne : (if sd = 0 then t * 4 + fixed else fixed * 4 + t) ≠ idx := by
          dsimp [idx]; have hsd2 : sd = 0 ∨ sd = 1 := by omega
          rcases hsd2 with rfl | rfl <;> simp <;> omega
        simp only [hne, ↓reduceIte]; exact hM t (by omega))
      (by fperm hPut)
    exact ns_sep_weaken_l hIH fun mx hmx =>
      ns_ctrlRangeMask_ext (base + 16#64) q.ctrl 16 0 mx (fun i _ hi => by
        have hP : (i = idx ∨ nsInLinePrefix sd fixed k i = true) ↔
            nsInLinePrefix sd fixed (k + 1) i = true := by
          dsimp [idx, nsInLinePrefix]; have hsd2 : sd = 0 ∨ sd = 1 := by omega
          rcases hsd2 with rfl | rfl <;>
            (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, decide_eq_true_eq]; omega)
        constructor <;>
        · apply Bool.eq_iff_iff.mpr
          by_cases he : i = idx
          · subst he; simp only [↓reduceIte, Bool.or_eq_true, true_or, hP.mp (Or.inl rfl), or_true]
          · simp only [he, ↓reduceIte, Bool.or_eq_true]
            exact ⟨fun h1 => h1.elim Or.inl (fun h2 => Or.inr (hP.mp (Or.inr h2))),
              fun h1 => h1.elim Or.inl (fun h2 => Or.inr ((hP.mpr h2).resolve_left he))⟩) hmx

/-- 21. **[EXPORT 3]** `brep_nurbs_subdivide_patch_uv`: exact rational de Casteljau
subdivision + tight convex-hull AABBs. -/
public theorem nurbsSsi_subdivide_patch_uv_wp (Γ : Env)
    (hCheckPatch : Γ.Has "brep_nurbs_check_patch" nurbsSsiCheckPatchSpec)
    (hSubdivLine : Γ.Has "brep_nurbs_subdiv_line" nurbsSsiSubdivLineSpec)
    (hWriteAabb : Γ.Has "brep_nurbs_patch_write_aabb" nurbsSsiPatchWriteAabbSpec) :
    ∀ xs m Q X, nurbsSsiSubdividePatchUvSpec xs m Q X →
      Func.wp Γ brep_nurbs_subdivide_patch_uv.body xs m Q X := by
  dsimp only [brep_nurbs_subdivide_patch_uv, nurbsSsiSubdividePatchUvSpec]
  rintro ⟨inPtr, dirBv, loPtr, hiPtr, boxPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | hValid)
  · dsimp only at hNull hQ0
    unfold Func.wp brep_nurbs_subdivide_patch_uv_body
    fguard => hLo0 hLoNe; · fsteps_straight; exact hQ0
    fguard => hHi0 hHiNe; · fsteps_straight; exact hQ0
    fguard => hBox0 hBoxNe; · fsteps_straight; exact hQ0
    fguard => hDirGt _; · fsteps_straight; exact hQ0
    have hIn0 : inPtr = 0#64 := by
      rcases hNull with h | h | h | h
      · exact h
      · exact absurd h hLoNe
      · exact absurd h hHiNe
      · exact absurd h hBoxNe
    fsteps_straight; apply wp_call_of_spec; apply hCheckPatch
    left; refine ⟨hIn0, ?_⟩; fguard; fsteps_straight; exact hQ0
  · rcases hValid with ⟨pm, sd, R, hInNe, hLoNe, hHiNe, hBoxNe, hSdLt, rfl, hm, hRo, hQ⟩
    dsimp only at hInNe hLoNe hHiNe hBoxNe hm hRo hQ
    unfold Func.wp brep_nurbs_subdivide_patch_uv_body
    fguard; fguard; fguard
    fguard => hDirGt hDirLe
    · rw [ns_bv64_ofNat_toNat hSdLt] at hDirGt; fsteps_straight
      exact hQ 0#64 m (ns_fail0_iff fun h => by omega) (Or.inl rfl)
        (fun h => absurd h (by decide)) (fun _ => hm)
    have hSd1 : sd ≤ 1 := by rw [ns_bv64_ofNat_toNat hSdLt] at hDirLe; exact hDirLe
    fsteps_straight; apply wp_call_of_spec; apply hCheckPatch
    right
    refine ⟨pm, 1048576, 65536, hInNe, by omega, by omega, rfl, rfl,
      ns_frame_patch hm hRo, ?_⟩
    intro rc hIff hRc01
    fguard => hRcNe1 hRcEq1
    · have hNotPv : ¬ NurbsSsiPatchValid pm 1048576 65536 := fun h => hRcNe1 (hIff.mpr h)
      fsteps_straight
      exact hQ 0#64 m (ns_fail0_iff fun h => hNotPv h.2) (Or.inl rfl)
        (fun h => absurd h (by decide)) (fun _ => hm)
    have hpv : NurbsSsiPatchValid pm 1048576 65536 := hIff.mp hRcEq1
    rcases hpv with ⟨hlen, hdu1, hdu3, hdv1, hdv3, hpts⟩
    have hpv' : NurbsSsiPatchValid pm 1048576 65536 := ⟨hlen, hdu1, hdu3, hdv1, hdv3, hpts⟩
    have hSub := nurbs_subdivide_patch_exact_and_hull hpv' hSd1
    let loP := nurbsSsiSubdivideHalf pm sd false; let hiP := nurbsSsiSubdivideHalf pm sd true
    have hvLo : NurbsSsiPatchValid loP (8 * 1048576) (8 * 65536) := hSub.1
    have hvHi : NurbsSsiPatchValid hiP (8 * 1048576) (8 * 65536) := hSub.2.1
    have hRoM := ns_frame_patch hm hRo
    fsteps_straight
    refine ns_wp_load64_eq rfl hRoM.2.2.2.1 ?_; fsteps_straight
    refine ns_wp_load64_eq rfl hRoM.2.2.2.2.1 ?_; fsteps_straight
    unfold NurbsSsiPatchSlot at hm
    obtain ⟨lw0, lw1, hmL⟩ := ns_word64Slots_unpack2
      (fperm% hm : (NurbsSsiWord64Slots loPtr 2 ⋆ _) m)
    obtain ⟨hw0, hw1, hmH⟩ := ns_word64Slots_unpack2
      (fperm% hmL : (NurbsSsiWord64Slots hiPtr 2 ⋆ _) m)
    refine ns_wp_store64_val_eq (rfl : _ = loPtr) (rfl : _ = BitVec.ofNat 64 pm.degU)
      (fperm% hmH : (cell64 loPtr lw0 ⋆ _) m) fun m1 hm1 => ?_; fsteps_straight
    refine ns_wp_store64_val_eq (rfl : _ = loPtr + 8#64) (rfl : _ = BitVec.ofNat 64 pm.degV)
      (fperm% hm1 : (cell64 (loPtr + 8#64) lw1 ⋆ _) m1) fun m2 hm2 => ?_; fsteps_straight
    refine ns_wp_store64_val_eq (rfl : _ = hiPtr) (rfl : _ = BitVec.ofNat 64 pm.degU)
      (fperm% hm2 : (cell64 hiPtr hw0 ⋆ _) m2) fun m3 hm3 => ?_; fsteps_straight
    refine ns_wp_store64_val_eq (rfl : _ = hiPtr + 8#64) (rfl : _ = BitVec.ofNat 64 pm.degV)
      (fperm% hm3 : (cell64 (hiPtr + 8#64) hw1 ⋆ _) m3) fun m4 hm4 => ?_; fsteps_straight
    have hAct0 : ∀ i, i < 16 → nsSubdivActive pm.degU pm.degV sd 0 i = false := fun _ _ => by
      unfold nsSubdivActive; split <;> simp
    have hm4a := ns_slot16_to_false_range (pts := loP.ctrl) hAct0
      (fperm% hm4 : (NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (loPtr + 16#64) 16 ⋆ _) m4)
    have hm4b := ns_slot16_to_false_range (pts := hiP.ctrl) hAct0
      (fperm% hm4a : (NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (hiPtr + 16#64) 16 ⋆ _) m4)
    let nLines := if sd = 0 then pm.degV + 1 else pm.degU + 1
    let lineDeg := if sd = 0 then pm.degU else pm.degV
    apply wp_join_group (ts := [i64]) (P := fun (nlBv, ()) ml =>
      m4 = ml ∧ nlBv = BitVec.ofNat 64 nLines)
    · rintro _ ⟨nlBv, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
      apply wp_loop_inv_mu (ts := [i64])
        (Inv := fun (lineBv, ()) ml =>
          lineBv.toNat ≤ nLines ∧
          (cell64 loPtr (BitVec.ofNat 64 pm.degU) ⋆
           cell64 (loPtr + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
           NurbsSsiCtrlRangeAt (loPtr + 16#64) loP.ctrl
             (nsSubdivActive pm.degU pm.degV sd lineBv.toNat) 0 16 ⋆
           cell64 hiPtr (BitVec.ofNat 64 pm.degU) ⋆
           cell64 (hiPtr + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
           NurbsSsiCtrlRangeAt (hiPtr + 16#64) hiP.ctrl
             (nsSubdivActive pm.degU pm.degV sd lineBv.toNat) 0 16 ⋆
           NurbsSsiBox3Slot boxPtr ⋆ NurbsSsiBox3Slot (boxPtr + 64#64) ⋆ R) ml)
        (μ := fun (lineBv, ()) => nLines - lineBv.toNat)
      · intro J hJ; apply hJ; dsimp only [vals, Arg.val]; exact ⟨Nat.zero_le _, by fperm hm4b⟩
      rintro J_lp ⟨lineBv, ⟨⟩⟩ ml ⟨hLineLe, hMemL⟩ hIH_lp
      fguard => hLineLt hLineGe
      · have hLtN : lineBv.toNat < nLines := by
          rw [ns_bv64_ofNat_toNat (by dsimp [nLines]; split <;> omega)] at hLineLt; exact hLineLt
        have hFixLe : lineBv.toNat ≤ (if sd = 0 then pm.degV else pm.degU) := by
          dsimp [nLines] at hLtN; split at hLtN <;> simp_all <;> omega
        have hLineLt4 : lineBv.toNat < 4 := by dsimp [nLines] at hLtN; split at hLtN <;> omega
        have hInfo : (BitVec.ofNat 64 sd <<< (3 : Nat)) + lineBv =
            BitVec.ofNat 64 (sd * 8 + lineBv.toNat) := by
          have h0 := ns_bv64_shl3_add (d := sd) (l := lineBv.toNat) hSd1 hLineLt4
          have h1 : BitVec.ofNat 64 lineBv.toNat = lineBv := by simp
          rwa [h1] at h0
        have hMaskLo : (nsCtrlRangeMask (loPtr + 16#64) loP.ctrl
            (nsSubdivActive pm.degU pm.degV sd lineBv.toNat) (fun _ => true) 0 16 ⋆ _) ml :=
          ns_sep_weaken_l (fperm% hMemL : (NurbsSsiCtrlRangeAt (loPtr + 16#64) _ _ 0 16 ⋆ _) ml)
            fun mx hmx => ns_ctrlRange_to_mask _ _ _ 16 0 mx hmx
        have hCarveLo := ns_subdiv_carve_line loPtr loP.ctrl pm.degU pm.degV sd lineBv.toNat
          hdu3 hdv3 hSd1 hFixLe (lineDeg + 1) _ ml (Nat.le_refl _) hMaskLo
        have hMaskHi : (nsCtrlRangeMask (hiPtr + 16#64) hiP.ctrl
            (nsSubdivActive pm.degU pm.degV sd lineBv.toNat) (fun _ => true) 0 16 ⋆ _) ml :=
          ns_sep_weaken_l
            (fperm% hCarveLo : (NurbsSsiCtrlRangeAt (hiPtr + 16#64) _ _ 0 16 ⋆ _) ml)
            fun mx hmx => ns_ctrlRange_to_mask _ _ _ 16 0 mx hmx
        have hCarveHi := ns_subdiv_carve_line hiPtr hiP.ctrl pm.degU pm.degV sd lineBv.toNat
          hdu3 hdv3 hSd1 hFixLe (lineDeg + 1) _ ml (Nat.le_refl _) hMaskHi
        let R_line : Mem 64 → Prop :=
          nsCtrlRangeMask (loPtr + 16#64) loP.ctrl
            (nsSubdivActive pm.degU pm.degV sd lineBv.toNat)
            (fun i => !nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) 0 16 ⋆
          nsCtrlRangeMask (hiPtr + 16#64) hiP.ctrl
            (nsSubdivActive pm.degU pm.degV sd lineBv.toNat)
            (fun i => !nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) 0 16 ⋆
          cell64 loPtr (BitVec.ofNat 64 pm.degU) ⋆ cell64 (loPtr + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
          cell64 hiPtr (BitVec.ofNat 64 pm.degU) ⋆ cell64 (hiPtr + 8#64) (BitVec.ofNat 64 pm.degV) ⋆
          NurbsSsiBox3Slot boxPtr ⋆ NurbsSsiBox3Slot (boxPtr + 64#64) ⋆ R
        fsteps_straight; apply wp_call_of_spec; apply hSubdivLine
        refine ⟨pm, sd, lineBv.toNat, R_line, hpv', hSd1, hFixLe,
          (by dsimp only [vals, Arg.val]; exact hInfo),
          (by dsimp only [vals, Arg.val, R_line]; fperm hCarveHi),
          (fun mR hmR => ns_patchRo_to_active hdu3 hdv3
            (ns_frame_patch (fperm% hmR : (_ ⋆ R) mR) hRo)), ?_⟩
        intro ml' hPost
        dsimp only [vals, Arg.val, R_line] at hPost
        have hPutLo := ns_subdiv_put_line loPtr loP sd lineBv.toNat hSd1
          (by split at hFixLe <;> omega) (lineDeg + 1)
          (nsSubdivActive pm.degU pm.degV sd lineBv.toNat)
          (fun i => !nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) _ ml'
          (by dsimp [lineDeg]; split <;> omega)
          (fun t ht => by
            dsimp [lineDeg] at ht ⊢; unfold nsInLinePrefix
            have hsd2 : sd = 0 ∨ sd = 1 := by omega
            rcases hsd2 with rfl | rfl <;>
              (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at ht ⊢
               simp only [Bool.not_eq_false', decide_eq_true_eq]; omega))
          (by fperm hPost)
        have hPutHi := ns_subdiv_put_line hiPtr hiP sd lineBv.toNat hSd1
          (by split at hFixLe <;> omega) (lineDeg + 1)
          (nsSubdivActive pm.degU pm.degV sd lineBv.toNat)
          (fun i => !nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) _ ml'
          (by dsimp [lineDeg]; split <;> omega)
          (fun t ht => by
            dsimp [lineDeg] at ht ⊢; unfold nsInLinePrefix
            have hsd2 : sd = 0 ∨ sd = 1 := by omega
            rcases hsd2 with rfl | rfl <;>
              (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at ht ⊢
               simp only [Bool.not_eq_false', decide_eq_true_eq]; omega))
          (by fperm hPutLo)
        have hActEq (i : Nat) (hi : i < 16) :
            (nsSubdivActive pm.degU pm.degV sd lineBv.toNat i ||
              nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) =
            nsSubdivActive pm.degU pm.degV sd (lineBv.toNat + 1) i := by
          apply Bool.eq_iff_iff.mpr
          unfold nsSubdivActive nsInLinePrefix; dsimp [lineDeg]
          have hsd2 : sd = 0 ∨ sd = 1 := by omega
          rcases hsd2 with rfl | rfl <;>
            (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide] at hFixLe ⊢
             simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
        have hMaskEq (i : Nat) :
            ((!nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) ||
              nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i) = true := by
          cases nsInLinePrefix sd lineBv.toNat (lineDeg + 1) i <;> rfl
        have hLoBack : (NurbsSsiCtrlRangeAt (loPtr + 16#64) loP.ctrl
            (nsSubdivActive pm.degU pm.degV sd (lineBv.toNat + 1)) 0 16 ⋆ _) ml' :=
          ns_sep_weaken_l
            (fperm% hPutHi : (nsCtrlRangeMask (loPtr + 16#64) loP.ctrl _ _ 0 16 ⋆ _) ml')
            fun mx hmx => ns_ctrlRange_of_mask _ _ _ 16 0 mx
              (ns_ctrlRangeMask_ext _ _ 16 0 mx (fun i _ hi => ⟨hActEq i hi, hMaskEq i⟩) hmx)
        have hHiBack : (NurbsSsiCtrlRangeAt (hiPtr + 16#64) hiP.ctrl
            (nsSubdivActive pm.degU pm.degV sd (lineBv.toNat + 1)) 0 16 ⋆ _) ml' :=
          ns_sep_weaken_l
            (fperm% hLoBack : (nsCtrlRangeMask (hiPtr + 16#64) hiP.ctrl _ _ 0 16 ⋆ _) ml')
            fun mx hmx => ns_ctrlRange_of_mask _ _ _ 16 0 mx
              (ns_ctrlRangeMask_ext _ _ 16 0 mx (fun i _ hi => ⟨hActEq i hi, hMaskEq i⟩) hmx)
        fsteps_straight; apply hIH_lp
        · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; omega
        · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; exact ⟨by omega, by fperm hHiBack⟩
      · have hLineEq : lineBv.toNat = nLines := by
          rw [ns_bv64_ofNat_toNat (by dsimp [nLines]; split <;> omega)] at hLineGe; omega
        have hDoneEq (i : Nat) (hi : i < 16) :
            nsSubdivActive pm.degU pm.degV sd lineBv.toNat i =
              decide (i / 4 ≤ pm.degU ∧ i % 4 ≤ pm.degV) := by
          apply Bool.eq_iff_iff.mpr; rw [hLineEq]; unfold nsSubdivActive; dsimp [nLines]
          have hsd2 : sd = 0 ∨ sd = 1 := by omega
          rcases hsd2 with rfl | rfl <;>
            (simp only [↓reduceIte, show (1 : Nat) ≠ 0 by omega, decide_eq_true_eq]; omega)
        have hLoW := ns_pack_patchWritten (p := loPtr) (pm := loP)
          (by dsimp [loP, nurbsSsiSubdivideHalf]; omega)
          (by dsimp [loP, nurbsSsiSubdivideHalf]; omega) hDoneEq
          (fperm% hMemL : (cell64 loPtr _ ⋆ cell64 (loPtr + 8#64) _ ⋆
            NurbsSsiCtrlRangeAt (loPtr + 16#64) loP.ctrl _ 0 16 ⋆ _) ml)
        have hHiW := ns_pack_patchWritten (p := hiPtr) (pm := hiP)
          (by dsimp [hiP, nurbsSsiSubdivideHalf]; omega)
          (by dsimp [hiP, nurbsSsiSubdivideHalf]; omega) hDoneEq
          (fperm% hLoW : (cell64 hiPtr _ ⋆ cell64 (hiPtr + 8#64) _ ⋆
            NurbsSsiCtrlRangeAt (hiPtr + 16#64) hiP.ctrl _ 0 16 ⋆ _) ml)
        let R_b1 : Mem 64 → Prop :=
          NurbsSsiPatchWrittenAt loPtr loP ⋆ NurbsSsiPatchWrittenAt hiPtr hiP ⋆
          NurbsSsiBox3Slot (boxPtr + 64#64) ⋆ R
        fsteps_straight; apply wp_call_of_spec; apply hWriteAabb
        refine ⟨loP, 8 * 1048576, 8 * 65536, R_b1, hvLo, by omega, by omega,
          (by dsimp only [vals, Arg.val, R_b1]; fperm hHiW),
          (fun mR hmR => ns_patchWritten_to_activeRo hvLo.1 hvLo.2.2.1 hvLo.2.2.2.2.1
            (fperm% hmR : (NurbsSsiPatchWrittenAt loPtr loP ⋆ _) mR)), ?_⟩
        intro ml1 hAabb1; dsimp only [vals, Arg.val, R_b1] at hAabb1
        let R_b2 : Mem 64 → Prop :=
          NurbsSsiPatchWrittenAt loPtr loP ⋆ NurbsSsiPatchWrittenAt hiPtr hiP ⋆
          NurbsSsiBox3At boxPtr (nurbsSsiPatchAABB loP) ⋆ R
        fsteps_straight; apply wp_call_of_spec; apply hWriteAabb
        refine ⟨hiP, 8 * 1048576, 8 * 65536, R_b2, hvHi, by omega, by omega,
          (by dsimp only [vals, Arg.val, R_b2]
              try rw [show (1 : BitVec 64) * 64 = 64#64 by decide]
              fperm hAabb1),
          (fun mR hmR => ns_patchWritten_to_activeRo hvHi.1 hvHi.2.2.1 hvHi.2.2.2.2.1
            (fperm% hmR : (NurbsSsiPatchWrittenAt hiPtr hiP ⋆ _) mR)), ?_⟩
        intro ml2 hAabb2; dsimp only [vals, Arg.val, R_b2] at hAabb2
        try rw [show (1 : BitVec 64) * 64 = 64#64 by decide] at hAabb2
        fsteps_straight
        exact hQ 1#64 ml2 ⟨fun _ => ⟨hSd1, hpv'⟩, fun _ => rfl⟩ (Or.inr rfl)
          (fun _ => by fperm hAabb2) (fun h => absurd h (by decide))
    · intro J_nl hJ_nl
      have hsd2 : sd = 0 ∨ sd = 1 := by omega
      rcases hsd2 with rfl | rfl <;>
      · fguard; fsteps_straight; apply hJ_nl; refine ⟨rfl, ?_⟩
        dsimp only [nLines]; simp only [↓reduceIte, show (1 : Nat) ≠ 0 by decide]
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_add, show (1 : BitVec 64).toNat = 1 from rfl,
            ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
            Nat.mod_eq_of_lt (by omega)]

/-! ## 22. `brep_nurbs_revolve_quad` -/

private def nsRevActive (done idx : Nat) : Bool :=
  decide (idx / 4 ≤ 2 ∧ idx % 4 < done)

private theorem ns_rev_pt_inI64 {sc cx wx e0 e1 r z w : Int}
    (hsc : 1 ≤ sc ∧ sc ≤ 1024) (hcx : nurbsSsiInSym cx 16384)
    (hwx : nurbsSsiInSym wx 1024) (he0 : nurbsSsiInSym e0 1024) (he1 : nurbsSsiInSym e1 1024)
    (hr : 0 ≤ r ∧ r ≤ 16384) (hz : nurbsSsiInSym z 16384) (hw : 1 ≤ w ∧ w ≤ 1024) :
    let sw := sc * w
    let o := sw * cx + z * wx
    NurbsSsiInI64 sw ∧ NurbsSsiInI64 (2 * sw) ∧
    NurbsSsiInI64 (o + r * e0) ∧ NurbsSsiInI64 (o + r * (e0 + e1)) ∧
    NurbsSsiInI64 (2 * (o + r * e1)) := by
  have hsw : nurbsSsiInSym (sc * w) (1024 * 1024) :=
    ns_mul_sym_bound (by decide) (by unfold nurbsSsiInSym; omega) (by unfold nurbsSsiInSym; omega)
  have hscx : nurbsSsiInSym (sc * w * cx) (1024 * 1024 * 16384) :=
    ns_mul_sym_bound (by decide) hsw hcx
  have hzwx : nurbsSsiInSym (z * wx) (16384 * 1024) := ns_mul_sym_bound (by decide) hz hwx
  have hre0 : nurbsSsiInSym (r * e0) (16384 * 1024) :=
    ns_mul_sym_bound (by decide) (by unfold nurbsSsiInSym; omega) he0
  have hre1 : nurbsSsiInSym (r * e1) (16384 * 1024) :=
    ns_mul_sym_bound (by decide) (by unfold nurbsSsiInSym; omega) he1
  have hre01 : nurbsSsiInSym (r * (e0 + e1)) (16384 * 2048) :=
    ns_mul_sym_bound (by decide) (by unfold nurbsSsiInSym; omega)
      (by unfold nurbsSsiInSym at *; omega)
  unfold NurbsSsiInI64 nurbsSsiInSym at *
  refine ⟨by omega, by omega, by omega, by omega, by omega⟩

private def nsRevE0 (q : Nat) (u v : Int) : Int :=
  if q = 0 then u else if q = 1 then v else if q = 2 then -u else -v
private def nsRevE1 (q : Nat) (u v : Int) : Int :=
  if q = 0 then v else if q = 1 then -u else if q = 2 then -v else u

private theorem ns_revQuad_ctrlAt (frame : VkabSurfModel) (prof : List NurbsSsiCtrlPtModel)
    {degV q j row : Nat} (hj : j ≤ degV) (hdv : degV ≤ 3) (hrow : row ≤ 2) :
    let pt := nurbsSsiCtrlAt prof j; let sw := (frame.frameScale : Int) * pt.w
    let ox := sw * frame.cx + pt.wy * frame.wx; let oy := sw * frame.cy + pt.wy * frame.wy
    let oz := sw * frame.cz + pt.wy * frame.wz
    nurbsSsiCtrlAt (nurbsSsiRevolveQuad frame prof degV q).ctrl (row * 4 + j) =
      (if row = 0 then
         ⟨ox + pt.wx * nsRevE0 q frame.ux frame.vx, oy + pt.wx * nsRevE0 q frame.uy frame.vy,
          oz + pt.wx * nsRevE0 q frame.uz frame.vz, sw⟩
       else if row = 1 then
         ⟨ox + pt.wx * (nsRevE0 q frame.ux frame.vx + nsRevE1 q frame.ux frame.vx),
          oy + pt.wx * (nsRevE0 q frame.uy frame.vy + nsRevE1 q frame.uy frame.vy),
          oz + pt.wx * (nsRevE0 q frame.uz frame.vz + nsRevE1 q frame.uz frame.vz), sw⟩
       else
         ⟨2 * (ox + pt.wx * nsRevE1 q frame.ux frame.vx),
          2 * (oy + pt.wx * nsRevE1 q frame.uy frame.vy),
          2 * (oz + pt.wx * nsRevE1 q frame.uz frame.vz), 2 * sw⟩) := by
  have hidx : row * 4 + j < 16 := by omega
  have hdiv : (row * 4 + j) / 4 = row := by omega
  have hmod : (row * 4 + j) % 4 = j := by omega
  simp only [nurbsSsiRevolveQuad, nurbsSsiCtrlAt, nsRevE0, nsRevE1, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, hidx, ↓reduceDIte, Option.getD_some, hdiv, hmod, hrow, hj, and_self,
    ↓reduceIte]
  by_cases h0 : q = 0
  · subst h0; simp only [↓reduceIte]
  · by_cases h1 : q = 1
    · subst h1; simp only [show (1 : Nat) ≠ 0 by decide, ↓reduceIte]
    · by_cases h2 : q = 2
      · subst h2
        simp only [show (2 : Nat) ≠ 0 by decide, show (2 : Nat) ≠ 1 by decide, ↓reduceIte]
      · simp only [h0, h1, h2, ↓reduceIte]

private theorem ns_revQuad_degs (frame : VkabSurfModel) (prof : List NurbsSsiCtrlPtModel)
    (degV q : Nat) :
    (nurbsSsiRevolveQuad frame prof degV q).degU = 2 ∧
    (nurbsSsiRevolveQuad frame prof degV q).degV = degV := by
  unfold nurbsSsiRevolveQuad; simp

private theorem ns_surfRo_cw {p : BitVec 64} {s : VkabSurfModel} {m : Mem 64}
    (h : NurbsSsiSurfRoAt p s m) :
    loadVal m i64 (p + 16#64) = some (BitVec.ofInt 64 s.cx) ∧
    loadVal m i64 (p + 24#64) = some (BitVec.ofInt 64 s.cy) ∧
    loadVal m i64 (p + 32#64) = some (BitVec.ofInt 64 s.cz) ∧
    loadVal m i64 (p + 88#64) = some (BitVec.ofInt 64 s.wx) ∧
    loadVal m i64 (p + 96#64) = some (BitVec.ofInt 64 s.wy) ∧
    loadVal m i64 (p + 104#64) = some (BitVec.ofInt 64 s.wz) := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, lCx, lCy, lCz, _, _, _, _, _, _, lWx, lWy, lWz, _, _⟩
  exact ⟨lCx, lCy, lCz, lWx, lWy, lWz⟩

/-- 22. `brep_nurbs_revolve_quad`: exact single-quadrant stereographic revolved NURBS patch. -/
public theorem nurbsSsi_revolve_quad_wp (Γ : Env) :
    ∀ xs m Q X, nurbsSsiRevolveQuadSpec xs m Q X →
      Func.wp Γ brep_nurbs_revolve_quad.body xs m Q X := by
  dsimp only [brep_nurbs_revolve_quad, nurbsSsiRevolveQuadSpec]
  rintro ⟨fPtr, profPtr, dvBv, qBv, outPtr, ⟨⟩⟩ m Q X
    ⟨frame, prof, degV, q, R, hFv, hPv, hq4, rfl, rfl, hm, hRo, hQ⟩
  dsimp only at hm hRo hQ
  rcases hFv with ⟨hsc1, hscHi, hcxB, hcyB, hczB, huxB, huyB, huzB, hvxB, hvyB, hvzB,
    hwxB, hwyB, hwzB, _⟩
  rcases hPv with ⟨hdv1, hdv3, hplen, hprofB⟩
  have hSurfM := ns_frame_surf hm (fun mR h => (hRo mR h).1)
  rcases hSurfM with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, lSc, _, _, _, lUx, lUy, lUz, lVx, lVy, lVz, _, _, _, _, _⟩
  let e0x := nsRevE0 q frame.ux frame.vx; let e0y := nsRevE0 q frame.uy frame.vy
  let e0z := nsRevE0 q frame.uz frame.vz; let e1x := nsRevE1 q frame.ux frame.vx
  let e1y := nsRevE1 q frame.uy frame.vy; let e1z := nsRevE1 q frame.uz frame.vz
  have hqC : q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 := by omega
  have hESym (a b : Int) (ha : nurbsSsiInSym a 1024) (hb : nurbsSsiInSym b 1024) :
      nurbsSsiInSym (nsRevE0 q a b) 1024 ∧ nurbsSsiInSym (nsRevE1 q a b) 1024 := by
    unfold nsRevE0 nsRevE1
    rcases hqC with rfl | rfl | rfl | rfl <;> (unfold nurbsSsiInSym at *; omega)
  have ⟨he0xB, he1xB⟩ := hESym frame.ux frame.vx huxB hvxB
  have ⟨he0yB, he1yB⟩ := hESym frame.uy frame.vy huyB hvyB
  have ⟨he0zB, he1zB⟩ := hESym frame.uz frame.vz huzB hvzB
  let qPatch := nurbsSsiRevolveQuad frame prof degV q
  unfold Func.wp brep_nurbs_revolve_quad_body
  fsteps_straight
  apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 e0x)
  · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
    apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 e0y)
    · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
      apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 e0z)
      · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
        apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml => m = ml ∧ v = BitVec.ofInt 64 e1x)
        · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
          apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
            m = ml ∧ v = BitVec.ofInt 64 e1y)
          · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
            apply wp_join_group (ts := [i64]) (P := fun (v, ()) ml =>
              m = ml ∧ v = BitVec.ofInt 64 e1z)
            · rintro _ ⟨v, ⟨⟩⟩ _ ⟨rfl, rfl⟩; fsteps_straight
              refine ns_wp_load64_eq rfl lSc ?_; fsteps_straight
              rw [(ns_bv64_ofInt_ofNat frame.frameScale).symm]
              unfold NurbsSsiPatchSlot at hm
              obtain ⟨ow0, ow1, hm0⟩ := ns_word64Slots_unpack2
                (fperm% hm : (NurbsSsiWord64Slots outPtr 2 ⋆ _) m)
              refine ns_wp_store64_val_eq (rfl : _ = outPtr) (rfl : _ = BitVec.ofNat 64 2)
                (fperm% hm0 : (cell64 outPtr ow0 ⋆ _) m) fun m1 hm1 => ?_; fsteps_straight
              refine ns_wp_store64_val_eq (rfl : _ = outPtr + 8#64)
                (rfl : _ = BitVec.ofNat 64 degV)
                (fperm% hm1 : (cell64 (outPtr + 8#64) ow1 ⋆ _) m1) fun m2 hm2 => ?_; fsteps_straight
              have hm2r : (cell64 outPtr (BitVec.ofNat 64 2) ⋆
                  cell64 (outPtr + 8#64) (BitVec.ofNat 64 degV) ⋆
                  NurbsSsiCtrlRangeAt (outPtr + 16#64) qPatch.ctrl
                    (nsRevActive 0) 0 16 ⋆ R) m2 := by
                have hA := ns_slot16_to_false_range (pts := qPatch.ctrl) (active := nsRevActive 0)
                  (fun _ _ => by unfold nsRevActive; simp)
                  (fperm% hm2 :
                    (NurbsSsiSlotArray 32 NurbsSsiCtrlPtSlot (outPtr + 16#64) 16 ⋆ _) m2)
                fperm hA
              have hCW := fun mR h => ns_surfRo_cw (hRo mR h).1
              apply wp_loop_inv_mu (ts := [i64])
                (Inv := fun (jBv, ()) ml =>
                  jBv.toNat ≤ degV + 1 ∧
                  (cell64 outPtr (BitVec.ofNat 64 2) ⋆
                   cell64 (outPtr + 8#64) (BitVec.ofNat 64 degV) ⋆
                   NurbsSsiCtrlRangeAt (outPtr + 16#64) qPatch.ctrl
                     (nsRevActive jBv.toNat) 0 16 ⋆ R) ml)
                (μ := fun (jBv, ()) => degV + 1 - jBv.toNat)
              · intro J hJ; apply hJ; dsimp only [vals, Arg.val]; exact ⟨Nat.zero_le _, hm2r⟩
              rintro J_lp ⟨jBv, ⟨⟩⟩ ml ⟨hjLe, hMemL⟩ hIH_lp
              fguard => hjLeDv hjGtDv
              · have hjDv : jBv.toNat ≤ degV := by
                  rw [ns_bv64_ofNat_toNat (by omega)] at hjLeDv; exact hjLeDv
                let j := jBv.toNat; let pt := nurbsSsiCtrlAt prof j
                have hPtB := hprofB j hjDv
                have hProfA := ns_prof_addr profPtr jBv (by omega) rfl
                have hLP : ∀ mR, R mR →
                    NurbsSsiCtrlPtRoAt (profPtr + BitVec.ofNat 64 (32 * j)) pt mR :=
                  fun mR h => (hRo mR h).2.2 j hjDv
                fsteps_straight
                refine ns_ld_wx (fperm% hMemL : (_ ⋆ R) ml) hLP hProfA ?_; fsteps_straight
                refine ns_ld_wy (fperm% hMemL : (_ ⋆ R) ml) hLP (congrArg (· + 8#64) hProfA) ?_
                fsteps_straight
                refine ns_ld_w (fperm% hMemL : (_ ⋆ R) ml) hLP (congrArg (· + 24#64) hProfA) ?_
                fsteps_straight
                refine ns_wp_load64_ro_frame (fperm% hMemL : (_ ⋆ R) ml)
                  (fun mR h => (hCW mR h).1) rfl ?_; fsteps_straight
                refine ns_wp_load64_ro_frame (fperm% hMemL : (_ ⋆ R) ml)
                  (fun mR h => (hCW mR h).2.2.2.1) rfl ?_; fsteps_straight
                refine ns_wp_load64_ro_frame (fperm% hMemL : (_ ⋆ R) ml)
                  (fun mR h => (hCW mR h).2.1) rfl ?_; fsteps_straight
                refine ns_wp_load64_ro_frame (fperm% hMemL : (_ ⋆ R) ml)
                  (fun mR h => (hCW mR h).2.2.2.2.1) rfl ?_; fsteps_straight
                refine ns_wp_load64_ro_frame (fperm% hMemL : (_ ⋆ R) ml)
                  (fun mR h => (hCW mR h).2.2.1) rfl ?_; fsteps_straight
                refine ns_wp_load64_ro_frame (fperm% hMemL : (_ ⋆ R) ml)
                  (fun mR h => (hCW mR h).2.2.2.2.2) rfl ?_; fsteps_straight
                have hMask0 : (nsCtrlRangeMask (outPtr + 16#64) qPatch.ctrl
                    (nsRevActive j) (fun _ => true) 0 16 ⋆ _) ml :=
                  ns_sep_weaken_l
                    (fperm% hMemL : (NurbsSsiCtrlRangeAt (outPtr + 16#64) _ _ 0 16 ⋆ _) ml)
                    fun mx hmx => ns_ctrlRange_to_mask _ _ _ 16 0 mx hmx
                have hC0 := ns_ctrlRangeMask_carve (outPtr + 16#64) qPatch.ctrl (nsRevActive j)
                  (fun _ => true) j 16 0 _ ml (Nat.zero_le _) (by omega) rfl
                  (by unfold nsRevActive; simp; omega) hMask0
                have hC1 := ns_ctrlRangeMask_carve (outPtr + 16#64) qPatch.ctrl (nsRevActive j) _
                  (4 + j) 16 0 _ ml (Nat.zero_le _) (by omega)
                  (by rw [ite_eq_right (by omega)]) (by unfold nsRevActive; simp; omega)
                  (fperm% hC0 : (nsCtrlRangeMask (outPtr + 16#64) _ _ _ 0 16 ⋆ _) ml)
                have hC2 := ns_ctrlRangeMask_carve (outPtr + 16#64) qPatch.ctrl (nsRevActive j) _
                  (8 + j) 16 0 _ ml (Nat.zero_le _) (by omega)
                  (by rw [ite_eq_right (by omega), ite_eq_right (by omega)])
                  (by unfold nsRevActive; simp; omega)
                  (fperm% hC1 : (nsCtrlRangeMask (outPtr + 16#64) _ _ _ 0 16 ⋆ _) ml)
                have hIdxC (c : Nat) (hc : c + j < 16) :
                    BitVec.ofNat 64 c + jBv = BitVec.ofNat 64 (c + j) := by
                  apply BitVec.eq_of_toNat_eq
                  rw [BitVec.toNat_add, ns_bv64_ofNat_toNat (by omega),
                      ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]
                have hA0 := ns_patch_ctrl_addr16 outPtr jBv (n := j) (by omega) (by simp [j])
                have hA1 := ns_patch_ctrl_addr16 outPtr ((4 : BitVec 64) + jBv) (n := 4 + j)
                  (by omega) (hIdxC 4 (by omega))
                have hA2 := ns_patch_ctrl_addr16 outPtr ((8 : BitVec 64) + jBv) (n := 8 + j)
                  (by omega) (hIdxC 8 (by omega))
                have hScB : (1 : Int) ≤ (frame.frameScale : Int) ∧
                    (frame.frameScale : Int) ≤ 1024 := ⟨by omega, by omega⟩
                have hIx := ns_rev_pt_inI64 hScB hcxB hwxB he0xB he1xB
                  ⟨hPtB.1, hPtB.2.1⟩ hPtB.2.2.1 ⟨hPtB.2.2.2.1, hPtB.2.2.2.2⟩
                have hIy := ns_rev_pt_inI64 hScB hcyB hwyB he0yB he1yB
                  ⟨hPtB.1, hPtB.2.1⟩ hPtB.2.2.1 ⟨hPtB.2.2.2.1, hPtB.2.2.2.2⟩
                have hIz := ns_rev_pt_inI64 hScB hczB hwzB he0zB he1zB
                  ⟨hPtB.1, hPtB.2.1⟩ hPtB.2.2.1 ⟨hPtB.2.2.2.1, hPtB.2.2.2.2⟩
                have hQ0Eq := ns_revQuad_ctrlAt frame prof (q := q) (row := 0) hjDv hdv3 (by omega)
                simp only [Nat.zero_mul, Nat.zero_add, ↓reduceIte] at hQ0Eq
                have hQ1Eq := ns_revQuad_ctrlAt frame prof (q := q) (row := 1) hjDv hdv3 (by omega)
                simp only [Nat.one_mul, show (1 : Nat) ≠ 0 by omega, ↓reduceIte] at hQ1Eq
                have hQ2Eq := ns_revQuad_ctrlAt frame prof (q := q) (row := 2) hjDv hdv3 (by omega)
                simp only [show 2 * 4 = 8 from rfl, show (2 : Nat) ≠ 0 by omega,
                  show (2 : Nat) ≠ 1 by omega, ↓reduceIte] at hQ2Eq
                ns_store4_plain hC2 (outPtr + 16#64 + BitVec.ofNat 64 (32 * j)) hA0
                  (ns_bv64_rev_pt0 _ _ _ _ _ _ _) (ns_bv64_rev_pt0 _ _ _ _ _ _ _)
                  (ns_bv64_rev_pt0 _ _ _ _ _ _ _) (ns_bv64_ofInt_mul _ _)
                  ⟨hIx.2.2.1, hIy.2.2.1, hIz.2.2.1, hIx.1⟩ hQ0Eq => ml4 hP4; fsteps_straight
                ns_store4_plain hP4 (outPtr + 16#64 + BitVec.ofNat 64 (32 * (4 + j))) hA1
                  (ns_bv64_rev_pt1 _ _ _ _ _ _ _ _) (ns_bv64_rev_pt1 _ _ _ _ _ _ _ _)
                  (ns_bv64_rev_pt1 _ _ _ _ _ _ _ _) (ns_bv64_ofInt_mul _ _)
                  ⟨hIx.2.2.2.1, hIy.2.2.2.1, hIz.2.2.2.1, hIx.1⟩ hQ1Eq => ml8 hP8; fsteps_straight
                ns_store4_plain hP8 (outPtr + 16#64 + BitVec.ofNat 64 (32 * (8 + j))) hA2
                  (ns_bv64_rev_pt2 _ _ _ _ _ _ _) (ns_bv64_rev_pt2 _ _ _ _ _ _ _)
                  (ns_bv64_rev_pt2 _ _ _ _ _ _ _) (ns_bv64_rev_w2 _ _)
                  ⟨hIx.2.2.2.2, hIy.2.2.2.2, hIz.2.2.2.2, hIx.2.1⟩ hQ2Eq => ml12 hP12
                have hPut0 := ns_ctrlRangeMask_put (outPtr + 16#64) qPatch.ctrl _ _ (8 + j)
                  16 0 _ ml12 (Nat.zero_le _) (by omega) (by simp)
                  (fperm% hP12 : (NurbsSsiCtrlPtAt (outPtr + 16#64 + BitVec.ofNat 64 (32 * (8 + j)))
                    _ ⋆ nsCtrlRangeMask (outPtr + 16#64) _ _ _ 0 16 ⋆ _) ml12)
                have hPut1 := ns_ctrlRangeMask_put (outPtr + 16#64) qPatch.ctrl _ _ (4 + j)
                  16 0 _ ml12 (Nat.zero_le _) (by omega) (by rw [ite_eq_right (by omega)]; simp)
                  (fperm% hPut0 :
                    (NurbsSsiCtrlPtAt (outPtr + 16#64 + BitVec.ofNat 64 (32 * (4 + j))) _ ⋆
                     nsCtrlRangeMask (outPtr + 16#64) _ _ _ 0 16 ⋆ _) ml12)
                have hPut2 := ns_ctrlRangeMask_put (outPtr + 16#64) qPatch.ctrl _ _ j
                  16 0 _ ml12 (Nat.zero_le _) (by omega)
                  (by rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp)
                  (fperm% hPut1 : (NurbsSsiCtrlPtAt (outPtr + 16#64 + BitVec.ofNat 64 (32 * j))
                    _ ⋆ nsCtrlRangeMask (outPtr + 16#64) _ _ _ 0 16 ⋆ _) ml12)
                have hBack : (NurbsSsiCtrlRangeAt (outPtr + 16#64) qPatch.ctrl
                    (nsRevActive (j + 1)) 0 16 ⋆ _) ml12 :=
                  ns_sep_weaken_l
                    (fperm% hPut2 : (nsCtrlRangeMask (outPtr + 16#64) _ _ _ 0 16 ⋆ _) ml12)
                    fun mx hmx => ns_ctrlRange_of_mask _ _ _ 16 0 mx
                      (ns_ctrlRangeMask_ext _ _ 16 0 mx (fun i _ hi => by
                        constructor
                        · unfold nsRevActive; apply Bool.eq_iff_iff.mpr
                          by_cases h0 : i = j
                          · subst h0; simp; omega
                          by_cases h1 : i = 4 + j
                          · subst h1; simp; omega
                          by_cases h2 : i = 8 + j
                          · subst h2; simp; omega
                          simp only [h0, h1, h2, ↓reduceIte, decide_eq_true_eq]; omega
                        · by_cases h0 : i = j; · simp [h0]
                          by_cases h1 : i = 4 + j; · simp [h1]
                          by_cases h2 : i = 8 + j <;> simp [h0, h1, h2]) hmx)
                fsteps_straight; apply hIH_lp
                · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; omega
                · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; exact ⟨by omega, by fperm hBack⟩
              · have hjEq : jBv.toNat = degV + 1 := by
                  rw [ns_bv64_ofNat_toNat (by omega)] at hjGtDv; omega
                have ⟨hQdu, hQdv⟩ := ns_revQuad_degs frame prof degV q
                fsteps_straight; apply hQ ml
                exact ns_pack_patchWritten (p := outPtr) (pm := qPatch)
                  (active := nsRevActive jBv.toNat)
                  (by dsimp only [qPatch]; rw [hQdu]; omega)
                  (by dsimp only [qPatch]; rw [hQdv]; omega)
                  (fun i _ => by
                    rw [hjEq]; unfold nsRevActive; dsimp only [qPatch]; rw [hQdu, hQdv]
                    apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega)
                  (by fperm hMemL)
            · intro J_e hJ_e; rcases hqC with rfl | rfl | rfl | rfl
              · fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVz ?_; fsteps_straight
                exact hJ_e _ _ ⟨rfl, rfl⟩
              · fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUz ?_; fsteps_straight
                exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
              · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVz ?_
                fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
              · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUz ?_
                fsteps_straight; exact hJ_e _ _ ⟨rfl, rfl⟩
          · intro J_e hJ_e; rcases hqC with rfl | rfl | rfl | rfl
            · fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVy ?_; fsteps_straight
              exact hJ_e _ _ ⟨rfl, rfl⟩
            · fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUy ?_; fsteps_straight
              exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
            · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVy ?_
              fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
            · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUy ?_
              fsteps_straight; exact hJ_e _ _ ⟨rfl, rfl⟩
        · intro J_e hJ_e; rcases hqC with rfl | rfl | rfl | rfl
          · fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVx ?_; fsteps_straight
            exact hJ_e _ _ ⟨rfl, rfl⟩
          · fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUx ?_; fsteps_straight
            exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
          · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVx ?_
            fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
          · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUx ?_
            fsteps_straight; exact hJ_e _ _ ⟨rfl, rfl⟩
      · intro J_e hJ_e; rcases hqC with rfl | rfl | rfl | rfl
        · fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUz ?_; fsteps_straight
          exact hJ_e _ _ ⟨rfl, rfl⟩
        · fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVz ?_; fsteps_straight
          exact hJ_e _ _ ⟨rfl, rfl⟩
        · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUz ?_
          fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
        · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVz ?_
          fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
    · intro J_e hJ_e; rcases hqC with rfl | rfl | rfl | rfl
      · fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUy ?_; fsteps_straight
        exact hJ_e _ _ ⟨rfl, rfl⟩
      · fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVy ?_; fsteps_straight
        exact hJ_e _ _ ⟨rfl, rfl⟩
      · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUy ?_
        fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
      · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVy ?_
        fsteps_straight; exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
  · intro J_e hJ_e; rcases hqC with rfl | rfl | rfl | rfl
    · fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUx ?_; fsteps_straight
      exact hJ_e _ _ ⟨rfl, rfl⟩
    · fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVx ?_; fsteps_straight
      exact hJ_e _ _ ⟨rfl, rfl⟩
    · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lUx ?_; fsteps_straight
      exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩
    · fguard; fguard; fguard; fsteps_straight; refine ns_wp_load64_eq rfl lVx ?_; fsteps_straight
      exact hJ_e _ _ ⟨rfl, ns_bv64_0_sub _⟩

/-! ## 23. `brep_nurbs_revolve_curve_patch` [EXPORT 4] -/

private def nsQuadPrefix (frame : VkabSurfModel) (prof : List NurbsSsiCtrlPtModel)
    (degV : Nat) (outPtr : BitVec 64) : Nat → Mem 64 → Prop
  | 0 => emp
  | k + 1 =>
    NurbsSsiPatchWrittenAt (outPtr + BitVec.ofNat 64 (528 * k))
      (nurbsSsiRevolveQuad frame prof degV k) ⋆
    nsQuadPrefix frame prof degV outPtr k

private theorem ns_quad_ptr_eq (outPtr qBv : BitVec 64) {q : Nat} (hq : q < 4)
    (heq : qBv.toNat = q) :
    outPtr + qBv * (528 : BitVec 64) = outPtr + BitVec.ofNat 64 (528 * q) :=
  congrArg (outPtr + ·) (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_mul, heq, show (528 : BitVec 64).toNat = 528 from rfl,
        ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega))

private theorem ns_slotArray528_step (outPtr : BitVec 64) {q : Nat} (hq : q < 4) :
    outPtr + BitVec.ofNat 64 (528 * q) + BitVec.ofNat 64 528 =
      outPtr + BitVec.ofNat 64 (528 * (q + 1)) := by
  rw [BitVec.add_assoc]
  exact congrArg (outPtr + ·) (BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_add, ns_bv64_ofNat_toNat (by omega), ns_bv64_ofNat_toNat (by omega),
        ns_bv64_ofNat_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega))

/-- 23. **[EXPORT 4]** `brep_nurbs_revolve_curve_patch`: exact 4-quadrant `(1, 1, 2)`
revolved rational NURBS surface. -/
public theorem nurbsSsi_revolve_curve_patch_wp (Γ : Env)
    (hCheckFrame : Γ.Has "brep_nurbs_check_frame" nurbsSsiCheckFrameSpec)
    (hRevolveQuad : Γ.Has "brep_nurbs_revolve_quad" nurbsSsiRevolveQuadSpec) :
    ∀ xs m Q X, nurbsSsiRevolveCurvePatchSpec xs m Q X →
      Func.wp Γ brep_nurbs_revolve_curve_patch.body xs m Q X := by
  dsimp only [brep_nurbs_revolve_curve_patch, nurbsSsiRevolveCurvePatchSpec]
  rintro ⟨fPtr, profPtr, dvBv, outPtr, ⟨⟩⟩ m Q X (⟨hNull, hQ0⟩ | hValid)
  · dsimp only at hNull hQ0
    unfold Func.wp brep_nurbs_revolve_curve_patch_body
    fguard => hP0 hPNe; · fsteps_straight; exact hQ0
    fguard => hO0 hONe; · fsteps_straight; exact hQ0
    fguard => hDvLt1 _; · fsteps_straight; exact hQ0
    fguard => hDvGt3 _; · fsteps_straight; exact hQ0
    have hF0 : fPtr = 0#64 := by
      rcases hNull with h | h | h
      · exact h
      · exact absurd h hPNe
      · exact absurd h hONe
    fsteps_straight; apply wp_call_of_spec; apply hCheckFrame
    left; refine ⟨hF0, ?_⟩; fguard; fsteps_straight; exact hQ0
  · rcases hValid with ⟨frame, prof, degV, R, hFNe, hPNe, hONe, hDvLt, rfl, hm, hRo, hQ⟩
    dsimp only at hFNe hPNe hONe hm hRo hQ
    have hFail (hN : ¬ (NurbsSsiFrameValid frame 1024 16384 ∧ NurbsSsiProfileValid prof degV)) :
        Q (0#64, ()) m :=
      hQ 0#64 m (ns_fail0_iff hN) (Or.inl rfl) (fun h => absurd h (by decide)) (fun _ => hm)
    unfold Func.wp brep_nurbs_revolve_curve_patch_body
    fguard; fguard
    fguard => hDvLt1 hDvGe1
    · rw [ns_bv64_ofNat_toNat hDvLt] at hDvLt1; fsteps_straight
      exact hFail fun h => by have := h.2.1; omega
    fguard => hDvGt3 hDvLe3
    · rw [ns_bv64_ofNat_toNat hDvLt] at hDvGt3; fsteps_straight
      exact hFail fun h => by have := h.2.2.1; omega
    have hdv1 : 1 ≤ degV := by rw [ns_bv64_ofNat_toNat hDvLt] at hDvGe1; exact hDvGe1
    have hdv3 : degV ≤ 3 := by rw [ns_bv64_ofNat_toNat hDvLt] at hDvLe3; exact hDvLe3
    fsteps_straight; apply wp_call_of_spec; apply hCheckFrame
    right
    refine ⟨frame, 1024, 16384, hFNe, by omega, by omega, rfl, rfl,
      ns_frame_surf hm (fun mR h => (hRo mR h).1), ?_⟩
    intro rc hIff hRc01
    fguard => hRcNe1 hRcEq1
    · fsteps_straight; exact hFail fun h => hRcNe1 (hIff.mpr h.1)
    have hFrameOk : NurbsSsiFrameValid frame 1024 16384 := hIff.mp hRcEq1
    have hProfM := ns_frame_profile hm (fun mR h => (hRo mR h).2 ⟨hdv1, hdv3⟩)
    fsteps_straight
    apply wp_loop_inv_mu (ts := [i64])
      (Inv := fun (jBv, ()) ml =>
        m = ml ∧ jBv.toNat ≤ degV + 1 ∧
        ∀ k, k < jBv.toNat →
          let pt := nurbsSsiCtrlAt prof k
          0 ≤ pt.wx ∧ pt.wx ≤ 16384 ∧ nurbsSsiInSym pt.wy 16384 ∧ 1 ≤ pt.w ∧ pt.w ≤ 1024)
      (μ := fun (jBv, ()) => degV + 1 - jBv.toNat)
    · intro J hJ; apply hJ; dsimp only [vals, Arg.val]
      exact ⟨rfl, Nat.zero_le _, fun k hk => by
        rw [show (0 : BitVec 64).toNat = 0 from rfl] at hk; omega⟩
    rintro J_chk ⟨jBv, ⟨⟩⟩ ml ⟨rfl, hjLe, hPrev⟩ hIH_chk
    fguard => hjLeDv hjGtDv
    · have hjDv : jBv.toNat ≤ degV := by
        rw [ns_bv64_ofNat_toNat (by omega)] at hjLeDv; exact hjLeDv
      let j := jBv.toNat; let pt := nurbsSsiCtrlAt prof j
      have hPtRo := hProfM.2 j hjDv
      have hProfA := ns_prof_addr profPtr jBv (by omega) rfl
      fsteps_straight
      refine ns_wp_load64_eq hProfA hPtRo.2.2.2.2.1 ?_; fsteps_straight
      refine ns_wp_load64_eq (congrArg (· + 8#64) hProfA) hPtRo.2.2.2.2.2.1 ?_; fsteps_straight
      refine ns_wp_load64_eq (congrArg (· + 24#64) hProfA) hPtRo.2.2.2.2.2.2.2 ?_
      have hI0 : NurbsSsiInI64 0 := by unfold NurbsSsiInI64; omega
      have hI1 : NurbsSsiInI64 1 := by unfold NurbsSsiInI64; omega
      have hI1024 : NurbsSsiInI64 1024 := by unfold NurbsSsiInI64; omega
      have hI16384 : NurbsSsiInI64 16384 := by unfold NurbsSsiInI64; omega
      fguard => hRLt0 hRGe0
      · have hLt := ns_slt_true hPtRo.1 hI0 hRLt0
        fsteps_straight; exact hFail fun h => by have := (h.2.2.2.2 j hjDv).1; omega
      fguard => hRGt hRLe
      · have hGt := ns_slt_true hI16384 hPtRo.1 hRGt
        fsteps_straight; exact hFail fun h => by have := (h.2.2.2.2 j hjDv).2.1; omega
      fguard => hZFail hZOk
      · simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega : 16384 < 2 ^ 64)] at hZFail
        fsteps_straight
        exact hFail fun h => by
          have := (ns_bv64_shift_le_iff hPtRo.2.1 (B := 16384) (by omega)).mpr
            (h.2.2.2.2 j hjDv).2.2.1; omega
      fguard => hWLt1 hWGe1
      · have hLt := ns_slt_true hPtRo.2.2.2.1 hI1 hWLt1
        fsteps_straight; exact hFail fun h => by have := (h.2.2.2.2 j hjDv).2.2.2.1; omega
      fguard => hWGt hWLe
      · have hGt := ns_slt_true hI1024 hPtRo.2.2.2.1 hWGt
        fsteps_straight; exact hFail fun h => by have := (h.2.2.2.2 j hjDv).2.2.2.2; omega
      have hR0 : 0 ≤ pt.wx := ns_slt_false hPtRo.1 hI0 hRGe0
      have hR1 : pt.wx ≤ 16384 := ns_slt_false hI16384 hPtRo.1 hRLe
      simp only [BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega : 16384 < 2 ^ 64)] at hZOk
      have hZSym : nurbsSsiInSym pt.wy 16384 :=
        (ns_bv64_shift_le_iff hPtRo.2.1 (B := 16384) (by omega)).mp (by omega)
      have hW0 : 1 ≤ pt.w := ns_slt_false hPtRo.2.2.2.1 hI1 hWGe1
      have hW1 : pt.w ≤ 1024 := ns_slt_false hI1024 hPtRo.2.2.2.1 hWLe
      fsteps_straight; apply hIH_chk
      · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; omega
      · dsimp only; rw [ns_bv64_add1_toNat (by omega)]
        refine ⟨rfl, by omega, fun k hk => ?_⟩
        by_cases hkeq : k = j
        · subst hkeq; exact ⟨hR0, hR1, hZSym, hW0, hW1⟩
        · exact hPrev k (by omega)
    · have hjEq : jBv.toNat = degV + 1 := by
        rw [ns_bv64_ofNat_toNat (by omega)] at hjGtDv; omega
      have hProfOk : NurbsSsiProfileValid prof degV :=
        ⟨hdv1, hdv3, hProfM.1, fun k hk => hPrev k (by omega)⟩
      have hmUnp : (nsQuadPrefix frame prof degV outPtr 0 ⋆
          NurbsSsiSlotArray 528 NurbsSsiPatchSlot (outPtr + BitVec.ofNat 64 (528 * 0)) 4 ⋆
          R) m := by
        simp only [nsQuadPrefix, Nat.mul_zero, BitVec.add_zero]
        fperm hm
      fsteps_straight
      apply wp_loop_inv_mu (ts := [i64])
        (Inv := fun (qBv, ()) ml =>
          qBv.toNat ≤ 4 ∧
          (nsQuadPrefix frame prof degV outPtr qBv.toNat ⋆
           NurbsSsiSlotArray 528 NurbsSsiPatchSlot
             (outPtr + BitVec.ofNat 64 (528 * qBv.toNat)) (4 - qBv.toNat) ⋆ R) ml)
        (μ := fun (qBv, ()) => 4 - qBv.toNat)
      · intro J hJ; apply hJ; dsimp only [vals, Arg.val]; exact ⟨Nat.zero_le _, hmUnp⟩
      rintro J_q ⟨qBv, ⟨⟩⟩ ml ⟨hqLe, hMemQ⟩ hIH_q
      fguard => hqLt4 hqGe4
      · let q := qBv.toNat
        have hSub : 4 - q = (4 - (q + 1)) + 1 := by omega
        have hPtr := ns_quad_ptr_eq outPtr qBv hqLt4 rfl
        have hStep := ns_slotArray528_step outPtr hqLt4
        have hSplit : (NurbsSsiPatchSlot (outPtr + BitVec.ofNat 64 (528 * q)) ⋆
            NurbsSsiSlotArray 528 NurbsSsiPatchSlot
              (outPtr + BitVec.ofNat 64 (528 * (q + 1))) (4 - (q + 1)) ⋆
            nsQuadPrefix frame prof degV outPtr q ⋆ R) ml := by
          have h1 : (NurbsSsiSlotArray 528 NurbsSsiPatchSlot
              (outPtr + BitVec.ofNat 64 (528 * q)) ((4 - (q + 1)) + 1) ⋆
              nsQuadPrefix frame prof degV outPtr q ⋆ R) ml := by
            rw [← hSub]; fperm hMemQ
          unfold NurbsSsiSlotArray at h1; rw [hStep] at h1; fperm h1
        let R_q : Mem 64 → Prop :=
          NurbsSsiSlotArray 528 NurbsSsiPatchSlot
            (outPtr + BitVec.ofNat 64 (528 * (q + 1))) (4 - (q + 1)) ⋆
          nsQuadPrefix frame prof degV outPtr q ⋆ R
        fsteps_straight; apply wp_call_of_spec; apply hRevolveQuad
        refine ⟨frame, prof, degV, q, R_q, hFrameOk, hProfOk, hqLt4, rfl,
          (by dsimp only [vals, Arg.val]; simp [q]),
          (by dsimp only [vals, Arg.val, R_q]; rw [hPtr]; fperm hSplit),
          (fun mR hmR => ⟨ns_frame_surf (fperm% hmR : (_ ⋆ R) mR) (fun mx h => (hRo mx h).1),
            ns_frame_profile (fperm% hmR : (_ ⋆ R) mR)
              (fun mx h => (hRo mx h).2 ⟨hdv1, hdv3⟩)⟩), ?_⟩
        intro ml' hPost
        dsimp only [vals, Arg.val, R_q] at hPost; rw [hPtr] at hPost
        fsteps_straight; apply hIH_q
        · dsimp only; rw [ns_bv64_add1_toNat (by omega)]; omega
        · dsimp only; rw [ns_bv64_add1_toNat (by omega)]
          refine ⟨by omega, ?_⟩
          change (nsQuadPrefix frame prof degV outPtr (q + 1) ⋆
            NurbsSsiSlotArray 528 NurbsSsiPatchSlot
              (outPtr + BitVec.ofNat 64 (528 * (q + 1))) (4 - (q + 1)) ⋆ R) ml'
          unfold nsQuadPrefix; fperm hPost
      · have hq4Eq : qBv.toNat = 4 := by omega
        rw [hq4Eq] at hMemQ
        simp only [nsQuadPrefix, Nat.sub_self, NurbsSsiSlotArray,
          show outPtr + BitVec.ofNat 64 (528 * 0) = outPtr by simp,
          show outPtr + BitVec.ofNat 64 (528 * 1) = outPtr + 528#64 from rfl,
          show outPtr + BitVec.ofNat 64 (528 * 2) = outPtr + 1056#64 from rfl,
          show outPtr + BitVec.ofNat 64 (528 * 3) = outPtr + 1584#64 from rfl] at hMemQ
        fsteps_straight
        exact hQ 1#64 ml ⟨fun _ => ⟨hFrameOk, hProfOk⟩, fun _ => rfl⟩ (Or.inr rfl)
          (fun _ => by fperm hMemQ) (fun h => absurd h (by decide))

#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_axis_bound_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_patch_write_aabb_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_subdiv_line_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_subdivide_patch_uv_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_revolve_quad_wp
#assert_std3 LeanQbe.T.Examples.BRep.Proofs.nurbsSsi_revolve_curve_patch_wp

end LeanQbe.T.Examples.BRep.Proofs
