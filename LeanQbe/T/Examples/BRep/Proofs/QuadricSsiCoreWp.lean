/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
public import LeanQbe.T.Examples.BRep.Spec.QuadricSsiCert
public import LeanQbe.T.Examples.BRep.Proofs.QuadricSsiMath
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
# FrameCalc V2.10 Core WP Proofs for Phase 5b 3D Quadric/Torus SSI Certifier
  (`BRep/Proofs/QuadricSsiCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for functions `1`–`6`
of `BRep/Src/QuadricSsiCert.lean`:
1. `brep_qssi_sector_jet_lt_wp`
2. `brep_qssi_check_surfaces_wp`
3. `brep_qssi_check_vert_deg_wp`
4. `brep_qssi_check_verts_wp`
5. `brep_qssi_check_branches_wp`
6. `brep_qssi_check_one_branch_sectors_wp`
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
open LeanQbe.T.Examples.BRep.Src.QuadricSsiCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec, & Array-Accessor Helpers -/

private theorem wp_load32_qs {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_qs {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv32_zext64_toNat_qs (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_toNat_qs {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_qs {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul32_qs (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul64_qs (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofInt_toInt_qs {v : Int} (hv : qssiInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]
  unfold qssiInI64Range at hv; omega

private theorem bv64_ofInt_toNat_int_qs {v : Int} (hv : qssiInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_qs hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  unfold qssiInI64Range at hv
  split at h1 <;> split <;> omega

private theorem bv64_ofInt_eq_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_qs ha, bv64_ofInt_toInt_qs hb] at hi; exact hi
  · intro h; subst h; rfl

private theorem bv64_ofInt_eq_zero_iff_qs {v : Int} (hv : qssiInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]; exact bv64_ofInt_eq_iff_qs hv (by unfold qssiInI64Range; omega)

private theorem bv64_ofInt_slt_true_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_qs ha, bv64_ofInt_toInt_qs hb]

private theorem bv64_ofInt_slt_false_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_qs ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

private theorem bv64_ofInt_sle_true_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_qs ha, bv64_ofInt_toInt_qs hb]

private theorem bv64_ofInt_sle_false_iff_qs {a b : Int}
    (ha : qssiInI64Range a) (hb : qssiInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := bv64_ofInt_sle_true_iff_qs ha hb
  cases hcmp : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hlt => by omega⟩

private theorem bv64_ofInt_mul_qs (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

private theorem bv64_ofInt_sub_qs (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

private theorem bv64_shift_le_iff_qs {v : Int} (hv : qssiInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_qs hv
  unfold qssiInI64Range at hv
  split at h
  · have hnat : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    have hlt : (BitVec.ofInt 64 v).toNat + B < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt hlt]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B =
        if (-(B : Int) ≤ v) then (v + (B : Int)).toNat + 2 ^ 64
        else (v + (B : Int) + 2 ^ 64).toNat := by
      split <;> omega
    rw [hsum]
    split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

private theorem bv64_shift_not_gt_1m_qs {v : Int} (hv : qssiInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    qssiCoordBounded v := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_qs hv (B := 1048576) (by omega)).mp (by omega)

private theorem bv64_shift_gt_1m_qs {v : Int} (hv : qssiInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ qssiCoordBounded v := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  intro hb
  have hle := (bv64_shift_le_iff_qs hv (B := 1048576) (by omega)).mpr hb
  omega

private theorem zext32_eq_iff_qs {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_qs a ha, bv32_zext64_toNat_qs b hb] at hn; exact hn
  · intro h; subst h; rfl

private theorem zext32_eq_bv_iff_qs {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_qs a ha] at hn; exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_qs a ha]; exact h

private theorem bv64_or_eq_zero_iff_qs (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      exact h1.1
    · apply BitVec.eq_of_getElem_eq; intro k hk
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢
      exact h1.2
  · rintro ⟨rfl, rfl⟩; rfl

private theorem bv64_and1_eq_zero_iff_qs (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn
    exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]
    exact h

private theorem fail0_iff_qs {P : Prop} (hNot : ¬ P) :
    (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem fail6_iff_qs {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

private theorem surfArr_at_bv {p : BitVec 64} {xs : List QssiSurfModel} {m : Mem 64}
    (hArr : QssiSurfArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiSurfAt (p + k * (64 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul64_qs]; exact hArr.2 k.toNat hk

private theorem vertArr_at_bv {p : BitVec 64} {xs : List QssiVertModel} {m : Mem 64}
    (hArr : QssiVertArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiVertAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_qs]; exact hArr.2 k.toNat hk

private theorem branchArr_at_bv {p : BitVec 64} {xs : List QssiBranchModel} {m : Mem 64}
    (hArr : QssiBranchArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    QssiBranchAt (p + k * (64 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul64_qs]; exact hArr.2 k.toNat hk

private theorem sectorArr_at_idx {p : BitVec 64} {xs : List QssiSectorModel} {m : Mem 64}
    (hArr : QssiSectorArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    QssiSectorAt (p + k * (64 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul64_qs, hEq]; exact hArr.2 idx hk

/-! ## 2. `brep_qssi_sector_jet_lt_wp` (`1`) -/

private theorem qssiHalfPlane_eq_zero_iff (tx ty : Int) :
    qssiHalfPlane tx ty = 0 ↔ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold qssiHalfPlane; split <;> simp [*]

private theorem qssiHalfPlane_eq_one_iff (tx ty : Int) :
    qssiHalfPlane tx ty = 1 ↔ ¬ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold qssiHalfPlane; split <;> simp [*]

public theorem brep_qssi_sector_jet_lt_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiSectorJetLtSpec xs m Q X →
      Func.wp Γ brep_qssi_sector_jet_lt.body xs m Q X := by
  dsimp [brep_qssi_sector_jet_lt]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haBnd, hbBnd, hQ⟩
  rcases hA with ⟨_, _, _, _, _, haxR, hayR, hakR, _, _, _, _, _, _, _, _, lax, lay, lak, _, _⟩
  rcases hB with ⟨_, _, _, _, _, hbxR, hbyR, hbkR, _, _, _, _, _, _, _, _, lbx, lby, lbk, _, _⟩
  have h0R : qssiInI64Range 0 := by unfold qssiInI64Range; omega
  have hCrBnd := qssiSectorJetLt_cross_in_i64 haBnd hbBnd
  have hCrR : qssiInI64Range (a.tx * b.ty - a.ty * b.tx) := by
    unfold qssiInI64Range; omega
  have hHaLt : qssiHalfPlane a.tx a.ty < 2 := by unfold qssiHalfPlane; split <;> omega
  have hHbLt : qssiHalfPlane b.tx b.ty < 2 := by unfold qssiHalfPlane; split <;> omega
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    rw [bv64_ofInt_mul_qs, bv64_ofInt_mul_qs, bv64_ofInt_sub_qs]
  unfold Func.wp brep_qssi_sector_jet_lt_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lax; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lay; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lbx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lby; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lak; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_qs lbk
  sym =>
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ha, ()) ml => m = ml ∧ ha = BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty))
      · rintro _J0 ⟨ha, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (hb, ()) ml =>
                m = ml ∧ hb = BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
            · rintro _J1 ⟨hb, ⟨⟩⟩ ml ⟨rfl, rfl⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    rename_i hneBv
                    have hlt : qssiHalfPlane a.tx a.ty < qssiHalfPlane b.tx b.ty := by
                      have h1 := bv64_ofNat_toNat_qs (n := qssiHalfPlane a.tx a.ty) (by omega)
                      have h2 := bv64_ofNat_toNat_qs (n := qssiHalfPlane b.tx b.ty) (by omega)
                      rw [BitVec.toNat_ofNat] at h1 h2; omega
                    have hne : qssiHalfPlane a.tx a.ty ≠ qssiHalfPlane b.tx b.ty := by omega
                    exact ⟨fun _ => by unfold qssiSectorJetLt; simp [hne, hlt], fun _ => rfl⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    rename_i hneBv
                    have hge : qssiHalfPlane b.tx b.ty ≤ qssiHalfPlane a.tx a.ty := by
                      have h1 := bv64_ofNat_toNat_qs (n := qssiHalfPlane a.tx a.ty) (by omega)
                      have h2 := bv64_ofNat_toNat_qs (n := qssiHalfPlane b.tx b.ty) (by omega)
                      rw [BitVec.toNat_ofNat] at h1 h2; omega
                    have hne : qssiHalfPlane a.tx a.ty ≠ qssiHalfPlane b.tx b.ty := fun hEq =>
                      hneBv (by rw [hEq])
                    exact fail0_iff_qs fun h => by
                      unfold qssiSectorJetLt at h; simp [hne] at h; omega
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty) =
                          BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
                      rw [bv64_ofNat_toNat_qs (by omega), bv64_ofNat_toNat_qs (by omega)] at hn
                      exact hn
                    have hslt : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = true := by assumption
                    rw [hCrEq] at hslt
                    have hpos := (bv64_ofInt_slt_true_iff_qs h0R hCrR).mp hslt
                    have hnz : a.tx * b.ty - a.ty * b.tx ≠ 0 := by omega
                    exact ⟨fun _ => by unfold qssiSectorJetLt; simp [hEqH, hnz]; omega,
                      fun _ => rfl⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty) =
                          BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
                      rw [bv64_ofNat_toNat_qs (by omega), bv64_ofNat_toNat_qs (by omega)] at hn
                      exact hn
                    have hslt : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = true := by
                      assumption
                    rw [hCrEq] at hslt
                    have hneg := (bv64_ofInt_slt_true_iff_qs hCrR h0R).mp hslt
                    have hnz : a.tx * b.ty - a.ty * b.tx ≠ 0 := by omega
                    exact fail0_iff_qs fun h => by
                      unfold qssiSectorJetLt at h; simp [hEqH, hnz] at h; omega
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hEqH : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty) =
                          BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
                      rw [bv64_ofNat_toNat_qs (by omega), bv64_ofNat_toNat_qs (by omega)] at hn
                      exact hn
                    have h1 : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = false := by assumption
                    have h2 : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = false := by
                      assumption
                    rw [hCrEq] at h1 h2
                    have hle := (bv64_ofInt_slt_false_iff_qs h0R hCrR).mp h1
                    have hge := (bv64_ofInt_slt_false_iff_qs hCrR h0R).mp h2
                    have hCr0 : a.tx * b.ty - a.ty * b.tx = 0 := by omega
                    have hkLt := (bv64_ofInt_slt_true_iff_qs hakR hbkR).mp (by assumption)
                    exact ⟨fun _ => by unfold qssiSectorJetLt; simp [hEqH, hCr0, hkLt],
                      fun _ => rfl⟩
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hEqH : qssiHalfPlane a.tx a.ty = qssiHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat
                        (by assumption : BitVec.ofNat 64 (qssiHalfPlane a.tx a.ty) =
                          BitVec.ofNat 64 (qssiHalfPlane b.tx b.ty))
                      rw [bv64_ofNat_toNat_qs (by omega), bv64_ofNat_toNat_qs (by omega)] at hn
                      exact hn
                    have h1 : (0#64 : BitVec 64).slt
                        (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx) = false := by assumption
                    have h2 : (BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
                          BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx).slt 0#64 = false := by
                      assumption
                    rw [hCrEq] at h1 h2
                    have hle := (bv64_ofInt_slt_false_iff_qs h0R hCrR).mp h1
                    have hge := (bv64_ofInt_slt_false_iff_qs hCrR h0R).mp h2
                    have hCr0 : a.tx * b.ty - a.ty * b.tx = 0 := by omega
                    have hkGe := (bv64_ofInt_slt_false_iff_qs hakR hbkR).mp (by assumption)
                    exact fail0_iff_qs fun h => by
                      unfold qssiSectorJetLt at h; simp [hEqH, hCr0] at h; omega
            · intro J1 hJ1
              sym =>
                fsteps
                · ftactic =>
                    have hbyPos := (bv64_ofInt_slt_true_iff_qs h0R hbyR).mp (by assumption)
                    have hb0 := (qssiHalfPlane_eq_zero_iff b.tx b.ty).mpr (Or.inl hbyPos)
                    exact ⟨rfl, by rw [hb0]; rfl⟩
                · ftactic =>
                    have hby0 := (bv64_ofInt_eq_zero_iff_qs hbyR).mp (by assumption)
                    have hbxPos := (bv64_ofInt_slt_true_iff_qs h0R hbxR).mp (by assumption)
                    have hb0 := (qssiHalfPlane_eq_zero_iff b.tx b.ty).mpr (Or.inr ⟨hby0, hbxPos⟩)
                    exact ⟨rfl, by rw [hb0]; rfl⟩
                · ftactic =>
                    have hbyLe := (bv64_ofInt_slt_false_iff_qs h0R hbyR).mp (by assumption)
                    have hbxLe := (bv64_ofInt_slt_false_iff_qs h0R hbxR).mp (by assumption)
                    have hb1 := (qssiHalfPlane_eq_one_iff b.tx b.ty).mpr (by omega)
                    exact ⟨rfl, by rw [hb1]; rfl⟩
                · ftactic =>
                    have hbyLe := (bv64_ofInt_slt_false_iff_qs h0R hbyR).mp (by assumption)
                    have hbyNe : b.ty ≠ 0 := fun h =>
                      (by assumption : BitVec.ofInt 64 b.ty ≠ 0#64)
                        ((bv64_ofInt_eq_zero_iff_qs hbyR).mpr h)
                    have hb1 := (qssiHalfPlane_eq_one_iff b.tx b.ty).mpr (by omega)
                    exact ⟨rfl, by rw [hb1]; rfl⟩
      · intro J0 hJ0
        sym =>
          fsteps
          · ftactic =>
              have hayPos := (bv64_ofInt_slt_true_iff_qs h0R hayR).mp (by assumption)
              have ha0 := (qssiHalfPlane_eq_zero_iff a.tx a.ty).mpr (Or.inl hayPos)
              exact ⟨rfl, by rw [ha0]; rfl⟩
          · ftactic =>
              have hay0 := (bv64_ofInt_eq_zero_iff_qs hayR).mp (by assumption)
              have haxPos := (bv64_ofInt_slt_true_iff_qs h0R haxR).mp (by assumption)
              have ha0 := (qssiHalfPlane_eq_zero_iff a.tx a.ty).mpr (Or.inr ⟨hay0, haxPos⟩)
              exact ⟨rfl, by rw [ha0]; rfl⟩
          · ftactic =>
              have hayLe := (bv64_ofInt_slt_false_iff_qs h0R hayR).mp (by assumption)
              have haxLe := (bv64_ofInt_slt_false_iff_qs h0R haxR).mp (by assumption)
              have ha1 := (qssiHalfPlane_eq_one_iff a.tx a.ty).mpr (by omega)
              exact ⟨rfl, by rw [ha1]; rfl⟩
          · ftactic =>
              have hayLe := (bv64_ofInt_slt_false_iff_qs h0R hayR).mp (by assumption)
              have hayNe : a.ty ≠ 0 := fun h =>
                (by assumption : BitVec.ofInt 64 a.ty ≠ 0#64)
                  ((bv64_ofInt_eq_zero_iff_qs hayR).mpr h)
              have ha1 := (qssiHalfPlane_eq_one_iff a.tx a.ty).mpr (by omega)
              exact ⟨rfl, by rw [ha1]; rfl⟩

#assert_std3 brep_qssi_sector_jet_lt_wp

/-! ## 3. `brep_qssi_check_surfaces_wp` (`2`) -/

public theorem brep_qssi_check_surfaces_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiCheckSurfacesSpec xs m Q X →
      Func.wp Γ brep_qssi_check_surfaces.body xs m Q X := by
  dsimp [brep_qssi_check_surfaces]
  rintro ⟨surfsPtr, nSurfsBv, ⟨⟩⟩ m Q X ⟨surfs, hArrS, hNS, hQ⟩
  have hLenS := hArrS.1
  have h0R : qssiInI64Range 0 := by unfold qssiInI64Range; omega
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h4N : (4 : BitVec 64).toNat = 4 := rfl
  have hMaxN : (4096 : BitVec 64).toNat = 4096 := rfl
  have hMaxCN : (1048576 : BitVec 64).toNat = 1048576 := rfl
  unfold Func.wp brep_qssi_check_surfaces_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_qs fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.1; unfold qssiMaxSurfs at this; omega
    ftactic =>
      have hGe2 : 2 ≤ surfs.length := by omega
      have hLeM : surfs.length ≤ qssiMaxSurfs := by unfold qssiMaxSurfs; omega
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ surfs.length ∧
          ∀ (k : Nat) (hk : k < surfs.length), k < i.toNat →
            QssiSurfEntryOk k (surfs[k]'hk))
        (μ := fun (i, ()) => surfs.length - i.toNat)
      · fjump
        exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
      · rename_i ih hiLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < surfs.length := by omega
              have hi1Nat := bv64_add1_toNat_qs (x := i) (by omega)
              have hS := surfArr_at_bv hArrS i hiLt
              let s := surfs[i.toNat]'hiLt
              have hSid32 := hS.1; have hKind32 := hS.2.1; have hSol32 := hS.2.2.1
              have hAxR := hS.2.2.2.1; have hAyR := hS.2.2.2.2.1; have hAzR := hS.2.2.2.2.2.1
              have hP1R := hS.2.2.2.2.2.2.1; have hP2R := hS.2.2.2.2.2.2.2.1
              have hDen64 := hS.2.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : s.surfId ≠ i.toNat := fun h =>
                      (by assumption : BitVec.zeroExtend 64 (BitVec.ofNat 32 s.surfId) ≠ i)
                        ((zext32_eq_bv_iff_qs hSid32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2 i.toNat hiLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2 i.toNat hiLt).2.1
                      unfold qssiSurfTorus at this; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2 i.toNat hiLt).2.2.1; omega
                ftactic =>
                  rename_i hSidBv hKleBv
                  have hSidEq : s.surfId = i.toNat := (zext32_eq_bv_iff_qs hSid32).mp hSidBv
                  have hKindLe : s.kind ≤ qssiSurfTorus := by
                    unfold qssiSurfTorus; dsimp only [s] at *; omega
                  have hSolLe : s.solidId ≤ 1 := by dsimp only [s] at *; omega
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧ (s.flags = qssiSurfActiveFlag ∨ s.flags = 3#32))
                  · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                    dsimp only [Blocks.get]
                    sym =>
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                      fsteps_nogrp
                      ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hAxR hc
                          exact fail6_iff_qs fun hOk => hnb (hOk.2.2 i.toNat hiLt).2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hAyR hc
                          exact fail6_iff_qs fun hOk => hnb (hOk.2.2 i.toNat hiLt).2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hAzR hc
                          exact fail6_iff_qs fun hOk => hnb (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hP1R hc
                          exact fail6_iff_qs fun hOk => hnb (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hP2R hc
                          exact fail6_iff_qs fun hOk =>
                            hnb (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have h0 : s.denom = 0 := by
                            have hn := congrArg BitVec.toNat hc
                            rwa [bv64_ofNat_toNat_qs hDen64] at hn
                          exact fail6_iff_qs fun hOk => by
                            have := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.1
                            dsimp only [s] at h0; omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have h1 := bv64_ofNat_toNat_qs hDen64
                          rw [BitVec.toNat_ofNat] at h1
                          exact fail6_iff_qs fun hOk => by
                            have := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1
                            unfold qssiMaxCoordNat at this; dsimp only [s] at *; omega
                      ftactic =>
                        rename_i hAxHc hAyHc hAzHc hP1Hc hP2Hc hDenNe0
                        have hAxB := bv64_shift_not_gt_1m_qs hAxR hAxHc
                        have hAyB := bv64_shift_not_gt_1m_qs hAyR hAyHc
                        have hAzB := bv64_shift_not_gt_1m_qs hAzR hAzHc
                        have hP1B := bv64_shift_not_gt_1m_qs hP1R hP1Hc
                        have hP2B := bv64_shift_not_gt_1m_qs hP2R hP2Hc
                        have hDenGe : 1 ≤ s.denom := Classical.byContradiction fun h0 =>
                          hDenNe0 (BitVec.eq_of_toNat_eq (by
                            change (BitVec.ofNat 64 surfs[i.toNat].denom).toNat =
                              (0 : BitVec 64).toNat
                            rw [bv64_ofNat_toNat_qs hDen64, h0N]; dsimp only [s] at h0; omega))
                        have hDenLe : s.denom ≤ qssiMaxCoordNat := by
                          have h1 := bv64_ofNat_toNat_qs hDen64
                          rw [BitVec.toNat_ofNat] at h1
                          unfold qssiMaxCoordNat; dsimp only [s] at *; omega
                        apply wp_join_group (ts := [])
                          (P := fun _ ml => m = ml ∧
                            (s.kind ≠ qssiSurfSphere → (s.ax ≠ 0 ∨ s.ay ≠ 0 ∨ s.az ≠ 0)))
                        · rintro _J1 ⟨⟩ ml ⟨rfl, hAxisOk⟩
                          apply wp_join_group (ts := [])
                            (P := fun _ ml => m = ml ∧
                              ((s.kind = qssiSurfCylinder ∨ s.kind = qssiSurfSphere) →
                                0 < s.param1))
                          · rintro _J2 ⟨⟩ ml ⟨rfl, hCylSphOk⟩
                            apply wp_join_group (ts := [])
                              (P := fun _ ml => m = ml ∧
                                (s.kind = qssiSurfCone → 0 < s.param1 ∧ 0 < s.param2))
                            · rintro _J3 ⟨⟩ ml ⟨rfl, hConeOk⟩
                              apply wp_join_group (ts := [])
                                (P := fun _ ml => m = ml ∧
                                  (s.kind = qssiSurfTorus → 0 < s.param2 ∧ s.param2 < s.param1))
                              · rintro _J4 ⟨⟩ ml ⟨rfl, hTorusOk⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      change surfs.length - (i + 1#64).toNat <
                                        surfs.length - i.toNat; omega
                                  · ftactic =>
                                      refine ⟨rfl, by change (i + 1#64).toNat ≤ surfs.length; omega,
                                        fun k hk hkl => ?_⟩
                                      have hkl' : k < (i + 1#64).toNat := hkl
                                      by_cases hkeq : k = i.toNat
                                      · subst hkeq
                                        exact ⟨hSidEq, hKindLe, hSolLe, hFlOk,
                                          hAxB, hAyB, hAzB, hP1B, hP2B, hDenGe, hDenLe,
                                          hAxisOk, hCylSphOk, hConeOk, hTorusOk⟩
                                      · exact hPrev k hk (by omega)
                              · intro J4 hJ4
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      rename_i hk4Bv
                                      have hk4 : s.kind = qssiSurfTorus :=
                                        (zext32_eq_bv_iff_qs hKind32 (b := 4#64)).mp hk4Bv
                                      have hle := (bv64_ofInt_sle_true_iff_qs hP2R h0R).mp hc
                                      exact fail6_iff_qs fun hOk => by
                                        have :=
                                          (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4
                                        omega
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      rename_i hk4Bv _
                                      have hk4 : s.kind = qssiSurfTorus :=
                                        (zext32_eq_bv_iff_qs hKind32 (b := 4#64)).mp hk4Bv
                                      have hle := (bv64_ofInt_sle_true_iff_qs hP1R hP2R).mp hc
                                      exact fail6_iff_qs fun hOk => by
                                        have :=
                                          (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2 hk4
                                        omega
                                  · ftactic =>
                                      rename_i hp2Gt
                                      have hp2 := (bv64_ofInt_sle_false_iff_qs hP2R h0R).mp hp2Gt
                                      have hlt := (bv64_ofInt_sle_false_iff_qs hP1R hP2R).mp hc
                                      exact ⟨rfl, fun _ => ⟨hp2, hlt⟩⟩
                                  · ftactic =>
                                      have hne : s.kind ≠ qssiSurfTorus := fun h =>
                                        hc ((zext32_eq_bv_iff_qs hKind32 (b := 4#64)).mpr h)
                                      exact ⟨rfl, fun h => absurd h hne⟩
                            · intro J3 hJ3
                              sym =>
                                fsteps_nogrp
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hk2Bv
                                    have hk2 : s.kind = qssiSurfCone :=
                                      (zext32_eq_bv_iff_qs hKind32 (b := 2#64)).mp hk2Bv
                                    have hle := (bv64_ofInt_sle_true_iff_qs hP1R h0R).mp hc
                                    exact fail6_iff_qs fun hOk => by
                                      have := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2
                                      omega
                                · ftactic => exact Or.inr rfl
                                · ftactic =>
                                    rename_i hk2Bv _
                                    have hk2 : s.kind = qssiSurfCone :=
                                      (zext32_eq_bv_iff_qs hKind32 (b := 2#64)).mp hk2Bv
                                    have hle := (bv64_ofInt_sle_true_iff_qs hP2R h0R).mp hc
                                    exact fail6_iff_qs fun hOk => by
                                      have := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1 hk2
                                      omega
                                · ftactic =>
                                    rename_i hp1Gt
                                    have hp1 := (bv64_ofInt_sle_false_iff_qs hP1R h0R).mp hp1Gt
                                    have hp2 := (bv64_ofInt_sle_false_iff_qs hP2R h0R).mp hc
                                    exact ⟨rfl, fun _ => ⟨hp1, hp2⟩⟩
                                · ftactic =>
                                    have hne : s.kind ≠ qssiSurfCone := fun h =>
                                      hc ((zext32_eq_bv_iff_qs hKind32 (b := 2#64)).mpr h)
                                    exact ⟨rfl, fun h => absurd h hne⟩
                          · intro J2 hJ2
                            sym =>
                              fsteps
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  rename_i hk1Bv
                                  have hk1 : s.kind = qssiSurfCylinder :=
                                    (zext32_eq_bv_iff_qs hKind32 (b := 1#64)).mp hk1Bv
                                  have hle := (bv64_ofInt_sle_true_iff_qs hP1R h0R).mp hc
                                  exact fail6_iff_qs fun hOk => by
                                    have := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                                      (Or.inl hk1)
                                    omega
                              · ftactic =>
                                  have hp1 := (bv64_ofInt_sle_false_iff_qs hP1R h0R).mp hc
                                  exact ⟨rfl, fun _ => hp1⟩
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  rename_i hk3Bv
                                  have hk3 : s.kind = qssiSurfSphere :=
                                    (zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mp hk3Bv
                                  have hle := (bv64_ofInt_sle_true_iff_qs hP1R h0R).mp hc
                                  exact fail6_iff_qs fun hOk => by
                                    have := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                                      (Or.inr hk3)
                                    omega
                              · ftactic =>
                                  have hp1 := (bv64_ofInt_sle_false_iff_qs hP1R h0R).mp hc
                                  exact ⟨rfl, fun _ => hp1⟩
                              · ftactic =>
                                  rename_i hne1Bv
                                  have hne1 : s.kind ≠ qssiSurfCylinder := fun h =>
                                    hne1Bv ((zext32_eq_bv_iff_qs hKind32 (b := 1#64)).mpr h)
                                  have hne3 : s.kind ≠ qssiSurfSphere := fun h =>
                                    hc ((zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mpr h)
                                  exact ⟨rfl, fun h => h.elim (fun h1 => absurd h1 hne1)
                                    (fun h3 => absurd h3 hne3)⟩
                        · intro J1 hJ1
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                rename_i hne3Bv hax0Bv hay0Bv
                                have hne3 : s.kind ≠ qssiSurfSphere := fun h =>
                                  hne3Bv ((zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mpr h)
                                have hax0 := (bv64_ofInt_eq_zero_iff_qs hAxR).mp hax0Bv
                                have hay0 := (bv64_ofInt_eq_zero_iff_qs hAyR).mp hay0Bv
                                have haz0 := (bv64_ofInt_eq_zero_iff_qs hAzR).mp hc
                                exact fail6_iff_qs fun hOk => by
                                  have hnz := (hOk.2.2 i.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.1 hne3
                                  rcases hnz with h | h | h <;> omega
                            · ftactic =>
                                have hne : s.az ≠ 0 := fun h =>
                                  hc ((bv64_ofInt_eq_zero_iff_qs hAzR).mpr h)
                                exact ⟨rfl, fun _ => Or.inr (Or.inr hne)⟩
                            · ftactic =>
                                have hne : s.ay ≠ 0 := fun h =>
                                  hc ((bv64_ofInt_eq_zero_iff_qs hAyR).mpr h)
                                exact ⟨rfl, fun _ => Or.inr (Or.inl hne)⟩
                            · ftactic =>
                                have hne : s.ax ≠ 0 := fun h =>
                                  hc ((bv64_ofInt_eq_zero_iff_qs hAxR).mpr h)
                                exact ⟨rfl, fun _ => Or.inl hne⟩
                            · ftactic =>
                                have hk3 : s.kind = qssiSurfSphere :=
                                  (zext32_eq_bv_iff_qs hKind32 (b := 3#64)).mp hc
                                exact ⟨rfl, fun h => absurd hk3 h⟩
                  · intro JFl hJFl
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hne1
                          exact fail6_iff_qs fun hOk => by
                            rcases (hOk.2.2 i.toNat hiLt).2.2.2.1 with h1 | h3
                            · exact hne1 h1
                            · exact hc h3
                      · ftactic => exact ⟨rfl, Or.inr hc⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hiEq : i.toNat = surfs.length := by omega
              exact ⟨fun _ => ⟨hGe2, hLeM, fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_surfaces_wp

/-! ## 4. `brep_qssi_check_vert_deg_wp` (`3`) -/

private theorem qssiIncidentDegPrefix_le (branches : List QssiBranchModel) (vId n : Nat) :
    qssiIncidentDegPrefix branches vId n ≤ 2 * n := by
  induction n with
  | zero => exact Nat.le_refl 0
  | succ m ih =>
    unfold qssiIncidentDegPrefix
    cases branches[m]? with
    | none => dsimp only; omega
    | some b =>
      dsimp only
      by_cases h0 : b.v0 = vId <;> by_cases h1 : b.v1 = vId <;> simp [h0, h1] <;> omega

public theorem brep_qssi_check_vert_deg_wp (Γ : Env) :
    ∀ xs m Q X, brepQssiCheckVertDegSpec xs m Q X →
      Func.wp Γ brep_qssi_check_vert_deg.body xs m Q X := by
  dsimp [brep_qssi_check_vert_deg]
  rintro ⟨brPtr, nBrBv, vIdBv, expDegBv, ⟨⟩⟩ m Q X ⟨branches, hArrB, hNB, hQ⟩
  have hLenB := hArrB.1
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hMaxN : (4096 : BitVec 64).toNat = 4096 := rfl
  unfold Func.wp brep_qssi_check_vert_deg_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : branches.length = 0 := by
          have hn := congrArg BitVec.toNat (by assumption : nBrBv = (0 : BitVec 64))
          rw [hNB, h0N] at hn; exact hn
        exact fail6_iff_qs fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.1; unfold qssiMaxBranches at this; omega
    ftactic =>
      have hBPos : 1 ≤ branches.length := Classical.byContradiction fun h0 =>
        (by assumption : nBrBv ≠ (0 : BitVec 64))
          (BitVec.eq_of_toNat_eq (by rw [hNB, h0N]; omega))
      have hBLe : branches.length ≤ qssiMaxBranches := by unfold qssiMaxBranches; omega
      floop_inv
        (inv := fun (cnt, b, ()) ml =>
          ml = m ∧ b.toNat ≤ branches.length ∧
          cnt.toNat = qssiIncidentDegPrefix branches vIdBv.toNat b.toNat)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump
        exact ⟨rfl, by omega, rfl⟩
      · rename_i ih hbLe hCntEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < branches.length := by omega
              have hb1Nat := bv64_add1_toNat_qs (x := b) (by omega)
              have hCntLe := qssiIncidentDegPrefix_le branches vIdBv.toNat b.toNat
              have hB := branchArr_at_bv hArrB b hbLt
              let br := branches[b.toNat]'hbLt
              have hv032 := hB.2.2.2.1; have hv132 := hB.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (cnt1, ()) ml =>
                      m = ml ∧ cnt1.toNat = cnt.toNat + if br.v0 = vIdBv.toNat then 1 else 0)
                  · rintro _J0 ⟨cnt1, ⟨⟩⟩ ml ⟨rfl, hCnt1⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64])
                          (P := fun (cnt2, ()) ml =>
                            m = ml ∧
                            cnt2.toNat = cnt1.toNat + if br.v1 = vIdBv.toNat then 1 else 0)
                        · rintro _J1 ⟨cnt2, ⟨⟩⟩ ml ⟨rfl, hCnt2⟩
                          dsimp only [Blocks.get]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                change branches.length - (b + 1#64).toNat <
                                  branches.length - b.toNat; omega
                            · ftactic =>
                                refine ⟨rfl, by change (b + 1#64).toNat ≤ branches.length; omega,
                                  ?_⟩
                                change cnt2.toNat =
                                  qssiIncidentDegPrefix branches vIdBv.toNat (b + 1#64).toNat
                                rw [hb1Nat]
                                unfold qssiIncidentDegPrefix
                                rw [List.getElem?_eq_getElem hbLt]
                                dsimp only [br] at hCnt1 hCnt2 ⊢
                                omega
                        · intro J1 hJ1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hv1Eq : br.v1 = vIdBv.toNat :=
                                  (zext32_eq_bv_iff_qs hv132).mp (by assumption)
                                have hadd := bv64_add1_toNat_qs (x := cnt1) (by
                                  split at hCnt1 <;> omega)
                                exact ⟨rfl, by simp [hv1Eq, hadd]⟩
                            · ftactic =>
                                have hv1Ne : br.v1 ≠ vIdBv.toNat := fun h =>
                                  (by assumption :
                                      BitVec.zeroExtend 64 (BitVec.ofNat 32 br.v1) ≠ vIdBv)
                                    ((zext32_eq_bv_iff_qs hv132).mpr h)
                                exact ⟨rfl, by simp [hv1Ne]⟩
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hv0Eq : br.v0 = vIdBv.toNat :=
                            (zext32_eq_bv_iff_qs hv032).mp (by assumption)
                          have hadd := bv64_add1_toNat_qs (x := cnt) (by omega)
                          exact ⟨rfl, by simp [hv0Eq, hadd]⟩
                      · ftactic =>
                          have hv0Ne : br.v0 ≠ vIdBv.toNat := fun h =>
                            (by assumption :
                                BitVec.zeroExtend 64 (BitVec.ofNat 32 br.v0) ≠ vIdBv)
                              ((zext32_eq_bv_iff_qs hv032).mpr h)
                          exact ⟨rfl, by simp [hv0Ne]⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hbEq : b.toNat = branches.length := by omega
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              have hne : cnt.toNat ≠ expDegBv.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
              exact fail6_iff_qs fun hOk => hne (by rw [hCntFull]; exact hOk.2.2.1)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hbEq : b.toNat = branches.length := by omega
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              exact fail6_iff_qs fun hOk => by have := hOk.2.2.2.1; omega
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hbEq : b.toNat = branches.length := by omega
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              have hodd : cnt.toNat % 2 ≠ 0 := fun h =>
                hc ((bv64_and1_eq_zero_iff_qs cnt).mpr h)
              exact fail6_iff_qs fun hOk => hodd (by rw [hCntFull]; exact hOk.2.2.2.2)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              rename_i hEqBv _
              have hbEq : b.toNat = branches.length := by omega
              have hCntFull : cnt.toNat = qssiIncidentDeg branches vIdBv.toNat := by
                unfold qssiIncidentDeg; rwa [← hbEq]
              have hEqE : cnt.toNat = expDegBv.toNat := congrArg BitVec.toNat hEqBv
              have hEv := (bv64_and1_eq_zero_iff_qs cnt).mp hc
              exact ⟨fun _ => ⟨hBPos, hBLe, by rw [← hCntFull]; exact hEqE,
                by rw [← hCntFull]; omega, by rw [← hCntFull]; exact hEv⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_vert_deg_wp

/-! ## 5. `brep_qssi_check_verts_wp` (`4`) -/

public theorem brep_qssi_check_verts_wp (Γ : Env)
    (hDeg : Γ.Has "brep_qssi_check_vert_deg" brepQssiCheckVertDegSpec) :
    ∀ xs m Q X, brepQssiCheckVertsSpec xs m Q X →
      Func.wp Γ brep_qssi_check_verts.body xs m Q X := by
  dsimp [brep_qssi_check_verts]
  rintro ⟨vPtr, nVBv, brPtr, nBrBv, nSBv, ⟨⟩⟩ m Q X ⟨verts, branches, hArrV, hArrB, hNV, hNB, hQ⟩
  have hLenV := hArrV.1
  have hLenB := hArrB.1
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have h16N : (16 : BitVec 64).toNat = 16 := rfl
  have hMaxN : (4096 : BitVec 64).toNat = 4096 := rfl
  unfold Func.wp brep_qssi_check_verts_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : verts.length = 0 := by
          have hn := congrArg BitVec.toNat hc; rw [hNV, h0N] at hn; exact hn
        exact fail6_iff_qs fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.1; unfold qssiMaxVerts at this; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : branches.length = 0 := by
          have hn := congrArg BitVec.toNat hc; rw [hNB, h0N] at hn; exact hn
        exact fail6_iff_qs fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.1; unfold qssiMaxBranches at this; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_qs fun hOk => by have := hOk.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.2.2.1; unfold qssiMaxSurfs at this; omega
    ftactic =>
      rename_i hVne0 _ hBne0 _ _
      have hVPos : 1 ≤ verts.length := Classical.byContradiction fun h0 =>
        hVne0 (BitVec.eq_of_toNat_eq (by rw [hNV, h0N]; omega))
      have hVLe : verts.length ≤ qssiMaxVerts := by unfold qssiMaxVerts; omega
      have hBPos : 1 ≤ branches.length := Classical.byContradiction fun h0 =>
        hBne0 (BitVec.eq_of_toNat_eq (by rw [hNB, h0N]; omega))
      have hBLe : branches.length ≤ qssiMaxBranches := by unfold qssiMaxBranches; omega
      have hSGe2 : 2 ≤ nSBv.toNat := by omega
      have hSLe : nSBv.toNat ≤ qssiMaxSurfs := by unfold qssiMaxSurfs; omega
      floop_inv
        (inv := fun (v, ()) ml =>
          ml = m ∧ v.toNat ≤ verts.length ∧
          ∀ (k : Nat) (hk : k < verts.length), k < v.toNat →
            let vt := verts[k]'hk
            vt.vertId = k ∧ 2 ≤ vt.expectedDeg ∧ vt.expectedDeg % 2 = 0 ∧
            vt.critKind ≤ 3 ∧ vt.flags = qssiVertRequiredFlags ∧
            vt.surfA < nSBv.toNat ∧ vt.surfB < nSBv.toNat ∧ vt.surfA ≠ vt.surfB ∧
            1 ≤ vt.algDeg ∧ vt.algDeg ≤ qssiMaxAlgDeg ∧
            QssiVertDegOk branches k vt.expectedDeg)
        (μ := fun (v, ()) => verts.length - v.toNat)
      · fjump
        exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
      · rename_i ih hvLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hvLt : v.toNat < verts.length := by omega
              have hv1Nat := bv64_add1_toNat_qs (x := v) (by omega)
              have hV := vertArr_at_bv hArrV v hvLt
              let vt := verts[v.toNat]'hvLt
              have hVid32 := hV.1; have hEd32 := hV.2.1; have hCk32 := hV.2.2.1
              have hSa32 := hV.2.2.2.1; have hSb32 := hV.2.2.2.2.1; have hAd32 := hV.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hV.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : vt.vertId ≠ v.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hVid32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2.2.2.2.2 v.toNat hvLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2 v.toNat hvLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hodd : vt.expectedDeg % 2 ≠ 0 := fun h =>
                      hc ((bv64_and1_eq_zero_iff_qs _).mpr
                        (by rw [bv32_zext64_toNat_qs vt.expectedDeg hEd32]; exact h))
                    exact fail6_iff_qs fun hOk => hodd (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => hc (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have heq : vt.surfA = vt.surfB := (zext32_eq_iff_qs hSa32 hSb32).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.1 heq
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have h0 : vt.algDeg = 0 := (zext32_eq_bv_iff_qs hAd32 (b := 0#64)).mp hc
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.2.1
                      dsimp only [vt] at h0; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.2.2.1
                      unfold qssiMaxAlgDeg at this; omega
                ftactic =>
                  rename_i hVidEqB hEdGeB hEdEvB hCkLeB hFlEqB hSaLtB hSbLtB hSabNeB hAdNe0B
                  have hVidEq : vt.vertId = v.toNat := (zext32_eq_bv_iff_qs hVid32).mp hVidEqB
                  have hEdGe : 2 ≤ vt.expectedDeg := by dsimp only [vt] at *; omega
                  have hEdEv : vt.expectedDeg % 2 = 0 := by
                    have h1 := (bv64_and1_eq_zero_iff_qs _).mp hEdEvB
                    rwa [bv32_zext64_toNat_qs vt.expectedDeg hEd32] at h1
                  have hCkLe : vt.critKind ≤ 3 := by dsimp only [vt] at *; omega
                  have hSaLt : vt.surfA < nSBv.toNat := by dsimp only [vt] at *; omega
                  have hSbLt : vt.surfB < nSBv.toNat := by dsimp only [vt] at *; omega
                  have hSabNe : vt.surfA ≠ vt.surfB := fun h =>
                    hSabNeB ((zext32_eq_iff_qs hSa32 hSb32).mpr h)
                  have hAdGe : 1 ≤ vt.algDeg := Classical.byContradiction fun h0 =>
                    hAdNe0B ((zext32_eq_bv_iff_qs hAd32 (b := 0#64)).mpr (by
                      change vt.algDeg = (0 : BitVec 64).toNat; rw [h0N]
                      dsimp only [vt] at *; omega))
                  have hAdLe : vt.algDeg ≤ qssiMaxAlgDeg := by
                    unfold qssiMaxAlgDeg; dsimp only [vt] at *; omega
                  apply wp_call_of_spec; apply hDeg
                  dsimp only [vals, Arg.val, brepQssiCheckVertDegSpec]
                  refine ⟨branches, hArrB, hNB, ?_⟩
                  intro rc hrc hiff
                  rw [bv32_zext64_toNat_qs vt.expectedDeg hEd32] at hiff
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hNotDeg : ¬ QssiVertDegOk branches v.toNat vt.expectedDeg := fun h =>
                          hc (hiff.mpr h)
                        exact fail6_iff_qs fun hOk =>
                          hNotDeg (hOk.2.2.2.2.2.2 v.toNat hvLt).2.2.2.2.2.2.2.2.2.2
                    · ftactic =>
                        change verts.length - (v + 1#64).toNat < verts.length - v.toNat; omega
                    · ftactic =>
                        have hDegOk : QssiVertDegOk branches v.toNat vt.expectedDeg := hiff.mp hc
                        refine ⟨rfl, by change (v + 1#64).toNat ≤ verts.length; omega,
                          fun k hk hkl => ?_⟩
                        have hkl' : k < (v + 1#64).toNat := hkl
                        by_cases hkeq : k = v.toNat
                        · subst hkeq
                          exact ⟨hVidEq, hEdGe, hEdEv, hCkLe, hFlEqB, hSaLt, hSbLt, hSabNe,
                            hAdGe, hAdLe, hDegOk⟩
                        · exact hPrev k hk (by omega)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hvEq : v.toNat = verts.length := by omega
              exact ⟨fun _ => ⟨hVPos, hVLe, hBPos, hBLe, hSGe2, hSLe,
                fun k hk => hPrev k hk (by omega)⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_verts_wp

/-! ## 6. `brep_qssi_check_branches_wp` (`5`) -/

private theorem qssiSectorPrefixSum_step (branches : List QssiBranchModel) (b : Nat)
    (hb : b < branches.length) :
    qssiSectorPrefixSum branches (b + 1) =
      qssiSectorPrefixSum branches b + (branches[b]'hb).sectorDeg := by
  rw [qssiSectorPrefixSum, List.getElem?_eq_getElem hb]

public theorem brep_qssi_check_branches_wp (Γ : Env)
    (hVerts : Γ.Has "brep_qssi_check_verts" brepQssiCheckVertsSpec) :
    ∀ xs m Q X, brepQssiCheckBranchesSpec xs m Q X →
      Func.wp Γ brep_qssi_check_branches.body xs m Q X := by
  dsimp [brep_qssi_check_branches]
  rintro ⟨vPtr, nVBv, brPtr, nBrBv, nSBv, nSecBv, ⟨⟩⟩ m Q X
    ⟨verts, branches, hArrV, hArrB, hNV, hNB, hQ⟩
  have hLenV := hArrV.1
  have hLenB := hArrB.1
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hMaxN : (4096 : BitVec 64).toNat = 4096 := rfl
  have hMaxSecN : (16384 : BitVec 64).toNat = 16384 := rfl
  unfold Func.wp brep_qssi_check_branches_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : verts.length = 0 := by
          have hn := congrArg BitVec.toNat hc; rw [hNV, h0N] at hn; exact hn
        exact fail6_iff_qs fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.1; unfold qssiMaxVerts at this; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : branches.length = 0 := by
          have hn := congrArg BitVec.toNat hc; rw [hNB, h0N] at hn; exact hn
        exact fail6_iff_qs fun hOk => by have := hOk.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.1; unfold qssiMaxBranches at this; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_qs fun hOk => by have := hOk.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.2.2.1; unfold qssiMaxSurfs at this; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_qs fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.2.2.2.2.1; unfold qssiMaxSectors at this; omega
    ftactic =>
      rename_i hVne0 _ hBne0 _ _ _ _
      have hVPos : 1 ≤ verts.length := Classical.byContradiction fun h0 =>
        hVne0 (BitVec.eq_of_toNat_eq (by rw [hNV, h0N]; omega))
      have hVLe : verts.length ≤ qssiMaxVerts := by unfold qssiMaxVerts; omega
      have hBPos : 1 ≤ branches.length := Classical.byContradiction fun h0 =>
        hBne0 (BitVec.eq_of_toNat_eq (by rw [hNB, h0N]; omega))
      have hBLe : branches.length ≤ qssiMaxBranches := by unfold qssiMaxBranches; omega
      have hSGe2 : 2 ≤ nSBv.toNat := by omega
      have hSLe : nSBv.toNat ≤ qssiMaxSurfs := by unfold qssiMaxSurfs; omega
      have hSecGe2 : 2 ≤ nSecBv.toNat := by omega
      have hSecLe : nSecBv.toNat ≤ qssiMaxSectors := by unfold qssiMaxSectors; omega
      floop_inv
        (inv := fun (curSec, b, ()) ml =>
          ml = m ∧ b.toNat ≤ branches.length ∧
          curSec.toNat = qssiSectorPrefixSum branches b.toNat ∧
          curSec.toNat ≤ nSecBv.toNat ∧
          ∀ (k : Nat) (hk : k < branches.length), k < b.toNat →
            let br := branches[k]'hk
            br.branchId = k ∧ br.surfA < nSBv.toNat ∧ br.surfB < nSBv.toNat ∧
            br.surfA ≠ br.surfB ∧ br.v0 < verts.length ∧ br.v1 < verts.length ∧
            br.uvCurveA ≠ 0 ∧ br.uvCurveB ≠ 0 ∧
            (br.flags = qssiBrRequiredFlags ∨ br.flags = qssiBrTangentFlags) ∧
            qssiCoordBounded br.tLo ∧ qssiCoordBounded br.tHi ∧ br.tLo < br.tHi ∧
            br.sectorFirst = qssiSectorPrefixSum branches k ∧
            2 ≤ br.sectorDeg ∧ br.sectorFirst + br.sectorDeg ≤ nSecBv.toNat)
        (μ := fun (_, b, ()) => branches.length - b.toNat)
      · fjump
        exact ⟨rfl, by omega, rfl, by omega, fun _ _ hk => by omega⟩
      · rename_i ih hbLe hCurEq hCurLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hbLt : b.toNat < branches.length := by omega
              have hb1Nat := bv64_add1_toNat_qs (x := b) (by omega)
              have hB := branchArr_at_bv hArrB b hbLt
              let br := branches[b.toNat]'hbLt
              have hBid32 := hB.1; have hSa32 := hB.2.1; have hSb32 := hB.2.2.1
              have hV032 := hB.2.2.2.1; have hV132 := hB.2.2.2.2.1
              have hUa32 := hB.2.2.2.2.2.1; have hUb32 := hB.2.2.2.2.2.2.1
              have hTloR := hB.2.2.2.2.2.2.2.1; have hThiR := hB.2.2.2.2.2.2.2.2.1
              have hSf64 := hB.2.2.2.2.2.2.2.2.2.1; have hSd64 := hB.2.2.2.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : br.branchId ≠ b.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hBid32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have heq := (zext32_eq_iff_qs hSa32 hSb32).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.1 heq
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have h0 := (zext32_eq_bv_iff_qs hUa32 (b := 0#64)).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.1 h0
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have h0 := (zext32_eq_bv_iff_qs hUb32 (b := 0#64)).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.1 h0
                ftactic =>
                  rename_i hBidEqB hSaLtB hSbLtB hSabNeB hV0LtB hV1LtB hUaNe0B
                  have hBidEq : br.branchId = b.toNat := (zext32_eq_bv_iff_qs hBid32).mp hBidEqB
                  have hSaLt : br.surfA < nSBv.toNat := by dsimp only [br] at *; omega
                  have hSbLt : br.surfB < nSBv.toNat := by dsimp only [br] at *; omega
                  have hSabNe : br.surfA ≠ br.surfB := fun h =>
                    hSabNeB ((zext32_eq_iff_qs hSa32 hSb32).mpr h)
                  have hV0Lt : br.v0 < verts.length := by dsimp only [br] at *; omega
                  have hV1Lt : br.v1 < verts.length := by dsimp only [br] at *; omega
                  have hUaNz : br.uvCurveA ≠ 0 := fun h =>
                    hUaNe0B ((zext32_eq_bv_iff_qs hUa32 (b := 0#64)).mpr h)
                  have hUbNz : br.uvCurveB ≠ 0 := fun h =>
                    hc ((zext32_eq_bv_iff_qs hUb32 (b := 0#64)).mpr h)
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧
                      (br.flags = qssiBrRequiredFlags ∨ br.flags = qssiBrTangentFlags))
                  · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hTloR hc
                          exact fail6_iff_qs fun hOk =>
                            hnb (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hThiR hc
                          exact fail6_iff_qs fun hOk =>
                            hnb (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hge := (bv64_ofInt_sle_true_iff_qs hThiR hTloR).mp hc
                          exact fail6_iff_qs fun hOk => by
                            have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.1
                            dsimp only [br] at *; omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hne : br.sectorFirst ≠ curSec.toNat := fun h =>
                            hc (BitVec.eq_of_toNat_eq (by rw [bv64_ofNat_toNat_qs hSf64]; exact h))
                          exact fail6_iff_qs fun hOk => by
                            have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                            rw [← hCurEq] at this; exact hne this
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have h1 := bv64_ofNat_toNat_qs hSd64
                          rw [BitVec.toNat_ofNat] at h1
                          exact fail6_iff_qs fun hOk => by
                            have := (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1
                            dsimp only [br] at *; omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hsub : (nSecBv - curSec).toNat = nSecBv.toNat - curSec.toNat :=
                            BitVec.toNat_sub_of_le (BitVec.le_def.mpr hCurLe)
                          have h1 := bv64_ofNat_toNat_qs hSd64
                          rw [BitVec.toNat_ofNat] at h1
                          exact fail6_iff_qs fun hOk => by
                            have hs1 :=
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.1
                            have hs2 :=
                              (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2
                            dsimp only [br] at *; omega
                      · ftactic =>
                          change branches.length - (b + 1#64).toNat <
                            branches.length - b.toNat; omega
                      · ftactic =>
                          rename_i hTloHc hThiHc hTltHc hSfEqB hSdGeB
                          have hTloB := bv64_shift_not_gt_1m_qs hTloR hTloHc
                          have hThiB := bv64_shift_not_gt_1m_qs hThiR hThiHc
                          have hTlt := (bv64_ofInt_sle_false_iff_qs hThiR hTloR).mp hTltHc
                          have hSfEq : br.sectorFirst = curSec.toNat := by
                            have hn := congrArg BitVec.toNat hSfEqB
                            rwa [bv64_ofNat_toNat_qs hSf64] at hn
                          have hSdGe : 2 ≤ br.sectorDeg := by
                            have h1 := bv64_ofNat_toNat_qs hSd64
                            rw [BitVec.toNat_ofNat] at h1; dsimp only [br] at *; omega
                          have hsub : (nSecBv - curSec).toNat = nSecBv.toNat - curSec.toNat :=
                            BitVec.toNat_sub_of_le (BitVec.le_def.mpr hCurLe)
                          have hSdLe : br.sectorDeg ≤ nSecBv.toNat - curSec.toNat := by
                            have h1 := bv64_ofNat_toNat_qs hSd64
                            rw [BitVec.toNat_ofNat] at h1; dsimp only [br] at *; omega
                          have hCurAdd : (curSec + BitVec.ofNat 64 br.sectorDeg).toNat =
                              curSec.toNat + br.sectorDeg := by
                            rw [BitVec.toNat_add, bv64_ofNat_toNat_qs hSd64,
                              Nat.mod_eq_of_lt (by omega)]
                          refine ⟨rfl, by change (b + 1#64).toNat ≤ branches.length; omega,
                            ?_, ?_, fun k hk hkl => ?_⟩
                          · change (curSec + BitVec.ofNat 64 br.sectorDeg).toNat =
                              qssiSectorPrefixSum branches (b + 1#64).toNat
                            rw [hCurAdd, hb1Nat, qssiSectorPrefixSum_step branches b.toNat hbLt,
                              ← hCurEq]
                          · change (curSec + BitVec.ofNat 64 br.sectorDeg).toNat ≤ nSecBv.toNat
                            dsimp only [br] at *; omega
                          · have hkl' : k < (b + 1#64).toNat := hkl
                            by_cases hkeq : k = b.toNat
                            · subst hkeq
                              exact ⟨hBidEq, hSaLt, hSbLt, hSabNe, hV0Lt, hV1Lt, hUaNz, hUbNz,
                                hFlOk, hTloB, hThiB, hTlt, by rw [hSfEq, hCurEq], hSdGe,
                                by dsimp only [br] at *; omega⟩
                            · exact hPrev k hk (by omega)
                  · intro JFl hJFl
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hne7
                          exact fail6_iff_qs fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2.2.1 with
                              h7 | h15
                            · exact hne7 h7
                            · exact hc h15
                      · ftactic => exact ⟨rfl, Or.inr hc⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hbEq : b.toNat = branches.length := by omega
              have hne : curSec.toNat ≠ nSecBv.toNat := fun h => hc (BitVec.eq_of_toNat_eq h)
              exact fail6_iff_qs fun hOk => by
                have hTot := hOk.2.2.2.2.2.2.2.2.2.1
                rw [← hbEq, ← hCurEq] at hTot; exact hne hTot
          · ftactic =>
              have hbEq : b.toNat = branches.length := by omega
              have hTotEq : qssiSectorPrefixSum branches branches.length = nSecBv.toNat := by
                have hn := congrArg BitVec.toNat hc
                rw [← hbEq, ← hCurEq]; exact hn
              apply wp_call_of_spec; apply hVerts
              dsimp only [vals, Arg.val, brepQssiCheckVertsSpec]
              refine ⟨verts, branches, hArrV, hArrB, hNV, hNB, ?_⟩
              intro rc hrc hiff
              exact hQ rc hrc ⟨fun h1 =>
                ⟨hVPos, hVLe, hBPos, hBLe, hSGe2, hSLe, hSecGe2, hSecLe,
                 fun k hk => hPrev k hk (by omega), hTotEq, hiff.mp h1⟩,
                fun hOk => hiff.mpr hOk.2.2.2.2.2.2.2.2.2.2⟩

#assert_std3 brep_qssi_check_branches_wp

/-! ## 7. `brep_qssi_check_one_branch_sectors_wp` (`6`) -/

private def QssiSecEntryOk (s : QssiSectorModel) (bid nC nF : Nat) : Prop :=
  s.branchId = bid ∧ s.faceId < nF ∧
  s.cellCw < nC ∧ s.cellCcw < nC ∧ s.cellCw ≠ s.cellCcw ∧
  s.orientBit ≤ 1 ∧ (s.flags = qssiSecActiveFlag ∨ s.flags = qssiSecTangentFlags) ∧
  qssiSectorJetValid s

private def QssiSecPairOk (s1 s2 : QssiSectorModel) : Prop :=
  qssiSectorJetLt s1 s2 ∧ s1.cellCcw = s2.cellCw

public theorem brep_qssi_check_one_branch_sectors_wp (Γ : Env)
    (hJet : Γ.Has "brep_qssi_sector_jet_lt" brepQssiSectorJetLtSpec) :
    ∀ xs m Q X, brepQssiCheckOneBranchSectorsSpec xs m Q X →
      Func.wp Γ brep_qssi_check_one_branch_sectors.body xs m Q X := by
  dsimp [brep_qssi_check_one_branch_sectors]
  rintro ⟨secPtr, sfBv, sdBv, bidBv, nCBv, nFBv, ⟨⟩⟩ m Q X
    ⟨sectors, hArrSec, hSecMaxLen, hRangeLe, hQ⟩
  have hLenSec := hArrSec.1
  have h0N : (0 : BitVec 64).toNat = 0 := rfl
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  have hMaxSecN : (16384 : BitVec 64).toNat = 16384 := rfl
  have hMaxCN : (4096 : BitVec 64).toNat = 4096 := rfl
  have hMaxFN : (16384 : BitVec 64).toNat = 16384 := rfl
  unfold Func.wp brep_qssi_check_one_branch_sectors_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_qs fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_qs fun hOk => by have := hOk.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.2.2.1; unfold qssiMaxCells at this; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nFBv.toNat = 0 := by
          have hn := congrArg BitVec.toNat hc; rwa [h0N] at hn
        exact fail6_iff_qs fun hOk => by have := hOk.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_qs fun hOk => by
          have := hOk.2.2.2.2.2.2.2.1; unfold qssiMaxFaces at this; omega
    ftactic =>
      rename_i _ _ _ hFne0
      have hSdGe2 : 2 ≤ sdBv.toNat := by omega
      have hSdLe : sdBv.toNat ≤ qssiMaxSectors := by unfold qssiMaxSectors; omega
      have hCGe2 : 2 ≤ nCBv.toNat := by omega
      have hCLe : nCBv.toNat ≤ qssiMaxCells := by unfold qssiMaxCells; omega
      have hFPos : 1 ≤ nFBv.toNat := Classical.byContradiction fun h0 =>
        hFne0 (BitVec.eq_of_toNat_eq (by rw [h0N]; omega))
      have hFLe : nFBv.toNat ≤ qssiMaxFaces := by unfold qssiMaxFaces; omega
      floop_inv
        (inv := fun (k, ()) ml =>
          ml = m ∧ k.toNat ≤ sdBv.toNat ∧
          (∀ (j : Nat) (_ : j < sdBv.toNat) (hidx : sfBv.toNat + j < sectors.length),
            j < k.toNat → QssiSecEntryOk (sectors[sfBv.toNat + j]'hidx) bidBv.toNat
              nCBv.toNat nFBv.toNat) ∧
          (∀ (j : Nat) (_ : j + 1 < sdBv.toNat) (hidx1 : sfBv.toNat + j < sectors.length)
            (hidx2 : sfBv.toNat + j + 1 < sectors.length),
            j + 1 < k.toNat → QssiSecPairOk (sectors[sfBv.toNat + j]'hidx1)
              (sectors[sfBv.toNat + j + 1]'hidx2)))
        (μ := fun (k, ()) => sdBv.toNat - k.toNat)
      · fjump
        exact ⟨rfl, by omega, fun _ _ _ hj => by omega, fun _ _ _ _ hj => by omega⟩
      · rename_i ih hkLe hPrevS hPrevStep
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < sdBv.toNat := by omega
              have hk1Nat := bv64_add1_toNat_qs (x := k) (by omega)
              have hIdxNat : (sfBv + k).toNat = sfBv.toNat + k.toNat := by
                rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
              have hIdxLt : sfBv.toNat + k.toNat < sectors.length := by omega
              have hS := sectorArr_at_idx hArrSec (sfBv + k) hIdxNat hIdxLt
              let s := sectors[sfBv.toNat + k.toNat]'hIdxLt
              have hBid32 := hS.1; have hFid32 := hS.2.1; have hCw32 := hS.2.2.1
              have hCcw32 := hS.2.2.2.1; have hOri32 := hS.2.2.2.2.1
              have hTxR := hS.2.2.2.2.2.1; have hTyR := hS.2.2.2.2.2.2.1
              have hKpR := hS.2.2.2.2.2.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load64_qs hS.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : s.branchId ≠ bidBv.toNat := fun h =>
                      hc ((zext32_eq_bv_iff_qs hBid32).mpr h)
                    exact fail6_iff_qs fun hOk =>
                      hne (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).1
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have heq := (zext32_eq_iff_qs hCw32 hCcw32).mp hc
                    exact fail6_iff_qs fun hOk =>
                      (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.1 heq
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_qs fun hOk => by
                      have := (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.1; omega
                ftactic =>
                  rename_i hBidEqB hFidLtB hCwLtB hCcwLtB hCwNeB
                  have hBidEq : s.branchId = bidBv.toNat := (zext32_eq_bv_iff_qs hBid32).mp hBidEqB
                  have hFidLt : s.faceId < nFBv.toNat := by dsimp only [s]; omega
                  have hCwLt : s.cellCw < nCBv.toNat := by dsimp only [s]; omega
                  have hCcwLt : s.cellCcw < nCBv.toNat := by dsimp only [s]; omega
                  have hCwNe : s.cellCw ≠ s.cellCcw := fun h =>
                    hCwNeB ((zext32_eq_iff_qs hCw32 hCcw32).mpr h)
                  have hOriLe : s.orientBit ≤ 1 := by dsimp only [s]; omega
                  clear hBid32 hFid32 hCcw32 hOri32 hBidEqB hFidLtB hCwLtB hCcwLtB hCwNeB
                  apply wp_join_group (ts := [])
                    (P := fun _ ml => m = ml ∧
                      (s.flags = qssiSecActiveFlag ∨ s.flags = qssiSecTangentFlags))
                  · rintro _JFl ⟨⟩ ml ⟨rfl, hFlOk⟩
                    dsimp only [Blocks.get]
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hTxR hc
                          exact fail6_iff_qs fun hOk =>
                            hnb (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hTyR hc
                          exact fail6_iff_qs fun hOk =>
                            hnb (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hnb := bv64_shift_gt_1m_qs hKpR hc
                          exact fail6_iff_qs fun hOk =>
                            hnb (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.2.2.1
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have ⟨hx0Bv, hy0Bv⟩ := (bv64_or_eq_zero_iff_qs _ _).mp hc
                          have hx0 := (bv64_ofInt_eq_zero_iff_qs hTxR).mp hx0Bv
                          have hy0 := (bv64_ofInt_eq_zero_iff_qs hTyR).mp hy0Bv
                          exact fail6_iff_qs fun hOk => by
                            have hnz :=
                              (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.2.1.2.2.2
                            rcases hnz with h | h <;> omega
                      ftactic =>
                        rename_i hTxHc hTyHc hKpHc
                        have hTxB := bv64_shift_not_gt_1m_qs hTxR hTxHc
                        have hTyB := bv64_shift_not_gt_1m_qs hTyR hTyHc
                        have hKpB := bv64_shift_not_gt_1m_qs hKpR hKpHc
                        have hNz : s.tx ≠ 0 ∨ s.ty ≠ 0 := by
                          by_cases hx0 : s.tx = 0
                          · right; intro hy0; apply hc
                            exact (bv64_or_eq_zero_iff_qs _ _).mpr
                              ⟨(bv64_ofInt_eq_zero_iff_qs hTxR).mpr hx0,
                               (bv64_ofInt_eq_zero_iff_qs hTyR).mpr hy0⟩
                          · exact Or.inl hx0
                        have hJetOk : qssiSectorJetValid s := ⟨hTxB, hTyB, hKpB, hNz⟩
                        have hEntryOk : QssiSecEntryOk s bidBv.toNat nCBv.toNat nFBv.toNat :=
                          ⟨hBidEq, hFidLt, hCwLt, hCcwLt, hCwNe, hOriLe, hFlOk, hJetOk⟩
                        clear hTxR hTyR hKpR hTxHc hTyHc hKpHc hTxB hTyB hKpB hNz
                          hBidEq hFidLt hCwLt hCcwLt hCwNe hOriLe hFlOk
                        apply wp_join_group (ts := [])
                          (P := fun _ ml => m = ml ∧
                            ∀ (_ : 0 < k.toNat)
                              (hidxP : sfBv.toNat + (k.toNat - 1) < sectors.length),
                              QssiSecPairOk (sectors[sfBv.toNat + (k.toNat - 1)]'hidxP) s)
                        · rintro _JStep ⟨⟩ ml ⟨rfl, hStepOk⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                change sdBv.toNat - (k + 1#64).toNat <
                                  sdBv.toNat - k.toNat; omega
                            · ftactic =>
                                refine ⟨rfl, by change (k + 1#64).toNat ≤ sdBv.toNat; omega,
                                  fun j hj hidxj hjl => ?_,
                                  fun j hjn hidx1 hidx2 hjl => ?_⟩
                                · have hjl' : j < (k + 1#64).toNat := hjl
                                  by_cases hjeq : j = k.toNat
                                  · subst hjeq; exact hEntryOk
                                  · exact hPrevS j hj hidxj (by omega)
                                · have hjl' : j + 1 < (k + 1#64).toNat := hjl
                                  by_cases hjeq : j + 1 = k.toNat
                                  · have hjEq : j = k.toNat - 1 := by omega
                                    have hres := hStepOk (by omega) (by omega)
                                    have h1 : sectors[sfBv.toNat + j]'hidx1 =
                                        sectors[sfBv.toNat + (k.toNat - 1)]'(by omega) := by
                                      simp [hjEq]
                                    have h2 : sectors[sfBv.toNat + j + 1]'hidx2 = s := by
                                      have : sfBv.toNat + j + 1 = sfBv.toNat + k.toNat := by omega
                                      simp [s, this]
                                    rw [h1, h2]; exact hres
                                  · exact hPrevStep j hjn hidx1 hidx2 (by omega)
                        · intro JStep hJStep
                          clear hEntryOk
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hkPos : 0 < k.toNat := by omega
                                have h1p : (1#64 : BitVec 64).toNat = 1 := rfl
                                have hPrvNat : (sfBv + k - 1#64).toNat =
                                    sfBv.toNat + (k.toNat - 1) := by
                                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                                    (by rw [hIdxNat, h1p]; omega)), hIdxNat, h1p]
                                  omega
                                have hPrvLt : sfBv.toNat + (k.toNat - 1) < sectors.length := by
                                  omega
                                have hSp := sectorArr_at_idx hArrSec (sfBv + k - 1#64)
                                  hPrvNat hPrvLt
                                let sp := sectors[sfBv.toNat + (k.toNat - 1)]'hPrvLt
                                have hSpCcw32 := hSp.2.2.2.1
                                have hSpJet :=
                                  (hPrevS (k.toNat - 1) (by omega) hPrvLt (by omega)).2.2.2.2.2.2.2
                                apply wp_call_of_spec; apply hJet
                                dsimp only [vals, Arg.val, brepQssiSectorJetLtSpec]
                                refine ⟨sp, s, hSp, hS, hSpJet, hJetOk, ?_⟩
                                intro rc hrc hiff
                                clear hArrSec hPrevS hPrevStep ih hSpJet hJetOk hS
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      have hNotLt : ¬ qssiSectorJetLt sp s := fun h =>
                                        hc (hiff.mpr h)
                                      exact fail6_iff_qs fun hOk => by
                                        have h1 := ((hOk.2.2.2.2.2.2.2.2.1 (k.toNat - 1)
                                          (by omega) hPrvLt).2.2.2.2.2.2.2.2
                                          (by omega) (by omega)).1
                                        have hEqIdx :
                                            sfBv.toNat + (k.toNat - 1) + 1 =
                                              sfBv.toNat + k.toNat := by omega
                                        have hS2 :
                                            sectors[sfBv.toNat + (k.toNat - 1) + 1]'(by omega) =
                                              s := by simp [s, hEqIdx]
                                        rw [hS2] at h1; exact hNotLt h1
                                  ftactic =>
                                    have hJetLt : qssiSectorJetLt sp s := hiff.mp hc
                                    sym =>
                                      ftactic =>
                                        apply wp_load32_qs hSp.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                                      fsteps_nogrp
                                      · ftactic => exact Or.inr rfl
                                      · ftactic =>
                                          have hne : sp.cellCcw ≠ s.cellCw := fun h =>
                                            hc ((zext32_eq_iff_qs hSpCcw32 hCw32).mpr h)
                                          exact fail6_iff_qs fun hOk => by
                                            have h1 := ((hOk.2.2.2.2.2.2.2.2.1 (k.toNat - 1)
                                              (by omega) hPrvLt).2.2.2.2.2.2.2.2
                                              (by omega) (by omega)).2
                                            have hEqIdx :
                                                sfBv.toNat + (k.toNat - 1) + 1 =
                                                  sfBv.toNat + k.toNat := by omega
                                            have hS2 :
                                                sectors[sfBv.toNat + (k.toNat - 1) + 1]'(by omega) =
                                                  s := by simp [s, hEqIdx]
                                            rw [hS2] at h1; exact hne h1
                                      · ftactic =>
                                          have hCcwEq : sp.cellCcw = s.cellCw :=
                                            (zext32_eq_iff_qs hSpCcw32 hCw32).mp hc
                                          exact ⟨rfl, fun _ _ => ⟨hJetLt, hCcwEq⟩⟩
                            · ftactic =>
                                exact ⟨rfl, fun hkPos _ => by omega⟩
                  · intro JFl hJFl
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          rename_i hne1
                          exact fail6_iff_qs fun hOk => by
                            rcases (hOk.2.2.2.2.2.2.2.2.1 k.toNat hkLt hIdxLt).2.2.2.2.2.2.1 with
                              h1 | h3
                            · exact hne1 h1
                            · exact hc h3
                      · ftactic => exact ⟨rfl, Or.inr hc⟩
                      · ftactic => exact ⟨rfl, Or.inl hc⟩
          · ftactic =>
              have hkEq : k.toNat = sdBv.toNat := by omega
              have hLastNat : (sfBv + sdBv - 1#64).toNat = sfBv.toNat + sdBv.toNat - 1 := by
                have h1p : (1#64 : BitVec 64).toNat = 1 := rfl
                have hadd : (sfBv + sdBv).toNat = sfBv.toNat + sdBv.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hadd, h1p]; omega)),
                  hadd, h1p]
              have hLastLt : sfBv.toNat + sdBv.toNat - 1 < sectors.length := by omega
              have hFirstLt : sfBv.toNat < sectors.length := by omega
              have hSL := sectorArr_at_idx hArrSec (sfBv + sdBv - 1#64) hLastNat hLastLt
              have hSF := sectorArr_at_idx hArrSec sfBv rfl hFirstLt
              have hLCcw32 := hSL.2.2.2.1
              have hFCw32 := hSF.2.2.1
              sym =>
                ftactic => apply wp_load32_qs hSL.2.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                ftactic => apply wp_load32_qs hSF.2.2.2.2.2.2.2.2.2.2.2.2.1
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hne : (sectors[sfBv.toNat + sdBv.toNat - 1]'hLastLt).cellCcw ≠
                        (sectors[sfBv.toNat]'hFirstLt).cellCw := fun h =>
                      hc ((zext32_eq_iff_qs hLCcw32 hFCw32).mpr h)
                    exact fail6_iff_qs fun hOk => hne (hOk.2.2.2.2.2.2.2.2.2 hLastLt hFirstLt)
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hWrapEq : (sectors[sfBv.toNat + sdBv.toNat - 1]'hLastLt).cellCcw =
                        (sectors[sfBv.toNat]'hFirstLt).cellCw :=
                      (zext32_eq_iff_qs hLCcw32 hFCw32).mp hc
                    exact ⟨fun _ => ⟨hSdGe2, hSdLe, hRangeLe, hSecMaxLen, hCGe2, hCLe,
                      hFPos, hFLe,
                      fun j hj hidx =>
                        let h1 := hPrevS j hj hidx (by omega)
                        ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, h1.2.2.2.2.1, h1.2.2.2.2.2.1,
                         h1.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2,
                         fun hjn hidx2 => hPrevStep j hjn hidx hidx2 (by omega)⟩,
                      fun _ _ => hWrapEq⟩, fun _ => rfl⟩

#assert_std3 brep_qssi_check_one_branch_sectors_wp

end LeanQbe.T.Examples.BRep.Proofs
