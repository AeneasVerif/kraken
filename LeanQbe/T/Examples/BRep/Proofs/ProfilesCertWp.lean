/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ProfilesCert
public import LeanQbe.T.Examples.BRep.Spec.ProfilesCert
public import LeanQbe.T.Examples.BRep.Proofs.ProfilesCertMath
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
import Init.Omega

/-!
# FrameCalc V2.8 WP Proofs & Closed `QbeUnit` for Phase-2 `ProfilesCert`
  (`BRep/Proofs/ProfilesCertWp.lean`)

Complete `<= std3`, `0 sorry`, `0` externs, `0` `maxHeartbeats` overrides verification of all `9`
pure-GPR C0 functions in `BRep/Src/ProfilesCert.lean`:
* `brep_prof_basis3_bounded_wp` & `brep_prof_basis3_det_wp`
* `brep_prof_basis3_householder_ok_wp` & `brep_prof_basis3_restore_ok_wp`
* `brep_prof_check_arc2d_exact_wp`
* `brep_prof_check_revolve_bounds_wp`
* `brep_prof_check_mirror_det_flip_wp`
* `brep_toponame_edge_key_cmp_wp`
* `brep_toponame_check_edge_lineage_wp`
* Closed `brepProfilesCertEnv`, `brepProfilesCertSegCert`, `brepProfilesCertMod_ok`, and
  `brepProfilesCertUnit : QbeUnit` (dual-arch `Amd64` + `Arm64` `Realization byteSem`-ready!).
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
open LeanQbe.T.Examples.BRep.Src.ProfilesCert
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Load, BitVec & Range-Check Bridge Lemmas -/

private theorem wp_load32_prof {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem wp_load64_prof {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

private theorem bv32_zext64_toNat_prof (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

private theorem bv64_ofNat_toNat_prof {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

private theorem bv64_add1_toNat_prof {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

private theorem bv64_mul8_eq_prof (base i : BitVec 64) :
    base + i * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul16_eq_prof (base i : BitVec 64) :
    base + i * (16 : BitVec 64) = base + BitVec.ofNat 64 (16 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_mul32_eq_prof (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

private theorem bv64_ofInt_toInt_prof {v : Int} (hv : profInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt]
  unfold profInI64Range at hv
  rw [Int.bmod_def]
  omega

private theorem bv64_ofInt_eq_iff_prof {a b : Int}
    (ha : profInI64Range a) (hb : profInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h
    have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_prof ha, bv64_ofInt_toInt_prof hb] at hi
    exact hi
  · intro h; subst h; rfl

private theorem bv64_ofInt_add_prof (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

private theorem bv64_ofInt_sub_prof (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]
  omega

private theorem bv64_ofInt_mul_prof (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

private theorem bv64_sle0_true_prof {v : Int} (hv : profInI64Range v)
    (h : (BitVec.ofInt 64 v).sle 0#64 = true) : v ≤ 0 := by
  rw [BitVec.sle_eq_decide] at h
  have hle : (BitVec.ofInt 64 v).toInt ≤ (0#64 : BitVec 64).toInt := of_decide_eq_true h
  rw [bv64_ofInt_toInt_prof hv] at hle
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  omega

private theorem bv64_sle0_false_prof {v : Int} (hv : profInI64Range v)
    (h : (BitVec.ofInt 64 v).sle 0#64 = false) : 0 < v := by
  rw [BitVec.sle_eq_decide] at h
  have hgt : ¬ (BitVec.ofInt 64 v).toInt ≤ (0#64 : BitVec 64).toInt := of_decide_eq_false h
  rw [bv64_ofInt_toInt_prof hv] at hgt
  have h0 : (0#64 : BitVec 64).toInt = 0 := rfl
  omega

private theorem bv64_ofInt_toNat_int_prof {v : Int} (hv : profInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 : (BitVec.ofInt 64 v).toInt = v := bv64_ofInt_toInt_prof hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  unfold profInI64Range at hv
  split at h1 <;> split <;> omega

private theorem bv64_toNat_le_iff_prof {v : Int} (hv : profInI64Range v)
    {B : Nat} (hB : B < 2 ^ 62) :
    (BitVec.ofInt 64 v).toNat ≤ B ↔ (0 ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_prof hv
  unfold profInI64Range at hv
  split at h <;> omega

private theorem bv64_shift_le_iff_prof {v : Int} (hv : profInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_prof hv
  unfold profInI64Range at hv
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

private theorem bv64_shift_not_gt_4096 {v : Int} (hv : profInI64Range v)
    (h : ¬ BitVec.toNat (8192 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (4096 : BitVec 64)) % 2 ^ 64) :
    -profMirrorCoordBound ≤ v ∧ v ≤ profMirrorCoordBound := by
  have h4 : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have h8 : BitVec.toNat (8192 : BitVec 64) = 8192 := rfl
  rw [h4, h8] at h
  exact (bv64_shift_le_iff_prof hv (B := 4096) (by omega)).mp (by omega)

private theorem bv64_shift_gt_4096 {v : Int} (hv : profInI64Range v)
    (h : BitVec.toNat (8192 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (4096 : BitVec 64)) % 2 ^ 64) :
    ¬ (-profMirrorCoordBound ≤ v ∧ v ≤ profMirrorCoordBound) := by
  have h4 : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have h8 : BitVec.toNat (8192 : BitVec 64) = 8192 := rfl
  rw [h4, h8] at h
  intro hb
  have hle := (bv64_shift_le_iff_prof hv (B := 4096) (by omega)).mpr hb
  omega

private theorem bv64_shift_not_gt_1m {v : Int} (hv : profInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    -1048576 ≤ v ∧ v ≤ 1048576 := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_prof hv (B := 1048576) (by omega)).mp (by omega)

private theorem bv64_shift_gt_1m {v : Int} (hv : profInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ (-1048576 ≤ v ∧ v ≤ 1048576) := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  intro hb
  have hle := (bv64_shift_le_iff_prof hv (B := 1048576) (by omega)).mpr hb
  omega

private theorem bv64_or_eq_zero_iff_prof (x y : BitVec 64) :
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

private theorem bv64_sub_eq_zero_iff_prof (a b : BitVec 64) :
    a - b = 0#64 ↔ a = b := by
  constructor
  · intro h
    have h1 := congrArg (· + b) h
    simpa [BitVec.sub_add_cancel, BitVec.zero_add] using h1
  · intro h; subst h; exact BitVec.sub_self a

private theorem bv64_ofInt_eq_zero_iff_prof {v : Int} (hv : profInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]
  exact bv64_ofInt_eq_iff_prof hv (by unfold profInI64Range; omega)

private theorem bv64_ofInt_sub_or_zero_iff_prof {r0 r1 z0 z1 : Int}
    (hr0 : profInI64Range r0) (hr1 : profInI64Range r1)
    (hz0 : profInI64Range z0) (hz1 : profInI64Range z1) :
    ((BitVec.ofInt 64 r0 - BitVec.ofInt 64 r1) |||
      (BitVec.ofInt 64 z0 - BitVec.ofInt 64 z1)) = 0#64 ↔ (r0 = r1 ∧ z0 = z1) := by
  rw [bv64_or_eq_zero_iff_prof, bv64_sub_eq_zero_iff_prof, bv64_sub_eq_zero_iff_prof,
    bv64_ofInt_eq_iff_prof hr0 hr1, bv64_ofInt_eq_iff_prof hz0 hz1]

private theorem profBasis3Bounded_iff_coords (b : ProfBasis3) :
    profBasis3Bounded b ↔
      ∀ (i : Nat), i < 9 →
        -profMirrorCoordBound ≤ profBasis3Coord b i ∧
        profBasis3Coord b i ≤ profMirrorCoordBound := by
  constructor
  · rintro ⟨⟨h0, h1, h2, h3, h4, h5⟩, ⟨h6, h7, h8, h9, h10, h11⟩,
      ⟨h12, h13, h14, h15, h16, h17⟩⟩ i hi
    match i with
    | 0 => exact ⟨h0, h1⟩
    | 1 => exact ⟨h2, h3⟩
    | 2 => exact ⟨h4, h5⟩
    | 3 => exact ⟨h6, h7⟩
    | 4 => exact ⟨h8, h9⟩
    | 5 => exact ⟨h10, h11⟩
    | 6 => exact ⟨h12, h13⟩
    | 7 => exact ⟨h14, h15⟩
    | 8 => exact ⟨h16, h17⟩
    | _ + 9 => omega
  · intro h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    have h3 := h 3 (by omega); have h4 := h 4 (by omega); have h5 := h 5 (by omega)
    have h6 := h 6 (by omega); have h7 := h 7 (by omega); have h8 := h 8 (by omega)
    exact ⟨⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2⟩,
      ⟨h3.1, h3.2, h4.1, h4.2, h5.1, h5.2⟩,
      ⟨h6.1, h6.2, h7.1, h7.2, h8.1, h8.2⟩⟩

private theorem filter_take_succ_len_prof {α : Type} (p : α → Bool) (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    ((xs.take (i + 1)).filter p).length =
      ((xs.take i).filter p).length + (if p (xs[i]'hi) then 1 else 0) := by
  rw [List.take_succ_eq_append_getElem hi, List.filter_append, List.length_append]
  cases hp : p (xs[i]'hi) <;> simp [hp]

private theorem fail6_iff_prof {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

/-! ## 2. Helper WPs: `brep_prof_basis3_bounded_wp` & `brep_prof_basis3_det_wp` -/

public theorem brep_prof_basis3_bounded_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3BoundedSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_bounded.body xs m Q X := by
  dsimp [brep_prof_basis3_bounded]
  rintro ⟨bPtr, ⟨⟩⟩ m Q X ⟨b, hB, hQ⟩
  unfold Func.wp brep_prof_basis3_bounded_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (i, ()) ml =>
          ml = m ∧ i.toNat ≤ 9 ∧
          ∀ (k : Nat), k < i.toNat →
            -profMirrorCoordBound ≤ profBasis3Coord b k ∧
            profBasis3Coord b k ≤ profMirrorCoordBound)
        (μ := fun (i, ()) => 9 - i.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by omega, fun k hk => by omega⟩
      · rename_i ih hiLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < 9 := by
                have hlt : i.toNat < (9 : BitVec 64).toNat := by assumption
                have h9 : (9 : BitVec 64).toNat = 9 := rfl; omega
              have hi1Nat := bv64_add1_toNat_prof (x := i) (by omega)
              have ⟨hRng, hLd⟩ := hB i.toNat hiLt
              have hLd' : loadVal m i64 (bPtr + i * (8 : BitVec 64)) =
                  some (BitVec.ofInt 64 (profBasis3Coord b i.toNat)) := by
                rw [bv64_mul8_eq_prof]; exact hLd
              apply wp_load64_prof hLd'
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hNotBnd := bv64_shift_gt_4096 hRng (by assumption)
                    exact ⟨fun h01 => absurd h01 (by decide),
                      fun hAll => False.elim (hNotBnd
                        ((profBasis3Bounded_iff_coords b).mp hAll i.toNat hiLt))⟩
                · ftactic =>
                    change 9 - (i + 1#64).toNat < 9 - i.toNat; omega
                · ftactic =>
                    have hCur := bv64_shift_not_gt_4096 hRng (by assumption)
                    refine ⟨rfl, by change (i + 1#64).toNat ≤ 9; omega, fun k hk => ?_⟩
                    change k < (i + 1#64).toNat at hk
                    by_cases hkeq : k = i.toNat
                    · subst hkeq; exact hCur
                    · exact hPrev k (by omega)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi9 : i.toNat = 9 := by
                have hge : ¬ i.toNat < (9 : BitVec 64).toNat := by assumption
                have h9 : (9 : BitVec 64).toNat = 9 := rfl; omega
              exact ⟨fun _ => (profBasis3Bounded_iff_coords b).mpr fun k hk => hPrev k (by omega),
                fun _ => rfl⟩

#assert_std3 brep_prof_basis3_bounded_wp

private theorem profBasis3_load_at {p : BitVec 64} {b : ProfBasis3} {m : Mem 64}
    (hB : ProfBasis3At p b m) (k : Nat) (hk : k < 9) :
    loadVal m i64 (p + BitVec.ofNat 64 k * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Coord b k)) := by
  have hk64 := bv64_ofNat_toNat_prof (n := k) (by omega)
  rw [bv64_mul8_eq_prof, hk64]
  exact (hB k hk).2

public theorem brep_prof_basis3_det_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3DetSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_det.body xs m Q X := by
  dsimp [brep_prof_basis3_det]
  rintro ⟨bPtr, ⟨⟩⟩ m Q X ⟨b, hB, _, hQ⟩
  have l0 := profBasis3_load_at hB 0 (by omega)
  have l1 := profBasis3_load_at hB 1 (by omega)
  have l2 := profBasis3_load_at hB 2 (by omega)
  have l3 := profBasis3_load_at hB 3 (by omega)
  have l4 := profBasis3_load_at hB 4 (by omega)
  have l5 := profBasis3_load_at hB 5 (by omega)
  have l6 := profBasis3_load_at hB 6 (by omega)
  have l7 := profBasis3_load_at hB 7 (by omega)
  have l8 := profBasis3_load_at hB 8 (by omega)
  dsimp only [profBasis3Coord] at l0 l1 l2 l3 l4 l5 l6 l7 l8
  unfold Func.wp brep_prof_basis3_det_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l0; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l1; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l2; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l3; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l4; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l5; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l6; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l7; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof l8; sym => fsteps_nogrp; ftactic =>
  have hDet :
      BitVec.ofInt 64 b.u.x *
          (BitVec.ofInt 64 b.v.y * BitVec.ofInt 64 b.w.z -
            BitVec.ofInt 64 b.v.z * BitVec.ofInt 64 b.w.y) -
        BitVec.ofInt 64 b.u.y *
          (BitVec.ofInt 64 b.v.x * BitVec.ofInt 64 b.w.z -
            BitVec.ofInt 64 b.v.z * BitVec.ofInt 64 b.w.x) +
        BitVec.ofInt 64 b.u.z *
          (BitVec.ofInt 64 b.v.x * BitVec.ofInt 64 b.w.y -
            BitVec.ofInt 64 b.v.y * BitVec.ofInt 64 b.w.x) =
      BitVec.ofInt 64 (profBasis3Det b) := by
    unfold profBasis3Det
    simp only [bv64_ofInt_mul_prof, bv64_ofInt_sub_prof, bv64_ofInt_add_prof]
  simpa [hDet] using hQ

#assert_std3 brep_prof_basis3_det_wp

/-! ## 2b. Householder Reflection & Signed-Permutation Restoration Helper WPs -/

private theorem profBasis3_vec_bounded {b : ProfBasis3} (hb : profBasis3Bounded b)
    (k : Nat) (hk : k < 3) : profVec3Bounded (profBasis3Vec b k) := by
  match k with
  | 0 => exact hb.1
  | 1 => exact hb.2.1
  | 2 => exact hb.2.2
  | _ + 3 => omega

private theorem profBasis3_vec_loads {p : BitVec 64} {b : ProfBasis3} {m : Mem 64}
    (hB : ProfBasis3At p b m) (k : BitVec 64) (hk : k.toNat < 3) :
    let off := k * (3 : BitVec 64)
    loadVal m i64 (p + off * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Vec b k.toNat).x) ∧
    loadVal m i64 (p + (off + 1#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Vec b k.toNat).y) ∧
    loadVal m i64 (p + (off + 2#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profBasis3Vec b k.toNat).z) := by
  dsimp only
  have hoff : (k * (3 : BitVec 64)).toNat = 3 * k.toNat := by
    rw [BitVec.toNat_mul, show (3 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mul_comm]
  have hoff1 : (k * (3 : BitVec 64) + 1#64).toNat = 3 * k.toNat + 1 := by
    rw [BitVec.toNat_add, hoff, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hoff2 : (k * (3 : BitVec 64) + 2#64).toNat = 3 * k.toNat + 2 := by
    rw [BitVec.toNat_add, hoff, show (2#64 : BitVec 64).toNat = 2 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [bv64_mul8_eq_prof, bv64_mul8_eq_prof, bv64_mul8_eq_prof, hoff, hoff1, hoff2]
  have h0 := (hB (3 * k.toNat) (by omega)).2
  have h1 := (hB (3 * k.toNat + 1) (by omega)).2
  have h2 := (hB (3 * k.toNat + 2) (by omega)).2
  match hkv : k.toNat with
  | 0 =>
    rw [hkv] at h0 h1 h2
    exact ⟨by simpa [profBasis3Vec, profBasis3Coord] using h0,
      by simpa [profBasis3Vec, profBasis3Coord] using h1,
      by simpa [profBasis3Vec, profBasis3Coord] using h2⟩
  | 1 =>
    rw [hkv] at h0 h1 h2
    exact ⟨by simpa [profBasis3Vec, profBasis3Coord] using h0,
      by simpa [profBasis3Vec, profBasis3Coord] using h1,
      by simpa [profBasis3Vec, profBasis3Coord] using h2⟩
  | 2 =>
    rw [hkv] at h0 h1 h2
    exact ⟨by simpa [profBasis3Vec, profBasis3Coord] using h0,
      by simpa [profBasis3Vec, profBasis3Coord] using h1,
      by simpa [profBasis3Vec, profBasis3Coord] using h2⟩
  | _ + 3 => omega

private theorem bv64_householder_eq_iff (n2 nv ni vi ri : Int)
    (hlhs : profInI64Range (n2 * ri)) (hrhs : profInI64Range (n2 * vi - 2 * nv * ni)) :
    (BitVec.ofInt 64 n2 * BitVec.ofInt 64 ri =
      BitVec.ofInt 64 n2 * BitVec.ofInt 64 vi -
        (2#64 * BitVec.ofInt 64 nv) * BitVec.ofInt 64 ni) ↔
      n2 * ri = n2 * vi - 2 * nv * ni := by
  have h2 : (2#64 : BitVec 64) = BitVec.ofInt 64 2 := rfl
  rw [h2, bv64_ofInt_mul_prof, bv64_ofInt_mul_prof, bv64_ofInt_mul_prof, bv64_ofInt_mul_prof,
    bv64_ofInt_sub_prof, bv64_ofInt_eq_iff_prof hlhs hrhs]

private theorem profBasis3HouseholderEq_iff_vecs (n : ProfVec3) (inB rawB : ProfBasis3) :
    profBasis3HouseholderEq n inB rawB ↔
      ∀ (j : Nat), j < 3 →
        profVec3HouseholderEq n (profBasis3Vec inB j) (profBasis3Vec rawB j) := by
  constructor
  · rintro ⟨hu, hv, hw⟩ j hj
    match j with
    | 0 => exact hu
    | 1 => exact hv
    | 2 => exact hw
    | _ + 3 => omega
  · intro h
    exact ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega)⟩

public theorem brep_prof_basis3_householder_ok_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3HouseholderOkSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_householder_ok.body xs m Q X := by
  dsimp [brep_prof_basis3_householder_ok]
  rintro ⟨mPtr, ⟨⟩⟩ m Q X ⟨mc, hM, hnBnd, hInOk, hRawOk, hQ⟩
  rcases hM with ⟨_, _, _, _, _, lnx, lny, lnz, _, hInB, hRawB, _, _⟩
  unfold Func.wp brep_prof_basis3_householder_ok_body
  apply wp_load64_prof lnx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lny; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lnz
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (k, ()) ml =>
          ml = m ∧ k.toNat ≤ 3 ∧
          ∀ (j : Nat), j < k.toNat →
            profVec3HouseholderEq mc.normal
              (profBasis3Vec mc.inBasis j) (profBasis3Vec mc.rawBasis j))
        (μ := fun (k, ()) => 3 - k.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by omega, fun j hj => by omega⟩
      · rename_i ih hkLe hPrev
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < 3 := by
                have hlt : k.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              have hk1Nat := bv64_add1_toNat_prof (x := k) (by omega)
              have ⟨lvx, lvy, lvz⟩ := profBasis3_vec_loads hInB k hkLt
              have ⟨lrx, lry, lrz⟩ := profBasis3_vec_loads hRawB k hkLt
              let v := profBasis3Vec mc.inBasis k.toNat
              let r := profBasis3Vec mc.rawBasis k.toNat
              have hvBnd : profVec3Bounded v := profBasis3_vec_bounded hInOk k.toNat hkLt
              have hrBnd : profVec3Bounded r := profBasis3_vec_bounded hRawOk k.toNat hkLt
              have hTb := profHouseholder_terms_bounds hnBnd hvBnd hrBnd
              rcases hTb with ⟨_, hsrx, hsry, hsrz, hhsx, hhsy, hhsz⟩
              unfold profVec3Scale at hsrx hsry hsrz
              unfold profHouseholderScaled at hhsx hhsy hhsz
              dsimp only at hsrx hsry hsrz hhsx hhsy hhsz
              have hn2Eq :
                  BitVec.ofInt 64 mc.normal.x * BitVec.ofInt 64 mc.normal.x +
                    BitVec.ofInt 64 mc.normal.y * BitVec.ofInt 64 mc.normal.y +
                    BitVec.ofInt 64 mc.normal.z * BitVec.ofInt 64 mc.normal.z =
                    BitVec.ofInt 64 (profVec3NormSq mc.normal) := by
                unfold profVec3NormSq profVec3Dot
                simp only [bv64_ofInt_mul_prof, bv64_ofInt_add_prof]
              have hnvEq :
                  BitVec.ofInt 64 mc.normal.x * BitVec.ofInt 64 v.x +
                    BitVec.ofInt 64 mc.normal.y * BitVec.ofInt 64 v.y +
                    BitVec.ofInt 64 mc.normal.z * BitVec.ofInt 64 v.z =
                    BitVec.ofInt 64 (profVec3Dot mc.normal v) := by
                unfold profVec3Dot
                simp only [bv64_ofInt_mul_prof, bv64_ofInt_add_prof]
              apply wp_load64_prof lvx; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lvy; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lvz; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lrx; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lry; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lrz
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hne : profVec3NormSq mc.normal * r.x ≠
                        profVec3NormSq mc.normal * v.x -
                          2 * profVec3Dot mc.normal v * mc.normal.x := by
                      intro heq
                      have hbv := (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.x v.x r.x
                        (by unfold profInI64Range; omega)
                        (by unfold profInI64Range; omega)).mpr heq
                      rw [← hn2Eq, ← hnvEq] at hbv
                      exact (by assumption : _ ≠ _) hbv
                    exact ⟨fun h01 => absurd h01 (by decide), fun hAll => by
                      have hvec := (profBasis3HouseholderEq_iff_vecs mc.normal
                        mc.inBasis mc.rawBasis).mp hAll k.toNat hkLt
                      exact False.elim (hne (congrArg ProfVec3.x hvec))⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hne : profVec3NormSq mc.normal * r.y ≠
                        profVec3NormSq mc.normal * v.y -
                          2 * profVec3Dot mc.normal v * mc.normal.y := by
                      intro heq
                      have hbv := (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.y v.y r.y
                        (by unfold profInI64Range; omega)
                        (by unfold profInI64Range; omega)).mpr heq
                      rw [← hn2Eq, ← hnvEq] at hbv
                      exact (by assumption : _ ≠ _) hbv
                    exact ⟨fun h01 => absurd h01 (by decide), fun hAll => by
                      have hvec := (profBasis3HouseholderEq_iff_vecs mc.normal
                        mc.inBasis mc.rawBasis).mp hAll k.toNat hkLt
                      exact False.elim (hne (congrArg ProfVec3.y hvec))⟩
                · ftactic => exact Or.inl rfl
                · ftactic =>
                    have hne : profVec3NormSq mc.normal * r.z ≠
                        profVec3NormSq mc.normal * v.z -
                          2 * profVec3Dot mc.normal v * mc.normal.z := by
                      intro heq
                      have hbv := (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.z v.z r.z
                        (by unfold profInI64Range; omega)
                        (by unfold profInI64Range; omega)).mpr heq
                      rw [← hn2Eq, ← hnvEq] at hbv
                      exact (by assumption : _ ≠ _) hbv
                    exact ⟨fun h01 => absurd h01 (by decide), fun hAll => by
                      have hvec := (profBasis3HouseholderEq_iff_vecs mc.normal
                        mc.inBasis mc.rawBasis).mp hAll k.toNat hkLt
                      exact False.elim (hne (congrArg ProfVec3.z hvec))⟩
                · ftactic =>
                    change 3 - (k + 1#64).toNat < 3 - k.toNat; omega
                · ftactic =>
                    rename_i hEqX hEqY
                    have hx : profVec3NormSq mc.normal * r.x =
                        profVec3NormSq mc.normal * v.x -
                          2 * profVec3Dot mc.normal v * mc.normal.x := by
                      rw [hn2Eq, hnvEq] at hEqX
                      exact (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.x v.x r.x
                        (by unfold profInI64Range; omega)
                        (by unfold profInI64Range; omega)).mp hEqX
                    have hy : profVec3NormSq mc.normal * r.y =
                        profVec3NormSq mc.normal * v.y -
                          2 * profVec3Dot mc.normal v * mc.normal.y := by
                      rw [hn2Eq, hnvEq] at hEqY
                      exact (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.y v.y r.y
                        (by unfold profInI64Range; omega)
                        (by unfold profInI64Range; omega)).mp hEqY
                    have hz : profVec3NormSq mc.normal * r.z =
                        profVec3NormSq mc.normal * v.z -
                          2 * profVec3Dot mc.normal v * mc.normal.z := by
                      have hEqZ :
                          BitVec.ofInt 64 (profVec3NormSq mc.normal) * BitVec.ofInt 64 r.z =
                            BitVec.ofInt 64 (profVec3NormSq mc.normal) * BitVec.ofInt 64 v.z -
                              (2#64 * BitVec.ofInt 64 (profVec3Dot mc.normal v)) *
                                BitVec.ofInt 64 mc.normal.z := by
                        rw [← hn2Eq, ← hnvEq]; assumption
                      exact (bv64_householder_eq_iff (profVec3NormSq mc.normal)
                        (profVec3Dot mc.normal v) mc.normal.z v.z r.z
                        (by unfold profInI64Range; omega)
                        (by unfold profInI64Range; omega)).mp hEqZ
                    have hCur : profVec3HouseholderEq mc.normal v r := by
                      unfold profVec3HouseholderEq profVec3Scale profHouseholderScaled
                      simp only [ProfVec3.mk.injEq]
                      exact ⟨hx, hy, hz⟩
                    refine ⟨rfl, by change (k + 1#64).toNat ≤ 3; omega, fun j hj => ?_⟩
                    change j < (k + 1#64).toNat at hj
                    by_cases hjeq : j = k.toNat
                    · subst hjeq; exact hCur
                    · exact hPrev j (by omega)
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hk3 : k.toNat = 3 := by
                have hge : ¬ k.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              exact ⟨fun _ => (profBasis3HouseholderEq_iff_vecs mc.normal
                mc.inBasis mc.rawBasis).mpr fun j hj => hPrev j (by omega), fun _ => rfl⟩

#assert_std3 brep_prof_basis3_householder_ok_wp

private def profVec3Coord (v : ProfVec3) (i : Nat) : Int :=
  match i with
  | 0 => v.x
  | 1 => v.y
  | 2 => v.z
  | _ => 0

private theorem profVec3_coord_bounded {v : ProfVec3} (hv : profVec3Bounded v)
    (i : Nat) (hi : i < 3) : -4096 ≤ profVec3Coord v i ∧ profVec3Coord v i ≤ 4096 := by
  unfold profVec3Bounded profMirrorCoordBound at hv
  match i with
  | 0 => exact ⟨hv.1, hv.2.1⟩
  | 1 => exact ⟨hv.2.2.1, hv.2.2.2.1⟩
  | 2 => exact ⟨hv.2.2.2.2.1, hv.2.2.2.2.2⟩
  | _ + 3 => omega

private theorem profBasis3_restore_loads {p : BitVec 64} {b : ProfBasis3} {m : Mem 64}
    (hB : ProfBasis3At p b m) (i : BitVec 64) (hi : i.toNat < 3) :
    loadVal m i64 (p + i * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profVec3Coord b.u i.toNat)) ∧
    loadVal m i64 (p + (i + 3#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profVec3Coord b.v i.toNat)) ∧
    loadVal m i64 (p + (i + 6#64) * (8 : BitVec 64)) =
      some (BitVec.ofInt 64 (profVec3Coord b.w i.toNat)) := by
  have hi3 : (i + 3#64).toNat = i.toNat + 3 := by
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  have hi6 : (i + 6#64).toNat = i.toNat + 6 := by
    rw [BitVec.toNat_add, show (6#64 : BitVec 64).toNat = 6 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [bv64_mul8_eq_prof, bv64_mul8_eq_prof, bv64_mul8_eq_prof, hi3, hi6]
  have h0 := (hB i.toNat (by omega)).2
  have h1 := (hB (i.toNat + 3) (by omega)).2
  have h2 := (hB (i.toNat + 6) (by omega)).2
  match hiv : i.toNat with
  | 0 =>
    rw [hiv] at h0 h1 h2
    exact ⟨by simpa [profVec3Coord, profBasis3Coord] using h0,
      by simpa [profVec3Coord, profBasis3Coord] using h1,
      by simpa [profVec3Coord, profBasis3Coord] using h2⟩
  | 1 =>
    rw [hiv] at h0 h1 h2
    exact ⟨by simpa [profVec3Coord, profBasis3Coord] using h0,
      by simpa [profVec3Coord, profBasis3Coord] using h1,
      by simpa [profVec3Coord, profBasis3Coord] using h2⟩
  | 2 =>
    rw [hiv] at h0 h1 h2
    exact ⟨by simpa [profVec3Coord, profBasis3Coord] using h0,
      by simpa [profVec3Coord, profBasis3Coord] using h1,
      by simpa [profVec3Coord, profBasis3Coord] using h2⟩
  | _ + 3 => omega

private theorem bv64_or4_eq_zero_iff (d a b c : BitVec 64) :
    (((d ||| a) ||| b) ||| c) = 0#64 ↔ d = 0#64 ∧ a = 0#64 ∧ b = 0#64 ∧ c = 0#64 := by
  simp only [bv64_or_eq_zero_iff_prof, and_assoc]

private theorem bv64_ofInt_add_zero_iff {a b : Int}
    (ha : -4096 ≤ a ∧ a ≤ 4096) (hb : -4096 ≤ b ∧ b ≤ 4096) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = 0#64 ↔ a = -b := by
  rw [bv64_ofInt_add_prof, bv64_ofInt_eq_zero_iff_prof (by unfold profInI64Range; omega)]
  omega

private theorem bv64_ofInt_sub_zero_iff {a b : Int}
    (ha : -4096 ≤ a ∧ a ≤ 4096) (hb : -4096 ≤ b ∧ b ≤ 4096) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = 0#64 ↔ a = b := by
  rw [bv64_sub_eq_zero_iff_prof,
    bv64_ofInt_eq_iff_prof (by unfold profInI64Range; omega) (by unfold profInI64Range; omega)]

private theorem profBasis3_negV_iff (raw out : ProfBasis3) :
    out = profBasis3NegV raw ↔
      ∀ (k : Nat), k < 3 →
        profVec3Coord out.u k = profVec3Coord raw.u k ∧
        profVec3Coord out.v k = -profVec3Coord raw.v k ∧
        profVec3Coord out.w k = profVec3Coord raw.w k := by
  cases raw with | mk ru rv rw =>
  cases out with | mk ou ov ow =>
  cases ru; cases rv; cases rw; cases ou; cases ov; cases ow
  constructor
  · intro h k hk
    unfold profBasis3NegV profVec3Neg at h
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq] at h
    match k with
    | 0 => exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
    | 1 => exact ⟨h.1.2.1, h.2.1.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩
    | _ + 3 => omega
  · intro h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    unfold profVec3Coord at h0 h1 h2
    unfold profBasis3NegV profVec3Neg
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, ⟨h0.2.2, h1.2.2, h2.2.2⟩⟩

private theorem profBasis3_negW_iff (raw out : ProfBasis3) :
    out = profBasis3NegW raw ↔
      ∀ (k : Nat), k < 3 →
        profVec3Coord out.u k = profVec3Coord raw.u k ∧
        profVec3Coord out.v k = profVec3Coord raw.v k ∧
        profVec3Coord out.w k = -profVec3Coord raw.w k := by
  cases raw with | mk ru rv rw =>
  cases out with | mk ou ov ow =>
  cases ru; cases rv; cases rw; cases ou; cases ov; cases ow
  constructor
  · intro h k hk
    unfold profBasis3NegW profVec3Neg at h
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq] at h
    match k with
    | 0 => exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
    | 1 => exact ⟨h.1.2.1, h.2.1.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩
    | _ + 3 => omega
  · intro h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    unfold profVec3Coord at h0 h1 h2
    unfold profBasis3NegW profVec3Neg
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, ⟨h0.2.2, h1.2.2, h2.2.2⟩⟩

private theorem profBasis3_swapUV_iff (raw out : ProfBasis3) :
    out = profBasis3SwapUV raw ↔
      ∀ (k : Nat), k < 3 →
        profVec3Coord out.u k = profVec3Coord raw.v k ∧
        profVec3Coord out.v k = profVec3Coord raw.u k ∧
        profVec3Coord out.w k = profVec3Coord raw.w k := by
  cases raw with | mk ru rv rw =>
  cases out with | mk ou ov ow =>
  cases ru; cases rv; cases rw; cases ou; cases ov; cases ow
  constructor
  · intro h k hk
    unfold profBasis3SwapUV at h
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq] at h
    match k with
    | 0 => exact ⟨h.1.1, h.2.1.1, h.2.2.1⟩
    | 1 => exact ⟨h.1.2.1, h.2.1.2.1, h.2.2.2.1⟩
    | 2 => exact ⟨h.1.2.2, h.2.1.2.2, h.2.2.2.2⟩
    | _ + 3 => omega
  · intro h
    have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
    unfold profVec3Coord at h0 h1 h2
    unfold profBasis3SwapUV
    simp only [ProfBasis3.mk.injEq, ProfVec3.mk.injEq]
    exact ⟨⟨h0.1, h1.1, h2.1⟩, ⟨h0.2.1, h1.2.1, h2.2.1⟩, ⟨h0.2.2, h1.2.2, h2.2.2⟩⟩

public theorem brep_prof_basis3_restore_ok_wp (Γ : Env) :
    ∀ xs m Q X, brepProfBasis3RestoreOkSpec xs m Q X →
      Func.wp Γ brep_prof_basis3_restore_ok.body xs m Q X := by
  dsimp [brep_prof_basis3_restore_ok]
  rintro ⟨rawPtr, outPtr, ⟨⟩⟩ m Q X ⟨raw, out, hRaw, hOut, hRawOk, hOutOk, hQ⟩
  unfold Func.wp brep_prof_basis3_restore_ok_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (d0, d1, d2, i, ()) ml =>
          ml = m ∧ i.toNat ≤ 3 ∧
          (d0 = 0#64 ↔ ∀ (k : Nat), k < i.toNat →
            profVec3Coord out.u k = profVec3Coord raw.u k ∧
            profVec3Coord out.v k = -profVec3Coord raw.v k ∧
            profVec3Coord out.w k = profVec3Coord raw.w k) ∧
          (d1 = 0#64 ↔ ∀ (k : Nat), k < i.toNat →
            profVec3Coord out.u k = profVec3Coord raw.u k ∧
            profVec3Coord out.v k = profVec3Coord raw.v k ∧
            profVec3Coord out.w k = -profVec3Coord raw.w k) ∧
          (d2 = 0#64 ↔ ∀ (k : Nat), k < i.toNat →
            profVec3Coord out.u k = profVec3Coord raw.v k ∧
            profVec3Coord out.v k = profVec3Coord raw.u k ∧
            profVec3Coord out.w k = profVec3Coord raw.w k))
        (μ := fun (_, _, _, i, ()) => 3 - i.toNat)
      · fjump
        have h0 : (0 : BitVec 64).toNat = 0 := rfl
        exact ⟨rfl, by omega,
          ⟨fun _ k hk => by omega, fun _ => rfl⟩,
          ⟨fun _ k hk => by omega, fun _ => rfl⟩,
          ⟨fun _ k hk => by omega, fun _ => rfl⟩⟩
      · rename_i ih hiLe hd0 hd1 hd2
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : i.toNat < 3 := by
                have hlt : i.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              have hi1Nat := bv64_add1_toNat_prof (x := i) (by omega)
              have ⟨lru, lrv, lrw⟩ := profBasis3_restore_loads hRaw i hiLt
              have ⟨lou, lov, low⟩ := profBasis3_restore_loads hOut i hiLt
              have hruB := profVec3_coord_bounded hRawOk.1 i.toNat hiLt
              have hrvB := profVec3_coord_bounded hRawOk.2.1 i.toNat hiLt
              have hrwB := profVec3_coord_bounded hRawOk.2.2 i.toNat hiLt
              have houB := profVec3_coord_bounded hOutOk.1 i.toNat hiLt
              have hovB := profVec3_coord_bounded hOutOk.2.1 i.toNat hiLt
              have howB := profVec3_coord_bounded hOutOk.2.2 i.toNat hiLt
              apply wp_load64_prof lru; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lrv; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lrw; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lou; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof lov; sym => fsteps_nogrp; ftactic =>
              apply wp_load64_prof low
              sym =>
                fsteps_nogrp
                · ftactic =>
                    change 3 - (i + 1#64).toNat < 3 - i.toNat; omega
                · ftactic =>
                    refine ⟨rfl, by change (i + 1#64).toNat ≤ 3; omega, ?_, ?_, ?_⟩
                    · rw [bv64_or4_eq_zero_iff, hd0,
                        bv64_ofInt_sub_zero_iff houB hruB,
                        bv64_ofInt_add_zero_iff hovB hrvB,
                        bv64_ofInt_sub_zero_iff howB hrwB]
                      constructor
                      · rintro ⟨hp, hu, hv, hw⟩ k hk
                        change k < (i + 1#64).toNat at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; exact ⟨hu, hv, hw⟩
                        · exact hp k (by omega)
                      · intro hall
                        have hc := hall i.toNat (by change i.toNat < (i + 1#64).toNat; omega)
                        exact ⟨fun k hk => hall k (by change k < (i + 1#64).toNat; omega),
                          hc.1, hc.2.1, hc.2.2⟩
                    · rw [bv64_or4_eq_zero_iff, hd1,
                        bv64_ofInt_sub_zero_iff houB hruB,
                        bv64_ofInt_sub_zero_iff hovB hrvB,
                        bv64_ofInt_add_zero_iff howB hrwB]
                      constructor
                      · rintro ⟨hp, hu, hv, hw⟩ k hk
                        change k < (i + 1#64).toNat at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; exact ⟨hu, hv, hw⟩
                        · exact hp k (by omega)
                      · intro hall
                        have hc := hall i.toNat (by change i.toNat < (i + 1#64).toNat; omega)
                        exact ⟨fun k hk => hall k (by change k < (i + 1#64).toNat; omega),
                          hc.1, hc.2.1, hc.2.2⟩
                    · rw [bv64_or4_eq_zero_iff, hd2,
                        bv64_ofInt_sub_zero_iff houB hrvB,
                        bv64_ofInt_sub_zero_iff hovB hruB,
                        bv64_ofInt_sub_zero_iff howB hrwB]
                      constructor
                      · rintro ⟨hp, hu, hv, hw⟩ k hk
                        change k < (i + 1#64).toNat at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; exact ⟨hu, hv, hw⟩
                        · exact hp k (by omega)
                      · intro hall
                        have hc := hall i.toNat (by change i.toNat < (i + 1#64).toNat; omega)
                        exact ⟨fun k hk => hall k (by change k < (i + 1#64).toNat; omega),
                          hc.1, hc.2.1, hc.2.2⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi3 : i.toNat = 3 := by
                have hge : ¬ i.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              have h0 : out = profBasis3NegV raw :=
                (profBasis3_negV_iff raw out).mpr fun k hk =>
                  hd0.mp (by assumption) k (by omega)
              exact ⟨fun _ => Or.inl h0, fun _ => rfl⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi3 : i.toNat = 3 := by
                have hge : ¬ i.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              have h1 : out = profBasis3NegW raw :=
                (profBasis3_negW_iff raw out).mpr fun k hk =>
                  hd1.mp (by assumption) k (by omega)
              exact ⟨fun _ => Or.inr (Or.inl h1), fun _ => rfl⟩
          · ftactic => exact Or.inr rfl
          · ftactic =>
              have hi3 : i.toNat = 3 := by
                have hge : ¬ i.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              have h2 : out = profBasis3SwapUV raw :=
                (profBasis3_swapUV_iff raw out).mpr fun k hk =>
                  hd2.mp (by assumption) k (by omega)
              exact ⟨fun _ => Or.inr (Or.inr h2), fun _ => rfl⟩
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hi3 : i.toNat = 3 := by
                have hge : ¬ i.toNat < (3 : BitVec 64).toNat := by assumption
                have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
              rename_i _hEnd hne0 hne1
              refine ⟨fun h01 => absurd h01 (by decide), fun hR => ?_⟩
              rcases hR with h0 | h1 | h2
              · exact False.elim (hne0 (hd0.mpr fun k hk =>
                  (profBasis3_negV_iff raw out).mp h0 k (by omega)))
              · exact False.elim (hne1 (hd1.mpr fun k hk =>
                  (profBasis3_negW_iff raw out).mp h1 k (by omega)))
              · exact False.elim ((by assumption : d2 ≠ 0#64) (hd2.mpr fun k hk =>
                  (profBasis3_swapUV_iff raw out).mp h2 k (by omega)))

#assert_std3 brep_prof_basis3_restore_ok_wp

/-! ## 3. `brep_prof_check_arc2d_exact_wp` (`1`) -/

private theorem arc2d_sqDist_bv_eq (px py cx cy : Int) :
    (BitVec.ofInt 64 px - BitVec.ofInt 64 cx) * (BitVec.ofInt 64 px - BitVec.ofInt 64 cx) +
      (BitVec.ofInt 64 py - BitVec.ofInt 64 cy) * (BitVec.ofInt 64 py - BitVec.ofInt 64 cy) =
      BitVec.ofInt 64 (arcSqDist px py cx cy) := by
  unfold arcSqDist
  simp only [bv64_ofInt_sub_prof, bv64_ofInt_mul_prof, bv64_ofInt_add_prof]

public theorem brep_prof_check_arc2d_exact_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckArc2dExactSpec xs m Q X →
      Func.wp Γ brep_prof_check_arc2d_exact.body xs m Q X := by
  dsimp [brep_prof_check_arc2d_exact]
  rintro ⟨arcPtr, ⟨⟩⟩ m Q X ⟨a, hA, hQ⟩
  rcases hA with ⟨hrcx, hrcy, hrsx, hrsy, hrex, hrey, hrccw, _,
    lcx, lcy, lsx, lsy, lex, ley, lccw, _⟩
  unfold Func.wp brep_prof_check_arc2d_exact_body
  apply wp_load64_prof lcx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lcy; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lsx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lsy; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lex; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof ley; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lccw
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrcx (by assumption) hOk.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrcy (by assumption) hOk.2.1
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrsx (by assumption) hOk.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrsy (by assumption) hOk.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrex (by assumption) hOk.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk => bv64_shift_gt_1m hrey (by assumption) hOk.2.2.2.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        refine fail6_iff_prof fun hOk => ?_
        have hle := (bv64_toNat_le_iff_prof hrccw (B := 1) (by omega)).mpr
          ⟨hOk.2.2.2.2.2.2.1, hOk.2.2.2.2.2.2.2.1⟩
        have hgt : (1 : BitVec 64).toNat < (BitVec.ofInt 64 a.ccw).toNat := by assumption
        have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        rename_i hcx hcy hsx hsy _hex _hey _hccw
        have hbcx : arcCoordBounded a.cx := bv64_shift_not_gt_1m hrcx hcx
        have hbcy : arcCoordBounded a.cy := bv64_shift_not_gt_1m hrcy hcy
        have hbsx : arcCoordBounded a.sx := bv64_shift_not_gt_1m hrsx hsx
        have hbsy : arcCoordBounded a.sy := bv64_shift_not_gt_1m hrsy hsy
        have hsb := arc2d_sqDist_bounds hbsx hbsy hbcx hbcy
        have hsle : (BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy)).sle 0#64 = true := by
          rw [← arc2d_sqDist_bv_eq]; assumption
        have hle0 := bv64_sle0_true_prof (by unfold profInI64Range; omega) hsle
        exact fail6_iff_prof fun hOk => by have := hOk.2.2.2.2.2.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hne : BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy) ≠
            BitVec.ofInt 64 (arcSqDist a.ex a.ey a.cx a.cy) := by
          rw [← arc2d_sqDist_bv_eq, ← arc2d_sqDist_bv_eq]; assumption
        refine fail6_iff_prof fun hOk => hne ?_
        rw [hOk.2.2.2.2.2.2.2.2.2]
    · ftactic => exact Or.inl rfl
    · ftactic =>
        rename_i hcx hcy hsx hsy hex hey hccw hsfC
        have h1 : (1 : BitVec 64).toNat = 1 := rfl
        have hbcx : arcCoordBounded a.cx := bv64_shift_not_gt_1m hrcx hcx
        have hbcy : arcCoordBounded a.cy := bv64_shift_not_gt_1m hrcy hcy
        have hbsx : arcCoordBounded a.sx := bv64_shift_not_gt_1m hrsx hsx
        have hbsy : arcCoordBounded a.sy := bv64_shift_not_gt_1m hrsy hsy
        have hbex : arcCoordBounded a.ex := bv64_shift_not_gt_1m hrex hex
        have hbey : arcCoordBounded a.ey := bv64_shift_not_gt_1m hrey hey
        have hccwOk : 0 ≤ a.ccw ∧ a.ccw ≤ 1 :=
          (bv64_toNat_le_iff_prof hrccw (B := 1) (by omega)).mp (by omega)
        have hsb := arc2d_sqDist_bounds hbsx hbsy hbcx hbcy
        have heb := arc2d_sqDist_bounds hbex hbey hbcx hbcy
        have hpos : 0 < arcSqDist a.sx a.sy a.cx a.cy := by
          have hsf : (BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy)).sle 0#64 = false := by
            rw [← arc2d_sqDist_bv_eq]; exact hsfC
          exact bv64_sle0_false_prof (by unfold profInI64Range; omega) hsf
        have heq : arcSqDist a.sx a.sy a.cx a.cy = arcSqDist a.ex a.ey a.cx a.cy := by
          have hbv : BitVec.ofInt 64 (arcSqDist a.sx a.sy a.cx a.cy) =
              BitVec.ofInt 64 (arcSqDist a.ex a.ey a.cx a.cy) := by
            rw [← arc2d_sqDist_bv_eq, ← arc2d_sqDist_bv_eq]; assumption
          exact (bv64_ofInt_eq_iff_prof (by unfold profInI64Range; omega)
            (by unfold profInI64Range; omega)).mp hbv
        exact ⟨fun _ => ⟨hbcx, hbcy, hbsx, hbsy, hbex, hbey, hccwOk.1, hccwOk.2, hpos, heq⟩,
          fun _ => rfl⟩

#assert_std3 brep_prof_check_arc2d_exact_wp

/-! ## 4. `brep_prof_check_revolve_bounds_wp` (`2`) -/

private theorem bv64_sub1_toNat_prof {n : Nat} (hn : 1 ≤ n) (hhi : n < 2 ^ 64) :
    (BitVec.ofNat 64 n - 1#64).toNat = n - 1 := by
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have hn' := bv64_ofNat_toNat_prof hhi
  rw [BitVec.toNat_sub]; omega

public theorem brep_prof_check_revolve_bounds_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckRevolveBoundsSpec xs m Q X →
      Func.wp Γ brep_prof_check_revolve_bounds.body xs m Q X := by
  dsimp [brep_prof_check_revolve_bounds]
  rintro ⟨ptsPtr, nBv, sweepBv, ⟨⟩⟩ m Q X ⟨pts, sweepFlag, rfl, hSwRng, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 := bv64_ofNat_toNat_prof (n := pts.length) (by omega)
  unfold Func.wp brep_prof_check_revolve_bounds_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hlt : pts.length < 3 := by
          have h1 : (BitVec.ofNat 64 pts.length).toNat < (3 : BitVec 64).toNat := by assumption
          have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
        exact fail6_iff_prof fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        refine fail6_iff_prof fun hOk => ?_
        have hle := (bv64_toNat_le_iff_prof hSwRng (B := 1) (by omega)).mpr
          ⟨hOk.2.1, hOk.2.2.1⟩
        have hgt : (1 : BitVec 64).toNat < (BitVec.ofInt 64 sweepFlag).toNat := by assumption
        have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega
    · ftactic =>
        have hLenGe3 : 3 ≤ pts.length := by
          have hge : ¬ (BitVec.ofNat 64 pts.length).toNat < (3 : BitVec 64).toNat := by assumption
          have h3 : (3 : BitVec 64).toNat = 3 := rfl; omega
        have hSwOk : 0 ≤ sweepFlag ∧ sweepFlag ≤ 1 :=
          (bv64_toNat_le_iff_prof hSwRng (B := 1) (by omega)).mp (by
            have hle : ¬ (1 : BitVec 64).toNat < (BitVec.ofInt 64 sweepFlag).toNat := by assumption
            have h1 : (1 : BitVec 64).toNat = 1 := rfl; omega)
        -- Loop 1: check half-plane bounds `0 <= r <= 2^20`, `|z| <= 2^20` and accumulate `r_or`.
        floop_inv
          (inv := fun (rOr, i, ()) ml =>
            ml = m ∧ i.toNat ≤ pts.length ∧
            (∀ (k : Nat), k < i.toNat → ∀ (hk : k < pts.length),
              revolvePtBounded (pts[k]'hk)) ∧
            (rOr = 0#64 ↔ ∀ (k : Nat), k < i.toNat → ∀ (hk : k < pts.length),
              (pts[k]'hk).r = 0))
          (μ := fun (_, i, ()) => pts.length - i.toNat)
        · fjump
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          exact ⟨rfl, Nat.zero_le _, fun k hk => by omega,
            ⟨fun _ k hk => by omega, fun _ => rfl⟩⟩
        · rename_i ih hiLe hBndPrev hOrPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < pts.length := by
                  have : i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                  omega
                have hi1Nat := bv64_add1_toNat_prof (x := i) (by omega)
                have ⟨hrRng, hzRng, lR, lZ⟩ := hArr i.toNat hiLt
                have lR' : loadVal m i64 (ptsPtr + i * (16 : BitVec 64)) =
                    some (BitVec.ofInt 64 (pts[i.toNat]'hiLt).r) := by
                  rw [bv64_mul16_eq_prof]; exact lR
                have lZ' : loadVal m i64 (ptsPtr + i * (16 : BitVec 64) + 8#64) =
                    some (BitVec.ofInt 64 (pts[i.toNat]'hiLt).z) := by
                  rw [bv64_mul16_eq_prof]; exact lZ
                apply wp_load64_prof lR'; sym => fsteps_nogrp; ftactic =>
                apply wp_load64_prof lZ'
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      refine fail6_iff_prof fun hOk => ?_
                      have hpt := hOk.2.2.2.1 i.toNat hiLt
                      have hle := (bv64_toNat_le_iff_prof hrRng (B := 1048576) (by omega)).mpr
                        ⟨hpt.1, hpt.2.1⟩
                      have hgt : (1048576 : BitVec 64).toNat <
                          (BitVec.ofInt 64 (pts[i.toNat]'hiLt).r).toNat := by assumption
                      have hM : (1048576 : BitVec 64).toNat = 1048576 := rfl; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      refine fail6_iff_prof fun hOk => ?_
                      have hpt := hOk.2.2.2.1 i.toNat hiLt
                      exact bv64_shift_gt_1m hzRng (by assumption) ⟨hpt.2.2.1, hpt.2.2.2⟩
                  · ftactic =>
                      change pts.length - (i + 1#64).toNat < pts.length - i.toNat; omega
                  · ftactic =>
                      have hM1 : (1048576 : BitVec 64).toNat = 1048576 := rfl
                      have hrOk : 0 ≤ (pts[i.toNat]'hiLt).r ∧
                          (pts[i.toNat]'hiLt).r ≤ profRevCoordBound :=
                        (bv64_toNat_le_iff_prof hrRng (B := 1048576) (by omega)).mp (by
                          have : ¬ (1048576 : BitVec 64).toNat <
                              (BitVec.ofInt 64 (pts[i.toNat]'hiLt).r).toNat := by assumption
                          omega)
                      have hzOk : -profRevCoordBound ≤ (pts[i.toNat]'hiLt).z ∧
                          (pts[i.toNat]'hiLt).z ≤ profRevCoordBound :=
                        bv64_shift_not_gt_1m hzRng (by assumption)
                      refine ⟨rfl, by change (i + 1#64).toNat ≤ pts.length; omega,
                        fun k hk hkL => ?_, ?_⟩
                      · change k < (i + 1#64).toNat at hk
                        by_cases hkeq : k = i.toNat
                        · subst hkeq; exact ⟨hrOk.1, hrOk.2, hzOk.1, hzOk.2⟩
                        · exact hBndPrev k (by omega) hkL
                      · rw [bv64_or_eq_zero_iff_prof, hOrPrev, bv64_ofInt_eq_zero_iff_prof hrRng]
                        constructor
                        · rintro ⟨hprev0, hcur0⟩ k hk hkL
                          change k < (i + 1#64).toNat at hk
                          by_cases hkeq : k = i.toNat
                          · subst hkeq; exact hcur0
                          · exact hprev0 k (by omega) hkL
                        · intro hall
                          exact ⟨fun k hk hkL => hall k (by change k < (i + 1#64).toNat; omega) hkL,
                            hall i.toNat (by change i.toNat < (i + 1#64).toNat; omega) hiLt⟩
            · ftactic => exact Or.inr rfl
            · ftactic =>
                have hiEnd : i.toNat = pts.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                  omega
                have hAllZero : ∀ (k : Nat) (hk : k < pts.length), (pts[k]'hk).r = 0 :=
                  fun k hk => hOrPrev.mp (by assumption) k (by omega) hk
                exact fail6_iff_prof fun hOk => by
                  rcases hOk.2.2.2.2.1 with ⟨k, hk, hpos⟩
                  have := hAllZero k hk; omega
            · ftactic =>
                have hiEnd : i.toNat = pts.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 pts.length).toNat := by assumption
                  omega
                have hAllBnd : ∀ (k : Nat) (hk : k < pts.length), revolvePtBounded (pts[k]'hk) :=
                  fun k hk => hBndPrev k (by omega) hk
                have hHasPos : ∃ (k : Nat) (hk : k < pts.length), 0 < (pts[k]'hk).r := by
                  apply Classical.byContradiction; intro hNo
                  have hAll0 : ∀ (k : Nat), k < i.toNat → ∀ (hk : k < pts.length),
                      (pts[k]'hk).r = 0 := by
                    intro k _ hk
                    have hge0 := (hAllBnd k hk).1
                    by_cases hgt : 0 < (pts[k]'hk).r
                    · exact False.elim (hNo ⟨k, hk, hgt⟩)
                    · omega
                  exact (by assumption : rOr ≠ 0#64) (hOrPrev.mpr hAll0)
                -- Loop 2: consecutive distinctness `(r_j, z_j) != (r_{j+1}, z_{j+1})`.
                floop_inv
                  (inv := fun (j, ()) ml =>
                    ml = m ∧ j.toNat + 1 ≤ pts.length ∧
                    ∀ (k : Nat), k < j.toNat → ∀ (hk : k + 1 < pts.length),
                      (pts[k]'(Nat.lt_of_succ_lt hk)).r ≠ (pts[k + 1]'hk).r ∨
                      (pts[k]'(Nat.lt_of_succ_lt hk)).z ≠ (pts[k + 1]'hk).z)
                  (μ := fun (j, ()) => pts.length - (j.toNat + 1))
                · fjump
                  have h0 : (0 : BitVec 64).toNat = 0 := rfl
                  exact ⟨rfl, by omega, fun k hk => by omega⟩
                · rename_i ihJ hjLe hAdjPrev
                  have hj1Nat := bv64_add1_toNat_prof (x := j) (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat + 1 < pts.length := by
                          have : (j + 1).toNat < (BitVec.ofNat 64 pts.length).toNat := by
                            assumption
                          change (j + 1#64).toNat < _ at this; omega
                        have ⟨hr0, hz0, lR0, lZ0⟩ := hArr j.toNat (by omega)
                        have ⟨hr1, hz1, lR1, lZ1⟩ := hArr (j.toNat + 1) hjLt
                        have lR0' : loadVal m i64 (ptsPtr + j * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[j.toNat]'(by omega)).r) := by
                          rw [bv64_mul16_eq_prof]; exact lR0
                        have lZ0' : loadVal m i64 (ptsPtr + j * (16 : BitVec 64) + 8#64) =
                            some (BitVec.ofInt 64 (pts[j.toNat]'(by omega)).z) := by
                          rw [bv64_mul16_eq_prof]; exact lZ0
                        have lR1' : loadVal m i64 (ptsPtr + (j + 1#64) * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[j.toNat + 1]'hjLt).r) := by
                          rw [bv64_mul16_eq_prof, hj1Nat]; exact lR1
                        have lZ1' : loadVal m i64 (ptsPtr + (j + 1#64) * (16 : BitVec 64) + 8#64) =
                            some (BitVec.ofInt 64 (pts[j.toNat + 1]'hjLt).z) := by
                          rw [bv64_mul16_eq_prof, hj1Nat]; exact lZ1
                        apply wp_load64_prof lR0'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_prof lZ0'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_prof lR1'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_prof lZ1'
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hEq := (bv64_ofInt_sub_or_zero_iff_prof hr0 hr1 hz0 hz1).mp
                                (by assumption)
                              refine fail6_iff_prof fun hOk => ?_
                              rcases hOk.2.2.2.2.2.1 j.toNat hjLt with hne | hne
                              · exact hne hEq.1
                              · exact hne hEq.2
                          · ftactic =>
                              change pts.length - ((j + 1#64).toNat + 1) <
                                pts.length - (j.toNat + 1)
                              omega
                          · ftactic =>
                              have hNe : (pts[j.toNat]'(by omega)).r ≠ (pts[j.toNat + 1]'hjLt).r ∨
                                  (pts[j.toNat]'(by omega)).z ≠ (pts[j.toNat + 1]'hjLt).z := by
                                apply Classical.byContradiction; intro hNot
                                have heqR : (pts[j.toNat]'(by omega)).r =
                                    (pts[j.toNat + 1]'hjLt).r :=
                                  Classical.byContradiction fun h => hNot (Or.inl h)
                                have heqZ : (pts[j.toNat]'(by omega)).z =
                                    (pts[j.toNat + 1]'hjLt).z :=
                                  Classical.byContradiction fun h => hNot (Or.inr h)
                                exact (by assumption : _ ≠ 0#64)
                                  ((bv64_ofInt_sub_or_zero_iff_prof hr0 hr1 hz0 hz1).mpr
                                    ⟨heqR, heqZ⟩)
                              refine ⟨rfl, by change (j + 1#64).toNat + 1 ≤ pts.length; omega,
                                fun k hk hkL => ?_⟩
                              change k < (j + 1#64).toNat at hk
                              by_cases hkeq : k = j.toNat
                              · subst hkeq; exact hNe
                              · exact hAdjPrev k (by omega) hkL
                    · ftactic =>
                        have hjEnd : j.toNat + 1 = pts.length := by
                          have hge : ¬ (j + 1).toNat < (BitVec.ofNat 64 pts.length).toNat := by
                            assumption
                          change ¬ (j + 1#64).toNat < _ at hge; omega
                        have hAllAdj : ∀ (k : Nat) (hk : k + 1 < pts.length),
                            (pts[k]'(Nat.lt_of_succ_lt hk)).r ≠ (pts[k + 1]'hk).r ∨
                            (pts[k]'(Nat.lt_of_succ_lt hk)).z ≠ (pts[k + 1]'hk).z :=
                          fun k hk => hAdjPrev k (by omega) hk
                        have hLastSub := bv64_sub1_toNat_prof (n := pts.length) (by omega)
                          (by omega)
                        have ⟨hrL, hzL, lRL, lZL⟩ := hArr (pts.length - 1) (by omega)
                        have ⟨hrF, hzF, lRF, lZF⟩ := hArr 0 (by omega)
                        have lRL' : loadVal m i64
                            (ptsPtr + (BitVec.ofNat 64 pts.length - 1#64) * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[pts.length - 1]'(by omega)).r) := by
                          rw [bv64_mul16_eq_prof, hLastSub]; exact lRL
                        have lZL' : loadVal m i64
                            (ptsPtr + (BitVec.ofNat 64 pts.length - 1#64) * (16 : BitVec 64) +
                              8#64) =
                            some (BitVec.ofInt 64 (pts[pts.length - 1]'(by omega)).z) := by
                          rw [bv64_mul16_eq_prof, hLastSub]; exact lZL
                        have lRF' : loadVal m i64 (ptsPtr + 0#64 * (16 : BitVec 64)) =
                            some (BitVec.ofInt 64 (pts[0]'(by omega)).r) := by
                          rw [bv64_mul16_eq_prof]; exact lRF
                        have lZF' : loadVal m i64 (ptsPtr + 0#64 * (16 : BitVec 64) + 8#64) =
                            some (BitVec.ofInt 64 (pts[0]'(by omega)).z) := by
                          rw [bv64_mul16_eq_prof]; exact lZF
                        apply wp_load64_prof lRL'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_prof lZL'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_prof lRF'; sym => fsteps_nogrp; ftactic =>
                        apply wp_load64_prof lZF'
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hEq := (bv64_ofInt_sub_or_zero_iff_prof hrL hrF hzL hzF).mp
                                (by assumption)
                              refine fail6_iff_prof fun hOk => ?_
                              rcases hOk.2.2.2.2.2.2 (by omega) (by omega) with hne | hne
                              · exact hne hEq.1
                              · exact hne hEq.2
                          · ftactic => exact Or.inl rfl
                          · ftactic =>
                              have hClose : (pts[pts.length - 1]'(by omega)).r ≠
                                  (pts[0]'(by omega)).r ∨
                                  (pts[pts.length - 1]'(by omega)).z ≠
                                    (pts[0]'(by omega)).z := by
                                apply Classical.byContradiction; intro hNot
                                have heqR : (pts[pts.length - 1]'(by omega)).r =
                                    (pts[0]'(by omega)).r :=
                                  Classical.byContradiction fun h => hNot (Or.inl h)
                                have heqZ : (pts[pts.length - 1]'(by omega)).z =
                                    (pts[0]'(by omega)).z :=
                                  Classical.byContradiction fun h => hNot (Or.inr h)
                                exact (by assumption : _ ≠ 0#64)
                                  ((bv64_ofInt_sub_or_zero_iff_prof hrL hrF hzL hzF).mpr
                                    ⟨heqR, heqZ⟩)
                              exact ⟨fun _ => ⟨hLenGe3, hSwOk.1, hSwOk.2, hAllBnd, hHasPos,
                                hAllAdj, fun _ _ => hClose⟩, fun _ => rfl⟩

#assert_std3 brep_prof_check_revolve_bounds_wp

/-! ## 5. `brep_prof_check_mirror_det_flip_wp` (`3`) -/

private theorem profVec3NormSq_range {v : ProfVec3} (hv : profVec3Bounded v) :
    profInI64Range (profVec3NormSq v) := by
  rcases hv with ⟨hx1, hx2, hy1, hy2, hz1, hz2⟩
  unfold profMirrorCoordBound at *
  unfold profVec3NormSq profVec3Dot profInI64Range
  have hx := sq_le_4096 hx1 hx2
  have hy := sq_le_4096 hy1 hy2
  have hz := sq_le_4096 hz1 hz2
  omega
where
  sq_le_4096 {a : Int} (h1 : -4096 ≤ a) (h2 : a ≤ 4096) :
      0 ≤ a * a ∧ a * a ≤ 16777216 := by
    have h0 : 0 ≤ (4096 - a) * (4096 + a) := Int.mul_nonneg (by omega) (by omega)
    have hsq : 0 ≤ a * a := by
      by_cases ha : 0 ≤ a
      · exact Int.mul_nonneg ha ha
      · have : a * a = (-a) * (-a) := by rw [Int.neg_mul_neg]
        rw [this]; exact Int.mul_nonneg (by omega) (by omega)
    have hexp : (4096 - a) * (4096 + a) = 16777216 - a * a := by grind
    omega

private theorem profVec3NormSq_bv_eq (v : ProfVec3) :
    BitVec.ofInt 64 v.x * BitVec.ofInt 64 v.x +
      BitVec.ofInt 64 v.y * BitVec.ofInt 64 v.y +
      BitVec.ofInt 64 v.z * BitVec.ofInt 64 v.z =
      BitVec.ofInt 64 (profVec3NormSq v) := by
  unfold profVec3NormSq profVec3Dot
  simp only [bv64_ofInt_mul_prof, bv64_ofInt_add_prof]

public theorem brep_prof_check_mirror_det_flip_wp (Γ : Env)
    (hBnd : Γ.Has "brep_prof_basis3_bounded" brepProfBasis3BoundedSpec)
    (hDet : Γ.Has "brep_prof_basis3_det" brepProfBasis3DetSpec)
    (hHouse : Γ.Has "brep_prof_basis3_householder_ok" brepProfBasis3HouseholderOkSpec)
    (hRest : Γ.Has "brep_prof_basis3_restore_ok" brepProfBasis3RestoreOkSpec) :
    ∀ xs m Q X, brepProfCheckMirrorDetFlipSpec xs m Q X →
      Func.wp Γ brep_prof_check_mirror_det_flip.body xs m Q X := by
  dsimp [brep_prof_check_mirror_det_flip]
  rintro ⟨mPtr, ⟨⟩⟩ m Q X ⟨mc, hM, hQ⟩
  have hMorig : MirrorFrameCertAt mPtr mc m := hM
  rcases hM with ⟨hrnx, hrny, hrnz, hrloop, _, lnx, lny, lnz, lloop, hInB, hRawB, hOutB, _⟩
  unfold Func.wp brep_prof_check_mirror_det_flip_body
  apply wp_load64_prof lnx; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lny; sym => fsteps_nogrp; ftactic =>
  apply wp_load64_prof lnz
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk =>
          bv64_shift_gt_4096 hrnx (by assumption) ⟨hOk.1.1, hOk.1.2.1⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk =>
          bv64_shift_gt_4096 hrny (by assumption) ⟨hOk.1.2.2.1, hOk.1.2.2.2.1⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        exact fail6_iff_prof fun hOk =>
          bv64_shift_gt_4096 hrnz (by assumption) ⟨hOk.1.2.2.2.2.1, hOk.1.2.2.2.2.2⟩
    · ftactic => exact Or.inr rfl
    · ftactic =>
        rename_i hnxC hnyC hnzC
        have hnx := bv64_shift_not_gt_4096 hrnx hnxC
        have hny := bv64_shift_not_gt_4096 hrny hnyC
        have hnz := bv64_shift_not_gt_4096 hrnz hnzC
        have hnBnd : profVec3Bounded mc.normal := ⟨hnx.1, hnx.2, hny.1, hny.2, hnz.1, hnz.2⟩
        have hsle : (BitVec.ofInt 64 (profVec3NormSq mc.normal)).sle 0#64 = true := by
          rw [← profVec3NormSq_bv_eq]; assumption
        have hle0 := bv64_sle0_true_prof (profVec3NormSq_range hnBnd) hsle
        exact fail6_iff_prof fun hOk => by have := hOk.2.1; omega
    · ftactic =>
        rename_i hnxC hnyC hnzC
        have hnx := bv64_shift_not_gt_4096 hrnx hnxC
        have hny := bv64_shift_not_gt_4096 hrny hnyC
        have hnz := bv64_shift_not_gt_4096 hrnz hnzC
        have hnBnd : profVec3Bounded mc.normal := ⟨hnx.1, hnx.2, hny.1, hny.2, hnz.1, hnz.2⟩
        have hsf : (BitVec.ofInt 64 (profVec3NormSq mc.normal)).sle 0#64 = false := by
          rw [← profVec3NormSq_bv_eq]; assumption
        have hnPos := bv64_sle0_false_prof (profVec3NormSq_range hnBnd) hsf
        apply wp_load64_prof lloop
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inr rfl
          · ftactic =>
              refine fail6_iff_prof fun hOk => ?_
              have hne : BitVec.ofInt 64 mc.loopReversed ≠ 1#64 := by assumption
              exact hne (by rw [hOk.2.2.1]; rfl)
          · ftactic =>
              have hLoop : mc.loopReversed = 1 :=
                (bv64_ofInt_eq_iff_prof hrloop (by unfold profInI64Range; omega)).mp
                  (by simpa using (by assumption : BitVec.ofInt 64 mc.loopReversed = 1#64))
              apply wp_call_of_spec; apply hBnd; dsimp only [vals, Arg.val]
              refine ⟨mc.inBasis, hInB, fun rcIn _ hInIff => ?_⟩
              sym =>
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_prof fun hOk =>
                      (by assumption : rcIn ≠ 1#64) (hInIff.mpr hOk.2.2.2.1)
                · ftactic =>
                    have hInOk : profBasis3Bounded mc.inBasis := hInIff.mp (by assumption)
                    apply wp_call_of_spec; apply hBnd; dsimp only [vals, Arg.val]
                    refine ⟨mc.rawBasis, hRawB, fun rcRaw _ hRawIff => ?_⟩
                    sym =>
                      fsteps_nogrp
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_prof fun hOk =>
                            (by assumption : rcRaw ≠ 1#64) (hRawIff.mpr hOk.2.2.2.2.1)
                      · ftactic =>
                          have hRawOk : profBasis3Bounded mc.rawBasis := hRawIff.mp (by assumption)
                          apply wp_call_of_spec; apply hBnd; dsimp only [vals, Arg.val]
                          refine ⟨mc.outBasis, hOutB, fun rcOut _ hOutIff => ?_⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact Or.inr rfl
                            · ftactic =>
                                exact fail6_iff_prof fun hOk =>
                                  (by assumption : rcOut ≠ 1#64) (hOutIff.mpr hOk.2.2.2.2.2.1)
                            · ftactic =>
                                have hOutOk : profBasis3Bounded mc.outBasis :=
                                  hOutIff.mp (by assumption)
                                apply wp_call_of_spec; apply hHouse; dsimp only [vals, Arg.val]
                                refine ⟨mc, hMorig, hnBnd, hInOk, hRawOk,
                                  fun rcH _ hHIff => ?_⟩
                                sym =>
                                  fsteps_nogrp
                                  · ftactic => exact Or.inr rfl
                                  · ftactic =>
                                      exact fail6_iff_prof fun hOk =>
                                        (by assumption : rcH ≠ 1#64)
                                          (hHIff.mpr hOk.2.2.2.2.2.2.1)
                                  · ftactic =>
                                      have hHouseOk : profBasis3HouseholderEq mc.normal
                                          mc.inBasis mc.rawBasis :=
                                        hHIff.mp (by assumption)
                                      apply wp_call_of_spec; apply hRest
                                      dsimp only [vals, Arg.val]
                                      refine ⟨mc.rawBasis, mc.outBasis, hRawB, hOutB, hRawOk,
                                        hOutOk, fun rcR _ hRIff => ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        · ftactic => exact Or.inr rfl
                                        · ftactic =>
                                            exact fail6_iff_prof fun hOk =>
                                              (by assumption : rcR ≠ 1#64)
                                                (hRIff.mpr hOk.2.2.2.2.2.2.2.1)
                                        · ftactic =>
                                            have hRestOk :
                                                profBasis3RestoredFrom mc.rawBasis mc.outBasis :=
                                              hRIff.mp (by assumption)
                                            have hdInB := (profBasis3Det_bounds hInOk).2.2.2.2.2.2
                                            have hdRawB := (profBasis3Det_bounds hRawOk).2.2.2.2.2.2
                                            have hdOutB := (profBasis3Det_bounds hOutOk).2.2.2.2.2.2
                                            apply wp_call_of_spec; apply hDet
                                            dsimp only [vals, Arg.val]
                                            refine ⟨mc.inBasis, hInB, hInOk, ?_⟩
                                            sym =>
                                              fsteps_nogrp
                                              · ftactic => exact Or.inr rfl
                                              · ftactic =>
                                                  have hle := bv64_sle0_true_prof
                                                    (v := profBasis3Det mc.inBasis)
                                                    (by unfold profInI64Range; omega)
                                                    (by assumption)
                                                  exact fail6_iff_prof fun hOk => by
                                                    have := hOk.2.2.2.2.2.2.2.2.1; omega
                                              · ftactic =>
                                                  have hdInPos := bv64_sle0_false_prof
                                                    (v := profBasis3Det mc.inBasis)
                                                    (by unfold profInI64Range; omega)
                                                    (by assumption)
                                                  have hdRawEq :
                                                      profBasis3Det mc.rawBasis =
                                                        -profBasis3Det mc.inBasis :=
                                                    householder_eq_implies_det_neg hnPos hHouseOk
                                                  have hdOutEq :
                                                      profBasis3Det mc.outBasis =
                                                        profBasis3Det mc.inBasis :=
                                                    householder_restored_preserves_det hnPos
                                                      hHouseOk hRestOk
                                                  apply wp_call_of_spec; apply hDet
                                                  dsimp only [vals, Arg.val]
                                                  refine ⟨mc.rawBasis, hRawB, hRawOk, ?_⟩
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hDet
                                                      dsimp only [vals, Arg.val]
                                                      refine ⟨mc.outBasis, hOutB, hOutOk, ?_⟩
                                                      sym =>
                                                        fsteps_nogrp
                                                        · ftactic => exact Or.inl rfl
                                                        · ftactic =>
                                                            exact ⟨fun _ => ⟨hnBnd, hnPos, hLoop,
                                                              hInOk, hRawOk, hOutOk, hHouseOk,
                                                              hRestOk, hdInPos, hdRawEq,
                                                              hdOutEq⟩, fun _ => rfl⟩

#assert_std3 brep_prof_check_mirror_det_flip_wp

/-! ## 6. `brep_toponame_edge_key_cmp_wp` (`4`) -/

public theorem brep_toponame_edge_key_cmp_wp (Γ : Env) :
    ∀ xs m Q X, brepTopoNameEdgeKeyCmpSpec xs m Q X →
      Func.wp Γ brep_toponame_edge_key_cmp.body xs m Q X := by
  dsimp [brep_toponame_edge_key_cmp]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, hQ⟩
  rcases hA with ⟨ha0, ha1, ha2, ha3, _, ha5, _, _, la0, la1, la2, la3, _, la5, _, _⟩
  rcases hB with ⟨hb0, hb1, hb2, hb3, _, hb5, _, _, lb0, lb1, lb2, lb3, _, lb5, _, _⟩
  unfold Func.wp brep_toponame_edge_key_cmp_body
  sym => fsteps_nogrp; ftactic =>
  apply wp_load32_prof la5; sym => fsteps_nogrp; ftactic =>
  apply wp_load32_prof lb5
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : a.key.entityKind < b.key.entityKind := by omega
        have hcmp : edgeKeyCmp a.key b.key = 0 := by unfold edgeKeyCmp profNatCmp3; simp [hlt]
        simpa [hcmp] using hQ
    · ftactic =>
        have hgt : b.key.entityKind < a.key.entityKind := by omega
        have hcmp : edgeKeyCmp a.key b.key = 2 := by
          unfold edgeKeyCmp profNatCmp3
          have hne : ¬ a.key.entityKind < b.key.entityKind := by omega
          simp [hne, hgt]
        simpa [hcmp] using hQ
    · ftactic =>
        have heqK : a.key.entityKind = b.key.entityKind := by omega
        apply wp_load32_prof la0; sym => fsteps_nogrp; ftactic =>
        apply wp_load32_prof lb0
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hlt : a.key.creatorFeature < b.key.creatorFeature := by omega
              have hcmp : edgeKeyCmp a.key b.key = 0 := by
                unfold edgeKeyCmp profNatCmp3; simp [heqK, hlt]
              simpa [hcmp] using hQ
          · ftactic =>
              have hgt : b.key.creatorFeature < a.key.creatorFeature := by omega
              have hcmp : edgeKeyCmp a.key b.key = 2 := by
                unfold edgeKeyCmp profNatCmp3
                have hne : ¬ a.key.creatorFeature < b.key.creatorFeature := by omega
                simp [heqK, hne, hgt]
              simpa [hcmp] using hQ
          · ftactic =>
              have heqC : a.key.creatorFeature = b.key.creatorFeature := by omega
              apply wp_load32_prof la1; sym => fsteps_nogrp; ftactic =>
              apply wp_load32_prof la2
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (aLo, aHi, ()) ml =>
                      m = ml ∧ aLo.toNat = edgeFaceLo a.key ∧ aHi.toNat = edgeFaceHi a.key)
                  · rintro _J0 ⟨aLo, aHi, ⟨⟩⟩ ml ⟨rfl, haLo, haHi⟩
                    dsimp only [Blocks.get]
                    sym => fsteps_nogrp; ftactic =>
                    apply wp_load32_prof lb1; sym => fsteps_nogrp; ftactic =>
                    apply wp_load32_prof lb2
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        apply wp_join_group (ts := [i64, i64])
                          (P := fun (bLo, bHi, ()) ml =>
                            m = ml ∧ bLo.toNat = edgeFaceLo b.key ∧ bHi.toNat = edgeFaceHi b.key)
                        · rintro _J1 ⟨bLo, bHi, ⟨⟩⟩ ml ⟨rfl, hbLo, hbHi⟩
                          dsimp only [Blocks.get]
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hlt : edgeFaceLo a.key < edgeFaceLo b.key := by omega
                                have hcmp : edgeKeyCmp a.key b.key = 0 := by
                                  unfold edgeKeyCmp profNatCmp3; simp [heqK, heqC, hlt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have hgt : edgeFaceLo b.key < edgeFaceLo a.key := by omega
                                have hcmp : edgeKeyCmp a.key b.key = 2 := by
                                  unfold edgeKeyCmp profNatCmp3
                                  have hne : ¬ edgeFaceLo a.key < edgeFaceLo b.key := by omega
                                  simp [heqK, heqC, hne, hgt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heqLo : edgeFaceLo a.key = edgeFaceLo b.key := by omega
                                have hlt : edgeFaceHi a.key < edgeFaceHi b.key := by omega
                                have hcmp : edgeKeyCmp a.key b.key = 0 := by
                                  unfold edgeKeyCmp profNatCmp3; simp [heqK, heqC, heqLo, hlt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heqLo : edgeFaceLo a.key = edgeFaceLo b.key := by omega
                                have hgt : edgeFaceHi b.key < edgeFaceHi a.key := by omega
                                have hcmp : edgeKeyCmp a.key b.key = 2 := by
                                  unfold edgeKeyCmp profNatCmp3
                                  have hne : ¬ edgeFaceHi a.key < edgeFaceHi b.key := by omega
                                  simp [heqK, heqC, heqLo, hne, hgt]
                                simpa [hcmp] using hQ
                            · ftactic =>
                                have heqLo : edgeFaceLo a.key = edgeFaceLo b.key := by omega
                                have heqHi : edgeFaceHi a.key = edgeFaceHi b.key := by omega
                                apply wp_load32_prof la3; sym => fsteps_nogrp; ftactic =>
                                apply wp_load32_prof lb3
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hlt : a.key.edgeRank < b.key.edgeRank := by omega
                                      have hcmp : edgeKeyCmp a.key b.key = 0 := by
                                        unfold edgeKeyCmp profNatCmp3
                                        simp [heqK, heqC, heqLo, heqHi, hlt]
                                      simpa [hcmp] using hQ
                                  · ftactic =>
                                      have hgt : b.key.edgeRank < a.key.edgeRank := by omega
                                      have hcmp : edgeKeyCmp a.key b.key = 2 := by
                                        unfold edgeKeyCmp profNatCmp3
                                        have hne : ¬ a.key.edgeRank < b.key.edgeRank := by omega
                                        simp [heqK, heqC, heqLo, heqHi, hne, hgt]
                                      simpa [hcmp] using hQ
                                  · ftactic =>
                                      have heqR : a.key.edgeRank = b.key.edgeRank := by omega
                                      have hcmp : edgeKeyCmp a.key b.key = 1 := by
                                        unfold edgeKeyCmp profNatCmp3
                                        simp [heqK, heqC, heqLo, heqHi, heqR]
                                      simpa [hcmp] using hQ
                        · intro J1 hJ1
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hgt : b.key.faceB < b.key.faceA := by omega
                                refine ⟨rfl, ?_, ?_⟩
                                · rw [bv32_zext64_toNat_prof _ hb2]; unfold edgeFaceLo; omega
                                · rw [bv32_zext64_toNat_prof _ hb1]; unfold edgeFaceHi; omega
                            · ftactic =>
                                have hle : b.key.faceA ≤ b.key.faceB := by omega
                                refine ⟨rfl, ?_, ?_⟩
                                · rw [bv32_zext64_toNat_prof _ hb1]; unfold edgeFaceLo; omega
                                · rw [bv32_zext64_toNat_prof _ hb2]; unfold edgeFaceHi; omega
                  · intro J0 hJ0
                    sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hgt : a.key.faceB < a.key.faceA := by omega
                          refine ⟨rfl, ?_, ?_⟩
                          · rw [bv32_zext64_toNat_prof _ ha2]; unfold edgeFaceLo; omega
                          · rw [bv32_zext64_toNat_prof _ ha1]; unfold edgeFaceHi; omega
                      · ftactic =>
                          have hle : a.key.faceA ≤ a.key.faceB := by omega
                          refine ⟨rfl, ?_, ?_⟩
                          · rw [bv32_zext64_toNat_prof _ ha1]; unfold edgeFaceLo; omega
                          · rw [bv32_zext64_toNat_prof _ ha2]; unfold edgeFaceHi; omega

#assert_std3 brep_toponame_edge_key_cmp_wp

/-! ## 7. `brep_toponame_check_edge_lineage_wp` (`5`) -/

private theorem zext32_eq_iff_prof {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_prof a ha, bv32_zext64_toNat_prof b hb] at hn
    exact hn
  · intro h; subst h; rfl

private theorem zext32_eq_bv_iff_prof {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h
    have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_prof a ha] at hn; exact hn
  · intro h
    apply BitVec.eq_of_toNat_eq
    rw [bv32_zext64_toNat_prof a ha]; exact h

private def EdgeEntryOk (entries : List EdgeLineageEntryModel) (feat : Nat)
    (k : Nat) (hk : k < entries.length) : Prop :=
  let e := entries[k]'hk
  e.key.entityKind = 1 ∧
  e.key.creatorFeature ≤ feat ∧
  e.key.faceA ≠ e.key.faceB ∧
  e.key.orientBit ≤ 1 ∧
  e.kept ≤ 1 ∧
  (e.kept = 1 → e.edgeIdx = ((entries.take k).filter fun x => x.kept == 1).length)

public theorem brep_toponame_check_edge_lineage_wp (Γ : Env)
    (hCmp : Γ.Has "brep_toponame_edge_key_cmp" brepTopoNameEdgeKeyCmpSpec) :
    ∀ xs m Q X, brepTopoNameCheckEdgeLineageSpec xs m Q X →
      Func.wp Γ brep_toponame_check_edge_lineage.body xs m Q X := by
  dsimp [brep_toponame_check_edge_lineage]
  rintro ⟨edgesPtr, nBv, featBv, ⟨⟩⟩ m Q X ⟨entries, rfl, ⟨hLen, hArr⟩, hQ⟩
  have hLen64 := bv64_ofNat_toNat_prof (n := entries.length) (by omega)
  unfold Func.wp brep_toponame_check_edge_lineage_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : entries.length = 0 := by
          have hbv : BitVec.ofNat 64 entries.length = 0#64 := by assumption
          have hn := congrArg BitVec.toNat hbv
          rw [hLen64] at hn; exact hn
        exact fail6_iff_prof fun hOk => by have := hOk.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hge : 2 ^ 32 ≤ featBv.toNat := by
          have h1 : (0x100000000 : BitVec 64).toNat ≤ featBv.toNat := by assumption
          have hM : (0x100000000 : BitVec 64).toNat = 2 ^ 32 := rfl; omega
        exact fail6_iff_prof fun hOk => by have := hOk.2.1; omega
    · ftactic =>
        have hPos : 0 < entries.length := Classical.byContradiction fun h0 => by
          have hne : BitVec.ofNat 64 entries.length ≠ 0#64 := by assumption
          have hz : entries.length = 0 := by omega
          exact hne (by simp [hz])
        have hFeat32 : featBv.toNat < 2 ^ 32 := by
          have h1 : ¬ (0x100000000 : BitVec 64).toNat ≤ featBv.toNat := by assumption
          have hM : (0x100000000 : BitVec 64).toNat = 2 ^ 32 := rfl; omega
        -- Loop 1: per-entry field invariants and sequential kept-edge indexing.
        floop_inv
          (inv := fun (keptCnt, i, ()) ml =>
            ml = m ∧ i.toNat ≤ entries.length ∧
            keptCnt.toNat = ((entries.take i.toNat).filter fun x => x.kept == 1).length ∧
            ∀ (k : Nat), k < i.toNat → ∀ (hk : k < entries.length),
              EdgeEntryOk entries featBv.toNat k hk)
          (μ := fun (_, i, ()) => entries.length - i.toNat)
        · fjump
          have h0 : (0 : BitVec 64).toNat = 0 := rfl
          exact ⟨rfl, Nat.zero_le _, by simp, fun k hk => by omega⟩
        · rename_i ih hiLe hKeptEq hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hiLt : i.toNat < entries.length := by
                  have : i.toNat < (BitVec.ofNat 64 entries.length).toNat := by assumption
                  omega
                have hKeptLeI : keptCnt.toNat ≤ i.toNat := by
                  rw [hKeptEq]
                  exact Nat.le_trans (List.length_filter_le _ _)
                    (by rw [List.length_take]; omega)
                have hi1Nat := bv64_add1_toNat_prof (x := i) (by omega)
                have hE := hArr i.toNat hiLt
                rw [← bv64_mul32_eq_prof] at hE
                rcases hE with ⟨hcf32, hfa32, hfb32, _, hori32, hkind32, hidx32, hkept32,
                  lcf, lfa, lfb, _, lori, lkind, lidx, lkept⟩
                let e := entries[i.toNat]'hiLt
                apply wp_load32_prof lcf; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_prof lfa; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_prof lfb; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_prof lori; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_prof lkind; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_prof lidx; sym => fsteps_nogrp; ftactic =>
                apply wp_load32_prof lkept
                sym =>
                  fsteps_nogrp
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hne : e.key.entityKind ≠ 1 := by
                        intro h1
                        exact (by assumption : BitVec.zeroExtend 64
                          (BitVec.ofNat 32 e.key.entityKind) ≠ 1#64)
                          ((zext32_eq_bv_iff_prof hkind32).mpr h1)
                      exact fail6_iff_prof fun hOk =>
                        hne (hOk.2.2.1 i.toNat hiLt).1
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have hgt : featBv.toNat < e.key.creatorFeature := by dsimp only [e]; omega
                      exact fail6_iff_prof fun hOk => by
                        have := (hOk.2.2.1 i.toNat hiLt).2.1; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have heq : e.key.faceA = e.key.faceB :=
                        (zext32_eq_iff_prof hfa32 hfb32).mp (by assumption)
                      exact fail6_iff_prof fun hOk =>
                        (hOk.2.2.1 i.toNat hiLt).2.2.1 heq
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have h1n : (1 : BitVec 64).toNat = 1 := rfl
                      have hgt : 1 < e.key.orientBit := by dsimp only [e]; omega
                      exact fail6_iff_prof fun hOk => by
                        have := (hOk.2.2.1 i.toNat hiLt).2.2.2.1; omega
                  · ftactic => exact Or.inr rfl
                  · ftactic =>
                      have h1n : (1 : BitVec 64).toNat = 1 := rfl
                      have hgt : 1 < e.kept := by dsimp only [e]; omega
                      exact fail6_iff_prof fun hOk => by
                        have := (hOk.2.2.1 i.toNat hiLt).2.2.2.2.1; omega
                  · ftactic =>
                      have h1n : (1 : BitVec 64).toNat = 1 := rfl
                      have hKind1 : e.key.entityKind = 1 := by
                        simpa using (zext32_eq_bv_iff_prof hkind32 (b := 1)).mp (by assumption)
                      have hCfLe : e.key.creatorFeature ≤ featBv.toNat := by dsimp only [e]; omega
                      have hFaceNe : e.key.faceA ≠ e.key.faceB :=
                        fun h => (by assumption : BitVec.zeroExtend 64
                          (BitVec.ofNat 32 e.key.faceA) ≠ BitVec.zeroExtend 64
                          (BitVec.ofNat 32 e.key.faceB)) ((zext32_eq_iff_prof hfa32 hfb32).mpr h)
                      have hOriLe1 : e.key.orientBit ≤ 1 := by dsimp only [e]; omega
                      have hKeptLe1 : e.kept ≤ 1 := by dsimp only [e]; omega
                      apply wp_join_group (ts := [])
                        (P := fun _ ml => m = ml ∧ (e.kept = 1 → e.edgeIdx = keptCnt.toNat))
                      · rintro _J0 ⟨⟩ ml ⟨rfl, hSeqCur⟩
                        dsimp only [Blocks.get]
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              change entries.length - (i + 1#64).toNat <
                                entries.length - i.toNat
                              omega
                          · ftactic =>
                              have hKeptAdd :
                                  (keptCnt + BitVec.zeroExtend 64
                                    (BitVec.ofNat 32 e.kept)).toNat =
                                  keptCnt.toNat + e.kept := by
                                rw [BitVec.toNat_add, bv32_zext64_toNat_prof _ hkept32,
                                  Nat.mod_eq_of_lt (by omega)]
                              refine ⟨rfl, by change (i + 1#64).toNat ≤ entries.length; omega,
                                ?_, fun k hk hkL => ?_⟩
                              · change (keptCnt + BitVec.zeroExtend 64
                                    (BitVec.ofNat 32 e.kept)).toNat =
                                  ((entries.take (i + 1#64).toNat).filter
                                    fun x => x.kept == 1).length
                                rw [hKeptAdd, hi1Nat,
                                  filter_take_succ_len_prof _ entries i.toNat hiLt, ← hKeptEq]
                                dsimp only [e]
                                rcases (by omega : (entries[i.toNat]'hiLt).kept = 0 ∨
                                    (entries[i.toNat]'hiLt).kept = 1) with hk0 | hk1
                                · simp [hk0]
                                · simp [hk1]
                              · change k < (i + 1#64).toNat at hk
                                by_cases hkeq : k = i.toNat
                                · subst hkeq
                                  exact ⟨hKind1, hCfLe, hFaceNe, hOriLe1, hKeptLe1,
                                    fun hk1 => by rw [hSeqCur hk1, hKeptEq]⟩
                                · exact hPrev k (by omega) hkL
                      · intro J0 hJ0
                        sym =>
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hk1 : e.kept = 1 := by
                                simpa using (zext32_eq_bv_iff_prof hkept32 (b := 1)).mp
                                  (by assumption)
                              have hne : e.edgeIdx ≠ keptCnt.toNat :=
                                fun h => (by assumption : BitVec.zeroExtend 64
                                  (BitVec.ofNat 32 e.edgeIdx) ≠ keptCnt)
                                  ((zext32_eq_bv_iff_prof hidx32).mpr h)
                              exact fail6_iff_prof fun hOk => by
                                have hseq := (hOk.2.2.1 i.toNat hiLt).2.2.2.2.2 hk1
                                exact hne (by rw [hseq, ← hKeptEq])
                          · ftactic =>
                              exact ⟨rfl, fun _ =>
                                (zext32_eq_bv_iff_prof hidx32).mp (by assumption)⟩
                          · ftactic =>
                              have hne1 : e.kept ≠ 1 :=
                                fun h => (by assumption : BitVec.zeroExtend 64
                                  (BitVec.ofNat 32 e.kept) ≠ 1#64)
                                  ((zext32_eq_bv_iff_prof hkept32 (b := 1#64)).mpr h)
                              exact ⟨rfl, fun h1 => absurd h1 hne1⟩
            · ftactic =>
                have hiEnd : i.toNat = entries.length := by
                  have hge : ¬ i.toNat < (BitVec.ofNat 64 entries.length).toNat := by assumption
                  omega
                have hAllEntries : ∀ (k : Nat) (hk : k < entries.length),
                    EdgeEntryOk entries featBv.toNat k hk :=
                  fun k hk => hPrev k (by omega) hk
                -- Loop 2: strict adjacent canonical provenance key order.
                floop_inv
                  (inv := fun (j, ()) ml =>
                    ml = m ∧ j.toNat + 1 ≤ entries.length ∧
                    ∀ (k : Nat), k < j.toNat → ∀ (hk : k + 1 < entries.length),
                      edgeKeyLt (entries[k]'(by omega)).key (entries[k + 1]'hk).key)
                  (μ := fun (j, ()) => entries.length - (j.toNat + 1))
                · fjump
                  have h0 : (0 : BitVec 64).toNat = 0 := rfl
                  exact ⟨rfl, by omega, fun k hk => by omega⟩
                · rename_i ihJ hjLe hAdjPrev
                  have hj1Nat := bv64_add1_toNat_prof (x := j) (by omega)
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hjLt : j.toNat + 1 < entries.length := by
                          have : (j + 1).toNat < (BitVec.ofNat 64 entries.length).toNat := by
                            assumption
                          change (j + 1#64).toNat < _ at this; omega
                        have hEj : EdgeLineageEntryAt (edgesPtr + j * (32 : BitVec 64))
                            (entries[j.toNat]'(by omega)) m := by
                          rw [bv64_mul32_eq_prof]; exact hArr j.toNat (by omega)
                        have hEj1 : EdgeLineageEntryAt (edgesPtr + (j + 1#64) * (32 : BitVec 64))
                            (entries[j.toNat + 1]'hjLt) m := by
                          rw [bv64_mul32_eq_prof, hj1Nat]; exact hArr (j.toNat + 1) hjLt
                        apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val]
                        refine ⟨entries[j.toNat]'(by omega), entries[j.toNat + 1]'hjLt,
                          hEj, hEj1, ?_⟩
                        sym =>
                          fsteps
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              refine fail6_iff_prof fun hOk => ?_
                              have hlt : edgeKeyCmp (entries[j.toNat]'(by omega)).key
                                  (entries[j.toNat + 1]'hjLt).key = 0 :=
                                hOk.2.2.2 j.toNat (j.toNat + 1) (by omega) hjLt (by omega)
                              exact (by assumption : BitVec.ofNat 64
                                (edgeKeyCmp (entries[j.toNat]'(by omega)).key
                                  (entries[j.toNat + 1]'hjLt).key) ≠ 0#64) (by simp [hlt])
                          · ftactic =>
                              change entries.length - ((j + 1#64).toNat + 1) <
                                entries.length - (j.toNat + 1)
                              omega
                          · ftactic =>
                              have hZero : edgeKeyCmp (entries[j.toNat]'(by omega)).key
                                  (entries[j.toNat + 1]'hjLt).key = 0 := by
                                have hbv : BitVec.ofNat 64
                                    (edgeKeyCmp (entries[j.toNat]'(by omega)).key
                                      (entries[j.toNat + 1]'hjLt).key) = 0#64 := by assumption
                                have hnat := congrArg BitVec.toNat hbv
                                rcases edgeKeyCmp_values (entries[j.toNat]'(by omega)).key
                                    (entries[j.toNat + 1]'hjLt).key with h | h | h <;>
                                  simp [h] at hnat ⊢
                              refine ⟨rfl, by change (j + 1#64).toNat + 1 ≤ entries.length; omega,
                                fun k hk hkL => ?_⟩
                              change k < (j + 1#64).toNat at hk
                              by_cases hkeq : k = j.toNat
                              · subst hkeq; exact hZero
                              · exact hAdjPrev k (by omega) hkL
                    · ftactic => exact Or.inl rfl
                    · ftactic =>
                        have hjEnd : j.toNat + 1 = entries.length := by
                          have hge : ¬ (j + 1).toNat < (BitVec.ofNat 64 entries.length).toNat := by
                            assumption
                          change ¬ (j + 1#64).toNat < _ at hge; omega
                        have hSorted : EdgeTableSorted entries :=
                          edgeTableSorted_of_adj entries fun k hk => hAdjPrev k (by omega) hk
                        exact ⟨fun _ => ⟨hPos, hFeat32, hAllEntries, hSorted⟩, fun _ => rfl⟩

#assert_std3 brep_toponame_check_edge_lineage_wp

/-! ## 8. Closed `SegCert`, `ModuleOk`, & `QbeUnit` (`brepProfilesCertUnit`) -/

@[expose] public def brepProfilesCertEnv : Env :=
  Env.ofTable brepProfilesCertSpecs

public theorem brepProfilesCertSegCert :
    SegCert [] brepProfilesCert_fns brepProfilesCertSpecs := by
  intro Γ _ hOwn
  have hBnd : Γ.Has "brep_prof_basis3_bounded" brepProfBasis3BoundedSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_bounded", [i64], [i64], brepProfBasis3BoundedSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hDet : Γ.Has "brep_prof_basis3_det" brepProfBasis3DetSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_det", [i64], [i64], brepProfBasis3DetSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hHouse : Γ.Has "brep_prof_basis3_householder_ok" brepProfBasis3HouseholderOkSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_householder_ok", [i64], [i64],
      brepProfBasis3HouseholderOkSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hRest : Γ.Has "brep_prof_basis3_restore_ok" brepProfBasis3RestoreOkSpec :=
    hOwn.has (e := ⟨"brep_prof_basis3_restore_ok", [i64, i64], [i64],
      brepProfBasis3RestoreOkSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  have hCmp : Γ.Has "brep_toponame_edge_key_cmp" brepTopoNameEdgeKeyCmpSpec :=
    hOwn.has (e := ⟨"brep_toponame_edge_key_cmp", [i64, i64], [i64],
      brepTopoNameEdgeKeyCmpSpec, false⟩)
      (by simp [brepProfilesCertSpecs]) (by xfree)
  simp only [TableImpl, brepProfilesCert_fns, brepProfilesCertSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_bounded_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_det_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_householder_ok_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_basis3_restore_ok_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_arc2d_exact_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_revolve_bounds_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_prof_check_mirror_det_flip_wp Γ hBnd hDet hHouse hRest⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_edge_key_cmp_wp Γ⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_toponame_check_edge_lineage_wp Γ hCmp⟩,
    trivial⟩

public theorem brepProfilesCertMod_checkAcyclic : brepProfilesCertMod.checkAcyclic = true := by
  decide +kernel

public theorem brepProfilesCert_allFns_wf : AllFns Fn.Wf brepProfilesCertMod.fns := by
  simp only [AllFns, brepProfilesCertMod, brepProfilesCert_fns]
  exact ⟨brep_prof_basis3_bounded_wf, brep_prof_basis3_det_wf,
    brep_prof_basis3_householder_ok_wf, brep_prof_basis3_restore_ok_wf,
    brep_prof_check_arc2d_exact_wf, brep_prof_check_revolve_bounds_wf,
    brep_prof_check_mirror_det_flip_wf, brep_toponame_edge_key_cmp_wf,
    brep_toponame_check_edge_lineage_wf, trivial⟩

public theorem brepProfilesCertSpecs_sigs :
    brepProfilesCertSpecs.map SpecEntry.sig = brepProfilesCertMod.fns.map Fn.sig := by
  rfl

public theorem brepProfilesCertMod_ok :
    ModuleOk brepProfilesCertEnv brepProfilesCertMod :=
  ModuleOk.ofCanonicalSigs brepProfilesCertMod_checkAcyclic brepProfilesCert_allFns_wf
    brepProfilesCertSpecs_sigs fun Γ hSat => brepProfilesCertSegCert Γ (Env.Sat.nil Γ) hSat

@[expose] public def brepProfilesCertUnit : QbeUnit :=
  ⟨brepProfilesCertMod, brepProfilesCertEnv, brepProfilesCertMod_ok⟩

#assert_std3 brepProfilesCertEnv
#assert_std3 brepProfilesCertSegCert
#assert_std3 brepProfilesCertMod_checkAcyclic
#assert_std3 brepProfilesCert_allFns_wf
#assert_std3 brepProfilesCertSpecs_sigs
#assert_std3 brepProfilesCertMod_ok
#assert_std3 brepProfilesCertUnit

end LeanQbe.T.Examples.BRep.Proofs
