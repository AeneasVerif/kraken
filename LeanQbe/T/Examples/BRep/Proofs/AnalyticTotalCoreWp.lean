/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Spec.AnalyticTotal
public import LeanQbe.T.Examples.BRep.Proofs.AnalyticTotalMath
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
# FrameCalc V2.10 Core WP Proofs for Track `T2b` `AnalyticTotal`
  (`BRep/Proofs/AnalyticTotalCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0` `maxHeartbeats` overrides, `100%` `#assert_std3`) WP proofs for `9` core functions
of `BRep/Src/AnalyticTotal.lean`:
1. `brep_atotal_jet_valid_wp` (`1`)
2. `brep_atotal_jet_lt_wp` (`2`)
3. `brep_atotal_swap_sectors_wp` (`3`)
4. `brep_atotal_sort_jet_sectors_wp` (`4`)
5. `brep_atotal_check_cell_signs_wp` (`5a`) & `brep_atotal_check_one_stack_wp` (`5`)
6. `brep_atotal_check_cad3d_wf_wp` (`6`)
7. `brep_atotal_check_one_vertex_star_wp` (`14`) & `brep_atotal_check_triple_vertex_star_wp` (`15`)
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
open LeanQbe.T.Examples.BRep.Src.AnalyticTotal
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Shared Load/Store, BitVec, & Separation-Logic Helpers -/

/-- Opaque wrapper hiding a universal postcondition `hQ` from `fsteps_nogrp`'s eager `apply`. -/
public def HoldPostAt (P : Prop) : Prop := P

public theorem wp_load32_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 32} {k : BitVec 32 → Expr Val Cont rs}
    (h : loadVal m i32 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i32 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_load64_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a : BitVec 64} {v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem wp_store32_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : BitVec 32} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i32 a) (hk : wp Γ Q X k (storeMem m i32 a v)) :
    wp Γ Q X (Expr.store (t := i32) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem wp_store64_at {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem bv32_zext64_toNat_at (n : Nat) (hn : n < 2 ^ 32) :
    (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = n := by
  have : (BitVec.zeroExtend 64 (BitVec.ofNat 32 n)).toNat = (n % 2 ^ 32) % 2 ^ 64 := by
    simp [BitVec.zeroExtend, BitVec.toNat_setWidth]
  rw [this, Nat.mod_eq_of_lt hn, Nat.mod_eq_of_lt (by omega)]

public theorem bv32_sext64_ofInt_at {v : Int} (hv : atotalInI32Range v) :
    BitVec.signExtend 64 (BitVec.ofInt 32 v) = BitVec.ofInt 64 v := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_signExtend_of_le (by decide), BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  unfold atotalInI32Range at hv
  simp only [Int.bmod_def]; omega

public theorem bv64_ofNat_toNat_at {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_add1_toNat_at {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show ((1 : BitVec 64)).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem bv64_mul8_at (base i : BitVec 64) :
    base + i * (8 : BitVec 64) = base + BitVec.ofNat 64 (8 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul32_at (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul64_at (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_mul128_at (base i : BitVec 64) :
    base + i * (128 : BitVec 64) = base + BitVec.ofNat 64 (128 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind

public theorem bv64_ofInt_toInt_at {v : Int} (hv : atotalInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; unfold atotalInI64Range at hv; omega

private theorem bv64_ofInt_toNat_int_at {v : Int} (hv : atotalInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_at hv
  rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt
  unfold atotalInI64Range at hv; split at h1 <;> split <;> omega

public theorem bv64_ofInt_eq_iff_at {a b : Int}
    (ha : atotalInI64Range a) (hb : atotalInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h; have hi := congrArg BitVec.toInt h
    rw [bv64_ofInt_toInt_at ha, bv64_ofInt_toInt_at hb] at hi; exact hi
  · intro h; subst h; rfl

public theorem bv64_ofInt_eq_zero_iff_at {v : Int} (hv : atotalInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 := by
  have hz : (0#64 : BitVec 64) = BitVec.ofInt 64 0 := rfl
  rw [hz]; exact bv64_ofInt_eq_iff_at hv (by unfold atotalInI64Range; omega)

public theorem bv64_ofInt_slt_true_iff_at {a b : Int}
    (ha : atotalInI64Range a) (hb : atotalInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_at ha, bv64_ofInt_toInt_at hb]

public theorem bv64_ofInt_slt_false_iff_at {a b : Int}
    (ha : atotalInI64Range a) (hb : atotalInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_at ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hle => by omega⟩

public theorem bv64_ofInt_sle_true_iff_at {a b : Int}
    (ha : atotalInI64Range a) (hb : atotalInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_at ha, bv64_ofInt_toInt_at hb]

public theorem bv64_ofInt_sle_false_iff_at {a b : Int}
    (ha : atotalInI64Range a) (hb : atotalInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := bv64_ofInt_sle_true_iff_at ha hb
  cases hcmp : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h
    exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h
    exact ⟨fun hf => (by cases hf), fun hlt => by omega⟩

public theorem bv64_ofInt_mul_at (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem bv64_ofInt_sub_at (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq
  rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega

private theorem bv64_shift_le_iff_at {v : Int} (hv : atotalInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔
      (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_at hv
  unfold atotalInI64Range at hv
  split at h
  · have hnat : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B =
        if (-(B : Int) ≤ v) then (v + (B : Int)).toNat + 2 ^ 64
        else (v + (B : Int) + 2 ^ 64).toNat := by split <;> omega
    rw [hsum]; split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega

public theorem bv64_shift_ok_1m_at {v : Int} (hv : atotalInI64Range v)
    (h : ¬ BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    atotalCoordBounded v := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  exact (bv64_shift_le_iff_at hv (B := 1048576) (by omega)).mp (by omega)

public theorem bv64_shift_fail_1m_at {v : Int} (hv : atotalInI64Range v)
    (h : BitVec.toNat (2097152 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (1048576 : BitVec 64)) % 2 ^ 64) :
    ¬ atotalCoordBounded v := by
  have h1 : BitVec.toNat (1048576 : BitVec 64) = 1048576 := rfl
  have h2 : BitVec.toNat (2097152 : BitVec 64) = 2097152 := rfl
  rw [h1, h2] at h
  intro hb; have := (bv64_shift_le_iff_at hv (B := 1048576) (by omega)).mpr hb; omega

public theorem bv64_or_eq_zero_iff_at (x y : BitVec 64) :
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

public theorem bv64_and1_eq_zero_iff_at (x : BitVec 64) :
    (x &&& 1#64) = 0#64 ↔ x.toNat % 2 = 0 := by
  constructor
  · intro h; have hn := congrArg BitVec.toNat h
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod] at hn; exact hn
  · intro h; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and, show (1#64 : BitVec 64).toNat = 1 from rfl,
      show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.and_one_is_mod]; exact h

public theorem zext32_eq_iff_at {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = BitVec.zeroExtend 64 (BitVec.ofNat 32 b) ↔
      a = b := by
  constructor
  · intro h; have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_at a ha, bv32_zext64_toNat_at b hb] at hn; exact hn
  · intro h; subst h; rfl

public theorem zext32_eq_bv_iff_at {a : Nat} {b : BitVec 64} (ha : a < 2 ^ 32) :
    BitVec.zeroExtend 64 (BitVec.ofNat 32 a) = b ↔ a = b.toNat := by
  constructor
  · intro h; have hn := congrArg BitVec.toNat h
    rw [bv32_zext64_toNat_at a ha] at hn; exact hn
  · intro h; apply BitVec.eq_of_toNat_eq; rw [bv32_zext64_toNat_at a ha]; exact h

public theorem fail0_iff_at {P : Prop} (hNot : ¬ P) : (0#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem fail6_iff_at {P : Prop} (hNot : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem loadVal_cell32 {a : BitVec 64} {v : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (cell (t := i32) a v ⋆ R) m) : loadVal m i32 a = some v :=
  loadVal_cell (t := i32) (by decide) h

public theorem store_cell32 {a : BitVec 64} {v0 : BitVec 32} (v : BitVec 32)
    {R : Mem 64 → Prop} {m : Mem 64} (h : (cell (t := i32) a v0 ⋆ R) m) :
    storeOk m i32 a ∧ (cell (t := i32) a v ⋆ R) (storeMem m i32 a v) :=
  store_cell (t := i32) v (by decide) h

public theorem array32_eight_eq_at (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3 ⋆
       cell (t := i32) (p + 16#64) w4 ⋆ cell (t := i32) (p + 20#64) w5 ⋆
       cell (t := i32) (p + 24#64) w6 ⋆ cell (t := i32) (p + 28#64) w7) := by
  funext m; simp only [array, Ty.bytes]
  have h4 : BitVec.ofNat 64 ((i32.size + 7) / 8) = 4#64 := rfl
  have h1 : p + 4#64 + 4#64 = p + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 8#64 + 4#64 = p + 12#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 12#64 + 4#64 = p + 16#64 := by rw [BitVec.add_assoc]; rfl
  have h4' : p + 16#64 + 4#64 = p + 20#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : p + 20#64 + 4#64 = p + 24#64 := by rw [BitVec.add_assoc]; rfl
  have h6 : p + 24#64 + 4#64 = p + 28#64 := by rw [BitVec.add_assoc]; rfl
  rw [h4, h1, h2, h3, h4', h5, h6]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem array32_eight_off80 (p : BitVec 64) (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 32) :
    array (t := i32) (p + 80#64) [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell (t := i32) (p + 80#64) w0 ⋆ cell (t := i32) (p + 84#64) w1 ⋆
       cell (t := i32) (p + 88#64) w2 ⋆ cell (t := i32) (p + 92#64) w3 ⋆
       cell (t := i32) (p + 96#64) w4 ⋆ cell (t := i32) (p + 100#64) w5 ⋆
       cell (t := i32) (p + 104#64) w6 ⋆ cell (t := i32) (p + 108#64) w7) := by
  rw [array32_eight_eq_at, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc,
    BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_assoc]; rfl

public theorem array32_four_eq_at (p : BitVec 64) (w0 w1 w2 w3 : BitVec 32) :
    array (t := i32) p [w0, w1, w2, w3] =
      (cell (t := i32) p w0 ⋆ cell (t := i32) (p + 4#64) w1 ⋆
       cell (t := i32) (p + 8#64) w2 ⋆ cell (t := i32) (p + 12#64) w3) := by
  funext m; simp only [array, Ty.bytes]
  have h4 : BitVec.ofNat 64 ((i32.size + 7) / 8) = 4#64 := rfl
  have h1 : p + 4#64 + 4#64 = p + 8#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 8#64 + 4#64 = p + 12#64 := by rw [BitVec.add_assoc]; rfl
  rw [h4, h1, h2]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem atotalJetSectorAt_to_ro {p : BitVec 64} {s : AtotalJetSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (AtotalJetSectorAt p s ⋆ R) m) :
    AtotalJetSectorRoAt p s m := by
  obtain ⟨m1, m2, hu, hdj, ⟨hRg, hMem⟩, hR⟩ := sep_iff.mp hm
  have hFull : (cell64 p (BitVec.ofInt 64 s.tx) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 s.ty) ⋆
      array64 (p + 16#64) (s.jetC.map (BitVec.ofInt 64)) ⋆
      array (t := i32) (p + 80#64)
        [ BitVec.ofNat 32 s.jetOrd, BitVec.ofNat 32 s.surfId, BitVec.ofNat 32 s.sideFlag,
          BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.faceId,
          BitVec.ofNat 32 s.orientBit, s.flags ] ⋆
      cell64 (p + 112#64) (BitVec.ofNat 64 s.branchId) ⋆
      cell64 (p + 120#64) (BitVec.ofNat 64 s.pad) ⋆ R) m := by
    have hsep := sep_iff.mpr ⟨m1, m2, hu, hdj, hMem, hR⟩; fperm hsep
  rw [array32_eight_off80] at hFull
  refine ⟨hRg,
    loadVal_cell64 (fperm% hFull : (cell64 p _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 8#64) _ ⋆ _) m),
    fun k hk => ?_,
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 80#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 84#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 88#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 92#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 96#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 100#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 104#64) _ ⋆ _) m),
    loadVal_cell32 (fperm% hFull : (cell (t := i32) (p + 108#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 112#64) _ ⋆ _) m),
    loadVal_cell64 (fperm% hFull : (cell64 (p + 120#64) _ ⋆ _) m)⟩
  have hlen : k < (s.jetC.map (BitVec.ofInt 64)).length := by simp [hRg.2.2.1]; exact hk
  have hl := loadVal_array64 hlen
    (fperm% hFull : (array64 (p + 16#64) (s.jetC.map (BitVec.ofInt 64)) ⋆ _) m)
  have hget : (s.jetC.map (BitVec.ofInt 64))[k]'hlen = BitVec.ofInt 64 (s.jetC.getD k 0) := by
    rw [List.getElem_map, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [hRg.2.2.1]; exact hk)]; rfl
  rwa [hget] at hl

public theorem atotalJetSectorArrayAt_append {base : BitVec 64}
    (xs ys : List AtotalJetSectorModel) :
    AtotalJetSectorArrayAt base (xs ++ ys) =
      (AtotalJetSectorArrayAt base xs ⋆
       AtotalJetSectorArrayAt (base + BitVec.ofNat 64 (128 * xs.length)) ys) := by
  induction xs generalizing base with
  | nil =>
      funext m; simp only [List.nil_append, AtotalJetSectorArrayAt, List.length_nil, Nat.mul_zero,
        BitVec.add_zero]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
  | cons x xs ih =>
      funext m
      have hptr : base + 128#64 + BitVec.ofNat 64 (128 * xs.length) =
          base + BitVec.ofNat 64 (128 * (xs.length + 1)) := by
        rw [BitVec.add_assoc]; congr 1; wnf_omega
      simp only [List.cons_append, AtotalJetSectorArrayAt, List.length_cons]
      rw [ih (base := base + 128#64), hptr]
      exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem atotalJetSectorArrayAt_focus {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {i : Nat} (hi : i < xs.length) :
    AtotalJetSectorArrayAt base xs =
      (AtotalJetSectorArrayAt base (xs.take i) ⋆
       AtotalJetSectorAt (base + BitVec.ofNat 64 (128 * i)) (xs[i]'hi) ⋆
       AtotalJetSectorArrayAt (base + BitVec.ofNat 64 (128 * (i + 1))) (xs.drop (i + 1))) := by
  have hsp : xs = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by
    calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      _ = xs.take i ++ (xs[i]'hi :: xs.drop (i + 1)) := by rw [List.drop_eq_getElem_cons hi]
  have hEq : AtotalJetSectorArrayAt base xs =
      AtotalJetSectorArrayAt base (xs.take i ++ (xs[i]'hi :: xs.drop (i + 1))) :=
    congrArg (AtotalJetSectorArrayAt base) hsp
  rw [hEq, atotalJetSectorArrayAt_append, List.length_take_of_le (by omega)]
  simp only [AtotalJetSectorArrayAt]
  have hptr : base + BitVec.ofNat 64 (128 * i) + 128#64 =
      base + BitVec.ofNat 64 (128 * (i + 1)) := by
    rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hptr]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem atotalJetSectorArrayAt_focus_pair {base : BitVec 64}
    {xs : List AtotalJetSectorModel} {i : Nat} (hi : i + 1 < xs.length) :
    AtotalJetSectorArrayAt base xs =
      (AtotalJetSectorArrayAt base (xs.take i) ⋆
       AtotalJetSectorAt (base + BitVec.ofNat 64 (128 * i)) (xs[i]'(by omega)) ⋆
       AtotalJetSectorAt (base + BitVec.ofNat 64 (128 * (i + 1))) (xs[i + 1]'hi) ⋆
       AtotalJetSectorArrayAt (base + BitVec.ofNat 64 (128 * (i + 2))) (xs.drop (i + 2))) := by
  have hsp : xs = xs.take i ++ (xs[i]'(by omega) :: xs[i + 1]'hi :: xs.drop (i + 2)) := by
    calc xs = xs.take i ++ xs.drop i := (List.take_append_drop i xs).symm
      _ = xs.take i ++ (xs[i]'(by omega) :: xs.drop (i + 1)) := by
          rw [List.drop_eq_getElem_cons (by omega)]
      _ = xs.take i ++ (xs[i]'(by omega) :: xs[i + 1]'hi :: xs.drop (i + 2)) := by
          rw [List.drop_eq_getElem_cons hi]
  have hEq : AtotalJetSectorArrayAt base xs =
      AtotalJetSectorArrayAt base
        (xs.take i ++ (xs[i]'(by omega) :: xs[i + 1]'hi :: xs.drop (i + 2))) :=
    congrArg (AtotalJetSectorArrayAt base) hsp
  rw [hEq, atotalJetSectorArrayAt_append, List.length_take_of_le (by omega)]
  simp only [AtotalJetSectorArrayAt]
  have hp1 : base + BitVec.ofNat 64 (128 * i) + 128#64 =
      base + BitVec.ofNat 64 (128 * (i + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hp2 : base + BitVec.ofNat 64 (128 * (i + 1)) + 128#64 =
      base + BitVec.ofNat 64 (128 * (i + 2)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hp1, hp2]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem atotalJetSectorArrayAt_swap_pair {base : BitVec 64}
    {xs : List AtotalJetSectorModel} {i : Nat} (hi : i + 1 < xs.length) :
    AtotalJetSectorArrayAt base (atotalSwapAt xs i (i + 1)) =
      (AtotalJetSectorArrayAt base (xs.take i) ⋆
       AtotalJetSectorAt (base + BitVec.ofNat 64 (128 * i)) (xs[i + 1]'hi) ⋆
       AtotalJetSectorAt (base + BitVec.ofNat 64 (128 * (i + 1))) (xs[i]'(by omega)) ⋆
       AtotalJetSectorArrayAt (base + BitVec.ofNat 64 (128 * (i + 2))) (xs.drop (i + 2))) := by
  have h1 : xs.getD i default = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (i + 1) default = xs[i + 1]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  have hEq : atotalSwapAt xs i (i + 1) =
      xs.take i ++ (xs[i + 1]'hi :: xs[i]'(by omega) :: xs.drop (i + 2)) := by
    unfold atotalSwapAt; rw [h1, h2]
    apply List.ext_getElem
    · simp; omega
    · intro k hk1 hk2
      by_cases hlt : k < i
      · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
          List.getElem_append_left (by simp; omega), List.getElem_take]
      · by_cases heq : k = i
        · subst heq
          rw [List.getElem_set_ne (by omega), List.getElem_set_self,
            List.getElem_append_right (by simp; omega)]
          have hm : (xs.take k).length = k := List.length_take_of_le (by omega)
          simp [hm]
        · by_cases hs : k = i + 1
          · subst hs
            rw [List.getElem_set_self, List.getElem_append_right (by simp; omega)]
            have hm : (xs.take i).length = i := List.length_take_of_le (by omega)
            simp [hm]
          · rw [List.getElem_set_ne (by omega), List.getElem_set_ne (by omega),
              List.getElem_append_right (by simp; omega)]
            have hm : (xs.take i).length = i := List.length_take_of_le (by omega)
            have hsub : k - (xs.take i).length = (k - i - 2) + 2 := by omega
            simp only [hsub, List.getElem_cons_succ, List.getElem_drop]; congr 1; omega
  rw [hEq, atotalJetSectorArrayAt_append, List.length_take_of_le (by omega)]
  simp only [AtotalJetSectorArrayAt]
  have hp1 : base + BitVec.ofNat 64 (128 * i) + 128#64 =
      base + BitVec.ofNat 64 (128 * (i + 1)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  have hp2 : base + BitVec.ofNat 64 (128 * (i + 1)) + 128#64 =
      base + BitVec.ofNat 64 (128 * (i + 2)) := by rw [BitVec.add_assoc]; congr 1; wnf_omega
  rw [hp1, hp2]; funext m; exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

public theorem atotalJetSectorArrayAt_to_ro {base : BitVec 64} {xs : List AtotalJetSectorModel}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : xs.length < 2 ^ 56)
    (hm : (AtotalJetSectorArrayAt base xs ⋆ R) m) :
    AtotalJetSectorRoArrayAt base xs m := by
  refine ⟨hlen, fun i hi => ?_⟩
  rw [atotalJetSectorArrayAt_focus hi] at hm
  exact atotalJetSectorAt_to_ro (fperm% hm : (AtotalJetSectorAt _ _ ⋆ _) m)

/-! ## 2. `brep_atotal_jet_valid_wp` (`1`) -/

public theorem brep_atotal_jet_valid_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalJetValidSpec xs m Q X →
      Func.wp Γ brep_atotal_jet_valid.body xs m Q X := by
  dsimp [brep_atotal_jet_valid]
  rintro ⟨sPtr, ⟨⟩⟩ m Q X ⟨s, hS, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 0#64) →
      (rc = 1#64 ↔ atotalJetValid s) → Q (rc, ()) m) := hQ
  clear hQ
  have hF0 : HoldPostAt (¬ atotalJetValid s → Q (0#64, ()) m) := fun hN =>
    hHold 0#64 (Or.inr rfl) (fail0_iff_at hN)
  rcases hS with ⟨⟨htxR, htyR, hlenC, hcR, hjo32, _, _, _, _, _, _, _, _⟩,
    ltx, lty, lc, ljo, _, _, _, _, _, _, _, _, _⟩
  have hjoSW := bv32_zext64_toNat_at s.jetOrd hjo32
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h8N : BitVec.toNat (8 : BitVec 64) = 8 := rfl
  unfold Func.wp brep_atotal_jet_valid_body
  sym =>
    fsteps_nogrp; ftactic => apply wp_load32_at ljo
    fsteps_nogrp
    · ftactic =>
        exact hF0 fun h => by have := h.2.1; have h0 : s.jetOrd = 0 := by rw [← hjoSW, hc]; rfl
                              omega
    · ftactic =>
        exact hF0 fun h => by have := h.2.2.1; unfold atotalMaxJetOrd at this; omega
    · ftactic =>
        rename_i hne0
        have hjoLo : 1 ≤ s.jetOrd := by
          have : (BitVec.setWidth 64 (BitVec.ofNat 32 s.jetOrd)).toNat ≠ 0 := fun h0 =>
            hne0 (BitVec.eq_of_toNat_eq (by omega))
          omega
        have hjoHi : s.jetOrd ≤ 8 := by omega
        sym =>
          fsteps_nogrp; ftactic => apply wp_load64_at ltx
          fsteps_nogrp; ftactic => apply wp_load64_at lty
          fsteps_nogrp
          · ftactic => exact hF0 fun h => bv64_shift_fail_1m_at htxR hc h.2.2.2.1
          · ftactic => exact hF0 fun h => bv64_shift_fail_1m_at htyR hc h.2.2.2.2.1
          · ftactic =>
              obtain ⟨hx0, hy0⟩ := (bv64_or_eq_zero_iff_at _ _).mp hc
              have hx := (bv64_ofInt_eq_zero_iff_at htxR).mp hx0
              have hy := (bv64_ofInt_eq_zero_iff_at htyR).mp hy0
              exact hF0 fun h => by rcases h.2.2.2.2.2.1 with h1 | h2 <;> omega
          · ftactic =>
              rename_i htxOk htyOk
              have htxB := bv64_shift_ok_1m_at htxR htxOk
              have htyB := bv64_shift_ok_1m_at htyR htyOk
              have hnz : s.tx ≠ 0 ∨ s.ty ≠ 0 := by
                apply Classical.byContradiction; intro h; apply hc
                change (BitVec.ofInt 64 s.tx ||| BitVec.ofInt 64 s.ty) = 0#64
                rw [bv64_or_eq_zero_iff_at]
                exact ⟨(bv64_ofInt_eq_zero_iff_at htxR).mpr (Classical.byContradiction fun h1 =>
                  h (Or.inl h1)), (bv64_ofInt_eq_zero_iff_at htyR).mpr
                    (Classical.byContradiction fun h2 => h (Or.inr h2))⟩
              floop_inv
                (inv := fun (k, ()) ml =>
                  ml = m ∧ k.toNat ≤ 8 ∧
                  (∀ j, j < k.toNat → atotalCoordBounded (s.jetC.getD j 0)) ∧
                  (∀ j, s.jetOrd ≤ j → j < k.toNat → s.jetC.getD j 0 = 0))
                (μ := fun (k, ()) => 8 - k.toNat)
              · fjump; exact ⟨rfl, by omega, fun _ hj => by omega, fun _ _ hj => by omega⟩
              · rename_i ih hkLe hBndPrev hZeroPrev
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hkLt : k.toNat < 8 := by omega
                      have hk1Nat := bv64_add1_toNat_at (x := k) (by omega)
                      have lck := lc k.toNat hkLt; rw [← bv64_mul8_at] at lck
                      have hckR := hcR k.toNat hkLt
                      sym =>
                        fsteps_nogrp; ftactic => apply wp_load64_at lck
                        fsteps_nogrp
                        · ftactic =>
                            exact hF0 fun h =>
                              bv64_shift_fail_1m_at hckR hc (h.2.2.2.2.2.2.1 k.toNat hkLt)
                        · ftactic =>
                            have hckB := bv64_shift_ok_1m_at hckR hc
                            apply wp_join_group (ts := [])
                              (P := fun () ml =>
                                ml = m ∧ (s.jetOrd ≤ k.toNat → s.jetC.getD k.toNat 0 = 0))
                            · rintro _Jk ⟨⟩ ml ⟨rfl, hzk⟩
                              sym =>
                                fsteps_nogrp
                                · ftactic => omega
                                · ftactic =>
                                    refine ⟨rfl, by omega, fun j hj => ?_, fun j hj1 hj2 => ?_⟩
                                    · by_cases hje : j = k.toNat
                                      · subst hje; exact hckB
                                      · exact hBndPrev j (by omega)
                                    · by_cases hje : j = k.toNat
                                      · subst hje; exact hzk hj1
                                      · exact hZeroPrev j hj1 (by omega)
                            · intro _Jk _hJk
                              sym =>
                                fsteps_nogrp
                                · ftactic =>
                                    rename_i hgeBv
                                    exact hF0 fun h =>
                                      hc ((bv64_ofInt_eq_zero_iff_at hckR).mpr
                                        (h.2.2.2.2.2.2.2 k.toNat (by omega) hkLt))
                                · ftactic =>
                                    exact ⟨rfl, fun _ => (bv64_ofInt_eq_zero_iff_at hckR).mp hc⟩
                                · ftactic => exact ⟨rfl, fun hge => by omega⟩
                  · ftactic =>
                      have hk8 : k.toNat = 8 := by omega
                      rw [hk8] at hBndPrev hZeroPrev
                      exact hHold 1#64 (Or.inl rfl)
                        ⟨fun _ => ⟨hlenC, hjoLo, hjoHi, htxB, htyB, hnz, hBndPrev, hZeroPrev⟩,
                         fun _ => rfl⟩

#assert_std3 brep_atotal_jet_valid_wp

/-! ## 3. `brep_atotal_jet_lt_wp` (`2`) -/

private theorem atotalHalfPlane_eq_zero_iff (tx ty : Int) :
    atotalHalfPlane tx ty = 0 ↔ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold atotalHalfPlane; split <;> simp [*]

private theorem atotalHalfPlane_eq_one_iff (tx ty : Int) :
    atotalHalfPlane tx ty = 1 ↔ ¬ (0 < ty ∨ (ty = 0 ∧ 0 < tx)) := by
  unfold atotalHalfPlane; split <;> simp [*]

private theorem atotalJetVecLtFrom_step_eq (a b : List Int) (k rem : Nat)
    (heq : a.getD k 0 = b.getD k 0) :
    atotalJetVecLtFrom a b k (rem + 1) = atotalJetVecLtFrom a b (k + 1) rem := by
  change (if a.getD k 0 < b.getD k 0 then true
    else if b.getD k 0 < a.getD k 0 then false
    else atotalJetVecLtFrom a b (k + 1) rem) = _
  rw [heq]; simp only [Int.lt_irrefl, ↓reduceIte]

public theorem brep_atotal_jet_lt_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalJetLtSpec xs m Q X →
      Func.wp Γ brep_atotal_jet_lt.body xs m Q X := by
  dsimp [brep_atotal_jet_lt]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, hA, hB, haVal, hbVal, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 0#64) →
      (rc = 1#64 ↔ atotalJetLt a b) → Q (rc, ()) m) := hQ
  clear hQ
  have hF0 : HoldPostAt (¬ atotalJetLt a b → Q (0#64, ()) m) := fun hN =>
    hHold 0#64 (Or.inr rfl) (fail0_iff_at hN)
  have hT1 : HoldPostAt (atotalJetLt a b → Q (1#64, ()) m) := fun hY =>
    hHold 1#64 (Or.inl rfl) ⟨fun _ => hY, fun _ => rfl⟩
  rcases hA with ⟨⟨haxR, hayR, _, hcaR, _, _, _, _, _, _, _, _, _⟩,
    lax, lay, lca, _, _, _, _, _, _, _, _, _, _⟩
  rcases hB with ⟨⟨hbxR, hbyR, _, hcbR, _, _, _, _, _, _, _, _, _⟩,
    lbx, lby, lcb, _, _, _, _, _, _, _, _, _, _⟩
  have h0R : atotalInI64Range 0 := by unfold atotalInI64Range; omega
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h8N : BitVec.toNat (8 : BitVec 64) = 8 := rfl
  have hCrR := atotalJetLt_cross_in_i64 haVal hbVal
  have hHaLt : atotalHalfPlane a.tx a.ty < 2 := by unfold atotalHalfPlane; split <;> omega
  have hHbLt : atotalHalfPlane b.tx b.ty < 2 := by unfold atotalHalfPlane; split <;> omega
  have hHaN := bv64_ofNat_toNat_at (n := atotalHalfPlane a.tx a.ty) (by omega)
  have hHbN := bv64_ofNat_toNat_at (n := atotalHalfPlane b.tx b.ty) (by omega)
  have hCrEq : BitVec.ofInt 64 a.tx * BitVec.ofInt 64 b.ty -
      BitVec.ofInt 64 a.ty * BitVec.ofInt 64 b.tx =
      BitVec.ofInt 64 (a.tx * b.ty - a.ty * b.tx) := by
    rw [bv64_ofInt_mul_at, bv64_ofInt_mul_at, bv64_ofInt_sub_at]
  unfold Func.wp brep_atotal_jet_lt_body
  sym =>
    fsteps_nogrp; ftactic => apply wp_load64_at lax
    fsteps_nogrp; ftactic => apply wp_load64_at lay
    fsteps_nogrp; ftactic => apply wp_load64_at lbx
    fsteps_nogrp; ftactic => apply wp_load64_at lby
    fsteps_nogrp
    ftactic =>
      apply wp_join_group (ts := [i64])
        (P := fun (ha, ()) ml => m = ml ∧ ha = BitVec.ofNat 64 (atotalHalfPlane a.tx a.ty))
      · rintro _J0 ⟨ha, ⟨⟩⟩ ml ⟨rfl, rfl⟩
        sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_join_group (ts := [i64])
              (P := fun (hb, ()) ml => m = ml ∧ hb = BitVec.ofNat 64 (atotalHalfPlane b.tx b.ty))
            · rintro _J1 ⟨hb, ⟨⟩⟩ ml ⟨rfl, rfl⟩
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have hlt : atotalHalfPlane a.tx a.ty < atotalHalfPlane b.tx b.ty := by omega
                    have hne : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true :=
                      bne_iff_ne.mpr (by omega)
                    exact hT1 (by unfold atotalJetLt atotalJetLtBool; dsimp only; simp [hne, hlt])
                · ftactic =>
                    rename_i hneBv
                    have hne : (atotalHalfPlane a.tx a.ty != atotalHalfPlane b.tx b.ty) = true :=
                      bne_iff_ne.mpr fun hEq => hneBv (by rw [hEq])
                    exact hF0 fun h => by
                      unfold atotalJetLt atotalJetLtBool at h; dsimp only at h
                      simp only [hne, ↓reduceIte, decide_eq_true_eq] at h; omega
                · ftactic =>
                    rename_i hEqBv
                    have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat hEqBv; rwa [hHaN, hHbN] at hn
                    rw [hCrEq] at hc
                    have hPos := (bv64_ofInt_slt_true_iff_at h0R hCrR).mp hc
                    exact hT1 (by
                      unfold atotalJetLt atotalJetLtBool; dsimp only
                      simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hPos, ↓reduceIte])
                · ftactic =>
                    rename_i hEqBv _
                    have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat hEqBv; rwa [hHaN, hHbN] at hn
                    rw [hCrEq] at hc
                    have hNeg := (bv64_ofInt_slt_true_iff_at hCrR h0R).mp hc
                    exact hF0 fun h => by
                      unfold atotalJetLt atotalJetLtBool at h; dsimp only at h
                      have hnp : ¬ 0 < a.tx * b.ty - a.ty * b.tx := by omega
                      simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hnp, hNeg,
                        ↓reduceIte] at h
                · ftactic =>
                    rename_i hEqBv hCrNPos
                    have hEqH : atotalHalfPlane a.tx a.ty = atotalHalfPlane b.tx b.ty := by
                      have hn := congrArg BitVec.toNat hEqBv; rwa [hHaN, hHbN] at hn
                    rw [hCrEq] at hCrNPos hc
                    have hCrLe := (bv64_ofInt_slt_false_iff_at h0R hCrR).mp hCrNPos
                    have hCrGe := (bv64_ofInt_slt_false_iff_at hCrR h0R).mp hc
                    have hCr0 : a.tx * b.ty - a.ty * b.tx = 0 := by omega
                    have hLtEq : atotalJetLt a b ↔
                        atotalJetVecLtFrom a.jetC b.jetC 0 8 = true := by
                      unfold atotalJetLt atotalJetLtBool; dsimp only
                      simp only [hEqH, bne_self_eq_false, Bool.false_eq_true, hCr0, Int.lt_irrefl,
                        ↓reduceIte]
                    floop_inv
                      (inv := fun (k, ()) ml =>
                        ml = m ∧ k.toNat ≤ 8 ∧
                        (atotalJetVecLtFrom a.jetC b.jetC 0 8 =
                          atotalJetVecLtFrom a.jetC b.jetC k.toNat (8 - k.toNat)))
                      (μ := fun (k, ()) => 8 - k.toNat)
                    · fjump; exact ⟨rfl, by omega, by rw [h0N]⟩
                    · rename_i ih hkLe hVecEq
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            have hkLt : k.toNat < 8 := by omega
                            have hk1Nat := bv64_add1_toNat_at (x := k) (by omega)
                            have la := lca k.toNat hkLt; rw [← bv64_mul8_at] at la
                            have lb := lcb k.toNat hkLt; rw [← bv64_mul8_at] at lb
                            have hRa := hcaR k.toNat hkLt; have hRb := hcbR k.toNat hkLt
                            have hsub : 8 - k.toNat = (8 - (k.toNat + 1)) + 1 := by omega
                            sym =>
                              fsteps_nogrp; ftactic => apply wp_load64_at la
                              fsteps_nogrp; ftactic => apply wp_load64_at lb
                              fsteps_nogrp
                              · ftactic =>
                                  have hlt := (bv64_ofInt_slt_true_iff_at hRa hRb).mp hc
                                  exact hT1 (hLtEq.mpr (by
                                    rw [hVecEq, hsub]; unfold atotalJetVecLtFrom; dsimp only
                                    simp only [hlt, ↓reduceIte]))
                              · ftactic =>
                                  have hgt := (bv64_ofInt_slt_true_iff_at hRb hRa).mp hc
                                  have hnl : ¬ a.jetC.getD k.toNat 0 < b.jetC.getD k.toNat 0 := by
                                    omega
                                  exact hF0 fun h => by
                                    have hv := hLtEq.mp h
                                    rw [hVecEq, hsub] at hv; unfold atotalJetVecLtFrom at hv
                                    dsimp only at hv; simp only [hnl, hgt, ↓reduceIte] at hv
                                    cases hv
                              · ftactic => omega
                              · ftactic =>
                                  rename_i hNlt
                                  have hge := (bv64_ofInt_slt_false_iff_at hRa hRb).mp hNlt
                                  have hle := (bv64_ofInt_slt_false_iff_at hRb hRa).mp hc
                                  refine ⟨rfl, by omega, ?_⟩
                                  rw [hk1Nat, hVecEq, hsub,
                                    atotalJetVecLtFrom_step_eq _ _ _ _ (by omega)]
                        · ftactic =>
                            have hk8 : k.toNat = 8 := by omega
                            rw [hk8] at hVecEq
                            exact hF0 fun h => by
                              have hv := hLtEq.mp h; rw [hVecEq] at hv
                              simp [atotalJetVecLtFrom] at hv
            · intro _J1 _hJ1
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact ⟨rfl, by rw [(atotalHalfPlane_eq_zero_iff b.tx b.ty).mpr
                      (Or.inl ((bv64_ofInt_slt_true_iff_at h0R hbyR).mp hc))]; rfl⟩
                · ftactic =>
                    rename_i _ hby0Bv
                    exact ⟨rfl, by rw [(atotalHalfPlane_eq_zero_iff b.tx b.ty).mpr
                      (Or.inr ⟨(bv64_ofInt_eq_zero_iff_at hbyR).mp hby0Bv,
                        (bv64_ofInt_slt_true_iff_at h0R hbxR).mp hc⟩)]; rfl⟩
                · ftactic =>
                    rename_i hbyNPos hby0Bv
                    have := (bv64_ofInt_slt_false_iff_at h0R hbyR).mp hbyNPos
                    have := (bv64_ofInt_eq_zero_iff_at hbyR).mp hby0Bv
                    have := (bv64_ofInt_slt_false_iff_at h0R hbxR).mp hc
                    exact ⟨rfl, by rw [(atotalHalfPlane_eq_one_iff b.tx b.ty).mpr (by omega)]; rfl⟩
                · ftactic =>
                    rename_i hbyNPos
                    have := (bv64_ofInt_slt_false_iff_at h0R hbyR).mp hbyNPos
                    have hne : b.ty ≠ 0 := fun h0 => hc ((bv64_ofInt_eq_zero_iff_at hbyR).mpr h0)
                    exact ⟨rfl, by rw [(atotalHalfPlane_eq_one_iff b.tx b.ty).mpr (by omega)]; rfl⟩
      · intro _J0 _hJ0
        sym =>
          fsteps_nogrp
          · ftactic =>
              exact ⟨rfl, by rw [(atotalHalfPlane_eq_zero_iff a.tx a.ty).mpr
                (Or.inl ((bv64_ofInt_slt_true_iff_at h0R hayR).mp hc))]; rfl⟩
          · ftactic =>
              rename_i _ hay0Bv
              exact ⟨rfl, by rw [(atotalHalfPlane_eq_zero_iff a.tx a.ty).mpr
                (Or.inr ⟨(bv64_ofInt_eq_zero_iff_at hayR).mp hay0Bv,
                  (bv64_ofInt_slt_true_iff_at h0R haxR).mp hc⟩)]; rfl⟩
          · ftactic =>
              rename_i hayNPos hay0Bv
              have := (bv64_ofInt_slt_false_iff_at h0R hayR).mp hayNPos
              have := (bv64_ofInt_eq_zero_iff_at hayR).mp hay0Bv
              have := (bv64_ofInt_slt_false_iff_at h0R haxR).mp hc
              exact ⟨rfl, by rw [(atotalHalfPlane_eq_one_iff a.tx a.ty).mpr (by omega)]; rfl⟩
          · ftactic =>
              rename_i hayNPos
              have := (bv64_ofInt_slt_false_iff_at h0R hayR).mp hayNPos
              have hne : a.ty ≠ 0 := fun h0 => hc ((bv64_ofInt_eq_zero_iff_at hayR).mpr h0)
              exact ⟨rfl, by rw [(atotalHalfPlane_eq_one_iff a.tx a.ty).mpr (by omega)]; rfl⟩

#assert_std3 brep_atotal_jet_lt_wp

/-! ## 4. `brep_atotal_swap_sectors_wp` (`3`) -/

private theorem list_swap_prefix_done {α : Type} (xs ys : List α) (hx : xs.length = 8)
    (hy : ys.length = 8) :
    (ys.take 8 ++ xs.drop 8) = ys ∧ (xs.take 8 ++ ys.drop 8) = xs := by
  constructor
  · rw [← hy, List.take_length, hy, ← hx, List.drop_length, List.append_nil]
  · rw [← hx, List.take_length, hx, ← hy, List.drop_length, List.append_nil]

private theorem list_swap_prefix_step {α : Type} (xs ys : List α) {k : Nat}
    (hx : xs.length = 8) (hy : ys.length = 8) (hk : k < 8) :
    ((ys.take k ++ xs.drop k).set k (ys[k]'(by omega))) = ys.take (k + 1) ++ xs.drop (k + 1) ∧
    ((xs.take k ++ ys.drop k).set k (xs[k]'(by omega))) = xs.take (k + 1) ++ ys.drop (k + 1) := by
  have aux : ∀ (u v : List α) (hu : u.length = 8) (hv : v.length = 8),
      ((v.take k ++ u.drop k).set k (v[k]'(by omega))) = v.take (k + 1) ++ u.drop (k + 1) := by
    intro u v hu hv
    have hlt : (v.take k).length = k := List.length_take_of_le (by omega)
    rw [List.set_append]
    simp only [hlt, Nat.lt_irrefl, ↓reduceIte, Nat.sub_self]
    rw [List.drop_eq_getElem_cons (by omega), List.set_cons_zero,
      List.take_succ_eq_append_getElem (by omega), List.append_assoc]
    rfl
  exact ⟨aux xs ys hx hy, aux ys xs hy hx⟩

private abbrev secW32 (s : AtotalJetSectorModel) : List (BitVec 32) :=
  [ BitVec.ofNat 32 s.jetOrd, BitVec.ofNat 32 s.surfId, BitVec.ofNat 32 s.sideFlag,
    BitVec.ofNat 32 s.cellBelow, BitVec.ofNat 32 s.cellAbove, BitVec.ofNat 32 s.faceId,
    BitVec.ofNat 32 s.orientBit, s.flags ]

public theorem brep_atotal_swap_sectors_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalSwapSectorsSpec xs m Q X →
      Func.wp Γ brep_atotal_swap_sectors.body xs m Q X := by
  dsimp [brep_atotal_swap_sectors]
  rintro ⟨aPtr, bPtr, ⟨⟩⟩ m Q X ⟨a, b, R, hm, hQ⟩
  obtain ⟨mAB, mR, hu1, hd1, hmAB, hmR⟩ := sep_iff.mp hm
  obtain ⟨mA, mB, hu2, hd2, ⟨hRgA, hMemA⟩, ⟨hRgB, hMemB⟩⟩ := sep_iff.mp hmAB
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h8N : BitVec.toNat (8 : BitVec 64) = 8 := rfl
  have hSep : ((cell64 aPtr (BitVec.ofInt 64 a.tx) ⋆ cell64 (aPtr + 8#64) (BitVec.ofInt 64 a.ty) ⋆
      array64 (aPtr + 16#64) (a.jetC.map (BitVec.ofInt 64)) ⋆
      array (t := i32) (aPtr + 80#64) (secW32 a) ⋆
      cell64 (aPtr + 112#64) (BitVec.ofNat 64 a.branchId) ⋆
      cell64 (aPtr + 120#64) (BitVec.ofNat 64 a.pad)) ⋆
     (cell64 bPtr (BitVec.ofInt 64 b.tx) ⋆ cell64 (bPtr + 8#64) (BitVec.ofInt 64 b.ty) ⋆
      array64 (bPtr + 16#64) (b.jetC.map (BitVec.ofInt 64)) ⋆
      array (t := i32) (bPtr + 80#64) (secW32 b) ⋆
      cell64 (bPtr + 112#64) (BitVec.ofNat 64 b.branchId) ⋆
      cell64 (bPtr + 120#64) (BitVec.ofNat 64 b.pad)) ⋆ R) m :=
    sep_iff.mpr ⟨mAB, mR, hu1, hd1, sep_iff.mpr ⟨mA, mB, hu2, hd2, hMemA, hMemB⟩, hmR⟩
  let xs0 := a.jetC.map (BitVec.ofInt 64); let ys0 := b.jetC.map (BitVec.ofInt 64)
  have hxsLen : xs0.length = 8 := by simp [xs0, hRgA.2.2.1]
  have hysLen : ys0.length = 8 := by simp [ys0, hRgB.2.2.1]
  let RestJet : Mem 64 → Prop :=
    cell64 aPtr (BitVec.ofInt 64 b.tx) ⋆ cell64 (aPtr + 8#64) (BitVec.ofInt 64 b.ty) ⋆
    array (t := i32) (aPtr + 80#64) (secW32 a) ⋆
    cell64 (aPtr + 112#64) (BitVec.ofNat 64 a.branchId) ⋆
    cell64 (aPtr + 120#64) (BitVec.ofNat 64 a.pad) ⋆
    cell64 bPtr (BitVec.ofInt 64 a.tx) ⋆ cell64 (bPtr + 8#64) (BitVec.ofInt 64 a.ty) ⋆
    array (t := i32) (bPtr + 80#64) (secW32 b) ⋆
    cell64 (bPtr + 112#64) (BitVec.ofNat 64 b.branchId) ⋆
    cell64 (bPtr + 120#64) (BitVec.ofNat 64 b.pad) ⋆ R
  unfold Func.wp brep_atotal_swap_sectors_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (k, ()) ml =>
          k.toNat ≤ 8 ∧
          (array64 (aPtr + 16#64) (ys0.take k.toNat ++ xs0.drop k.toNat) ⋆
           array64 (bPtr + 16#64) (xs0.take k.toNat ++ ys0.drop k.toNat) ⋆ RestJet) ml)
        (μ := fun (k, ()) => 8 - k.toNat)
      · fjump
        refine ⟨by omega, ?_⟩
        rw [h0N, List.take_zero, List.drop_zero, List.nil_append]
        rename_i hStepM _ _; fperm hStepM
      · rename_i ml ih hkLe hMemK
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < 8 := by omega
              have hk1Nat := bv64_add1_toNat_at (x := k) (by omega); omega
          · ftactic =>
              rename_i _ pk2h _ _ pk1h _ _ _ _ pk3h _ hStepM
              have hkLt : k.toNat < 8 := by omega
              have hk1Nat := bv64_add1_toNat_at (x := k) (by omega)
              have hkDiv : (k * 8#64).toNat / 8 = k.toNat := by c0_grind
              have hgetA : (ys0.take k.toNat ++ xs0.drop k.toNat)[k.toNat]'(by
                  simp [hxsLen, hysLen]; omega) = xs0[k.toNat]'(by omega) := by
                rw [List.getElem_append_right (by simp [hysLen]; omega)]
                have hm' := List.length_take_of_le (l := ys0) (i := k.toNat) (by omega); simp [hm']
              have hgetB : (xs0.take k.toNat ++ ys0.drop k.toNat)[k.toNat]'(by
                  simp [hxsLen, hysLen]; omega) = ys0[k.toNat]'(by omega) := by
                rw [List.getElem_append_right (by simp [hxsLen]; omega)]
                have hm' := List.length_take_of_le (l := xs0) (i := k.toNat) (by omega); simp [hm']
              obtain ⟨hsA, hsB⟩ := list_swap_prefix_step xs0 ys0 hxsLen hysLen hkLt
              rw [pk2h, pk3h, pk1h] at hStepM; simp only [hkDiv, hgetA, hgetB, hsA, hsB] at hStepM
              refine ⟨by omega, ?_⟩; rw [hk1Nat]; fperm hStepM
          · ftactic =>
              have hk8 : k.toNat = 8 := by omega
              rw [hk8] at hMemK
              obtain ⟨hdA, hdB⟩ := list_swap_prefix_done xs0 ys0 hxsLen hysLen
              rw [hdA, hdB] at hMemK; dsimp only [RestJet, secW32] at hMemK
              rw [array32_eight_off80 aPtr, array32_eight_off80 bPtr] at hMemK
              sym =>
                fsteps_nogrp
                ftactic =>
                  rename_i mEnd hEndM
                  have hFin : ((cell64 aPtr (BitVec.ofInt 64 b.tx) ⋆
                      cell64 (aPtr + 8#64) (BitVec.ofInt 64 b.ty) ⋆
                      array64 (aPtr + 16#64) (b.jetC.map (BitVec.ofInt 64)) ⋆
                      array (t := i32) (aPtr + 80#64) (secW32 b) ⋆
                      cell64 (aPtr + 112#64) (BitVec.ofNat 64 b.branchId) ⋆
                      cell64 (aPtr + 120#64) (BitVec.ofNat 64 b.pad)) ⋆
                     (cell64 bPtr (BitVec.ofInt 64 a.tx) ⋆
                      cell64 (bPtr + 8#64) (BitVec.ofInt 64 a.ty) ⋆
                      array64 (bPtr + 16#64) (a.jetC.map (BitVec.ofInt 64)) ⋆
                      array (t := i32) (bPtr + 80#64) (secW32 a) ⋆
                      cell64 (bPtr + 112#64) (BitVec.ofNat 64 a.branchId) ⋆
                      cell64 (bPtr + 120#64) (BitVec.ofNat 64 a.pad)) ⋆ R) mEnd := by
                    dsimp only [secW32]; rw [array32_eight_off80 aPtr, array32_eight_off80 bPtr]
                    fperm hEndM
                  obtain ⟨f12, f3, huA, hdA, hf12, hf3⟩ := sep_iff.mp hFin
                  obtain ⟨f1, f2, huB, hdB, hf1, hf2⟩ := sep_iff.mp hf12
                  exact sep_iff.mpr ⟨f12, f3, huA, hdA,
                    sep_iff.mpr ⟨f1, f2, huB, hdB, ⟨hRgB, hf1⟩, ⟨hRgA, hf2⟩⟩, hf3⟩

#assert_std3 brep_atotal_swap_sectors_wp

/-! ## 5. `brep_atotal_sort_jet_sectors_wp` (`4`) -/

private theorem atotalSwapAt_all_valid {xs : List AtotalJetSectorModel} {i : Nat}
    (hi : i + 1 < xs.length)
    (hval : ∀ (k : Nat) (hk : k < xs.length), atotalJetValid (xs[k]'hk)) :
    ∀ (k : Nat) (hk : k < (atotalSwapAt xs i (i + 1)).length),
      atotalJetValid ((atotalSwapAt xs i (i + 1))[k]'hk) := by
  have hlen : (atotalSwapAt xs i (i + 1)).length = xs.length := by unfold atotalSwapAt; simp
  intro k hk
  unfold atotalSwapAt
  have h1 : xs.getD i default = xs[i]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (i + 1) default = xs[i + 1]'hi := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  simp only [h1, h2]
  by_cases hks : k = i + 1
  · subst hks; rw [List.getElem_set_self]; exact hval i (by omega)
  · rw [List.getElem_set_ne (by omega)]
    by_cases hki : k = i
    · subst hki; rw [List.getElem_set_self]; exact hval (k + 1) hi
    · rw [List.getElem_set_ne (by omega)]; exact hval k (by omega)

private theorem atotalInsertDown_step_lt {xs : List AtotalJetSectorModel} {j : Nat}
    (hj : j + 1 < xs.length)
    (hlt : atotalJetLt (xs[j]'(by omega)) (xs[j + 1]'hj)) :
    atotalInsertDown xs (j + 1) = some xs := by
  unfold atotalJetLt at hlt
  have h1 : xs.getD j default = xs[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (j + 1) default = xs[j + 1]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  simp only [atotalInsertDown, h1, h2, hlt, ↓reduceIte]

private theorem atotalInsertDown_step_gt {xs : List AtotalJetSectorModel} {j : Nat}
    (hj : j + 1 < xs.length)
    (hnlt : ¬ atotalJetLt (xs[j]'(by omega)) (xs[j + 1]'hj))
    (hgt : atotalJetLt (xs[j + 1]'hj) (xs[j]'(by omega))) :
    atotalInsertDown xs (j + 1) = atotalInsertDown (atotalSwapAt xs j (j + 1)) j := by
  unfold atotalJetLt at hgt
  have h1 : xs.getD j default = xs[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (j + 1) default = xs[j + 1]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hnf : atotalJetLtBool (xs[j]'(by omega)) (xs[j + 1]'hj) = false :=
    Bool.eq_false_iff.mpr hnlt
  rw [atotalInsertDown]
  simp only [h1, h2, hnf, Bool.false_eq_true, hgt, ↓reduceIte]

private theorem atotalInsertDown_step_none {xs : List AtotalJetSectorModel} {j : Nat}
    (hj : j + 1 < xs.length)
    (hnlt : ¬ atotalJetLt (xs[j]'(by omega)) (xs[j + 1]'hj))
    (hngt : ¬ atotalJetLt (xs[j + 1]'hj) (xs[j]'(by omega))) :
    atotalInsertDown xs (j + 1) = none := by
  unfold atotalInsertDown
  have h1 : xs.getD j default = xs[j]'(by omega) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]; rfl
  have h2 : xs.getD (j + 1) default = xs[j + 1]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; rfl
  have hnf1 : atotalJetLtBool (xs[j]'(by omega)) (xs[j + 1]'hj) = false :=
    Bool.eq_false_iff.mpr hnlt
  have hnf2 : atotalJetLtBool (xs[j + 1]'hj) (xs[j]'(by omega)) = false :=
    Bool.eq_false_iff.mpr hngt
  simp only [h1, h2, hnf1, hnf2, Bool.false_eq_true, ↓reduceIte]

private theorem atotalSortJetSectors_eq_loop {xs : List AtotalJetSectorModel}
    (hlo : 2 ≤ xs.length) (hhi : xs.length ≤ atotalMaxSectors) :
    atotalSortJetSectors xs = atotalInsertLoop xs 1 (xs.length - 1) := by
  unfold atotalSortJetSectors
  have hf : (decide (xs.length < 2) || decide (xs.length > atotalMaxSectors)) = false := by
    simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
  simp only [hf, Bool.false_eq_true, ↓reduceIte]

public theorem brep_atotal_sort_jet_sectors_wp (Γ : Env)
    (hVal : Γ.Has "brep_atotal_jet_valid" brepAtotalJetValidSpec)
    (hLt : Γ.Has "brep_atotal_jet_lt" brepAtotalJetLtSpec)
    (hSwap : Γ.Has "brep_atotal_swap_sectors" brepAtotalSwapSectorsSpec) :
    ∀ xs m Q X, brepAtotalSortJetSectorsSpec xs m Q X →
      Func.wp Γ brep_atotal_sort_jet_sectors.body xs m Q X := by
  dsimp [brep_atotal_sort_jet_sectors]
  rintro ⟨secPtr, nBv, ⟨⟩⟩ m Q X ⟨sectors, R, hnEq, hn56, hm, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64) (m' : Mem 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ 2 ≤ sectors.length ∧ sectors.length ≤ atotalMaxSectors ∧
        (∀ (k : Nat) (hk : k < sectors.length), atotalJetValid (sectors[k]'hk)) ∧
        (atotalSortJetSectors sectors).isSome = true) →
      (rc = 1#64 → ∃ out, atotalSortJetSectors sectors = some out ∧
        (AtotalJetSectorArrayAt secPtr out ⋆ R) m') →
      (rc = 6#64 → ∃ out, out.length = sectors.length ∧
        (AtotalJetSectorArrayAt secPtr out ⋆ R) m') → Q (rc, ()) m') := hQ
  clear hQ
  have hF6 : HoldPostAt (∀ m' out, out.length = sectors.length →
      (AtotalJetSectorArrayAt secPtr out ⋆ R) m' →
      ¬ (2 ≤ sectors.length ∧ sectors.length ≤ atotalMaxSectors ∧
        (∀ (k : Nat) (hk : k < sectors.length), atotalJetValid (sectors[k]'hk)) ∧
        (atotalSortJetSectors sectors).isSome = true) → Q (6#64, ()) m') := fun m' out hl hM hN =>
    hHold 6#64 m' (Or.inr rfl) (fail6_iff_at hN) (fun h => absurd h (by decide))
      (fun _ => ⟨out, hl, hM⟩)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_sort_jet_sectors_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hF6 m sectors rfl hm fun h => by have := h.1; omega
    · ftactic => exact hF6 m sectors rfl hm fun h => by have := h.2.1; omega
    · ftactic =>
        rename_i hloBv
        have hlo : 2 ≤ sectors.length := by omega
        have hhi : sectors.length ≤ atotalMaxSectors := by dsimp only [atotalMaxSectors]; omega
        have hSortEq := atotalSortJetSectors_eq_loop hlo hhi
        floop_inv
          (inv := fun (v, ()) ml =>
            ml = m ∧ v.toNat ≤ sectors.length ∧
            ∀ (k : Nat) (hk : k < sectors.length), k < v.toNat → atotalJetValid (sectors[k]'hk))
          (μ := fun (v, ()) => sectors.length - v.toNat)
        · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
        · rename_i ih hvLe hValPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hvLt : v.toNat < sectors.length := by omega
                have hv1Nat := bv64_add1_toNat_at (x := v) (by omega)
                have hRo := (atotalJetSectorArrayAt_to_ro hn56 hm).2 v.toNat hvLt
                rw [← bv64_mul128_at] at hRo
                apply wp_call_of_spec; apply hVal
                dsimp only [vals, Arg.val, brepAtotalJetValidSpec]
                refine ⟨sectors[v.toNat]'hvLt, hRo, fun rc hrc hiff => ?_⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      exact hF6 m sectors rfl hm fun h => hc (hiff.mpr (h.2.2.1 v.toNat hvLt))
                  · ftactic => omega
                  · ftactic =>
                      have hvv := hiff.mp hc
                      refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
                      by_cases hke : k = v.toNat
                      · subst hke; exact hvv
                      · exact hValPrev k hk (by omega)
            · ftactic =>
                have hvEq : v.toNat = sectors.length := by omega
                have hAllVal : ∀ (k : Nat) (hk : k < sectors.length),
                    atotalJetValid (sectors[k]'hk) := fun k hk => hValPrev k hk (by omega)
                floop_inv
                  (inv := fun (i, ()) ml =>
                    1 ≤ i.toNat ∧ i.toNat ≤ sectors.length ∧
                    ∃ cur : List AtotalJetSectorModel,
                      cur.length = sectors.length ∧
                      (∀ (k : Nat) (hk : k < cur.length), atotalJetValid (cur[k]'hk)) ∧
                      atotalInsertLoop cur i.toNat (sectors.length - i.toNat) =
                        atotalInsertLoop sectors 1 (sectors.length - 1) ∧
                      (AtotalJetSectorArrayAt secPtr cur ⋆ R) ml)
                  (μ := fun (i, ()) => sectors.length - i.toNat)
                · fjump; exact ⟨by omega, by omega, sectors, rfl, hAllVal, by rw [h1N], hm⟩
                · rename_i ml ihI hi1 hiLe cur hCurLen hCurVal hLoopEq hCurMem
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        have hiLt : i.toNat < sectors.length := by omega
                        have hi1Nat := bv64_add1_toNat_at (x := i) (by omega)
                        have hRemSub : sectors.length - i.toNat =
                            (sectors.length - (i.toNat + 1)) + 1 := by omega
                        floop_inv
                          (inv := fun (j, done, ()) ml2 =>
                            j.toNat ≤ i.toNat ∧ (done = 0#64 ∨ done = 1#64) ∧
                            ∃ cur' : List AtotalJetSectorModel,
                              cur'.length = sectors.length ∧
                              (∀ (k : Nat) (hk : k < cur'.length), atotalJetValid (cur'[k]'hk)) ∧
                              (if done = 0#64 then atotalInsertDown cur' j.toNat else some cur') =
                                atotalInsertDown cur i.toNat ∧
                              (AtotalJetSectorArrayAt secPtr cur' ⋆ R) ml2)
                          (μ := fun (j, done, ()) => if done = 0#64 then j.toNat + 1 else 0)
                        · fjump; exact ⟨by omega, Or.inl rfl, cur, hCurLen, hCurVal, rfl, hCurMem⟩
                        · rename_i ml2 ihJ hjLe hDoneB cur' hLen' hVal' hDownEq hMem'
                          apply wp_join_group (ts := [])
                            (P := fun () mlEx =>
                              atotalInsertDown cur i.toNat = some cur' ∧
                              (AtotalJetSectorArrayAt secPtr cur' ⋆ R) mlEx)
                          · rintro _Jex ⟨⟩ mlEx ⟨hDownSome, hMemEx⟩
                            sym =>
                              fsteps_nogrp
                              · ftactic => omega
                              · ftactic =>
                                  refine ⟨by omega, by omega, cur', hLen', hVal', ?_, hMemEx⟩
                                  rw [hi1Nat, ← hLoopEq, hRemSub]
                                  simp only [atotalInsertLoop, hDownSome]
                          · intro _Jex _hJex
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  rename_i hjPosBv
                                  have hjPos : 0 < j.toNat := by omega
                                  have hDone0 : done = 0#64 := hc
                                  rw [ite_eq_left_iff.mpr (fun h => absurd hDone0 h)] at hDownEq
                                  have hPrvNat : (j - (1 : BitVec 64)).toNat = j.toNat - 1 := by
                                    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), h1N]
                                  have hjLt' : j.toNat < cur'.length := by omega
                                  have hpLt' : j.toNat - 1 < cur'.length := by omega
                                  have hPrvSucc : (j.toNat - 1) + 1 = j.toNat := by omega
                                  have hRo' := atotalJetSectorArrayAt_to_ro (by omega) hMem'
                                  have hRoPrv : AtotalJetSectorRoAt
                                      (secPtr + (j - (1 : BitVec 64)) * 128)
                                      (cur'[j.toNat - 1]'hpLt') ml2 := by
                                    rw [bv64_mul128_at, hPrvNat]; exact hRo'.2 (j.toNat - 1) hpLt'
                                  have hRoCur : AtotalJetSectorRoAt (secPtr + j * 128)
                                      (cur'[j.toNat]'hjLt') ml2 := by
                                    rw [bv64_mul128_at]; exact hRo'.2 j.toNat hjLt'
                                  apply wp_join_group (ts := [i64, i64])
                                    (P := fun (jn, dn, ()) mlN =>
                                      (if dn = 0#64 then jn.toNat + 1 else 0) <
                                        (if done = 0#64 then j.toNat + 1 else 0) ∧
                                      jn.toNat ≤ i.toNat ∧ (dn = 0#64 ∨ dn = 1#64) ∧
                                      ∃ curN : List AtotalJetSectorModel,
                                        curN.length = sectors.length ∧
                                        (∀ (k : Nat) (hk : k < curN.length),
                                          atotalJetValid (curN[k]'hk)) ∧
                                        (if dn = 0#64 then atotalInsertDown curN jn.toNat
                                          else some curN) = atotalInsertDown cur i.toNat ∧
                                        (AtotalJetSectorArrayAt secPtr curN ⋆ R) mlN)
                                  · rintro _Jstep ⟨jn, dn, ⟨⟩⟩ mlN ⟨hDec, hInv⟩
                                    sym => fsteps_nogrp; · ftactic => exact hDec
                                           · ftactic => exact hInv
                                  · intro _Jstep _hJstep
                                    sym =>
                                      fsteps_nogrp
                                      ftactic =>
                                        apply wp_call_of_spec; apply hLt
                                        dsimp only [vals, Arg.val, brepAtotalJetLtSpec]
                                        refine ⟨cur'[j.toNat - 1]'hpLt', cur'[j.toNat]'hjLt',
                                          hRoPrv, hRoCur, hVal' _ hpLt', hVal' _ hjLt',
                                          fun rc1 hrc1 hiff1 => ?_⟩
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              have hstep : atotalInsertDown cur' j.toNat =
                                                  some cur' := by
                                                simpa [hPrvSucc] using
                                                  atotalInsertDown_step_lt (xs := cur')
                                                    (j := j.toNat - 1) (by omega)
                                                    (by simpa [hPrvSucc] using hiff1.mp hc)
                                              have h10 : (1 : BitVec 64) ≠ 0#64 := by decide
                                              refine ⟨by rw [hDone0]; simp,
                                                hjLe, Or.inr rfl, cur', hLen', hVal', ?_, hMem'⟩
                                              simp only [h10, ↓reduceIte]; rw [← hstep, hDownEq]
                                          · ftactic =>
                                              have hnlt1 : ¬ atotalJetLt (cur'[j.toNat - 1]'hpLt')
                                                  (cur'[j.toNat]'hjLt') := fun h => hc (hiff1.mpr h)
                                              apply wp_call_of_spec; apply hLt
                                              dsimp only [vals, Arg.val, brepAtotalJetLtSpec]
                                              refine ⟨cur'[j.toNat]'hjLt', cur'[j.toNat - 1]'hpLt',
                                                hRoCur, hRoPrv, hVal' _ hjLt', hVal' _ hpLt',
                                                fun rc2 hrc2 hiff2 => ?_⟩
                                              sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                    have hgt1 := hiff2.mp hc
                                                    have hPairMem := hMem'
                                                    rw [atotalJetSectorArrayAt_focus_pair
                                                      (i := j.toNat - 1) (by omega)] at hPairMem
                                                    have hPtr1 :
                                                        secPtr + (j - (1 : BitVec 64)) * 128 =
                                                        secPtr + BitVec.ofNat 64
                                                          (128 * (j.toNat - 1)) := by
                                                      rw [bv64_mul128_at, hPrvNat]
                                                    have hPtr2 : secPtr + j * 128 =
                                                        secPtr + BitVec.ofNat 64
                                                          (128 * ((j.toNat - 1) + 1)) := by
                                                      rw [bv64_mul128_at, hPrvSucc]
                                                    rw [← hPtr1, ← hPtr2] at hPairMem
                                                    apply wp_call_of_spec; apply hSwap
                                                    dsimp only [vals, Arg.val,
                                                      brepAtotalSwapSectorsSpec]
                                                    refine ⟨cur'[j.toNat - 1]'hpLt',
                                                      cur'[(j.toNat - 1) + 1]'(by omega),
                                                      (AtotalJetSectorArrayAt secPtr
                                                         (cur'.take (j.toNat - 1)) ⋆
                                                       AtotalJetSectorArrayAt
                                                         (secPtr + BitVec.ofNat 64
                                                           (128 * ((j.toNat - 1) + 2)))
                                                         (cur'.drop ((j.toNat - 1) + 2)) ⋆ R),
                                                      by fperm hPairMem, fun mSw hSw => ?_⟩
                                                    have hSwArr : (AtotalJetSectorArrayAt secPtr
                                                        (atotalSwapAt cur' (j.toNat - 1)
                                                          ((j.toNat - 1) + 1)) ⋆ R) mSw := by
                                                      rw [atotalJetSectorArrayAt_swap_pair
                                                        (i := j.toNat - 1) (by omega),
                                                        ← hPtr1, ← hPtr2]; fperm hSw
                                                    sym =>
                                                      fsteps_nogrp
                                                      ftactic =>
                                                        have hstep := atotalInsertDown_step_gt
                                                          (xs := cur') (j := j.toNat - 1)
                                                          (by omega)
                                                          (by simpa [hPrvSucc] using hnlt1)
                                                          (by simpa [hPrvSucc] using hgt1)
                                                        refine ⟨by rw [hDone0]; simp; omega,
                                                          by omega, Or.inl hDone0,
                                                          atotalSwapAt cur' (j.toNat - 1)
                                                            ((j.toNat - 1) + 1),
                                                          by unfold atotalSwapAt; simp [hLen'],
                                                          atotalSwapAt_all_valid (by omega) hVal',
                                                          ?_, hSwArr⟩
                                                        rw [hDone0]; simp only [↓reduceIte, hPrvNat]
                                                        rw [← hstep, hPrvSucc, hDownEq]
                                                · ftactic =>
                                                    have hngt1 : ¬ atotalJetLt
                                                        (cur'[j.toNat]'hjLt')
                                                        (cur'[j.toNat - 1]'hpLt') := fun h =>
                                                      hc (hiff2.mpr h)
                                                    have hNoneD : atotalInsertDown cur i.toNat =
                                                        none := by
                                                      rw [← hDownEq]
                                                      simpa [hPrvSucc] using
                                                        atotalInsertDown_step_none (xs := cur')
                                                          (j := j.toNat - 1) (by omega)
                                                          (by simpa [hPrvSucc] using hnlt1)
                                                          (by simpa [hPrvSucc] using hngt1)
                                                    have hNoneLoop : atotalInsertLoop sectors 1
                                                        (sectors.length - 1) = none := by
                                                      rw [← hLoopEq, hRemSub]
                                                      simp only [atotalInsertLoop, hNoneD]
                                                    exact hF6 ml2 cur' hLen' hMem' fun h => by
                                                      have hs := h.2.2.2
                                                      rw [hSortEq, hNoneLoop] at hs; cases hs
                              · ftactic =>
                                  refine ⟨?_, hMem'⟩
                                  rcases hDoneB with rfl | rfl
                                  · exact absurd rfl hc
                                  · have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
                                    rw [ite_eq_right_iff.mpr (fun h => absurd h h10)] at hDownEq
                                    exact hDownEq.symm
                              · ftactic =>
                                  refine ⟨?_, hMem'⟩
                                  rcases hDoneB with rfl | rfl
                                  · have hj0 : j.toNat = 0 := by omega
                                    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), hj0] at hDownEq
                                    exact hDownEq.symm
                                  · have h10 : (1#64 : BitVec 64) ≠ 0#64 := by decide
                                    rw [ite_eq_right_iff.mpr (fun h => absurd h h10)] at hDownEq
                                    exact hDownEq.symm
                    · ftactic =>
                        have hiEq : i.toNat = sectors.length := by omega
                        rw [hiEq, Nat.sub_self, atotalInsertLoop] at hLoopEq
                        exact hHold 1#64 ml (Or.inl rfl)
                          ⟨fun _ => ⟨hlo, hhi, hAllVal, by rw [hSortEq, ← hLoopEq]; rfl⟩,
                           fun _ => rfl⟩
                          (fun _ => ⟨cur, by rw [hSortEq, ← hLoopEq], hCurMem⟩)
                          (fun h => absurd h (by decide))

#assert_std3 brep_atotal_sort_jet_sectors_wp

/-! ## 6. `brep_atotal_check_one_stack_wp` (`5`) & `brep_atotal_check_cad3d_wf_wp` (`6`) -/

public theorem cell3Arr_at_idx_at {p : BitVec 64} {xs : List AtotalCadCell3Model} {m : Mem 64}
    (hArr : AtotalCadCell3RoArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    AtotalCadCell3RoAt (p + k * (64 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul64_at, hEq]; exact hArr.2 idx hk

public theorem baseArr_at_idx_at {p : BitVec 64} {xs : List AtotalBaseCell2DModel} {m : Mem 64}
    (hArr : AtotalBaseCell2DRoArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    AtotalBaseCell2DRoAt (p + k * (32 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul32_at, hEq]; exact hArr.2 idx hk

public theorem baseArr_at_bv_at {p : BitVec 64} {xs : List AtotalBaseCell2DModel} {m : Mem 64}
    (hArr : AtotalBaseCell2DRoArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    AtotalBaseCell2DRoAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_at]; exact hArr.2 k.toNat hk

public theorem adjArr_at_bv_at {p : BitVec 64} {xs : List AtotalCadAdjModel} {m : Mem 64}
    (hArr : AtotalCadAdjRoArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    AtotalCadAdjRoAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_at]; exact hArr.2 k.toNat hk

private theorem atotalStackPrefixSum_step (base : List AtotalBaseCell2DModel) (b : Nat)
    (hb : b < base.length) :
    atotalStackPrefixSum base (b + 1) = atotalStackPrefixSum base b + (base[b]'hb).stackLen := by
  rw [atotalStackPrefixSum, List.getElem?_eq_getElem hb]

private def OneStackCellOk (cells : List AtotalCadCell3Model) (sf sl baseId j : Nat)
    (hidx : sf + j < cells.length) : Prop :=
  let cl := cells[sf + j]'hidx
  cl.cellId = sf + j ∧ cl.baseId = baseId ∧ cl.stackPos = j ∧
  cl.isSection = j % 2 ∧
  atotalCoordBounded cl.zLo ∧ atotalCoordBounded cl.zHi ∧
  (cl.isSection = 0 → cl.zLo < cl.zHi) ∧
  (cl.isSection = 1 → cl.zLo = cl.zHi) ∧
  (∀ (_ : 0 < j) (hprv : sf + j - 1 < cells.length),
    (cells[sf + j - 1]'hprv).zHi = cl.zLo) ∧
  ((j = 0 ∨ j + 1 = sl) →
    cl.flags = atotalFlagUnbounded ∧ cl.sigmaA = 1 ∧ cl.sigmaB = 1 ∧
    cl.inA = 0 ∧ cl.inB = 0) ∧
  ((0 < j ∧ j + 1 < sl ∧ cl.isSection = 0) →
    cl.flags = atotalFlagActive ∧
    (cl.sigmaA = -1 ∨ cl.sigmaA = 1) ∧ (cl.sigmaB = -1 ∨ cl.sigmaB = 1) ∧
    cl.inA = (if cl.sigmaA = -1 then 1 else 0) ∧
    cl.inB = (if cl.sigmaB = -1 then 1 else 0)) ∧
  (cl.isSection = 1 →
    cl.flags = atotalFlagActive ∧
    (cl.sigmaA = -1 ∨ cl.sigmaA = 0 ∨ cl.sigmaA = 1) ∧
    (cl.sigmaB = -1 ∨ cl.sigmaB = 0 ∨ cl.sigmaB = 1) ∧
    cl.inA ≤ 1 ∧ cl.inB ≤ 1)

private theorem bv32_zext64_flags_toNat (f : BitVec 32) :
    (BitVec.setWidth 64 f).toNat = f.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans f.isLt (by decide))]

private theorem signs_ok_of_cell_ok {cells : List AtotalCadCell3Model} {sf sl baseId k : Nat}
    (hslMod : sl % 2 = 1) (hkLt : k < sl) (hidx : sf + k < cells.length)
    (hok : OneStackCellOk cells sf sl baseId k hidx) {mode : Nat}
    (hm0 : mode = 0 ↔ k = 0 ∨ k + 1 = sl)
    (hm1 : mode = 1 ↔ 0 < k ∧ k + 1 < sl ∧ (cells[sf + k]'hidx).isSection = 0)
    (hm2 : mode = 2 ↔ (cells[sf + k]'hidx).isSection = 1) :
    AtotalCellSignsOk (cells[sf + k]'hidx).flags.toNat (cells[sf + k]'hidx).sigmaA
      (cells[sf + k]'hidx).sigmaB (cells[sf + k]'hidx).inA (cells[sf + k]'hidx).inB mode := by
  dsimp only [AtotalCellSignsOk]
  have _ := hslMod; have _ := hkLt
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · have h := hok.2.2.2.2.2.2.2.2.2.1 (hm0.mp h0)
    exact ⟨by rw [h.1], h.2⟩
  · have h := hok.2.2.2.2.2.2.2.2.2.2.1 (hm1.mp h1)
    exact ⟨by rw [h.1], h.2⟩
  · have h := hok.2.2.2.2.2.2.2.2.2.2.2 (hm2.mp h2)
    exact ⟨by rw [h.1], h.2⟩

public theorem brep_atotal_check_cell_signs_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalCheckCellSignsSpec xs m Q X →
      Func.wp Γ brep_atotal_check_cell_signs.body xs m Q X := by
  dsimp [brep_atotal_check_cell_signs]
  rintro ⟨flBv, saBv, sbBv, iaBv, ibBv, modeBv, ⟨⟩⟩ m Q X
    ⟨sa, sb, hsaR, hsbR, rfl, rfl, hMode, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ AtotalCellSignsOk flBv.toNat sa sb iaBv.toNat ibBv.toNat modeBv.toNat) →
      Q (rc, ()) m) := hQ
  clear hQ
  have hF6 : HoldPostAt (¬ AtotalCellSignsOk flBv.toNat sa sb iaBv.toNat ibBv.toNat modeBv.toNat →
      Q (6#64, ()) m) := fun hN => hHold 6#64 (Or.inr rfl) (fail6_iff_at hN)
  have hm2Of : modeBv ≠ 0#64 → modeBv ≠ 1#64 → modeBv.toNat = 2 := fun h0 h1 => by
    rcases hMode with rfl | rfl | rfl
    · exact absurd rfl h0
    · exact absurd rfl h1
    · rfl
  have h0N : (0#64 : BitVec 64).toNat = 0 := rfl; have h1N : (1#64 : BitVec 64).toNat = 1 := rfl
  have h3N : (3#64 : BitVec 64).toNat = 3 := rfl
  have h0N' : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N' : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h1R : atotalInI64Range 1 := by unfold atotalInI64Range; omega
  have hM1R : atotalInI64Range (-1) := by unfold atotalInI64Range; omega
  have hM1Bv : (0 : BitVec 64) - 1 = BitVec.ofInt 64 (-1) := rfl
  have hF1 : atotalFlagActive.toNat = 1 := rfl; have hF3 : atotalFlagUnbounded.toNat = 3 := rfl
  unfold Func.wp brep_atotal_check_cell_signs_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hm0
        exact hF6 fun h => hc (BitVec.eq_of_toNat_eq
          (by rw [h3N, ← hF3]; exact (h.1 (by rw [hm0]; rfl)).1))
    · ftactic =>
        rename_i hm0 _
        exact hF6 fun h => hc ((bv64_ofInt_eq_iff_at hsaR h1R).mpr (h.1 (by rw [hm0]; rfl)).2.1)
    · ftactic =>
        rename_i hm0 _ _
        exact hF6 fun h => hc ((bv64_ofInt_eq_iff_at hsbR h1R).mpr (h.1 (by rw [hm0]; rfl)).2.2.1)
    · ftactic =>
        rename_i hm0 _ _ _
        exact hF6 fun h => hc (BitVec.eq_of_toNat_eq
          (by rw [h0N']; exact (h.1 (by rw [hm0]; rfl)).2.2.2.1))
    · ftactic =>
        rename_i hm0 _ _ _ _
        exact hF6 fun h => hc (BitVec.eq_of_toNat_eq
          (by rw [h0N']; exact (h.1 (by rw [hm0]; rfl)).2.2.2.2))
    · ftactic =>
        rename_i hm0 hfl h1 h2 hia
        have hm0' : modeBv.toNat = 0 := by rw [hm0]; rfl
        exact hHold 1#64 (Or.inl rfl) ⟨fun _ => ⟨fun _ => ⟨by rw [hfl, h3N, hF3],
          (bv64_ofInt_eq_iff_at hsaR h1R).mp h1, (bv64_ofInt_eq_iff_at hsbR h1R).mp h2,
          by rw [hia, h0N'], by rw [hc, h0N']⟩, fun h => by omega, fun h => by omega⟩, fun _ => rfl⟩
    · ftactic =>
        rename_i hmNe0
        exact hF6 fun h => by
          rcases hMode with rfl | rfl | rfl
          · exact hmNe0 rfl
          · exact hc (BitVec.eq_of_toNat_eq (by rw [h1N, ← hF1]; exact (h.2.1 rfl).1))
          · exact hc (BitVec.eq_of_toNat_eq (by rw [h1N, ← hF1]; exact (h.2.2 rfl).1))
    · ftactic =>
        rename_i hmNe0 hfl1
        have hm1 : modeBv.toNat = 1 := by rw [hc]; rfl
        have hflEq : flBv.toNat = atotalFlagActive.toNat := by rw [hfl1, h1N, hF1]
        apply wp_join_group (ts := [])
          (P := fun () ml => ml = m ∧ (sa = -1 ∨ sa = 1) ∧ iaBv.toNat = (if sa = -1 then 1 else 0))
        · rintro _Jsa ⟨⟩ ml ⟨rfl, hsaOk, hiaOk⟩
          apply wp_join_group (ts := [])
            (P := fun () ml2 =>
              ml2 = ml ∧ (sb = -1 ∨ sb = 1) ∧ ibBv.toNat = (if sb = -1 then 1 else 0))
          · rintro _Jsb ⟨⟩ ml2 ⟨rfl, hsbOk, hibOk⟩
            sym =>
              fsteps_nogrp; ftactic => exact hHold 1#64 (Or.inl rfl) ⟨fun _ => ⟨fun h => by omega,
                fun _ => ⟨hflEq, hsaOk, hsbOk, hiaOk, hibOk⟩, fun h => by omega⟩, fun _ => rfl⟩
          · intro _Jsb _hJsb
            sym =>
              fsteps_nogrp
              · ftactic =>
                  rename_i hsb1Bv; have hsb1 := (bv64_ofInt_eq_iff_at hsbR h1R).mp hsb1Bv
                  exact hF6 fun h => hc (BitVec.eq_of_toNat_eq (by
                    have := (h.2.1 hm1).2.2.2.2; simp [hsb1] at this; rw [h0N', this]))
              · ftactic =>
                  rename_i hsb1Bv; have hsb1 := (bv64_ofInt_eq_iff_at hsbR h1R).mp hsb1Bv
                  exact ⟨rfl, Or.inr hsb1, by simp [hsb1, hc]⟩
              · ftactic =>
                  rename_i _ hsbM1Bv; rw [hM1Bv] at hsbM1Bv
                  have hsbM1 := (bv64_ofInt_eq_iff_at hsbR hM1R).mp hsbM1Bv
                  exact hF6 fun h => hc (BitVec.eq_of_toNat_eq (by
                    have := (h.2.1 hm1).2.2.2.2; simp [hsbM1] at this; rw [h1N', this]))
              · ftactic =>
                  rename_i _ hsbM1Bv; rw [hM1Bv] at hsbM1Bv
                  have hsbM1 := (bv64_ofInt_eq_iff_at hsbR hM1R).mp hsbM1Bv
                  exact ⟨rfl, Or.inl hsbM1, by simp [hsbM1, hc]⟩
              · ftactic =>
                  rename_i hsbNe1; rw [hM1Bv] at hc
                  exact hF6 fun h => (h.2.1 hm1).2.2.1.elim
                    (fun h1 => hc ((bv64_ofInt_eq_iff_at hsbR hM1R).mpr h1))
                    (fun h2 => hsbNe1 ((bv64_ofInt_eq_iff_at hsbR h1R).mpr h2))
        · intro _Jsa _hJsa
          sym =>
            fsteps_nogrp
            · ftactic =>
                rename_i hsa1Bv; have hsa1 := (bv64_ofInt_eq_iff_at hsaR h1R).mp hsa1Bv
                exact hF6 fun h => hc (BitVec.eq_of_toNat_eq (by
                  have := (h.2.1 hm1).2.2.2.1; simp [hsa1] at this; rw [h0N', this]))
            · ftactic =>
                rename_i hsa1Bv; have hsa1 := (bv64_ofInt_eq_iff_at hsaR h1R).mp hsa1Bv
                exact ⟨rfl, Or.inr hsa1, by simp [hsa1, hc]⟩
            · ftactic =>
                rename_i _ hsaM1Bv; rw [hM1Bv] at hsaM1Bv
                have hsaM1 := (bv64_ofInt_eq_iff_at hsaR hM1R).mp hsaM1Bv
                exact hF6 fun h => hc (BitVec.eq_of_toNat_eq (by
                  have := (h.2.1 hm1).2.2.2.1; simp [hsaM1] at this; rw [h1N', this]))
            · ftactic =>
                rename_i _ hsaM1Bv; rw [hM1Bv] at hsaM1Bv
                have hsaM1 := (bv64_ofInt_eq_iff_at hsaR hM1R).mp hsaM1Bv
                exact ⟨rfl, Or.inl hsaM1, by simp [hsaM1, hc]⟩
            · ftactic =>
                rename_i hsaNe1; rw [hM1Bv] at hc
                exact hF6 fun h => (h.2.1 hm1).2.1.elim
                  (fun h1 => hc ((bv64_ofInt_eq_iff_at hsaR hM1R).mpr h1))
                  (fun h2 => hsaNe1 ((bv64_ofInt_eq_iff_at hsaR h1R).mpr h2))
    · ftactic =>
        rename_i hmNe0 _ hmNe1; have hm2 := hm2Of hmNe0 hmNe1; rw [hM1Bv] at hc
        have hlt := (bv64_ofInt_slt_true_iff_at hsaR hM1R).mp hc
        exact hF6 fun h => by rcases (h.2.2 hm2).2.1 with h1 | h2 | h3 <;> omega
    · ftactic =>
        rename_i hmNe0 _ hmNe1 _; have hm2 := hm2Of hmNe0 hmNe1
        have hgt := (bv64_ofInt_slt_true_iff_at h1R hsaR).mp hc
        exact hF6 fun h => by rcases (h.2.2 hm2).2.1 with h1 | h2 | h3 <;> omega
    · ftactic =>
        rename_i hmNe0 _ hmNe1 _ _; have hm2 := hm2Of hmNe0 hmNe1; rw [hM1Bv] at hc
        have hlt := (bv64_ofInt_slt_true_iff_at hsbR hM1R).mp hc
        exact hF6 fun h => by rcases (h.2.2 hm2).2.2.1 with h1 | h2 | h3 <;> omega
    · ftactic =>
        rename_i hmNe0 _ hmNe1 _ _ _; have hm2 := hm2Of hmNe0 hmNe1
        have hgt := (bv64_ofInt_slt_true_iff_at h1R hsbR).mp hc
        exact hF6 fun h => by rcases (h.2.2 hm2).2.2.1 with h1 | h2 | h3 <;> omega
    · ftactic =>
        rename_i hmNe0 _ hmNe1 _ _ _ _; have hm2 := hm2Of hmNe0 hmNe1
        exact hF6 fun h => by have := (h.2.2 hm2).2.2.2.1; omega
    · ftactic =>
        rename_i hmNe0 _ hmNe1 _ _ _ _ _; have hm2 := hm2Of hmNe0 hmNe1
        exact hF6 fun h => by have := (h.2.2 hm2).2.2.2.2; omega
    · ftactic =>
        rename_i hmNe0 hfl1 hmNe1 hsaGe hsaLe hsbGe hsbLe hiaLe
        have hm2 := hm2Of hmNe0 hmNe1; rw [hM1Bv] at hsaGe hsbGe
        have ha1 := (bv64_ofInt_slt_false_iff_at hsaR hM1R).mp hsaGe
        have ha2 := (bv64_ofInt_slt_false_iff_at h1R hsaR).mp hsaLe
        have hb1 := (bv64_ofInt_slt_false_iff_at hsbR hM1R).mp hsbGe
        have hb2 := (bv64_ofInt_slt_false_iff_at h1R hsbR).mp hsbLe
        exact hHold 1#64 (Or.inl rfl) ⟨fun _ => ⟨fun h => by omega, fun h => by omega,
          fun _ => ⟨by rw [hfl1, h1N, hF1], by omega, by omega, by omega, by omega⟩⟩, fun _ => rfl⟩

#assert_std3 brep_atotal_check_cell_signs_wp

public theorem brep_atotal_check_one_stack_wp (Γ : Env)
    (hSigns : Γ.Has "brep_atotal_check_cell_signs" brepAtotalCheckCellSignsSpec) :
    ∀ xs m Q X, brepAtotalCheckOneStackSpec xs m Q X →
      Func.wp Γ brep_atotal_check_one_stack.body xs m Q X := by
  dsimp [brep_atotal_check_one_stack]
  rintro ⟨cPtr, sfBv, slBv, bidBv, nCBv, ⟨⟩⟩ m Q X ⟨cells, hArr, hNC, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ 1 ≤ cells.length ∧ AtotalOneStackWf cells sfBv.toNat slBv.toNat bidBv.toNat) →
      Q (rc, ()) m) := hQ
  clear hQ
  have hF6 : HoldPostAt (¬ (1 ≤ cells.length ∧
      AtotalOneStackWf cells sfBv.toNat slBv.toNat bidBv.toNat) → Q (6#64, ()) m) :=
    fun hN => hHold 6#64 (Or.inr rfl) (fail6_iff_at hN)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_check_one_stack_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hF6 fun h => by have := h.2.1; rw [hc] at this; omega
    · ftactic =>
        have hev := (bv64_and1_eq_zero_iff_at slBv).mp hc
        exact hF6 fun h => by have := h.2.2.1; omega
    · ftactic => exact hF6 fun h => by have := h.1; rw [← hNC, hc] at this; omega
    · ftactic =>
        exact hF6 fun h => by have := h.2.2.2.2.1; dsimp only [atotalMaxCells] at this; omega
    · ftactic => exact hF6 fun h => by have := h.2.2.2.1; omega
    · ftactic =>
        rename_i _ _ _ _ hsfLe
        have hsub : (nCBv - sfBv).toNat = cells.length - sfBv.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hNC]
        exact hF6 fun h => by have := h.2.2.2.1; omega
    · ftactic =>
        rename_i hslNe0 hslOdd hncNe0 hncLe hsfLe
        have hslPos : 1 ≤ slBv.toNat := by
          have : slBv.toNat ≠ 0 := fun h0 => hslNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
        have hslMod : slBv.toNat % 2 = 1 := by
          have : slBv.toNat % 2 ≠ 0 := fun h0 => hslOdd ((bv64_and1_eq_zero_iff_at slBv).mpr h0)
          omega
        have hncPos : 1 ≤ cells.length := by
          have : nCBv.toNat ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
        have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
        have hsub : (nCBv - sfBv).toNat = cells.length - sfBv.toNat := by
          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hNC]
        have hRange : sfBv.toNat + slBv.toNat ≤ cells.length := by omega
        floop_inv
          (inv := fun (k, ()) ml =>
            ml = m ∧ k.toNat ≤ slBv.toNat ∧
            ∀ (j : Nat) (_ : j < k.toNat) (hidx : sfBv.toNat + j < cells.length),
              OneStackCellOk cells sfBv.toNat slBv.toNat bidBv.toNat j hidx)
          (μ := fun (k, ()) => slBv.toNat - k.toNat)
        · fjump; exact ⟨rfl, by omega, fun _ hj => by omega⟩
        · rename_i ih hkLe hPrev
          sym =>
            fsteps_nogrp
            · ftactic =>
                have hkLt : k.toNat < slBv.toNat := by omega
                have hidxNat : (sfBv + k).toNat = sfBv.toNat + k.toNat := by
                  rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
                have hk1Nat := bv64_add1_toNat_at (x := k) (by omega)
                have hidxLt : sfBv.toNat + k.toNat < cells.length := by omega
                have hC := cell3Arr_at_idx_at hArr (sfBv + k) hidxNat hidxLt
                rcases hC with ⟨⟨hcid32, hbid32, hsp32, hsec32, hsa32, hsb32, hia32, hib32,
                  hzloR, hzhiR, _, _, _⟩, lcid, lbid, lsp, lsec, lsa, lsb, lia, lib, lzlo, lzhi, _,
                  _, _, lfl⟩
                let cl := cells[sfBv.toNat + k.toNat]'hidxLt
                have hsaR : atotalInI64Range cl.sigmaA := by
                  unfold atotalInI32Range at hsa32; unfold atotalInI64Range; dsimp only [cl]; omega
                have hsbR : atotalInI64Range cl.sigmaB := by
                  unfold atotalInI32Range at hsb32; unfold atotalInI64Range; dsimp only [cl]; omega
                have hsaExt := bv32_sext64_ofInt_at hsa32
                have hsbExt := bv32_sext64_ofInt_at hsb32
                have hAnd1 : (k &&& (1 : BitVec 64)).toNat = k.toNat % 2 := by
                  rw [BitVec.toNat_and, h1N, Nat.and_one_is_mod]
                sym =>
                  fsteps_nogrp; ftactic => apply wp_load32_at lcid
                  fsteps_nogrp; ftactic => apply wp_load32_at lbid
                  fsteps_nogrp; ftactic => apply wp_load32_at lsp
                  fsteps_nogrp; ftactic => apply wp_load32_at lsec
                  fsteps_nogrp; ftactic => apply wp_load32_at lsa
                  fsteps_nogrp; ftactic => apply wp_load32_at lsb
                  fsteps_nogrp; ftactic => apply wp_load32_at lia
                  fsteps_nogrp; ftactic => apply wp_load32_at lib
                  fsteps_nogrp; ftactic => apply wp_load64_at lzlo
                  fsteps_nogrp; ftactic => apply wp_load64_at lzhi
                  fsteps_nogrp; ftactic => apply wp_load32_at lfl
                  fsteps_nogrp
                  · ftactic =>
                      exact hF6 fun h => hc ((zext32_eq_bv_iff_at hcid32).mpr
                        (by rw [hidxNat]; exact (h.2.2.2.2.2 k.toNat hkLt hidxLt).1))
                  · ftactic =>
                      exact hF6 fun h => hc ((zext32_eq_bv_iff_at hbid32).mpr
                        (h.2.2.2.2.2 k.toNat hkLt hidxLt).2.1)
                  · ftactic =>
                      exact hF6 fun h => hc ((zext32_eq_bv_iff_at hsp32).mpr
                        (h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.1)
                  · ftactic =>
                      exact hF6 fun h => hc ((zext32_eq_bv_iff_at hsec32).mpr
                        (by rw [hAnd1]; exact (h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.2.1))
                  · ftactic =>
                      exact hF6 fun h => bv64_shift_fail_1m_at hzloR hc
                        (h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.2.2.1
                  · ftactic =>
                      exact hF6 fun h => bv64_shift_fail_1m_at hzhiR hc
                        (h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.2.2.2.1
                  · ftactic =>
                      rename_i hcidBv hbidBv hspBv hsecBv hzloOk
                      have hcidEq : cl.cellId = sfBv.toNat + k.toNat := by
                        rw [← hidxNat]; exact (zext32_eq_bv_iff_at hcid32).mp hcidBv
                      have hbidEq : cl.baseId = bidBv.toNat :=
                        (zext32_eq_bv_iff_at hbid32).mp hbidBv
                      have hspEq : cl.stackPos = k.toNat := (zext32_eq_bv_iff_at hsp32).mp hspBv
                      have hsecEq : cl.isSection = k.toNat % 2 := by
                        rw [← hAnd1]; exact (zext32_eq_bv_iff_at hsec32).mp hsecBv
                      have hzloB := bv64_shift_ok_1m_at hzloR hzloOk
                      have hzhiB := bv64_shift_ok_1m_at hzhiR hc
                      apply wp_join_group (ts := [])
                        (P := fun () ml1 => ml1 = m ∧ (cl.isSection = 0 → cl.zLo < cl.zHi) ∧
                          (cl.isSection = 1 → cl.zLo = cl.zHi))
                      · rintro _J1 ⟨⟩ ml1 ⟨rfl, hZ0, hZ1⟩
                        apply wp_join_group (ts := [])
                          (P := fun () ml2 => ml2 = ml1 ∧
                            ∀ (_ : 0 < k.toNat) (hprv : sfBv.toNat + k.toNat - 1 < cells.length),
                              (cells[sfBv.toNat + k.toNat - 1]'hprv).zHi = cl.zLo)
                        · rintro _J2 ⟨⟩ ml2 ⟨rfl, hCont⟩
                          apply wp_join_group (ts := [i64])
                            (P := fun (modeBv, ()) ml3 =>
                              ml3 = ml2 ∧ (modeBv = 0#64 ∨ modeBv = 1#64 ∨ modeBv = 2#64) ∧
                              (modeBv.toNat = 0 ↔ k.toNat = 0 ∨ k.toNat + 1 = slBv.toNat) ∧
                              (modeBv.toNat = 1 ↔
                                0 < k.toNat ∧ k.toNat + 1 < slBv.toNat ∧ cl.isSection = 0) ∧
                              (modeBv.toNat = 2 ↔ cl.isSection = 1))
                          · rintro _J3 ⟨modeBv, ⟨⟩⟩ ml3 ⟨rfl, hMOr, hm0, hm1, hm2⟩
                            apply wp_call_of_spec; apply hSigns
                            dsimp only [vals, Arg.val, brepAtotalCheckCellSignsSpec]
                            refine ⟨cl.sigmaA, cl.sigmaB, hsaR, hsbR, hsaExt, hsbExt, hMOr,
                              fun rc hrc hiff => ?_⟩
                            have hFlN := bv32_zext64_flags_toNat cl.flags
                            have hIaN := bv32_zext64_toNat_at cl.inA hia32
                            have hIbN := bv32_zext64_toNat_at cl.inB hib32
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  exact hF6 fun h => by
                                    have hs := signs_ok_of_cell_ok hslMod hkLt hidxLt
                                      (h.2.2.2.2.2 k.toNat hkLt hidxLt) hm0 hm1 hm2
                                    rw [← hFlN, ← hIaN, ← hIbN] at hs; exact hc (hiff.mpr hs)
                              · ftactic => omega
                              · ftactic =>
                                  have hs := hiff.mp hc; rw [hFlN, hIaN, hIbN] at hs
                                  refine ⟨rfl, by omega, fun j hj hidx' => ?_⟩
                                  by_cases hje : j = k.toNat
                                  · subst hje
                                    refine ⟨hcidEq, hbidEq, hspEq, hsecEq, hzloB, hzhiB,
                                      hZ0, hZ1, hCont,
                                      fun he => let h := hs.1 (hm0.mpr he)
                                                ⟨BitVec.eq_of_toNat_eq h.1, h.2⟩,
                                      fun hi => let h := hs.2.1 (hm1.mpr hi)
                                                ⟨BitVec.eq_of_toNat_eq h.1, h.2⟩,
                                      fun hsc => let h := hs.2.2 (hm2.mpr hsc)
                                                 ⟨BitVec.eq_of_toNat_eq h.1, h.2⟩⟩
                                  · exact hPrev j (by omega) hidx'
                          · intro _J3 _hJ3
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hsec1 : cl.isSection = 1 := by
                                    have : cl.isSection ≠ 0 := fun h0 =>
                                      hc ((zext32_eq_bv_iff_at hsec32).mpr
                                        (by dsimp only [cl] at h0; omega))
                                    omega
                                  refine ⟨rfl, Or.inr (Or.inr rfl),
                                    by rw [h2N]; constructor; · intro h; omega
                                       · rintro (h | h) <;> omega,
                                    by rw [h2N]; constructor <;> intro h <;> omega,
                                    by rw [h2N]; exact ⟨fun _ => hsec1, fun _ => rfl⟩⟩
                              · ftactic =>
                                  have hsec0 : cl.isSection = 0 := by
                                    have := (zext32_eq_bv_iff_at hsec32).mp hc
                                    dsimp only [cl]; omega
                                  apply wp_join_group (ts := [i64])
                                    (P := fun (modeBv, ()) ml3 =>
                                      ml3 = ml2 ∧ (modeBv = 0#64 ∨ modeBv = 1#64 ∨ modeBv = 2#64) ∧
                                      (modeBv.toNat = 0 ↔ k.toNat = 0 ∨ k.toNat + 1 = slBv.toNat) ∧
                                      (modeBv.toNat = 1 ↔
                                        0 < k.toNat ∧ k.toNat + 1 < slBv.toNat ∧ cl.isSection = 0) ∧
                                      (modeBv.toNat = 2 ↔ cl.isSection = 1))
                                  · rintro _J4 ⟨mBv, ⟨⟩⟩ ml3 hP; sym => fsteps_nogrp; exact hP
                                  · intro _J4 _hJ4
                                    sym =>
                                      fsteps_nogrp
                                      · ftactic =>
                                          have hk0 : k.toNat = 0 := by rw [hc]; rfl
                                          refine ⟨rfl, Or.inl rfl,
                                            by rw [h0N]; exact ⟨fun _ => Or.inl hk0, fun _ => rfl⟩,
                                            by rw [h0N]; constructor <;> intro h <;> omega,
                                            by rw [h0N]; constructor <;> intro h <;> omega⟩
                                      · ftactic =>
                                          have hEnd : k.toNat + 1 = slBv.toNat := by
                                            rw [← hk1Nat, hc]
                                          refine ⟨rfl, Or.inl rfl,
                                            by rw [h0N]; exact ⟨fun _ => Or.inr hEnd, fun _ => rfl⟩,
                                            by rw [h0N]; constructor <;> intro h <;> omega,
                                            by rw [h0N]; constructor <;> intro h <;> omega⟩
                                      · ftactic =>
                                          rename_i hkNe0
                                          have hkPos : 0 < k.toNat := by
                                            have : k.toNat ≠ 0 := fun h0 =>
                                              hkNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
                                          have hkMid : k.toNat + 1 < slBv.toNat := by
                                            have : k.toNat + 1 ≠ slBv.toNat := fun h =>
                                              hc (BitVec.eq_of_toNat_eq (by omega)); omega
                                          refine ⟨rfl, Or.inr (Or.inl rfl),
                                            by rw [h1N]; constructor; · intro h; omega
                                               · rintro (h | h) <;> omega,
                                            by rw [h1N]
                                               exact ⟨fun _ => ⟨hkPos, hkMid, hsec0⟩, fun _ => rfl⟩,
                                            by rw [h1N]; constructor <;> intro h <;> omega⟩
                        · intro _J2 _hJ2
                          sym =>
                            fsteps_nogrp
                            · ftactic =>
                                have hPrvNat : (sfBv + k - (1 : BitVec 64)).toNat =
                                    sfBv.toNat + k.toNat - 1 := by
                                  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)),
                                    hidxNat, h1N]
                                have hPrvLt : sfBv.toNat + k.toNat - 1 < cells.length := by omega
                                have hP := cell3Arr_at_idx_at hArr (sfBv + k - (1 : BitVec 64))
                                  hPrvNat hPrvLt
                                have lpzhi := hP.2.2.2.2.2.2.2.2.2.2.1
                                have hpzhiR := hP.1.2.2.2.2.2.2.2.2.2.1
                                sym =>
                                  fsteps_nogrp; ftactic => apply wp_load64_at lpzhi
                                  fsteps_nogrp
                                  · ftactic =>
                                      exact hF6 fun h => hc ((bv64_ofInt_eq_iff_at hpzhiR hzloR).mpr
                                        ((h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.2.2.2.2.2.2.1
                                          (by omega) hPrvLt))
                                  · ftactic =>
                                      exact ⟨rfl, fun _ _ =>
                                        (bv64_ofInt_eq_iff_at hpzhiR hzloR).mp hc⟩
                            · ftactic => exact ⟨rfl, fun hpos _ => by omega⟩
                      · intro _J1 _hJ1
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              rename_i hsec0Bv
                              have hsec0 : cl.isSection = 0 := by
                                have := (zext32_eq_bv_iff_at hsec32).mp hsec0Bv
                                dsimp only [cl]; omega
                              have hge := (bv64_ofInt_sle_true_iff_at hzhiR hzloR).mp hc
                              exact hF6 fun h => by
                                have := (h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.2.2.2.2.1 hsec0; omega
                          · ftactic =>
                              have hlt := (bv64_ofInt_sle_false_iff_at hzhiR hzloR).mp hc
                              exact ⟨rfl, fun _ => hlt, fun h1 => by
                                rename_i hsec0Bv
                                have := (zext32_eq_bv_iff_at hsec32).mp hsec0Bv
                                dsimp only [cl] at h1; omega⟩
                          · ftactic =>
                              rename_i hsecNe0
                              have hsec1 : cl.isSection = 1 := by
                                have : cl.isSection ≠ 0 := fun h0 =>
                                  hsecNe0 ((zext32_eq_bv_iff_at hsec32).mpr
                                    (by dsimp only [cl] at h0; omega))
                                omega
                              exact hF6 fun h => hc ((bv64_ofInt_eq_iff_at hzloR hzhiR).mpr
                                ((h.2.2.2.2.2 k.toNat hkLt hidxLt).2.2.2.2.2.2.2.1 hsec1))
                          · ftactic =>
                              have heq := (bv64_ofInt_eq_iff_at hzloR hzhiR).mp hc
                              exact ⟨rfl, fun h0 => by
                                rename_i hsecNe0
                                exact absurd ((zext32_eq_bv_iff_at hsec32).mpr
                                  (by dsimp only [cl] at h0; omega)) hsecNe0, fun _ => heq⟩
            · ftactic =>
                have hkEq : k.toNat = slBv.toNat := by omega
                rw [hkEq] at hPrev
                exact hHold 1#64 (Or.inl rfl)
                  ⟨fun _ => ⟨hncPos, hslPos, hslMod, hRange, hncMax, hPrev⟩, fun _ => rfl⟩

#assert_std3 brep_atotal_check_one_stack_wp

private theorem stackPartition_find_base (base : List AtotalBaseCell2DModel)
    (cells : List AtotalCadCell3Model)
    (hBase : ∀ (b : Nat) (hb : b < base.length),
      let bc := base[b]'hb
      bc.stackFirst = atotalStackPrefixSum base b ∧
      bc.stackFirst + bc.stackLen ≤ cells.length ∧
      AtotalOneStackWf cells bc.stackFirst bc.stackLen b)
    (n : Nat) (hn : n ≤ base.length) (c : Nat) (hc : c < atotalStackPrefixSum base n)
    (hcL : c < cells.length) :
    (cells[c]'hcL).baseId < base.length := by
  induction n with
  | zero => simp [atotalStackPrefixSum] at hc
  | succ m ih =>
      have hm : m < base.length := by omega
      rw [atotalStackPrefixSum_step base m hm] at hc
      by_cases hlt : c < atotalStackPrefixSum base m
      · exact ih (by omega) hlt
      · have hbm := hBase m hm
        have hkLt : c - (base[m]'hm).stackFirst < (base[m]'hm).stackLen := by omega
        have hsum : (base[m]'hm).stackFirst + (c - (base[m]'hm).stackFirst) = c := by omega
        have hst := hbm.2.2.2.2.2.2 (c - (base[m]'hm).stackFirst) hkLt (by rw [hsum]; exact hcL)
        have hbid : (cells[c]'hcL).baseId = m := by
          have := hst.2.1; simpa [hsum] using this
        omega

public theorem brep_atotal_check_cad3d_wf_wp (Γ : Env)
    (hStack : Γ.Has "brep_atotal_check_one_stack" brepAtotalCheckOneStackSpec) :
    ∀ xs m Q X, brepAtotalCheckCad3dWfSpec xs m Q X →
      Func.wp Γ brep_atotal_check_cad3d_wf.body xs m Q X := by
  dsimp [brep_atotal_check_cad3d_wf]
  rintro ⟨bPtr, nBBv, cPtr, nCBv, aPtr, nABv, ⟨⟩⟩ m Q X
    ⟨base, cells, adjs, hArrB, hArrC, hArrA, hNB, hNC, hNA, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ AtotalCadWf base cells adjs) → Q (rc, ()) m) := hQ
  clear hQ
  have hF6 : HoldPostAt (¬ AtotalCadWf base cells adjs → Q (6#64, ()) m) :=
    fun hN => hHold 6#64 (Or.inr rfl) (fail6_iff_at hN)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have h5N : BitVec.toNat (5 : BitVec 64) = 5 := rfl
  have hMaxBN : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_check_cad3d_wf_body
  c0_hfast_nogrp
  · exact hF6 fun h => by have := h.1; rw [← hNB, hc] at this; omega
  · exact hF6 fun h => by have := h.2.1; dsimp only [atotalMaxBase] at this; omega
  · exact hF6 fun h => by have := h.2.2.1; rw [← hNC, hc] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.2.1; dsimp only [atotalMaxAdjs] at this; omega
  · rename_i hnbNe0 hnbLe hncNe0 hncLe
    have hnbPos : 1 ≤ base.length := by
      have : nBBv.toNat ≠ 0 := fun h0 => hnbNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hnbMax : base.length ≤ atotalMaxBase := by dsimp only [atotalMaxBase]; omega
    have hncPos : 1 ≤ cells.length := by
      have : nCBv.toNat ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by omega)); omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hnaMax : adjs.length ≤ atotalMaxAdjs := by dsimp only [atotalMaxAdjs]; omega
    floop_inv
      (inv := fun (cur, b, ()) ml =>
        ml = m ∧ b.toNat ≤ base.length ∧
        cur.toNat = atotalStackPrefixSum base b.toNat ∧ cur.toNat ≤ cells.length ∧
        ∀ (k : Nat) (hk : k < base.length), k < b.toNat →
          let bc := base[k]'hk
          bc.baseId = k ∧ bc.dim2 ≤ 2 ∧ bc.flags = atotalFlagActive ∧
          bc.stackFirst = atotalStackPrefixSum base k ∧
          1 ≤ bc.stackLen ∧ bc.stackLen % 2 = 1 ∧
          bc.stackFirst + bc.stackLen ≤ cells.length ∧
          AtotalOneStackWf cells bc.stackFirst bc.stackLen k)
      (μ := fun (_, b, ()) => base.length - b.toNat)
    · fjump; exact ⟨rfl, by omega, rfl, by omega, fun _ _ hk => by omega⟩
    · rename_i ih hbLe hCurEq hCurLe hPrevB
      c0_hfast_nogrp
      · have hbLt : b.toNat < base.length := by omega
        have hb1Nat := bv64_add1_toNat_at (x := b) (by omega)
        have hB := baseArr_at_bv_at hArrB b hbLt
        rcases hB with ⟨hbid32, hd232, hsf32, hsl32, _, _, lbid, ld2, lsf, lsl, _, lfl, _⟩
        let bc := base[b.toNat]'hbLt
        apply wp_load32_at lbid; c0_hfast_nogrp; apply wp_load32_at ld2
        c0_hfast_nogrp; apply wp_load32_at lsf; c0_hfast_nogrp; apply wp_load32_at lsl
        c0_hfast_nogrp; apply wp_load32_at lfl; c0_hfast_nogrp
        · exact hF6 fun h => hc ((zext32_eq_bv_iff_at hbid32).mpr (h.2.2.2.2.2.1 b.toNat hbLt).1)
        · have hgt : 2 < bc.dim2 := by dsimp only [bc]; omega
          exact hF6 fun h => by
            have := (h.2.2.2.2.2.1 b.toNat hbLt).2.1; dsimp only [bc] at hgt; omega
        · exact hF6 fun h => hc (h.2.2.2.2.2.1 b.toNat hbLt).2.2.1
        · exact hF6 fun h => hc ((zext32_eq_bv_iff_at hsf32).mpr
            (by rw [hCurEq]; exact (h.2.2.2.2.2.1 b.toNat hbLt).2.2.2.1))
        · have hsl0 : bc.stackLen = 0 := by
            have := (zext32_eq_bv_iff_at hsl32).mp hc; dsimp only [bc]; omega
          exact hF6 fun h => by
            have := (h.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.1; dsimp only [bc] at hsl0; omega
        · have hev := (bv64_and1_eq_zero_iff_at _).mp hc
          rw [bv32_zext64_toNat_at bc.stackLen hsl32] at hev
          exact hF6 fun h => by
            have := (h.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.1; dsimp only [bc] at hev; omega
        · have hsub : (nCBv - cur).toNat = cells.length - cur.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hNC]
          have hgt : cells.length - cur.toNat < bc.stackLen := by dsimp only [bc]; omega
          exact hF6 fun h => by
            have hbm := h.2.2.2.2.2.1 b.toNat hbLt
            have := hbm.2.2.2.1; have := hbm.2.2.2.2.2.2.1; dsimp only [bc] at hgt; omega
        · rename_i hbidBv hd2Le hflAct hsfEqBv hslNe0 hslOdd
          have hbidEq : bc.baseId = b.toNat := (zext32_eq_bv_iff_at hbid32).mp hbidBv
          have hd2Ok : bc.dim2 ≤ 2 := by dsimp only [bc]; omega
          have hsfEq : bc.stackFirst = atotalStackPrefixSum base b.toNat := by
            rw [← hCurEq]; exact (zext32_eq_bv_iff_at hsf32).mp hsfEqBv
          have hslPos : 1 ≤ bc.stackLen := by
            have : bc.stackLen ≠ 0 := fun h0 =>
              hslNe0 ((zext32_eq_bv_iff_at hsl32).mpr (by dsimp only [bc] at h0; omega))
            omega
          have hslMod : bc.stackLen % 2 = 1 := by
            have : bc.stackLen % 2 ≠ 0 := fun h0 => hslOdd ((bv64_and1_eq_zero_iff_at _).mpr
              (by rw [bv32_zext64_toNat_at bc.stackLen hsl32]; exact h0))
            omega
          have hsub : (nCBv - cur).toNat = cells.length - cur.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by omega)), hNC]
          have hslLe : bc.stackFirst + bc.stackLen ≤ cells.length := by dsimp only [bc] at *; omega
          have hSfZ := bv32_zext64_toNat_at bc.stackFirst hsf32
          have hSlZ := bv32_zext64_toNat_at bc.stackLen hsl32
          apply wp_call_of_spec; apply hStack
          dsimp only [vals, Arg.val, brepAtotalCheckOneStackSpec]
          refine ⟨cells, hArrC, hNC, fun rc hrc hiff => ?_⟩
          c0_hfast_nogrp
          · exact hF6 fun h => by
              have hst := (h.2.2.2.2.2.1 b.toNat hbLt).2.2.2.2.2.2.2
              rw [← hSfZ, ← hSlZ] at hst; exact hc (hiff.mpr ⟨h.2.2.1, hst⟩)
          · have hst := (hiff.mp hc).2; rw [hSfZ, hSlZ] at hst
            have hCurNext : (cur + BitVec.setWidth 64 (BitVec.ofNat 32 bc.stackLen)).toNat =
                atotalStackPrefixSum base (b.toNat + 1) := by
              rw [BitVec.toNat_add, hSlZ, hCurEq, atotalStackPrefixSum_step base b.toNat hbLt,
                Nat.mod_eq_of_lt (by dsimp only [bc] at *; omega)]
            apply ih _ _ (by dsimp only; omega); dsimp only
            refine ⟨rfl, by omega, by rw [hb1Nat, hCurNext],
              by rw [hCurNext, atotalStackPrefixSum_step base b.toNat hbLt]
                 dsimp only [bc] at *; omega,
              fun k hk hkl => ?_⟩
            by_cases hke : k = b.toNat
            · subst hke; exact ⟨hbidEq, hd2Ok, hflAct, hsfEq, hslPos, hslMod, hslLe, hst⟩
            · exact hPrevB k hk (by omega)
      · have hbEq : b.toNat = base.length := by omega
        rw [hbEq] at hCurEq
        exact hF6 fun h => hc (BitVec.eq_of_toNat_eq (by rw [hCurEq, hNC, h.2.2.2.2.2.2.1]))
      · have hbEq : b.toNat = base.length := by omega
        rw [hbEq] at hCurEq hPrevB
        have hSumEq : atotalStackPrefixSum base base.length = cells.length := by
          rw [← hCurEq, hc, hNC]
        have hCellBidLt : ∀ (c : Nat) (hc : c < cells.length), (cells[c]'hc).baseId < base.length :=
          fun c hcL => stackPartition_find_base base cells
            (fun k hk => let h := hPrevB k hk hk; ⟨h.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩)
            base.length (Nat.le_refl _) c (by rw [hSumEq]; exact hcL) hcL
        floop_inv
          (inv := fun (a, ()) ml => ml = m ∧ a.toNat ≤ adjs.length ∧
            ∀ (k : Nat) (hk : k < adjs.length), k < a.toNat →
              let ad := adjs[k]'hk
              ad.lowCell < cells.length ∧ ad.openCell < cells.length ∧
              ad.adjKind ≤ 5 ∧ ad.flags = atotalFlagActive ∧
              atotalIsOpen3DCell base cells ad.openCell ∧
              ¬ atotalIsOpen3DCell base cells ad.lowCell)
          (μ := fun (a, ()) => adjs.length - a.toNat)
        · fjump; exact ⟨rfl, by omega, fun _ _ hk => by omega⟩
        · rename_i ihA haLe hPrevA
          c0_hfast_nogrp
          · have haLt : a.toNat < adjs.length := by omega
            have ha1Nat := bv64_add1_toNat_at (x := a) (by omega)
            have hA := adjArr_at_bv_at hArrA a haLt
            rcases hA with ⟨hlc32, hoc32, hak32, _, _, llc, loc, lak, lfl, _, _⟩
            let ad := adjs[a.toNat]'haLt
            have hLcZ := bv32_zext64_toNat_at ad.lowCell hlc32
            have hOcZ := bv32_zext64_toNat_at ad.openCell hoc32
            apply wp_load32_at llc; c0_hfast_nogrp; apply wp_load32_at loc
            c0_hfast_nogrp; apply wp_load32_at lak; c0_hfast_nogrp; apply wp_load32_at lfl
            c0_hfast_nogrp
            · exact hF6 fun h => by have := (h.2.2.2.2.2.2.2 a.toNat haLt).1; omega
            · exact hF6 fun h => by have := (h.2.2.2.2.2.2.2 a.toNat haLt).2.1; omega
            · exact hF6 fun h => by have := (h.2.2.2.2.2.2.2 a.toNat haLt).2.2.1; omega
            · exact hF6 fun h => hc (h.2.2.2.2.2.2.2 a.toNat haLt).2.2.2.1
            · rename_i hlcBv hocBv hakBv
              have hlcLt : ad.lowCell < cells.length := by dsimp only [ad]; omega
              have hocLt : ad.openCell < cells.length := by dsimp only [ad]; omega
              have hakOk : ad.adjKind ≤ 5 := by dsimp only [ad]; omega
              have hflAct : ad.flags = atotalFlagActive := hc
              have hOC := cell3Arr_at_idx_at hArrC _ hOcZ hocLt
              have hLC := cell3Arr_at_idx_at hArrC _ hLcZ hlcLt
              have hob32 := hOC.1.2.1; have hosec32 := hOC.1.2.2.2.1
              have hlb32 := hLC.1.2.1; have hlsec32 := hLC.1.2.2.2.1
              have lob := hOC.2.2.1; have losec := hOC.2.2.2.2.1
              have llb := hLC.2.2.1; have llsec := hLC.2.2.2.2.1
              have hObZ := bv32_zext64_toNat_at _ hob32
              have hLbZ := bv32_zext64_toNat_at _ hlb32
              have hObLt := hCellBidLt ad.openCell hocLt
              have hLbLt := hCellBidLt ad.lowCell hlcLt
              apply wp_load32_at lob; c0_hfast_nogrp; apply wp_load32_at losec
              c0_hfast_nogrp; apply wp_load32_at llb; c0_hfast_nogrp; apply wp_load32_at llsec
              c0_hfast_nogrp
              · omega
              · omega
              · have hOB := baseArr_at_idx_at hArrB _ hObZ hObLt
                have hLB := baseArr_at_idx_at hArrB _ hLbZ hLbLt
                have hOd232 := hOB.2.1; have hLd232 := hLB.2.1
                have lod2 := hOB.2.2.2.2.2.2.2.1; have lld2 := hLB.2.2.2.2.2.2.2.1
                apply wp_load32_at lod2; c0_hfast_nogrp
                · exact hF6 fun h => by
                    rcases (h.2.2.2.2.2.2.2 a.toNat haLt).2.2.2.2.1 with ⟨_, _, hd2, _⟩
                    exact hc ((zext32_eq_bv_iff_at hOd232).mpr (by rw [h2N]; exact hd2))
                · exact hF6 fun h => by
                    rcases (h.2.2.2.2.2.2.2 a.toNat haLt).2.2.2.2.1 with ⟨_, _, _, hsec⟩
                    exact hc ((zext32_eq_bv_iff_at hosec32).mpr (by rw [h0N]; exact hsec))
                · rename_i hOd2EqBv
                  have hOd2Eq : (base[(cells[ad.openCell]'hocLt).baseId]'hObLt).dim2 = 2 := by
                    have := (zext32_eq_bv_iff_at hOd232).mp hOd2EqBv; omega
                  have hOsec0 : (cells[ad.openCell]'hocLt).isSection = 0 := by
                    have := (zext32_eq_bv_iff_at hosec32).mp hc; omega
                  have hOpenOk : atotalIsOpen3DCell base cells ad.openCell :=
                    ⟨hocLt, hObLt, hOd2Eq, hOsec0⟩
                  apply wp_join_group (ts := [])
                    (P := fun () ml => ml = m ∧ ¬ atotalIsOpen3DCell base cells ad.lowCell)
                  · rintro _Ja ⟨⟩ ml ⟨rfl, hNotOpen⟩
                    dsimp only [Blocks.get_here]; c0_hfast_nogrp
                    apply ihA _ _ (by dsimp only; omega); dsimp only
                    refine ⟨rfl, by omega, fun k hk hkl => ?_⟩
                    by_cases hke : k = a.toNat
                    · subst hke; exact ⟨hlcLt, hocLt, hakOk, hflAct, hOpenOk, hNotOpen⟩
                    · exact hPrevA k hk (by omega)
                  · intro _Ja _hJa
                    c0_hfast_nogrp; apply wp_load32_at lld2; c0_hfast_nogrp
                    · rename_i hLd2EqBv
                      have hLd2Eq : (base[(cells[ad.lowCell]'hlcLt).baseId]'hLbLt).dim2 = 2 := by
                        have := (zext32_eq_bv_iff_at hLd232).mp hLd2EqBv; omega
                      have hLsec0 : (cells[ad.lowCell]'hlcLt).isSection = 0 := by
                        have := (zext32_eq_bv_iff_at hlsec32).mp hc; omega
                      exact hF6 fun h =>
                        (h.2.2.2.2.2.2.2 a.toNat haLt).2.2.2.2.2 ⟨hlcLt, hLbLt, hLd2Eq, hLsec0⟩
                    · apply _hJa; refine ⟨rfl, ?_⟩; rintro ⟨_, _, _, hsec0⟩
                      exact hc ((zext32_eq_bv_iff_at hlsec32).mpr (by rw [h0N]; exact hsec0))
                    · apply _hJa; refine ⟨rfl, ?_⟩; rintro ⟨_, _, hd2, _⟩
                      exact hc ((zext32_eq_bv_iff_at hLd232).mpr (by rw [h2N]; exact hd2))
          · have haEq : a.toNat = adjs.length := by omega
            rw [haEq] at hPrevA
            exact hHold 1#64 (Or.inl rfl)
              ⟨fun _ => ⟨hnbPos, hnbMax, hncPos, hncMax, hnaMax,
                fun b hb => hPrevB b hb hb, hSumEq, fun a ha => hPrevA a ha ha⟩, fun _ => rfl⟩

#assert_std3 brep_atotal_check_cad3d_wf_wp

/-! ## 7. `brep_atotal_check_one_vertex_star_wp` (`14`) & `check_triple_vertex_star_wp` (`15`) -/

public theorem sheetArr_at_idx_at {p : BitVec 64} {xs : List AtotalSheetModel} {m : Mem 64}
    (hArr : AtotalSheetRoArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    AtotalSheetRoAt (p + k * (32 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul32_at, hEq]; exact hArr.2 idx hk

public theorem vertArr_at_bv_at {p : BitVec 64} {xs : List AtotalVertStarModel} {m : Mem 64}
    (hArr : AtotalVertStarRoArrayAt p xs m) (k : BitVec 64) (hk : k.toNat < xs.length) :
    AtotalVertStarRoAt (p + k * (32 : BitVec 64)) (xs[k.toNat]'hk) m := by
  rw [bv64_mul32_at]; exact hArr.2 k.toNat hk

public theorem incidArr_at_idx_at {p : BitVec 64} {xs : List AtotalVertIncidModel} {m : Mem 64}
    (hArr : AtotalVertIncidRoArrayAt p xs m) (k : BitVec 64) {idx : Nat}
    (hEq : k.toNat = idx) (hk : idx < xs.length) :
    AtotalVertIncidRoAt (p + k * (32 : BitVec 64)) (xs[idx]'hk) m := by
  rw [bv64_mul32_at, hEq]; exact hArr.2 idx hk

private def OneVertIncidOk (cells : List AtotalCadCell3Model) (sheets : List AtotalSheetModel)
    (nBranches : Nat) (vt : AtotalVertStarModel) (incids : List AtotalVertIncidModel)
    (vIdx k : Nat) (hidx : vt.incFirst + k < incids.length) : Prop :=
  let inc := incids[vt.incFirst + k]'hidx
  inc.vertId = vIdx ∧ inc.branchId < nBranches ∧ inc.sheetId < sheets.length ∧
  inc.dirIn ≤ 1 ∧ inc.flags = atotalFlagActive ∧
  ∀ (hs : inc.sheetId < sheets.length),
    let sh := sheets[inc.sheetId]'hs
    sh.cellBelow < cells.length ∧ sh.cellAbove < cells.length ∧ sh.cellBelow ≠ sh.cellAbove ∧
    let kb := (cells.getD sh.cellBelow default).keep3d
    let ka := (cells.getD sh.cellAbove default).keep3d
    kb ≤ 1 ∧ ka ≤ 1 ∧
    (kb ≠ ka → inc.pairIdx < vt.incCount ∧ inc.pairIdx ≠ k ∧
      ∀ (hp : vt.incFirst + inc.pairIdx < incids.length),
        let pr := incids[vt.incFirst + inc.pairIdx]'hp
        pr.vertId = vIdx ∧ pr.sheetId = inc.sheetId ∧
        pr.dirIn = 1 - inc.dirIn ∧ pr.pairIdx = k)

public theorem brep_atotal_check_one_vertex_star_wp (Γ : Env) :
    ∀ xs m Q X, brepAtotalCheckOneVertexStarSpec xs m Q X →
      Func.wp Γ brep_atotal_check_one_vertex_star.body xs m Q X := by
  dsimp [brep_atotal_check_one_vertex_star]
  rintro ⟨ctxPtr, vIdxBv, ⟨⟩⟩ m Q X
    ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids,
     nBase, nAdjs, nBranches, nSectors, op, flags,
     cells, sheets, verts, incids, hHdr, hArrC, hArrSh, hArrV, hArrI, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ 1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
        sheets.length ≤ atotalMaxSheets ∧ nBranches ≤ atotalMaxBranches ∧
        verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
        ∃ (hv : vIdxBv.toNat < verts.length),
          AtotalOneVertStarOk cells sheets nBranches (verts[vIdxBv.toNat]'hv)
            incids vIdxBv.toNat) → Q (rc, ()) m) := hQ
  clear hQ
  have hF6 : HoldPostAt (¬ (1 ≤ cells.length ∧ cells.length ≤ atotalMaxCells ∧
      sheets.length ≤ atotalMaxSheets ∧ nBranches ≤ atotalMaxBranches ∧
      verts.length ≤ atotalMaxVerts ∧ incids.length ≤ atotalMaxIncids ∧
      ∃ (hv : vIdxBv.toNat < verts.length),
        AtotalOneVertStarOk cells sheets nBranches (verts[vIdxBv.toNat]'hv)
          incids vIdxBv.toNat) → Q (6#64, ()) m) :=
    fun hN => hHold 6#64 (Or.inr rfl) (fail6_iff_at hN)
  rcases hHdr with ⟨_, hnc64, _, hns64, hnb64, _, hnv64, hni64, _, _,
    _, _, lpCells, lnCells, _, _, lpSheets, lnSheets, _, lnBranches, _, _,
    lpVerts, lnVerts, lpIncids, lnIncids, _, _⟩
  have hNC := bv64_ofNat_toNat_at hnc64; have hNS := bv64_ofNat_toNat_at hns64
  have hNB := bv64_ofNat_toNat_at hnb64; have hNV := bv64_ofNat_toNat_at hnv64
  have hNI := bv64_ofNat_toNat_at hni64
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have h3N : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  have hMaxBN : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_check_one_vertex_star_body
  c0_hfast_nogrp; apply wp_load64_at lpCells; c0_hfast_nogrp; apply wp_load64_at lnCells
  c0_hfast_nogrp; apply wp_load64_at lpSheets; c0_hfast_nogrp; apply wp_load64_at lnSheets
  c0_hfast_nogrp; apply wp_load64_at lnBranches; c0_hfast_nogrp; apply wp_load64_at lpVerts
  c0_hfast_nogrp; apply wp_load64_at lnVerts; c0_hfast_nogrp; apply wp_load64_at lpIncids
  c0_hfast_nogrp; apply wp_load64_at lnIncids
  clear lpCells lnCells lpSheets lnSheets lnBranches lpVerts lnVerts lpIncids lnIncids
  c0_hfast_nogrp
  · exact hF6 fun h => by
      have := h.1; have h0 := congrArg BitVec.toNat hc; rw [hNC, h0N] at h0; omega
  · exact hF6 fun h => by have := h.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 fun h => by have := h.2.2.1; dsimp only [atotalMaxSheets] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.1; dsimp only [atotalMaxBranches] at this; omega
  · exact hF6 fun h => by rcases h.2.2.2.2.2.2 with ⟨hv, _⟩; omega
  · exact hF6 fun h => by have := h.2.2.2.2.1; dsimp only [atotalMaxVerts] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.2.2.1; dsimp only [atotalMaxIncids] at this; omega
  · rename_i hncNe0 hncLe hnsLe hnbLe hvLtBv hnvLe
    have hncPos : 1 ≤ cells.length := by
      have : cells.length ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by rw [hNC, h0N, h0]))
      omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hnsMax : sheets.length ≤ atotalMaxSheets := by dsimp only [atotalMaxSheets]; omega
    have hnbMax : nBranches ≤ atotalMaxBranches := by dsimp only [atotalMaxBranches]; omega
    have hnvMax : verts.length ≤ atotalMaxVerts := by dsimp only [atotalMaxVerts]; omega
    have hniMax : incids.length ≤ atotalMaxIncids := by dsimp only [atotalMaxIncids]; omega
    have hvLt : vIdxBv.toNat < verts.length := by omega
    clear hncNe0 hncLe hnsLe hnbLe hvLtBv hnvLe hc hnc64 hns64 hnb64 hnv64 hni64
    let vt := verts[vIdxBv.toNat]'hvLt
    have hF6V : HoldPostAt (¬ AtotalOneVertStarOk cells sheets nBranches vt incids
        vIdxBv.toNat → Q (6#64, ()) m) := fun hN => hF6 fun h => by
      rcases h.2.2.2.2.2.2 with ⟨_, ho⟩; exact hN ho
    have hV : AtotalVertStarRoAt _ vt m := vertArr_at_bv_at hArrV vIdxBv hvLt
    rcases hV with ⟨hvid32, hval32, hif32, hic32, hvk32, _, lvid, lval, lif, lic, lvk, lvfl, _⟩
    have hIfZ := bv32_zext64_toNat_at vt.incFirst hif32
    have hIcZ := bv32_zext64_toNat_at vt.incCount hic32
    have hValZ := bv32_zext64_toNat_at vt.surfValence hval32
    have hVkZ := bv32_zext64_toNat_at vt.vertKind hvk32
    apply wp_load32_at lvid; c0_hfast_nogrp; apply wp_load32_at lval
    c0_hfast_nogrp; apply wp_load32_at lif; c0_hfast_nogrp; apply wp_load32_at lic
    c0_hfast_nogrp; apply wp_load32_at lvk; c0_hfast_nogrp; apply wp_load32_at lvfl
    clear lvid lval lif lic lvk lvfl
    c0_hfast_nogrp
    · exact hF6V fun ho => hc ((zext32_eq_bv_iff_at hvid32).mpr ho.1)
    · exact hF6V fun ho => by have := ho.2.1; omega
    · exact hF6V fun ho => by have := ho.2.2.1; omega
    · exact hF6V fun ho => hc ho.2.2.2.1
    · exact hF6V fun ho => by have := ho.2.2.2.2.1; omega
    · rename_i _ _ _ _ hifLe
      have hsub : (BitVec.ofNat 64 incids.length -
          BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst)).toNat =
          incids.length - vt.incFirst := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hNI, hIfZ]; omega)), hNI, hIfZ]
      exact hF6V fun ho => by have := ho.2.2.2.2.1; omega
    · rename_i hvidBv hvalGe2 hvkLe hvflAct hifLe
      have hvidEq : vt.vertId = vIdxBv.toNat := (zext32_eq_bv_iff_at hvid32).mp hvidBv
      have hvalOk : 2 ≤ vt.surfValence := by omega
      have hvkOk : vt.vertKind ≤ 3 := by omega
      have hsub : (BitVec.ofNat 64 incids.length -
          BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst)).toNat =
          incids.length - vt.incFirst := by
        rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hNI, hIfZ]; omega)), hNI, hIfZ]
      have hRange : vt.incFirst + vt.incCount ≤ incids.length := by omega
      clear hvidBv hvalGe2 hvkLe hifLe hc hsub hValZ hVkZ hval32 hvk32 hvid32
      floop_inv
        (inv := fun (j, ()) ml => ml = m ∧ j.toNat ≤ vt.incCount ∧
          ∀ (k : Nat) (_ : k < j.toNat) (hidx : vt.incFirst + k < incids.length),
            OneVertIncidOk cells sheets nBranches vt incids vIdxBv.toNat k hidx)
        (μ := fun (j, ()) => vt.incCount - j.toNat)
      · fjump; exact ⟨rfl, by omega, fun _ hj => by omega⟩
      · rename_i ihJ hjLe hPrevJ
        c0_hfast_nogrp
        · have hjLt : j.toNat < vt.incCount := by omega
          have hj1Nat := bv64_add1_toNat_at (x := j) (by omega)
          have hIdxNat : (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) + j).toNat =
              vt.incFirst + j.toNat := by
            rw [BitVec.toNat_add, hIfZ, Nat.mod_eq_of_lt (by omega)]
          have hIdxLt : vt.incFirst + j.toNat < incids.length := by omega
          have hF6I : HoldPostAt (¬ OneVertIncidOk cells sheets nBranches vt incids
              vIdxBv.toNat j.toNat hIdxLt → Q (6#64, ()) m) := fun hN =>
            hF6V fun ho => hN (ho.2.2.2.2.2.2 j.toNat hjLt hIdxLt)
          let inc := incids[vt.incFirst + j.toNat]'hIdxLt
          have hInc : AtotalVertIncidRoAt _ inc m := incidArr_at_idx_at hArrI _ hIdxNat hIdxLt
          rcases hInc with ⟨hiv32, hib32, his32, hdi32, hpi32, _,
            liv, lib, lis, ldi, lpi, lifl, _⟩
          have hIbZ := bv32_zext64_toNat_at inc.branchId hib32
          have hIsZ := bv32_zext64_toNat_at inc.sheetId his32
          have hDiZ := bv32_zext64_toNat_at inc.dirIn hdi32
          have hPiZ := bv32_zext64_toNat_at inc.pairIdx hpi32
          apply wp_load32_at liv; c0_hfast_nogrp; apply wp_load32_at lib
          c0_hfast_nogrp; apply wp_load32_at lis; c0_hfast_nogrp; apply wp_load32_at ldi
          c0_hfast_nogrp; apply wp_load32_at lpi; c0_hfast_nogrp; apply wp_load32_at lifl
          clear liv lib lis ldi lpi lifl
          c0_hfast_nogrp
          · exact hF6I fun hi => hc ((zext32_eq_bv_iff_at hiv32).mpr hi.1)
          · exact hF6I fun hi => by have := hi.2.1; dsimp only [inc] at *; omega
          · exact hF6I fun hi => by have := hi.2.2.1; dsimp only [inc] at *; omega
          · exact hF6I fun hi => by have := hi.2.2.2.1; dsimp only [inc] at *; omega
          · exact hF6I fun hi => hc hi.2.2.2.2.1
          · rename_i hivBv hibLt hisLt hdiLe
            have hivEq : inc.vertId = vIdxBv.toNat := (zext32_eq_bv_iff_at hiv32).mp hivBv
            have hibOk : inc.branchId < nBranches := by omega
            have hisOk : inc.sheetId < sheets.length := by omega
            have hdiOk : inc.dirIn ≤ 1 := by omega
            have hiflAct : inc.flags = atotalFlagActive := hc
            clear hivBv hibLt hisLt hdiLe hc hiv32 hib32 hIbZ
            let sh := sheets[inc.sheetId]'hisOk
            have hSh : AtotalSheetRoAt _ sh m := sheetArr_at_idx_at hArrSh _ hIsZ hisOk
            rcases hSh with ⟨_, _, _, hcb32, hca32, _, _, _, _, _, lcb, lca, _, _, _⟩
            have hCbZ := bv32_zext64_toNat_at sh.cellBelow hcb32
            have hCaZ := bv32_zext64_toNat_at sh.cellAbove hca32
            apply wp_load32_at lcb; c0_hfast_nogrp; apply wp_load32_at lca
            clear lcb lca
            c0_hfast_nogrp
            · exact hF6I fun hi => by
                have := (hi.2.2.2.2.2 hisOk).1; dsimp only [sh, inc] at *; omega
            · exact hF6I fun hi => by
                have := (hi.2.2.2.2.2 hisOk).2.1; dsimp only [sh, inc] at *; omega
            · exact hF6I fun hi =>
                (hi.2.2.2.2.2 hisOk).2.2.1 ((zext32_eq_iff_at hcb32 hca32).mp hc)
            · rename_i hcbLt hcaLt
              have hcbOk : sh.cellBelow < cells.length := by omega
              have hcaOk : sh.cellAbove < cells.length := by omega
              have hcbNe : sh.cellBelow ≠ sh.cellAbove := fun he =>
                hc ((zext32_eq_iff_at hcb32 hca32).mpr he)
              clear hcbLt hcaLt hc
              have hCB := cell3Arr_at_idx_at hArrC _ hCbZ hcbOk
              have hCA := cell3Arr_at_idx_at hArrC _ hCaZ hcaOk
              have hkb32 := hCB.1.2.2.2.2.2.2.2.2.2.2.2.1
              have hka32 := hCA.1.2.2.2.2.2.2.2.2.2.2.2.1
              have lkb := hCB.2.2.2.2.2.2.2.2.2.2.2.2.1
              have lka := hCA.2.2.2.2.2.2.2.2.2.2.2.2.1
              clear hCB hCA hCbZ hCaZ hcb32 hca32
              have hKbZ := bv32_zext64_toNat_at _ hkb32
              have hKaZ := bv32_zext64_toNat_at _ hka32
              have hKbGet : (cells.getD sh.cellBelow default).keep3d =
                  (cells[sh.cellBelow]'hcbOk).keep3d := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcbOk]; rfl
              have hKaGet : (cells.getD sh.cellAbove default).keep3d =
                  (cells[sh.cellAbove]'hcaOk).keep3d := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hcaOk]; rfl
              apply wp_load32_at lkb; c0_hfast_nogrp; apply wp_load32_at lka
              clear lkb lka
              c0_hfast_nogrp
              · exact hF6I fun hi => by
                  have := (hi.2.2.2.2.2 hisOk).2.2.2.1; rw [hKbGet] at this; omega
              · exact hF6I fun hi => by
                  have := (hi.2.2.2.2.2 hisOk).2.2.2.2.1; rw [hKaGet] at this; omega
              · rename_i hkbLe
                have hkbOk : (cells[sh.cellBelow]'hcbOk).keep3d ≤ 1 := by omega
                have hkaOk : (cells[sh.cellAbove]'hcaOk).keep3d ≤ 1 := by omega
                clear hkbLe hc hKbZ hKaZ
                apply wp_join_group (ts := [])
                  (P := fun () mlN => mlN = m ∧
                    OneVertIncidOk cells sheets nBranches vt incids vIdxBv.toNat j.toNat hIdxLt)
                · rintro _Jpr ⟨⟩ mlN ⟨rfl, hCurOk⟩
                  dsimp only [Blocks.get_here]; c0_hfast_nogrp
                  apply ihJ _ _ (by dsimp only; omega); dsimp only
                  refine ⟨rfl, by omega, fun k hk hidx' => ?_⟩
                  by_cases hke : k = j.toNat
                  · subst hke; exact hCurOk
                  · exact hPrevJ k (by omega) hidx'
                · intro _Jpr _hJpr
                  c0_hfast_nogrp
                  · rename_i hneBv
                    have hne : (cells.getD sh.cellBelow default).keep3d ≠
                        (cells.getD sh.cellAbove default).keep3d := by
                      rw [hKbGet, hKaGet]
                      exact fun he => hneBv ((zext32_eq_iff_at hkb32 hka32).mpr he)
                    exact hF6I fun hi => by
                      have := ((hi.2.2.2.2.2 hisOk).2.2.2.2.2 hne).1; dsimp only [inc] at *; omega
                  · rename_i hneBv _
                    have hne : (cells.getD sh.cellBelow default).keep3d ≠
                        (cells.getD sh.cellAbove default).keep3d := by
                      rw [hKbGet, hKaGet]
                      exact fun he => hneBv ((zext32_eq_iff_at hkb32 hka32).mpr he)
                    exact hF6I fun hi =>
                      ((hi.2.2.2.2.2 hisOk).2.2.2.2.2 hne).2.1 ((zext32_eq_bv_iff_at hpi32).mp hc)
                  · rename_i hneBv hpiLtBv
                    have hne : (cells.getD sh.cellBelow default).keep3d ≠
                        (cells.getD sh.cellAbove default).keep3d := by
                      rw [hKbGet, hKaGet]
                      exact fun he => hneBv ((zext32_eq_iff_at hkb32 hka32).mpr he)
                    have hpiLt : inc.pairIdx < vt.incCount := by omega
                    have hpiNe : inc.pairIdx ≠ j.toNat := fun he =>
                      hc ((zext32_eq_bv_iff_at hpi32).mpr he)
                    clear hneBv hpiLtBv hc
                    have hPIdxNat : (BitVec.setWidth 64 (BitVec.ofNat 32 vt.incFirst) +
                        BitVec.setWidth 64 (BitVec.ofNat 32 inc.pairIdx)).toNat =
                        vt.incFirst + inc.pairIdx := by
                      rw [BitVec.toNat_add, hIfZ, hPiZ, Nat.mod_eq_of_lt (by omega)]
                    have hPIdxLt : vt.incFirst + inc.pairIdx < incids.length := by omega
                    have hF6P : HoldPostAt (¬ (let pr := incids[vt.incFirst + inc.pairIdx]'hPIdxLt
                        pr.vertId = vIdxBv.toNat ∧ pr.sheetId = inc.sheetId ∧
                        pr.dirIn = 1 - inc.dirIn ∧ pr.pairIdx = j.toNat) → Q (6#64, ()) m) :=
                      fun hN => hF6I fun hi => hN (((hi.2.2.2.2.2 hisOk).2.2.2.2.2 hne).2.2 hPIdxLt)
                    have hPr := incidArr_at_idx_at hArrI _ hPIdxNat hPIdxLt
                    rcases hPr with ⟨hpv32, _, hps32, hpd32, hpp32, _,
                      lpv, _, lps, lpd, lpp, _, _⟩
                    have hSub1 : ((1 : BitVec 64) - BitVec.setWidth 64
                        (BitVec.ofNat 32 inc.dirIn)).toNat = 1 - inc.dirIn := by
                      rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hDiZ, h1N]; omega)),
                        h1N, hDiZ]
                    apply wp_load32_at lpv; clear lpv; c0_hfast_nogrp
                    · exact hF6P fun hp => hc ((zext32_eq_bv_iff_at hpv32).mpr hp.1)
                    · have hpvBv := hc; clear hc
                      apply wp_load32_at lps; clear lps; c0_hfast_nogrp
                      · exact hF6P fun hp => hc ((zext32_eq_iff_at hps32 his32).mpr hp.2.1)
                      · have hpsBv := hc; clear hc
                        apply wp_load32_at lpd; clear lpd; c0_hfast_nogrp
                        · exact hF6P fun hp =>
                            hc ((zext32_eq_bv_iff_at hpd32).mpr (by rw [hSub1]; exact hp.2.2.1))
                        · have hpdBv := hc; clear hc
                          apply wp_load32_at lpp; clear lpp; c0_hfast_nogrp
                          · exact hF6P fun hp => hc ((zext32_eq_bv_iff_at hpp32).mpr hp.2.2.2)
                          · apply _hJpr
                            refine ⟨rfl, hivEq, hibOk, hisOk, hdiOk, hiflAct,
                              fun _ => ⟨hcbOk, hcaOk, hcbNe,
                                by rw [hKbGet]; exact hkbOk, by rw [hKaGet]; exact hkaOk,
                                fun _ => ⟨hpiLt, hpiNe, fun _ =>
                                  ⟨(zext32_eq_bv_iff_at hpv32).mp hpvBv,
                                   (zext32_eq_iff_at hps32 his32).mp hpsBv,
                                   by rw [← hSub1]; exact (zext32_eq_bv_iff_at hpd32).mp hpdBv,
                                   (zext32_eq_bv_iff_at hpp32).mp hc⟩⟩⟩⟩
                  · have heq := (zext32_eq_iff_at hkb32 hka32).mp hc
                    apply _hJpr
                    exact ⟨rfl, hivEq, hibOk, hisOk, hdiOk, hiflAct,
                      fun _ => ⟨hcbOk, hcaOk, hcbNe,
                        by rw [hKbGet]; exact hkbOk, by rw [hKaGet]; exact hkaOk,
                        fun hne => by rw [hKbGet, hKaGet] at hne; exact absurd heq hne⟩⟩
        · have hjEq : j.toNat = vt.incCount := by omega
          rw [hjEq] at hPrevJ
          exact hHold 1#64 (Or.inl rfl)
            ⟨fun _ => ⟨hncPos, hncMax, hnsMax, hnbMax, hnvMax, hniMax, hvLt,
              hvidEq, hvalOk, hvkOk, hvflAct, hRange, hniMax, hPrevJ⟩, fun _ => rfl⟩

#assert_std3 brep_atotal_check_one_vertex_star_wp

public theorem brep_atotal_check_triple_vertex_star_wp (Γ : Env)
    (hOne : Γ.Has "brep_atotal_check_one_vertex_star" brepAtotalCheckOneVertexStarSpec) :
    ∀ xs m Q X, brepAtotalCheckTripleVertexStarSpec xs m Q X →
      Func.wp Γ brep_atotal_check_triple_vertex_star.body xs m Q X := by
  dsimp [brep_atotal_check_triple_vertex_star]
  rintro ⟨ctxPtr, ⟨⟩⟩ m Q X
    ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids,
     nBase, nAdjs, nBranches, nSectors, op, flags,
     cells, sheets, verts, incids, hHdr, hArrC, hArrSh, hArrV, hArrI, hQ⟩
  have hHold : HoldPostAt (∀ (rc : BitVec 64), (rc = 1#64 ∨ rc = 6#64) →
      (rc = 1#64 ↔ AtotalVertStarsOk cells sheets nBranches verts incids) → Q (rc, ()) m) := hQ
  clear hQ
  have hF6 : HoldPostAt (¬ AtotalVertStarsOk cells sheets nBranches verts incids →
      Q (6#64, ()) m) := fun hN => hHold 6#64 (Or.inr rfl) (fail6_iff_at hN)
  have hHdrSave := hHdr
  rcases hHdr with ⟨_, hnc64, _, hns64, hnb64, _, hnv64, hni64, _, _,
    _, _, _, lnCells, _, _, _, lnSheets, _, lnBranches, _, _,
    lpVerts, lnVerts, _, lnIncids, _, _⟩
  have hNC := bv64_ofNat_toNat_at hnc64; have hNS := bv64_ofNat_toNat_at hns64
  have hNB := bv64_ofNat_toNat_at hnb64; have hNV := bv64_ofNat_toNat_at hnv64
  have hNI := bv64_ofNat_toNat_at hni64
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have hMaxBN : BitVec.toNat (4096 : BitVec 64) = 4096 := rfl
  have hMaxCN : BitVec.toNat (16384 : BitVec 64) = 16384 := rfl
  unfold Func.wp brep_atotal_check_triple_vertex_star_body
  c0_hfast_nogrp; apply wp_load64_at lnCells; c0_hfast_nogrp; apply wp_load64_at lnSheets
  c0_hfast_nogrp; apply wp_load64_at lnBranches; c0_hfast_nogrp; apply wp_load64_at lpVerts
  c0_hfast_nogrp; apply wp_load64_at lnVerts; c0_hfast_nogrp; apply wp_load64_at lnIncids
  clear lnCells lnSheets lnBranches lpVerts lnVerts lnIncids
  c0_hfast_nogrp
  · exact hF6 fun h => by
      have := h.1; have h0 := congrArg BitVec.toNat hc; rw [hNC, h0N] at h0; omega
  · exact hF6 fun h => by have := h.2.1; dsimp only [atotalMaxCells] at this; omega
  · exact hF6 fun h => by have := h.2.2.1; dsimp only [atotalMaxSheets] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.1; dsimp only [atotalMaxBranches] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.2.1; dsimp only [atotalMaxVerts] at this; omega
  · exact hF6 fun h => by have := h.2.2.2.2.2.1; dsimp only [atotalMaxIncids] at this; omega
  · rename_i hncNe0 hncLe hnsLe hnbLe hnvLe
    have hncPos : 1 ≤ cells.length := by
      have : cells.length ≠ 0 := fun h0 => hncNe0 (BitVec.eq_of_toNat_eq (by rw [hNC, h0N, h0]))
      omega
    have hncMax : cells.length ≤ atotalMaxCells := by dsimp only [atotalMaxCells]; omega
    have hnsMax : sheets.length ≤ atotalMaxSheets := by dsimp only [atotalMaxSheets]; omega
    have hnbMax : nBranches ≤ atotalMaxBranches := by dsimp only [atotalMaxBranches]; omega
    have hnvMax : verts.length ≤ atotalMaxVerts := by dsimp only [atotalMaxVerts]; omega
    have hniMax : incids.length ≤ atotalMaxIncids := by dsimp only [atotalMaxIncids]; omega
    floop_inv
      (inv := fun (cur, v, ()) ml =>
        ml = m ∧ v.toNat ≤ verts.length ∧ cur.toNat ≤ incids.length ∧
        cur.toNat = atotalVertIncPrefix verts v.toNat ∧
        ∀ (k : Nat) (hk : k < verts.length), k < v.toNat →
          let vt := verts[k]'hk
          vt.incFirst = atotalVertIncPrefix verts k ∧
          AtotalOneVertStarOk cells sheets nBranches vt incids k)
      (μ := fun (_, v, ()) => verts.length - v.toNat)
    · fjump; exact ⟨rfl, by omega, by omega, by rw [h0N]; rfl, fun _ _ hk => by omega⟩
    · rename_i ihV hvLe hCurLe hCurEq hPrevV
      c0_hfast_nogrp
      · have hvLt : v.toNat < verts.length := by omega
        have hv1Nat := bv64_add1_toNat_at (x := v) (by omega)
        let vt := verts[v.toNat]'hvLt
        have hV : AtotalVertStarRoAt _ vt m := vertArr_at_bv_at hArrV v hvLt
        rcases hV with ⟨_, _, hif32, hic32, _, _, _, _, lif, lic, _, _, _⟩
        have hIcZ := bv32_zext64_toNat_at vt.incCount hic32
        apply wp_load32_at lif; c0_hfast_nogrp; apply wp_load32_at lic
        clear lif lic
        c0_hfast_nogrp
        · exact hF6 fun h => hc ((zext32_eq_bv_iff_at hif32).mpr
            (by rw [hCurEq]; exact (h.2.2.2.2.2.2.1 v.toNat hvLt).1))
        · have hsub : (BitVec.ofNat 64 incids.length - cur).toNat = incids.length - cur.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hNI]; omega)), hNI]
          exact hF6 fun h => by
            have hvm := h.2.2.2.2.2.2.1 v.toNat hvLt
            have := hvm.1; have := hvm.2.2.2.2.2.1; dsimp only [vt] at hIcZ hc; omega
        · rename_i hifEqBv
          have hifEq : vt.incFirst = atotalVertIncPrefix verts v.toNat := by
            rw [← hCurEq]; exact (zext32_eq_bv_iff_at hif32).mp hifEqBv
          have hsub : (BitVec.ofNat 64 incids.length - cur).toNat = incids.length - cur.toNat := by
            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by rw [hNI]; omega)), hNI]
          have hicLe : cur.toNat + vt.incCount ≤ incids.length := by omega
          apply wp_call_of_spec; apply hOne
          dsimp only [vals, Arg.val, brepAtotalCheckOneVertexStarSpec]
          refine ⟨pBase, pCells, pAdjs, pSheets, pBranches, pSectors, pVerts, pIncids,
            nBase, nAdjs, nBranches, nSectors, op, flags,
            cells, sheets, verts, incids, hHdrSave, hArrC, hArrSh, hArrV, hArrI,
            fun rc hrc hiff => ?_⟩
          c0_hfast_nogrp
          · exact hF6 fun h => hc (hiff.mpr ⟨hncPos, hncMax, hnsMax, hnbMax, hnvMax, hniMax, hvLt,
              (h.2.2.2.2.2.2.1 v.toNat hvLt).2⟩)
          · have ⟨_, _, _, _, _, _, _, hOkV⟩ := hiff.mp hc
            have hCurNext : (cur + BitVec.setWidth 64 (BitVec.ofNat 32 vt.incCount)).toNat =
                atotalVertIncPrefix verts (v.toNat + 1) := by
              rw [BitVec.toNat_add, hIcZ, hCurEq, atotalVertIncPrefix_step verts v.toNat hvLt,
                Nat.mod_eq_of_lt (by dsimp only [vt] at hicLe; omega)]
            apply ihV _ _ (by dsimp only; omega); dsimp only
            refine ⟨rfl, by omega,
              by rw [hCurNext, atotalVertIncPrefix_step verts v.toNat hvLt]
                 dsimp only [vt] at hicLe; omega,
              by rw [hv1Nat, hCurNext], fun k hk hkl => ?_⟩
            by_cases hke : k = v.toNat
            · subst hke; exact ⟨hifEq, hOkV⟩
            · exact hPrevV k hk (by omega)
      · have hvEq : v.toNat = verts.length := by omega
        rw [hvEq] at hCurEq
        exact hF6 fun h => hc (BitVec.eq_of_toNat_eq (by rw [hCurEq, hNI, h.2.2.2.2.2.2.2]))
      · have hvEq : v.toNat = verts.length := by omega
        rw [hvEq] at hCurEq hPrevV
        have hSumEq : atotalVertIncPrefix verts verts.length = incids.length := by
          rw [← hCurEq, hc, hNI]
        exact hHold 1#64 (Or.inl rfl)
          ⟨fun _ => ⟨hncPos, hncMax, hnsMax, hnbMax, hnvMax, hniMax,
            fun k hk => hPrevV k hk hk, hSumEq⟩, fun _ => rfl⟩

#assert_std3 brep_atotal_check_triple_vertex_star_wp
#assert_std3 HoldPostAt
#assert_std3 wp_load32_at
#assert_std3 wp_load64_at
#assert_std3 wp_store32_at
#assert_std3 wp_store64_at
#assert_std3 bv32_zext64_toNat_at
#assert_std3 bv32_sext64_ofInt_at
#assert_std3 bv64_ofNat_toNat_at
#assert_std3 bv64_add1_toNat_at
#assert_std3 bv64_mul8_at
#assert_std3 bv64_mul32_at
#assert_std3 bv64_mul64_at
#assert_std3 bv64_mul128_at
#assert_std3 bv64_ofInt_toInt_at
#assert_std3 bv64_ofInt_eq_iff_at
#assert_std3 bv64_ofInt_eq_zero_iff_at
#assert_std3 bv64_ofInt_slt_true_iff_at
#assert_std3 bv64_ofInt_slt_false_iff_at
#assert_std3 bv64_ofInt_sle_true_iff_at
#assert_std3 bv64_ofInt_sle_false_iff_at
#assert_std3 bv64_ofInt_mul_at
#assert_std3 bv64_ofInt_sub_at
#assert_std3 bv64_shift_ok_1m_at
#assert_std3 bv64_shift_fail_1m_at
#assert_std3 bv64_or_eq_zero_iff_at
#assert_std3 bv64_and1_eq_zero_iff_at
#assert_std3 zext32_eq_iff_at
#assert_std3 zext32_eq_bv_iff_at
#assert_std3 fail6_iff_at
#assert_std3 fail0_iff_at
#assert_std3 loadVal_cell32
#assert_std3 store_cell32
#assert_std3 array32_eight_eq_at
#assert_std3 array32_four_eq_at
#assert_std3 atotalJetSectorAt_to_ro
#assert_std3 atotalJetSectorArrayAt_append
#assert_std3 atotalJetSectorArrayAt_to_ro
#assert_std3 atotalJetSectorArrayAt_focus
#assert_std3 atotalJetSectorArrayAt_focus_pair
#assert_std3 atotalJetSectorArrayAt_swap_pair
#assert_std3 cell3Arr_at_idx_at
#assert_std3 baseArr_at_idx_at
#assert_std3 baseArr_at_bv_at
#assert_std3 adjArr_at_bv_at
#assert_std3 sheetArr_at_idx_at
#assert_std3 vertArr_at_bv_at
#assert_std3 incidArr_at_idx_at

end LeanQbe.T.Examples.BRep.Proofs
