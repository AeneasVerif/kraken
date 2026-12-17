/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.ProfileProd
public import LeanQbe.T.Examples.BRep.Proofs.ProfileProdMath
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
# FrameCalc V2.10 Core WP Proofs for Phase 6 Wave P6-2 Profile Producer
  (`BRep/Proofs/ProfileProdCoreWp.lean`)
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
open LeanQbe.T.Examples.BRep.Src.ProfileProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind
/-! ## 1. Reusable Load/Store, BitVec, & Separation-Logic Slot/Array Helpers -/
public theorem wp_load64_pp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩
public theorem wp_store64_pp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩
public theorem wp_store64_arg_pp {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v : Arg Val i64} {a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v.val)) :
    wp Γ Q X (Expr.store (t := i64) v (Arg.var a) k) m := ⟨hok, hk⟩
public theorem wp_let_mem {P G : Mem 64 → Prop} {m : Mem 64}
    (hm : P m) (h : ∀ m', P m' → G m') : G m := h m hm
private abbrev ws := @wp_store64_arg_pp
local macro "fstep_store4 " a:term:arg b:term:arg c:term:arg d:term:arg
    " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
    fsteps_nogrp; ftactic => apply ws $a
    fsteps_nogrp; ftactic => apply ws $b
    fsteps_nogrp; ftactic => apply ws $c
    fsteps_nogrp; ftactic => apply ws $d; ($k:tacticSeq)))
local macro "fstep_store8 " a:term:arg b:term:arg c:term:arg d:term:arg e:term:arg f:term:arg
    g:term:arg h:term:arg " => " k:tacticSeq : tactic =>
  `(tactic| (sym =>
   fsteps_nogrp; ftactic => apply ws $a
   fsteps_nogrp; ftactic => apply ws $b
   fsteps_nogrp; ftactic => apply ws $c
   fsteps_nogrp; ftactic => apply ws $d
   fsteps_nogrp; ftactic => apply ws $e
   fsteps_nogrp; ftactic => apply ws $f
   fsteps_nogrp; ftactic => apply ws $g
   fsteps_nogrp; ftactic => apply ws $h; ($k:tacticSeq)))
public theorem bv64_ofNat_toNat_pp {n : Nat} (hn : n < 2 ^ 64) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
public theorem bv64_ofNat_toNat_eq_pp (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp
public theorem bv64_mul_eq_ofNat_pp (a b : Nat) :
    BitVec.ofNat 64 a * BitVec.ofNat 64 b = BitVec.ofNat 64 (a * b) := (BitVec.ofNat_mul a b).symm
public theorem bv64_add_eq_ofNat_pp (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod_mod, Nat.mod_add_mod]
public theorem bv64_ptr_shift_pp (base : BitVec 64) (stride a b : Nat) :
    base + BitVec.ofNat 64 (stride * a) + BitVec.ofNat 64 (stride * b) =
      base + BitVec.ofNat 64 (stride * (a + b)) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mul_add]
public theorem bv64_ofNat_eq_ofInt_pp (n : Nat) : BitVec.ofNat 64 n = BitVec.ofInt 64 n := rfl
public theorem bv64_sub_ofNat_pp {a b : Nat} (hba : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
    (by rw [bv64_ofNat_toNat_pp ha, bv64_ofNat_toNat_pp (by omega)]; exact hba)),
    bv64_ofNat_toNat_pp ha, bv64_ofNat_toNat_pp (by omega), bv64_ofNat_toNat_pp (by omega)]
public theorem bv64_ushr1_pp {a : Nat} (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a >>> (1 : BitVec 64) = BitVec.ofNat 64 (a / 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [show BitVec.ofNat 64 a >>> (1 : BitVec 64) = BitVec.ofNat 64 a >>> (1 : Nat) from rfl,
    BitVec.toNat_ushiftRight, bv64_ofNat_toNat_pp ha, bv64_ofNat_toNat_pp (by omega)]
  exact Nat.shiftRight_eq_div_pow a 1
private theorem bv64_eq_nat_pp {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have h1 := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat_pp ha, bv64_ofNat_toNat_pp hb] at h1
private theorem bv64_eq_bv_nat_pp {a : Nat} {x : BitVec 64} (ha : a < 2 ^ 64)
    (h : BitVec.ofNat 64 a = x) : a = x.toNat := by
  have h1 := congrArg BitVec.toNat h; rwa [bv64_ofNat_toNat_pp ha] at h1
public theorem bv64_add1_toNat_pp {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + (1 : BitVec 64)).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show ((1 : BitVec 64)).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]
public theorem bv64_mul64_pp (base i : BitVec 64) :
    base + i * (64 : BitVec 64) = base + BitVec.ofNat 64 (64 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_mul32_pp (base i : BitVec 64) :
    base + i * (32 : BitVec 64) = base + BitVec.ofNat 64 (32 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq; c0_grind
public theorem bv64_idx32_pp (p idx : BitVec 64) (n : Nat) (h : idx.toNat = n) :
    p + idx * (32 : BitVec 64) = p + BitVec.ofNat 64 (32 * n) := by rw [bv64_mul32_pp, h]
public theorem bv64_idx64_pp (p idx : BitVec 64) (n : Nat) (h : idx.toNat = n) :
    p + idx * (64 : BitVec 64) = p + BitVec.ofNat 64 (64 * n) := by rw [bv64_mul64_pp, h]
public theorem bv64_ofInt_toInt_pp {v : Int} (hv : profProdInI64Range v) :
    (BitVec.ofInt 64 v).toInt = v := by
  rw [BitVec.toInt_ofInt, Int.bmod_def]; unfold profProdInI64Range at hv; omega
private theorem bv64_toInt_inRange_pp (x : BitVec 64) : profProdInI64Range x.toInt :=
  ⟨x.le_toInt, x.toInt_lt⟩
private theorem bv64_ofInt_toNat_int_pp {v : Int} (hv : profProdInI64Range v) :
    ((BitVec.ofInt 64 v).toNat : Int) = if 0 ≤ v then v else v + 2 ^ 64 := by
  have h1 := bv64_ofInt_toInt_pp hv; rw [BitVec.toInt_eq_toNat_cond] at h1
  have hlt := (BitVec.ofInt 64 v).isLt; unfold profProdInI64Range at hv
  split at h1 <;> split <;> omega
public theorem bv64_ofInt_eq_iff_pp {a b : Int}
    (ha : profProdInI64Range a) (hb : profProdInI64Range b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b :=
  ⟨fun h => by have hi := congrArg BitVec.toInt h; rwa [bv64_ofInt_toInt_pp ha,
     bv64_ofInt_toInt_pp hb] at hi, fun h => by subst h; rfl⟩
public theorem bv64_ofInt_eq_zero_iff_pp {v : Int} (hv : profProdInI64Range v) :
    BitVec.ofInt 64 v = 0#64 ↔ v = 0 :=
  bv64_ofInt_eq_iff_pp (b := 0) hv (by unfold profProdInI64Range; omega)
public theorem bv64_ofInt_slt_true_iff_pp {a b : Int}
    (ha : profProdInI64Range a) (hb : profProdInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, bv64_ofInt_toInt_pp ha, bv64_ofInt_toInt_pp hb]
public theorem bv64_ofInt_slt_false_iff_pp {a b : Int}
    (ha : profProdInI64Range a) (hb : profProdInI64Range b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  have h := bv64_ofInt_slt_true_iff_pp ha hb
  cases hcmp : (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h; exact ⟨fun hf => (by cases hf), fun _ => by omega⟩
public theorem bv64_ofInt_sle_true_iff_pp {a b : Int}
    (ha : profProdInI64Range a) (hb : profProdInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = true ↔ a ≤ b := by
  rw [BitVec.sle_iff_toInt_le, bv64_ofInt_toInt_pp ha, bv64_ofInt_toInt_pp hb]
public theorem bv64_ofInt_sle_false_iff_pp {a b : Int}
    (ha : profProdInI64Range a) (hb : profProdInI64Range b) :
    (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b) = false ↔ b < a := by
  have h := bv64_ofInt_sle_true_iff_pp ha hb
  cases hcmp : (BitVec.ofInt 64 a).sle (BitVec.ofInt 64 b)
  · simp only [hcmp, Bool.false_eq_true, false_iff] at h; exact ⟨fun _ => by omega, fun _ => rfl⟩
  · simp only [hcmp, true_iff] at h; exact ⟨fun hf => (by cases hf), fun _ => by omega⟩
public theorem bv64_neg_ofInt_pp (a : Int) : -(BitVec.ofInt 64 a) = BitVec.ofInt 64 (-a) := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_neg, BitVec.toInt_ofInt, BitVec.toInt_ofInt]
  simp only [Int.bmod_def]; omega
public theorem bv64_ofInt_mul_pp (a b : Int) : BitVec.ofInt 64 a * BitVec.ofInt 64 b =
    BitVec.ofInt 64 (a * b) := (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm
public theorem bv64_ofInt_add_pp (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_add, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    BitVec.toInt_ofInt]; simp only [Int.bmod_def]; omega
public theorem bv64_ofInt_sub_pp (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  apply BitVec.eq_of_toInt_eq; rw [BitVec.toInt_sub, BitVec.toInt_ofInt, BitVec.toInt_ofInt,
    BitVec.toInt_ofInt]; simp only [Int.bmod_def]; omega
private theorem bv64_zero_sub_ofInt_pp (a : Int) :
    0#64 - BitVec.ofInt 64 a = BitVec.ofInt 64 (-a) := by
  change BitVec.ofInt 64 0 - BitVec.ofInt 64 a = _; rw [bv64_ofInt_sub_pp]; simp
private theorem bv64_shift_le_iff_pp {v : Int} (hv : profProdInI64Range v)
    {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ (-(B : Int) ≤ v ∧ v ≤ (B : Int)) := by
  have h := bv64_ofInt_toNat_int_pp hv; unfold profProdInI64Range at hv; split at h
  · have hnat : (BitVec.ofInt 64 v).toNat = v.toNat := by omega
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · have hsum : (BitVec.ofInt 64 v).toNat + B = if (-(B : Int) ≤ v) then (v + (B : Int)).toNat +
        2 ^ 64 else (v + (B : Int) + 2 ^ 64).toNat := by split <;> omega
    rw [hsum]; split
    · rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_of_lt (by omega)]; omega
public theorem bv64_coord_ok_pp {v : Int} (hv : profProdInI64Range v)
    (h : ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64 ≤
      BitVec.toNat (524288 : BitVec 64)) : profCoordOk v :=
  (bv64_shift_le_iff_pp hv (B := 262144) (by omega)).mp h
public theorem bv64_coord_fail_pp {v : Int} (hv : profProdInI64Range v)
    (h : BitVec.toNat (524288 : BitVec 64) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (262144 : BitVec 64)) % 2 ^ 64) :
    ¬ profCoordOk v := fun hb => by
  have hle := (bv64_shift_le_iff_pp hv (B := 262144) (by omega)).mpr hb
  change 524288 < ((BitVec.ofInt 64 v).toNat + 262144) % 2 ^ 64 at h; omega
public theorem bv64_or_eq_zero_iff_pp (x y : BitVec 64) :
    (x ||| y) = 0#64 ↔ x = 0#64 ∧ y = 0#64 :=
  ⟨fun h => ⟨BitVec.eq_of_getElem_eq fun k hk => by
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.1,
    BitVec.eq_of_getElem_eq fun k hk => by
      have h1 := congrArg (fun b : BitVec 64 => b[k]'hk) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at h1 ⊢; exact h1.2⟩,
   fun ⟨hx, hy⟩ => by rw [hx, hy]; rfl⟩
private theorem bv64_sub_eq_zero_iff_pp {a b : Int}
    (ha : profProdInI64Range a) (hb : profProdInI64Range b) :
    BitVec.ofInt 64 b - BitVec.ofInt 64 a = 0#64 ↔ a = b :=
  ⟨fun h => ((bv64_ofInt_eq_iff_pp hb ha).mp (by
      have h1 := congrArg (· + BitVec.ofInt 64 a) h
      rwa [BitVec.sub_add_cancel, BitVec.zero_add] at h1)).symm,
   fun h => by subst h; simp⟩
public theorem fail6_iff_pp {P : Prop} (hNot : ¬ P) :
    (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩
public theorem array64_four_eq_pp (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!
public theorem array64_eight_eq_pp (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆
       cell64 (p + 24#64) w3 ⋆ cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆
       cell64 (p + 48#64) w6 ⋆ cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!
public theorem sep_eq_to_pred_pp {P R : Mem 64 → Prop} {mR m : Mem 64}
    (hRm : R mR) (hm : (P ⋆ Eq mR) m) : (P ⋆ R) m := by
  obtain ⟨m1, m2, hu, hdj, hP, hEq⟩ := sep_iff.mp hm
  rw [← hEq] at hu hdj; exact sep_iff.mpr ⟨m1, mR, hu, hdj, hP, hRm⟩
public theorem loadVal_sep_right_pp {P : Mem 64 → Prop} {mR m : Mem 64} {a v : BitVec 64}
    (hm : (P ⋆ Eq mR) m) (hL : loadVal mR i64 a = some v) :
    loadVal m i64 a = some v := by
  have hEq : (Eq mR ⋆ P) m := by fperm hm
  exact loadVal_frame hEq hL
public theorem segRoArr_at_bv_pp {p : BitVec 64} {segs : List ProfSegModel} {m : Mem 64}
    (hArr : ProfSegRoArrayAt p segs m) (k : BitVec 64) (hk : k.toNat < segs.length) :
    ProfSegRoAt (p + k * (64 : BitVec 64)) (segs[k.toNat]'hk) m := by
  rw [bv64_mul64_pp]; exact hArr.2 k.toNat hk
public theorem loopRoArr_at_bv_pp {p : BitVec 64} {loops : List ProfLoopModel} {m : Mem 64}
    (hArr : ProfLoopRoArrayAt p loops m) (k : BitVec 64) (hk : k.toNat < loops.length) :
    ProfLoopRoAt (p + k * (32 : BitVec 64)) (loops[k.toNat]'hk) m := by
  rw [bv64_mul32_pp]; exact hArr.2 k.toNat hk
private theorem heRoArr_at_bv_pp {p : BitVec 64} {hes : List ProfHeModel} {m : Mem 64}
    (hArr : ProfHeRoArrayAt p hes m) (k : BitVec 64) (hk : k.toNat < hes.length) :
    ProfHeRoAt (p + k * (64 : BitVec 64)) (hes[k.toNat]'hk) m := by
  rw [bv64_mul64_pp]; exact hArr.2 k.toNat hk
public abbrev Store4Ok (m : Mem 64) (p w0 w1 w2 w3 : BitVec 64)
    (Post : Mem 64 → Prop) : Prop :=
  let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
  let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
  storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
  storeOk m3 i64 (p + 24#64) ∧ Post m4
public abbrev HeStore8Ok (m : Mem 64) (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (Post : Mem 64 → Prop) : Prop :=
  let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
  let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
  let m5 := storeMem m4 i64 (p + 32#64) w4; let m6 := storeMem m5 i64 (p + 40#64) w5
  let m7 := storeMem m6 i64 (p + 48#64) w6; let m8 := storeMem m7 i64 (p + 56#64) w7
  storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
  storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
  storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧ Post m8
public theorem store_array64_4_pp {p : BitVec 64} (w0 w1 w2 w3 : BitVec 64)
    {ws : List (BitVec 64)} (hlen : ws.length = 4) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p ws ⋆ R) m) : Store4Ok m p w0 w1 w2 w3 (array64 p [w0, w1, w2, w3] ⋆ R) := by
  match ws, hlen, hm with
  | [a0, a1, a2, a3], _, hm =>
    rw [array64_four_eq_pp] at hm ⊢
    obtain ⟨ok0, m1⟩ := store_cell64 w0 (fperm% hm : (cell64 p a0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 w1 (fperm% m1 : (cell64 (p + 8#64) a1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 w2 (fperm% m2 : (cell64 (p + 16#64) a2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 w3 (fperm% m3 : (cell64 (p + 24#64) a3 ⋆ _) _)
    exact ⟨ok0, ok1, ok2, ok3, fperm% m4⟩
public theorem store_array64_8_pp {p : BitVec 64} (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    {ws : List (BitVec 64)} (hlen : ws.length = 8) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p ws ⋆ R) m) :
    let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4; let m6 := storeMem m5 i64 (p + 40#64) w5
    let m7 := storeMem m6 i64 (p + 48#64) w6; let m8 := storeMem m7 i64 (p + 56#64) w7
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (∃ P7 : Mem 64 → Prop, (P7 ⋆ R) m7) ∧
    (array64 p [w0, w1, w2, w3, w4, w5, w6, w7] ⋆ R) m8 := by
  match ws, hlen, hm with
  | [a0, a1, a2, a3, a4, a5, a6, a7], _, hm =>
    rw [array64_eight_eq_pp] at hm ⊢
    obtain ⟨ok0, m1⟩ := store_cell64 w0 (fperm% hm : (cell64 p a0 ⋆ _) m)
    obtain ⟨ok1, m2⟩ := store_cell64 w1 (fperm% m1 : (cell64 (p + 8#64) a1 ⋆ _) _)
    obtain ⟨ok2, m3⟩ := store_cell64 w2 (fperm% m2 : (cell64 (p + 16#64) a2 ⋆ _) _)
    obtain ⟨ok3, m4⟩ := store_cell64 w3 (fperm% m3 : (cell64 (p + 24#64) a3 ⋆ _) _)
    obtain ⟨ok4, m5⟩ := store_cell64 w4 (fperm% m4 : (cell64 (p + 32#64) a4 ⋆ _) _)
    obtain ⟨ok5, m6⟩ := store_cell64 w5 (fperm% m5 : (cell64 (p + 40#64) a5 ⋆ _) _)
    obtain ⟨ok6, m7⟩ := store_cell64 w6 (fperm% m6 : (cell64 (p + 48#64) a6 ⋆ _) _)
    obtain ⟨ok7, m8⟩ := store_cell64 w7 (fperm% m7 : (cell64 (p + 56#64) a7 ⋆ _) _)
    exact ⟨ok0, ok1, ok2, ok3, ok4, ok5, ok6, ok7, ⟨_, (fperm% m7 : (_ ⋆ R) _)⟩, fperm% m8⟩
public theorem vert3_store_raw {p : BitVec 64} (w0 w1 w2 w3 : BitVec 64) (v : ProfVert3Model)
    (hIn : profProdInI64Range v.x ∧ profProdInI64Range v.y ∧
      profProdInI64Range v.z ∧ profProdInI64Range v.w)
    (hw : [w0, w1, w2, w3] = [BitVec.ofInt 64 v.x, BitVec.ofInt 64 v.y,
      BitVec.ofInt 64 v.z, BitVec.ofInt 64 v.w])
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProfVert3Slot p ⋆ R) m) :
    Store4Ok m p w0 w1 w2 w3 (ProfVert3At p v ⋆ R) := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨o0, o1, o2, o3, h4⟩ := store_array64_4_pp w0 w1 w2 w3 hlen
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  rw [hw] at h4; obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp h4
  exact ⟨o0, o1, o2, o3, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2,
    hA'⟩, hB'⟩⟩
public theorem surf_store_raw {p : BitVec 64} (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (sf : ProfSurfModel)
    (hIn : sf.kind < 2 ^ 64 ∧ profProdInI64Range sf.p0 ∧ profProdInI64Range sf.p1 ∧
      profProdInI64Range sf.p2 ∧ profProdInI64Range sf.p3 ∧ profProdInI64Range sf.orient ∧
      sf.tag0 < 2 ^ 64 ∧ sf.tag1 < 2 ^ 64)
    (hw : [w0, w1, w2, w3, w4, w5, w6, w7] = [BitVec.ofNat 64 sf.kind, BitVec.ofInt 64 sf.p0,
      BitVec.ofInt 64 sf.p1, BitVec.ofInt 64 sf.p2, BitVec.ofInt 64 sf.p3,
      BitVec.ofInt 64 sf.orient, BitVec.ofNat 64 sf.tag0, BitVec.ofNat 64 sf.tag1])
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProfSurfSlot p ⋆ R) m) :
    let m1 := storeMem m i64 p w0; let m2 := storeMem m1 i64 (p + 8#64) w1
    let m3 := storeMem m2 i64 (p + 16#64) w2; let m4 := storeMem m3 i64 (p + 24#64) w3
    let m5 := storeMem m4 i64 (p + 32#64) w4; let m6 := storeMem m5 i64 (p + 40#64) w5
    let m7 := storeMem m6 i64 (p + 48#64) w6; let m8 := storeMem m7 i64 (p + 56#64) w7
    storeOk m i64 p ∧ storeOk m1 i64 (p + 8#64) ∧ storeOk m2 i64 (p + 16#64) ∧
    storeOk m3 i64 (p + 24#64) ∧ storeOk m4 i64 (p + 32#64) ∧ storeOk m5 i64 (p + 40#64) ∧
    storeOk m6 i64 (p + 48#64) ∧ storeOk m7 i64 (p + 56#64) ∧
    (∃ P7 : Mem 64 → Prop, (P7 ⋆ R) m7) ∧ (ProfSurfAt p sf ⋆ R) m8 := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, hP7, h8⟩ :=
    store_array64_8_pp w0 w1 w2 w3 w4 w5 w6 w7 hlen (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  rw [hw] at h8; obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp h8
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, hP7, sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
     hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2, hA'⟩, hB'⟩⟩
public theorem face_store_raw {p : BitVec 64} (w0 w1 w2 w3 : BitVec 64) (f : ProfFaceModel)
    (hIn : f.surfId < 2 ^ 64 ∧ f.firstHe < 2 ^ 64 ∧ f.nLoops < 2 ^ 64 ∧ f.originTag < 2 ^ 64)
    (hw : [w0, w1, w2, w3] = [BitVec.ofNat 64 f.surfId, BitVec.ofNat 64 f.firstHe,
      BitVec.ofNat 64 f.nLoops, BitVec.ofNat 64 f.originTag])
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProfFaceSlot p ⋆ R) m) :
    Store4Ok m p w0 w1 w2 w3 (ProfFaceAt p f ⋆ R) := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨o0, o1, o2, o3, h4⟩ := store_array64_4_pp w0 w1 w2 w3 hlen
    (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  rw [hw] at h4; obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp h4
  exact ⟨o0, o1, o2, o3, sep_iff.mpr ⟨mA, mB, hu', hdj', ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2,
    hA'⟩, hB'⟩⟩
public theorem he_store_raw {p : BitVec 64} (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) (h : ProfHeModel)
    (hIn : h.v0 < 2 ^ 64 ∧ h.v1 < 2 ^ 64 ∧ h.twin < 2 ^ 64 ∧ h.next < 2 ^ 64 ∧
      h.prev < 2 ^ 64 ∧ h.face < 2 ^ 64 ∧ h.loop < 2 ^ 64 ∧ h.flags < 2 ^ 64)
    (hw : [w0, w1, w2, w3, w4, w5, w6, w7] = [BitVec.ofNat 64 h.v0, BitVec.ofNat 64 h.v1,
      BitVec.ofNat 64 h.twin, BitVec.ofNat 64 h.next, BitVec.ofNat 64 h.prev,
      BitVec.ofNat 64 h.face, BitVec.ofNat 64 h.loop, BitVec.ofNat 64 h.flags])
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProfHeSlot p ⋆ R) m) :
    HeStore8Ok m p w0 w1 w2 w3 w4 w5 w6 w7 (ProfHeAt p h ⋆ R) := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, _, h8⟩ :=
    store_array64_8_pp w0 w1 w2 w3 w4 w5 w6 w7 hlen (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  rw [hw] at h8; obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp h8
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
     hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2, hA'⟩, hB'⟩⟩
public theorem counts_store_raw {p : BitVec 64} (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
    (c : ProfCountsModel)
    (hIn : c.nVerts < 2 ^ 64 ∧ c.nSurfs < 2 ^ 64 ∧ c.nFaces < 2 ^ 64 ∧ c.nHes < 2 ^ 64 ∧
      c.nRings < 2 ^ 64 ∧ profProdInI64Range c.euler ∧ c.nEdges < 2 ^ 64 ∧ c.pad < 2 ^ 64)
    (hw : [w0, w1, w2, w3, w4, w5, w6, w7] = [BitVec.ofNat 64 c.nVerts, BitVec.ofNat 64 c.nSurfs,
      BitVec.ofNat 64 c.nFaces, BitVec.ofNat 64 c.nHes, BitVec.ofNat 64 c.nRings,
      BitVec.ofInt 64 c.euler, BitVec.ofNat 64 c.nEdges, BitVec.ofNat 64 c.pad])
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (ProfCountsSlot p ⋆ R) m) :
    HeStore8Ok m p w0 w1 w2 w3 w4 w5 w6 w7 (ProfCountsAt p c ⋆ R) := by
  obtain ⟨ma, mb, hu, hdj, ⟨_, hlen, harr⟩, hmb⟩ := sep_iff.mp hm
  obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, _, h8⟩ :=
    store_array64_8_pp w0 w1 w2 w3 w4 w5 w6 w7 hlen (sep_iff.mpr ⟨ma, mb, hu, hdj, harr, hmb⟩)
  rw [hw] at h8; obtain ⟨mA, mB, hu', hdj', hA', hB'⟩ := sep_iff.mp h8
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, sep_iff.mpr ⟨mA, mB, hu', hdj',
    ⟨hIn.1, hIn.2.1, hIn.2.2.1, hIn.2.2.2.1, hIn.2.2.2.2.1, hIn.2.2.2.2.2.1,
     hIn.2.2.2.2.2.2.1, hIn.2.2.2.2.2.2.2, hA'⟩, hB'⟩⟩
private theorem array_step_shift_pp (p : BitVec 64) (s n : Nat) :
    p + BitVec.ofNat 64 s + BitVec.ofNat 64 (s * n) = p + BitVec.ofNat 64 (s * (n + 1)) := by
  rw [BitVec.add_assoc]; congr 1; rw [bv64_add_eq_ofNat_pp, Nat.mul_succ, Nat.add_comm]
private theorem arr_append_gen {α : Type} (F : BitVec 64 → α → Mem 64 → Prop) (s : Nat)
    (G : BitVec 64 → List α → Mem 64 → Prop) (h0 : ∀ p, G p [] = emp)
    (h1 : ∀ p x xs, G p (x :: xs) = (F p x ⋆ G (p + BitVec.ofNat 64 s) xs))
    {p : BitVec 64} (xs ys : List α) :
    G p (xs ++ ys) = (G p xs ⋆ G (p + BitVec.ofNat 64 (s * xs.length)) ys) := by
  induction xs generalizing p with
  | nil => funext m; simp only [List.nil_append, h0, List.length_nil, Nat.mul_zero,
      BitVec.add_zero, emp_sep]
  | cons x xs ih =>
    funext m; simp only [List.cons_append, h1, List.length_cons]
    rw [ih (p := p + BitVec.ofNat 64 s), array_step_shift_pp]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
private theorem slots_split_gen (F : BitVec 64 → Mem 64 → Prop) (s : Nat)
    (G : BitVec 64 → Nat → Mem 64 → Prop) (h0 : ∀ p, G p 0 = emp)
    (h1 : ∀ p n, G p (n + 1) = (F p ⋆ G (p + BitVec.ofNat 64 s) n))
    {p : BitVec 64} (a b : Nat) :
    G p (a + b) = (G p a ⋆ G (p + BitVec.ofNat 64 (s * a)) b) := by
  induction a generalizing p with
  | zero => funext m; simp only [Nat.zero_add, h0, Nat.mul_zero, BitVec.add_zero, emp_sep]
  | succ a ih =>
    funext m; rw [Nat.succ_add]; simp only [h1]
    rw [ih (p := p + BitVec.ofNat 64 s), array_step_shift_pp]
    exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩
public theorem profVert3ArrayAt_append {p : BitVec 64} (xs ys : List ProfVert3Model) :
    ProfVert3ArrayAt p (xs ++ ys) =
      (ProfVert3ArrayAt p xs ⋆ ProfVert3ArrayAt (p + BitVec.ofNat 64 (32 * xs.length)) ys) :=
  arr_append_gen ProfVert3At 32 ProfVert3ArrayAt (fun _ => rfl) (fun _ _ _ => rfl) xs ys
public theorem profVert3Slots_split {p : BitVec 64} (a b : Nat) :
    ProfVert3Slots p (a + b) =
      (ProfVert3Slots p a ⋆ ProfVert3Slots (p + BitVec.ofNat 64 (32 * a)) b) :=
  slots_split_gen ProfVert3Slot 32 ProfVert3Slots (fun _ => rfl) (fun _ _ => rfl) a b
public theorem profSurfArrayAt_append {p : BitVec 64} (xs ys : List ProfSurfModel) :
    ProfSurfArrayAt p (xs ++ ys) =
      (ProfSurfArrayAt p xs ⋆ ProfSurfArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) :=
  arr_append_gen ProfSurfAt 64 ProfSurfArrayAt (fun _ => rfl) (fun _ _ _ => rfl) xs ys
public theorem profSurfSlots_split {p : BitVec 64} (a b : Nat) :
    ProfSurfSlots p (a + b) =
      (ProfSurfSlots p a ⋆ ProfSurfSlots (p + BitVec.ofNat 64 (64 * a)) b) :=
  slots_split_gen ProfSurfSlot 64 ProfSurfSlots (fun _ => rfl) (fun _ _ => rfl) a b
public theorem profFaceArrayAt_append {p : BitVec 64} (xs ys : List ProfFaceModel) :
    ProfFaceArrayAt p (xs ++ ys) =
      (ProfFaceArrayAt p xs ⋆ ProfFaceArrayAt (p + BitVec.ofNat 64 (32 * xs.length)) ys) :=
  arr_append_gen ProfFaceAt 32 ProfFaceArrayAt (fun _ => rfl) (fun _ _ _ => rfl) xs ys
public theorem profFaceSlots_split {p : BitVec 64} (a b : Nat) :
    ProfFaceSlots p (a + b) =
      (ProfFaceSlots p a ⋆ ProfFaceSlots (p + BitVec.ofNat 64 (32 * a)) b) :=
  slots_split_gen ProfFaceSlot 32 ProfFaceSlots (fun _ => rfl) (fun _ _ => rfl) a b
public theorem profHeArrayAt_append {p : BitVec 64} (xs ys : List ProfHeModel) :
    ProfHeArrayAt p (xs ++ ys) =
      (ProfHeArrayAt p xs ⋆ ProfHeArrayAt (p + BitVec.ofNat 64 (64 * xs.length)) ys) :=
  arr_append_gen ProfHeAt 64 ProfHeArrayAt (fun _ => rfl) (fun _ _ _ => rfl) xs ys
public theorem profHeSlots_split {p : BitVec 64} (a b : Nat) :
    ProfHeSlots p (a + b) =
      (ProfHeSlots p a ⋆ ProfHeSlots (p + BitVec.ofNat 64 (64 * a)) b) :=
  slots_split_gen ProfHeSlot 64 ProfHeSlots (fun _ => rfl) (fun _ _ => rfl) a b
/-! ## 2. `brep_prof_check_seg_2d_wp` (`1`) -/
public theorem brep_prof_check_seg_2d_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckSeg2DSpec xs m Q X →
      Func.wp Γ brep_prof_check_seg_2d.body xs m Q X := by
  dsimp [brep_prof_check_seg_2d]
  rintro ⟨segPtr, isRevBv, ⟨⟩⟩ m Q X ⟨s, hS, hQ⟩
  rcases hS with ⟨hk64, hx0r, hy0r, hx1r, hy1r, hcxr, hcyr, _, lk, lx0, ly0, lx1, ly1, lcx, lcy, _⟩
  have hkN := bv64_ofNat_toNat_pp hk64
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  unfold Func.wp brep_prof_check_seg_2d_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_pp fun h => by omega
    ftactic =>
      have hRevLe : isRevBv.toNat ≤ 1 := by omega
      sym =>
        ftactic => apply wp_load64_pp lk
        fsteps_nogrp; ftactic => apply wp_load64_pp lx0
        fsteps_nogrp; ftactic => apply wp_load64_pp ly0
        fsteps_nogrp; ftactic => apply wp_load64_pp lx1
        fsteps_nogrp; ftactic => apply wp_load64_pp ly1
        fsteps_nogrp; ftactic => apply wp_load64_pp lcx
        fsteps_nogrp; ftactic => apply wp_load64_pp lcy
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => bv64_coord_fail_pp hx0r (by assumption) h.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => bv64_coord_fail_pp hy0r (by assumption) h.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => bv64_coord_fail_pp hx1r (by assumption) h.2.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_pp fun h => bv64_coord_fail_pp hy1r (by assumption) h.2.2.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_pp fun h => bv64_coord_fail_pp hcxr (by assumption) h.2.2.2.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic =>
            exact fail6_iff_pp fun h => bv64_coord_fail_pp hcyr (by assumption) h.2.2.2.2.2.2.2.1
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have ⟨hxS, hyS⟩ := (bv64_or_eq_zero_iff_pp (BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.x0)
              (BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.y0)).mp (by assumption)
            have hxEq := (bv64_sub_eq_zero_iff_pp hx0r hx1r).mp hxS
            have hyEq := (bv64_sub_eq_zero_iff_pp hy0r hy1r).mp hyS
            exact fail6_iff_pp fun h => by
              rcases h.2.2.2.2.2.2.2.2.1 with hne | hne <;> exact hne ‹_›
        ftactic =>
          have hkLe : s.kind ≤ 2 := by omega
          have hx0b := bv64_coord_ok_pp hx0r (by omega)
          have hy0b := bv64_coord_ok_pp hy0r (by omega)
          have hx1b := bv64_coord_ok_pp hx1r (by omega)
          have hy1b := bv64_coord_ok_pp hy1r (by omega)
          have hcxb := bv64_coord_ok_pp hcxr (by omega)
          have hcyb := bv64_coord_ok_pp hcyr (by omega)
          have hDiff : s.x0 ≠ s.x1 ∨ s.y0 ≠ s.y1 := by
            by_cases hx : s.x0 = s.x1
            · right; intro hy
              exact (by assumption : (BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.x0 |||
                BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.y0) ≠ 0#64)
                ((bv64_or_eq_zero_iff_pp _ _).mpr
                  ⟨(bv64_sub_eq_zero_iff_pp hx0r hx1r).mpr hx,
                   (bv64_sub_eq_zero_iff_pp hy0r hy1r).mpr hy⟩)
            · exact Or.inl hx
          have hRev1 : isRevBv = 1#64 → isRevBv.toNat = 1 := congrArg BitVec.toNat
          have hKNe0 : BitVec.ofNat 64 s.kind ≠ 0#64 → s.kind ≠ 0 :=
            fun hne h => hne (by simp [h])
          apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ (isRevBv.toNat = 1 →
            0 ≤ s.x0 ∧ 0 ≤ s.x1 ∧ (s.kind ≠ 0 → 0 ≤ s.cx ∧ (0 < s.x0 ∨ 0 < s.x1))))
          rotate_left
          · intro J hJ; sym =>
              fsteps
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hr1 := hRev1 (by assumption)
                  have hlt := (bv64_ofInt_slt_true_iff_pp hx0r h0r).mp (by assumption)
                  exact fail6_iff_pp fun h => by have := (h.2.2.2.2.2.2.2.2.2.1 hr1).1; omega
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hr1 := hRev1 (by assumption)
                  have hlt := (bv64_ofInt_slt_true_iff_pp hx1r h0r).mp (by assumption)
                  exact fail6_iff_pp fun h => by have := (h.2.2.2.2.2.2.2.2.2.1 hr1).2.1; omega
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hr1 := hRev1 (by assumption); have hkNe := hKNe0 (by assumption)
                  have hlt := (bv64_ofInt_slt_true_iff_pp hcxr h0r).mp (by assumption)
                  exact fail6_iff_pp fun h => by
                    have := ((h.2.2.2.2.2.2.2.2.2.1 hr1).2.2 hkNe).1; omega
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hr1 := hRev1 (by assumption); have hkNe := hKNe0 (by assumption)
                  have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp
                    (BitVec.ofInt 64 s.x0) (BitVec.ofInt 64 s.x1)).mp (by assumption)
                  have hx0z := (bv64_ofInt_eq_zero_iff_pp hx0r).mp h0b
                  have hx1z := (bv64_ofInt_eq_zero_iff_pp hx1r).mp h1b
                  exact fail6_iff_pp fun h => by
                    have := ((h.2.2.2.2.2.2.2.2.2.1 hr1).2.2 hkNe).2; omega
              · ftactic =>
                  have hx0nn := (bv64_ofInt_slt_false_iff_pp hx0r h0r).mp (by assumption)
                  have hx1nn := (bv64_ofInt_slt_false_iff_pp hx1r h0r).mp (by assumption)
                  have hcxnn := (bv64_ofInt_slt_false_iff_pp hcxr h0r).mp (by assumption)
                  have hpos : 0 < s.x0 ∨ 0 < s.x1 := by
                    by_cases h0 : s.x0 = 0
                    · right; have h1 : s.x1 ≠ 0 := fun h1 =>
                        (by assumption : (BitVec.ofInt 64 s.x0 ||| BitVec.ofInt 64 s.x1) ≠ 0#64)
                          ((bv64_or_eq_zero_iff_pp _ _).mpr
                            ⟨(bv64_ofInt_eq_zero_iff_pp hx0r).mpr h0,
                             (bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1⟩)
                      omega
                    · left; omega
                  exact ⟨rfl, fun _ => ⟨hx0nn, hx1nn, fun _ => ⟨hcxnn, hpos⟩⟩⟩
              · ftactic =>
                  have hx0nn := (bv64_ofInt_slt_false_iff_pp hx0r h0r).mp (by assumption)
                  have hx1nn := (bv64_ofInt_slt_false_iff_pp hx1r h0r).mp (by assumption)
                  have hk0 : s.kind = 0 := bv64_eq_nat_pp hk64 (by decide) (by assumption)
                  exact ⟨rfl, fun _ => ⟨hx0nn, hx1nn, fun hn => absurd hk0 hn⟩⟩
              · ftactic =>
                  have hne1 : isRevBv.toNat ≠ 1 := fun h =>
                    (by assumption : isRevBv ≠ 1#64) (BitVec.eq_of_toNat_eq h)
                  exact ⟨rfl, fun h1 => absurd h1 hne1⟩
          rintro _J ⟨⟩ m1 ⟨rfl, hRevOk⟩
          apply wp_join_group (ts := []) (P := fun () m2 => m = m2 ∧
            (s.kind ≠ 0 → 0 < profSqDist2D s.x0 s.y0 s.cx s.cy ∧
              profSqDist2D s.x0 s.y0 s.cx s.cy = profSqDist2D s.x1 s.y1 s.cx s.cy))
          rotate_left
          · intro J2 hJ2
            have hr0b := profSqDist2D_bounds hx0b hy0b hcxb hcyb
            have hr1b := profSqDist2D_bounds hx1b hy1b hcxb hcyb
            have hr0R : profProdInI64Range (profSqDist2D s.x0 s.y0 s.cx s.cy) := by
              unfold profProdInI64Range profCoordBound at *; omega
            have hr1R : profProdInI64Range (profSqDist2D s.x1 s.y1 s.cx s.cy) := by
              unfold profProdInI64Range profCoordBound at *; omega
            have hR0Eq : (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) *
                (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) +
                (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) *
                (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) =
                BitVec.ofInt 64 (profSqDist2D s.x0 s.y0 s.cx s.cy) := by
              rw [bv64_ofInt_sub_pp, bv64_ofInt_sub_pp, bv64_ofInt_mul_pp, bv64_ofInt_mul_pp,
                bv64_ofInt_add_pp]; rfl
            have hR1Eq : (BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.cx) *
                (BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.cx) +
                (BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.cy) *
                (BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.cy) =
                BitVec.ofInt 64 (profSqDist2D s.x1 s.y1 s.cx s.cy) := by
              rw [bv64_ofInt_sub_pp, bv64_ofInt_sub_pp, bv64_ofInt_mul_pp, bv64_ofInt_mul_pp,
                bv64_ofInt_add_pp]; rfl
            sym =>
              fsteps
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hkNe0 := hKNe0 (by assumption)
                  have hle := (bv64_ofInt_sle_true_iff_pp hr0R h0r).mp
                    (by rw [← hR0Eq]; assumption)
                  exact fail6_iff_pp fun h => by have := (h.2.2.2.2.2.2.2.2.2.2 hkNe0).1; omega
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hkNe0 := hKNe0 (by assumption)
                  have hne : profSqDist2D s.x0 s.y0 s.cx s.cy ≠
                      profSqDist2D s.x1 s.y1 s.cx s.cy := fun heq => by
                    have h : BitVec.ofInt 64 (profSqDist2D s.x0 s.y0 s.cx s.cy) ≠
                        BitVec.ofInt 64 (profSqDist2D s.x1 s.y1 s.cx s.cy) := by
                      rw [← hR0Eq, ← hR1Eq]; assumption
                    exact h (congrArg _ heq)
                  exact fail6_iff_pp fun h => hne (h.2.2.2.2.2.2.2.2.2.2 hkNe0).2
              · ftactic =>
                  have hpos := (bv64_ofInt_sle_false_iff_pp hr0R h0r).mp
                    (by rw [← hR0Eq]; assumption)
                  have heq := (bv64_ofInt_eq_iff_pp hr0R hr1R).mp
                    (by rw [← hR0Eq, ← hR1Eq]; assumption)
                  exact ⟨rfl, fun _ => ⟨hpos, heq⟩⟩
              · ftactic =>
                  have hk0 : s.kind = 0 := bv64_eq_nat_pp hk64 (by decide) (by assumption)
                  exact ⟨rfl, fun hn => absurd hk0 hn⟩
          rintro _J2 ⟨⟩ m2 ⟨rfl, hArcOk⟩
          sym =>
            fsteps_nogrp
            · ftactic => exact Or.inl rfl
            · ftactic => exact ⟨fun _ => ⟨hRevLe, hkLe, hx0b, hy0b, hx1b, hy1b, hcxb, hcyb,
                hDiff, hRevOk, hArcOk⟩, fun _ => rfl⟩
#assert_std3 brep_prof_check_seg_2d_wp
/-! ## 3. `check_revolve_params_wp` (`6`), `station_xy_wp` (`7`), `classify_seg_wp` (`8`) -/
public theorem brep_prof_check_revolve_params_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckRevolveParamsSpec xs m Q X →
      Func.wp Γ brep_prof_check_revolve_params.body xs m Q X := by
  dsimp [brep_prof_check_revolve_params]
  rintro ⟨revPtr, ⟨⟩⟩ m Q X ⟨rev, hR, hQ⟩
  rcases hR with ⟨hf64, hq64, htnr, htdr, _, _, _, _, lf, lq, ltn, ltd, _, _, _, _⟩
  have hfN := bv64_ofNat_toNat_pp hf64; have hqN := bv64_ofNat_toNat_pp hq64
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h3N : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  have h1r : profProdInI64Range 1 := by unfold profProdInI64Range; omega
  have hDr : profProdInI64Range 16384 := by unfold profProdInI64Range; omega
  unfold Func.wp brep_prof_check_revolve_params_body
  sym =>
    ftactic => apply wp_load64_pp lf
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_pp fun h => by have := h.1; omega
    ftactic =>
      have hfLe : rev.full360 ≤ 1 := by omega
      apply wp_join_group (ts := []) (P := fun () m1 => m1 = m ∧ ProfRevolveParamsWf rev)
      · rintro _J ⟨⟩ m1 ⟨rfl, hWf⟩
        sym =>
          fsteps_nogrp
          · ftactic => exact Or.inl rfl
          · ftactic => exact ⟨fun _ => hWf, fun _ => rfl⟩
      · intro J hJ; sym =>
          fsteps
          · ftactic =>
              have hf0 : rev.full360 = 0 := bv64_eq_nat_pp hf64 (by decide) (by assumption)
              sym =>
                ftactic => apply wp_load64_pp lq
                fsteps_nogrp; ftactic => apply wp_load64_pp ltn
                fsteps_nogrp; ftactic => apply wp_load64_pp ltd
                fsteps
                · ftactic => exact Or.inr rfl
                · ftactic => exact fail6_iff_pp fun h => by have := (h.2 hf0).1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hlt := (bv64_ofInt_slt_true_iff_pp htdr h1r).mp (by assumption)
                    exact fail6_iff_pp fun h => by have := (h.2 hf0).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hgt := (bv64_ofInt_slt_true_iff_pp hDr htdr).mp (by assumption)
                    exact fail6_iff_pp fun h => by
                      have := (h.2 hf0).2.2.1; unfold profCayleyDenBound at this; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hlt := (bv64_ofInt_slt_true_iff_pp htnr h0r).mp (by assumption)
                    exact fail6_iff_pp fun h => by have := (h.2 hf0).2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have hge := (bv64_ofInt_sle_true_iff_pp htdr htnr).mp (by assumption)
                    exact fail6_iff_pp fun h => by have := (h.2 hf0).2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    have ⟨hqb, htb⟩ := (bv64_or_eq_zero_iff_pp
                      (BitVec.ofNat 64 rev.qQuads) (BitVec.ofInt 64 rev.tNum)).mp (by assumption)
                    have hq0 := bv64_eq_nat_pp hq64 (by decide) hqb
                    have htn0 := (bv64_ofInt_eq_zero_iff_pp htnr).mp htb
                    exact fail6_iff_pp fun h => by have := (h.2 hf0).2.2.2.2.2; omega
                · ftactic =>
                    have hqLe : rev.qQuads ≤ 3 := by omega
                    have htd1 := (bv64_ofInt_slt_false_iff_pp htdr h1r).mp (by assumption)
                    have htdB := (bv64_ofInt_slt_false_iff_pp hDr htdr).mp (by assumption)
                    have htn0 := (bv64_ofInt_slt_false_iff_pp htnr h0r).mp (by assumption)
                    have htnLt := (bv64_ofInt_sle_false_iff_pp htdr htnr).mp (by assumption)
                    have hpos : 0 < rev.qQuads ∨ 0 < rev.tNum := by
                      by_cases hq : rev.qQuads = 0
                      · right; have hne : rev.tNum ≠ 0 := fun ht0 =>
                          (by assumption :
                            (BitVec.ofNat 64 rev.qQuads ||| BitVec.ofInt 64 rev.tNum) ≠ 0#64)
                            ((bv64_or_eq_zero_iff_pp _ _).mpr
                              ⟨by simp [hq], (bv64_ofInt_eq_zero_iff_pp htnr).mpr ht0⟩)
                        omega
                      · left; omega
                    exact ⟨rfl, ⟨hfLe, fun _ => ⟨hqLe, htd1, htdB, htn0, htnLt, hpos⟩⟩⟩
          · ftactic =>
              have hne0 : rev.full360 ≠ 0 := fun h =>
                (by assumption : BitVec.ofNat 64 rev.full360 ≠ 0#64) (by simp [h])
              exact ⟨rfl, ⟨hfLe, fun h0 => absurd h0 hne0⟩⟩
#assert_std3 brep_prof_check_revolve_params_wp
public theorem brep_prof_revolve_station_xy_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveStationXySpec xs m Q X →
      Func.wp Γ brep_prof_revolve_station_xy.body xs m Q X := by
  dsimp [brep_prof_revolve_station_xy]
  rintro ⟨revPtr, kBv, rBv, zBv, outPtr, ⟨⟩⟩ m Q X
    ⟨rev, R, hRevWf, hkLt, hr0, hrB, hzOk, hMem, hRro, hQ⟩
  obtain ⟨mL, mR, hu, hdj, hSlot, hRm⟩ := sep_iff.mp hMem
  have hM : (ProfVert3Slot outPtr ⋆ Eq mR) m := sep_iff.mpr ⟨mL, mR, hu, hdj, hSlot, rfl⟩
  have hRo := hRro mR hRm
  rcases hRo with ⟨hf64, hq64, htnr, htdr, _, _, _, _, lfR, lqR, ltnR, ltdR, _, _, _, _⟩
  have lf := loadVal_sep_right_pp hM lfR; have lq := loadVal_sep_right_pp hM lqR
  have ltn := loadVal_sep_right_pp hM ltnR; have ltd := loadVal_sep_right_pp hM ltdR
  have hfN := bv64_ofNat_toNat_pp hf64; have hqN := bv64_ofNat_toNat_pp hq64
  have hrR := bv64_toInt_inRange_pp rBv; have hzR := bv64_toInt_inRange_pp zBv
  have hrEq : rBv = BitVec.ofInt 64 rBv.toInt := BitVec.ofInt_toInt.symm
  have hzEq : zBv = BitVec.ofInt 64 zBv.toInt := BitVec.ofInt_toInt.symm
  have hVBnd := profRevStationVert_bounds hRevWf hr0 hrB hzOk (k := kBv.toNat)
  dsimp only at hVBnd
  let stV := profRevStationVert rev kBv.toNat rBv.toInt zBv.toInt
  have hVIn : profProdInI64Range stV.x ∧ profProdInI64Range stV.y ∧
      profProdInI64Range stV.z ∧ profProdInI64Range stV.w := by
    dsimp only [stV]; unfold profProdInI64Range; omega
  unfold Func.wp brep_prof_revolve_station_xy_body
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hrz : rBv.toInt = 0 := by
          have h := (by assumption : rBv = 0#64); rw [hrEq] at h
          exact (bv64_ofInt_eq_zero_iff_pp hrR).mp h
        have hV : stV = ⟨0, 0, zBv.toInt, 1⟩ := by
          dsimp only [stV]; unfold profRevStationVert; simp [hrz]
        obtain ⟨o0, o1, o2, o3, hm4⟩ := vert3_store_raw 0#64 0#64 zBv 1#64 stV hVIn
          (by rw [hV, BitVec.ofInt_toInt]; rfl) hM
        fstep_store4 o0 o1 o2 o3 =>
          sym => fsteps_nogrp; ftactic => exact sep_eq_to_pred_pp hRm hm4
    ftactic =>
      have hrNe : rBv.toInt ≠ 0 := fun h =>
        (by assumption : rBv ≠ 0#64) (by rw [hrEq, h]; rfl)
      sym =>
        ftactic => apply wp_load64_pp lf
        fsteps_nogrp; ftactic => apply wp_load64_pp lq
        fsteps_nogrp
        ftactic =>
          apply wp_join_group (ts := [i64]) (P := fun (icBv, ()) m1 => m = m1 ∧
            (icBv = 1#64 ↔ (rev.full360 = 1 ∨ kBv.toNat ≤ rev.qQuads)))
          · rintro _J ⟨icBv, ⟨⟩⟩ m1 ⟨rfl, hIcIff⟩
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hCard := hIcIff.mp (by assumption)
                  apply wp_join_group (ts := [i64, i64])
                    (P := fun (vxBv, vyBv, ()) m2 => m = m2 ∧
                      vxBv = BitVec.ofInt 64 stV.x ∧ vyBv = BitVec.ofInt 64 stV.y)
                  · rintro _J2 ⟨vxBv, vyBv, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
                    have hZW : stV.z = zBv.toInt ∧ stV.w = 1 := by
                      dsimp only [stV]; unfold profRevStationVert
                      simp only [hrNe, hCard, ite_false, ite_true]
                      match kBv.toNat with | 0 | 1 | 2 | _ + 3 => exact ⟨rfl, rfl⟩
                    obtain ⟨o0, o1, o2, o3, hm4⟩ := vert3_store_raw
                      (BitVec.ofInt 64 stV.x) (BitVec.ofInt 64 stV.y) zBv 1#64 stV hVIn
                      (by rw [hZW.1, hZW.2, BitVec.ofInt_toInt]; rfl) hM
                    fstep_store4 o0 o1 o2 o3 =>
                      sym => fsteps_nogrp; ftactic => exact sep_eq_to_pred_pp hRm hm4
                  · intro J2 hJ2; sym =>
                      fsteps
                      · ftactic =>
                          have hk0 : kBv.toNat = 0 :=
                            congrArg BitVec.toNat (by assumption : kBv = 0#64)
                          have hV : stV = ⟨rBv.toInt, 0, zBv.toInt, 1⟩ := by
                            dsimp only [stV]; unfold profRevStationVert; simp [hrNe, hk0]
                          exact ⟨rfl, by rw [hV]; exact hrEq, by rw [hV]; rfl⟩
                      · ftactic =>
                          have hk1 : kBv.toNat = 1 :=
                            congrArg BitVec.toNat (by assumption : kBv = 1#64)
                          have hC1 : rev.full360 = 1 ∨ 1 ≤ rev.qQuads := by rwa [hk1] at hCard
                          have hV : stV = ⟨0, rBv.toInt, zBv.toInt, 1⟩ := by
                            dsimp only [stV]; unfold profRevStationVert
                            simp only [hrNe, hk1, hC1, ite_false, ite_true]
                          exact ⟨rfl, by rw [hV]; rfl, by rw [hV]; exact hrEq⟩
                      · ftactic =>
                          have hk2 : kBv.toNat = 2 :=
                            congrArg BitVec.toNat (by assumption : kBv = 2#64)
                          have hC2 : rev.full360 = 1 ∨ 2 ≤ rev.qQuads := by rwa [hk2] at hCard
                          have hV : stV = ⟨-rBv.toInt, 0, zBv.toInt, 1⟩ := by
                            dsimp only [stV]; unfold profRevStationVert
                            simp only [hrNe, hk2, hC2, ite_false, ite_true]
                          exact ⟨rfl,
                            by rw [hV]; exact (congrArg Neg.neg hrEq).trans (bv64_neg_ofInt_pp _),
                            by rw [hV]; rfl⟩
                      · ftactic =>
                          have hk3 : 3 ≤ kBv.toNat := by
                            have hn0 : kBv.toNat ≠ 0 := fun h =>
                              (by assumption : kBv ≠ 0#64) (BitVec.eq_of_toNat_eq h)
                            have hn1 : kBv.toNat ≠ 1 := fun h =>
                              (by assumption : kBv ≠ 1#64) (BitVec.eq_of_toNat_eq h)
                            have hn2 : kBv.toNat ≠ 2 := fun h =>
                              (by assumption : kBv ≠ 2#64) (BitVec.eq_of_toNat_eq h)
                            omega
                          have hV : stV = ⟨0, -rBv.toInt, zBv.toInt, 1⟩ := by
                            dsimp only [stV]; unfold profRevStationVert
                            simp only [hrNe, hCard, ite_false, ite_true]
                            match kBv.toNat, hk3 with | _ + 3, _ => rfl
                          exact ⟨rfl, by rw [hV]; rfl,
                            by rw [hV]; exact (congrArg Neg.neg hrEq).trans (bv64_neg_ofInt_pp _)⟩
              ftactic =>
                have hNotCard : ¬ (rev.full360 = 1 ∨ kBv.toNat ≤ rev.qQuads) := fun hc =>
                  (by assumption : icBv ≠ 1#64) (hIcIff.mpr hc)
                sym =>
                  ftactic => apply wp_load64_pp ltn
                  fsteps_nogrp; ftactic => apply wp_load64_pp ltd
                  fsteps_nogrp
                  ftactic =>
                    apply wp_join_group (ts := [i64, i64])
                      (P := fun (rcBv, rsBv, ()) m2 => m = m2 ∧
                        rcBv = BitVec.ofInt 64 (profRevEndTrig rev).1 ∧
                        rsBv = BitVec.ofInt 64 (profRevEndTrig rev).2.1)
                    · rintro _J2 ⟨rcBv, rsBv, ⟨⟩⟩ m2 ⟨rfl, rfl, rfl⟩
                      have hdnEq : BitVec.ofInt 64 rev.tDen * BitVec.ofInt 64 rev.tDen +
                          BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tNum =
                          BitVec.ofInt 64 (profRevEndTrig rev).2.2 := by
                        rw [bv64_ofInt_mul_pp, bv64_ofInt_mul_pp, bv64_ofInt_add_pp]
                        unfold profRevEndTrig; match rev.qQuads with | 0 | 1 | 2 | _ + 3 => rfl
                      have hV : stV = ⟨rBv.toInt * (profRevEndTrig rev).1,
                          rBv.toInt * (profRevEndTrig rev).2.1,
                          zBv.toInt * (profRevEndTrig rev).2.2, (profRevEndTrig rev).2.2⟩ := by
                        dsimp only [stV]; unfold profRevStationVert; simp [hrNe, hNotCard]
                      obtain ⟨o0, o1, o2, o3, hm4⟩ := vert3_store_raw
                        (rBv * BitVec.ofInt 64 (profRevEndTrig rev).1)
                        (rBv * BitVec.ofInt 64 (profRevEndTrig rev).2.1)
                        (zBv * (BitVec.ofInt 64 rev.tDen * BitVec.ofInt 64 rev.tDen +
                          BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tNum))
                        (BitVec.ofInt 64 rev.tDen * BitVec.ofInt 64 rev.tDen +
                          BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tNum) stV hVIn
                        (by rw [hV, hdnEq]; dsimp only
                            rw [← bv64_ofInt_mul_pp, ← bv64_ofInt_mul_pp, ← bv64_ofInt_mul_pp,
                              BitVec.ofInt_toInt, BitVec.ofInt_toInt]) hM
                      fstep_store4 o0 o1 o2 o3 =>
                        sym => fsteps_nogrp; ftactic => exact sep_eq_to_pred_pp hRm hm4
                    · intro J2 hJ2
                      have hcnEq : BitVec.ofInt 64 rev.tDen * BitVec.ofInt 64 rev.tDen -
                          BitVec.ofInt 64 rev.tNum * BitVec.ofInt 64 rev.tNum =
                          BitVec.ofInt 64 (rev.tDen * rev.tDen - rev.tNum * rev.tNum) := by
                        rw [bv64_ofInt_mul_pp, bv64_ofInt_mul_pp, bv64_ofInt_sub_pp]
                      have hsnEq : (2 : BitVec 64) * BitVec.ofInt 64 rev.tNum *
                          BitVec.ofInt 64 rev.tDen =
                          BitVec.ofInt 64 (2 * rev.tNum * rev.tDen) := by
                        change BitVec.ofInt 64 2 * BitVec.ofInt 64 rev.tNum *
                          BitVec.ofInt 64 rev.tDen = _
                        rw [bv64_ofInt_mul_pp, bv64_ofInt_mul_pp]
                      sym =>
                        fsteps
                        · ftactic =>
                            have hq0 : rev.qQuads = 0 :=
                              bv64_eq_nat_pp hq64 (by decide) (by assumption)
                            exact ⟨rfl, by unfold profRevEndTrig; simp only [hq0]; exact hcnEq,
                                        by unfold profRevEndTrig; simp only [hq0]; exact hsnEq⟩
                        · ftactic =>
                            have hq1 : rev.qQuads = 1 :=
                              bv64_eq_nat_pp hq64 (by decide) (by assumption)
                            exact ⟨rfl, by unfold profRevEndTrig; simp only [hq1]
                                           rw [hsnEq, bv64_neg_ofInt_pp],
                                        by unfold profRevEndTrig; simp only [hq1]; exact hcnEq⟩
                        · ftactic =>
                            have hq2 : rev.qQuads = 2 :=
                              bv64_eq_nat_pp hq64 (by decide) (by assumption)
                            exact ⟨rfl, by unfold profRevEndTrig; simp only [hq2]
                                           rw [hcnEq, bv64_neg_ofInt_pp],
                                        by unfold profRevEndTrig; simp only [hq2]
                                           rw [hsnEq, bv64_neg_ofInt_pp]⟩
                        · ftactic =>
                            have hq3 : 3 ≤ rev.qQuads := by
                              have hn0 : rev.qQuads ≠ 0 := fun h =>
                                (by assumption : BitVec.ofNat 64 rev.qQuads ≠ 0#64) (by simp [h])
                              have hn1 : rev.qQuads ≠ 1 := fun h =>
                                (by assumption : BitVec.ofNat 64 rev.qQuads ≠ 1#64) (by simp [h])
                              have hn2 : rev.qQuads ≠ 2 := fun h =>
                                (by assumption : BitVec.ofNat 64 rev.qQuads ≠ 2#64) (by simp [h])
                              omega
                            have hTrig3 : profRevEndTrig rev =
                                (2 * rev.tNum * rev.tDen,
                                 -(rev.tDen * rev.tDen - rev.tNum * rev.tNum),
                                 rev.tDen * rev.tDen + rev.tNum * rev.tNum) := by
                              unfold profRevEndTrig
                              match rev.qQuads, hq3 with | _ + 3, _ => rfl
                            exact ⟨rfl, by rw [hTrig3]; exact hsnEq,
                                        by rw [hTrig3]; dsimp only; rw [hcnEq, bv64_neg_ofInt_pp]⟩
          · intro J hJ; sym =>
              fsteps
              · ftactic =>
                  have hf1 : rev.full360 = 1 := bv64_eq_nat_pp hf64 (by decide) (by assumption)
                  exact ⟨rfl, ⟨fun _ => Or.inl hf1, fun _ => rfl⟩⟩
              · ftactic => exact ⟨rfl, ⟨fun _ => Or.inr (by omega), fun _ => rfl⟩⟩
              · ftactic =>
                  have hne1 : rev.full360 ≠ 1 := fun h =>
                    (by assumption : BitVec.ofNat 64 rev.full360 ≠ 1#64) (by simp [h])
                  exact ⟨rfl, ⟨fun h => absurd h (by decide),
                    fun hc => by rcases hc with h1 | hle <;> omega⟩⟩
#assert_std3 brep_prof_revolve_station_xy_wp
public theorem brep_prof_revolve_classify_seg_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveClassifySegSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_classify_seg.body xs m Q X := by
  dsimp [brep_prof_revolve_classify_seg]
  rintro ⟨segPtr, outPtr, ⟨⟩⟩ m Q X ⟨s, R, hWf, hMemOr, hRro, hQ⟩
  have hRoM : ProfSegRoAt segPtr s m := by
    rcases hMemOr with ⟨_, hRm⟩ | ⟨_, hSlotM⟩
    · exact hRro m hRm
    · obtain ⟨mL, mR, hu, hdj, _, hRm⟩ := sep_iff.mp hSlotM
      have hM : (ProfSurfSlot outPtr ⋆ Eq mR) m := sep_iff.mpr ⟨mL, mR, hu, hdj, ‹_›, rfl⟩
      rcases hRro mR hRm with ⟨hk, hx0, hy0, hx1, hy1, hcx, hcy, he, l0, l1, l2, l3, l4, l5, l6, l7⟩
      exact ⟨hk, hx0, hy0, hx1, hy1, hcx, hcy, he, loadVal_sep_right_pp hM l0,
        loadVal_sep_right_pp hM l1, loadVal_sep_right_pp hM l2, loadVal_sep_right_pp hM l3,
        loadVal_sep_right_pp hM l4, loadVal_sep_right_pp hM l5, loadVal_sep_right_pp hM l6,
        loadVal_sep_right_pp hM l7⟩
  rcases hRoM with
    ⟨hk64, hx0r, hy0r, hx1r, hy1r, hcxr, hcyr, he64, lk, lx0, ly0, lx1, ly1, lcx, lcy, le⟩
  have hkN := bv64_ofNat_toNat_pp hk64
  rcases hWf with ⟨_, hx0b, hy0b, hx1b, hy1b, hcxb, hcyb, _, _, _⟩
  have hSfIn : (profRevClassifySeg s).kind < 2 ^ 64 ∧ profProdInI64Range (profRevClassifySeg s).p0 ∧
      profProdInI64Range (profRevClassifySeg s).p1 ∧ profProdInI64Range (profRevClassifySeg s).p2 ∧
      profProdInI64Range (profRevClassifySeg s).p3 ∧
      profProdInI64Range (profRevClassifySeg s).orient ∧
      (profRevClassifySeg s).tag0 < 2 ^ 64 ∧ (profRevClassifySeg s).tag1 < 2 ^ 64 := by
    have hsq := profSqDist2D_bounds hx0b hy0b hcxb hcyb
    have h0c : profCoordOk 0 := by unfold profCoordOk profCoordBound; omega
    have hrx := profSqDist2D_bounds hx0b h0c h0c h0c; unfold profSqDist2D at hrx
    simp only [Int.sub_zero, Int.mul_zero, Int.add_zero] at hrx
    unfold profCoordOk profCoordBound at hx0b hy0b hx1b hy1b hcxb hcyb
    unfold profCoordBound profSqDist2D at hsq; unfold profCoordBound at hrx
    by_cases hk0 : s.kind = 0
    · by_cases hy01 : s.y0 = s.y1
      · simp only [profRevClassifySeg, hk0, hy01, ite_true, profProdInI64Range,
          profSurfPlane, profTagWall]
        refine ⟨by omega, by omega, by omega, by split <;> omega, by split <;> omega, by omega,
          by omega, he64⟩
      · by_cases hx01 : s.x0 = s.x1
        · simp only [profRevClassifySeg, hk0, hy01, hx01, ite_true, ite_false, profProdInI64Range,
            profSurfCylinder, profTagWall]; rw [hx01] at hrx
          exact ⟨by omega, by omega, by omega, by omega, by omega,
            by split <;> omega, by omega, he64⟩
        · simp only [profRevClassifySeg, hk0, hy01, hx01, ite_true, ite_false, profProdInI64Range,
            profSurfCone, profTagWall]
          exact ⟨by omega, by omega, by omega, by omega, by omega,
            by split <;> omega, by omega, he64⟩
    · by_cases hcx0 : s.cx = 0
      · simp only [profRevClassifySeg, hk0, hcx0, ite_true, ite_false, profProdInI64Range,
          profSurfSphere, profTagWall, profSqDist2D]; rw [hcx0] at hsq
        exact ⟨by omega, by omega, by omega, by omega, by omega,
          by split <;> omega, by omega, he64⟩
      · simp only [profRevClassifySeg, hk0, hcx0, ite_false, profProdInI64Range, profSurfTorus,
          profTagWall, profSqDist2D]
        exact ⟨by omega, by omega, by omega, by omega, by omega,
          by split <;> omega, by omega, he64⟩
  have hEmitOfAct : (BitVec.ofInt 64 s.x0 ||| BitVec.ofInt 64 s.x1) ≠ 0#64 →
      ∀ (w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64)
        (hw : [w0, w1, w2, w3, w4, w5, w6, w7] =
          [BitVec.ofNat 64 (profRevClassifySeg s).kind,
           BitVec.ofInt 64 (profRevClassifySeg s).p0, BitVec.ofInt 64 (profRevClassifySeg s).p1,
           BitVec.ofInt 64 (profRevClassifySeg s).p2, BitVec.ofInt 64 (profRevClassifySeg s).p3,
           BitVec.ofInt 64 (profRevClassifySeg s).orient,
           BitVec.ofNat 64 (profRevClassifySeg s).tag0,
           BitVec.ofNat 64 (profRevClassifySeg s).tag1]),
        let m1 := storeMem m i64 outPtr w0; let m2 := storeMem m1 i64 (outPtr + 8#64) w1
        let m3 := storeMem m2 i64 (outPtr + 16#64) w2; let m4 := storeMem m3 i64 (outPtr + 24#64) w3
        let m5 := storeMem m4 i64 (outPtr + 32#64) w4; let m6 := storeMem m5 i64 (outPtr + 40#64) w5
        let m7 := storeMem m6 i64 (outPtr + 48#64) w6; let m8 := storeMem m7 i64 (outPtr + 56#64) w7
        storeOk m i64 outPtr ∧ storeOk m1 i64 (outPtr + 8#64) ∧ storeOk m2 i64 (outPtr + 16#64) ∧
        storeOk m3 i64 (outPtr + 24#64) ∧ storeOk m4 i64 (outPtr + 32#64) ∧
        storeOk m5 i64 (outPtr + 40#64) ∧ storeOk m6 i64 (outPtr + 48#64) ∧
        storeOk m7 i64 (outPtr + 56#64) ∧ Q (1#64, ()) m8 := by
    intro hOrNe w0 w1 w2 w3 w4 w5 w6 w7 hw
    have hAct1 : profRevSegActive s = 1 := by
      unfold profRevSegActive
      have hne : ¬ (s.x0 = 0 ∧ s.x1 = 0) := fun ⟨h0, h1⟩ => hOrNe ((bv64_or_eq_zero_iff_pp _ _).mpr
        ⟨(bv64_ofInt_eq_zero_iff_pp hx0r).mpr h0, (bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1⟩)
      simp [hne]
    have hSlotM : (ProfSurfSlot outPtr ⋆ R) m := by
      rcases hMemOr with ⟨h0, _⟩ | ⟨_, hm⟩
      · omega
      · exact hm
    obtain ⟨o0, o1, o2, o3, o4, o5, o6, o7, _, hm8⟩ :=
      surf_store_raw w0 w1 w2 w3 w4 w5 w6 w7 (profRevClassifySeg s) hSfIn hw hSlotM
    exact ⟨o0, o1, o2, o3, o4, o5, o6, o7,
      hQ 1#64 _ (by rw [hAct1]) (fun h => by omega) (fun _ => hm8)⟩
  have hAct0Of : (BitVec.ofInt 64 s.x0 ||| BitVec.ofInt 64 s.x1) = 0#64 →
      profRevSegActive s = 0 := by
    intro hOr; have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp _ _).mp hOr
    have hx0z := (bv64_ofInt_eq_zero_iff_pp hx0r).mp h0b
    have hx1z := (bv64_ofInt_eq_zero_iff_pp hx1r).mp h1b
    unfold profRevSegActive; simp [hx0z, hx1z]
  unfold Func.wp brep_prof_revolve_classify_seg_body
  sym =>
    ftactic => apply wp_load64_pp lk
    fsteps_nogrp; ftactic => apply wp_load64_pp lx0
    fsteps_nogrp; ftactic => apply wp_load64_pp ly0
    fsteps_nogrp; ftactic => apply wp_load64_pp lx1
    fsteps_nogrp; ftactic => apply wp_load64_pp ly1
    fsteps_nogrp; ftactic => apply wp_load64_pp lcx
    fsteps_nogrp; ftactic => apply wp_load64_pp lcy
    fsteps_nogrp; ftactic => apply wp_load64_pp le
    fsteps_nogrp
    · ftactic => rw [hAct0Of (by assumption)]; rfl
    · ftactic =>
        have hAct0 := hAct0Of (by assumption); intro _
        rcases hMemOr with ⟨_, hRm⟩ | ⟨h1, _⟩
        · exact hRm
        · omega
    · ftactic => have hAct0 := hAct0Of (by assumption); intro _; omega
    · ftactic =>
        have hEmit := hEmitOfAct (by assumption)
        have hk0 : s.kind = 0 := bv64_eq_nat_pp hk64 (by decide) (by assumption)
        have hyEq := (bv64_ofInt_eq_iff_pp hy0r hy1r).mp (by assumption)
        apply wp_join_group (ts := [i64]) (P := fun (nzBv, ()) m1 => m = m1 ∧
          nzBv = BitVec.ofInt 64 (if s.x1 < s.x0 then 1 else -1))
        rotate_left
        · intro J hJ
          dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
          constructor
          · intro hc; apply hJ; have hlt := (bv64_ofInt_slt_true_iff_pp hx1r hx0r).mp hc
            exact ⟨rfl, by simp [hlt]⟩
          · intro hc; apply hJ; have hge := (bv64_ofInt_slt_false_iff_pp hx1r hx0r).mp hc
            exact ⟨rfl, by simp [show ¬ s.x1 < s.x0 by omega]⟩
        rintro _J ⟨nzBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        have hsf : profRevClassifySeg s = ⟨profSurfPlane, 0, 0, if s.x1 < s.x0 then 1 else -1,
            -((if s.x1 < s.x0 then 1 else -1) * s.y0), 1, profTagWall, s.entityId⟩ := by
          unfold profRevClassifySeg; simp [hk0, hyEq]
        obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hfin⟩ := hEmit 1#64 0#64 0#64
          (BitVec.ofInt 64 (if s.x1 < s.x0 then 1 else -1))
          (-(BitVec.ofInt 64 (if s.x1 < s.x0 then 1 else -1) * BitVec.ofInt 64 s.y0))
          1#64 2#64 (BitVec.ofNat 64 s.entityId)
          (by rw [hsf, bv64_ofInt_mul_pp, bv64_neg_ofInt_pp]; rfl)
        fstep_store8 s0 s1 s2 s3 s4 s5 s6 s7 => sym => fsteps_nogrp; ftactic => exact hfin
    · ftactic =>
        have hEmit := hEmitOfAct (by assumption)
        have hk0 : s.kind = 0 := bv64_eq_nat_pp hk64 (by decide) (by assumption)
        have hyNe : s.y0 ≠ s.y1 := fun h =>
          (by assumption : BitVec.ofInt 64 s.y0 ≠ BitVec.ofInt 64 s.y1)
            ((bv64_ofInt_eq_iff_pp hy0r hy1r).mpr h)
        have hxEq := (bv64_ofInt_eq_iff_pp hx0r hx1r).mp (by assumption)
        apply wp_join_group (ts := [i64]) (P := fun (oriBv, ()) m1 => m = m1 ∧
          oriBv = BitVec.ofInt 64 (if s.y0 < s.y1 then 1 else -1))
        rotate_left
        · intro J hJ
          dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
          constructor
          · intro hc; apply hJ; have hlt := (bv64_ofInt_slt_true_iff_pp hy0r hy1r).mp hc
            exact ⟨rfl, by simp [hlt]⟩
          · intro hc; apply hJ; have hge := (bv64_ofInt_slt_false_iff_pp hy0r hy1r).mp hc
            exact ⟨rfl, by simp [show ¬ s.y0 < s.y1 by omega]⟩
        rintro _J ⟨oriBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        have hsf : profRevClassifySeg s = ⟨profSurfCylinder, 0, 0, s.y0, s.x0 * s.x0,
            if s.y0 < s.y1 then 1 else -1, profTagWall, s.entityId⟩ := by
          unfold profRevClassifySeg; simp [hk0, hyNe, hxEq]
        obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hfin⟩ := hEmit 2#64 0#64 0#64 (BitVec.ofInt 64 s.y0)
          (BitVec.ofInt 64 s.x0 * BitVec.ofInt 64 s.x0)
          (BitVec.ofInt 64 (if s.y0 < s.y1 then 1 else -1)) 2#64 (BitVec.ofNat 64 s.entityId)
          (by rw [hsf, bv64_ofInt_mul_pp]; rfl)
        fstep_store8 s0 s1 s2 s3 s4 s5 s6 s7 => sym => fsteps_nogrp; ftactic => exact hfin
    · ftactic =>
        have hEmit := hEmitOfAct (by assumption)
        have hk0 : s.kind = 0 := bv64_eq_nat_pp hk64 (by decide) (by assumption)
        have hyNe : s.y0 ≠ s.y1 := fun h =>
          (by assumption : BitVec.ofInt 64 s.y0 ≠ BitVec.ofInt 64 s.y1)
            ((bv64_ofInt_eq_iff_pp hy0r hy1r).mpr h)
        have hxNe : s.x0 ≠ s.x1 := fun h =>
          (by assumption : BitVec.ofInt 64 s.x0 ≠ BitVec.ofInt 64 s.x1)
            ((bv64_ofInt_eq_iff_pp hx0r hx1r).mpr h)
        apply wp_join_group (ts := [i64]) (P := fun (oriBv, ()) m1 => m = m1 ∧
          oriBv = BitVec.ofInt 64 (if s.y0 < s.y1 then 1 else -1))
        rotate_left
        · intro J hJ
          dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
          constructor
          · intro hc; apply hJ; have hlt := (bv64_ofInt_slt_true_iff_pp hy0r hy1r).mp hc
            exact ⟨rfl, by simp [hlt]⟩
          · intro hc; apply hJ; have hge := (bv64_ofInt_slt_false_iff_pp hy0r hy1r).mp hc
            exact ⟨rfl, by simp [show ¬ s.y0 < s.y1 by omega]⟩
        rintro _J ⟨oriBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        have hsf : profRevClassifySeg s = ⟨profSurfCone, s.x0, s.y0, s.x1 - s.x0, s.y1 - s.y0,
            if s.y0 < s.y1 then 1 else -1, profTagWall, s.entityId⟩ := by
          unfold profRevClassifySeg; simp [hk0, hyNe, hxNe]
        obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hfin⟩ := hEmit 3#64 (BitVec.ofInt 64 s.x0)
          (BitVec.ofInt 64 s.y0) (BitVec.ofInt 64 s.x1 - BitVec.ofInt 64 s.x0)
          (BitVec.ofInt 64 s.y1 - BitVec.ofInt 64 s.y0)
          (BitVec.ofInt 64 (if s.y0 < s.y1 then 1 else -1)) 2#64 (BitVec.ofNat 64 s.entityId)
          (by rw [hsf, bv64_ofInt_sub_pp, bv64_ofInt_sub_pp]; rfl)
        fstep_store8 s0 s1 s2 s3 s4 s5 s6 s7 => sym => fsteps_nogrp; ftactic => exact hfin
    · ftactic =>
        have hEmit := hEmitOfAct (by assumption)
        have hkNe : s.kind ≠ 0 := fun h =>
          (by assumption : BitVec.ofNat 64 s.kind ≠ 0#64) (by simp [h])
        apply wp_join_group (ts := [i64]) (P := fun (oriBv, ()) m1 => m = m1 ∧
          oriBv = BitVec.ofInt 64 (if s.kind = 1 then 1 else -1))
        rotate_left
        · intro J hJ
          dsimp only [wp, Op.wp, OpCode.wp, vals, Arg.val, liftCmp, CmpOp.evalBits, lift2]
          constructor
          · intro hc; apply hJ
            have hk1 : s.kind = 1 := bv64_eq_nat_pp hk64 (by decide) (of_decide_eq_true hc)
            exact ⟨rfl, by simp [hk1]⟩
          · intro hc; apply hJ
            have hkNe1 : s.kind ≠ 1 := fun h => of_decide_eq_false hc (by simp [h])
            exact ⟨rfl, by simp [hkNe1]⟩
        rintro _J ⟨oriBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
        have hr2Eq : (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) *
            (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) +
            (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) *
            (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) =
            BitVec.ofInt 64 (profSqDist2D s.x0 s.y0 s.cx s.cy) := by
          rw [bv64_ofInt_sub_pp, bv64_ofInt_sub_pp, bv64_ofInt_mul_pp, bv64_ofInt_mul_pp,
            bv64_ofInt_add_pp]; rfl
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hcxz := (bv64_ofInt_eq_zero_iff_pp hcxr).mp (by assumption)
              have hsf : profRevClassifySeg s = ⟨profSurfSphere, s.cy,
                  profSqDist2D s.x0 s.y0 s.cx s.cy, 0, 0, if s.kind = 1 then 1 else -1,
                  profTagWall, s.entityId⟩ := by unfold profRevClassifySeg; simp [hkNe, hcxz]
              obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hfin⟩ := hEmit 4#64 (BitVec.ofInt 64 s.cy)
                ((BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) *
                  (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) +
                 (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) *
                  (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy))
                0#64 0#64 (BitVec.ofInt 64 (if s.kind = 1 then 1 else -1)) 2#64
                (BitVec.ofNat 64 s.entityId) (by rw [hsf, hr2Eq]; rfl)
              fstep_store8 s0 s1 s2 s3 s4 s5 s6 s7 => sym => fsteps_nogrp; ftactic => exact hfin
          · ftactic =>
              have hcxNe : s.cx ≠ 0 := fun h =>
                (by assumption : BitVec.ofInt 64 s.cx ≠ 0#64)
                  ((bv64_ofInt_eq_zero_iff_pp hcxr).mpr h)
              have hsf : profRevClassifySeg s = ⟨profSurfTorus, s.cx, s.cy,
                  profSqDist2D s.x0 s.y0 s.cx s.cy, 0, if s.kind = 1 then 1 else -1, profTagWall,
                  s.entityId⟩ := by unfold profRevClassifySeg; simp [hkNe, hcxNe]
              obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, hfin⟩ := hEmit 5#64 (BitVec.ofInt 64 s.cx)
                (BitVec.ofInt 64 s.cy)
                ((BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) *
                  (BitVec.ofInt 64 s.x0 - BitVec.ofInt 64 s.cx) +
                 (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy) *
                  (BitVec.ofInt 64 s.y0 - BitVec.ofInt 64 s.cy))
                0#64 (BitVec.ofInt 64 (if s.kind = 1 then 1 else -1)) 2#64
                (BitVec.ofNat 64 s.entityId) (by rw [hsf, hr2Eq]; rfl)
              fstep_store8 s0 s1 s2 s3 s4 s5 s6 s7 => sym => fsteps_nogrp; ftactic => exact hfin
#assert_std3 brep_prof_revolve_classify_seg_wp
/-! ## 6. Reusable BitVec, List, Partition, & Append Helpers -/
public theorem bv64_add_toNat_pp {a b : BitVec 64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat := by
  rw [BitVec.toNat_add, Nat.mod_eq_of_lt h]
private theorem bv64_sub_toNat_pp {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]; have ha := a.isLt; have hb := b.isLt; omega
private theorem profLoopsPartition_append :
    ∀ (xs : List ProfLoopModel) (c0 c1 : Nat) (lp : ProfLoopModel),
      profLoopsPartition xs c0 c1 → lp.segStart = c1 →
      profLoopsPartition (xs ++ [lp]) c0 (c1 + lp.segCount)
  | [], _, _, _, h, hst => by
      simp only [profLoopsPartition] at h; subst h; exact ⟨hst, rfl⟩
  | x :: xs, c0, c1, lp, ⟨hstx, hrest⟩, hst =>
      ⟨hstx, profLoopsPartition_append xs (c0 + x.segCount) c1 lp hrest hst⟩
private theorem profLoopsPartition_unique_end :
    ∀ (xs : List ProfLoopModel) (c0 c1 c2 : Nat),
      profLoopsPartition xs c0 c1 → profLoopsPartition xs c0 c2 → c1 = c2
  | [], _, _, _, h1, h2 => by simp only [profLoopsPartition] at h1 h2; omega
  | _ :: xs, _, c1, c2, ⟨_, h1⟩, ⟨_, h2⟩ =>
      profLoopsPartition_unique_end xs _ c1 c2 h1 h2
private theorem profLoopsPartition_prefix_start :
    ∀ (xs : List ProfLoopModel) (c0 total k : Nat) (hk : k < xs.length),
      profLoopsPartition xs c0 total →
      profLoopsPartition (xs.take k) c0 (xs[k]'hk).segStart
  | [], _, _, _, hk, _ => by simp at hk
  | x :: xs, c0, total, 0, _, ⟨hst, _⟩ => by
      simp only [List.take_zero, profLoopsPartition, List.getElem_cons_zero]; exact hst.symm
  | x :: xs, c0, total, k + 1, hk, ⟨hst, hrest⟩ => by
      simp only [List.take_succ_cons, List.getElem_cons_succ]
      exact ⟨hst, profLoopsPartition_prefix_start xs (c0 + x.segCount) total k
        (by simp at hk; omega) hrest⟩
public theorem profSegRoArr_lift_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {segs : List ProfSegModel}
    (hm : (P ⋆ Eq mR) m) (h : ProfSegRoArrayAt p segs mR) :
    ProfSegRoArrayAt p segs m := by
  refine ⟨h.1, fun i hi => ?_⟩
  rcases h.2 i hi with ⟨a0, a1, a2, a3, a4, a5, a6, a7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7,
    loadVal_sep_right_pp hm l0, loadVal_sep_right_pp hm l1, loadVal_sep_right_pp hm l2,
    loadVal_sep_right_pp hm l3, loadVal_sep_right_pp hm l4, loadVal_sep_right_pp hm l5,
    loadVal_sep_right_pp hm l6, loadVal_sep_right_pp hm l7⟩
public theorem profLoopRoArr_lift_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {loops : List ProfLoopModel}
    (hm : (P ⋆ Eq mR) m) (h : ProfLoopRoArrayAt p loops mR) :
    ProfLoopRoArrayAt p loops m := by
  refine ⟨h.1, fun i hi => ?_⟩
  rcases h.2 i hi with ⟨a0, a1, a2, a3, l0, l1, l2, l3⟩
  exact ⟨a0, a1, a2, a3,
    loadVal_sep_right_pp hm l0, loadVal_sep_right_pp hm l1,
    loadVal_sep_right_pp hm l2, loadVal_sep_right_pp hm l3⟩
public theorem profInputRo_lift_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {loops : List ProfLoopModel} {segs : List ProfSegModel}
    (hm : (P ⋆ Eq mR) m) (h : ProfInputRoAt p loops segs mR) :
    ProfInputRoAt p loops segs m := by
  obtain ⟨lpP, sgP, l0, l1, l2, l3, hLA, hSA⟩ := h
  exact ⟨lpP, sgP, loadVal_sep_right_pp hm l0, loadVal_sep_right_pp hm l1,
    loadVal_sep_right_pp hm l2, loadVal_sep_right_pp hm l3,
    profLoopRoArr_lift_eq hm hLA, profSegRoArr_lift_eq hm hSA⟩
public theorem profExtrudeParamsRo_lift_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {ext : ProfExtrudeParamsModel}
    (hm : (P ⋆ Eq mR) m) (h : ProfExtrudeParamsRoAt p ext mR) :
    ProfExtrudeParamsRoAt p ext m := by
  rcases h with ⟨a0, a1, a2, a3, l0, l1, l2, l3⟩
  exact ⟨a0, a1, a2, a3, loadVal_sep_right_pp hm l0, loadVal_sep_right_pp hm l1,
    loadVal_sep_right_pp hm l2, loadVal_sep_right_pp hm l3⟩
public theorem profRevolveParamsRo_lift_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p : BitVec 64} {rev : ProfRevolveParamsModel}
    (hm : (P ⋆ Eq mR) m) (h : ProfRevolveParamsRoAt p rev mR) :
    ProfRevolveParamsRoAt p rev m := by
  rcases h with ⟨a0, a1, a2, a3, a4, a5, a6, a7, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7,
    loadVal_sep_right_pp hm l0, loadVal_sep_right_pp hm l1, loadVal_sep_right_pp hm l2,
    loadVal_sep_right_pp hm l3, loadVal_sep_right_pp hm l4, loadVal_sep_right_pp hm l5,
    loadVal_sep_right_pp hm l6, loadVal_sep_right_pp hm l7⟩
public theorem profOutBufsRo_lift_eq {P : Mem 64 → Prop} {mR m : Mem 64}
    {p vP sP fP hP : BitVec 64} {vC sC fC hC : Nat}
    (hm : (P ⋆ Eq mR) m) (h : ProfOutBufsRoAt p vP sP fP hP vC sC fC hC mR) :
    ProfOutBufsRoAt p vP sP fP hP vC sC fC hC m := by
  rcases h with ⟨a0, a1, a2, a3, l0, l1, l2, l3, l4, l5, l6, l7⟩
  exact ⟨a0, a1, a2, a3,
    loadVal_sep_right_pp hm l0, loadVal_sep_right_pp hm l1, loadVal_sep_right_pp hm l2,
    loadVal_sep_right_pp hm l3, loadVal_sep_right_pp hm l4, loadVal_sep_right_pp hm l5,
    loadVal_sep_right_pp hm l6, loadVal_sep_right_pp hm l7⟩
public theorem bv64_ushr_nat_eq {n k : Nat} (hn : n < 2 ^ 64) :
    BitVec.ofNat 64 n >>> k = BitVec.ofNat 64 (n / 2 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, bv64_ofNat_toNat_pp hn, Nat.shiftRight_eq_div_pow,
    bv64_ofNat_toNat_pp (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hn)]
public theorem bv64_ushr_eq {n k : Nat} (hn : n < 2 ^ 64) (hk : k < 64) :
    BitVec.ofNat 64 n >>> BitVec.ofNat 64 k = BitVec.ofNat 64 (n / 2 ^ k) := by
  change BitVec.ofNat 64 n >>> (BitVec.ofNat 64 k).toNat = _
  rw [bv64_ofNat_toNat_pp (by omega)]; exact bv64_ushr_nat_eq hn
public theorem bv64_and_mask_eq {n w : Nat} (hn : n < 2 ^ 64) (hw : w ≤ 64) :
    BitVec.ofNat 64 n &&& BitVec.ofNat 64 (2 ^ w - 1) = BitVec.ofNat 64 (n % 2 ^ w) := by
  have hpw : 2 ^ w ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hw
  have hp0 : 0 < 2 ^ w := Nat.two_pow_pos w
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, bv64_ofNat_toNat_pp hn, bv64_ofNat_toNat_pp (by omega),
    Nat.and_two_pow_sub_one_eq_mod, bv64_ofNat_toNat_pp (Nat.lt_of_le_of_lt (Nat.mod_le _ _) hn)]
private theorem nat_testBit_mul_add (k a b i : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k + b).testBit i = if i < k then b.testBit i else a.testBit (i - k) := by
  by_cases hi : i < k
  · simp only [hi, ite_true, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    have h1 : a * 2 ^ k + b = 2 ^ i * (a * 2 ^ (k - i)) + b := by rw [hp]; ac_rfl
    have h2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      rw [← Nat.pow_succ']; exact congrArg (2 ^ ·) (by omega)
    rw [h1, Nat.mul_add_div (Nat.two_pow_pos i), h2,
      show a * (2 * 2 ^ (k - i - 1)) = 2 * (a * 2 ^ (k - i - 1)) by ac_rfl, Nat.mul_add_mod]
  · simp only [hi, ite_false, Nat.testBit_eq_decide_div_mod_eq]
    have hp : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by
      rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
    rw [hp, ← Nat.div_div_eq_div_mul, show a * 2 ^ k + b = 2 ^ k * a + b by rw [Nat.mul_comm],
      Nat.mul_add_div (Nat.two_pow_pos k), Nat.div_eq_of_lt hb, Nat.add_zero]
private theorem nat_pow_split {a b : Nat} (h : a ≤ b) : 2 ^ b = 2 ^ (b - a) * 2 ^ a := by
  rw [← Nat.pow_add]; exact congrArg (2 ^ ·) (by omega)
private theorem nat_mul_add_lt_pow {a b s1 s2 : Nat} (hs : s1 ≤ s2)
    (hb : b < 2 ^ s1) (ha : a < 2 ^ (s2 - s1)) : a * 2 ^ s1 + b < 2 ^ s2 := by
  have hLe : (a + 1) * 2 ^ s1 ≤ 2 ^ s2 := by rw [nat_pow_split hs]; exact Nat.mul_le_mul_right _ ha
  rw [Nat.add_mul, Nat.one_mul] at hLe; omega
public theorem bv64_shl_or_eq {a b k : Nat} (hk : k < 64) (hb : b < 2 ^ k)
    (ha : a * 2 ^ k < 2 ^ 64) :
    (BitVec.ofNat 64 a <<< k) ||| BitVec.ofNat 64 b = BitVec.ofNat 64 (a * 2 ^ k + b) := by
  have ha64 : a < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right a (Nat.two_pow_pos k)) ha
  have hb64 : b < 2 ^ 64 := Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega))
  have hSum : a * 2 ^ k + b < 2 ^ 64 := nat_mul_add_lt_pow (by omega) hb
    (by rw [nat_pow_split (by omega : k ≤ 64)] at ha; exact Nat.lt_of_mul_lt_mul_right ha)
  apply BitVec.eq_of_getElem_eq; intro i hi; simp only [BitVec.getElem_or]
  have hL : (BitVec.ofNat 64 a <<< k).toNat = (a <<< k) % 2 ^ 64 := by
    rw [BitVec.toNat_shiftLeft, bv64_ofNat_toNat_pp ha64]
  rw [BitVec.getElem_eq_testBit_toNat, BitVec.getElem_eq_testBit_toNat,
    BitVec.getElem_eq_testBit_toNat, hL, bv64_ofNat_toNat_pp hb64, bv64_ofNat_toNat_pp hSum,
    Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, nat_testBit_mul_add k a b i hb]
  simp only [hi, decide_true, Bool.true_and]
  by_cases hlt : i < k
  · simp [hlt, show ¬ k ≤ i by omega]
  · have hz : b.testBit i = false := Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [hlt, show k ≤ i by omega, hz]
public theorem bv64_pack2_eq {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    (BitVec.ofNat 64 x <<< (32 : Nat)) ||| BitVec.ofNat 64 y = BitVec.ofNat 64 (x * 2 ^ 32 + y) :=
  bv64_shl_or_eq (k := 32) (by omega) hy (by omega)
public theorem bv64_pack3_eq {a b c s1 s2 : Nat} (hs1 : s1 < s2) (hs2 : s2 < 64)
    (hc : c < 2 ^ s1) (hb : b < 2 ^ (s2 - s1)) (ha : a < 2 ^ (64 - s2)) :
    ((BitVec.ofNat 64 a <<< s2) ||| (BitVec.ofNat 64 b <<< s1)) ||| BitVec.ofNat 64 c =
      BitVec.ofNat 64 (a * 2 ^ s2 + b * 2 ^ s1 + c) := by
  have hb' : b * 2 ^ s1 < 2 ^ s2 := by
    rw [nat_pow_split (by omega : s1 ≤ s2)]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos s1)
  have ha' : a * 2 ^ s2 < 2 ^ 64 := by
    rw [nat_pow_split (by omega : s2 ≤ 64)]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s2)
  rw [BitVec.or_assoc, bv64_shl_or_eq (by omega) hc
    (Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by omega) (by omega))),
    bv64_shl_or_eq hs2 (nat_mul_add_lt_pow (by omega) hc hb) ha', Nat.add_assoc]
public theorem bv64_pack4_eq {a b c d s1 s2 s3 : Nat}
    (hs1 : s1 < s2) (hs2 : s2 < s3) (hs3 : s3 < 64)
    (hd : d < 2 ^ s1) (hc : c < 2 ^ (s2 - s1)) (hb : b < 2 ^ (s3 - s2)) (ha : a < 2 ^ (64 - s3)) :
    (((BitVec.ofNat 64 a <<< s3) ||| (BitVec.ofNat 64 b <<< s2)) |||
      (BitVec.ofNat 64 c <<< s1)) ||| BitVec.ofNat 64 d =
      BitVec.ofNat 64 (a * 2 ^ s3 + b * 2 ^ s2 + c * 2 ^ s1 + d) := by
  have hc' : c * 2 ^ s1 < 2 ^ s2 := by
    rw [nat_pow_split (by omega : s1 ≤ s2)]
    exact Nat.mul_lt_mul_of_pos_right hc (Nat.two_pow_pos s1)
  have hb' : b * 2 ^ s2 < 2 ^ s3 := by
    rw [nat_pow_split (by omega : s2 ≤ s3)]
    exact Nat.mul_lt_mul_of_pos_right hb (Nat.two_pow_pos s2)
  have ha' : a * 2 ^ s3 < 2 ^ 64 := by
    rw [nat_pow_split (by omega : s3 ≤ 64)]
    exact Nat.mul_lt_mul_of_pos_right ha (Nat.two_pow_pos s3)
  have hcd := nat_mul_add_lt_pow (by omega) hd hc
  rw [BitVec.or_assoc, BitVec.or_assoc,
    bv64_shl_or_eq (by omega) hd
      (Nat.lt_of_lt_of_le hc' (Nat.pow_le_pow_right (by omega) (by omega))),
    bv64_shl_or_eq (by omega) hcd
      (Nat.lt_of_lt_of_le hb' (Nat.pow_le_pow_right (by omega) (by omega))),
    bv64_shl_or_eq hs3 (nat_mul_add_lt_pow (by omega) hcd hb) ha', Nat.add_assoc, Nat.add_assoc]
public theorem bv64_add_bv (a : Nat) (x : BitVec 64) :
    BitVec.ofNat 64 a + x = BitVec.ofNat 64 (a + x.toNat) := by
  rw [← bv64_add_eq_ofNat_pp, bv64_ofNat_toNat_eq_pp]
public theorem bv64_bv_add1 (x : BitVec 64) :
    x + (1 : BitVec 64) = BitVec.ofNat 64 (x.toNat + 1) := by
  have h := bv64_add_eq_ofNat_pp x.toNat 1; rw [bv64_ofNat_toNat_eq_pp] at h; exact h
public theorem bv64_bv_sub1 (x : BitVec 64) (hx : 1 ≤ x.toNat) :
    x - (1 : BitVec 64) = BitVec.ofNat 64 (x.toNat - 1) := by
  have h := bv64_sub_ofNat_pp hx x.isLt; rw [bv64_ofNat_toNat_eq_pp] at h; exact h
public theorem bv64_bv_mul (x : BitVec 64) (b : Nat) :
    x * BitVec.ofNat 64 b = BitVec.ofNat 64 (x.toNat * b) := by
  rw [← bv64_mul_eq_ofNat_pp, bv64_ofNat_toNat_eq_pp]
public theorem profPackOriginTag_bv64 (kind loopId segIdx : Nat)
    (hk : kind < 2 ^ 16) (hl : loopId < 2 ^ 64) (hs : segIdx < 2 ^ 64) :
    ((BitVec.ofNat 64 kind <<< (48 : BitVec 64)) |||
      ((BitVec.ofNat 64 loopId &&& (16777215 : BitVec 64)) <<< (24 : BitVec 64)) |||
      (BitVec.ofNat 64 segIdx &&& (16777215 : BitVec 64))) =
      BitVec.ofNat 64 (profPackOriginTag kind loopId segIdx) := by
  rw [show (16777215 : BitVec 64) = BitVec.ofNat 64 (2 ^ 24 - 1) from rfl,
    bv64_and_mask_eq hl (by omega), bv64_and_mask_eq hs (by omega)]
  change (((BitVec.ofNat 64 kind <<< (48 : Nat)) |||
    (BitVec.ofNat 64 (loopId % 2 ^ 24) <<< (24 : Nat))) |||
    BitVec.ofNat 64 (segIdx % 2 ^ 24)) = _
  exact bv64_pack3_eq (s1 := 24) (s2 := 48) (by omega) (by omega)
    (Nat.mod_lt _ (Nat.two_pow_pos 24)) (Nat.mod_lt _ (Nat.two_pow_pos 24)) hk
/-! ## 7. `brep_prof_check_loop_2d_wp` (`2`) & `brep_prof_check_profile_2d_wp` (`3`) -/
public theorem brep_prof_check_loop_2d_wp (Γ : Env)
    (hCheckSeg : Γ.Has "brep_prof_check_seg_2d" brepProfCheckSeg2DSpec) :
    ∀ xs m Q X, brepProfCheckLoop2DSpec xs m Q X →
      Func.wp Γ brep_prof_check_loop_2d.body xs m Q X := by
  dsimp [brep_prof_check_loop_2d]
  rintro ⟨segsPtr, nSegsBv, lpPtr, isRevBv, ⟨⟩⟩ m Q X ⟨segs, lp, hnEq, hSegArr, hLpRo, hQ⟩
  subst hnEq
  rcases hLpRo with ⟨hst64, hcnt64, hhole64, _, lst, lcnt, lhole, _⟩
  have hLen64 := hSegArr.1
  have hLenN := bv64_ofNat_toNat_pp (by omega : segs.length < 2 ^ 64)
  have hstN := bv64_ofNat_toNat_pp hst64; have hcntN := bv64_ofNat_toNat_pp hcnt64
  have hholeN := bv64_ofNat_toNat_pp hhole64
  have h0N : (0 : BitVec 64).toNat = 0 := rfl; have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl; have h3N : (3 : BitVec 64).toNat = 3 := rfl
  have hMaxN : BitVec.toNat (65536 : BitVec 64) = profMaxSegs := rfl
  have h0r : profProdInI64Range 0 := by unfold profProdInI64Range; omega
  unfold Func.wp brep_prof_check_loop_2d_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_pp fun h => by have := h.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_pp fun h => by have := h.2.1; omega
    ftactic =>
      have hRevLe : isRevBv.toNat ≤ 1 := by omega
      have hLenLe : segs.length ≤ profMaxSegs := by omega
      sym =>
        ftactic => apply wp_load64_pp lst
        fsteps_nogrp; ftactic => apply wp_load64_pp lcnt
        fsteps_nogrp; ftactic => apply wp_load64_pp lhole
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have hStLe : lp.segStart ≤ segs.length := by omega
            have hSubN : (BitVec.ofNat 64 segs.length - BitVec.ofNat 64 lp.segStart).toNat =
                segs.length - lp.segStart := by
              rw [bv64_sub_toNat_pp (by omega), hLenN, hstN]
            exact fail6_iff_pp fun h => by have := h.2.2.2.2.2.1; omega
        ftactic =>
          have hHoleLe : lp.isHole ≤ 1 := by omega
          have hCntGe2 : 2 ≤ lp.segCount := by omega
          have hStLe : lp.segStart ≤ segs.length := by omega
          have hSubN : (BitVec.ofNat 64 segs.length - BitVec.ofNat 64 lp.segStart).toNat =
              segs.length - lp.segStart := by
            rw [bv64_sub_toNat_pp (by omega), hLenN, hstN]
          have hCntLe : lp.segCount ≤ segs.length - lp.segStart := by omega
          floop_inv
            (inv := fun (hasArcBv, hasPosRBv, area2Bv, jBv, ()) ml =>
              ml = m ∧
              jBv.toNat ≤ lp.segCount ∧
              hasArcBv = (if profLoopHasArcPrefix segs lp.segStart jBv.toNat then 1#64 else 0#64) ∧
              hasPosRBv =
                (if profLoopHasPosRPrefix segs lp.segStart jBv.toNat then 1#64 else 0#64) ∧
              area2Bv = BitVec.ofInt 64 (profLoopArea2Prefix segs lp.segStart jBv.toNat) ∧
              ∀ k, k < jBv.toNat →
                let s := segs.getD (lp.segStart + k) default
                let sn := segs.getD (profLoopNextIdx lp.segStart lp.segCount k) default
                ProfSegWf isRevBv.toNat s ∧ s.x1 = sn.x0 ∧ s.y1 = sn.y0)
            (μ := fun (_, _, _, jBv, ()) => lp.segCount - jBv.toNat)
          · fjump
            exact ⟨rfl, by omega, by rw [h0N]; rfl, by rw [h0N]; rfl,
              by rw [h0N]; rfl, fun k hk => by omega⟩
          · rename_i hjLe hArcEq hPosEq hAreaEq hPreOk
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hjLt : jBv.toNat < lp.segCount := by omega
                  have hSAddN : (BitVec.ofNat 64 lp.segStart + jBv).toNat =
                      lp.segStart + jBv.toNat := by
                    rw [bv64_add_toNat_pp (by omega), hstN]
                  have hSLt : (BitVec.ofNat 64 lp.segStart + jBv).toNat < segs.length := by omega
                  have hSLt' : lp.segStart + jBv.toNat < segs.length := by omega
                  let curS := segs[lp.segStart + jBv.toNat]'hSLt'
                  have hCurD : segs.getD (lp.segStart + jBv.toNat) default = curS :=
                    list_getD_eq_pp segs _ hSLt'
                  have hCurRo : ProfSegRoAt
                      (segsPtr + (BitVec.ofNat 64 lp.segStart + jBv) * (64 : BitVec 64))
                      curS m := by
                    have h := segRoArr_at_bv_pp hSegArr (BitVec.ofNat 64 lp.segStart + jBv) hSLt
                    simpa only [curS, hSAddN] using h
                  apply wp_call_of_spec
                  apply hCheckSeg; dsimp only [vals, Arg.val, brepProfCheckSeg2DSpec]
                  refine ⟨curS, hCurRo, fun rcSeg _ hSegIff => ?_⟩
                  sym =>
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h =>
                          (by assumption : rcSeg ≠ 1#64)
                            (hSegIff.mpr ⟨hRevLe, by
                              rw [← hCurD]; exact (h.2.2.2.2.2.2.1 jBv.toNat hjLt).1⟩)
                    ftactic =>
                      have hCurWf : ProfSegWf isRevBv.toNat curS :=
                        (hSegIff.mp (by assumption)).2
                      have hj1N : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1 :=
                        bv64_add1_toNat_pp (by omega)
                      apply wp_join_group (ts := [i64])
                        (P := fun (jnBv, ()) m1 => m = m1 ∧
                          jnBv.toNat = (if jBv.toNat + 1 = lp.segCount then 0 else jBv.toNat + 1))
                      · rintro _J ⟨jnBv, ⟨⟩⟩ m1 ⟨rfl, hJnN⟩
                        have hSnAddN : (BitVec.ofNat 64 lp.segStart + jnBv).toNat =
                            profLoopNextIdx lp.segStart lp.segCount jBv.toNat := by
                          unfold profLoopNextIdx
                          rw [bv64_add_toNat_pp (by split at hJnN <;> omega), hstN, hJnN]
                        have hSnLt : (BitVec.ofNat 64 lp.segStart + jnBv).toNat < segs.length := by
                          rw [hSnAddN]; unfold profLoopNextIdx; split <;> omega
                        have hSnLt' : profLoopNextIdx lp.segStart lp.segCount jBv.toNat <
                            segs.length := by rwa [hSnAddN] at hSnLt
                        let nextS := segs[profLoopNextIdx lp.segStart lp.segCount jBv.toNat]'hSnLt'
                        have hNextD :
                            segs.getD (profLoopNextIdx lp.segStart lp.segCount jBv.toNat) default =
                            nextS := list_getD_eq_pp segs _ hSnLt'
                        have hNextRo : ProfSegRoAt
                            (segsPtr + (BitVec.ofNat 64 lp.segStart + jnBv) * (64 : BitVec 64))
                            nextS m := by
                          have h := segRoArr_at_bv_pp hSegArr
                            (BitVec.ofNat 64 lp.segStart + jnBv) hSnLt
                          simpa only [nextS, hSnAddN] using h
                        rcases hCurRo with ⟨hkC64, hx0Cr, hy0Cr, hx1Cr, hy1Cr, _, _, _,
                          lkC, lx0C, ly0C, lx1C, ly1C, _, _, _⟩
                        rcases hNextRo with ⟨_, hnx0r, hny0r, _, _, _, _, _,
                          _, lnx0, lny0, _, _, _, _, _⟩
                        have hkCN := bv64_ofNat_toNat_pp hkC64
                        sym =>
                          ftactic => apply wp_load64_pp lx0C
                          fsteps_nogrp; ftactic => apply wp_load64_pp ly0C
                          fsteps_nogrp; ftactic => apply wp_load64_pp lx1C
                          fsteps_nogrp; ftactic => apply wp_load64_pp ly1C
                          fsteps_nogrp; ftactic => apply wp_load64_pp lnx0
                          fsteps_nogrp
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hne : curS.x1 ≠ nextS.x0 := fun heq =>
                                (by assumption : BitVec.ofInt 64 curS.x1 ≠ BitVec.ofInt 64 nextS.x0)
                                  ((bv64_ofInt_eq_iff_pp hx1Cr hnx0r).mpr heq)
                              exact fail6_iff_pp fun h =>
                                hne (by
                                  rw [← hCurD, ← hNextD]
                                  exact (h.2.2.2.2.2.2.1 jBv.toNat hjLt).2.1)
                          ftactic =>
                            have hx1Eq := (bv64_ofInt_eq_iff_pp hx1Cr hnx0r).mp (by assumption)
                            sym =>
                              ftactic => apply wp_load64_pp lny0
                              fsteps_nogrp
                              · ftactic => exact Or.inr rfl
                              · ftactic =>
                                  have hne : curS.y1 ≠ nextS.y0 := fun heq =>
                                    (by assumption :
                                      BitVec.ofInt 64 curS.y1 ≠ BitVec.ofInt 64 nextS.y0)
                                      ((bv64_ofInt_eq_iff_pp hy1Cr hny0r).mpr heq)
                                  exact fail6_iff_pp fun h =>
                                    hne (by
                                      rw [← hCurD, ← hNextD]
                                      exact (h.2.2.2.2.2.2.1 jBv.toNat hjLt).2.2)
                              ftactic =>
                                have hy1Eq := (bv64_ofInt_eq_iff_pp hy1Cr hny0r).mp (by assumption)
                                apply wp_join_group (ts := [i64])
                                  (P := fun (ha', ()) m2 => m = m2 ∧
                                    ha' = (if profLoopHasArcPrefix segs lp.segStart
                                      (jBv.toNat + 1) then 1#64 else 0#64))
                                · rintro _Ja ⟨ha', ⟨⟩⟩ m2 ⟨rfl, hArc'⟩
                                  apply wp_join_group (ts := [i64])
                                    (P := fun (hp', ()) m3 => m = m3 ∧
                                      hp' = (if profLoopHasPosRPrefix segs lp.segStart
                                        (jBv.toNat + 1) then 1#64 else 0#64))
                                  · rintro _Jp ⟨hp', ⟨⟩⟩ m3 ⟨rfl, hPos'⟩
                                    sym =>
                                      fsteps
                                      · ftactic => omega
                                      · ftactic =>
                                          refine ⟨rfl, by omega, by rw [hj1N]; exact hArc',
                                            by rw [hj1N]; exact hPos', ?_, ?_⟩
                                          · rw [hj1N, hAreaEq,
                                              show profLoopArea2Prefix segs lp.segStart
                                                  (jBv.toNat + 1) =
                                                profLoopArea2Prefix segs lp.segStart jBv.toNat +
                                                (curS.x0 * curS.y1 - curS.x1 * curS.y0) by
                                                simp only [profLoopArea2Prefix, hCurD]]
                                            rw [bv64_ofInt_mul_pp, bv64_ofInt_mul_pp,
                                                bv64_ofInt_sub_pp, bv64_ofInt_add_pp]
                                          · intro k hk
                                            by_cases hkeq : k = jBv.toNat
                                            · subst hkeq; rw [hCurD, hNextD]
                                              exact ⟨hCurWf, hx1Eq, hy1Eq⟩
                                            · exact hPreOk k (by omega)
                                  · intro Jp hJp; sym =>
                                      fsteps
                                      · ftactic =>
                                          have hgt := (bv64_ofInt_slt_true_iff_pp h0r hx0Cr).mp
                                            (by assumption)
                                          exact ⟨rfl, by
                                            unfold profLoopHasPosRPrefix; rw [hCurD]; simp [hgt]⟩
                                      · ftactic =>
                                          have hle := (bv64_ofInt_slt_false_iff_pp h0r hx0Cr).mp
                                            (by assumption)
                                          exact ⟨rfl, by unfold profLoopHasPosRPrefix
                                                         rw [hCurD, hPosEq]
                                                         simp [show ¬ (0 < curS.x0) by omega]⟩
                                · intro Ja hJa; sym =>
                                    fsteps_nogrp; ftactic => apply wp_load64_pp lkC
                                    fsteps
                                    · ftactic =>
                                        have hne0 : curS.kind ≠ 0 := fun h =>
                                          (by assumption : BitVec.ofNat 64 curS.kind ≠ 0#64)
                                            (by simp [h])
                                        exact ⟨rfl, by
                                          unfold profLoopHasArcPrefix; rw [hCurD]; simp [hne0]⟩
                                    · ftactic =>
                                        have hk0 : curS.kind = 0 := by
                                          have h := congrArg BitVec.toNat
                                            (by assumption : BitVec.ofNat 64 curS.kind = 0#64)
                                          rwa [hkCN] at h
                                        exact ⟨rfl, by unfold profLoopHasArcPrefix
                                                       rw [hCurD, hArcEq]; simp [hk0]⟩
                      · intro J hJ; sym =>
                          fsteps
                          · ftactic =>
                              have heq : jBv.toNat + 1 = lp.segCount := by
                                have h := congrArg BitVec.toNat (by assumption :
                                  jBv + (1 : BitVec 64) = BitVec.ofNat 64 lp.segCount)
                                rwa [hj1N, hcntN] at h
                              exact ⟨rfl, by simp [heq]⟩
                          · ftactic =>
                              have hne : jBv.toNat + 1 ≠ lp.segCount := fun h =>
                                (by assumption :
                                  jBv + (1 : BitVec 64) ≠ BitVec.ofNat 64 lp.segCount)
                                  (BitVec.eq_of_toNat_eq (by rw [hj1N, hcntN, h]))
                              exact ⟨rfl, by rw [hj1N]; simp [hne]⟩
              · ftactic =>
                  have hjEnd : jBv.toNat = lp.segCount := by omega
                  rw [hjEnd] at hArcEq hPosEq hAreaEq hPreOk
                  have hAreaBnd := profLoopArea2Prefix_bounds segs lp.segStart lp.segCount
                    fun k hk =>
                      let w := (hPreOk k hk).1
                      ⟨w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1⟩
                  have hAreaR :
                      profProdInI64Range (profLoopArea2 segs lp.segStart lp.segCount) := by
                    unfold profProdInI64Range profLoopArea2 profCoordBound profMaxSegs at *
                    have hle : lp.segCount ≤ 65536 := by omega
                    have hm1 : (lp.segCount : Int) * (2 * 262144 * 262144) ≤
                        65536 * (2 * 262144 * 262144) :=
                      Int.mul_le_mul_of_nonneg_right (by omega) (by decide)
                    omega
                  have hAreaEq' : area2Bv =
                      BitVec.ofInt 64 (profLoopArea2 segs lp.segStart lp.segCount) := hAreaEq
                  rw [hAreaEq']
                  apply wp_join_group (ts := [])
                    (P := fun () m1 => m = m1 ∧
                      (profLoopHasArc segs lp.segStart lp.segCount = false →
                        3 ≤ lp.segCount ∧
                        (lp.isHole = 0 → 0 < profLoopArea2 segs lp.segStart lp.segCount) ∧
                        (lp.isHole = 1 → profLoopArea2 segs lp.segStart lp.segCount < 0)))
                  · rintro _J1 ⟨⟩ m1 ⟨rfl, hPolyOk⟩
                    apply wp_join_group (ts := [])
                      (P := fun () m2 => m = m2 ∧
                        (isRevBv.toNat = 1 → profLoopHasPosR segs lp.segStart lp.segCount = true))
                    · rintro _J2 ⟨⟩ m2 ⟨rfl, hRevPosOk⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inl rfl
                        · ftactic =>
                            exact ⟨fun _ => ⟨hRevLe, hLenLe, hHoleLe, hCntGe2, hStLe, hCntLe,
                              hPreOk, hPolyOk, hRevPosOk⟩, fun _ => rfl⟩
                    · intro J2 hJ2; sym =>
                        fsteps
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            have hR1 : isRevBv.toNat = 1 :=
                              congrArg BitVec.toNat (by assumption : isRevBv = 1#64)
                            have hPos0 : profLoopHasPosR segs lp.segStart lp.segCount = false := by
                              unfold profLoopHasPosR
                              cases hb : profLoopHasPosRPrefix segs lp.segStart lp.segCount
                              · rfl
                              · exfalso; rw [hb] at hPosEq; simp at hPosEq
                                exact absurd (hPosEq.symm.trans (by assumption : hasPosRBv = 0#64))
                                  (by decide)
                            exact fail6_iff_pp fun h => by
                              have := h.2.2.2.2.2.2.2.2 hR1
                              rw [hPos0] at this; exact Bool.false_ne_true this
                        · ftactic =>
                            have hPos1 : profLoopHasPosR segs lp.segStart lp.segCount = true := by
                              unfold profLoopHasPosR
                              cases hb : profLoopHasPosRPrefix segs lp.segStart lp.segCount
                              · exfalso; rw [hb] at hPosEq; simp at hPosEq
                                exact (by assumption : hasPosRBv ≠ 0#64) hPosEq
                              · rfl
                            exact ⟨rfl, fun _ => hPos1⟩
                        · ftactic =>
                            have hne1 : isRevBv.toNat ≠ 1 := fun h =>
                              (by assumption : isRevBv ≠ 1#64) (BitVec.eq_of_toNat_eq h)
                            exact ⟨rfl, fun h => absurd h hne1⟩
                  · intro J1 hJ1
                    have hNoArcOf : hasArcBv = 0#64 →
                        profLoopHasArc segs lp.segStart lp.segCount = false := fun hz => by
                      unfold profLoopHasArc
                      cases hb : profLoopHasArcPrefix segs lp.segStart lp.segCount
                      · rfl
                      · rw [hb] at hArcEq; simp at hArcEq
                        exact absurd (hArcEq.symm.trans hz) (by decide)
                    have hH0Of : BitVec.ofNat 64 lp.isHole = 0#64 → lp.isHole = 0 :=
                      bv64_eq_nat_pp hhole64 (by decide)
                    have hH1Of : BitVec.ofNat 64 lp.isHole ≠ 0#64 → lp.isHole = 1 :=
                      fun hne => by have : lp.isHole ≠ 0 := fun h => hne (by simp [h]); omega
                    sym =>
                      fsteps
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          exact fail6_iff_pp fun h => by
                            have := (h.2.2.2.2.2.2.2.1 (hNoArcOf (by assumption))).1; omega
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hle := (bv64_ofInt_sle_true_iff_pp hAreaR h0r).mp (by assumption)
                          exact fail6_iff_pp fun h => by
                            have := (h.2.2.2.2.2.2.2.1 (hNoArcOf (by assumption))).2.1
                              (hH0Of (by assumption)); omega
                      · ftactic =>
                          have hH0 := hH0Of (by assumption)
                          have hgt := (bv64_ofInt_sle_false_iff_pp hAreaR h0r).mp (by assumption)
                          exact ⟨rfl, fun _ => ⟨by omega, fun _ => hgt, fun h1 => by omega⟩⟩
                      · ftactic => exact Or.inr rfl
                      · ftactic =>
                          have hge := (bv64_ofInt_sle_true_iff_pp h0r hAreaR).mp (by assumption)
                          exact fail6_iff_pp fun h => by
                            have := (h.2.2.2.2.2.2.2.1 (hNoArcOf (by assumption))).2.2
                              (hH1Of (by assumption)); omega
                      · ftactic =>
                          have hH1 := hH1Of (by assumption)
                          have hlt := (bv64_ofInt_sle_false_iff_pp h0r hAreaR).mp (by assumption)
                          exact ⟨rfl, fun _ => ⟨by omega, fun h0 => by omega, fun _ => hlt⟩⟩
                      · ftactic =>
                          have hArc1 : profLoopHasArc segs lp.segStart lp.segCount = true := by
                            unfold profLoopHasArc
                            cases hb : profLoopHasArcPrefix segs lp.segStart lp.segCount
                            · exfalso; rw [hb] at hArcEq; simp at hArcEq
                              exact (by assumption : hasArcBv ≠ 0#64) hArcEq
                            · rfl
                          exact ⟨rfl, fun hf => absurd (hf.symm.trans hArc1) Bool.false_ne_true⟩
#assert_std3 brep_prof_check_loop_2d_wp
public theorem brep_prof_check_profile_2d_wp (Γ : Env)
    (hCheckLoop : Γ.Has "brep_prof_check_loop_2d" brepProfCheckLoop2DSpec) :
    ∀ xs m Q X, brepProfCheckProfile2DSpec xs m Q X →
      Func.wp Γ brep_prof_check_profile_2d.body xs m Q X := by
  dsimp [brep_prof_check_profile_2d]
  rintro ⟨inpPtr, isRevBv, ⟨⟩⟩ m Q X ⟨loops, segs, hInpRo, hQ⟩
  obtain ⟨loopsPtr, segsPtr, llp, lnl, lsg, lns, hLoopArr, hSegArr⟩ := hInpRo
  have hNL64 := hLoopArr.1; have hNS64 := hSegArr.1
  have hNLN := bv64_ofNat_toNat_pp (by omega : loops.length < 2 ^ 64)
  have hNSN := bv64_ofNat_toNat_pp (by omega : segs.length < 2 ^ 64)
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  have h2N : BitVec.toNat (2 : BitVec 64) = 2 := rfl
  have hMaxN : BitVec.toNat (65536 : BitVec 64) = profMaxSegs := rfl
  unfold Func.wp brep_prof_check_profile_2d_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_pp fun h => by have := h.1; omega
    ftactic =>
      have hRevLe : isRevBv.toNat ≤ 1 := by omega
      sym =>
        ftactic => apply wp_load64_pp llp
        fsteps_nogrp; ftactic => apply wp_load64_pp lnl
        fsteps_nogrp; ftactic => apply wp_load64_pp lsg
        fsteps_nogrp; ftactic => apply wp_load64_pp lns
        fsteps_nogrp
        · ftactic => exact Or.inr rfl
        · ftactic =>
            have h0 : loops.length = 0 := bv64_eq_nat_pp (by omega) (by decide) (by assumption)
            exact fail6_iff_pp fun h => by have := h.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.2.2.1; omega
        · ftactic => exact Or.inr rfl
        · ftactic => exact fail6_iff_pp fun h => by have := h.2.2.2.2.1; omega
        ftactic =>
          have hNLPos : 1 ≤ loops.length := by
            have hne : loops.length ≠ 0 := fun h =>
              (by assumption : BitVec.ofNat 64 loops.length ≠ 0#64) (by simp [h])
            omega
          have hNLLe : loops.length ≤ profMaxSegs := by omega
          have hNSGe2 : 2 ≤ segs.length := by omega
          have hNSLe : segs.length ≤ profMaxSegs := by omega
          floop_inv
            (inv := fun (curBv, lBv, ()) ml => ml = m ∧ lBv.toNat ≤ loops.length ∧
              curBv.toNat ≤ segs.length ∧
              profLoopsPartition (loops.take lBv.toNat) 0 curBv.toNat ∧
              ∀ k (hk : k < loops.length), k < lBv.toNat → let lp := loops[k]'hk
                (k = 0 → lp.isHole = 0) ∧ (0 < k → lp.isHole = 1) ∧
                ProfLoopWf isRevBv.toNat segs lp)
            (μ := fun (_, lBv, ()) => loops.length - lBv.toNat)
          · fjump; exact ⟨rfl, by omega, by omega, by rw [h0N]; rfl, fun _ _ hk => by omega⟩
          · rename_i hlLe hCurLe hPartPre hPreOk
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hlLt : lBv.toNat < loops.length := by omega
                  let curLp := loops[lBv.toNat]'hlLt
                  rcases loopRoArr_at_bv_pp hLoopArr lBv hlLt with
                    ⟨hst64, hcnt64, hhole64, _, lst, lcnt, lhole, _⟩
                  have hstN := bv64_ofNat_toNat_pp hst64
                  have hcntN := bv64_ofNat_toNat_pp hcnt64
                  have hholeN := bv64_ofNat_toNat_pp hhole64
                  sym =>
                    ftactic => apply wp_load64_pp lst
                    fsteps_nogrp; ftactic => apply wp_load64_pp lcnt
                    fsteps_nogrp; ftactic => apply wp_load64_pp lhole
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        have hne : curLp.segStart ≠ curBv.toNat := fun heq =>
                          (by assumption : BitVec.ofNat 64 curLp.segStart ≠ curBv)
                            (BitVec.eq_of_toNat_eq (by rw [hstN, heq]))
                        exact fail6_iff_pp fun h => hne (profLoopsPartition_unique_end
                          (loops.take lBv.toNat) 0 _ _ (profLoopsPartition_prefix_start loops 0
                            segs.length lBv.toNat hlLt h.2.2.2.2.2.1) hPartPre)
                    ftactic =>
                      have hStEq : curLp.segStart = curBv.toNat :=
                        bv64_eq_bv_nat_pp hst64 (by assumption)
                      apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧
                        (lBv.toNat = 0 → curLp.isHole = 0) ∧ (0 < lBv.toNat → curLp.isHole = 1))
                      rotate_left
                      · intro Jh hJh; sym =>
                          fsteps
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hl0 : lBv.toNat = 0 :=
                                congrArg BitVec.toNat (by assumption : lBv = 0#64)
                              have hne : curLp.isHole ≠ 0 := fun h =>
                                (by assumption : BitVec.ofNat 64 curLp.isHole ≠ 0#64) (by simp [h])
                              exact fail6_iff_pp fun h => hne ((h.2.2.2.2.2.2 lBv.toNat hlLt).1 hl0)
                          · ftactic =>
                              have hh0 : curLp.isHole = 0 :=
                                bv64_eq_nat_pp hhole64 (by decide) (by assumption)
                              have hl0 : lBv.toNat = 0 :=
                                congrArg BitVec.toNat (by assumption : lBv = 0#64)
                              exact ⟨rfl, fun _ => hh0, fun hpos => by omega⟩
                          · ftactic => exact Or.inr rfl
                          · ftactic =>
                              have hlPos : 0 < lBv.toNat := by
                                have hne : lBv.toNat ≠ 0 := fun h =>
                                  (by assumption : lBv ≠ 0#64) (BitVec.eq_of_toNat_eq h)
                                omega
                              have hne : curLp.isHole ≠ 1 := fun h =>
                                (by assumption : BitVec.ofNat 64 curLp.isHole ≠ 1#64) (by simp [h])
                              exact fail6_iff_pp fun h =>
                                hne ((h.2.2.2.2.2.2 lBv.toNat hlLt).2.1 hlPos)
                          · ftactic =>
                              have hlPos : 0 < lBv.toNat := by
                                have hne : lBv.toNat ≠ 0 := fun h =>
                                  (by assumption : lBv ≠ 0#64) (BitVec.eq_of_toNat_eq h)
                                omega
                              have hh1 : curLp.isHole = 1 :=
                                bv64_eq_nat_pp hhole64 (by decide) (by assumption)
                              exact ⟨rfl, fun h0 => by omega, fun _ => hh1⟩
                      rintro _Jh ⟨⟩ m1 ⟨rfl, hHole0, hHole1⟩
                      apply wp_call_of_spec; apply hCheckLoop
                      dsimp only [vals, Arg.val, brepProfCheckLoop2DSpec]
                      refine ⟨segs, curLp, rfl, hSegArr, loopRoArr_at_bv_pp hLoopArr lBv hlLt,
                        fun rcLp _ hLpIff => ?_⟩
                      sym =>
                        fsteps_nogrp
                        · ftactic => exact Or.inr rfl
                        · ftactic =>
                            exact fail6_iff_pp fun h => (by assumption : rcLp ≠ 1#64)
                              (hLpIff.mpr (h.2.2.2.2.2.2 lBv.toNat hlLt).2.2)
                        · ftactic => have := bv64_add1_toNat_pp (x := lBv) (by omega); omega
                        · ftactic =>
                            have hCurWf : ProfLoopWf isRevBv.toNat segs curLp :=
                              hLpIff.mp (by assumption)
                            have hCntLeS := hCurWf.2.2.2.2.2.1
                            have hCurNextN : (curBv + BitVec.ofNat 64 curLp.segCount).toNat =
                                curBv.toNat + curLp.segCount := by
                              rw [bv64_add_toNat_pp (by dsimp only [curLp] at *; omega), hcntN]
                            have hl1N := bv64_add1_toNat_pp (x := lBv) (by omega)
                            refine ⟨rfl, by omega, by dsimp only [curLp] at *; omega, ?_,
                              fun k hk hkl => ?_⟩
                            · rw [hl1N, List.take_succ_eq_append_getElem hlLt, hCurNextN]
                              exact profLoopsPartition_append _ 0 curBv.toNat curLp hPartPre hStEq
                            · by_cases hkeq : k = lBv.toNat
                              · subst hkeq; exact ⟨hHole0, hHole1, hCurWf⟩
                              · exact hPreOk k hk (by omega)
              · ftactic => exact Or.inr rfl
              · ftactic =>
                  have hlEnd : lBv.toNat = loops.length := by omega
                  rw [hlEnd, List.take_length] at hPartPre
                  have hne : curBv.toNat ≠ segs.length := fun heq =>
                    (by assumption : curBv ≠ BitVec.ofNat 64 segs.length)
                      (BitVec.eq_of_toNat_eq (by rw [hNSN, heq]))
                  exact fail6_iff_pp fun h =>
                    hne (profLoopsPartition_unique_end loops 0 curBv.toNat segs.length
                      hPartPre h.2.2.2.2.2.1)
              · ftactic => exact Or.inl rfl
              · ftactic =>
                  have hlEnd : lBv.toNat = loops.length := by omega
                  rw [hlEnd, List.take_length] at hPartPre
                  have hEq : curBv.toNat = segs.length :=
                    (bv64_eq_bv_nat_pp (by omega) (by assumption : curBv = _).symm).symm
                  rw [hEq] at hPartPre
                  exact ⟨fun _ => ⟨hRevLe, hNLPos, hNLLe, hNSGe2, hNSLe, hPartPre,
                    fun k hk => hPreOk k hk (by omega)⟩, fun _ => rfl⟩
#assert_std3 brep_prof_check_profile_2d_wp
#assert_std3 bv64_add_toNat_pp
#assert_std3 profSegRoArr_lift_eq
#assert_std3 profLoopRoArr_lift_eq
#assert_std3 profInputRo_lift_eq
#assert_std3 profExtrudeParamsRo_lift_eq
#assert_std3 profRevolveParamsRo_lift_eq
#assert_std3 profOutBufsRo_lift_eq
#assert_std3 profPackOriginTag_bv64
#assert_std3 wp_load64_pp
#assert_std3 wp_store64_pp
#assert_std3 bv64_ofNat_toNat_pp
#assert_std3 bv64_add1_toNat_pp
#assert_std3 bv64_mul64_pp
#assert_std3 bv64_mul32_pp
#assert_std3 bv64_ofInt_toInt_pp
#assert_std3 bv64_ofInt_eq_iff_pp
#assert_std3 bv64_ofInt_eq_zero_iff_pp
#assert_std3 bv64_ofInt_slt_true_iff_pp
#assert_std3 bv64_ofInt_slt_false_iff_pp
#assert_std3 bv64_ofInt_sle_true_iff_pp
#assert_std3 bv64_ofInt_sle_false_iff_pp
#assert_std3 bv64_neg_ofInt_pp
#assert_std3 bv64_ofInt_mul_pp
#assert_std3 bv64_ofInt_add_pp
#assert_std3 bv64_ofInt_sub_pp
#assert_std3 bv64_coord_ok_pp
#assert_std3 bv64_coord_fail_pp
#assert_std3 bv64_or_eq_zero_iff_pp
#assert_std3 fail6_iff_pp
#assert_std3 array64_four_eq_pp
#assert_std3 array64_eight_eq_pp
#assert_std3 sep_eq_to_pred_pp
#assert_std3 loadVal_sep_right_pp
#assert_std3 segRoArr_at_bv_pp
#assert_std3 loopRoArr_at_bv_pp
/-! ## 9. `brep_prof_revolve_loop_he_span_wp` (`12a`) & `brep_prof_check_shell_watertight_wp` -/
public structure OpaqueProp (P : Prop) : Prop where val : P
public theorem brep_prof_revolve_loop_he_span_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveLoopHeSpanSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_loop_he_span.body xs m Q X := by
  dsimp [brep_prof_revolve_loop_he_span]
  rintro ⟨segsPtr, stBv, cntBv, nSecBv, ⟨⟩⟩ m Q X ⟨segs, hMax, hBnd, hnSec, hSegArr, hQ⟩
  unfold profMaxSegs at hMax
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  unfold Func.wp brep_prof_revolve_loop_he_span_body
  sym =>
    fsteps_nogrp
    ftactic =>
      floop_inv
        (inv := fun (spanBv, pjBv, ()) ml =>
          ml = m ∧ pjBv.toNat ≤ cntBv.toNat ∧
          spanBv = BitVec.ofNat 64
            (profRevHePrefix nSecBv.toNat segs (stBv.toNat + pjBv.toNat) -
             profRevHePrefix nSecBv.toNat segs stBv.toNat))
        (μ := fun (_, pjBv, ()) => cntBv.toNat - pjBv.toNat)
      · fjump; exact ⟨rfl, by omega, by rw [h0N, Nat.add_zero, Nat.sub_self]; rfl⟩
      · rename_i hpjLe hSpanEq
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hpjLt : pjBv.toNat < cntBv.toNat := by omega
              have hSAddN := bv64_add_toNat_pp (a := stBv) (b := pjBv) (by omega)
              have hSLt : stBv.toNat + pjBv.toNat < segs.length := by omega
              let curS := segs[stBv.toNat + pjBv.toNat]'hSLt
              have hCurD : segs.getD (stBv.toNat + pjBv.toNat) default = curS :=
                list_getD_eq_pp segs _ hSLt
              have hCurRo : ProfSegRoAt (segsPtr + (stBv + pjBv) * (64 : BitVec 64)) curS m := by
                have h := segRoArr_at_bv_pp hSegArr (stBv + pjBv) (by omega)
                simpa only [curS, hSAddN] using h
              rcases hCurRo with ⟨_, hx0r, _, hx1r, _, _, _, _, _, lx0, _, lx1, _, _, _, _⟩
              have hpj1N := bv64_add1_toNat_pp (x := pjBv) (by omega)
              have hMono : profRevHePrefix nSecBv.toNat segs stBv.toNat ≤
                  profRevHePrefix nSecBv.toNat segs (stBv.toNat + pjBv.toNat) := by
                generalize pjBv.toNat = k; induction k with
                | zero => simp
                | succ n ihn =>
                  rw [show stBv.toNat + (n + 1) = (stBv.toNat + n) + 1 by omega]
                  simp only [profRevHePrefix]; omega
              sym =>
                ftactic => apply wp_load64_pp lx0
                fsteps_nogrp; ftactic => apply wp_load64_pp lx1
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (sp', ()) m1 => m = m1 ∧
                      sp' = BitVec.ofNat 64
                        (profRevHePrefix nSecBv.toNat segs (stBv.toNat + (pjBv.toNat + 1)) -
                         profRevHePrefix nSecBv.toNat segs stBv.toNat))
                  · rintro _Js ⟨sp', ⟨⟩⟩ m1 ⟨rfl, hSp'⟩
                    sym =>
                      fsteps
                      · ftactic => omega
                      · ftactic => exact ⟨rfl, by omega, by rw [hpj1N]; exact hSp'⟩
                  · intro Js hJs; sym =>
                      fsteps_nogrp
                      · ftactic =>
                          have hNe0 : ¬ (curS.x0 = 0 ∧ curS.x1 = 0) := fun ⟨h0, h1⟩ =>
                            (by assumption :
                              (BitVec.ofInt 64 curS.x0 ||| BitVec.ofInt 64 curS.x1) ≠ 0#64)
                              ((bv64_or_eq_zero_iff_pp _ _).mpr
                                ⟨(bv64_ofInt_eq_zero_iff_pp hx0r).mpr h0,
                                 (bv64_ofInt_eq_zero_iff_pp hx1r).mpr h1⟩)
                          apply wp_join_group (ts := [i64])
                            (P := fun (phcBv, ()) m1 => m = m1 ∧
                              phcBv = BitVec.ofNat 64 (profRevSegHeCnt curS))
                          · rintro _Jc ⟨phcBv, ⟨⟩⟩ m1 ⟨rfl, rfl⟩
                            sym => fsteps; ftactic =>
                              refine ⟨rfl, ?_⟩
                              rw [hSpanEq, bv64_bv_mul, bv64_add_eq_ofNat_pp]; congr 1
                              rw [show stBv.toNat + (pjBv.toNat + 1) =
                                (stBv.toNat + pjBv.toNat) + 1 by omega]
                              simp only [profRevHePrefix, hCurD]; omega
                          · intro Jc hJc; sym =>
                              fsteps
                              · ftactic =>
                                  have h0 := (bv64_ofInt_eq_zero_iff_pp hx0r).mp (by assumption)
                                  have hn1 : curS.x1 ≠ 0 := fun h1 => hNe0 ⟨h0, h1⟩
                                  exact ⟨rfl, by unfold profRevSegHeCnt; simp [h0, hn1]⟩
                              · ftactic =>
                                  have h1 := (bv64_ofInt_eq_zero_iff_pp hx1r).mp (by assumption)
                                  have hn0 : curS.x0 ≠ 0 := fun h0 => hNe0 ⟨h0, h1⟩
                                  exact ⟨rfl, by unfold profRevSegHeCnt; simp [hn0, h1]⟩
                              · ftactic =>
                                  have hn0 : curS.x0 ≠ 0 := fun h =>
                                    (by assumption : BitVec.ofInt 64 curS.x0 ≠ 0#64)
                                      ((bv64_ofInt_eq_zero_iff_pp hx0r).mpr h)
                                  have hn1 : curS.x1 ≠ 0 := fun h =>
                                    (by assumption : BitVec.ofInt 64 curS.x1 ≠ 0#64)
                                      ((bv64_ofInt_eq_zero_iff_pp hx1r).mpr h)
                                  exact ⟨rfl, by unfold profRevSegHeCnt; simp [hn0, hn1]⟩
                      · ftactic =>
                          have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp (BitVec.ofInt 64 curS.x0)
                            (BitVec.ofInt 64 curS.x1)).mp (by assumption)
                          have hx0z := (bv64_ofInt_eq_zero_iff_pp hx0r).mp h0b
                          have hx1z := (bv64_ofInt_eq_zero_iff_pp hx1r).mp h1b
                          sym => fsteps; ftactic =>
                            refine ⟨rfl, ?_⟩; rw [hSpanEq]; congr 1
                            rw [show stBv.toNat + (pjBv.toNat + 1) =
                                (stBv.toNat + pjBv.toNat) + 1 by omega]
                            simp only [profRevHePrefix, hCurD, profRevSegHeCnt, hx0z, hx1z,
                              and_self, ite_true, Nat.mul_zero, Nat.add_zero]
          · ftactic =>
              have hpjEnd : pjBv.toNat = cntBv.toNat := by omega
              rw [hpjEnd] at hSpanEq; rw [hSpanEq]; exact hQ
public theorem brep_prof_check_shell_watertight_wp (Γ : Env) :
    ∀ xs m Q X, brepProfCheckShellWatertightSpec xs m Q X →
      Func.wp Γ brep_prof_check_shell_watertight.body xs m Q X := by
  dsimp [brep_prof_check_shell_watertight]
  rintro ⟨hesPtr, nHesBv, nVertsBv, nFacesBv, ⟨⟩⟩ m Q X ⟨hes, hnEq, hHeArr, hQ⟩
  subst hnEq; have hLen64 := hHeArr.1
  have hLenN := bv64_ofNat_toNat_pp (by omega : hes.length < 2 ^ 64)
  have hMaxH : BitVec.toNat (2097152 : BitVec 64) = 32 * profMaxSegs := rfl
  have h0N : BitVec.toNat (0 : BitVec 64) = 0 := rfl
  have h1N : BitVec.toNat (1 : BitVec 64) = 1 := rfl
  unfold Func.wp brep_prof_check_shell_watertight_body
  sym =>
    fsteps_nogrp
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : hes.length = 0 := bv64_eq_nat_pp (by omega) (by decide) (by assumption)
        exact fail6_iff_pp fun h => by have := h.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic => exact fail6_iff_pp fun h => by have := h.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have hOdd : hes.length % 2 ≠ 0 := fun hEv =>
          (by assumption : (BitVec.ofNat 64 hes.length &&& (1 : BitVec 64)) ≠ 0#64)
            (BitVec.eq_of_toNat_eq (by
              rw [BitVec.toNat_and, hLenN, h1N, Nat.and_two_pow_sub_one_eq_mod _ 1, hEv]; rfl))
        exact fail6_iff_pp fun h => hOdd h.2.2.1
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nVertsBv.toNat = 0 := congrArg BitVec.toNat (by assumption : nVertsBv = 0#64)
        exact fail6_iff_pp fun h => by have := h.2.2.2.1; omega
    · ftactic => exact Or.inr rfl
    · ftactic =>
        have h0 : nFacesBv.toNat = 0 := congrArg BitVec.toNat (by assumption : nFacesBv = 0#64)
        exact fail6_iff_pp fun h => by have := h.2.2.2.2.1; omega
    ftactic =>
      have hHPos : 0 < hes.length := by
        have hne : hes.length ≠ 0 := fun h =>
          (by assumption : BitVec.ofNat 64 hes.length ≠ 0#64) (by simp [h])
        omega
      have hHLe : hes.length ≤ 32 * profMaxSegs := by omega
      have hHEv : hes.length % 2 = 0 := by
        have h := congrArg BitVec.toNat
          (by assumption : (BitVec.ofNat 64 hes.length &&& (1 : BitVec 64)) = 0#64)
        rwa [BitVec.toNat_and, hLenN, h1N, Nat.and_two_pow_sub_one_eq_mod _ 1] at h
      have hVPos : 0 < nVertsBv.toNat := by
        have hne : nVertsBv.toNat ≠ 0 := fun h =>
          (by assumption : nVertsBv ≠ 0#64) (BitVec.eq_of_toNat_eq h)
        omega
      have hFPos : 0 < nFacesBv.toNat := by
        have hne : nFacesBv.toNat ≠ 0 := fun h =>
          (by assumption : nFacesBv ≠ 0#64) (BitVec.eq_of_toNat_eq h)
        omega
      floop_inv
        (inv := fun (iBv, ()) ml => ml = m ∧ iBv.toNat ≤ hes.length ∧
          OpaqueProp (∀ j (hj : j < hes.length), j < iBv.toNat → let e := hes[j]'hj
            e.v0 < nVertsBv.toNat ∧ e.v1 < nVertsBv.toNat ∧ e.v0 ≠ e.v1 ∧
            e.face < nFacesBv.toNat ∧ e.twin < hes.length ∧ e.twin ≠ j ∧
            e.next < hes.length ∧ e.next ≠ j ∧ e.prev < hes.length ∧ e.prev ≠ j ∧
            (hes.getD e.twin default).twin = j ∧ (hes.getD e.twin default).v0 = e.v1 ∧
            (hes.getD e.twin default).v1 = e.v0 ∧ (hes.getD e.next default).prev = j ∧
            (hes.getD e.prev default).next = j ∧ (hes.getD e.next default).v0 = e.v1 ∧
            (hes.getD e.next default).face = e.face))
        (μ := fun (iBv, ()) => hes.length - iBv.toNat)
      · fjump; exact ⟨rfl, by omega, ⟨fun _ _ hj => by omega⟩⟩
      · rename_i hiLe hPreOk
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hiLt : iBv.toNat < hes.length := by omega
              let e := hes[iBv.toNat]'hiLt
              rcases heRoArr_at_bv_pp hHeArr iBv hiLt with
                ⟨hv064, hv164, htw64, hnx64, hpv64, hfa64, _, _, lv0, lv1, ltw, lnx, lpv, lfa, _, _⟩
              have hv0N := bv64_ofNat_toNat_pp hv064; have hv1N := bv64_ofNat_toNat_pp hv164
              have htwN := bv64_ofNat_toNat_pp htw64; have hnxN := bv64_ofNat_toNat_pp hnx64
              have hpvN := bv64_ofNat_toNat_pp hpv64; have hfaN := bv64_ofNat_toNat_pp hfa64
              sym =>
                ftactic => apply wp_load64_pp lv0
                fsteps_nogrp; ftactic => apply wp_load64_pp lv1
                fsteps_nogrp; ftactic => apply wp_load64_pp ltw
                fsteps_nogrp; ftactic => apply wp_load64_pp lnx
                fsteps_nogrp; ftactic => apply wp_load64_pp lpv
                fsteps_nogrp; ftactic => apply wp_load64_pp lfa
                fsteps_nogrp
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h => by have := (h.2.2.2.2.2 iBv.toNat hiLt).1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h => by have := (h.2.2.2.2.2 iBv.toNat hiLt).2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic => exact fail6_iff_pp fun h =>
                    (h.2.2.2.2.2 iBv.toNat hiLt).2.2.1 (bv64_eq_nat_pp hv064 hv164 (by assumption))
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h => by
                      have := (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h => by
                      have := (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h =>
                      (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.1
                        (bv64_eq_bv_nat_pp htw64 (by assumption))
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h => by
                      have := (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h =>
                      (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.1
                        (bv64_eq_bv_nat_pp hnx64 (by assumption))
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h => by
                      have := (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.1; omega
                · ftactic => exact Or.inr rfl
                · ftactic =>
                    exact fail6_iff_pp fun h =>
                      (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.1
                        (bv64_eq_bv_nat_pp hpv64 (by assumption))
                ftactic =>
                  have hv0Lt : e.v0 < nVertsBv.toNat := by dsimp only [e]; omega
                  have hv1Lt : e.v1 < nVertsBv.toNat := by dsimp only [e]; omega
                  have hfaLt : e.face < nFacesBv.toNat := by dsimp only [e]; omega
                  have htwLt : e.twin < hes.length := by dsimp only [e]; omega
                  have hnxLt : e.next < hes.length := by dsimp only [e]; omega
                  have hpvLt : e.prev < hes.length := by dsimp only [e]; omega
                  have hvNe : e.v0 ≠ e.v1 := fun h =>
                    (by assumption : BitVec.ofNat 64 e.v0 ≠ BitVec.ofNat 64 e.v1) (by rw [h])
                  have htwNe : e.twin ≠ iBv.toNat := fun h =>
                    (by assumption : BitVec.ofNat 64 e.twin ≠ iBv)
                      (BitVec.eq_of_toNat_eq (by rw [htwN, h]))
                  have hnxNe : e.next ≠ iBv.toNat := fun h =>
                    (by assumption : BitVec.ofNat 64 e.next ≠ iBv)
                      (BitVec.eq_of_toNat_eq (by rw [hnxN, h]))
                  have hpvNe : e.prev ≠ iBv.toNat := fun h =>
                    (by assumption : BitVec.ofNat 64 e.prev ≠ iBv)
                      (BitVec.eq_of_toNat_eq (by rw [hpvN, h]))
                  let etw := hes[e.twin]'htwLt; let enx := hes[e.next]'hnxLt
                  let epv := hes[e.prev]'hpvLt
                  have htwD : hes.getD e.twin default = etw := list_getD_eq_pp hes _ htwLt
                  have hnxD : hes.getD e.next default = enx := list_getD_eq_pp hes _ hnxLt
                  have hpvD : hes.getD e.prev default = epv := list_getD_eq_pp hes _ hpvLt
                  have htwRo :
                      ProfHeRoAt (hesPtr + BitVec.ofNat 64 e.twin * (64 : BitVec 64)) etw m := by
                    simpa only [etw, e, htwN] using heRoArr_at_bv_pp hHeArr (BitVec.ofNat 64 e.twin)
                      (by dsimp only [e]; omega)
                  have hnxRo :
                      ProfHeRoAt (hesPtr + BitVec.ofNat 64 e.next * (64 : BitVec 64)) enx m := by
                    simpa only [enx, e, hnxN] using heRoArr_at_bv_pp hHeArr (BitVec.ofNat 64 e.next)
                      (by dsimp only [e]; omega)
                  have hpvRo :
                      ProfHeRoAt (hesPtr + BitVec.ofNat 64 e.prev * (64 : BitVec 64)) epv m := by
                    simpa only [epv, e, hpvN] using heRoArr_at_bv_pp hHeArr (BitVec.ofNat 64 e.prev)
                      (by dsimp only [e]; omega)
                  rcases htwRo with
                    ⟨htwV0, htwV1, htwTw, _, _, _, _, _, ltwV0, ltwV1, ltwTw, _, _, _, _, _⟩
                  rcases hnxRo with
                    ⟨hnxV0, _, _, _, hnxPv, hnxFa, _, _, lnxV0, _, _, _, lnxPv, lnxFa, _, _⟩
                  rcases hpvRo with ⟨_, _, _, hpvNx, _, _, _, _, _, _, _, lpvNx, _, _, _, _⟩
                  have htwTwN := bv64_ofNat_toNat_pp htwTw; have hnxPvN := bv64_ofNat_toNat_pp hnxPv
                  have hpvNxN := bv64_ofNat_toNat_pp hpvNx
                  clear lv0 lv1 ltw lnx lpv lfa hHeArr hv0N hv1N htwN hnxN hpvN hfaN
                  clear htw64 hnx64 hpv64
                  sym =>
                    ftactic => apply wp_load64_pp ltwTw
                    fsteps_nogrp; ftactic => apply wp_load64_pp ltwV0
                    fsteps_nogrp; ftactic => apply wp_load64_pp ltwV1
                    fsteps_nogrp; ftactic => apply wp_load64_pp lnxPv
                    fsteps_nogrp; ftactic => apply wp_load64_pp lpvNx
                    fsteps_nogrp; ftactic => apply wp_load64_pp lnxV0
                    fsteps_nogrp; ftactic => apply wp_load64_pp lnxFa
                    fsteps_nogrp
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h => (by assumption : BitVec.ofNat 64 etw.twin ≠ iBv)
                          (BitVec.eq_of_toNat_eq (by
                            rw [htwTwN, ← htwD]
                            exact (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.1))
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h =>
                          (by assumption : BitVec.ofNat 64 etw.v0 ≠ BitVec.ofNat 64 e.v1)
                          (by rw [← htwD, (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.1])
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h =>
                          (by assumption : BitVec.ofNat 64 etw.v1 ≠ BitVec.ofNat 64 e.v0)
                          (by rw [← htwD, (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.1])
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h => (by assumption : BitVec.ofNat 64 enx.prev ≠ iBv)
                          (BitVec.eq_of_toNat_eq (by
                            rw [hnxPvN, ← hnxD]
                            exact (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.1))
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h => (by assumption : BitVec.ofNat 64 epv.next ≠ iBv)
                          (BitVec.eq_of_toNat_eq (by
                            rw [hpvNxN, ← hpvD]
                            exact (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1))
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h =>
                          (by assumption : BitVec.ofNat 64 enx.v0 ≠ BitVec.ofNat 64 e.v1)
                          (by rw [← hnxD,
                            (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1])
                    · ftactic => exact Or.inr rfl
                    · ftactic =>
                        exact fail6_iff_pp fun h =>
                          (by assumption : BitVec.ofNat 64 enx.face ≠ BitVec.ofNat 64 e.face)
                          (by rw [← hnxD,
                            (h.2.2.2.2.2 iBv.toNat hiLt).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2])
                    · ftactic => have := bv64_add1_toNat_pp (x := iBv) (by omega); omega
                    · ftactic =>
                        have hi1N := bv64_add1_toNat_pp (x := iBv) (by omega)
                        refine ⟨rfl, by omega, ⟨fun j hj hji => ?_⟩⟩
                        by_cases hjeq : j = iBv.toNat
                        · subst hjeq; rw [htwD, hnxD, hpvD]
                          exact ⟨hv0Lt, hv1Lt, hvNe, hfaLt, htwLt, htwNe, hnxLt, hnxNe, hpvLt,
                            hpvNe, bv64_eq_bv_nat_pp htwTw (by assumption),
                            bv64_eq_nat_pp htwV0 hv164 (by assumption),
                            bv64_eq_nat_pp htwV1 hv064 (by assumption),
                            bv64_eq_bv_nat_pp hnxPv (by assumption),
                            bv64_eq_bv_nat_pp hpvNx (by assumption),
                            bv64_eq_nat_pp hnxV0 hv164 (by assumption),
                            bv64_eq_nat_pp hnxFa hfa64 (by assumption)⟩
                        · exact hPreOk.val j hj (by omega)
          · ftactic => exact Or.inl rfl
          · ftactic =>
              have hiEnd : iBv.toNat = hes.length := by omega
              exact ⟨fun _ => ⟨hHPos, hHLe, hHEv, hVPos, hFPos,
                fun j hj => hPreOk.val j hj (by omega)⟩, fun _ => rfl⟩
public theorem brep_prof_revolve_write_band_face_wp (Γ : Env) :
    ∀ xs m Q X, brepProfRevolveWriteBandFaceSpec xs m Q X →
      Func.wp Γ brep_prof_revolve_write_band_face.body xs m Q X := by
  dsimp [brep_prof_revolve_write_band_face]
  rintro ⟨facesPtr, fidBv, sfIdBv, hbaseBv, lidBv, skBv, ⟨⟩⟩ m Q X ⟨R, hm0, hQ⟩
  have hPackLt : profPackOriginTag profTagWall lidBv.toNat skBv.toNat < 2 ^ 64 := by
    unfold profPackOriginTag profTagWall
    have := Nat.mod_lt lidBv.toNat (Nat.two_pow_pos 24)
    have := Nat.mod_lt skBv.toNat (Nat.two_pow_pos 24); omega
  obtain ⟨f0, f1, f2, f3, hmF⟩ := face_store_raw (p := facesPtr + fidBv * (32 : BitVec 64))
    sfIdBv hbaseBv 1#64 (((2 : BitVec 64) <<< (48 : BitVec 64)) |||
      ((lidBv &&& (16777215 : BitVec 64)) <<< (24 : BitVec 64)) |||
      (skBv &&& (16777215 : BitVec 64)))
    ⟨sfIdBv.toNat, hbaseBv.toNat, 1, profPackOriginTag profTagWall lidBv.toNat skBv.toNat⟩
    ⟨sfIdBv.isLt, hbaseBv.isLt, by show 1 < 2 ^ 64; omega, hPackLt⟩
    (by rw [bv64_ofNat_toNat_eq_pp sfIdBv, bv64_ofNat_toNat_eq_pp hbaseBv]
        have hTag := profPackOriginTag_bv64 2 lidBv.toNat skBv.toNat (by omega) lidBv.isLt skBv.isLt
        rw [bv64_ofNat_toNat_eq_pp lidBv, bv64_ofNat_toNat_eq_pp skBv] at hTag
        exact congrArg (fun t => [sfIdBv, hbaseBv, 1#64, t]) hTag) hm0
  unfold Func.wp brep_prof_revolve_write_band_face_body
  fstep_store4 f0 f1 f2 f3 =>
  refine wp_let_mem hmF fun m1 hmF => ?_
  sym => fsteps_nogrp; ftactic => exact hmF
public theorem profLoop_jp_cases {jBv : BitVec 64} {cnt : Nat}
    (hcntN : (BitVec.ofNat 64 cnt).toNat = cnt) (hjLt : jBv.toNat < cnt) :
    (0 < jBv.toNat → (jBv - (1 : BitVec 64)).toNat =
      if jBv.toNat = 0 then cnt - 1 else jBv.toNat - 1) ∧
    (¬ 0 < jBv.toNat → (BitVec.ofNat 64 cnt - (1 : BitVec 64)).toNat =
      if jBv.toNat = 0 then cnt - 1 else jBv.toNat - 1) :=
  ⟨fun h => by rw [ite_eq_right_iff.mpr (fun _ => by omega)]
               exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 1 ≤ _; omega)),
   fun h => by rw [ite_eq_left_iff.mpr (fun _ => by omega)]
               have hS := BitVec.toNat_sub_of_le (x := BitVec.ofNat 64 cnt) (y := 1#64)
                 (BitVec.le_def.mpr (by change 1 ≤ _; rw [hcntN]; omega))
               rwa [hcntN] at hS⟩
public theorem profLoop_jn_cases {jBv : BitVec 64} {cnt : Nat}
    (hj1N : (jBv + (1 : BitVec 64)).toNat = jBv.toNat + 1)
    (hcntN : (BitVec.ofNat 64 cnt).toNat = cnt) :
    (jBv + (1 : BitVec 64) = BitVec.ofNat 64 cnt →
      (0 : BitVec 64).toNat = if jBv.toNat + 1 = cnt then 0 else jBv.toNat + 1) ∧
    (jBv + (1 : BitVec 64) ≠ BitVec.ofNat 64 cnt →
      (jBv + (1 : BitVec 64)).toNat = if jBv.toNat + 1 = cnt then 0 else jBv.toNat + 1) :=
  ⟨fun h => by have heq : jBv.toNat + 1 = cnt := by
                 have := congrArg BitVec.toNat h; rwa [hj1N, hcntN] at this
               simp only [heq, ite_true]; rfl,
   fun h => by have hne : jBv.toNat + 1 ≠ cnt := fun heq =>
                 h (BitVec.eq_of_toNat_eq (by rw [hj1N, hcntN, heq]))
               rw [hj1N]; simp only [hne, ite_false]⟩
public theorem profLoop_kind_arc {s : ProfSegModel}
    (hkN : (BitVec.ofNat 64 s.kind).toNat = s.kind) :
    (BitVec.ofNat 64 s.kind ≠ 0#64 →
      (1 : BitVec 64) = BitVec.ofNat 64 (if s.kind = 0 then 0 else profHeFlagArc)) ∧
    (BitVec.ofNat 64 s.kind = 0#64 →
      (0 : BitVec 64) = BitVec.ofNat 64 (if s.kind = 0 then 0 else profHeFlagArc)) :=
  ⟨fun h => by simp only [show s.kind ≠ 0 from fun hk0 => h (by simp [hk0]), ite_false]; rfl,
   fun h => by have hk0 : s.kind = 0 := by have := congrArg BitVec.toNat h; rwa [hkN] at this
               simp only [hk0, ite_true]; rfl⟩
public theorem profRevSegHeCnt_bv_0 {s : ProfSegModel} (hx0 : profProdInI64Range s.x0)
    (hx1 : profProdInI64Range s.x1) (h : (BitVec.ofInt 64 s.x0 ||| BitVec.ofInt 64 s.x1) = 0#64) :
    (0 : BitVec 64) = BitVec.ofNat 64 (profRevSegHeCnt s) := by
  have ⟨h0b, h1b⟩ := (bv64_or_eq_zero_iff_pp _ _).mp h
  unfold profRevSegHeCnt
  simp only [(bv64_ofInt_eq_zero_iff_pp hx0).mp h0b, (bv64_ofInt_eq_zero_iff_pp hx1).mp h1b,
    and_self, ite_true]; rfl
public theorem profRevSegHeCnt_bv_3l {s : ProfSegModel} (hx0 : profProdInI64Range s.x0)
    (hx1 : profProdInI64Range s.x1) (hne : (BitVec.ofInt 64 s.x0 ||| BitVec.ofInt 64 s.x1) ≠ 0#64)
    (h0b : BitVec.ofInt 64 s.x0 = 0#64) :
    (3 : BitVec 64) = BitVec.ofNat 64 (profRevSegHeCnt s) := by
  have hn1 : s.x1 ≠ 0 := fun h1 => hne ((bv64_or_eq_zero_iff_pp _ _).mpr
    ⟨h0b, (bv64_ofInt_eq_zero_iff_pp hx1).mpr h1⟩)
  unfold profRevSegHeCnt; simp only [(bv64_ofInt_eq_zero_iff_pp hx0).mp h0b, hn1, and_false,
    ite_false, true_or, ite_true]; rfl
public theorem profRevSegHeCnt_bv_3r {s : ProfSegModel} (hx0 : profProdInI64Range s.x0)
    (hx1 : profProdInI64Range s.x1) (hne : (BitVec.ofInt 64 s.x0 ||| BitVec.ofInt 64 s.x1) ≠ 0#64)
    (h1b : BitVec.ofInt 64 s.x1 = 0#64) :
    (3 : BitVec 64) = BitVec.ofNat 64 (profRevSegHeCnt s) := by
  have hn0 : s.x0 ≠ 0 := fun h0 => hne ((bv64_or_eq_zero_iff_pp _ _).mpr
    ⟨(bv64_ofInt_eq_zero_iff_pp hx0).mpr h0, h1b⟩)
  unfold profRevSegHeCnt; simp only [hn0, (bv64_ofInt_eq_zero_iff_pp hx1).mp h1b, false_and,
    ite_false, or_true, ite_true]; rfl
public theorem profRevSegHeCnt_bv_4 {s : ProfSegModel} (hx0 : profProdInI64Range s.x0)
    (hx1 : profProdInI64Range s.x1) (hn0b : BitVec.ofInt 64 s.x0 ≠ 0#64)
    (hn1b : BitVec.ofInt 64 s.x1 ≠ 0#64) :
    (4 : BitVec 64) = BitVec.ofNat 64 (profRevSegHeCnt s) := by
  unfold profRevSegHeCnt; simp only [show s.x0 ≠ 0 from fun h => hn0b ((bv64_ofInt_eq_zero_iff_pp
    hx0).mpr h), show s.x1 ≠ 0 from fun h => hn1b ((bv64_ofInt_eq_zero_iff_pp hx1).mpr h),
    and_self, or_self, ite_false]; rfl
public theorem capSeg_tw0_hc_dec (s : ProfSegModel) :
    (BitVec.ult 0#64 (BitVec.ofNat 64 (profRevSegHeCnt s)) = true → 0 < profRevSegHeCnt s) ∧
    (BitVec.ult 0#64 (BitVec.ofNat 64 (profRevSegHeCnt s)) = false → profRevSegHeCnt s = 0) := by
  have hlt := bv64_ofNat_toNat_pp (n := profRevSegHeCnt s) (by
    unfold profRevSegHeCnt; split <;> (try split) <;> omega)
  exact ⟨fun h => by have := of_decide_eq_true h; rwa [hlt] at this,
    fun h => by have := of_decide_eq_false h; rw [hlt] at this; change ¬ 0 < _ at this; omega⟩
public theorem band_originTag_mod (lid sk : Nat) :
    profPackOriginTag profTagWall (lid % 2 ^ 24) sk = profPackOriginTag profTagWall lid sk := by
  unfold profPackOriginTag; rw [Nat.mod_mod]
public theorem band_prev_next_ok {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {lp : ProfLoopModel} {j : Nat} (hLpWf : ProfLoopWf 1 segs lp) (hjLt : j < lp.segCount) :
    let s := lp.segStart + j; let sP := profLoopPrevIdx lp.segStart lp.segCount j
    let sN := profLoopNextIdx lp.segStart lp.segCount j; let nSec := profRevNumSectors rev
    ((segs.getD s default).x0 ≠ 0 →
      profRevSegHeCnt (segs.getD sP default) = (if (segs.getD sP default).x0 = 0 then 3 else 4) ∧
      (0 < j → profRevHePrefix nSec segs s =
        profRevHePrefix nSec segs sP + nSec * profRevSegHeCnt (segs.getD sP default)) ∧
      (j = 0 → profRevHePrefix nSec segs (lp.segStart + lp.segCount) =
        profRevHePrefix nSec segs sP + nSec * profRevSegHeCnt (segs.getD sP default))) ∧
    ((segs.getD s default).x1 ≠ 0 →
      profRevSegHeCnt (segs.getD sN default) = (if (segs.getD sN default).x1 = 0 then 3 else 4)) ∧
    (j + 1 < lp.segCount → profRevHePrefix nSec segs sN =
      profRevHePrefix nSec segs s + nSec * profRevSegHeCnt (segs.getD s default)) ∧
    (j + 1 = lp.segCount → sN = lp.segStart) := by
  have hChain := hLpWf.2.2.2.2.2.2.1; have hCnt2 : 2 ≤ lp.segCount := hLpWf.2.2.2.1
  dsimp only; refine ⟨fun hr0 => ?_, fun hr1 => ?_, fun hlt => ?_, fun heq => ?_⟩
  · have hPIdx :
        profLoopNextIdx lp.segStart lp.segCount (if j = 0 then lp.segCount - 1 else j - 1) =
        lp.segStart + j := by unfold profLoopNextIdx; split <;> (split <;> omega)
    have hPCh := (hChain (if j = 0 then lp.segCount - 1 else j - 1) (by split <;> omega)).2.1
    rw [hPIdx] at hPCh
    have hPx1 : (segs.getD (profLoopPrevIdx lp.segStart lp.segCount j) default).x1 ≠ 0 := by
      unfold profLoopPrevIdx; rw [hPCh]; exact hr0
    refine ⟨by unfold profRevSegHeCnt; simp only [hPx1, and_false, ite_false, or_false],
      fun hj0 => ?_, fun hj0 => ?_⟩
    · rw [show lp.segStart + j = profLoopPrevIdx lp.segStart lp.segCount j + 1 by
        unfold profLoopPrevIdx; simp only [show j ≠ 0 by omega, ite_false]; omega]; rfl
    · rw [show lp.segStart + lp.segCount = profLoopPrevIdx lp.segStart lp.segCount j + 1 by
        unfold profLoopPrevIdx; simp only [hj0, ite_true]; omega]; rfl
  · have hNx0 : (segs.getD (profLoopNextIdx lp.segStart lp.segCount j) default).x0 ≠ 0 := by
      rw [← (hChain j hjLt).2.1]; exact hr1
    unfold profRevSegHeCnt; simp only [hNx0, false_and, ite_false, false_or]
  · rw [show profLoopNextIdx lp.segStart lp.segCount j = (lp.segStart + j) + 1 by
      unfold profLoopNextIdx; simp only [show j + 1 ≠ lp.segCount by omega, ite_false]; omega]; rfl
  · unfold profLoopNextIdx; simp only [heq, ite_true, Nat.add_zero]
public theorem band_sector_bounds {segs : List ProfSegModel} {rev : ProfRevolveParamsModel}
    {lp : ProfLoopModel} {j k : Nat}
    (hSMax : segs.length ≤ profMaxSegs) (hRevWf : ProfRevolveParamsWf rev)
    (hStCnt : lp.segStart + lp.segCount ≤ segs.length) (hjLt : j < lp.segCount)
    (hkLt : k < profRevNumSectors rev) :
    let s := lp.segStart + j; let sP := profLoopPrevIdx lp.segStart lp.segCount j
    let sN := profLoopNextIdx lp.segStart lp.segCount j
    let nSt := profRevNumStations rev; let nSec := profRevNumSectors rev
    let kNext := if rev.full360 = 1 then (k + 1) % nSec else k + 1
    let hc := profRevSegHeCnt (segs.getD s default)
    profRevSegHeBase rev segs s + k * hc + 4 < 2 ^ 64 ∧ profRevBandFaceId rev segs s k < 2 ^ 20 ∧
    profRevVertAt nSt segs s k < 2 ^ 32 ∧ profRevVertAt nSt segs s kNext < 2 ^ 32 ∧
    profRevVertAt nSt segs sN k < 2 ^ 32 ∧ profRevVertAt nSt segs sN kNext < 2 ^ 32 ∧
    (profRevSegHeBase rev segs sP + k * profRevSegHeCnt (segs.getD sP default) +
      (if (segs.getD sP default).x0 = 0 then 1 else 2)) < 2 ^ 32 ∧
    (profRevSegHeBase rev segs sN + k * profRevSegHeCnt (segs.getD sN default)) < 2 ^ 21 ∧
    (if rev.full360 = 1 then profRevSegHeBase rev segs s + kNext * hc + (hc - 1)
     else if k + 1 < nSec then profRevSegHeBase rev segs s + (k + 1) * hc + (hc - 1)
     else segs.length + s) < 2 ^ 32 ∧
    (if rev.full360 = 1 then profRevSegHeBase rev segs s + (k + nSec - 1) % nSec * hc +
      (if (segs.getD s default).x0 = 0 then 0 else 1)
     else if 0 < k then profRevSegHeBase rev segs s + (k - 1) * hc +
      (if (segs.getD s default).x0 = 0 then 0 else 1)
     else s) < 2 ^ 21 := by
  have ⟨hBV, hBA, hBH⟩ := profRevPrefix_bounds_pp segs rev hRevWf segs.length
  unfold profMaxSegs at hSMax
  have hSecLe : profRevNumSectors rev ≤ 4 := by
    unfold profRevNumSectors; rcases hRevWf with ⟨hf, h0⟩
    by_cases h1 : rev.full360 = 1
    · simp [h1]
    · have := h0 (by omega); simp [h1]; split <;> omega
  have hsPLt : profLoopPrevIdx lp.segStart lp.segCount j < segs.length := by
    unfold profLoopPrevIdx; split <;> omega
  have hsNLt : profLoopNextIdx lp.segStart lp.segCount j < segs.length := by
    unfold profLoopNextIdx; split <;> omega
  have hM := profRevPrefix_mono_pp (profRevNumStations rev) segs
    (by omega : lp.segStart + j ≤ segs.length)
  have hHC : ∀ i, profRevSegHeCnt (segs.getD i default) ≤ 4 := fun _ => by
    unfold profRevSegHeCnt; split <;> (try split) <;> omega
  have hHB : ∀ x, x ≤ segs.length → profRevSegHeBase rev segs x ≤ 18 * segs.length := fun x hx => by
    unfold profRevSegHeBase; dsimp only
    have := (profRevPrefix_mono_pp (profRevNumStations rev) segs hx).2.2 (profRevNumSectors rev)
    split <;> omega
  have hVA : ∀ x y, x ≤ segs.length → y ≤ 4 →
      profRevVertAt (profRevNumStations rev) segs x y < 2 ^ 32 := fun x y hx hy => by
    unfold profRevVertAt; dsimp only
    have := (profRevPrefix_mono_pp (profRevNumStations rev) segs hx).1; split <;> omega
  have hMul4 : ∀ a i, a ≤ 4 → a * profRevSegHeCnt (segs.getD i default) ≤ 16 := fun a i ha =>
    Nat.mul_le_mul ha (hHC i)
  have hHs := hHB (lp.segStart + j) (by omega)
  have hHp := hHB (profLoopPrevIdx lp.segStart lp.segCount j) (by omega)
  have hHn := hHB (profLoopNextIdx lp.segStart lp.segCount j) (by omega)
  have hHCs := hHC (lp.segStart + j)
  have hM1 := Nat.mod_lt (k + 1) (by omega : 0 < profRevNumSectors rev)
  have hM2 := Nat.mod_lt (k + profRevNumSectors rev - 1) (by omega : 0 < profRevNumSectors rev)
  have h1 := hMul4 k (lp.segStart + j) (by omega)
  have h2 := hMul4 k (profLoopPrevIdx lp.segStart lp.segCount j) (by omega)
  have h3 := hMul4 k (profLoopNextIdx lp.segStart lp.segCount j) (by omega)
  have h4 := hMul4 ((k + 1) % profRevNumSectors rev) (lp.segStart + j) (by omega)
  have h5 := hMul4 (k + 1) (lp.segStart + j) (by omega)
  have h6 := hMul4 ((k + profRevNumSectors rev - 1) % profRevNumSectors rev)
    (lp.segStart + j) (by omega)
  have h7 := hMul4 (k - 1) (lp.segStart + j) (by omega); have h8 := Nat.mul_le_mul hM.2.1 hSecLe
  refine ⟨by omega, by unfold profRevBandFaceId; dsimp only; split <;> omega,
    hVA _ k (by omega) (by omega), hVA _ _ (by omega) (by split <;> omega),
    hVA _ k (by omega) (by omega), hVA _ _ (by omega) (by split <;> omega),
    by split <;> omega, by omega, by split <;> (try split) <;> omega,
    by split <;> (try split) <;> (try split) <;> omega⟩
#assert_std3 Store4Ok
#assert_std3 HeStore8Ok
#assert_std3 profLoop_jp_cases
#assert_std3 profLoop_jn_cases
#assert_std3 profLoop_kind_arc
#assert_std3 profRevSegHeCnt_bv_0
#assert_std3 profRevSegHeCnt_bv_3l
#assert_std3 profRevSegHeCnt_bv_3r
#assert_std3 profRevSegHeCnt_bv_4
#assert_std3 capSeg_tw0_hc_dec
#assert_std3 band_originTag_mod
#assert_std3 band_prev_next_ok
#assert_std3 band_sector_bounds
#assert_std3 brep_prof_revolve_loop_he_span_wp
#assert_std3 brep_prof_check_shell_watertight_wp
#assert_std3 brep_prof_revolve_write_band_face_wp
#assert_std3 wp_store64_arg_pp
#assert_std3 wp_let_mem
#assert_std3 bv64_ofNat_toNat_eq_pp
#assert_std3 bv64_mul_eq_ofNat_pp
#assert_std3 bv64_add_eq_ofNat_pp
#assert_std3 bv64_ptr_shift_pp
#assert_std3 bv64_idx32_pp
#assert_std3 bv64_idx64_pp
#assert_std3 bv64_ofNat_eq_ofInt_pp
#assert_std3 bv64_sub_ofNat_pp
#assert_std3 bv64_ushr1_pp
#assert_std3 bv64_ushr_nat_eq
#assert_std3 bv64_ushr_eq
#assert_std3 bv64_and_mask_eq
#assert_std3 bv64_shl_or_eq
#assert_std3 bv64_pack2_eq
#assert_std3 bv64_pack3_eq
#assert_std3 bv64_pack4_eq
#assert_std3 bv64_add_bv
#assert_std3 bv64_bv_add1
#assert_std3 bv64_bv_sub1
#assert_std3 bv64_bv_mul
#assert_std3 vert3_store_raw
#assert_std3 surf_store_raw
#assert_std3 face_store_raw
#assert_std3 he_store_raw
#assert_std3 counts_store_raw
#assert_std3 store_array64_4_pp
#assert_std3 store_array64_8_pp
#assert_std3 profVert3ArrayAt_append
#assert_std3 profVert3Slots_split
#assert_std3 profSurfArrayAt_append
#assert_std3 profSurfSlots_split
#assert_std3 profFaceArrayAt_append
#assert_std3 profFaceSlots_split
#assert_std3 profHeArrayAt_append
#assert_std3 profHeSlots_split
end LeanQbe.T.Examples.BRep.Proofs
