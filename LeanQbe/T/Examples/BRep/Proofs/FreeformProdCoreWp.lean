/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.FreeformProd
public import LeanQbe.T.Examples.BRep.Spec.FreeformProd
public import LeanQbe.T.Examples.BRep.Proofs.FreeformProdMath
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
# FrameCalc V2.10 Core WP Proofs for Track D `NativeBRepFreeformProd`
  (`BRep/Proofs/FreeformProdCoreWp.lean`)

`Γ`-parametric FrameCalc V2.10 (`framecalc.check true`, `framecalc.foldPk true`, `<= std3`,
`0 sorry`, `0 maxHeartbeats`, `0 maxRecDepth`, `100% #assert_std3`) WP proofs for functions
`1`–`8` of `BRep/Src/FreeformProd.lean`:
1. `brep_ffp_cmp_mul_u64_wp`
2. `brep_ffp_le_mul_iu_wp`
3. `brep_ffp_floor_div_wp`
4. `brep_ffp_ceil_div_wp`
5. `brep_ffp_bernstein_scaled_wp`
6. `brep_ffp_check_frame_wp`
7. `brep_ffp_init_patch_meta_wp`
8. `brep_ffp_compute_patch_aabb_wp`
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.FreeformProd
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Shared Load/Store, BitVec, Range, & Separation-Logic Helpers -/

public structure FfpHoldQ (P : Prop) : Prop where
  val : P

public theorem ffp_wp_load64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {a v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 a = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (Expr.load i64 (Arg.var a) k) m := ⟨v, h, hk⟩

public theorem ffp_wp_store64 {Γ : Env} {rs : List Ty} {Q : Cont rs}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop} {m : Mem 64}
    {v a : BitVec 64} {k : Expr Val Cont rs}
    (hok : storeOk m i64 a) (hk : wp Γ Q X k (storeMem m i64 a v)) :
    wp Γ Q X (Expr.store (t := i64) (Arg.var v) (Arg.var a) k) m := ⟨hok, hk⟩

public theorem ffp_bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem ffp_bv64_ofInt_toInt {v : Int} (hv : ffpInI64 v) :
    (BitVec.ofInt 64 v).toInt = v :=
  BitVec.toInt_ofInt_eq_self (by decide) hv.1 hv.2

public theorem ffp_bv64_ofInt_mul (a b : Int) :
    BitVec.ofInt 64 a * BitVec.ofInt 64 b = BitVec.ofInt 64 (a * b) :=
  (BitVec.ofInt_mul (n := 64) (x := a) (y := b)).symm

public theorem ffp_bv64_ofInt_add (a b : Int) :
    BitVec.ofInt 64 a + BitVec.ofInt 64 b = BitVec.ofInt 64 (a + b) :=
  (BitVec.ofInt_add (n := 64) (x := a) (y := b)).symm

public theorem ffp_bv64_ofInt_sub (a b : Int) :
    BitVec.ofInt 64 a - BitVec.ofInt 64 b = BitVec.ofInt 64 (a - b) := by
  rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ffp_bv64_ofInt_add, ← Int.sub_eq_add_neg]

public theorem ffp_bv64_ofInt_eq_iff {a b : Int} (ha : ffpInI64 a) (hb : ffpInI64 b) :
    BitVec.ofInt 64 a = BitVec.ofInt 64 b ↔ a = b := by
  constructor
  · intro h; have hi := congrArg BitVec.toInt h
    rw [ffp_bv64_ofInt_toInt ha, ffp_bv64_ofInt_toInt hb] at hi; exact hi
  intro h; subst h; rfl

public theorem ffp_bv64_ofInt_slt_true_iff {a b : Int} (ha : ffpInI64 a) (hb : ffpInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = true ↔ a < b := by
  rw [BitVec.slt_iff_toInt_lt, ffp_bv64_ofInt_toInt ha, ffp_bv64_ofInt_toInt hb]

public theorem ffp_bv64_ofInt_slt_false_iff {a b : Int} (ha : ffpInI64 a) (hb : ffpInI64 b) :
    (BitVec.ofInt 64 a).slt (BitVec.ofInt 64 b) = false ↔ b ≤ a := by
  rw [← Bool.not_eq_true, ffp_bv64_ofInt_slt_true_iff ha hb, Int.not_lt]

public theorem ffp_bv64_ofInt_toNat_nonneg {v : Int} (h0 : 0 ≤ v) (hlt : v < 2 ^ 64) :
    (BitVec.ofInt 64 v).toNat = v.toNat := by
  have hN : v.toNat < 2 ^ 64 := Int.ofNat_lt.mp (by rw [Int.toNat_of_nonneg h0]; exact hlt)
  rw [← Int.toNat_of_nonneg h0, BitVec.ofInt_natCast]; exact ffp_bv64_ofNat_toNat hN

public theorem ffp_bv64_shift_le_iff {v : Int} (hv : ffpInI64 v) {B : Nat} (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v).toNat + B) % 2 ^ 64 ≤ 2 * B ↔ ffpInBound v (B : Int) := by
  have hB64 : B < 2 ^ 64 := Nat.lt_trans hB (by decide)
  have hEq : (BitVec.ofInt 64 (v + (B : Int))).toNat = ((BitVec.ofInt 64 v).toNat +
    B) % 2 ^ 64 := by
    rw [← ffp_bv64_ofInt_add, BitVec.ofInt_natCast, BitVec.toNat_add, ffp_bv64_ofNat_toNat hB64]
  rw [← hEq]; unfold ffpInBound
  by_cases hw0 : 0 ≤ v + (B : Int)
  · have hwLt : v + (B : Int) < ((2 ^ 64 : Nat) : Int) := by
      have := hv.2; omega
    rw [ffp_bv64_ofInt_toNat_nonneg hw0 hwLt]; omega
  have hlt : (BitVec.ofInt 64 (v + (B : Int))).toNat ≥ 2 ^ 63 := by
    have hwGe : -(2 ^ 63 : Int) ≤ v + (B : Int) := by have := hv.1; omega
    have hwLt0 : v + (B : Int) < 0 := by omega
    have hti : (BitVec.ofInt 64 (v + (B : Int))).toInt = v + (B : Int) :=
      ffp_bv64_ofInt_toInt ⟨hwGe, by omega⟩
    rw [BitVec.toInt_eq_toNat_cond] at hti
    split at hti <;> omega
  omega

public theorem ffp_bv64_range_ok {v : Int} (hv : ffpInI64 v) {B S : Nat}
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : ¬ BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ffpInBound v (B : Int) := by
  have hB64 : B < 2 ^ 64 := Nat.lt_trans hB (by decide)
  have hS64 : S < 2 ^ 64 := by omega
  rw [ffp_bv64_ofNat_toNat hS64, ffp_bv64_ofNat_toNat hB64] at h
  exact (ffp_bv64_shift_le_iff hv hB).mp (by omega)

public theorem ffp_bv64_range_fail {v : Int} (hv : ffpInI64 v) {B S : Nat}
    (hB : B < 2 ^ 60) (hS : S = 2 * B)
    (h : BitVec.toNat (BitVec.ofNat 64 S) <
      ((BitVec.ofInt 64 v).toNat + BitVec.toNat (BitVec.ofNat 64 B)) % 2 ^ 64) :
    ¬ ffpInBound v (B : Int) := by
  have hB64 : B < 2 ^ 64 := Nat.lt_trans hB (by decide)
  have hS64 : S < 2 ^ 64 := by omega
  rw [ffp_bv64_ofNat_toNat hS64, ffp_bv64_ofNat_toNat hB64] at h
  intro hin
  have hle := (ffp_bv64_shift_le_iff hv hB).mpr hin
  omega

public theorem ffp_bv64_pos_bound_iff {v : Int} (hv : ffpInI64 v) {B : Nat}
    (hB1 : 1 ≤ B) (hB : B < 2 ^ 60) :
    ((BitVec.ofInt 64 v) - 1#64).toNat < B ↔ ffpInPosBound v (B : Int) := by
  have hEq : (BitVec.ofInt 64 v) - 1#64 = BitVec.ofInt 64 (v - 1) := by
    rw [show (1#64 : BitVec 64) = BitVec.ofInt 64 1 from rfl, ffp_bv64_ofInt_sub]
  rw [hEq]; unfold ffpInPosBound
  by_cases h1 : 1 ≤ v
  · have hw0 : 0 ≤ v - 1 := by omega
    have hwLt : v - 1 < ((2 ^ 64 : Nat) : Int) := by have := hv.2; omega
    rw [ffp_bv64_ofInt_toNat_nonneg hw0 hwLt]; omega
  have hge : (BitVec.ofInt 64 (v - 1)).toNat ≥ 2 ^ 62 := by
    by_cases hmin : v = -(2 ^ 63 : Int)
    · subst hmin; decide
    have hti : (BitVec.ofInt 64 (v - 1)).toInt = v - 1 :=
      ffp_bv64_ofInt_toInt ⟨by have := hv.1; omega, by have := hv.2; omega⟩
    rw [BitVec.toInt_eq_toNat_cond] at hti
    split at hti <;> omega
  omega

public theorem ffp_fail6_iff {P : Prop} (hNot : ¬ P) : (6#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem ffp_fail5_iff {P : Prop} (hNot : ¬ P) : (5#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem ffp_fail7_iff {P : Prop} (hNot : ¬ P) : (7#64 : BitVec 64) = 1#64 ↔ P :=
  ⟨fun h => absurd h (by decide), fun hp => False.elim (hNot hp)⟩

public theorem ffp_array64_four_eq (p w0 w1 w2 w3 : BitVec 64) :
    array64 p [w0, w1, w2, w3] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem ffp_array64_eight_eq (p w0 w1 w2 w3 w4 w5 w6 w7 : BitVec 64) :
    array64 p [w0, w1, w2, w3, w4, w5, w6, w7] =
      (cell64 p w0 ⋆ cell64 (p + 8#64) w1 ⋆ cell64 (p + 16#64) w2 ⋆ cell64 (p + 24#64) w3 ⋆
       cell64 (p + 32#64) w4 ⋆ cell64 (p + 40#64) w5 ⋆ cell64 (p + 48#64) w6 ⋆
       cell64 (p + 56#64) w7) := by
  simp only [array64, sep_emp]; sep_perm!

public theorem ffp_word64Slots_split {p : BitVec 64} {n : Nat} :
    FfpWord64Slots p (n + 1) =
      ((fun m => ∃ v : BitVec 64, cell64 p v m) ⋆ FfpWord64Slots (p + 8#64) n) := rfl

public theorem ffp_ratPt3ArrayAt_load {p : BitVec 64} {qs : List FfpRatPt3}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FfpRatPt3ArrayAt p qs ⋆ R) m)
    {k : Nat} (hk : k < qs.length) :
    FfpRatPt3RoAt (p + BitVec.ofNat 64 (32 * k)) (qs[k]'hk) m := by
  induction qs generalizing p k R with
  | nil => simp at hk
  | cons q rest ih =>
    cases k with
    | zero =>
      simp only [Nat.mul_zero, BitVec.add_zero, List.getElem_cons_zero]
      unfold FfpRatPt3ArrayAt at hm
      obtain ⟨m1, m2, hu, hdj, ⟨hI, harr⟩, hR⟩ := sep_iff.mp (by fperm hm : (FfpRatPt3At p q ⋆
        (FfpRatPt3ArrayAt (p + 32#64) rest ⋆ R)) m)
      rw [ffp_array64_four_eq] at harr
      have hm' : ((cell64 p (BitVec.ofInt 64 q.wx) ⋆ cell64 (p + 8#64) (BitVec.ofInt 64 q.wy) ⋆
          cell64 (p + 16#64) (BitVec.ofInt 64 q.wz) ⋆ cell64 (p + 24#64) (BitVec.ofInt 64 q.w)) ⋆
          Eq m2) m := sep_iff.mpr ⟨m1, m2, hu, hdj, harr, rfl⟩
      exact ⟨hI, loadVal_cell64 (fperm% hm'), loadVal_cell64 (fperm% hm'),
        loadVal_cell64 (fperm% hm'), loadVal_cell64 (fperm% hm')⟩
    | succ k' =>
      have hk' : k' < rest.length := by simpa using hk
      unfold FfpRatPt3ArrayAt at hm
      have hrec := ih (p := p + 32#64) (R := FfpRatPt3At p q ⋆ R) (by fperm hm) hk'
      have haddr : p + 32#64 + BitVec.ofNat 64 (32 * k') = p + BitVec.ofNat 64 (32 * (k' + 1)) := by
        rw [BitVec.add_assoc]; congr 1
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
      rwa [haddr] at hrec

/-! ## 2. Pure Arithmetic WP Proofs (`1`–`6`) -/

private theorem ffp_mul128_split_bv (a b : BitVec 64) :
    let a0 := a &&& 0xFFFFFFFF#64; let a1 := a >>> 32#64
    let b0 := b &&& 0xFFFFFFFF#64; let b1 := b >>> 32#64
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := (p00 >>> 32#64) + (p01 &&& 0xFFFFFFFF#64) + (p10 &&& 0xFFFFFFFF#64)
    let lo := (p00 &&& 0xFFFFFFFF#64) ||| (mid <<< 32#64)
    let hi := p11 + (p01 >>> 32#64) + (p10 >>> 32#64) + (mid >>> 32#64)
    hi.toNat * 2 ^ 64 + lo.toNat = a.toNat * b.toNat := by
  dsimp only
  have h := ffp_mul128_limb_split a.toNat b.toNat a.isLt b.isLt
  dsimp only at h
  have hm32 : ∀ x : BitVec 64, (x &&& 0xFFFFFFFF#64).toNat = x.toNat % 2 ^ 32 := fun x => by
    rw [BitVec.toNat_and, show (0xFFFFFFFF#64 : BitVec 64).toNat = 2 ^ 32 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hs32 : ∀ x : BitVec 64, (x >>> 32#64).toNat = x.toNat / 2 ^ 32 := fun x => by
    rw [BitVec.ushiftRight_eq', BitVec.toNat_ushiftRight,
      show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftRight_eq_div_pow]
  have hshl32 : ∀ x : BitVec 64, (x <<< 32#64).toNat = (x.toNat % 2 ^ 32) * 2 ^ 32 := fun x => by
    rw [BitVec.shiftLeft_eq', BitVec.toNat_shiftLeft,
      show (32#64 : BitVec 64).toNat = 32 from rfl, Nat.shiftLeft_eq]
    have hdiv : x.toNat = x.toNat / 2 ^ 32 * 2 ^ 32 + x.toNat % 2 ^ 32 := by
      rw [Nat.mul_comm]; exact (Nat.div_add_mod x.toNat (2 ^ 32)).symm
    conv => lhs; rw [hdiv]
    rw [Nat.add_mul, Nat.mul_assoc, show (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 by decide,
      Nat.mul_comm _ (2 ^ 64), Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by have := Nat.mod_lt x.toNat (by decide : 0 < 2 ^ 32); omega)
  have ha0Lt : a.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hb0Lt : b.toNat % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have ha1Lt : a.toNat / 2 ^ 32 < 2 ^ 32 := by have := a.isLt; omega
  have hb1Lt : b.toNat / 2 ^ 32 < 2 ^ 32 := by have := b.isLt; omega
  have hp00 : ((a &&& 0xFFFFFFFF#64) * (b &&& 0xFFFFFFFF#64)).toNat =
      (a.toNat % 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    rw [BitVec.toNat_mul, hm32, hm32, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt ha0Lt hb0Lt)]
  have hp01 : ((a &&& 0xFFFFFFFF#64) * (b >>> 32#64)).toNat =
      (a.toNat % 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    rw [BitVec.toNat_mul, hm32, hs32, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt ha0Lt hb1Lt)]
  have hp10 : ((a >>> 32#64) * (b &&& 0xFFFFFFFF#64)).toNat =
      (a.toNat / 2 ^ 32) * (b.toNat % 2 ^ 32) := by
    rw [BitVec.toNat_mul, hs32, hm32, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt ha1Lt hb0Lt)]
  have hp11 : ((a >>> 32#64) * (b >>> 32#64)).toNat =
      (a.toNat / 2 ^ 32) * (b.toNat / 2 ^ 32) := by
    rw [BitVec.toNat_mul, hs32, hs32, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt ha1Lt hb1Lt)]
  have hmid : ((((a &&& 0xFFFFFFFF#64) * (b &&& 0xFFFFFFFF#64)) >>> 32#64) +
      (((a &&& 0xFFFFFFFF#64) * (b >>> 32#64)) &&& 0xFFFFFFFF#64) +
      (((a >>> 32#64) * (b &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)).toNat =
      (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) / 2 ^ 32 +
      (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32)) % 2 ^ 32 +
      (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) % 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hs32, hm32, hm32, hp00, hp01, hp10]
    have h1 : (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) / 2 ^ 32 < 2 ^ 32 := by
      have := Nat.mul_lt_mul_of_lt_of_lt ha0Lt hb0Lt; omega
    have h2 : (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have h3 : (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have hlo : ((((a &&& 0xFFFFFFFF#64) * (b &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64) |||
      (((((a &&& 0xFFFFFFFF#64) * (b &&& 0xFFFFFFFF#64)) >>> 32#64) +
        (((a &&& 0xFFFFFFFF#64) * (b >>> 32#64)) &&& 0xFFFFFFFF#64) +
        (((a >>> 32#64) * (b &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)) <<< 32#64)).toNat =
      (a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) % 2 ^ 32 +
      (((a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) / 2 ^ 32 +
        (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32)) % 2 ^ 32 +
        (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) % 2 ^ 32) % 2 ^ 32) * 2 ^ 32 := by
    have hdisj : ∀ x y : BitVec 64, x.toNat < 2 ^ 32 →
        (x ||| (y <<< 32#64)).toNat = x.toNat + (y.toNat % 2 ^ 32) * 2 ^ 32 := by
      intro x y hx
      rw [BitVec.toNat_or, hshl32 y]
      have h1 : (y.toNat % 2 ^ 32) *
        2 ^ 32 = (y.toNat % 2 ^ 32) <<< 32 := (Nat.shiftLeft_eq _ 32).symm
      rw [h1, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq, Nat.add_comm]
    rw [hdisj _ _ (by rw [hm32]; exact Nat.mod_lt _ (by decide : 0 < 2 ^ 32)), hm32, hp00, hmid]
  have hhi : (((a >>> 32#64) * (b >>> 32#64)) +
      (((a &&& 0xFFFFFFFF#64) * (b >>> 32#64)) >>> 32#64) +
      (((a >>> 32#64) * (b &&& 0xFFFFFFFF#64)) >>> 32#64) +
      (((((a &&& 0xFFFFFFFF#64) * (b &&& 0xFFFFFFFF#64)) >>> 32#64) +
        (((a &&& 0xFFFFFFFF#64) * (b >>> 32#64)) &&& 0xFFFFFFFF#64) +
        (((a >>> 32#64) * (b &&& 0xFFFFFFFF#64)) &&& 0xFFFFFFFF#64)) >>> 32#64)).toNat =
      a.toNat / 2 ^ 32 * (b.toNat / 2 ^ 32) +
      (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32)) / 2 ^ 32 +
      (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) / 2 ^ 32 +
      ((a.toNat % 2 ^ 32 * (b.toNat % 2 ^ 32)) / 2 ^ 32 +
       (a.toNat % 2 ^ 32 * (b.toNat / 2 ^ 32)) % 2 ^ 32 +
       (a.toNat / 2 ^ 32 * (b.toNat % 2 ^ 32)) % 2 ^ 32) / 2 ^ 32 := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, hp11, hs32, hs32, hs32,
      hp01, hp10, hmid]
    have hlt := h.1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [hhi, hlo]; exact h.2.2.symm

private theorem ffp_hi_toNat_expand (a b : BitVec 64) :
    ((a >>> (32 : BitVec 64)) * (b >>> (32 : BitVec 64)) +
      (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) >>> (32 : BitVec 64)) +
      (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
      (((((a &&& (4294967295 : BitVec 64)) *
        (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) *
          (b >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) *
          (b &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64))).toNat =
    ((a >>> (32 : BitVec 64)).toNat * (b >>> (32 : BitVec 64)).toNat +
      (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((((a &&& (4294967295 : BitVec 64)) *
        (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) *
          (b >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) *
          (b &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64)).toNat) % 2 ^ 64 := by
  rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_mul]
  simp only [Nat.mod_add_mod]

private theorem ffp_cmp128_hi_lt {hi1 lo1 hi2 lo2 p1 p2 : Nat}
    (h1 : hi1 * 2 ^ 64 + lo1 = p1) (h2 : hi2 * 2 ^ 64 + lo2 = p2)
    (hlo : lo1 < 2 ^ 64) (hlt : hi1 < hi2) : p1 < p2 := by omega

private theorem ffp_cmp128_lo_lt {hi1 lo1 hi2 lo2 p1 p2 : Nat}
    (h1 : hi1 * 2 ^ 64 + lo1 = p1) (h2 : hi2 * 2 ^ 64 + lo2 = p2)
    (hge : ¬ hi1 < hi2) (hle : ¬ hi2 < hi1) (hlt : lo1 < lo2) : p1 < p2 := by omega

private theorem ffp_cmp128_eq {hi1 lo1 hi2 lo2 p1 p2 : Nat}
    (h1 : hi1 * 2 ^ 64 + lo1 = p1) (h2 : hi2 * 2 ^ 64 + lo2 = p2)
    (h1' : ¬ hi1 < hi2) (h2' : ¬ hi2 < hi1) (h3' : ¬ lo1 < lo2) (h4' : ¬ lo2 < lo1) :
    p1 = p2 := by omega

/-- 1. WP proof for `brep_ffp_cmp_mul_u64`. -/
public theorem brep_ffp_cmp_mul_u64_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpCmpMulU64Spec xs m Q X →
      Func.wp Γ brep_ffp_cmp_mul_u64.body xs m Q X := by
  dsimp only [brep_ffp_cmp_mul_u64]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X hQ0
  dsimp only [brepFfpCmpMulU64Spec] at hQ0
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hAB := ffp_mul128_split_bv a b
  have hCD := ffp_mul128_split_bv c d
  dsimp only at hAB hCD
  have hAB' : ((a >>> (32 : BitVec 64)).toNat * (b >>> (32 : BitVec 64)).toNat +
      (((a &&& (4294967295 : BitVec 64)) * (b >>> (32 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((a >>> (32 : BitVec 64)) * (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((((a &&& (4294967295 : BitVec 64)) *
        (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) *
          (b >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) *
          (b &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64)).toNat) % 2 ^ 64 * 2 ^ 64 +
      (((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64)) &&&
        (4294967295 : BitVec 64)) |||
        ((((a &&& (4294967295 : BitVec 64)) *
          (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
          (((a &&& (4294967295 : BitVec 64)) *
            (b >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
          (((a >>> (32 : BitVec 64)) *
            (b &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) <<<
          (32 : BitVec 64)).toNat = a.toNat * b.toNat := by
    rw [← ffp_hi_toNat_expand a b]; exact hAB
  have hCD' : ((c >>> (32 : BitVec 64)).toNat * (d >>> (32 : BitVec 64)).toNat +
      (((c &&& (4294967295 : BitVec 64)) * (d >>> (32 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((c >>> (32 : BitVec 64)) * (d &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)).toNat +
      (((((c &&& (4294967295 : BitVec 64)) *
        (d &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((c &&& (4294967295 : BitVec 64)) *
          (d >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
        (((c >>> (32 : BitVec 64)) *
          (d &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) >>>
        (32 : BitVec 64)).toNat) % 2 ^ 64 * 2 ^ 64 +
      (((c &&& (4294967295 : BitVec 64)) * (d &&& (4294967295 : BitVec 64)) &&&
        (4294967295 : BitVec 64)) |||
        ((((c &&& (4294967295 : BitVec 64)) *
          (d &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
          (((c &&& (4294967295 : BitVec 64)) *
            (d >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
          (((c >>> (32 : BitVec 64)) *
            (d &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) <<<
          (32 : BitVec 64)).toNat = c.toNat * d.toNat := by
    rw [← ffp_hi_toNat_expand c d]; exact hCD
  have haloLt : (((a &&& (4294967295 : BitVec 64)) * (b &&& (4294967295 : BitVec 64)) &&&
    (4294967295 : BitVec 64)) |||
      ((((a &&& (4294967295 : BitVec 64)) *
        (b &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((a &&& (4294967295 : BitVec 64)) *
          (b >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
        (((a >>> (32 : BitVec 64)) *
          (b &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) <<<
        (32 : BitVec 64)).toNat < 2 ^ 64 := BitVec.isLt _
  have hcloLt : (((c &&& (4294967295 : BitVec 64)) * (d &&& (4294967295 : BitVec 64)) &&&
    (4294967295 : BitVec 64)) |||
      ((((c &&& (4294967295 : BitVec 64)) *
        (d &&& (4294967295 : BitVec 64))) >>> (32 : BitVec 64)) +
        (((c &&& (4294967295 : BitVec 64)) *
          (d >>> (32 : BitVec 64))) &&& (4294967295 : BitVec 64)) +
        (((c >>> (32 : BitVec 64)) *
          (d &&& (4294967295 : BitVec 64))) &&& (4294967295 : BitVec 64))) <<<
        (32 : BitVec 64)).toNat < 2 ^ 64 := BitVec.isLt _
  dsimp only [Func.wp, brep_ffp_cmp_mul_u64_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hlt : a.toNat * b.toNat < c.toNat * d.toNat := ffp_cmp128_hi_lt hAB' hCD' haloLt hc
        have hv := hQ.val; simpa [hlt] using hv
    · ftactic =>
        have hgt : c.toNat * d.toNat < a.toNat * b.toNat := ffp_cmp128_hi_lt hCD' hAB' hcloLt hc
        have hnl : ¬ (a.toNat * b.toNat < c.toNat * d.toNat) := by omega
        have hv := hQ.val; simpa [hnl, hgt] using hv
    · ftactic =>
        rename_i h1 h2
        have hlt : a.toNat * b.toNat < c.toNat * d.toNat := ffp_cmp128_lo_lt hAB' hCD' h1 h2 hc
        have hv := hQ.val; simpa [hlt] using hv
    · ftactic =>
        rename_i h1 h2 h3
        have hgt : c.toNat * d.toNat < a.toNat * b.toNat := ffp_cmp128_lo_lt hCD' hAB' h2 h1 hc
        have hnl : ¬ (a.toNat * b.toNat < c.toNat * d.toNat) := by omega
        have hv := hQ.val; simpa [hnl, hgt] using hv
    ftactic =>
      rename_i h1 h2 h3
      have heq : a.toNat * b.toNat = c.toNat * d.toNat := ffp_cmp128_eq hAB' hCD' h1 h2 h3 hc
      have h1' : ¬ (a.toNat * b.toNat < c.toNat * d.toNat) := by omega
      have h2' : ¬ (c.toNat * d.toNat < a.toNat * b.toNat) := by omega
      have hv := hQ.val; simpa [h1', h2'] using hv

/-- 2. WP proof for `brep_ffp_le_mul_iu`. -/
public theorem brep_ffp_le_mul_iu_wp (Γ : Env)
    (hCmp : Γ.Has "brep_ffp_cmp_mul_u64" brepFfpCmpMulU64Spec) :
    ∀ xs m Q X, brepFfpLeMulIuSpec xs m Q X →
      Func.wp Γ brep_ffp_le_mul_iu.body xs m Q X := by
  dsimp only [brep_ffp_le_mul_iu]
  rintro ⟨a, b, c, d, ⟨⟩⟩ m Q X ⟨haMin, hcMin, hb1, hd1, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  dsimp only [Func.wp, brep_ffp_le_mul_iu_body]
  have hNegPos : a.toInt < 0 → 0 ≤ c.toInt → Q (1#64, ()) m := fun haN hc0 => by
    have hle : a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) := by
      have h1 : a.toInt * (b.toNat : Int) ≤ 0 :=
        Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (Int.natCast_nonneg _)
      have h2 : 0 ≤ c.toInt * (d.toNat : Int) :=
        Int.mul_nonneg hc0 (Int.natCast_nonneg _)
      omega
    have hv := hQ.val; simpa [hle] using hv
  have hPosNeg : 0 ≤ a.toInt → c.toInt < 0 → Q (0#64, ()) m := fun ha0 hcN => by
    have hgt : c.toInt * (d.toNat : Int) < a.toInt * (b.toNat : Int) := by
      have h1 : 0 ≤ a.toInt * (b.toNat : Int) := Int.mul_nonneg ha0 (Int.natCast_nonneg _)
      have h2 : c.toInt * (d.toNat : Int) < 0 := by
        have := Int.mul_pos (show 0 < -c.toInt by omega) (show (0 : Int) < d.toNat by omega)
        rw [Int.neg_mul] at this; omega
      omega
    have hnot : ¬ a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) := by omega
    have hv := hQ.val; simpa [hnot] using hv
  have hBothPos : 0 ≤ a.toInt → 0 ≤ c.toInt →
      let r : BitVec 64 :=
        if a.toNat * b.toNat < c.toNat * d.toNat then 1#64
        else if c.toNat * d.toNat < a.toNat * b.toNat then 2#64
        else 0#64
      (r ≠ 2#64 → Q (1#64, ()) m) ∧ (r = 2#64 → Q (0#64, ()) m) := by
    intro ha0 hc0 r
    have haEq : (a.toNat : Int) = a.toInt := by
      have h1 := BitVec.toInt_eq_toNat_cond (x := a); split at h1 <;> omega
    have hcEq : (c.toNat : Int) = c.toInt := by
      have h1 := BitVec.toInt_eq_toNat_cond (x := c); split at h1 <;> omega
    constructor
    · intro hne
      have hnotGt : ¬ c.toNat * d.toNat < a.toNat * b.toNat := fun hgt =>
        hne (by dsimp only [r]; have hnl : ¬ a.toNat * b.toNat < c.toNat * d.toNat := by omega
                simp [hnl, hgt])
      have hle : a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) := by
        rw [← haEq, ← hcEq, ← Int.natCast_mul, ← Int.natCast_mul]; omega
      have hv := hQ.val; simpa [hle] using hv
    intro heq
    have hgtN : c.toNat * d.toNat < a.toNat * b.toNat := by
      dsimp only [r] at heq
      by_cases h1 : a.toNat * b.toNat < c.toNat * d.toNat
      · simp [h1] at heq
      by_cases h2 : c.toNat * d.toNat < a.toNat * b.toNat
      · exact h2
      simp [h1, h2] at heq
    have hnot : ¬ a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) := by
      rw [← haEq, ← hcEq, ← Int.natCast_mul, ← Int.natCast_mul]; omega
    have hv := hQ.val; simpa [hnot] using hv
  have hBothNeg : a.toInt < 0 → c.toInt < 0 →
      let r : BitVec 64 :=
        if (0#64 - c).toNat * d.toNat < (0#64 - a).toNat * b.toNat then 1#64
        else if (0#64 - a).toNat * b.toNat < (0#64 - c).toNat * d.toNat then 2#64
        else 0#64
      (r ≠ 2#64 → Q (1#64, ()) m) ∧ (r = 2#64 → Q (0#64, ()) m) := by
    intro haN hcN r
    have hnaEq : ((0#64 - a).toNat : Int) = -a.toInt := by
      have h1 : 0#64 - a = BitVec.ofInt 64 (-a.toInt) := by
        rw [← BitVec.ofInt_toInt (x := a), show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
          ffp_bv64_ofInt_sub]; simp
      rw [h1, ffp_bv64_ofInt_toNat_nonneg (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
    have hncEq : ((0#64 - c).toNat : Int) = -c.toInt := by
      have h1 : 0#64 - c = BitVec.ofInt 64 (-c.toInt) := by
        rw [← BitVec.ofInt_toInt (x := c), show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
          ffp_bv64_ofInt_sub]; simp
      rw [h1, ffp_bv64_ofInt_toNat_nonneg (by omega) (by omega), Int.toNat_of_nonneg (by omega)]
    constructor
    · intro hne
      have hnotGt : ¬ (0#64 - a).toNat * b.toNat < (0#64 - c).toNat * d.toNat := fun hgt =>
        hne (by dsimp only [r]
                rw [ite_eq_right (by omega), ite_eq_left hgt])
      have hle : a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) := by
        have hZ : ((0#64 - c).toNat : Int) * (d.toNat : Int) ≤
            ((0#64 - a).toNat : Int) * (b.toNat : Int) := by
          rw [← Int.natCast_mul, ← Int.natCast_mul]; omega
        rw [hnaEq, hncEq, Int.neg_mul, Int.neg_mul] at hZ; omega
      have hv := hQ.val; simpa [hle] using hv
    intro heq
    have hgtN : (0#64 - a).toNat * b.toNat < (0#64 - c).toNat * d.toNat := by
      dsimp only [r] at heq
      by_cases h1 : (0#64 - c).toNat * d.toNat < (0#64 - a).toNat * b.toNat
      · rw [ite_eq_left h1] at heq; exact absurd heq (by decide)
      rw [ite_eq_right h1] at heq
      by_cases h2 : (0#64 - a).toNat * b.toNat < (0#64 - c).toNat * d.toNat
      · exact h2
      rw [ite_eq_right h2] at heq; exact absurd heq (by decide)
    have hnot : ¬ a.toInt * (b.toNat : Int) ≤ c.toInt * (d.toNat : Int) := by
      have hZ : ((0#64 - a).toNat : Int) * (b.toNat : Int) <
          ((0#64 - c).toNat : Int) * (d.toNat : Int) := by
        rw [← Int.natCast_mul, ← Int.natCast_mul]; omega
      rw [hnaEq, hncEq, Int.neg_mul, Int.neg_mul] at hZ; omega
    have hv := hQ.val; simpa [hnot] using hv
  have h0I : (0#64 : BitVec 64).toInt = 0 := rfl
  have hSltTrue : ∀ x : BitVec 64, x.slt 0 = true → x.toInt < 0 := fun x h => by
    have := (BitVec.slt_iff_toInt_lt (x := x) (y := 0)).mp h; exact this
  have hSltFalse : ∀ x : BitVec 64, x.slt 0 = false → 0 ≤ x.toInt := fun x h =>
    Classical.byContradiction fun hn => by
      have ht : x.slt 0 = true := (BitVec.slt_iff_toInt_lt (x := x) (y := 0)).mpr (by
        change x.toInt < (0#64).toInt; omega)
      rw [ht] at h; exact Bool.noConfusion h
  have hSleTrue : ∀ x : BitVec 64, (0 : BitVec 64).sle x = true → 0 ≤ x.toInt := fun x h => by
    have := (BitVec.sle_iff_toInt_le (x := 0) (y := x)).mp h; exact this
  have hSleFalse : ∀ x : BitVec 64, (0 : BitVec 64).sle x = false → x.toInt < 0 := fun x h =>
    Classical.byContradiction fun hn => by
      have ht : (0 : BitVec 64).sle x = true :=
        (BitVec.sle_iff_toInt_le (x := 0) (y := x)).mpr (by change (0#64).toInt ≤ x.toInt; omega)
      rw [ht] at h; exact Bool.noConfusion h
  apply wp_join_group (ts := []) (P := fun () m1 => m = m1 ∧ ¬ (a.toInt < 0 ∧ 0 ≤ c.toInt))
  · rintro _J1 ⟨⟩ _ ⟨rfl, hNotNP⟩
    apply wp_join_group (ts := [])
      (P := fun () m2 => m = m2 ∧ ¬ (a.toInt < 0 ∧ 0 ≤ c.toInt) ∧ ¬ (0 ≤ a.toInt ∧ c.toInt < 0))
    · rintro _J2 ⟨⟩ _ ⟨rfl, _, hNotPN⟩
      sym =>
        fsteps_nogrp
        · ftactic =>
            have ha0 : 0 ≤ a.toInt := hSleTrue a hc
            have hc0 : 0 ≤ c.toInt := Classical.byContradiction fun h => hNotPN ⟨ha0, by omega⟩
            apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, brepFfpCmpMulU64Spec]
            sym =>
              fsteps_nogrp
              · ftactic => exact (hBothPos ha0 hc0).1 hc
              ftactic => exact (hBothPos ha0 hc0).2 hc
        ftactic =>
          have haN : a.toInt < 0 := hSleFalse a hc
          have hcN : c.toInt < 0 := Classical.byContradiction fun h => hNotNP ⟨haN, by omega⟩
          apply wp_call_of_spec; apply hCmp; dsimp only [vals, Arg.val, brepFfpCmpMulU64Spec]
          sym =>
            fsteps_nogrp
            · ftactic => exact (hBothNeg haN hcN).1 hc
            ftactic => exact (hBothNeg haN hcN).2 hc
    intro _J2 _hJ2
    sym =>
      fsteps_nogrp
      · ftactic =>
          rename_i haGe
          exact hPosNeg (hSleTrue a haGe) (hSltTrue c hc)
      · ftactic =>
          have hc0 : 0 ≤ c.toInt := hSltFalse c hc
          exact ⟨rfl, hNotNP, fun ⟨_, hcN⟩ => by omega⟩
      ftactic =>
        have haN : a.toInt < 0 := hSleFalse a hc
        exact ⟨rfl, hNotNP, fun ⟨ha0, _⟩ => by omega⟩
  intro _J1 _hJ1
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i haLt
        exact hNegPos (hSltTrue a haLt) (hSleTrue c hc)
    · ftactic =>
        have hcN : c.toInt < 0 := hSleFalse c hc
        exact ⟨rfl, fun ⟨_, hc0⟩ => by omega⟩
    ftactic =>
      have ha0 : 0 ≤ a.toInt := hSltFalse a hc
      exact ⟨rfl, fun ⟨haN, _⟩ => by omega⟩

/-- 3. WP proof for `brep_ffp_floor_div`. -/
public theorem brep_ffp_floor_div_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpFloorDivSpec xs m Q X →
      Func.wp Γ brep_ffp_floor_div.body xs m Q X := by
  dsimp only [brep_ffp_floor_div]
  rintro ⟨v, d, ⟨⟩⟩ m Q X ⟨hv1, hv2, hd1, hd2, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hdNe : d ≠ 0#64 := fun h => by subst h; simp at hd1
  dsimp only [Func.wp, brep_ffp_floor_div_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv0 : 0 ≤ v.toInt := by
          have := (BitVec.sle_iff_toInt_le (x := 0#64) (y := v)).mp hc; exact this
        have hvn : v.toNat = v.toInt.toNat := by
          have h1 := BitVec.toInt_eq_toNat_cond (x := v)
          split at h1 <;> omega
        have hEq : v / d = BitVec.ofInt 64 (ffpFloorDiv v.toInt d.toNat) := by
          unfold ffpFloorDiv; simp only [hv0, ↓reduceIte, BitVec.ofInt_natCast]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_udiv, hvn,
            ffp_bv64_ofNat_toNat (by have := Nat.div_le_self v.toInt.toNat d.toNat; omega)]
        rw [hEq]; exact hQ.val
    ftactic =>
      have hvN : v.toInt < 0 := Classical.byContradiction fun h => by
        have h0I : (0 : BitVec 64).toInt = 0 := rfl
        have ht : (0 : BitVec 64).sle v = true :=
          (BitVec.sle_iff_toInt_le (x := 0) (y := v)).mpr (by omega)
        rw [ht] at hc; exact Bool.noConfusion hc
      have hav : (0#64 - v).toNat = (-v.toInt).toNat := by
        have h1 : 0#64 - v = BitVec.ofInt 64 (-v.toInt) := by
          rw [← BitVec.ofInt_toInt (x := v), show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
            ffp_bv64_ofInt_sub]; simp
        rw [h1, ffp_bv64_ofInt_toNat_nonneg (by omega) (by omega)]
      have hnum : ((0#64 - v) + d - 1#64).toNat = (-v.toInt).toNat + d.toNat - 1 := by
        rw [BitVec.toNat_sub, BitVec.toNat_add, hav]
        have hlt1 : (-v.toInt).toNat + d.toNat < 2 ^ 64 := by omega
        rw [Nat.mod_eq_of_lt hlt1]
        have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
        rw [h1]; omega
      have hEq : 0#64 - ((0#64 - v) + d - 1#64) / d =
          BitVec.ofInt 64 (ffpFloorDiv v.toInt d.toNat) := by
        have hnot0 : ¬ (0 : Int) ≤ v.toInt := by omega
        unfold ffpFloorDiv; simp only [hnot0, ↓reduceIte, BitVec.ofInt_neg, BitVec.ofInt_natCast]
        rw [show (0#64 : BitVec 64) - _ = -(((0#64 - v) + d - 1#64) / d) from by simp]
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, hnum, ffp_bv64_ofNat_toNat (by
          have := Nat.div_le_self ((-v.toInt).toNat + d.toNat - 1) d.toNat; omega)]
      exact hEq ▸ hQ.val

/-- 4. WP proof for `brep_ffp_ceil_div`. -/
public theorem brep_ffp_ceil_div_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpCeilDivSpec xs m Q X →
      Func.wp Γ brep_ffp_ceil_div.body xs m Q X := by
  dsimp only [brep_ffp_ceil_div]
  rintro ⟨v, d, ⟨⟩⟩ m Q X ⟨hv1, hv2, hd1, hd2, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hdNe : d ≠ 0#64 := fun h => by subst h; simp at hd1
  dsimp only [Func.wp, brep_ffp_ceil_div_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        have hv0 : 0 ≤ v.toInt := by
          have := (BitVec.sle_iff_toInt_le (x := 0#64) (y := v)).mp hc; exact this
        have hvn : v.toNat = v.toInt.toNat := by
          have h1 := BitVec.toInt_eq_toNat_cond (x := v)
          split at h1 <;> omega
        have hnum : (v + d - 1#64).toNat = v.toInt.toNat + d.toNat - 1 := by
          rw [BitVec.toNat_sub, BitVec.toNat_add, hvn]
          have hlt1 : v.toInt.toNat + d.toNat < 2 ^ 64 := by omega
          rw [Nat.mod_eq_of_lt hlt1]
          have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
          rw [h1]; omega
        have hEq : (v + d - 1#64) / d = BitVec.ofInt 64 (ffpCeilDiv v.toInt d.toNat) := by
          unfold ffpCeilDiv; simp only [hv0, ↓reduceIte, BitVec.ofInt_natCast]
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_udiv, hnum, ffp_bv64_ofNat_toNat (by
            have := Nat.div_le_self (v.toInt.toNat + d.toNat - 1) d.toNat; omega)]
        exact hEq ▸ hQ.val
    ftactic =>
      have hvN : v.toInt < 0 := Classical.byContradiction fun h => by
        have h0I : (0 : BitVec 64).toInt = 0 := rfl
        have ht : (0 : BitVec 64).sle v = true :=
          (BitVec.sle_iff_toInt_le (x := 0) (y := v)).mpr (by omega)
        rw [ht] at hc; exact Bool.noConfusion hc
      have hav : (0#64 - v).toNat = (-v.toInt).toNat := by
        have h1 : 0#64 - v = BitVec.ofInt 64 (-v.toInt) := by
          rw [← BitVec.ofInt_toInt (x := v), show (0#64 : BitVec 64) = BitVec.ofInt 64 0 from rfl,
            ffp_bv64_ofInt_sub]; simp
        rw [h1, ffp_bv64_ofInt_toNat_nonneg (by omega) (by omega)]
      have hEq : 0#64 - (0#64 - v) / d = BitVec.ofInt 64 (ffpCeilDiv v.toInt d.toNat) := by
        have hnot0 : ¬ (0 : Int) ≤ v.toInt := by omega
        unfold ffpCeilDiv; simp only [hnot0, ↓reduceIte, BitVec.ofInt_neg, BitVec.ofInt_natCast]
        rw [show (0#64 : BitVec 64) - _ = -((0#64 - v) / d) from by simp]
        congr 1; apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_udiv, hav, ffp_bv64_ofNat_toNat (by
          have := Nat.div_le_self (-v.toInt).toNat d.toNat; omega)]
      exact hEq ▸ hQ.val

/-- 5. WP proof for `brep_ffp_bernstein_scaled`. -/
public theorem brep_ffp_bernstein_scaled_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpBernsteinScaledSpec xs m Q X →
      Func.wp Γ brep_ffp_bernstein_scaled.body xs m Q X := by
  dsimp only [brep_ffp_bernstein_scaled]
  rintro ⟨deg, idx, p, q, ⟨⟩⟩ m Q X ⟨hd1, hd3, hi, hpq, hqMax, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  have hr : (q - p).toNat = q.toNat - p.toNat := by
    rw [BitVec.toNat_sub]; omega
  have hq32 : q.toNat ≤ 32 := hqMax
  have hEqBv : ∀ (x : BitVec 64) (n : Nat), n < 2 ^ 64 → (x = BitVec.ofNat 64 n ↔ x.toNat = n) :=
    fun x n hn => ⟨fun h => by rw [h, ffp_bv64_ofNat_toNat hn],
      fun h => BitVec.eq_of_toNat_eq (by rw [ffp_bv64_ofNat_toNat hn]; exact h)⟩
  dsimp only [Func.wp, brep_ffp_bernstein_scaled_body]
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hdEq
        have hd : deg.toNat = 1 := (hEqBv deg 1 (by decide)).mp hdEq
        have hi0 : idx.toNat = 0 := (hEqBv idx 0 (by decide)).mp hc
        have hEq : q -
          p = BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd, hi0, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq; rw [hr, ffp_bv64_ofNat_toNat (by omega)]
        rw [hEq]; exact hQ.val
    · ftactic =>
        rename_i hdEq
        have hd : deg.toNat = 1 := (hEqBv deg 1 (by decide)).mp hdEq
        have hi1 : idx.toNat ≠ 0 := fun h => hc ((hEqBv idx 0 (by decide)).mpr h)
        have hEq : p =
          BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd, hi1, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq; rw [ffp_bv64_ofNat_toNat (by omega)]
        rw [hEq]; exact hQ.val
    · ftactic =>
        rename_i _ hdEq
        have hd : deg.toNat = 2 := (hEqBv deg 2 (by decide)).mp hdEq
        have hi0 : idx.toNat = 0 := (hEqBv idx 0 (by decide)).mp hc
        have hEq : (q - p) * (q - p) =
            BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd, hi0, Nat.reduceEqDiff, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h1 : (q.toNat - p.toNat) * (q.toNat -
            p.toNat) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
          rw [BitVec.toNat_mul, hr, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
        rw [hEq]; exact hQ.val
    · ftactic =>
        rename_i _ hdEq _
        have hd : deg.toNat = 2 := (hEqBv deg 2 (by decide)).mp hdEq
        have hi1 : idx.toNat = 1 := (hEqBv idx 1 (by decide)).mp hc
        have hEq : 2#64 * p * (q - p) =
            BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd, hi1, Nat.reduceEqDiff, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h0 : (2#64 * p).toNat = 2 * p.toNat := by
            rw [BitVec.toNat_mul, show (2#64 : BitVec 64).toNat =
              2 from rfl, Nat.mod_eq_of_lt (by omega)]
          have h1 : 2 * p.toNat * (q.toNat - p.toNat) ≤ 2 * 32 * 32 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 2 (by omega)) (by omega)
          rw [BitVec.toNat_mul, h0, hr, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat (by omega)]
        exact hEq ▸ hQ.val
    · ftactic =>
        rename_i _ hdEq hi0Ne
        have hd : deg.toNat = 2 := (hEqBv deg 2 (by decide)).mp hdEq
        have hi0 : idx.toNat ≠ 0 := fun h => hi0Ne ((hEqBv idx 0 (by decide)).mpr h)
        have hi1 : idx.toNat ≠ 1 := fun h => hc ((hEqBv idx 1 (by decide)).mpr h)
        have hEq : p *
          p = BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd, hi0, hi1, Nat.reduceEqDiff, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h1 : p.toNat * p.toNat ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
        exact hEq ▸ hQ.val
    · ftactic =>
        rename_i hd1Ne hd2Ne
        have hd1' : deg.toNat ≠ 1 := fun h => hd1Ne ((hEqBv deg 1 (by decide)).mpr h)
        have hd2' : deg.toNat ≠ 2 := fun h => hd2Ne ((hEqBv deg 2 (by decide)).mpr h)
        have hi0 : idx.toNat = 0 := (hEqBv idx 0 (by decide)).mp hc
        have hEq : (q - p) * (q - p) * (q - p) =
            BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd1', hd2', hi0, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h1 : (q.toNat - p.toNat) * (q.toNat -
            p.toNat) ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
          have h0 : ((q - p) * (q - p)).toNat = (q.toNat - p.toNat) * (q.toNat - p.toNat) := by
            rw [BitVec.toNat_mul, hr, Nat.mod_eq_of_lt (by omega)]
          have h2 : (q.toNat - p.toNat) * (q.toNat - p.toNat) * (q.toNat -
            p.toNat) ≤ 32 * 32 * 32 :=
            Nat.mul_le_mul h1 (by omega)
          rw [BitVec.toNat_mul, h0, hr, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat (by omega)]
        exact hEq ▸ hQ.val
    · ftactic =>
        rename_i hd1Ne hd2Ne _
        have hd1' : deg.toNat ≠ 1 := fun h => hd1Ne ((hEqBv deg 1 (by decide)).mpr h)
        have hd2' : deg.toNat ≠ 2 := fun h => hd2Ne ((hEqBv deg 2 (by decide)).mpr h)
        have hi1 : idx.toNat = 1 := (hEqBv idx 1 (by decide)).mp hc
        have hEq : 3#64 * p * (q - p) * (q - p) =
            BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd1', hd2', hi1, Nat.reduceEqDiff, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h0a : (3#64 * p).toNat = 3 * p.toNat := by
            rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat =
              3 from rfl, Nat.mod_eq_of_lt (by omega)]
          have h1 : 3 * p.toNat * (q.toNat - p.toNat) ≤ 3 * 32 * 32 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
          have h0b : (3#64 * p * (q - p)).toNat = 3 * p.toNat * (q.toNat - p.toNat) := by
            rw [BitVec.toNat_mul, h0a, hr, Nat.mod_eq_of_lt (by omega)]
          have h2 : 3 * p.toNat * (q.toNat - p.toNat) * (q.toNat - p.toNat) ≤ 3 * 32 * 32 * 32 :=
            Nat.mul_le_mul h1 (by omega)
          rw [BitVec.toNat_mul, h0b, hr, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat (by omega)]
        exact hEq ▸ hQ.val
    · ftactic =>
        rename_i hd1Ne hd2Ne _ _
        have hd1' : deg.toNat ≠ 1 := fun h => hd1Ne ((hEqBv deg 1 (by decide)).mpr h)
        have hd2' : deg.toNat ≠ 2 := fun h => hd2Ne ((hEqBv deg 2 (by decide)).mpr h)
        have hi2 : idx.toNat = 2 := (hEqBv idx 2 (by decide)).mp hc
        have hEq : 3#64 * p * p * (q - p) =
            BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
          unfold ffpBernsteinScaled; simp only [hd1', hd2', hi2, Nat.reduceEqDiff, ↓reduceIte]
          apply BitVec.eq_of_toNat_eq
          have h0a : (3#64 * p).toNat = 3 * p.toNat := by
            rw [BitVec.toNat_mul, show (3#64 : BitVec 64).toNat =
              3 from rfl, Nat.mod_eq_of_lt (by omega)]
          have h1 : 3 * p.toNat * p.toNat ≤ 3 * 32 * 32 :=
            Nat.mul_le_mul (Nat.mul_le_mul_left 3 (by omega)) (by omega)
          have h0b : (3#64 * p * p).toNat = 3 * p.toNat * p.toNat := by
            rw [BitVec.toNat_mul, h0a, Nat.mod_eq_of_lt (by omega)]
          have h2 : 3 * p.toNat * p.toNat * (q.toNat - p.toNat) ≤ 3 * 32 * 32 * 32 :=
            Nat.mul_le_mul h1 (by omega)
          rw [BitVec.toNat_mul, h0b, hr, Nat.mod_eq_of_lt (by omega),
            ffp_bv64_ofNat_toNat (by omega)]
        exact hEq ▸ hQ.val
    ftactic =>
      rename_i hd1Ne hd2Ne hi0Ne hi1Ne
      have hd1' : deg.toNat ≠ 1 := fun h => hd1Ne ((hEqBv deg 1 (by decide)).mpr h)
      have hd2' : deg.toNat ≠ 2 := fun h => hd2Ne ((hEqBv deg 2 (by decide)).mpr h)
      have hi0 : idx.toNat ≠ 0 := fun h => hi0Ne ((hEqBv idx 0 (by decide)).mpr h)
      have hi1 : idx.toNat ≠ 1 := fun h => hi1Ne ((hEqBv idx 1 (by decide)).mpr h)
      have hi2 : idx.toNat ≠ 2 := fun h => hc ((hEqBv idx 2 (by decide)).mpr h)
      have hEq : p * p * p =
          BitVec.ofNat 64 (ffpBernsteinScaled deg.toNat idx.toNat p.toNat q.toNat) := by
        unfold ffpBernsteinScaled; simp only [hd1', hd2', hi0, hi1, hi2, ↓reduceIte]
        apply BitVec.eq_of_toNat_eq
        have h1 : p.toNat * p.toNat ≤ 32 * 32 := Nat.mul_le_mul (by omega) (by omega)
        have h0 : (p * p).toNat = p.toNat * p.toNat := by
          rw [BitVec.toNat_mul, Nat.mod_eq_of_lt (by omega)]
        have h2 : p.toNat * p.toNat * p.toNat ≤ 32 * 32 * 32 := Nat.mul_le_mul h1 (by omega)
        rw [BitVec.toNat_mul, h0, Nat.mod_eq_of_lt (by omega), ffp_bv64_ofNat_toNat (by omega)]
      exact hEq ▸ hQ.val

/-- 6. WP proof for `brep_ffp_check_frame`. -/
public theorem brep_ffp_check_frame_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpCheckFrameSpec xs m Q X →
      Func.wp Γ brep_ffp_check_frame.body xs m Q X := by
  dsimp only [brep_ffp_check_frame]
  rintro ⟨fPtr, ⟨⟩⟩ m Q X ⟨f, ⟨hI, lox, loy, loz, lux, luy, luz, lvx, lvy, lvz, lwx, lwy, lwz, ls,
    _⟩, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  rcases hI with ⟨hoxI, hoyI, hozI, huxI, huyI, huzI, hvxI, hvyI, hvzI, hwxI, hwyI, hwzI, hsI, _⟩
  dsimp only [Func.wp, brep_ffp_check_frame_body]
  sym =>
    fsteps_nogrp; ftactic => apply ffp_wp_load64 ls
    fsteps_nogrp
    · ftactic =>
        have hBad : ¬ FfpFrameOk f := fun hOk => by
          have hs1 := hOk.1.1; have hs2 := hOk.1.2
          have hlt : f.s < 1 := (ffp_bv64_ofInt_slt_true_iff hsI ⟨by decide, by decide⟩).mp hc
          omega
        exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
    · ftactic =>
        have hBad : ¬ FfpFrameOk f := fun hOk => by
          have hs2 := hOk.1.2
          have hgt : 256 < f.s := (ffp_bv64_ofInt_slt_true_iff ⟨by decide, by decide⟩ hsI).mp hc
          unfold ffpAxisBound at hs2; omega
        exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
    ftactic =>
      rename_i hs1
      have hsB : ffpInPosBound f.s ffpAxisBound := by
        have h1 : 1 ≤ f.s := (ffp_bv64_ofInt_slt_false_iff hsI ⟨by decide, by decide⟩).mp hs1
        have h2 : f.s ≤ 256 := (ffp_bv64_ofInt_slt_false_iff ⟨by decide, by decide⟩ hsI).mp hc
        exact ⟨h1, h2⟩
      sym =>
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lox
        fsteps_nogrp; ftactic => apply ffp_wp_load64 loy
        fsteps_nogrp; ftactic => apply ffp_wp_load64 loz
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lux
        fsteps_nogrp; ftactic => apply ffp_wp_load64 luy
        fsteps_nogrp; ftactic => apply ffp_wp_load64 luz
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lvx
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lvy
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lvz
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lwx
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lwy
        fsteps_nogrp; ftactic => apply ffp_wp_load64 lwz
        fsteps_nogrp
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hoxI (B := 1024) (S := 2048) (by decide) rfl hc hOk.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hoyI (B := 1024) (S := 2048) (by decide) rfl hc hOk.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hozI (B := 1024) (S := 2048) (by decide) rfl hc hOk.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail huxI (B := 256) (S := 512) (by decide) rfl hc hOk.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail huyI (B := 256) (S := 512) (by decide) rfl hc hOk.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail huzI (B := 256) (S := 512) (by decide) rfl hc hOk.2.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hvxI (B := 256) (S := 512) (by decide) rfl hc hOk.2.2.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hvyI (B := 256) (S := 512) (by decide) rfl hc
                hOk.2.2.2.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hvzI (B := 256) (S := 512) (by decide) rfl hc
                hOk.2.2.2.2.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hwxI (B := 256) (S := 512) (by decide) rfl hc
                hOk.2.2.2.2.2.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hwyI (B := 256) (S := 512) (by decide) rfl hc
                hOk.2.2.2.2.2.2.2.2.2.2.2.1)
        · ftactic =>
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff fun hOk =>
              ffp_bv64_range_fail hwzI (B := 256) (S := 512) (by decide) rfl hc
                hOk.2.2.2.2.2.2.2.2.2.2.2.2.1)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        · ftactic =>
            have hBad : ¬ FfpFrameOk f := fun hOk => hc (by
              simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_sub, ffp_bv64_ofInt_add]
              exact congrArg (BitVec.ofInt 64) hOk.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2)
            exact hQ.val 6#64 (Or.inr rfl) (ffp_fail6_iff hBad)
        ftactic =>
          rename_i ho1 ho2 ho3 hu1 hu2 hu3 hv1 hv2 hv3 hw1 hw2 hw3 h1 h2 h3 h4 h5 h6
          have h7 := hc
          have hox := ffp_bv64_range_ok hoxI (B := 1024) (S := 2048) (by decide) rfl ho1
          have hoy := ffp_bv64_range_ok hoyI (B := 1024) (S := 2048) (by decide) rfl ho2
          have hoz := ffp_bv64_range_ok hozI (B := 1024) (S := 2048) (by decide) rfl ho3
          have hux := ffp_bv64_range_ok huxI (B := 256) (S := 512) (by decide) rfl hu1
          have huy := ffp_bv64_range_ok huyI (B := 256) (S := 512) (by decide) rfl hu2
          have huz := ffp_bv64_range_ok huzI (B := 256) (S := 512) (by decide) rfl hu3
          have hvx := ffp_bv64_range_ok hvxI (B := 256) (S := 512) (by decide) rfl hv1
          have hvy := ffp_bv64_range_ok hvyI (B := 256) (S := 512) (by decide) rfl hv2
          have hvz := ffp_bv64_range_ok hvzI (B := 256) (S := 512) (by decide) rfl hv3
          have hwx := ffp_bv64_range_ok hwxI (B := 256) (S := 512) (by decide) rfl hw1
          have hwy := ffp_bv64_range_ok hwyI (B := 256) (S := 512) (by decide) rfl hw2
          have hwz := ffp_bv64_range_ok hwzI (B := 256) (S := 512) (by decide) rfl hw3
          have hB2 : ∀ a b : Int, ffpInBound a 256 → ffpInBound b 256 →
            ffpInBound (a * b) 65536 := by
            intro a b ha hb
            unfold ffpInBound at *
            have h1 := Int.mul_le_mul (a := max a (-a)) (b := 256) (c := max b (-b)) (d := 256)
            by_cases ha0 : 0 ≤ a <;> by_cases hb0 : 0 ≤ b
            · have := Int.mul_le_mul ha.2 hb.2 hb0 (by decide : (0 : Int) ≤ 256)
              have := Int.mul_nonneg ha0 hb0; omega
            · have hnb : 0 ≤ -b := by omega
              have := Int.mul_le_mul ha.2 (show -b ≤ 256 by omega) hnb (by decide)
              have := Int.mul_nonneg ha0 hnb; rw [Int.mul_neg] at *; omega
            · have hna : 0 ≤ -a := by omega
              have := Int.mul_le_mul (show -a ≤ 256 by omega) hb.2 hb0 (by decide)
              have := Int.mul_nonneg hna hb0; rw [Int.neg_mul] at *; omega
            have hna : 0 ≤ -a := by omega
            have hnb : 0 ≤ -b := by omega
            have := Int.mul_le_mul (show -a ≤ 256 by omega) (show -b ≤ 256 by omega) hnb (by decide)
            have := Int.mul_nonneg hna hnb; rw [Int.neg_mul_neg] at *; omega
          have hB3 : ∀ a b c : Int, ffpInBound a 256 → ffpInBound b 256 → ffpInBound c 256 →
              ffpInBound (a * b * c) 16777216 := by
            intro a b c ha hb hc'
            have hab := hB2 a b ha hb; unfold ffpInBound at *
            by_cases h0 : 0 ≤ a * b <;> by_cases hc0 : 0 ≤ c
            · have := Int.mul_le_mul hab.2 hc'.2 hc0 (by decide : (0 : Int) ≤ 65536)
              have := Int.mul_nonneg h0 hc0; omega
            · have hnc : 0 ≤ -c := by omega
              have := Int.mul_le_mul hab.2 (show -c ≤ 256 by omega) hnc (by decide)
              have := Int.mul_nonneg h0 hnc; rw [Int.mul_neg] at *; omega
            · have hn : 0 ≤ -(a * b) := by omega
              have := Int.mul_le_mul (show -(a * b) ≤ 65536 by omega) hc'.2 hc0 (by decide)
              have := Int.mul_nonneg hn hc0; rw [Int.neg_mul] at *; omega
            have hn : 0 ≤ -(a * b) := by omega
            have hnc : 0 ≤ -c := by omega
            have := Int.mul_le_mul (show -(a *
              b) ≤ 65536 by omega) (show -c ≤ 256 by omega) hnc (by decide)
            have := Int.mul_nonneg hn hnc; rw [Int.neg_mul_neg] at *; omega
          have hsIn : ffpInBound f.s 256 := ⟨by have := hsB.1; omega, hsB.2⟩
          have hs2B := hB2 f.s f.s hsIn hsIn
          have hs3B := hB3 f.s f.s f.s hsIn hsIn hsIn
          have hOk : FfpFrameOk f := by
            refine ⟨hsB, hox, hoy, hoz, hux, huy, huz, hvx, hvy, hvz, hwx, hwy, hwz,
              ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
            · simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add] at h1
              have a1 := hB2 f.ux f.ux hux hux; have a2 := hB2 f.uy f.uy huy huy; have a3 := hB2
                f.uz f.uz huz huz
              unfold ffpInBound at a1 a2 a3 hs2B
              exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp h1
            · simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add] at h2
              have a1 := hB2 f.vx f.vx hvx hvx; have a2 := hB2 f.vy f.vy hvy hvy; have a3 := hB2
                f.vz f.vz hvz hvz
              unfold ffpInBound at a1 a2 a3 hs2B
              exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp h2
            · simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add] at h3
              have a1 := hB2 f.wx f.wx hwx hwx; have a2 := hB2 f.wy f.wy hwy hwy; have a3 := hB2
                f.wz f.wz hwz hwz
              unfold ffpInBound at a1 a2 a3 hs2B
              exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp h3
            · simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add] at h4
              have a1 := hB2 f.ux f.vx hux hvx; have a2 := hB2 f.uy f.vy huy hvy; have a3 := hB2
                f.uz f.vz huz hvz
              unfold ffpInBound at a1 a2 a3
              exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp h4
            · simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add] at h5
              have a1 := hB2 f.ux f.wx hux hwx; have a2 := hB2 f.uy f.wy huy hwy; have a3 := hB2
                f.uz f.wz huz hwz
              unfold ffpInBound at a1 a2 a3
              exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp h5
            · simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_add] at h6
              have a1 := hB2 f.vx f.wx hvx hwx; have a2 := hB2 f.vy f.wy hvy hwy; have a3 := hB2
                f.vz f.wz hvz hwz
              unfold ffpInBound at a1 a2 a3
              exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by decide, by decide⟩).mp h6
            simp only [ffp_bv64_ofInt_mul, ffp_bv64_ofInt_sub, ffp_bv64_ofInt_add] at h7
            have d1 := hB3 f.ux f.vy f.wz hux hvy hwz; have d2 := hB3 f.ux f.vz f.wy hux hvz hwy
            have d3 := hB3 f.uy f.vx f.wz huy hvx hwz; have d4 := hB3 f.uy f.vz f.wx huy hvz hwx
            have d5 := hB3 f.uz f.vx f.wy huz hvx hwy; have d6 := hB3 f.uz f.vy f.wx huz hvy hwx
            unfold ffpInBound at d1 d2 d3 d4 d5 d6 hs3B
            have heq : f.ux * (f.vy * f.wz - f.vz * f.wy) - f.uy * (f.vx * f.wz - f.vz * f.wx) +
                f.uz * (f.vx * f.wy - f.vy * f.wx) =
                f.ux * f.vy * f.wz - f.ux * f.vz * f.wy - (f.uy * f.vx * f.wz -
                  f.uy * f.vz * f.wx) +
                (f.uz * f.vx * f.wy - f.uz * f.vy * f.wx) := by grind
            exact (ffp_bv64_ofInt_eq_iff ⟨by omega, by omega⟩ ⟨by omega, by omega⟩).mp h7
          exact hQ.val 1#64 (Or.inl rfl) ⟨fun _ => hOk, fun _ => rfl⟩

/-! ## 3. Patch Metadata & AABB Certifier WP Proofs (`7`–`8`) -/

private theorem ffp_word64Slots_to_list (p : BitVec 64) :
    ∀ (n : Nat) {m : Mem 64}, FfpWord64Slots p n m →
      ∃ ws : List (BitVec 64), ws.length = n ∧ array64 p ws m
  | 0, _, hm => ⟨[], rfl, hm⟩
  | n + 1, _, hm => by
    obtain ⟨m1, m2, hu, hdj, ⟨v, hv⟩, hrest⟩ := sep_iff.mp hm
    obtain ⟨ws, hlen, harr⟩ := ffp_word64Slots_to_list (p + 8#64) n hrest
    exact ⟨v :: ws, by simp [hlen], sep_iff.mpr ⟨m1, m2, hu, hdj, hv, harr⟩⟩

private theorem ffp_array64_snoc (p : BitVec 64) (ws : List (BitVec 64)) (v : BitVec 64) :
    array64 p (ws ++ [v]) = (array64 p ws ⋆ cell64 (p + BitVec.ofNat 64 (8 * ws.length)) v) := by
  induction ws generalizing p with
  | nil => simp only [List.nil_append, array64, List.length_nil, Nat.mul_zero, BitVec.add_zero,
    sep_emp, emp_sep]
  | cons w rest ih =>
    simp only [List.cons_append, array64, ih, List.length_cons]
    have haddr : p + (8 : BitVec 64) + BitVec.ofNat 64 (8 * rest.length) =
        p + BitVec.ofNat 64 (8 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [haddr, sep_assoc]

private theorem ffp_ratPt3ArrayAt_snoc (p : BitVec 64) (qs : List FfpRatPt3) (q : FfpRatPt3) :
    FfpRatPt3ArrayAt p (qs ++ [q]) =
      (FfpRatPt3ArrayAt p qs ⋆ FfpRatPt3At (p + BitVec.ofNat 64 (32 * qs.length)) q) := by
  induction qs generalizing p with
  | nil => simp only [List.nil_append, FfpRatPt3ArrayAt, List.length_nil, Nat.mul_zero,
    BitVec.add_zero, sep_emp, emp_sep]
  | cons x rest ih =>
    simp only [List.cons_append, FfpRatPt3ArrayAt, ih, List.length_cons]
    have haddr : p + 32#64 + BitVec.ofNat 64 (32 * rest.length) =
        p + BitVec.ofNat 64 (32 * (rest.length + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
    rw [haddr, sep_assoc]

private theorem ffp_knot_cmp_wp {Γ : Env} {Q : Cont [i64]}
    {X : String → (as : List Ty) → Tup Val as → Mem 64 → Prop}
    {m : Mem 64} {J : Cont [i64]} {k d : BitVec 64}
    (hd1 : 1 ≤ d.toNat) (hd3 : d.toNat ≤ 3) (hk : k.toNat < 8)
    (hJ : ∀ v, v = BitVec.ofNat 64 (ffpClampedKnotAt d.toNat k.toNat) → J (v, ()) m) :
    wp Γ Q X
      (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 .bool rfl,
                   args := (Arg.var k, Arg.var (d + 1), ()) } fun p =>
       Expr.jnz (Arg.var p.1)
         (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                      args := (Arg.imm 2, Arg.var (d + 1), ()) } fun p2 =>
          Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 .bool rfl,
                      args := (Arg.var k, Arg.var p2.1, ()) } fun p3 =>
          Expr.jnz (Arg.var p3.1) (Expr.jump J (Arg.imm 1, ())) (Expr.jump J (Arg.imm 0, ())))
         (Expr.jump J (Arg.imm 0, ()))) m := by
  have h1N : (1 : BitVec 64).toNat = 1 := rfl
  have h2N : (2 : BitVec 64).toNat = 2 := rfl
  sym =>
    fsteps_nogrp
    · ftactic =>
        rename_i hge
        rw [h1N] at hge; rw [h1N, h2N] at hc
        have h1 : d.toNat + 1 ≤ k.toNat := by omega
        have h2 : k.toNat < 2 * (d.toNat + 1) := by omega
        unfold ffpClampedKnotAt; dsimp only; rw [ite_eq_left ⟨h1, h2⟩]; rfl
    · ftactic =>
        rw [h1N, h2N] at hc
        have h2 : ¬ k.toNat < 2 * (d.toNat + 1) := by omega
        unfold ffpClampedKnotAt; dsimp only; rw [ite_eq_right (fun ⟨_, h⟩ => h2 h)]; rfl
    ftactic =>
      rw [h1N] at hc
      have h1 : ¬ d.toNat + 1 ≤ k.toNat := by omega
      unfold ffpClampedKnotAt; dsimp only; rw [ite_eq_right (fun ⟨h, _⟩ => h1 h)]; rfl

/-- 7. WP proof for `brep_ffp_init_patch_meta`. -/
public theorem brep_ffp_init_patch_meta_wp (Γ : Env) :
    ∀ xs m Q X, brepFfpInitPatchMetaSpec xs m Q X →
      Func.wp Γ brep_ffp_init_patch_meta.body xs m Q X := by
  dsimp only [brep_ffp_init_patch_meta]
  rintro ⟨pPtr, du, dv, pid, sf, ⟨⟩⟩ m Q X ⟨R, hdu1, hdu3, hdv1, hdv3, hm0, hQ0⟩
  have hQ : FfpHoldQ _ := ⟨hQ0⟩; clear hQ0
  -- Split FfpPatchSlot into its 5 components
  obtain ⟨mH, mRest1, hu1, hdj1, hHdrS, hR1⟩ := sep_iff.mp (by
    unfold FfpPatchSlot at hm0; fperm hm0 :
      (FfpWord64Slots pPtr 8 ⋆ (FfpBox3Slot (pPtr + 64#64) ⋆ FfpWord64Slots (pPtr + 128#64) 8 ⋆
        FfpWord64Slots (pPtr + 192#64) 8 ⋆ FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R)) m)
  obtain ⟨hws, hwsL, hwsA⟩ := ffp_word64Slots_to_list pPtr 8 hHdrS
  obtain ⟨mB, mRest2, hu2, hdj2, hBoxS, hR2⟩ := sep_iff.mp (by
    fperm hR1 : (FfpBox3Slot (pPtr + 64#64) ⋆ (FfpWord64Slots (pPtr + 128#64) 8 ⋆
      FfpWord64Slots (pPtr + 192#64) 8 ⋆ FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R)) mRest1)
  obtain ⟨bws, bwsL, bwsA⟩ := hBoxS
  match hws, hwsL, hwsA, bws, bwsL, bwsA with
  | [h0, h1, h2, h3, h4, h5, h6, h7], _, hwsA, [b0, b1, b2, b3, b4, b5, b6, b7], _, bwsA =>
    rw [ffp_array64_eight_eq] at hwsA bwsA
    have hmInit :
        (cell64 pPtr h0 ⋆ cell64 (pPtr + 8#64) h1 ⋆ cell64 (pPtr + 16#64) h2 ⋆
         cell64 (pPtr + 24#64) h3 ⋆ cell64 (pPtr + 32#64) h4 ⋆ cell64 (pPtr + 40#64) h5 ⋆
         cell64 (pPtr + 48#64) h6 ⋆ cell64 (pPtr + 56#64) h7 ⋆
         cell64 (pPtr + 64#64) b0 ⋆ cell64 (pPtr + 72#64) b1 ⋆ cell64 (pPtr + 80#64) b2 ⋆
         cell64 (pPtr + 88#64) b3 ⋆ cell64 (pPtr + 96#64) b4 ⋆ cell64 (pPtr + 104#64) b5 ⋆
         cell64 (pPtr + 112#64) b6 ⋆ cell64 (pPtr + 120#64) b7 ⋆
         FfpWord64Slots (pPtr + 128#64) 8 ⋆ FfpWord64Slots (pPtr + 192#64) 8 ⋆
         FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R) m := by
      have ha72 : pPtr + 64#64 + 8#64 = pPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
      have ha80 : pPtr + 64#64 + 16#64 = pPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
      have ha88 : pPtr + 64#64 + 24#64 = pPtr + 88#64 := by rw [BitVec.add_assoc]; rfl
      have ha96 : pPtr + 64#64 + 32#64 = pPtr + 96#64 := by rw [BitVec.add_assoc]; rfl
      have ha104 : pPtr + 64#64 + 40#64 = pPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
      have ha112 : pPtr + 64#64 + 48#64 = pPtr + 112#64 := by rw [BitVec.add_assoc]; rfl
      have ha120 : pPtr + 64#64 + 56#64 = pPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
      rw [ha72, ha80, ha88, ha96, ha104, ha112, ha120] at bwsA
      have hComb := sep_iff.mpr ⟨mH, mRest1, hu1, hdj1, hwsA,
        sep_iff.mpr ⟨mB, mRest2, hu2, hdj2, bwsA, hR2⟩⟩
      fperm hComb
    dsimp only [Func.wp, brep_ffp_init_patch_meta_body]
    sym =>
      fsteps_nogrp
      -- FrameCalc handles the 16 header + aabb stores automatically via hmInit!
      ftactic =>
        -- Loop 1: k = 0..7 writing knots_u[k] and knots_v[k]
        rename_i mK0 hmK0
        have hHdrAt : FfpPatchHdrAt pPtr du.toNat dv.toNat pid.toNat
            (2 * (du.toNat + 1)) (2 * (dv.toNat + 1)) sf.toNat 0 0 mK0 → True := fun _ => trivial
        let HdrBox : Mem 64 → Prop :=
          FfpPatchHdrAt pPtr du.toNat dv.toNat pid.toNat
            (2 * (du.toNat + 1)) (2 * (dv.toNat + 1)) sf.toNat 0 0 ⋆
          FfpBox3At (pPtr + 64#64)
            { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
              scaleDen := 1, pad := 0 }
        have hmHB : (HdrBox ⋆ FfpWord64Slots (pPtr + 128#64) 8 ⋆
            FfpWord64Slots (pPtr + 192#64) 8 ⋆ FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R) mK0 := by
          have ha72 : pPtr + 64#64 + 8#64 = pPtr + 72#64 := by rw [BitVec.add_assoc]; rfl
          have ha80 : pPtr + 64#64 + 16#64 = pPtr + 80#64 := by rw [BitVec.add_assoc]; rfl
          have ha88 : pPtr + 64#64 + 24#64 = pPtr + 88#64 := by rw [BitVec.add_assoc]; rfl
          have ha96 : pPtr + 64#64 + 32#64 = pPtr + 96#64 := by rw [BitVec.add_assoc]; rfl
          have ha104 : pPtr + 64#64 + 40#64 = pPtr + 104#64 := by rw [BitVec.add_assoc]; rfl
          have ha112 : pPtr + 64#64 + 48#64 = pPtr + 112#64 := by rw [BitVec.add_assoc]; rfl
          have ha120 : pPtr + 64#64 + 56#64 = pPtr + 120#64 := by rw [BitVec.add_assoc]; rfl
          have hnku : 2#64 * (du + 1#64) = BitVec.ofNat 64 (2 * (du.toNat + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
          have hnkv : 2#64 * (dv + 1#64) = BitVec.ofNat 64 (2 * (dv.toNat + 1)) := by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul, BitVec.toNat_add]
          rw [hnku, hnkv] at hmK0
          have h1 : ((cell64 pPtr du ⋆ cell64 (pPtr + 8#64) dv ⋆ cell64 (pPtr + 16#64) pid ⋆
              cell64 (pPtr + 24#64) (BitVec.ofNat 64 (2 * (du.toNat + 1))) ⋆
              cell64 (pPtr + 32#64) (BitVec.ofNat 64 (2 * (dv.toNat + 1))) ⋆
              cell64 (pPtr + 40#64) sf ⋆ cell64 (pPtr + 48#64) 0#64 ⋆
              cell64 (pPtr + 56#64) 0#64) ⋆
             ((cell64 (pPtr + 64#64) 0#64 ⋆ cell64 (pPtr + 72#64) 0#64 ⋆
               cell64 (pPtr + 80#64) 0#64 ⋆ cell64 (pPtr + 88#64) 0#64 ⋆
               cell64 (pPtr + 96#64) 0#64 ⋆ cell64 (pPtr + 104#64) 0#64 ⋆
               cell64 (pPtr + 112#64) 1#64 ⋆ cell64 (pPtr + 120#64) 0#64) ⋆
              (FfpWord64Slots (pPtr + 128#64) 8 ⋆ FfpWord64Slots (pPtr + 192#64) 8 ⋆
               FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R))) mK0 := by fperm hmK0
          obtain ⟨m1, m2, huA, hdjA, hH1, hB1⟩ := sep_iff.mp h1
          obtain ⟨m3, m4, huB, hdjB, hB2, hR3⟩ := sep_iff.mp hB1
          have hHAt : FfpPatchHdrAt pPtr du.toNat dv.toNat pid.toNat
              (2 * (du.toNat + 1)) (2 * (dv.toNat + 1)) sf.toNat 0 0 m1 := by
            refine ⟨du.isLt, dv.isLt, pid.isLt, by omega, by omega, sf.isLt, by decide, by decide,
              ?_⟩
            rw [ffp_array64_eight_eq]; simpa using hH1
          have hBAt : FfpBox3At (pPtr + 64#64)
              { xmin := 0, xmax := 0, ymin := 0, ymax := 0, zmin := 0, zmax := 0
                scaleDen := 1, pad := 0 } m3 := by
            refine ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
              ⟨by decide, by decide⟩, ⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
              ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ?_⟩
            rw [ffp_array64_eight_eq, ha72, ha80, ha88, ha96, ha104, ha112, ha120]; exact hB2
          have hRes := sep_iff.mpr ⟨m1, m2, huA, hdjA, hHAt, sep_iff.mpr ⟨m3, m4, huB, hdjB, hBAt,
            hR3⟩⟩
          fperm hRes
        floop_inv
          (inv := fun (k, ()) ml =>
            k.toNat ≤ 8 ∧
            (HdrBox ⋆
             array64 (pPtr +
               128#64) (((List.range k.toNat).map (ffpClampedKnotAt du.toNat)).map (BitVec.ofNat
                 64)) ⋆
             FfpWord64Slots (pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat)) (8 - k.toNat) ⋆
             array64 (pPtr +
               192#64) (((List.range k.toNat).map (ffpClampedKnotAt dv.toNat)).map (BitVec.ofNat
                 64)) ⋆
             FfpWord64Slots (pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat)) (8 - k.toNat) ⋆
             FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R) ml)
          (μ := fun (k, ()) => 8 - k.toNat)
        · fjump; exact ⟨Nat.zero_le 8, by simp [sep_emp]; fperm hmHB⟩
        rename_i k ml ih hkLe hmL
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hkLt : k.toNat < 8 := by exact hc
              have hSub : 8 - k.toNat = (8 - (k.toNat + 1)) + 1 := by omega
              rw [hSub, ffp_word64Slots_split, ffp_word64Slots_split] at hmL
              obtain ⟨mKu, mRestK1, huK1, hdjK1, ⟨vku, hVku⟩, hRestK1⟩ := sep_iff.mp (by
                fperm hmL : ((fun m => ∃ v, cell64 (pPtr + 128#64 +
                  BitVec.ofNat 64 (8 * k.toNat)) v m) ⋆ _) ml)
              obtain ⟨mKv, mRestK2, huK2, hdjK2, ⟨vkv, hVkv⟩, hRestK2⟩ := sep_iff.mp (by
                fperm hRestK1 : ((fun m => ∃ v, cell64 (pPtr + 192#64 +
                  BitVec.ofNat 64 (8 * k.toNat)) v m) ⋆ _) mRestK1)
              have hCellStep : (cell64 (pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat)) vku ⋆
                  cell64 (pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat)) vkv ⋆
                  (HdrBox ⋆
                   array64 (pPtr +
                     128#64) (((List.range k.toNat).map (ffpClampedKnotAt du.toNat)).map
                       (BitVec.ofNat 64)) ⋆
                   FfpWord64Slots (pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat) +
                     8#64) (8 - (k.toNat + 1)) ⋆
                   array64 (pPtr +
                     192#64) (((List.range k.toNat).map (ffpClampedKnotAt dv.toNat)).map
                       (BitVec.ofNat 64)) ⋆
                   FfpWord64Slots (pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat) +
                     8#64) (8 - (k.toNat + 1)) ⋆
                   FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R)) ml := by
                have h1 := sep_iff.mpr ⟨mKu, mRestK1, huK1, hdjK1, hVku,
                  sep_iff.mpr ⟨mKv, mRestK2, huK2, hdjK2, hVkv, hRestK2⟩⟩
                fperm h1
              have haKu : pPtr + 128#64 + k * 8#64 = pPtr + 128#64 +
                BitVec.ofNat 64 (8 * k.toNat) := by
                congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
              have haKv : pPtr + 192#64 + k * 8#64 = pPtr + 192#64 +
                BitVec.ofNat 64 (8 * k.toNat) := by
                congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_mul]; omega
              have haKuN : pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat) + 8#64 =
                  pPtr + 128#64 + BitVec.ofNat 64 (8 * (k.toNat + 1)) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_add]; omega
              have haKvN : pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat) + 8#64 =
                  pPtr + 192#64 + BitVec.ofNat 64 (8 * (k.toNat + 1)) := by
                rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
                simp [BitVec.toNat_add]; omega
              have hk1 : (k + 1#64).toNat = k.toNat + 1 := by simp [BitVec.toNat_add]; omega
              have hKuVal : ∀ b : BitVec 64,
                  (b = BitVec.ofNat 64 (ffpClampedKnotAt du.toNat k.toNat)) →
                  ∀ b2 : BitVec 64,
                  (b2 = BitVec.ofNat 64 (ffpClampedKnotAt dv.toNat k.toNat)) →
                  ∀ m', (cell64 (pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat)) b ⋆
                    cell64 (pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat)) b2 ⋆
                    (HdrBox ⋆
                     array64 (pPtr +
                       128#64) (((List.range k.toNat).map (ffpClampedKnotAt du.toNat)).map
                         (BitVec.ofNat 64)) ⋆
                     FfpWord64Slots (pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat) +
                       8#64) (8 - (k.toNat + 1)) ⋆
                     array64 (pPtr +
                       192#64) (((List.range k.toNat).map (ffpClampedKnotAt dv.toNat)).map
                         (BitVec.ofNat 64)) ⋆
                     FfpWord64Slots (pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat) +
                       8#64) (8 - (k.toNat + 1)) ⋆
                     FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R)) m' →
                  (k + 1#64).toNat ≤ 8 ∧
                  (HdrBox ⋆
                   array64 (pPtr + 128#64) (((List.range (k +
                     1#64).toNat).map (ffpClampedKnotAt du.toNat)).map (BitVec.ofNat 64)) ⋆
                   FfpWord64Slots (pPtr + 128#64 + BitVec.ofNat 64 (8 * (k +
                     1#64).toNat)) (8 - (k + 1#64).toNat) ⋆
                   array64 (pPtr + 192#64) (((List.range (k +
                     1#64).toNat).map (ffpClampedKnotAt dv.toNat)).map (BitVec.ofNat 64)) ⋆
                   FfpWord64Slots (pPtr + 192#64 + BitVec.ofNat 64 (8 * (k +
                     1#64).toNat)) (8 - (k + 1#64).toNat) ⋆
                   FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R) m' := by
                intro b hb b2 hb2 m' hm'
                rw [hk1, List.range_succ, List.map_append, List.map_append, List.map_append,
                  List.map_append,
                  List.map_singleton, List.map_singleton, List.map_singleton, List.map_singleton,
                  ffp_array64_snoc, ffp_array64_snoc]
                simp only [List.length_map, List.length_range]
                rw [← haKuN, ← haKvN, ← hb, ← hb2]
                exact ⟨by omega, by fperm hm'⟩
              have hnu : (du + 1).toNat = du.toNat + 1 := by simp [BitVec.toNat_add]; omega
              have h2nu : (2 * (du + 1)).toNat = 2 * (du.toNat + 1) := by
                simp [BitVec.toNat_mul]; omega
              have hnv : (dv + 1).toNat = dv.toNat + 1 := by simp [BitVec.toNat_add]; omega
              have h2nv : (2 * (dv + 1)).toNat = 2 * (dv.toNat + 1) := by
                simp [BitVec.toNat_mul]; omega
              have hk1' : (k + 1).toNat = k.toNat + 1 := hk1
              have h8 : (8 : BitVec 64).toNat = 8 := rfl
              let RestK : Mem 64 → Prop :=
                HdrBox ⋆
                array64 (pPtr +
                  128#64) (((List.range k.toNat).map (ffpClampedKnotAt du.toNat)).map (BitVec.ofNat
                    64)) ⋆
                FfpWord64Slots (pPtr + 128#64 + BitVec.ofNat 64 (8 * k.toNat) +
                  8#64) (8 - (k.toNat + 1)) ⋆
                array64 (pPtr +
                  192#64) (((List.range k.toNat).map (ffpClampedKnotAt dv.toNat)).map (BitVec.ofNat
                    64)) ⋆
                FfpWord64Slots (pPtr + 192#64 + BitVec.ofNat 64 (8 * k.toNat) +
                  8#64) (8 - (k.toNat + 1)) ⋆
                FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R
              rw [← haKu, ← haKv] at hCellStep
              sym =>
                fsteps_nogrp
                ftactic =>
                  apply wp_join_group (ts := [i64])
                    (P := fun (ku, ()) m1 => ml = m1 ∧
                      ku = BitVec.ofNat 64 (ffpClampedKnotAt du.toNat k.toNat))
                  · rintro _Jku ⟨ku, ⟨⟩⟩ _ ⟨rfl, hkuEq⟩
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        rename_i ml1 hml1
                        have hml1' : (cell64 (pPtr + 128#64 + k * 8#64) ku ⋆
                            cell64 (pPtr + 192#64 + k * 8#64) vkv ⋆ RestK) ml1 := by
                          dsimp only [RestK]; rw [← haKu, ← haKv]; fperm hml1
                        clear hml1 hCellStep hmL
                        generalize ml1 = mMid at hml1' ⊢
                        apply wp_join_group (ts := [i64])
                          (P := fun (kv, ()) m2 =>
                            mMid = m2 ∧ kv = BitVec.ofNat 64 (ffpClampedKnotAt dv.toNat k.toNat))
                        · rintro _Jkv ⟨kv, ⟨⟩⟩ _ ⟨rfl, hkvEq⟩
                          sym =>
                            fsteps_nogrp
                            · ftactic => omega
                            ftactic =>
                              rename_i m' hm'
                              exact hKuVal ku hkuEq kv hkvEq m' (by
                                dsimp only [RestK] at hm'; rw [haKu, haKv] at hm'; fperm hm')
                        intro _Jkv hJkv
                        exact ffp_knot_cmp_wp hdv1 hdv3 hkLt fun v hv => hJkv (v, ()) mMid ⟨rfl, hv⟩
                  intro _Jku hJku
                  exact ffp_knot_cmp_wp hdu1 hdu3 hkLt fun v hv => hJku (v, ()) ml ⟨rfl, hv⟩
          ftactic =>
            -- Loop 1 exit (`k.toNat = 8`): now run Loop 2 (`c = 0..15`) zeroing `ctrl[0..15]`!
            have h8 : (8 : BitVec 64).toNat = 8 := rfl
            have hk8 : k.toNat = 8 := by omega
            rw [hk8] at hmL
            have hKnotsDone :
                (HdrBox ⋆ FfpKnotsAt (pPtr + 128#64) (ffpClampedKnots du.toNat) ⋆
                 FfpKnotsAt (pPtr + 192#64) (ffpClampedKnots dv.toNat) ⋆
                 FfpRatPt3Slots (pPtr + 256#64) 16 ⋆ R) ml := by
              simp only [Nat.sub_self, FfpWord64Slots, sep_emp] at hmL
              obtain ⟨m1, m2, huA, hdjA, hKU, hRestA⟩ := sep_iff.mp (by fperm hmL :
                (array64 (pPtr + 128#64) _ ⋆ _) ml)
              obtain ⟨m3, m4, huB, hdjB, hKV, hRestB⟩ := sep_iff.mp (by fperm hRestA :
                (array64 (pPtr + 192#64) _ ⋆ _) m2)
              have hKUAt : FfpKnotsAt (pPtr + 128#64) (ffpClampedKnots du.toNat) m1 :=
                ⟨by simp [ffpClampedKnots], fun x hx => by
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
                  unfold ffpClampedKnotAt; dsimp only; split <;> decide, hKU⟩
              have hKVAt : FfpKnotsAt (pPtr + 192#64) (ffpClampedKnots dv.toNat) m3 :=
                ⟨by simp [ffpClampedKnots], fun x hx => by
                  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
                  unfold ffpClampedKnotAt; dsimp only; split <;> decide, hKV⟩
              have hAll := sep_iff.mpr ⟨m1, m2, huA, hdjA, hKUAt,
                sep_iff.mpr ⟨m3, m4, huB, hdjB, hKVAt, hRestB⟩⟩
              fperm hAll
            let zPt : FfpRatPt3 := { wx := 0, wy := 0, wz := 0, w := 0 }
            let PreCtrl : Mem 64 → Prop :=
              HdrBox ⋆ FfpKnotsAt (pPtr + 128#64) (ffpClampedKnots du.toNat) ⋆
              FfpKnotsAt (pPtr + 192#64) (ffpClampedKnots dv.toNat)
            floop_inv
              (inv := fun (c, ()) mc =>
                c.toNat ≤ 16 ∧
                (PreCtrl ⋆
                 FfpRatPt3ArrayAt (pPtr + 256#64) (List.replicate c.toNat zPt) ⋆
                 FfpRatPt3Slots (pPtr + 256#64 + BitVec.ofNat 64 (32 * c.toNat)) (16 - c.toNat) ⋆
                 R) mc)
              (μ := fun (c, ()) => 16 - c.toNat)
            · fjump
              exact ⟨Nat.zero_le 16, by simp [FfpRatPt3ArrayAt, sep_emp, PreCtrl]; fperm hKnotsDone⟩
            rename_i c mc ihC hcLe hmC
            sym =>
              fsteps_nogrp
              · ftactic =>
                  have hcLt : c.toNat < 16 := hc
                  have hSub : 16 - c.toNat = (16 - (c.toNat + 1)) + 1 := by omega
                  rw [hSub] at hmC
                  unfold FfpRatPt3Slots at hmC
                  obtain ⟨mPt, mRestC, huC, hdjC, ⟨pws, pwsL, pwsA⟩, hRestC⟩ := sep_iff.mp (by
                    fperm hmC : (FfpRatPt3Slot (pPtr + 256#64 + BitVec.ofNat 64 (32 * c.toNat)) ⋆
                      _) mc)
                  match pws, pwsL, pwsA with
                  | [w0, w1, w2, w3], _, pwsA =>
                    rw [ffp_array64_four_eq] at pwsA
                    let baseC := pPtr + 256#64 + BitVec.ofNat 64 (32 * c.toNat)
                    have hmCells : (cell64 baseC w0 ⋆ cell64 (baseC + 8#64) w1 ⋆
                        cell64 (baseC + 16#64) w2 ⋆ cell64 (baseC + 24#64) w3 ⋆
                        (PreCtrl ⋆ FfpRatPt3ArrayAt (pPtr + 256#64) (List.replicate c.toNat zPt) ⋆
                         FfpRatPt3Slots (baseC + 32#64) (16 - (c.toNat + 1)) ⋆ R)) mc := by
                      have h1 := sep_iff.mpr ⟨mPt, mRestC, huC, hdjC, pwsA, hRestC⟩
                      fperm h1
                    have hcAddr : pPtr + 256#64 + c * 32#64 = baseC := by
                      dsimp only [baseC]; congr 1; apply BitVec.eq_of_toNat_eq
                      simp [BitVec.toNat_mul]; omega
                    have hcNextAddr : baseC + 32#64 = pPtr + 256#64 +
                      BitVec.ofNat 64 (32 * (c.toNat + 1)) := by
                      dsimp only [baseC]; rw [BitVec.add_assoc]; congr 1
                      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; omega
                    have hc1 : (c + 1).toNat = c.toNat + 1 := by simp [BitVec.toNat_add]; omega
                    rw [← hcAddr] at hmCells
                    sym =>
                      fsteps_nogrp
                      · ftactic => omega
                      ftactic =>
                        rename_i mc' hmc'
                        rw [hcAddr] at hmc'
                        obtain ⟨mZ, mRC', huZ, hdjZ, hZCells, hRC'⟩ := sep_iff.mp (by
                          fperm hmc' : ((cell64 baseC 0#64 ⋆ cell64 (baseC + 8#64) 0#64 ⋆
                            cell64 (baseC + 16#64) 0#64 ⋆ cell64 (baseC + 24#64) 0#64) ⋆ _) mc')
                        have hZAt : FfpRatPt3At baseC zPt mZ := by
                          refine ⟨⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩,
                            ⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩, ?_⟩
                          rw [ffp_array64_four_eq]; exact hZCells
                        have hComb := sep_iff.mpr ⟨mZ, mRC', huZ, hdjZ, hZAt, hRC'⟩
                        rw [hc1, List.replicate_succ', ffp_ratPt3ArrayAt_snoc,
                          List.length_replicate, ← hcNextAddr]
                        exact ⟨by omega, by fperm hComb⟩
              ftactic =>
                have h16 : (16 : BitVec 64).toNat = 16 := rfl
                have hc16 : c.toNat = 16 := by omega
                rw [hc16] at hmC
                simp only [Nat.sub_self, FfpRatPt3Slots, sep_emp] at hmC
                have hPatchAt : (FfpPatchAt pPtr
                    { degU := du.toNat, degV := dv.toNat, patchId := pid.toNat
                      nKnotsU := 2 * (du.toNat + 1), nKnotsV := 2 * (dv.toNat + 1)
                      seamFlags := sf.toNat, pad0 := 0, pad1 := 0
                      aabb := { xmin := 0, xmax := 0, ymin := 0, ymax := 0,
                                zmin := 0, zmax := 0, scaleDen := 1, pad := 0 }
                      knotsU := ffpClampedKnots du.toNat, knotsV := ffpClampedKnots dv.toNat
                      ctrl := List.replicate 16 zPt } ⋆ R) mc := by
                  obtain ⟨mP, mR', huP, hdjP, hP, hR'⟩ := sep_iff.mp (by
                    dsimp only [PreCtrl, HdrBox] at hmC
                    fperm hmC : ((FfpPatchHdrAt pPtr du.toNat dv.toNat pid.toNat
                      (2 * (du.toNat + 1)) (2 * (dv.toNat + 1)) sf.toNat 0 0 ⋆
                      FfpBox3At (pPtr + 64#64) _ ⋆ FfpKnotsAt (pPtr + 128#64) _ ⋆
                      FfpKnotsAt (pPtr + 192#64) _ ⋆ FfpRatPt3ArrayAt (pPtr + 256#64) _) ⋆ R) mc)
                  exact sep_iff.mpr ⟨mP, mR', huP, hdjP, ⟨by simp, hP⟩, hR'⟩
                exact hQ.val mc hPatchAt

/-! ## 4. `<= std3` Compile-Time Axiom Guards -/

#assert_std3 brep_ffp_cmp_mul_u64_wp
#assert_std3 brep_ffp_le_mul_iu_wp
#assert_std3 brep_ffp_floor_div_wp
#assert_std3 brep_ffp_ceil_div_wp
#assert_std3 brep_ffp_bernstein_scaled_wp
#assert_std3 brep_ffp_check_frame_wp
#assert_std3 brep_ffp_init_patch_meta_wp

#assert_std3 ffp_wp_load64
#assert_std3 ffp_wp_store64
#assert_std3 ffp_bv64_ofNat_toNat
#assert_std3 ffp_bv64_ofInt_toInt
#assert_std3 ffp_bv64_ofInt_mul
#assert_std3 ffp_bv64_ofInt_add
#assert_std3 ffp_bv64_ofInt_sub
#assert_std3 ffp_bv64_ofInt_eq_iff
#assert_std3 ffp_bv64_ofInt_slt_true_iff
#assert_std3 ffp_bv64_ofInt_slt_false_iff
#assert_std3 ffp_bv64_ofInt_toNat_nonneg
#assert_std3 ffp_bv64_shift_le_iff
#assert_std3 ffp_bv64_range_ok
#assert_std3 ffp_bv64_range_fail
#assert_std3 ffp_bv64_pos_bound_iff
#assert_std3 ffp_fail6_iff
#assert_std3 ffp_fail5_iff
#assert_std3 ffp_fail7_iff
#assert_std3 ffp_array64_four_eq
#assert_std3 ffp_array64_eight_eq
#assert_std3 ffp_word64Slots_split
#assert_std3 ffp_ratPt3ArrayAt_load

end LeanQbe.T.Examples.BRep.Proofs
