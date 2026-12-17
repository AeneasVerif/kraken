/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BRep.Src.QuadricSurf
public import LeanQbe.T.Examples.BRep.Spec.QuadricSurf
public import LeanQbe.T.Examples.BRep.Spec.Tier0
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.FrameCalcExt.MonoPool
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas

/-!
# FrameCalc V2.10b WP Proofs — Exact Stereographic `(1,1,2)` Quadrics, Torus Inverse, & 2-ULP Guard
  (`BRep/Proofs/QuadricSurfWp.lean`)

`Γ`-parametric `FrameCalc` V2.10b (`<= std3`, `0 sorry`, `#assert_std3`) WP proofs for all `4`
functions in `BRep/Src/QuadricSurf.lean` against `BRep/Spec/QuadricSurf.lean`:
1. `brep_f64_ulp_within_2_wp`: pure-GPR dual-arch exact 2-ULP IEEE-754 fingerprint guard.
2. `brep_stereo_arc90_eval_rat_wp`: exact rational quarter-circle `x(t) = r*(1-t^2)/(1+t^2)`,
   `y(t) = r*(2*t)/(1+t^2)` (unconditionally certifying `(1 + t^2).num ≠ 0`).
3. `brep_plane_eval_rat_wp`: exact rational plane frame evaluation `O + u*U + v*V`.
4. `brep_torus_inv_rho_rat_wp`: exact pure-rational torus major-radius pullback (0 square roots!).
5. `brepQuadricSurfSegCert` + `brepQuadricSurf_allFns_wf` + `brepQuadricSurfSpecs_sigs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.BRep.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC

/-! ## 1. Private Pure Math, Pool-Monotonicity, & `BigRat` Call Combinators -/

private theorem bv64_exp_mask_eq_iff (u : BitVec 64) :
    (u &&& 0x7FF0000000000000#64 = 0x7FF0000000000000#64) ↔
      ((u >>> 52) &&& 0x7FF#64 = 0x7FF#64) := by
  have hm : (0x7FF0000000000000#64 : BitVec 64) = (0x7FF#64 : BitVec 64) <<< 52 := rfl
  rw [hm]
  constructor
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i _hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
    by_cases hlt : i < 11
    · have h52 : 52 + i < 64 := Nat.lt_of_lt_of_le (Nat.add_lt_add_left hlt 52) (by decide)
      have hnl : ¬ (52 + i < 52) := Nat.not_lt_of_ge (Nat.le_add_right 52 i)
      have hbi := congrArg (fun x : BitVec 64 => x.getLsbD (52 + i)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hnl, Nat.add_sub_cancel_left,
        decide_false, Bool.not_false, Bool.true_and, h52, decide_true] at hbi
      exact hbi
    · have hge : 11 ≤ i := Nat.le_of_not_lt hlt
      have h0 : (0x7FF#64 : BitVec 64).getLsbD i = false := by
        simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.testBit, Nat.shiftRight_eq_div_pow]
        have hlt2 : 0x7FF < 2 ^ i :=
          Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (by decide) hge)
        rw [Nat.mod_eq_of_lt (by decide), Nat.div_eq_of_lt hlt2]; rfl
      simp [h0]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
    by_cases h52 : 52 ≤ i
    · have hnl : ¬ (i < 52) := Nat.not_lt_of_ge h52
      have hbi := congrArg (fun x : BitVec 64 => x.getLsbD (i - 52)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, Nat.add_sub_of_le h52] at hbi
      simp only [hnl, decide_false, Bool.not_false, Bool.true_and]
      exact hbi
    · have hlt : i < 52 := Nat.lt_of_not_ge h52
      simp only [hlt, decide_true, Bool.not_true, Bool.false_and, Bool.and_false]

private theorem f64_expMask_eq_iff_not_finite (u : BitVec 64) :
    (u &&& 0x7FF0000000000000#64 = 0x7FF0000000000000#64) ↔ f64BitsIsFinite u = false := by
  rw [bv64_exp_mask_eq_iff]
  unfold f64BitsIsFinite f64ExpBits
  have hle : ((u >>> 52) &&& 0x7FF#64).toNat ≤ 2047 := by
    rw [BitVec.toNat_and, show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))
  constructor
  · intro heq
    rw [heq, show (0x7FF#64 : BitVec 64).toNat = 2047 by decide]
    decide
  · intro hfalse
    have hge : ¬ ((u >>> 52) &&& 0x7FF#64).toNat < 2047 := decide_eq_false_iff_not.mp hfalse
    apply BitVec.eq_of_toNat_eq
    rw [show (0x7FF#64 : BitVec 64).toNat = 2047 by decide]
    exact Nat.le_antisymm hle (Nat.le_of_not_lt hge)

private theorem wp_join1_pure {Γ : Env} {rs : List Ty} {t : Ty} {Q : Post rs} {X : XPost}
    {m : Mem 64} {bodies : Tup Cont [[t]] → Blocks Val Cont rs [[t]]}
    {entry : Tup Cont [[t]] → Expr Val Cont rs} (v : Val t)
    (hbody : ∀ J : Cont [t], wp Γ Q X (Blocks.get (bodies (J, ())) .here (v, ())) m)
    (hentry : ∀ J : Cont [t], J (v, ()) m → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[t]]) bodies entry) m :=
  wp_join_state_pure (α := Unit) (proj := fun _ => (v, ())) (Inv := fun _ => True)
    (fun J _ _ => hbody J) (fun J hJ => hentry J (hJ () trivial))

private theorem rat_sq_nonneg (q : Rat) : (0 : Rat) ≤ q * q := by
  by_cases h : (0 : Rat) ≤ q
  · exact Rat.mul_nonneg h h
  · have hle : q ≤ 0 := Rat.le_of_lt (Rat.not_le.mp h)
    have hneg : (0 : Rat) ≤ -q := by
      have h1 := (Rat.add_le_add_right (c := -q)).mpr hle
      rwa [Rat.add_neg_cancel, Rat.zero_add] at h1
    have hmul : (0 : Rat) ≤ (-q) * (-q) := Rat.mul_nonneg hneg hneg
    rwa [Rat.neg_mul, Rat.mul_neg, Rat.neg_neg] at hmul

private theorem stereo_den_toRat_ne_zero (t : BigRat) :
    (1 : Rat) + t.toRat * t.toRat ≠ 0 := by
  intro h0
  have hsq : (0 : Rat) ≤ t.toRat * t.toRat := rat_sq_nonneg t.toRat
  have h1 : (1 : Rat) ≤ (1 : Rat) + t.toRat * t.toRat := by
    have hadd := (Rat.add_le_add_left (c := (1 : Rat))).mpr hsq
    rwa [Rat.add_zero] at hadd
  rw [h0] at h1
  exact absurd h1 (by decide)

private theorem stereo_den_num_ne_zero (t : BigRat) :
    ((BigRat.ofInt 1).add (t.mul t)).num ≠ 0 := by
  intro h0
  have hrat : ((BigRat.ofInt 1).add (t.mul t)).toRat = 0 :=
    (bigRat_ofRat_num_eq_zero_iff _).mp (by simpa [BigRat.ofRat_toRat] using h0)
  rw [BigRat.toRat_add, BigRat.toRat_ofInt, BigRat.toRat_mul] at hrat
  exact stereo_den_toRat_ne_zero t (by simpa using hrat)

private theorem bigRat_num_ne_zero_iff_toRat_ne_zero (q : BigRat) :
    q.num ≠ 0 ↔ q.toRat ≠ 0 := by
  have h := bigRat_ofRat_num_eq_zero_iff q.toRat
  rw [BigRat.ofRat_toRat] at h
  exact not_congr h

private theorem torus_den_num_ne_zero {rMaj : BigRat} (h : rMaj.num ≠ 0) :
    ((BigRat.ofInt 2).mul rMaj).num ≠ 0 := by
  rw [bigRat_num_ne_zero_iff_toRat_ne_zero, BigRat.toRat_mul, BigRat.toRat_ofInt]
  have hr : rMaj.toRat ≠ 0 := (bigRat_num_ne_zero_iff_toRat_ne_zero rMaj).mp h
  intro h2
  rcases Rat.mul_eq_zero.mp h2 with h0 | h0
  · exact absurd h0 (by decide)
  · exact hr h0

private theorem biDenotes_two (st : PoolState) : BigInt.Denotes st 5#64 2 :=
  Or.inl ⟨by unfold isInlineInt; decide, by decide⟩

private theorem biDenotes_eq_biZero_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 1#64 ↔ z = 0 := by
  constructor
  · intro hh; subst hh
    rcases hd with ⟨hinl, heq⟩ | ⟨_, _, hand, _⟩
    · exact (encodeInline_eq_one_iff hinl).mp heq.symm
    · exact absurd hand (by decide)
  · intro hz; subst hz
    rcases hd with ⟨_, rfl⟩ | ⟨hni, _⟩
    · exact encodeInline_zero
    · exact absurd isInlineInt_zero hni

private theorem bigRat_at_eq_atRat (st : PoolState) (p : BitVec 64) (q : BigRat) :
    BigRat.At st p q = BigRat.AtRat st p q.toRat := by
  unfold BigRat.AtRat
  rw [BigRat.ofRat_toRat]

private theorem bigRat_ofRat_add_toRat (a b : BigRat) :
    BigRat.ofRat (a.toRat + b.toRat) = a.add b := by
  rw [bigRat_ofRat_add, BigRat.ofRat_toRat, BigRat.ofRat_toRat]

private theorem bigRat_ofRat_sub_toRat (a b : BigRat) :
    BigRat.ofRat (a.toRat - b.toRat) = a.sub b := by
  rw [bigRat_ofRat_sub, BigRat.ofRat_toRat, BigRat.ofRat_toRat]

private theorem bigRat_ofRat_mul_toRat (a b : BigRat) :
    BigRat.ofRat (a.toRat * b.toRat) = a.mul b := by
  rw [bigRat_ofRat_mul, BigRat.ofRat_toRat, BigRat.ofRat_toRat]

private theorem bigRat_ofRat_div_toRat (a b : BigRat) (hb : b.num ≠ 0) :
    BigRat.ofRat (a.toRat / b.toRat) = a.div b hb := by
  have hb' : (BigRat.ofRat b.toRat).num ≠ 0 := by rwa [BigRat.ofRat_toRat]
  rw [bigRat_ofRat_div a.toRat b.toRat hb']
  simp only [BigRat.ofRat_toRat]

private theorem bigRatBinPre_sqr {st : PoolState} {out a : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m) :
    out ≠ a ∧ (BigRatBinPre st out a a qa qa ⋆ R) m := by
  have h1 := bigRat_slot_atRat_sep_ne hm
  refine ⟨h1, ?_⟩
  unfold BigRatBinPre
  simp only [h1, ↓reduceIte]
  have h0 : ((BigRat.Slot out ⋆ BigRat.AtRat st a qa) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hm1⟩, hm2⟩

private theorem bigRatBinPost_sqr {st : PoolState} {out a : BitVec 64} {qa qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinPost st out a a qa qa qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm
  simp only [h1, ↓reduceIte] at hm
  exact fperm% hm

private theorem bigRatBinFail_sqr {st : PoolState} {out a : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinFail st out a a qa qa ⋆ R) m) :
    (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm
  simp only [h1, ↓reduceIte] at hm
  exact fperm% hm

/-! ### Explicit Zero-Typeclass Pool-Monotonicity & Slot-Scrubbing Combinators -/

private abbrev PoolMono (P : PoolState → Mem 64 → Prop) : Prop :=
  ∀ s1 s2 : PoolState, s1.Extends s2 → ∀ m : Mem 64, P s1 m → P s2 m

private theorem m_const (P : Mem 64 → Prop) : PoolMono (fun _ => P) :=
  fun _ _ _ _ h => h

private theorem m_at (p : BitVec 64) (q : BigRat) : PoolMono (fun st => BigRat.At st p q) :=
  fun _ _ hExt _ h => BigRat.At.mono hExt h

private theorem m_sep {P Q : PoolState → Mem 64 → Prop}
    (hP : PoolMono P) (hQ : PoolMono Q) : PoolMono (fun st => P st ⋆ Q st) :=
  fun s1 s2 hExt _ hm => sep_mono (hP s1 s2 hExt) (sep_mono_r (hQ s1 s2 hExt) hm)

private theorem m_vec3 (p : BitVec 64) (v : BigRat × BigRat × BigRat) :
    PoolMono (fun st => Vec3RatAt st p v) :=
  m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)

private theorem sep_mono_rr {A B C D : Mem 64 → Prop} (h : ∀ m, C m → D m) {m : Mem 64}
    (hm : (A ⋆ (B ⋆ C)) m) : (A ⋆ (B ⋆ D)) m :=
  sep_mono_r (fun _ hbc => sep_mono_r h hbc) hm

private theorem bigRat_at_to_slot {st : PoolState} {p : BitVec 64} {q : BigRat} (m : Mem 64) :
    BigRat.At st p q m → BigRat.Slot p m
  | ⟨hn, hd, hm1, _, _⟩ => ⟨hn, hd, hm1⟩

private theorem scrub1 {st : PoolState} {p : BitVec 64} {q : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.At st p q ⋆ R) m) : (BigRat.Slot p ⋆ R) m :=
  sep_mono bigRat_at_to_slot h

private theorem scrub2 {st : PoolState} {p1 p2 : BitVec 64} {q1 q2 : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.At st p1 q1 ⋆ BigRat.At st p2 q2 ⋆ R) m) :
    (BigRat.Slot p1 ⋆ BigRat.Slot p2 ⋆ R) m :=
  sep_mono (fun _ h1 => sep_mono bigRat_at_to_slot (sep_mono_r bigRat_at_to_slot h1)) h

private theorem scrub3_at {st : PoolState} {p1 p2 p3 : BitVec 64} {q1 q2 q3 : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.At st p1 q1 ⋆ BigRat.At st p2 q2 ⋆ BigRat.At st p3 q3 ⋆ R) m) :
    (BigRat.Slot p1 ⋆ BigRat.Slot p2 ⋆ BigRat.Slot p3 ⋆ R) m :=
  sep_mono (fun _ h1 => sep_mono_r bigRat_at_to_slot (scrub2 h1)) h

private theorem scrub4_at {st : PoolState} {p1 p2 p3 p4 : BitVec 64} {q1 q2 q3 q4 : BigRat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (h : (BigRat.At st p1 q1 ⋆ BigRat.At st p2 q2 ⋆ BigRat.At st p3 q3 ⋆
          BigRat.At st p4 q4 ⋆ R) m) :
    (BigRat.Slot p1 ⋆ BigRat.Slot p2 ⋆ BigRat.Slot p3 ⋆ BigRat.Slot p4 ⋆ R) m :=
  sep_mono (fun _ h1 => sep_mono_r bigRat_at_to_slot (scrub3_at h1)) h

private theorem bigRatSlots3_eq (p : BitVec 64) :
    BigRatSlotsAt p 3 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  have h2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2]
  exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem bigRatSlots6_eq (p : BitVec 64) :
    BigRatSlotsAt p 6 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
       BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  have h2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 32#64 + 16#64 = p + 48#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h5 : p + 64#64 + 16#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2, h3, h4, h5]
  exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem scr_off0 (p : BitVec 64) : (p + 0#64 * (16 : BitVec 64), ()).fst = p := by simp

private theorem scr_off0_den (p : BitVec 64) :
    (p + 0#64 * (16 : BitVec 64) + (8 : BitVec 64), ()).fst = p + 8#64 := by simp

private theorem scr_off1 (p : BitVec 64) :
    (p + 1#64 * (16 : BitVec 64), ()).fst = p + 16#64 := rfl

private theorem scr_off1_den (p : BitVec 64) :
    (p + 1#64 * (16 : BitVec 64) + (8 : BitVec 64), ()).fst = p + 16#64 + 8#64 := rfl

private theorem scr_off2 (p : BitVec 64) :
    (p + 2#64 * (16 : BitVec 64), ()).fst = p + 32#64 := rfl

private theorem scr_off3 (p : BitVec 64) :
    (p + 3#64 * (16 : BitVec 64), ()).fst = p + 48#64 := rfl

private theorem scr_off4 (p : BitVec 64) :
    (p + 4#64 * (16 : BitVec 64), ()).fst = p + 64#64 := rfl

private theorem scr_off5 (p : BitVec 64) :
    (p + 5#64 * (16 : BitVec 64), ()).fst = p + 80#64 := rfl

private theorem planeFrameRatAt_flat (st : PoolState) (p : BitVec 64)
    (orig axU axV : BigRat × BigRat × BigRat) :
    PlaneFrameRatAt st p orig axU axV =
      ((BigRat.At st p orig.1 ⋆ BigRat.At st (p + 48#64) axU.1 ⋆ BigRat.At st (p + 96#64) axV.1) ⋆
       (BigRat.At st (p + 16#64) orig.2.1 ⋆ BigRat.At st (p + 64#64) axU.2.1 ⋆
        BigRat.At st (p + 112#64) axV.2.1) ⋆
       (BigRat.At st (p + 32#64) orig.2.2 ⋆ BigRat.At st (p + 80#64) axU.2.2 ⋆
        BigRat.At st (p + 128#64) axV.2.2)) := by
  funext m
  unfold PlaneFrameRatAt Vec3RatAt
  have h1 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 48#64 + 32#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 96#64 + 16#64 = p + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + 96#64 + 32#64 = p + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4]
  exact propext ⟨fun h => fperm% h, fun h => fperm% h⟩

private theorem bigRat_slot_store_one {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 3#64) i64 (p + 8#64) ∧
    (BigRat.At st p (BigRat.ofInt 1) ⋆ R)
      (storeMem (storeMem m i64 p 3#64) i64 (p + 8#64) 3#64) := by
  obtain ⟨h1, h2, hm'⟩ := bigRat_slot_store (hn := 3#64) (hd := 3#64) hm
  refine ⟨h1, h2, ?_⟩
  have hpack := bigRat_atRat_pack (st := st) (q := (1 : Rat))
    (BigInt.Denotes.one st) (BigInt.Denotes.one st) hm'
  have heq : BigRat.ofRat (1 : Rat) = BigRat.ofInt 1 := rfl
  unfold BigRat.AtRat at hpack
  rwa [heq] at hpack

private theorem bigRat_slot_store_two {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 5#64) i64 (p + 8#64) ∧
    (BigRat.At st p (BigRat.ofInt 2) ⋆ R)
      (storeMem (storeMem m i64 p 5#64) i64 (p + 8#64) 3#64) := by
  obtain ⟨h1, h2, hm'⟩ := bigRat_slot_store (hn := 5#64) (hd := 3#64) hm
  refine ⟨h1, h2, ?_⟩
  have hpack := bigRat_atRat_pack (st := st) (q := ((2 : Int) : Rat))
    (biDenotes_two st) (BigInt.Denotes.one st) hm'
  have heq : BigRat.ofRat ((2 : Int) : Rat) = BigRat.ofInt 2 := rfl
  unfold BigRat.AtRat at hpack
  rwa [heq] at hpack

private theorem wp_store64_qs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m :=
  ⟨h, hk⟩

private theorem wp_load64_qs {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : BitVec 64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

/-! ### Flat CPS Call Combinators for `br_{add,sub,mul,div}` (`FrameCalc V2.10b`) -/

private theorem wp_br_add_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop}
    (hMono : ∀ s1 s2, s1.Extends s2 → ∀ m, R s1 m → R s2 m)
    {failArgs : Tup (Arg Val) rs} {k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      Q (vals failArgs) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.add qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) k) m := by
  rw [bigRat_at_eq_atRat st a qa, bigRat_at_eq_atRat st b qb] at hm
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hAdd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, fperm% hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat + qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_add_toRat, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (fperm% hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (fperm% hm2)

private theorem wp_br_sub_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop}
    (hMono : ∀ s1 s2, s1.Extends s2 → ∀ m, R s1 m → R s2 m)
    {failArgs : Tup (Arg Val) rs} {k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      Q (vals failArgs) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.sub qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) k) m := by
  rw [bigRat_at_eq_atRat st a qa, bigRat_at_eq_atRat st b qb] at hm
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hSub ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, fperm% hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat - qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_sub_toRat, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (fperm% hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (fperm% hm2)

private theorem wp_br_mul_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop}
    (hMono : ∀ s1 s2, s1.Extends s2 → ∀ m, R s1 m → R s2 m)
    {failArgs : Tup (Arg Val) rs} {k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      Q (vals failArgs) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) k) m := by
  rw [bigRat_at_eq_atRat st a qa, bigRat_at_eq_atRat st b qb] at hm
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, fperm% hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat * qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_mul_toRat, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (fperm% hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (fperm% hm2)

private theorem wp_br_mul_sqr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa : BigRat)
    {R : PoolState → Mem 64 → Prop}
    (hMono : ∀ s1 s2, s1.Extends s2 → ∀ m, R s1 m → R s2 m)
    {failArgs : Tup (Arg Val) rs} {k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.At st' a qa ⋆ R st') m' →
      Q (vals failArgs) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.mul qa) ⋆ BigRat.At st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var a, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) k) m := by
  rw [bigRat_at_eq_atRat st a qa] at hm
  obtain ⟨h1, hPre⟩ := bigRatBinPre_sqr
    (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qa.toRat, R st, hWf, fperm% hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_sqr h1
      (fperm% hm' : (BigRatBinPost st' out a a qa.toRat qa.toRat (qa.toRat * qa.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_mul_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (fperm% hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_sqr h1
      (fperm% hm' : (BigRatBinFail st' out a a qa.toRat qa.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (fperm% hm2)

private theorem wp_br_div_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop}
    (hMono : ∀ s1 s2, s1.Extends s2 → ∀ m, R s1 m → R s2 m)
    {failArgs : Tup (Arg Val) rs} {k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec)
    (hWf : st.Wf) (hb : qb.num ≠ 0)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.At st a qa ⋆ BigRat.At st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      Q (vals failArgs) m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.At st' out (qa.div qb hb) ⋆
       BigRat.At st' a qa ⋆ BigRat.At st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0, ()) } fun p1 =>
          .jnz (Arg.var p1.1) (.ret failArgs) k) m := by
  rw [bigRat_at_eq_atRat st a qa, bigRat_at_eq_atRat st b qb] at hm
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (fperm% hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hDiv ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, fperm% hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 _ hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat / qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_div_toRat qa qb hb, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (fperm% hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (fperm% hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := sep_mono_rr (hMono st st' hExt) hm1
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (fperm% hm2)

/-! ## 2. `brep_f64_ulp_within_2_wp` (`1`) -/

public theorem brep_f64_ulp_within_2_wp (Γ : Env)
    (hToKey : Γ.Has "brep_f64_bits_to_key" brepF64BitsToKeySpec) :
    ∀ xs m Q X, brepF64UlpWithin2Spec xs m Q X →
      Func.wp Γ brep_f64_ulp_within_2.body xs m Q X := by
  dsimp [brep_f64_ulp_within_2]
  rintro ⟨aBits, bBits, ⟨⟩⟩ m Q X hQ
  dsimp only [brepF64UlpWithin2Spec] at hQ
  unfold Func.wp brep_f64_ulp_within_2_body; dsimp only
  fsteps_straight
  fguard => ha haNe
  · fsteps_straight
    have hfa : f64BitsIsFinite aBits = false := (f64_expMask_eq_iff_not_finite aBits).mp ha
    simpa [f64BitsWithin2Ulp, hfa] using hQ
  · fsteps_straight
    fguard => hb hbNe
    · fsteps_straight
      have hfb : f64BitsIsFinite bBits = false := (f64_expMask_eq_iff_not_finite bBits).mp hb
      simpa [f64BitsWithin2Ulp, hfb] using hQ
    · have hfa : f64BitsIsFinite aBits = true := by
        cases hf : f64BitsIsFinite aBits
        · exact absurd ((f64_expMask_eq_iff_not_finite aBits).mpr hf) haNe
        · rfl
      have hfb : f64BitsIsFinite bBits = true := by
        cases hf : f64BitsIsFinite bBits
        · exact absurd ((f64_expMask_eq_iff_not_finite bBits).mpr hf) hbNe
        · rfl
      fsteps_straight
      refine wp_call_spec_ext hToKey ?_; dsimp only [vals, Arg.val, brepF64BitsToKeySpec]
      refine wp_call_spec_ext hToKey ?_; dsimp only [vals, Arg.val, brepF64BitsToKeySpec]
      let ka := f64KeyNormZero aBits
      let kb := f64KeyNormZero bBits
      let diff := if ka ≥ kb then ka - kb else kb - ka
      let res : BitVec 64 := if decide (diff ≤ 2#64) then 1#64 else 0#64
      refine wp_join1_pure ka ?_ ?_
      · intro _J1
        refine wp_join1_pure kb ?_ ?_
        · intro _J2
          refine wp_join1_pure diff ?_ ?_
          · intro _J3
            refine wp_join1_pure res ?_ ?_
            · intro _J4
              fsteps_straight
              simpa [f64BitsWithin2Ulp, hfa, hfb, ka, kb, diff, res] using hQ
            · intro J4 hJ4
              fsteps_straight
              fguard => hle hgt
              · fsteps_straight
                have hres : (1 : BitVec 64) = res := by
                  dsimp only [res]
                  rw [decide_eq_true (BitVec.le_def.mpr hle)]; rfl
                rw [hres]; exact hJ4
              · fsteps_straight
                have hres : (0 : BitVec 64) = res := by
                  dsimp only [res]
                  rw [decide_eq_false (fun h => Nat.not_le_of_gt hgt (BitVec.le_def.mp h))]; rfl
                rw [hres]; exact hJ4
          · intro J3 hJ3
            fsteps_straight
            fguard => hge hlt
            · fsteps_straight
              have hdiff : ka - kb = diff := by
                dsimp only [diff]
                exact (ite_eq_left (BitVec.le_def.mpr hge)).symm
              rw [hdiff]; exact hJ3
            · fsteps_straight
              have hdiff : kb - ka = diff := by
                dsimp only [diff]
                exact (ite_eq_right (fun h => Nat.not_le_of_gt hlt (BitVec.le_def.mp h))).symm
              rw [hdiff]; exact hJ3
        · intro J2 hJ2
          fsteps_straight
          fguard => hlt hge
          · fsteps_straight
            have hkb : f64BitsToKey bBits + (1 : BitVec 64) = kb := by
              dsimp only [kb, f64KeyNormZero]
              exact (ite_eq_left (BitVec.lt_def.mpr hlt)).symm
            rw [hkb]; exact hJ2
          · fsteps_straight
            have hkb : f64BitsToKey bBits = kb := by
              dsimp only [kb, f64KeyNormZero]
              exact (ite_eq_right (fun h => Nat.not_lt_of_ge hge (BitVec.lt_def.mp h))).symm
            rw [hkb]; exact hJ2
      · intro J1 hJ1
        fsteps_straight
        fguard => hlt hge
        · fsteps_straight
          have hka : f64BitsToKey aBits + (1 : BitVec 64) = ka := by
            dsimp only [ka, f64KeyNormZero]
            exact (ite_eq_left (BitVec.lt_def.mpr hlt)).symm
          rw [hka]; exact hJ1
        · fsteps_straight
          have hka : f64BitsToKey aBits = ka := by
            dsimp only [ka, f64KeyNormZero]
            exact (ite_eq_right (fun h => Nat.not_lt_of_ge hge (BitVec.lt_def.mp h))).symm
          rw [hka]; exact hJ1

/-! ## 3. `brep_stereo_arc90_eval_rat_wp` (`2`) -/

public theorem brep_stereo_arc90_eval_rat_wp (Γ : Env)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, brepStereoArc90EvalRatSpec xs m Q X →
      Func.wp Γ brep_stereo_arc90_eval_rat.body xs m Q X := by
  dsimp [brep_stereo_arc90_eval_rat]
  rintro ⟨poolPtr, xPtr, yPtr, rPtr, tPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, r, t, R, hStWf, hm, hQ⟩
  let q1 := BigRat.ofInt 1
  let q2 := BigRat.ofInt 2
  let t2 := BigRat.mul t t
  let den := BigRat.add q1 t2
  let oneSubT2 := BigRat.sub q1 t2
  let rNumX := BigRat.mul r oneSubT2
  let twoT := BigRat.mul q2 t
  let rNumY := BigRat.mul r twoT
  have hDenNe : den.num ≠ 0 := stereo_den_num_ne_zero t
  have hOom : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆
       BigRat.At st' rPtr r ⋆ BigRat.At st' tPtr t ⋆
       BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
       BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
       BigRat.Slot (scrPtr + 80#64) ⋆ R) m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => by
    have hpk : (BiPool.At poolPtr st' ⋆ BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆
        BigRat.At st' rPtr r ⋆ BigRat.At st' tPtr t ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' := by
      rw [bigRatSlots6_eq scrPtr]; exact fperm% hm'
    exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt').2 rfl hpk
  rw [bigRatSlots6_eq scrPtr] at hm
  obtain ⟨hst0, hst1, hmS0⟩ := bigRat_slot_store_one (st := st)
    (fperm% hm : (BigRat.Slot scrPtr ⋆ _) m)
  obtain ⟨hst2, hst3, hmS1⟩ := bigRat_slot_store_two (st := st)
    (fperm% hmS0 : (BigRat.Slot (scrPtr + 16#64) ⋆ _)
      (storeMem (storeMem m i64 scrPtr 3#64) i64 (scrPtr + 8#64) 3#64))
  let FixBase : PoolState → Mem 64 → Prop := fun s =>
    BigRat.Slot yPtr ⋆ BigRat.At s rPtr r ⋆ BigRat.At s scrPtr q1 ⋆
    BigRat.At s (scrPtr + 16#64) q2 ⋆ R
  have hMonoFB : PoolMono FixBase :=
    m_sep (m_sep (m_sep (m_sep (m_const _) (m_at _ _)) (m_at _ _)) (m_at _ _)) (m_const _)
  unfold Func.wp brep_stereo_arc90_eval_rat_body; dsimp only
  fsteps_straight; rw [scr_off0]; refine wp_store64_qs hst0 ?_
  fsteps_straight; rw [scr_off0_den]; refine wp_store64_qs hst1 ?_
  fsteps_straight; rw [scr_off1]; refine wp_store64_qs hst2 ?_
  fsteps_straight; rw [scr_off1_den]; refine wp_store64_qs hst3 ?_
  fsteps_straight; rw [scr_off2]
  -- 1. scr[2] = t^2
  apply wp_br_mul_sqr t
    (R := fun s => BigRat.Slot xPtr ⋆ FixBase s ⋆
      (BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64)))
    (m_sep (m_sep (m_const _) hMonoFB) (m_const _))
    hMul hStWf (by dsimp only [FixBase]; exact fperm% hmS1)
  · intro st1 m1 hSt1Wf hExt01 hm1
    dsimp only [FixBase] at hm1
    have h1' := scrub2 (fperm% hm1 : (BigRat.At st1 scrPtr q1 ⋆
      BigRat.At st1 (scrPtr + 16#64) q2 ⋆ _) m1)
    exact hOom hSt1Wf hExt01 (fperm% h1')
  intro st1 m1 hSt1Wf hExt01 hm1
  let InRT : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s rPtr r ⋆ BigRat.At s tPtr t ⋆ BigRat.At s (scrPtr + 16#64) q2 ⋆ R
  have hMonoRT : PoolMono InRT :=
    m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_const _)
  fsteps_straight; rw [scr_off3, scr_off2]
  -- 2. scr[3] = 1 + t^2
  apply wp_br_add_disj q1 t2
    (R := fun s => (BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64)) ⋆ InRT s)
    (m_sep (m_const _) hMonoRT)
    hAdd hSt1Wf (by dsimp only [FixBase] at hm1; dsimp only [InRT]; exact fperm% hm1)
  · intro st2 m2 hSt2Wf hExt12 hm2
    dsimp only [InRT] at hm2
    have h2' := scrub3_at (fperm% hm2 : (BigRat.At st2 scrPtr q1 ⋆
      BigRat.At st2 (scrPtr + 16#64) q2 ⋆ BigRat.At st2 (scrPtr + 32#64) t2 ⋆ _) m2)
    exact hOom hSt2Wf (PoolState.Extends.trans hExt01 hExt12) (fperm% h2')
  intro st2 m2 hSt2Wf hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  fsteps_straight; rw [scr_off4, scr_off2]
  -- 3. scr[4] = 1 - t^2
  apply wp_br_sub_disj q1 t2
    (R := fun s => (BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆ BigRat.Slot (scrPtr + 80#64)) ⋆
      InRT s ⋆ BigRat.At s (scrPtr + 48#64) den)
    (m_sep (m_sep (m_const _) hMonoRT) (m_at _ _))
    hSub hSt2Wf (fperm% hm2)
  · intro st3 m3 hSt3Wf hExt23 hm3
    dsimp only [InRT] at hm3
    have h3' := scrub4_at (fperm% hm3 : (BigRat.At st3 scrPtr q1 ⋆
      BigRat.At st3 (scrPtr + 16#64) q2 ⋆ BigRat.At st3 (scrPtr + 32#64) t2 ⋆
      BigRat.At st3 (scrPtr + 48#64) den ⋆ _) m3)
    exact hOom hSt3Wf (PoolState.Extends.trans hExt02 hExt23) (fperm% h3')
  intro st3 m3 hSt3Wf hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  have hm3s := scrub2 (fperm% hm3 : (BigRat.At st3 scrPtr q1 ⋆
    BigRat.At st3 (scrPtr + 32#64) t2 ⋆ _) m3)
  let Dead02 : Mem 64 → Prop := BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R
  let T2Den : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s tPtr t ⋆ BigRat.At s (scrPtr + 16#64) q2 ⋆ BigRat.At s (scrPtr + 48#64) den
  have hMonoT2D : PoolMono T2Den := m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)
  fsteps_straight; rw [scr_off5, scr_off4]
  -- 4. scr[5] = r * (1 - t^2)
  apply wp_br_mul_disj r oneSubT2
    (R := fun s => (BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆ Dead02) ⋆ T2Den s)
    (m_sep (m_const _) hMonoT2D)
    hMul hSt3Wf (by dsimp only [InRT] at hm3s; dsimp only [Dead02, T2Den]; exact fperm% hm3s)
  · intro st4 m4 hSt4Wf hExt34 hm4
    dsimp only [Dead02, T2Den] at hm4
    have h4' := scrub3_at (fperm% hm4 : (BigRat.At st4 (scrPtr + 16#64) q2 ⋆
      BigRat.At st4 (scrPtr + 48#64) den ⋆ BigRat.At st4 (scrPtr + 64#64) oneSubT2 ⋆ _) m4)
    exact hOom hSt4Wf (PoolState.Extends.trans hExt03 hExt34) (fperm% h4')
  intro st4 m4 hSt4Wf hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  have hm4s := scrub1 (fperm% hm4 : (BigRat.At st4 (scrPtr + 64#64) oneSubT2 ⋆ _) m4)
  fsteps_straight; rw [scr_off5, scr_off3]
  -- 5. x_out = scr[5] / (1 + t^2)
  apply wp_br_div_disj rNumX den
    (R := fun s => (BigRat.Slot yPtr ⋆ BigRat.Slot (scrPtr + 64#64) ⋆ Dead02) ⋆
      (BigRat.At s rPtr r ⋆ BigRat.At s tPtr t ⋆ BigRat.At s (scrPtr + 16#64) q2))
    (m_sep (m_const _) (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)))
    hDiv hSt4Wf hDenNe (by dsimp only [T2Den] at hm4s; exact fperm% hm4s)
  · intro st5 m5 hSt5Wf hExt45 hm5
    dsimp only [Dead02] at hm5
    have h5' := scrub3_at (fperm% hm5 : (BigRat.At st5 (scrPtr + 16#64) q2 ⋆
      BigRat.At st5 (scrPtr + 48#64) den ⋆ BigRat.At st5 (scrPtr + 80#64) rNumX ⋆ _) m5)
    exact hOom hSt5Wf (PoolState.Extends.trans hExt04 hExt45) (fperm% h5')
  intro st5 m5 hSt5Wf hExt45 hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  have hm5s := scrub1 (fperm% hm5 : (BigRat.At st5 (scrPtr + 80#64) rNumX ⋆ _) m5)
  let XDen : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s xPtr (BigRat.div rNumX den hDenNe) ⋆ BigRat.At s (scrPtr + 48#64) den
  have hMonoXD : PoolMono XDen := m_sep (m_at _ _) (m_at _ _)
  fsteps_straight; rw [scr_off4, scr_off1]
  -- 6. scr[4] = 2 * t
  apply wp_br_mul_disj q2 t
    (R := fun s => (BigRat.Slot yPtr ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ Dead02) ⋆
      XDen s ⋆ BigRat.At s rPtr r)
    (m_sep (m_sep (m_const _) hMonoXD) (m_at _ _))
    hMul hSt5Wf (by dsimp only [XDen]; exact fperm% hm5s)
  · intro st6 m6 hSt6Wf hExt56 hm6
    dsimp only [Dead02, XDen] at hm6
    have h6' := scrub3_at (fperm% hm6 : (BigRat.At st6 xPtr (BigRat.div rNumX den hDenNe) ⋆
      BigRat.At st6 (scrPtr + 16#64) q2 ⋆ BigRat.At st6 (scrPtr + 48#64) den ⋆ _) m6)
    exact hOom hSt6Wf (PoolState.Extends.trans hExt05 hExt56) (fperm% h6')
  intro st6 m6 hSt6Wf hExt56 hm6
  have hExt06 := PoolState.Extends.trans hExt05 hExt56
  have hm6s := scrub1 (fperm% hm6 : (BigRat.At st6 (scrPtr + 16#64) q2 ⋆ _) m6)
  let Dead012 : Mem 64 → Prop := BigRat.Slot (scrPtr + 16#64) ⋆ Dead02
  fsteps_straight; rw [scr_off5, scr_off4]
  -- 7. scr[5] = r * (2 * t)
  apply wp_br_mul_disj r twoT
    (R := fun s => (BigRat.Slot yPtr ⋆ Dead012) ⋆ XDen s ⋆ BigRat.At s tPtr t)
    (m_sep (m_sep (m_const _) hMonoXD) (m_at _ _))
    hMul hSt6Wf (by dsimp only [Dead012]; exact fperm% hm6s)
  · intro st7 m7 hSt7Wf hExt67 hm7
    dsimp only [Dead012, Dead02, XDen] at hm7
    have h7' := scrub3_at (fperm% hm7 : (BigRat.At st7 xPtr (BigRat.div rNumX den hDenNe) ⋆
      BigRat.At st7 (scrPtr + 48#64) den ⋆ BigRat.At st7 (scrPtr + 64#64) twoT ⋆ _) m7)
    exact hOom hSt7Wf (PoolState.Extends.trans hExt06 hExt67) (fperm% h7')
  intro st7 m7 hSt7Wf hExt67 hm7
  have hExt07 := PoolState.Extends.trans hExt06 hExt67
  have hm7s := scrub1 (fperm% hm7 : (BigRat.At st7 (scrPtr + 64#64) twoT ⋆ _) m7)
  fsteps_straight; rw [scr_off5, scr_off3]
  -- 8. y_out = scr[5] / (1 + t^2)
  apply wp_br_div_disj rNumY den
    (R := fun s => (BigRat.Slot (scrPtr + 64#64) ⋆ Dead012) ⋆
      (BigRat.At s xPtr (BigRat.div rNumX den hDenNe) ⋆ BigRat.At s rPtr r ⋆ BigRat.At s tPtr t))
    (m_sep (m_const _) (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)))
    hDiv hSt7Wf hDenNe (by dsimp only [XDen] at hm7s; exact fperm% hm7s)
  · intro st8 m8 hSt8Wf hExt78 hm8
    dsimp only [Dead012, Dead02] at hm8
    have h8' := scrub3_at (fperm% hm8 : (BigRat.At st8 xPtr (BigRat.div rNumX den hDenNe) ⋆
      BigRat.At st8 (scrPtr + 48#64) den ⋆ BigRat.At st8 (scrPtr + 80#64) rNumY ⋆ _) m8)
    exact hOom hSt8Wf (PoolState.Extends.trans hExt07 hExt78) (fperm% h8')
  intro st8 m8 hSt8Wf hExt78 hm8
  have hExt08 := PoolState.Extends.trans hExt07 hExt78
  fsteps_straight
  dsimp only [Dead012, Dead02] at hm8
  have hs := scrub2 (fperm% hm8 : (BigRat.At st8 (scrPtr + 48#64) den ⋆
    BigRat.At st8 (scrPtr + 80#64) rNumY ⋆ _) m8)
  exact (hQ 1#64 st8 m8 (Or.inr rfl) hSt8Wf hExt08).1 rfl hDenNe
    (by rw [bigRatSlots6_eq scrPtr]; exact fperm% hs)

/-! ## 4. `brep_plane_eval_rat_wp` (`3`) -/

public theorem brep_plane_eval_rat_wp (Γ : Env)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) :
    ∀ xs m Q X, brepPlaneEvalRatSpec xs m Q X →
      Func.wp Γ brep_plane_eval_rat.body xs m Q X := by
  dsimp [brep_plane_eval_rat]
  rintro ⟨poolPtr, outPtr, framePtr, uPtr, vPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, orig, axU, axV, u, v, R, hStWf, hm, hQ⟩
  let uAx := BigRat.mul u axU.1
  let vAx := BigRat.mul v axV.1
  let sAx := BigRat.add orig.1 uAx
  let px  := BigRat.add sAx vAx
  let uAy := BigRat.mul u axU.2.1
  let vAy := BigRat.mul v axV.2.1
  let sAy := BigRat.add orig.2.1 uAy
  let py  := BigRat.add sAy vAy
  let uAz := BigRat.mul u axU.2.2
  let vAz := BigRat.mul v axV.2.2
  let sAz := BigRat.add orig.2.2 uAz
  let pz  := BigRat.add sAz vAz
  let CX : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 48#64) axU.1 ⋆
    BigRat.At s (framePtr + 96#64) axV.1
  let CY : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s (framePtr + 16#64) orig.2.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
    BigRat.At s (framePtr + 112#64) axV.2.1
  let CZ : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s (framePtr + 32#64) orig.2.2 ⋆ BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
    BigRat.At s (framePtr + 128#64) axV.2.2
  have hMonoCX : PoolMono CX := m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)
  have hMonoCY : PoolMono CY := m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)
  have hMonoCZ : PoolMono CZ := m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)
  have hOom : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆
       BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆ BigRat.Slot (outPtr + 32#64) ⋆
       CX st' ⋆ CY st' ⋆ CZ st' ⋆ BigRat.At st' uPtr u ⋆ BigRat.At st' vPtr v ⋆
       BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R) m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => by
    have hpk : (BiPool.At poolPtr st' ⋆ Vec3RatSlot outPtr ⋆
        PlaneFrameRatAt st' framePtr orig axU axV ⋆
        BigRat.At st' uPtr u ⋆ BigRat.At st' vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m' := by
      rw [planeFrameRatAt_flat, bigRatSlots3_eq scrPtr]
      unfold Vec3RatSlot; dsimp only [CX, CY, CZ] at hm'; exact fperm% hm'
    exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt').2 rfl hpk
  rw [bigRatSlots3_eq scrPtr, planeFrameRatAt_flat] at hm
  unfold Vec3RatSlot at hm
  let RestX : PoolState → Mem 64 → Prop := fun s =>
    BigRat.Slot (outPtr + 16#64) ⋆ BigRat.Slot (outPtr + 32#64) ⋆ CY s ⋆ CZ s ⋆ R
  have hMonoRX : PoolMono RestX :=
    m_sep (m_sep (m_sep (m_sep (m_const _) (m_const _)) hMonoCY) hMonoCZ) (m_const _)
  unfold Func.wp brep_plane_eval_rat_body; dsimp only
  fsteps_straight
  -- X.1: scr[0] = u * ax_u.x
  apply wp_br_mul_disj u axU.1
    (R := fun s => (BigRat.Slot outPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
      BigRat.Slot (scrPtr + 32#64)) ⋆ RestX s ⋆
      (BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s vPtr v))
    (m_sep (m_sep (m_const _) hMonoRX) (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)))
    hMul hStWf (by dsimp only [RestX, CY, CZ]; exact fperm% hm)
  · intro st1 m1 hWf1 hE1 hm1
    exact hOom hWf1 hE1 (by dsimp only [RestX] at hm1; dsimp only [CX]; exact fperm% hm1)
  intro st1 m1 hWf1 hE1 hm1
  fsteps_straight; rw [scr_off1]
  -- X.2: scr[1] = v * ax_v.x
  apply wp_br_mul_disj v axV.1
    (R := fun s => (BigRat.Slot outPtr ⋆ BigRat.Slot (scrPtr + 32#64)) ⋆ RestX s ⋆
      (BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 48#64) axU.1 ⋆
       BigRat.At s uPtr u ⋆ BigRat.At s scrPtr uAx))
    (m_sep (m_sep (m_const _) hMonoRX)
      (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)))
    hMul hWf1 (fperm% hm1)
  · intro st2 m2 hWf2 hE12 hm2
    have h2 := scrub1 (fperm% hm2 : (BigRat.At st2 scrPtr uAx ⋆ _) m2)
    exact hOom hWf2 (PoolState.Extends.trans hE1 hE12)
      (by dsimp only [RestX] at h2; dsimp only [CX]; exact fperm% h2)
  intro st2 m2 hWf2 hE12 hm2
  have hE02 := PoolState.Extends.trans hE1 hE12
  fsteps_straight; rw [scr_off2]
  -- X.3: scr[2] = orig.x + scr[0]
  apply wp_br_add_disj orig.1 uAx
    (R := fun s => BigRat.Slot outPtr ⋆ RestX s ⋆
      (BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 96#64) axV.1 ⋆
       BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s (scrPtr + 16#64) vAx))
    (m_sep (m_sep (m_const _) hMonoRX)
      (m_sep (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)) (m_at _ _)))
    hAdd hWf2 (fperm% hm2)
  · intro st3 m3 hWf3 hE23 hm3
    have h3 := scrub2 (fperm% hm3 :
      (BigRat.At st3 scrPtr uAx ⋆ BigRat.At st3 (scrPtr + 16#64) vAx ⋆ _) m3)
    exact hOom hWf3 (PoolState.Extends.trans hE02 hE23)
      (by dsimp only [RestX] at h3; dsimp only [CX]; exact fperm% h3)
  intro st3 m3 hWf3 hE23 hm3
  have hE03 := PoolState.Extends.trans hE02 hE23
  have hm3s := scrub1 (fperm% hm3 : (BigRat.At st3 scrPtr uAx ⋆ _) m3)
  fsteps_straight; rw [scr_off2, scr_off1]
  -- X.4: out.x = scr[2] + scr[1]
  apply wp_br_add_disj sAx vAx
    (R := fun s => BigRat.Slot scrPtr ⋆ RestX s ⋆ CX s ⋆
      (BigRat.At s uPtr u ⋆ BigRat.At s vPtr v))
    (m_sep (m_sep (m_sep (m_const _) hMonoRX) hMonoCX) (m_sep (m_at _ _) (m_at _ _)))
    hAdd hWf3 (by dsimp only [CX]; exact fperm% hm3s)
  · intro st4 m4 hWf4 hE34 hm4
    have h4 := scrub2 (fperm% hm4 :
      (BigRat.At st4 (scrPtr + 16#64) vAx ⋆ BigRat.At st4 (scrPtr + 32#64) sAx ⋆ _) m4)
    exact hOom hWf4 (PoolState.Extends.trans hE03 hE34)
      (by dsimp only [RestX] at h4; exact fperm% h4)
  intro st4 m4 hWf4 hE34 hm4
  have hE04 := PoolState.Extends.trans hE03 hE34
  have hm4s := scrub2 (fperm% hm4 :
    (BigRat.At st4 (scrPtr + 16#64) vAx ⋆ BigRat.At st4 (scrPtr + 32#64) sAx ⋆ _) m4)
  let RestY : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s outPtr px ⋆ BigRat.Slot (outPtr + 32#64) ⋆ CX s ⋆ CZ s ⋆ R
  have hMonoRY : PoolMono RestY :=
    m_sep (m_sep (m_sep (m_sep (m_at _ _) (m_const _)) hMonoCX) hMonoCZ) (m_const _)
  fsteps_straight
  -- Y.1: scr[0] = u * ax_u.y
  apply wp_br_mul_disj u axU.2.1
    (R := fun s => (BigRat.Slot (outPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
      BigRat.Slot (scrPtr + 32#64)) ⋆ RestY s ⋆
      (BigRat.At s (framePtr + 16#64) orig.2.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
       BigRat.At s vPtr v))
    (m_sep (m_sep (m_const _) hMonoRY) (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)))
    hMul hWf4 (by dsimp only [RestX, CY] at hm4s; dsimp only [RestY]; exact fperm% hm4s)
  · intro st5 m5 hWf5 hE45 hm5
    dsimp only [RestY] at hm5
    have h5 := scrub1 (fperm% hm5 : (BigRat.At st5 outPtr px ⋆ _) m5)
    exact hOom hWf5 (PoolState.Extends.trans hE04 hE45) (by dsimp only [CY]; exact fperm% h5)
  intro st5 m5 hWf5 hE45 hm5
  have hE05 := PoolState.Extends.trans hE04 hE45
  fsteps_straight; rw [scr_off1]
  -- Y.2: scr[1] = v * ax_v.y
  apply wp_br_mul_disj v axV.2.1
    (R := fun s => (BigRat.Slot (outPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64)) ⋆ RestY s ⋆
      (BigRat.At s (framePtr + 16#64) orig.2.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
       BigRat.At s uPtr u ⋆ BigRat.At s scrPtr uAy))
    (m_sep (m_sep (m_const _) hMonoRY)
      (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)))
    hMul hWf5 (fperm% hm5)
  · intro st6 m6 hWf6 hE56 hm6
    dsimp only [RestY] at hm6
    have h6 := scrub2 (fperm% hm6 : (BigRat.At st6 outPtr px ⋆ BigRat.At st6 scrPtr uAy ⋆ _) m6)
    exact hOom hWf6 (PoolState.Extends.trans hE05 hE56) (by dsimp only [CY]; exact fperm% h6)
  intro st6 m6 hWf6 hE56 hm6
  have hE06 := PoolState.Extends.trans hE05 hE56
  fsteps_straight; rw [scr_off2]
  -- Y.3: scr[2] = orig.y + scr[0]
  apply wp_br_add_disj orig.2.1 uAy
    (R := fun s => BigRat.Slot (outPtr + 16#64) ⋆ RestY s ⋆
      (BigRat.At s (framePtr + 64#64) axU.2.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
       BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s (scrPtr + 16#64) vAy))
    (m_sep (m_sep (m_const _) hMonoRY)
      (m_sep (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)) (m_at _ _)))
    hAdd hWf6 (fperm% hm6)
  · intro st7 m7 hWf7 hE67 hm7
    dsimp only [RestY] at hm7
    have h7 := scrub3_at (fperm% hm7 : (BigRat.At st7 outPtr px ⋆ BigRat.At st7 scrPtr uAy ⋆
      BigRat.At st7 (scrPtr + 16#64) vAy ⋆ _) m7)
    exact hOom hWf7 (PoolState.Extends.trans hE06 hE67) (by dsimp only [CY]; exact fperm% h7)
  intro st7 m7 hWf7 hE67 hm7
  have hE07 := PoolState.Extends.trans hE06 hE67
  have hm7s := scrub1 (fperm% hm7 : (BigRat.At st7 scrPtr uAy ⋆ _) m7)
  fsteps_straight; rw [scr_off2, scr_off1]
  -- Y.4: out.y = scr[2] + scr[1]
  apply wp_br_add_disj sAy vAy
    (R := fun s => BigRat.Slot scrPtr ⋆ RestY s ⋆ CY s ⋆
      (BigRat.At s uPtr u ⋆ BigRat.At s vPtr v))
    (m_sep (m_sep (m_sep (m_const _) hMonoRY) hMonoCY) (m_sep (m_at _ _) (m_at _ _)))
    hAdd hWf7 (by dsimp only [CY]; exact fperm% hm7s)
  · intro st8 m8 hWf8 hE78 hm8
    dsimp only [RestY] at hm8
    have h8 := scrub3_at (fperm% hm8 : (BigRat.At st8 outPtr px ⋆
      BigRat.At st8 (scrPtr + 16#64) vAy ⋆ BigRat.At st8 (scrPtr + 32#64) sAy ⋆ _) m8)
    exact hOom hWf8 (PoolState.Extends.trans hE07 hE78) (fperm% h8)
  intro st8 m8 hWf8 hE78 hm8
  have hE08 := PoolState.Extends.trans hE07 hE78
  have hm8s := scrub2 (fperm% hm8 :
    (BigRat.At st8 (scrPtr + 16#64) vAy ⋆ BigRat.At st8 (scrPtr + 32#64) sAy ⋆ _) m8)
  let RestZ : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s outPtr px ⋆ BigRat.At s (outPtr + 16#64) py ⋆ CX s ⋆ CY s ⋆ R
  have hMonoRZ : PoolMono RestZ :=
    m_sep (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) hMonoCX) hMonoCY) (m_const _)
  fsteps_straight
  -- Z.1: scr[0] = u * ax_u.z
  apply wp_br_mul_disj u axU.2.2
    (R := fun s => (BigRat.Slot (outPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
      BigRat.Slot (scrPtr + 32#64)) ⋆ RestZ s ⋆
      (BigRat.At s (framePtr + 32#64) orig.2.2 ⋆ BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
       BigRat.At s vPtr v))
    (m_sep (m_sep (m_const _) hMonoRZ) (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)))
    hMul hWf8 (by dsimp only [RestY, CZ] at hm8s; dsimp only [RestZ]; exact fperm% hm8s)
  · intro st9 m9 hWf9 hE89 hm9
    dsimp only [RestZ] at hm9
    have h9 := scrub2 (fperm% hm9 :
      (BigRat.At st9 outPtr px ⋆ BigRat.At st9 (outPtr + 16#64) py ⋆ _) m9)
    exact hOom hWf9 (PoolState.Extends.trans hE08 hE89) (by dsimp only [CZ]; exact fperm% h9)
  intro st9 m9 hWf9 hE89 hm9
  have hE09 := PoolState.Extends.trans hE08 hE89
  fsteps_straight; rw [scr_off1]
  -- Z.2: scr[1] = v * ax_v.z
  apply wp_br_mul_disj v axV.2.2
    (R := fun s => (BigRat.Slot (outPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 32#64)) ⋆ RestZ s ⋆
      (BigRat.At s (framePtr + 32#64) orig.2.2 ⋆ BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
       BigRat.At s uPtr u ⋆ BigRat.At s scrPtr uAz))
    (m_sep (m_sep (m_const _) hMonoRZ)
      (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)))
    hMul hWf9 (fperm% hm9)
  · intro st10 m10 hWf10 hE910 hm10
    dsimp only [RestZ] at hm10
    have h10 := scrub3_at (fperm% hm10 : (BigRat.At st10 outPtr px ⋆
      BigRat.At st10 (outPtr + 16#64) py ⋆ BigRat.At st10 scrPtr uAz ⋆ _) m10)
    exact hOom hWf10 (PoolState.Extends.trans hE09 hE910) (by dsimp only [CZ]; exact fperm% h10)
  intro st10 m10 hWf10 hE910 hm10
  have hE010 := PoolState.Extends.trans hE09 hE910
  fsteps_straight; rw [scr_off2]
  -- Z.3: scr[2] = orig.z + scr[0]
  apply wp_br_add_disj orig.2.2 uAz
    (R := fun s => BigRat.Slot (outPtr + 32#64) ⋆ RestZ s ⋆
      (BigRat.At s (framePtr + 80#64) axU.2.2 ⋆ BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
       BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s (scrPtr + 16#64) vAz))
    (m_sep (m_sep (m_const _) hMonoRZ)
      (m_sep (m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)) (m_at _ _)))
    hAdd hWf10 (fperm% hm10)
  · intro st11 m11 hWf11 hE1011 hm11
    dsimp only [RestZ] at hm11
    have h11 := scrub4_at (fperm% hm11 : (BigRat.At st11 outPtr px ⋆
      BigRat.At st11 (outPtr + 16#64) py ⋆ BigRat.At st11 scrPtr uAz ⋆
      BigRat.At st11 (scrPtr + 16#64) vAz ⋆ _) m11)
    exact hOom hWf11 (PoolState.Extends.trans hE010 hE1011) (by dsimp only [CZ]; exact fperm% h11)
  intro st11 m11 hWf11 hE1011 hm11
  have hE011 := PoolState.Extends.trans hE010 hE1011
  have hm11s := scrub1 (fperm% hm11 : (BigRat.At st11 scrPtr uAz ⋆ _) m11)
  fsteps_straight; rw [scr_off2, scr_off1]
  -- Z.4: out.z = scr[2] + scr[1]
  apply wp_br_add_disj sAz vAz
    (R := fun s => BigRat.Slot scrPtr ⋆ RestZ s ⋆ CZ s ⋆
      (BigRat.At s uPtr u ⋆ BigRat.At s vPtr v))
    (m_sep (m_sep (m_sep (m_const _) hMonoRZ) hMonoCZ) (m_sep (m_at _ _) (m_at _ _)))
    hAdd hWf11 (by dsimp only [CZ]; exact fperm% hm11s)
  · intro st12 m12 hWf12 hE1112 hm12
    dsimp only [RestZ] at hm12
    have h12 := scrub4_at (fperm% hm12 : (BigRat.At st12 outPtr px ⋆
      BigRat.At st12 (outPtr + 16#64) py ⋆ BigRat.At st12 (scrPtr + 16#64) vAz ⋆
      BigRat.At st12 (scrPtr + 32#64) sAz ⋆ _) m12)
    exact hOom hWf12 (PoolState.Extends.trans hE011 hE1112) (fperm% h12)
  intro st12 m12 hWf12 hE1112 hm12
  have hE012 := PoolState.Extends.trans hE011 hE1112
  fsteps_straight
  have hs := scrub2 (fperm% hm12 :
    (BigRat.At st12 (scrPtr + 16#64) vAz ⋆ BigRat.At st12 (scrPtr + 32#64) sAz ⋆ _) m12)
  have hmOut : (BiPool.At poolPtr st12 ⋆ Vec3RatAt st12 outPtr (px, py, pz) ⋆
      PlaneFrameRatAt st12 framePtr orig axU axV ⋆
      BigRat.At st12 uPtr u ⋆ BigRat.At st12 vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m12 := by
    rw [planeFrameRatAt_flat, bigRatSlots3_eq scrPtr]
    unfold Vec3RatAt; dsimp only [RestZ, CX, CY, CZ] at hs; exact fperm% hs
  exact (hQ 1#64 st12 m12 (Or.inr rfl) hWf12 hE012).1 rfl hmOut

/-! ## 5. `brep_torus_inv_rho_rat_wp` (`4`) -/

public theorem brep_torus_inv_rho_rat_wp (Γ : Env)
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec)
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec)
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) :
    ∀ xs m Q X, brepTorusInvRhoRatSpec xs m Q X →
      Func.wp Γ brep_torus_inv_rho_rat.body xs m Q X := by
  dsimp [brep_torus_inv_rho_rat]
  rintro ⟨poolPtr, rhoPtr, torPtr, ptPtr, scrPtr, ⟨⟩⟩ m Q X
    ⟨st, center, pt, rMaj, rMin, R, hStWf, hm, hQ⟩
  let dx := BigRat.sub pt.1 center.1
  let dy := BigRat.sub pt.2.1 center.2.1
  let dz := BigRat.sub pt.2.2 center.2.2
  let dx2 := BigRat.mul dx dx
  let dy2 := BigRat.mul dy dy
  let dz2 := BigRat.mul dz dz
  let dxy2 := BigRat.add dx2 dy2
  let dist2 := BigRat.add dxy2 dz2
  let rMaj2 := BigRat.mul rMaj rMaj
  let rMin2 := BigRat.mul rMin rMin
  let dist2PlusR := BigRat.add dist2 rMaj2
  let num := BigRat.sub dist2PlusR rMin2
  let den := BigRat.mul (BigRat.ofInt 2) rMaj
  have hmUnp : (BigRat.At st (torPtr + 48#64) rMaj ⋆
      (BiPool.At poolPtr st ⋆ BigRat.Slot rhoPtr ⋆
       Vec3RatAt st torPtr center ⋆ BigRat.At st (torPtr + 64#64) rMin ⋆
       Vec3RatAt st ptPtr pt ⋆ BigRatSlotsAt scrPtr 6 ⋆ R)) m := by
    unfold TorusGeomRatAt at hm; exact fperm% hm
  rw [bigRat_at_eq_atRat st (torPtr + 48#64) rMaj] at hmUnp
  obtain ⟨hRmNum, hRmDen, hdRmNum, _hdRmDen, hmCells⟩ := bigRat_atRat_unpack hmUnp
  rw [BigRat.ofRat_toRat] at hdRmNum
  have hLdRm : loadVal m i64 (torPtr + 48#64) = some hRmNum :=
    loadVal_cell64 (fperm% hmCells : (cell64 (torPtr + 48#64) hRmNum ⋆ _) m)
  unfold Func.wp brep_torus_inv_rho_rat_body; dsimp only
  fsteps_straight
  refine wp_load64_qs hLdRm ?_
  fsteps_straight
  fguard => hRmEq1 hRmNe1
  · -- Degenerate branch: `tor->R_maj.num == BI_ZERO` -> `BREP_ERR_DEGENERATE` (`3#64`)
    fsteps_straight
    have hRmZero : rMaj.num = 0 := (biDenotes_eq_biZero_iff hdRmNum).mp hRmEq1
    exact (hQ 3#64 st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => hRmZero, fun _ => rfl⟩).2 (by decide) hm
  -- Non-degenerate branch: `rMaj.num ≠ 0`, hence `den.num ≠ 0`
  have hRmNe0 : rMaj.num ≠ 0 := fun h0 => hRmNe1 ((biDenotes_eq_biZero_iff hdRmNum).mpr h0)
  have hDenNe : den.num ≠ 0 := torus_den_num_ne_zero hRmNe0
  let Fix1 : PoolState → Mem 64 → Prop := fun s =>
    (BigRat.Slot rhoPtr ⋆ BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R) ⋆
    BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin
  have hMonoF1 : PoolMono Fix1 := m_sep (m_sep (m_const _) (m_at _ _)) (m_at _ _)
  have hOom1 : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆
       BigRat.At st' torPtr center.1 ⋆ BigRat.At st' (torPtr + 16#64) center.2.1 ⋆
       BigRat.At st' (torPtr + 32#64) center.2.2 ⋆
       BigRat.At st' ptPtr pt.1 ⋆ BigRat.At st' (ptPtr + 16#64) pt.2.1 ⋆
       BigRat.At st' (ptPtr + 32#64) pt.2.2 ⋆
       BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆
       BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64) ⋆ Fix1 st') m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => by
    have hpk : (BiPool.At poolPtr st' ⋆ BigRat.Slot rhoPtr ⋆
        TorusGeomRatAt st' torPtr center rMaj rMin ⋆ Vec3RatAt st' ptPtr pt ⋆
        BigRatSlotsAt scrPtr 6 ⋆ R) m' := by
      rw [bigRatSlots6_eq scrPtr]; unfold TorusGeomRatAt Vec3RatAt; dsimp only [Fix1] at hm'
      exact fperm% hm'
    exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt'
      ⟨fun h => absurd h (by decide), fun h => absurd h hRmNe0⟩).2 (by decide) hpk
  let YZAt : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s (torPtr + 16#64) center.2.1 ⋆ BigRat.At s (torPtr + 32#64) center.2.2 ⋆
    BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆ BigRat.At s (ptPtr + 32#64) pt.2.2
  have hMonoYZ : PoolMono YZAt :=
    m_sep (m_sep (m_sep (m_at _ _) (m_at _ _)) (m_at _ _)) (m_at _ _)
  rw [bigRatSlots6_eq scrPtr] at hm
  unfold TorusGeomRatAt Vec3RatAt at hm
  fsteps_straight
  -- 1. scr[0] = pt.x - center.x = dx
  apply wp_br_sub_disj pt.1 center.1
    (R := fun s => (BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.Slot (scrPtr + 48#64)) ⋆ YZAt s ⋆ Fix1 s)
    (m_sep (m_sep (m_const _) hMonoYZ) hMonoF1)
    hSub hStWf (by dsimp only [YZAt, Fix1]; exact fperm% hm)
  · intro st1 m1 hWf1 hE1 hm1
    exact hOom1 hWf1 hE1 (by dsimp only [YZAt] at hm1; exact fperm% hm1)
  intro st1 m1 hWf1 hE1 hm1
  fsteps_straight; rw [scr_off1]
  -- 2. scr[1] = dx^2
  let XAt : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s torPtr center.1 ⋆ BigRat.At s ptPtr pt.1
  have hMonoX : PoolMono XAt := m_sep (m_at _ _) (m_at _ _)
  apply wp_br_mul_sqr dx
    (R := fun s => (BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64)) ⋆
      XAt s ⋆ YZAt s ⋆ Fix1 s)
    (m_sep (m_sep (m_sep (m_const _) hMonoX) hMonoYZ) hMonoF1)
    hMul hWf1 (by dsimp only [XAt]; exact fperm% hm1)
  · intro st2 m2 hWf2 hE12 hm2
    have h2 := scrub1 (fperm% hm2 : (BigRat.At st2 scrPtr dx ⋆ _) m2)
    exact hOom1 hWf2 (PoolState.Extends.trans hE1 hE12)
      (by dsimp only [XAt, YZAt] at h2; exact fperm% h2)
  intro st2 m2 hWf2 hE12 hm2
  have hE02 := PoolState.Extends.trans hE1 hE12
  have hm2s := scrub1 (fperm% hm2 : (BigRat.At st2 scrPtr dx ⋆ _) m2)
  let XZAt : PoolState → Mem 64 → Prop := fun s =>
    XAt s ⋆ BigRat.At s (torPtr + 32#64) center.2.2 ⋆ BigRat.At s (ptPtr + 32#64) pt.2.2
  have hMonoXZ : PoolMono XZAt := m_sep (m_sep hMonoX (m_at _ _)) (m_at _ _)
  fsteps_straight
  -- 3. scr[0] = pt.y - center.y = dy
  apply wp_br_sub_disj pt.2.1 center.2.1
    (R := fun s => (BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64)) ⋆
      XZAt s ⋆ BigRat.At s (scrPtr + 16#64) dx2 ⋆ Fix1 s)
    (m_sep (m_sep (m_sep (m_const _) hMonoXZ) (m_at _ _)) hMonoF1)
    hSub hWf2 (by dsimp only [YZAt] at hm2s; dsimp only [XZAt]; exact fperm% hm2s)
  · intro st3 m3 hWf3 hE23 hm3
    have h3 := scrub1 (fperm% hm3 : (BigRat.At st3 (scrPtr + 16#64) dx2 ⋆ _) m3)
    exact hOom1 hWf3 (PoolState.Extends.trans hE02 hE23)
      (by dsimp only [XZAt, XAt] at h3; exact fperm% h3)
  intro st3 m3 hWf3 hE23 hm3
  have hE03 := PoolState.Extends.trans hE02 hE23
  let YAt : PoolState → Mem 64 → Prop := fun s =>
    BigRat.At s (torPtr + 16#64) center.2.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1
  have hMonoY : PoolMono YAt := m_sep (m_at _ _) (m_at _ _)
  fsteps_straight; rw [scr_off2]
  -- 4. scr[2] = dy^2
  apply wp_br_mul_sqr dy
    (R := fun s => BigRat.Slot (scrPtr + 48#64) ⋆ YAt s ⋆ XZAt s ⋆
      BigRat.At s (scrPtr + 16#64) dx2 ⋆ Fix1 s)
    (m_sep (m_sep (m_sep (m_sep (m_const _) hMonoY) hMonoXZ) (m_at _ _)) hMonoF1)
    hMul hWf3 (by dsimp only [YAt]; exact fperm% hm3)
  · intro st4 m4 hWf4 hE34 hm4
    have h4 := scrub2 (fperm% hm4 :
      (BigRat.At st4 scrPtr dy ⋆ BigRat.At st4 (scrPtr + 16#64) dx2 ⋆ _) m4)
    exact hOom1 hWf4 (PoolState.Extends.trans hE03 hE34)
      (by dsimp only [YAt, XZAt, XAt] at h4; exact fperm% h4)
  intro st4 m4 hWf4 hE34 hm4
  have hE04 := PoolState.Extends.trans hE03 hE34
  have hm4s := scrub1 (fperm% hm4 : (BigRat.At st4 scrPtr dy ⋆ _) m4)
  fsteps_straight; rw [scr_off3, scr_off1, scr_off2]
  -- 5. scr[3] = dx^2 + dy^2 = dxy2
  apply wp_br_add_disj dx2 dy2
    (R := fun s => BigRat.Slot scrPtr ⋆ YAt s ⋆ XZAt s ⋆ Fix1 s)
    (m_sep (m_sep (m_sep (m_const _) hMonoY) hMonoXZ) hMonoF1)
    hAdd hWf4 (fperm% hm4s)
  · intro st5 m5 hWf5 hE45 hm5
    have h5' := scrub2 (fperm% hm5 :
      (BigRat.At st5 (scrPtr + 16#64) dx2 ⋆ BigRat.At st5 (scrPtr + 32#64) dy2 ⋆ _) m5)
    exact hOom1 hWf5 (PoolState.Extends.trans hE04 hE45)
      (by dsimp only [YAt, XZAt, XAt] at h5'; exact fperm% h5')
  intro st5 m5 hWf5 hE45 hm5
  have hE05 := PoolState.Extends.trans hE04 hE45
  have hm5s := scrub2 (fperm% hm5 :
    (BigRat.At st5 (scrPtr + 16#64) dx2 ⋆ BigRat.At st5 (scrPtr + 32#64) dy2 ⋆ _) m5)
  let XYAt : PoolState → Mem 64 → Prop := fun s => XAt s ⋆ YAt s
  have hMonoXY : PoolMono XYAt := m_sep hMonoX hMonoY
  fsteps_straight
  -- 6. scr[0] = pt.z - center.z = dz
  apply wp_br_sub_disj pt.2.2 center.2.2
    (R := fun s => (BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64)) ⋆
      XYAt s ⋆ BigRat.At s (scrPtr + 48#64) dxy2 ⋆ Fix1 s)
    (m_sep (m_sep (m_sep (m_const _) hMonoXY) (m_at _ _)) hMonoF1)
    hSub hWf5 (by dsimp only [XZAt] at hm5s; dsimp only [XYAt]; exact fperm% hm5s)
  · intro st6 m6 hWf6 hE56 hm6
    have h6 := scrub1 (fperm% hm6 : (BigRat.At st6 (scrPtr + 48#64) dxy2 ⋆ _) m6)
    exact hOom1 hWf6 (PoolState.Extends.trans hE05 hE56)
      (by dsimp only [XYAt, XAt, YAt] at h6; exact fperm% h6)
  intro st6 m6 hWf6 hE56 hm6
  have hE06 := PoolState.Extends.trans hE05 hE56
  let CenterPt : PoolState → Mem 64 → Prop := fun s =>
    Vec3RatAt s torPtr center ⋆ Vec3RatAt s ptPtr pt
  have hMonoCP : PoolMono CenterPt := m_sep (m_vec3 _ _) (m_vec3 _ _)
  have hm6p : (BiPool.At poolPtr st6 ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.At st6 scrPtr dz ⋆
      (BigRat.Slot (scrPtr + 16#64) ⋆ CenterPt st6 ⋆
       BigRat.At st6 (scrPtr + 48#64) dxy2 ⋆ Fix1 st6)) m6 := by
    dsimp only [XYAt, XAt, YAt] at hm6
    dsimp only [CenterPt]; unfold Vec3RatAt; exact fperm% hm6
  have hOom2 : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.Slot rhoPtr ⋆ CenterPt st' ⋆
       BigRat.At st' (torPtr + 48#64) rMaj ⋆ BigRat.At st' (torPtr + 64#64) rMin ⋆
       BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
       BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
       BigRat.Slot (scrPtr + 80#64) ⋆ R) m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => by
    have hpk : (BiPool.At poolPtr st' ⋆ BigRat.Slot rhoPtr ⋆
        TorusGeomRatAt st' torPtr center rMaj rMin ⋆ Vec3RatAt st' ptPtr pt ⋆
        BigRatSlotsAt scrPtr 6 ⋆ R) m' := by
      rw [bigRatSlots6_eq scrPtr]; unfold TorusGeomRatAt; dsimp only [CenterPt] at hm'
      exact fperm% hm'
    exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt'
      ⟨fun h => absurd h (by decide), fun h => absurd h hRmNe0⟩).2 (by decide) hpk
  fsteps_straight; rw [scr_off2]
  -- 7. scr[2] = dz^2
  apply wp_br_mul_sqr dz
    (R := fun s => BigRat.Slot (scrPtr + 16#64) ⋆ CenterPt s ⋆
      BigRat.At s (scrPtr + 48#64) dxy2 ⋆ Fix1 s)
    (m_sep (m_sep (m_sep (m_const _) hMonoCP) (m_at _ _)) hMonoF1)
    hMul hWf6 hm6p
  · intro st7 m7 hWf7 hE67 hm7
    have h7' := scrub2 (fperm% hm7 :
      (BigRat.At st7 scrPtr dz ⋆ BigRat.At st7 (scrPtr + 48#64) dxy2 ⋆ _) m7)
    exact hOom2 hWf7 (PoolState.Extends.trans hE06 hE67)
      (by dsimp only [Fix1] at h7'; exact fperm% h7')
  intro st7 m7 hWf7 hE67 hm7
  have hE07 := PoolState.Extends.trans hE06 hE67
  have hm7s := scrub1 (fperm% hm7 : (BigRat.At st7 scrPtr dz ⋆ _) m7)
  fsteps_straight; rw [scr_off1, scr_off3, scr_off2]
  -- 8. scr[1] = dxy2 + dz^2 = dist2
  apply wp_br_add_disj dxy2 dz2
    (R := fun s => BigRat.Slot scrPtr ⋆ CenterPt s ⋆ Fix1 s)
    (m_sep (m_sep (m_const _) hMonoCP) hMonoF1)
    hAdd hWf7 (fperm% hm7s)
  · intro st8 m8 hWf8 hE78 hm8
    have h8' := scrub2 (fperm% hm8 :
      (BigRat.At st8 (scrPtr + 32#64) dz2 ⋆ BigRat.At st8 (scrPtr + 48#64) dxy2 ⋆ _) m8)
    exact hOom2 hWf8 (PoolState.Extends.trans hE07 hE78)
      (by dsimp only [Fix1] at h8'; exact fperm% h8')
  intro st8 m8 hWf8 hE78 hm8
  have hE08 := PoolState.Extends.trans hE07 hE78
  have hm8s := scrub2 (fperm% hm8 :
    (BigRat.At st8 (scrPtr + 32#64) dz2 ⋆ BigRat.At st8 (scrPtr + 48#64) dxy2 ⋆ _) m8)
  let Base2 : PoolState → Mem 64 → Prop := fun s =>
    (BigRat.Slot rhoPtr ⋆ BigRat.Slot scrPtr ⋆ R) ⋆ CenterPt s
  have hMonoB2 : PoolMono Base2 := m_sep (m_const _) hMonoCP
  fsteps_straight; rw [scr_off2]
  -- 9. scr[2] = R_maj^2
  apply wp_br_mul_sqr rMaj
    (R := fun s => (BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
      BigRat.Slot (scrPtr + 80#64)) ⋆ Base2 s ⋆
      BigRat.At s (torPtr + 64#64) rMin ⋆ BigRat.At s (scrPtr + 16#64) dist2)
    (m_sep (m_sep (m_sep (m_const _) hMonoB2) (m_at _ _)) (m_at _ _))
    hMul hWf8 (by dsimp only [Fix1] at hm8s; dsimp only [Base2]; exact fperm% hm8s)
  · intro st9 m9 hWf9 hE89 hm9
    have h9 := scrub1 (fperm% hm9 : (BigRat.At st9 (scrPtr + 16#64) dist2 ⋆ _) m9)
    exact hOom2 hWf9 (PoolState.Extends.trans hE08 hE89)
      (by dsimp only [Base2] at h9; exact fperm% h9)
  intro st9 m9 hWf9 hE89 hm9
  have hE09 := PoolState.Extends.trans hE08 hE89
  fsteps_straight; rw [scr_off3]
  -- 10. scr[3] = r_min^2
  apply wp_br_mul_sqr rMin
    (R := fun s => (BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64)) ⋆ Base2 s ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (scrPtr + 16#64) dist2 ⋆
      BigRat.At s (scrPtr + 32#64) rMaj2)
    (m_sep (m_sep (m_sep (m_sep (m_const _) hMonoB2) (m_at _ _)) (m_at _ _)) (m_at _ _))
    hMul hWf9 (fperm% hm9)
  · intro st10 m10 hWf10 hE910 hm10
    have h10' := scrub2 (fperm% hm10 :
      (BigRat.At st10 (scrPtr + 16#64) dist2 ⋆ BigRat.At st10 (scrPtr + 32#64) rMaj2 ⋆ _) m10)
    exact hOom2 hWf10 (PoolState.Extends.trans hE09 hE910)
      (by dsimp only [Base2] at h10'; exact fperm% h10')
  intro st10 m10 hWf10 hE910 hm10
  have hE010 := PoolState.Extends.trans hE09 hE910
  fsteps_straight; rw [scr_off5, scr_off1, scr_off2]
  -- 11. scr[5] = dist2 + R_maj^2
  apply wp_br_add_disj dist2 rMaj2
    (R := fun s => BigRat.Slot (scrPtr + 64#64) ⋆ Base2 s ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s (scrPtr + 48#64) rMin2)
    (m_sep (m_sep (m_sep (m_sep (m_const _) hMonoB2) (m_at _ _)) (m_at _ _)) (m_at _ _))
    hAdd hWf10 (fperm% hm10)
  · intro st11 m11 hWf11 hE1011 hm11
    have h11' := scrub3_at (fperm% hm11 : (BigRat.At st11 (scrPtr + 16#64) dist2 ⋆
      BigRat.At st11 (scrPtr + 32#64) rMaj2 ⋆ BigRat.At st11 (scrPtr + 48#64) rMin2 ⋆ _) m11)
    exact hOom2 hWf11 (PoolState.Extends.trans hE010 hE1011)
      (by dsimp only [Base2] at h11'; exact fperm% h11')
  intro st11 m11 hWf11 hE1011 hm11
  have hE011 := PoolState.Extends.trans hE010 hE1011
  have hm11s := scrub2 (fperm% hm11 :
    (BigRat.At st11 (scrPtr + 16#64) dist2 ⋆ BigRat.At st11 (scrPtr + 32#64) rMaj2 ⋆ _) m11)
  let Dead12 : Mem 64 → Prop := BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64)
  fsteps_straight; rw [scr_off4, scr_off5, scr_off3]
  -- 12. scr[4] = (dist2 + R_maj^2) - r_min^2 = num
  apply wp_br_sub_disj dist2PlusR rMin2
    (R := fun s => Dead12 ⋆ Base2 s ⋆ BigRat.At s (torPtr + 48#64) rMaj ⋆
      BigRat.At s (torPtr + 64#64) rMin)
    (m_sep (m_sep (m_sep (m_const _) hMonoB2) (m_at _ _)) (m_at _ _))
    hSub hWf11 (by dsimp only [Dead12]; exact fperm% hm11s)
  · intro st12 m12 hWf12 hE1112 hm12
    have h12' := scrub2 (fperm% hm12 :
      (BigRat.At st12 (scrPtr + 48#64) rMin2 ⋆ BigRat.At st12 (scrPtr + 80#64) dist2PlusR ⋆ _) m12)
    exact hOom2 hWf12 (PoolState.Extends.trans hE011 hE1112)
      (by dsimp only [Base2, Dead12] at h12'; exact fperm% h12')
  intro st12 m12 hWf12 hE1112 hm12
  have hE012 := PoolState.Extends.trans hE011 hE1112
  have hm12s := scrub2 (fperm% hm12 :
    (BigRat.At st12 (scrPtr + 48#64) rMin2 ⋆ BigRat.At st12 (scrPtr + 80#64) dist2PlusR ⋆ _) m12)
  let Dead123 : Mem 64 → Prop := BigRat.Slot (scrPtr + 48#64) ⋆ Dead12
  dsimp only [Base2] at hm12s
  obtain ⟨hst2a, hst2b, hm12Two⟩ := bigRat_slot_store_two (st := st12)
    (fperm% hm12s : (BigRat.Slot scrPtr ⋆ _) m12)
  fsteps_straight; rw [scr_off0]; refine wp_store64_qs hst2a ?_
  fsteps_straight; rw [scr_off0_den]; refine wp_store64_qs hst2b ?_
  fsteps_straight; rw [scr_off5]
  -- 13. scr[5] = 2 * R_maj = den
  apply wp_br_mul_disj (BigRat.ofInt 2) rMaj
    (R := fun s => (BigRat.Slot rhoPtr ⋆ Dead123 ⋆ R) ⋆ CenterPt s ⋆
      BigRat.At s (torPtr + 64#64) rMin ⋆ BigRat.At s (scrPtr + 64#64) num)
    (m_sep (m_sep (m_sep (m_const _) hMonoCP) (m_at _ _)) (m_at _ _))
    hMul hWf12 (by dsimp only [Dead123]; exact fperm% hm12Two)
  · intro st13 m13 hWf13 hE1213 hm13
    have h13' := scrub2 (fperm% hm13 :
      (BigRat.At st13 scrPtr (BigRat.ofInt 2) ⋆ BigRat.At st13 (scrPtr + 64#64) num ⋆ _) m13)
    exact hOom2 hWf13 (PoolState.Extends.trans hE012 hE1213)
      (by dsimp only [Dead123, Dead12] at h13'; exact fperm% h13')
  intro st13 m13 hWf13 hE1213 hm13
  have hE013 := PoolState.Extends.trans hE012 hE1213
  have hm13s := scrub1 (fperm% hm13 : (BigRat.At st13 scrPtr (BigRat.ofInt 2) ⋆ _) m13)
  fsteps_straight; rw [scr_off4, scr_off5]
  -- 14. rho_out = num / den
  apply wp_br_div_disj num den
    (R := fun s => (BigRat.Slot scrPtr ⋆ Dead123 ⋆ R) ⋆ CenterPt s ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin)
    (m_sep (m_sep (m_sep (m_const _) hMonoCP) (m_at _ _)) (m_at _ _))
    hDiv hWf13 hDenNe (fperm% hm13s)
  · intro st14 m14 hWf14 hE1314 hm14
    have h14' := scrub2 (fperm% hm14 :
      (BigRat.At st14 (scrPtr + 64#64) num ⋆ BigRat.At st14 (scrPtr + 80#64) den ⋆ _) m14)
    exact hOom2 hWf14 (PoolState.Extends.trans hE013 hE1314)
      (by dsimp only [Dead123, Dead12] at h14'; exact fperm% h14')
  intro st14 m14 hWf14 hE1314 hm14
  have hE014 := PoolState.Extends.trans hE013 hE1314
  fsteps_straight
  have hs := scrub2 (fperm% hm14 :
    (BigRat.At st14 (scrPtr + 64#64) num ⋆ BigRat.At st14 (scrPtr + 80#64) den ⋆ _) m14)
  have hmOut : (BiPool.At poolPtr st14 ⋆ BigRat.At st14 rhoPtr (BigRat.div num den hDenNe) ⋆
      TorusGeomRatAt st14 torPtr center rMaj rMin ⋆ Vec3RatAt st14 ptPtr pt ⋆
      BigRatSlotsAt scrPtr 6 ⋆ R) m14 := by
    rw [bigRatSlots6_eq scrPtr]
    unfold TorusGeomRatAt
    dsimp only [CenterPt, Dead123, Dead12] at hs
    exact fperm% hs
  exact (hQ 1#64 st14 m14 (Or.inr (Or.inl rfl)) hWf14 hE014
    ⟨fun h => absurd h (by decide), fun h => absurd h hRmNe0⟩).1 rfl hDenNe hmOut

/-! ## 6. Module Well-Formedness, Signature Alignment, & Reusable `SegCert` -/

public theorem brepQuadricSurf_allFns_wf : AllFns Fn.Wf brepQuadricSurf_fns := by
  simp only [AllFns, brepQuadricSurf_fns]
  exact ⟨brep_f64_ulp_within_2_wf, brep_stereo_arc90_eval_rat_wf,
    brep_plane_eval_rat_wf, brep_torus_inv_rho_rat_wf, trivial⟩

public theorem brepQuadricSurfSpecs_sigs :
    brepQuadricSurfSpecs.map SpecEntry.sig = brepQuadricSurf_fns.map Fn.sig := rfl

public theorem brepQuadricSurfSegCert :
    SegCert (fmpqMatBigNumOomSpecs ++ brepTier0Specs)
      brepQuadricSurf_fns brepQuadricSurfSpecs := by
  intro Γ hDeps _hOwn
  have hBnMat : Γ.Sat fmpqMatBigNumOomSpecs :=
    fun e he => hDeps e (List.mem_append_left _ he)
  have hTier0 : Γ.Sat brepTier0Specs :=
    fun e he => hDeps e (List.mem_append_right _ he)
  have hToKey : Γ.Has "brep_f64_bits_to_key" brepF64BitsToKeySpec :=
    hTier0.has (e := ⟨"brep_f64_bits_to_key", [i64], [i64], brepF64BitsToKeySpec, false⟩)
      (by simp [brepTier0Specs]) (by xfree)
  have hBrAdd := has_br_add_oom_alias hBnMat
  have hBrSub := has_br_sub_oom_alias hBnMat
  have hBrMul := has_br_mul_oom_alias hBnMat
  have hBrDiv := has_br_div_oom_alias hBnMat
  simp only [TableImpl, brepQuadricSurf_fns, brepQuadricSurfSpecs]
  exact ⟨
    ⟨⟨rfl, rfl, rfl⟩, brep_f64_ulp_within_2_wp Γ hToKey⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_stereo_arc90_eval_rat_wp Γ hBrAdd hBrSub hBrMul hBrDiv⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_plane_eval_rat_wp Γ hBrAdd hBrMul⟩,
    ⟨⟨rfl, rfl, rfl⟩, brep_torus_inv_rho_rat_wp Γ hBrAdd hBrSub hBrMul hBrDiv⟩,
    trivial⟩

#assert_std3 brep_f64_ulp_within_2_wp
#assert_std3 brep_stereo_arc90_eval_rat_wp
#assert_std3 brep_plane_eval_rat_wp
#assert_std3 brep_torus_inv_rho_rat_wp
#assert_std3 brepQuadricSurf_allFns_wf
#assert_std3 brepQuadricSurfSpecs_sigs
#assert_std3 brepQuadricSurfSegCert

end LeanQbe.T.Examples.BRep.Proofs
