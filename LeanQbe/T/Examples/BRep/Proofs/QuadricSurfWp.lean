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
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.WPLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.BitVec.Lemmas
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Grind
import Init.Omega

/-!
# FrameCalc V2 WP Proofs — Exact Stereographic `(1,1,2)` Quadrics, Torus Inverse, & 2-ULP Guard
  (`BRep/Proofs/QuadricSurfWp.lean`)

`Γ`-parametric `FrameCalc` V2 (`set_option framecalc.check true`,
`set_option framecalc.foldPk true`, `<= std3`, `0 sorry`, `#assert_std3`) WP proofs for all `4`
functions in `BRep/Src/QuadricSurf.lean` against `BRep/Spec/QuadricSurf.lean`:
1. `brep_f64_ulp_within_2_wp`: pure-GPR dual-arch exact 2-ULP IEEE-754 fingerprint guard.
2. `brep_stereo_arc90_eval_rat_wp`: exact rational quarter-circle `x(t) = r*(1-t^2)/(1+t^2)`,
   `y(t) = r*(2*t)/(1+t^2)` (unconditionally certifying `(1 + t^2).num ≠ 0`).
3. `brep_plane_eval_rat_wp`: exact rational plane frame evaluation `O + u*U + v*V`.
4. `brep_torus_inv_rho_rat_wp`: exact pure-rational torus major-radius pullback (0 square roots!).
5. `brepQuadricSurfSegCert` + `brepQuadricSurf_allFns_wf` + `brepQuadricSurfSpecs_sigs`.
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
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open LeanQbe.T.Examples.BRep.Ref
open LeanQbe.T.Examples.BRep.Src.QuadricSurf
open LeanQbe.T.Examples.BRep.Spec
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Private Pure Math, Pool-Monotonicity, & `BigRat` Call Combinators -/

private theorem bv64_exp_mask_eq_iff (u : BitVec 64) :
    (u &&& 0x7FF0000000000000#64 = 0x7FF0000000000000#64) ↔
      ((u >>> 52) &&& 0x7FF#64 = 0x7FF#64) := by
  have hmask1 : ∀ k : Fin 64,
      (0x7FF0000000000000#64 : BitVec 64).getLsbD k.val = decide (52 ≤ k.val ∧ k.val < 63) := by
    decide
  have hmask2 : ∀ k : Fin 64,
      (0x7FF#64 : BitVec 64).getLsbD k.val = decide (k.val < 11) := by
    decide
  constructor
  · intro h
    have hsh := congrArg (fun x : BitVec 64 => x >>> 52) h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hbi := congrArg (fun x : BitVec 64 => x.getLsbD i) hsh
    simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_and] at hbi ⊢
    rw [hmask2 ⟨i, hi⟩]
    by_cases hlt : i < 11
    · have h52 : 52 + i < 64 := by omega
      have hm1 := hmask1 ⟨52 + i, h52⟩
      simp only [show 52 ≤ 52 + i ∧ 52 + i < 63 by omega] at hm1
      simp only [hm1, hlt, decide_true, Bool.and_true] at hbi ⊢
      simpa using hbi
    · simp [hlt]
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and]
    rw [hmask1 ⟨i, hi⟩]
    by_cases hband : 52 ≤ i ∧ i < 63
    · have hj : i - 52 < 11 := by omega
      have hbi := congrArg (fun x : BitVec 64 => x.getLsbD (i - 52)) h
      simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at hbi
      have hsum : 52 + (i - 52) = i := by omega
      have hm2 := hmask2 ⟨i - 52, by omega⟩
      simp only [hj, decide_true] at hm2
      simp only [hsum, hm2, Bool.and_true] at hbi
      simp [hband, hbi]
    · simp [hband]

private theorem f64_expMask_eq_iff_not_finite (u : BitVec 64) :
    (u &&& 0x7FF0000000000000#64 = 0x7FF0000000000000#64) ↔ f64BitsIsFinite u = false := by
  rw [bv64_exp_mask_eq_iff]
  unfold f64BitsIsFinite f64ExpBits
  have hle : ((u >>> 52) &&& 0x7FF#64).toNat ≤ 2047 := by
    rw [BitVec.toNat_and, show (0x7FF#64 : BitVec 64).toNat = 2 ^ 11 - 1 by decide,
      Nat.and_two_pow_sub_one_eq_mod]
    have hlt : (u >>> 52).toNat % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by decide)
    omega
  constructor
  · intro heq
    rw [heq, show (0x7FF#64 : BitVec 64).toNat = 2047 by decide]
    decide
  · intro hfalse
    have hge : ¬ ((u >>> 52) &&& 0x7FF#64).toNat < 2047 := decide_eq_false_iff_not.mp hfalse
    apply BitVec.eq_of_toNat_eq
    rw [show (0x7FF#64 : BitVec 64).toNat = 2047 by decide]
    omega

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
  · have hneg : (0 : Rat) ≤ -q := by grind
    have hmul : (0 : Rat) ≤ (-q) * (-q) := Rat.mul_nonneg hneg hneg
    have heq : (-q) * (-q) = q * q := by grind
    rwa [heq] at hmul

private theorem stereo_den_toRat_ne_zero (t : BigRat) :
    (1 : Rat) + t.toRat * t.toRat ≠ 0 := by
  have hsq : (0 : Rat) ≤ t.toRat * t.toRat := rat_sq_nonneg t.toRat
  grind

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
  have hinv : (2 : Rat)⁻¹ * (((2 : Int) : Rat) * rMaj.toRat) = (2 : Rat)⁻¹ * 0 :=
    congrArg (fun x => (2 : Rat)⁻¹ * x) h2
  have h2eq : ((2 : Int) : Rat) = (2 : Rat) := rfl
  rw [h2eq] at hinv
  exact hr (by grind)

private theorem biDenotes_two (st : PoolState) : BigInt.Denotes st 5#64 2 :=
  Or.inl ⟨by unfold isInlineInt; omega, by decide⟩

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
  have h1 := bigRat_slot_atRat_sep_ne
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m)
  refine ⟨h1, ?_⟩
  unfold BigRatBinPre
  simp only [h1, ↓reduceIte]
  have h0 : ((BigRat.Slot out ⋆ BigRat.AtRat st a qa) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hm1⟩, hm2⟩

private theorem bigRatBinPost_sqr {st : PoolState} {out a : BitVec 64} {qa qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinPost st out a a qa qa qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm
  simp only [h1, ↓reduceIte] at hm
  fperm hm

private theorem bigRatBinFail_sqr {st : PoolState} {out a : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinFail st out a a qa qa ⋆ R) m) :
    (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm
  simp only [h1, ↓reduceIte] at hm
  fperm hm

/-! ### Pool-Monotonicity & Structural Slot-Scrubbing Automation -/

private class IsPoolMono (P : PoolState → Mem 64 → Prop) : Prop where
  mono : ∀ ⦃s1 s2 : PoolState⦄ ⦃m : Mem 64⦄, s1.Extends s2 → P s1 m → P s2 m

private instance (priority := low) (P : Mem 64 → Prop) : IsPoolMono (fun _ => P) :=
  ⟨fun _ _ _ _ h => h⟩

private instance (P Q : PoolState → Mem 64 → Prop) [IsPoolMono P] [IsPoolMono Q] :
    IsPoolMono (fun st => P st ⋆ Q st) :=
  ⟨fun _ _ _ hExt h => by
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, IsPoolMono.mono hExt h1, IsPoolMono.mono hExt h2⟩⟩

private instance (p : BitVec 64) (q : BigRat) : IsPoolMono (fun st => BigRat.At st p q) :=
  ⟨fun _ _ _ hExt h => BigRat.At.mono hExt h⟩

private theorem isPoolMono_sep {P : PoolState → Mem 64 → Prop} [IsPoolMono P]
    {s1 s2 : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : s1.Extends s2) (hm : (P s1 ⋆ R) m) : (P s2 ⋆ R) m :=
  sep_mono (P' := P s2) (fun _ h => IsPoolMono.mono hExt h) hm

private class ScrubAt (p : BitVec 64) (P : Mem 64 → Prop)
    (Q : outParam (Mem 64 → Prop)) : Prop where
  scrub : ∀ {m : Mem 64}, P m → Q m

private instance (st : PoolState) (p : BitVec 64) (q : BigRat) :
    ScrubAt p (BigRat.At st p q) (BigRat.Slot p) :=
  ⟨fun ⟨hn, hd, hm1, _, _⟩ => ⟨hn, hd, hm1⟩⟩

private instance (p : BitVec 64) (P1 P2 Q1 Q2 : Mem 64 → Prop)
    [ScrubAt p P1 Q1] [ScrubAt p P2 Q2] :
    ScrubAt p (P1 ⋆ P2) (Q1 ⋆ Q2) :=
  ⟨fun h => by
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, ScrubAt.scrub (p := p) h1, ScrubAt.scrub (p := p) h2⟩⟩

private instance (priority := low) (p : BitVec 64) (P : Mem 64 → Prop) : ScrubAt p P P :=
  ⟨fun h => h⟩

private theorem scrub3 (p : BitVec 64) {P Q0 Q1 Q2 : Mem 64 → Prop}
    [ScrubAt p P Q0] [ScrubAt (p + 16#64) Q0 Q1] [ScrubAt (p + 32#64) Q1 Q2]
    {m : Mem 64} (hm : P m) : Q2 m :=
  ScrubAt.scrub (p := p + 32#64) (ScrubAt.scrub (p := p + 16#64) (ScrubAt.scrub (p := p) hm))

private theorem scrub6 (p : BitVec 64) {P Q0 Q1 Q2 Q3 Q4 Q5 : Mem 64 → Prop}
    [ScrubAt p P Q0] [ScrubAt (p + 16#64) Q0 Q1] [ScrubAt (p + 32#64) Q1 Q2]
    [ScrubAt (p + 48#64) Q2 Q3] [ScrubAt (p + 64#64) Q3 Q4] [ScrubAt (p + 80#64) Q4 Q5]
    {m : Mem 64} (hm : P m) : Q5 m :=
  ScrubAt.scrub (p := p + 80#64) (ScrubAt.scrub (p := p + 64#64)
    (ScrubAt.scrub (p := p + 48#64) (ScrubAt.scrub (p := p + 32#64)
      (ScrubAt.scrub (p := p + 16#64) (ScrubAt.scrub (p := p) hm)))))

private theorem bigRatSlots3_eq (p : BitVec 64) :
    BigRatSlotsAt p 3 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  have h2 : p + 16#64 + 16#64 = p + 32#64 := by rw [BitVec.add_assoc]; rfl
  rw [h2]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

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
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

private theorem scr_off0 (p : BitVec 64) :
    p + BitVec.signExtend 64 (0 : BitVec 32) * (16 : BitVec 64) = p := by simp

private theorem scr_off1 (p : BitVec 64) :
    p + BitVec.signExtend 64 (1 : BitVec 32) * (16 : BitVec 64) = p + 16#64 := rfl

private theorem scr_off2 (p : BitVec 64) :
    p + BitVec.signExtend 64 (2 : BitVec 32) * (16 : BitVec 64) = p + 32#64 := rfl

private theorem scr_off3 (p : BitVec 64) :
    p + BitVec.signExtend 64 (3 : BitVec 32) * (16 : BitVec 64) = p + 48#64 := rfl

private theorem scr_off4 (p : BitVec 64) :
    p + BitVec.signExtend 64 (4 : BitVec 32) * (16 : BitVec 64) = p + 64#64 := rfl

private theorem scr_off5 (p : BitVec 64) :
    p + BitVec.signExtend 64 (5 : BitVec 32) * (16 : BitVec 64) = p + 80#64 := rfl

private theorem planeFrameRatAt_flat (st : PoolState) (p : BitVec 64)
    (orig axU axV : BigRat × BigRat × BigRat) :
    PlaneFrameRatAt st p orig axU axV =
      (BigRat.At st p orig.1 ⋆ BigRat.At st (p + 16#64) orig.2.1 ⋆
       BigRat.At st (p + 32#64) orig.2.2 ⋆
       BigRat.At st (p + 48#64) axU.1 ⋆ BigRat.At st (p + 64#64) axU.2.1 ⋆
       BigRat.At st (p + 80#64) axU.2.2 ⋆
       BigRat.At st (p + 96#64) axV.1 ⋆ BigRat.At st (p + 112#64) axV.2.1 ⋆
       BigRat.At st (p + 128#64) axV.2.2) := by
  funext m
  unfold PlaneFrameRatAt Vec3RatAt
  have h1 : p + 48#64 + 16#64 = p + 64#64 := by rw [BitVec.add_assoc]; rfl
  have h2 : p + 48#64 + 32#64 = p + 80#64 := by rw [BitVec.add_assoc]; rfl
  have h3 : p + 96#64 + 16#64 = p + 112#64 := by rw [BitVec.add_assoc]; rfl
  have h4 : p + 96#64 + 32#64 = p + 128#64 := by rw [BitVec.add_assoc]; rfl
  rw [h1, h2, h3, h4]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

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

/-! ### Flat CPS Call Combinators for `br_{add,sub,mul,div}` -/

private theorem wp_br_add_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop} [IsPoolMono R]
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
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hAdd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat + qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_add_toRat, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (by fperm hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (by fperm hm2)

private theorem wp_br_sub_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop} [IsPoolMono R]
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
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hSub ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat - qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_sub_toRat, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (by fperm hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (by fperm hm2)

private theorem wp_br_mul_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop} [IsPoolMono R]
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
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat * qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_mul_toRat, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (by fperm hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (by fperm hm2)

private theorem wp_br_mul_sqr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa : BigRat)
    {R : PoolState → Mem 64 → Prop} [IsPoolMono R]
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
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qa.toRat, R st, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_sqr h1
      (by fperm hm' : (BigRatBinPost st' out a a qa.toRat qa.toRat (qa.toRat * qa.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_mul_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (by fperm hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_sqr h1
      (by fperm hm' : (BigRatBinFail st' out a a qa.toRat qa.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (by fperm hm2)

private theorem wp_br_div_disj {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : BigRat)
    {R : PoolState → Mem 64 → Prop} [IsPoolMono R]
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
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa.toRat ⋆ BigRat.AtRat st b qb.toRat ⋆
      (BiPool.At pool st ⋆ R st)) m)
  refine wp_call_nz_1 (k := fun _ => k) hDiv ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa.toRat, qb.toRat, R st, hWf, by fperm hPre, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 _ hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := bigRatBinPost_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinPost st' out a b qa.toRat qb.toRat (qa.toRat / qb.toRat) ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [bigRat_ofRat_div_toRat qa qb hb, BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hOk st' m' hWf' hExt (by fperm hm2)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := bigRatBinFail_disjoint h1 h2 h3
      (by fperm hm' : (BigRatBinFail st' out a b qa.toRat qb.toRat ⋆
        (BiPool.At pool st' ⋆ R st)) m')
    have hm2 := isPoolMono_sep hExt (by framecalc using hm1 : (R st ⋆ _) m')
    unfold BigRat.AtRat at hm2
    rw [BigRat.ofRat_toRat, BigRat.ofRat_toRat] at hm2
    exact hFail st' m' hWf' hExt (by fperm hm2)

/-! ## 2. `brep_f64_ulp_within_2_wp` (`1`) -/

public theorem brep_f64_ulp_within_2_wp (Γ : Env)
    (hToKey : Γ.Has "brep_f64_bits_to_key" brepF64BitsToKeySpec) :
    ∀ xs m Q X, brepF64UlpWithin2Spec xs m Q X →
      Func.wp Γ brep_f64_ulp_within_2.body xs m Q X := by
  dsimp [brep_f64_ulp_within_2]
  rintro ⟨aBits, bBits, ⟨⟩⟩ m Q X hQ
  dsimp only [brepF64UlpWithin2Spec] at hQ
  unfold Func.wp brep_f64_ulp_within_2_body
  sym =>
    fsteps
    · ftactic =>
        have hfa : f64BitsIsFinite aBits = false :=
          (f64_expMask_eq_iff_not_finite aBits).mp hc
        simpa [f64BitsWithin2Ulp, hfa] using hQ
    · ftactic =>
        have hfb : f64BitsIsFinite bBits = false :=
          (f64_expMask_eq_iff_not_finite bBits).mp hc
        simpa [f64BitsWithin2Ulp, hfb] using hQ
    · ftactic =>
        have hfa : f64BitsIsFinite aBits = true := by
          cases hf : f64BitsIsFinite aBits
          · exact absurd ((f64_expMask_eq_iff_not_finite aBits).mpr hf) (by assumption)
          · rfl
        have hfb : f64BitsIsFinite bBits = true := by
          cases hf : f64BitsIsFinite bBits
          · exact absurd ((f64_expMask_eq_iff_not_finite bBits).mpr hf) (by assumption)
          · rfl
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
                wp_unfold
                dsimp only [vals, Arg.val]
                simpa [f64BitsWithin2Ulp, hfa, hfb, ka, kb, diff, res] using hQ
              · intro J4 hJ4
                wp_unfold
                dsimp only [vals, Arg.val]
                constructor
                · intro hle
                  have hres : (1 : BitVec 64) = res := by
                    dsimp only [res]
                    rw [decide_eq_true (show diff ≤ 2#64 by c0_grind)]; rfl
                  rw [hres]; exact hJ4
                · intro hgt
                  have hres : (0 : BitVec 64) = res := by
                    dsimp only [res]
                    rw [decide_eq_false (show ¬ (diff ≤ 2#64) by c0_grind)]; rfl
                  rw [hres]; exact hJ4
            · intro J3 hJ3
              wp_unfold
              dsimp only [vals, Arg.val]
              constructor
              · intro hge
                have hdiff : ka - kb = diff := by
                  dsimp only [diff]
                  exact (ite_eq_left (by c0_grind)).symm
                rw [hdiff]; exact hJ3
              · intro hlt
                have hdiff : kb - ka = diff := by
                  dsimp only [diff]
                  exact (ite_eq_right (by c0_grind)).symm
                rw [hdiff]; exact hJ3
          · intro J2 hJ2
            wp_unfold
            dsimp only [vals, Arg.val]
            constructor
            · intro hlt
              have hkb : f64BitsToKey bBits + (1 : BitVec 64) = kb := by
                dsimp only [kb, f64KeyNormZero]
                exact (ite_eq_left (show f64BitsToKey bBits < 0x8000000000000000#64 by
                  c0_grind)).symm
              rw [hkb]; exact hJ2
            · intro hge
              have hkb : f64BitsToKey bBits = kb := by
                dsimp only [kb, f64KeyNormZero]
                exact (ite_eq_right (show ¬ (f64BitsToKey bBits < 0x8000000000000000#64) by
                  c0_grind)).symm
              rw [hkb]; exact hJ2
        · intro J1 hJ1
          wp_unfold
          dsimp only [vals, Arg.val]
          constructor
          · intro hlt
            have hka : f64BitsToKey aBits + (1 : BitVec 64) = ka := by
              dsimp only [ka, f64KeyNormZero]
              exact (ite_eq_left (show f64BitsToKey aBits < 0x8000000000000000#64 by
                c0_grind)).symm
            rw [hka]; exact hJ1
          · intro hge
            have hka : f64BitsToKey aBits = ka := by
              dsimp only [ka, f64KeyNormZero]
              exact (ite_eq_right (show ¬ (f64BitsToKey aBits < 0x8000000000000000#64) by
                c0_grind)).symm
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
  let t2 := BigRat.mul t t
  let den := BigRat.add (BigRat.ofInt 1) t2
  let oneSubT2 := BigRat.sub (BigRat.ofInt 1) t2
  let rNumX := BigRat.mul r oneSubT2
  let twoT := BigRat.mul (BigRat.ofInt 2) t
  let rNumY := BigRat.mul r twoT
  have hDenNe : den.num ≠ 0 := stereo_den_num_ne_zero t
  have hOom : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆
       BigRat.At st' rPtr r ⋆ BigRat.At st' tPtr t ⋆ BigRatSlotsAt scrPtr 6 ⋆ R) m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' =>
    (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt').2 rfl hm'
  rw [bigRatSlots6_eq scrPtr] at hm
  obtain ⟨hst0, hst1, hmS0⟩ := bigRat_slot_store_one (st := st)
    (by framecalc using hm : (BigRat.Slot scrPtr ⋆ _) m)
  obtain ⟨hst2, hst3, hmS1⟩ := bigRat_slot_store_two (st := st)
    (by framecalc using hmS0 : (BigRat.Slot (scrPtr + 16#64) ⋆ _)
      (storeMem (storeMem m i64 scrPtr 3#64) i64 (scrPtr + 8#64) 3#64))
  unfold Func.wp brep_stereo_arc90_eval_rat_body
  wp_unfold
  rw [scr_off0, scr_off1, scr_off2]
  refine ⟨hst0, hst1, hst2, hst3, ?_⟩
  -- 1. scr[2] = t^2
  apply wp_br_mul_sqr t
    (R := fun s => BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆ BigRat.At s rPtr r ⋆
      BigRat.At s scrPtr (BigRat.ofInt 1) ⋆ BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
      BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hMul hStWf (by fperm hmS1)
  · intro st1 m1 hSt1Wf hExt01 hm1
    exact hOom hSt1Wf hExt01
      (by rw [bigRatSlots6_eq scrPtr]; have hs := scrub6 scrPtr hm1; fperm hs)
  intro st1 m1 hSt1Wf hExt01 hm1
  wp_unfold; rw [scr_off3, scr_off2]
  -- 2. scr[3] = 1 + t^2
  apply wp_br_add_disj (BigRat.ofInt 1) t2
    (R := fun s => BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆ BigRat.At s rPtr r ⋆
      BigRat.At s tPtr t ⋆ BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hAdd hSt1Wf (by fperm hm1)
  · intro st2 m2 hSt2Wf hExt12 hm2
    exact hOom hSt2Wf (PoolState.Extends.trans hExt01 hExt12)
      (by rw [bigRatSlots6_eq scrPtr]; have hs := scrub6 scrPtr hm2; fperm hs)
  intro st2 m2 hSt2Wf hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  wp_unfold; rw [scr_off4, scr_off2]
  -- 3. scr[4] = 1 - t^2
  apply wp_br_sub_disj (BigRat.ofInt 1) t2
    (R := fun s => BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆ BigRat.At s rPtr r ⋆
      BigRat.At s tPtr t ⋆ BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆
      BigRat.At s (scrPtr + 48#64) den ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hSub hSt2Wf (by fperm hm2)
  · intro st3 m3 hSt3Wf hExt23 hm3
    exact hOom hSt3Wf (PoolState.Extends.trans hExt02 hExt23)
      (by rw [bigRatSlots6_eq scrPtr]; have hs := scrub6 scrPtr hm3; fperm hs)
  intro st3 m3 hSt3Wf hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  wp_unfold; rw [scr_off5, scr_off4]
  -- 4. scr[5] = r * (1 - t^2)
  apply wp_br_mul_disj r oneSubT2
    (R := fun s => BigRat.Slot xPtr ⋆ BigRat.Slot yPtr ⋆ BigRat.At s tPtr t ⋆
      BigRat.At s scrPtr (BigRat.ofInt 1) ⋆ BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆
      BigRat.At s (scrPtr + 32#64) t2 ⋆ BigRat.At s (scrPtr + 48#64) den ⋆ R)
    hMul hSt3Wf (by fperm hm3)
  · intro st4 m4 hSt4Wf hExt34 hm4
    exact hOom hSt4Wf (PoolState.Extends.trans hExt03 hExt34)
      (by rw [bigRatSlots6_eq scrPtr]; have hs := scrub6 scrPtr hm4; fperm hs)
  intro st4 m4 hSt4Wf hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  wp_unfold; rw [scr_off5, scr_off3]
  -- 5. x_out = scr[5] / (1 + t^2)
  apply wp_br_div_disj rNumX den
    (R := fun s => BigRat.Slot yPtr ⋆ BigRat.At s rPtr r ⋆ BigRat.At s tPtr t ⋆
      BigRat.At s scrPtr (BigRat.ofInt 1) ⋆ BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆
      BigRat.At s (scrPtr + 32#64) t2 ⋆ BigRat.At s (scrPtr + 64#64) oneSubT2 ⋆ R)
    hDiv hSt4Wf hDenNe (by fperm hm4)
  · intro st5 m5 hSt5Wf hExt45 hm5
    exact hOom hSt5Wf (PoolState.Extends.trans hExt04 hExt45)
      (by rw [bigRatSlots6_eq scrPtr]; have hs := scrub6 scrPtr hm5; fperm hs)
  intro st5 m5 hSt5Wf hExt45 hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  have hm5' := ScrubAt.scrub (p := scrPtr + 64#64) hm5
  wp_unfold; rw [scr_off4, scr_off1]
  -- 6. scr[4] = 2 * t
  apply wp_br_mul_disj (BigRat.ofInt 2) t
    (R := fun s => BigRat.At s xPtr (BigRat.div rNumX den hDenNe) ⋆ BigRat.Slot yPtr ⋆
      BigRat.At s rPtr r ⋆ BigRat.At s scrPtr (BigRat.ofInt 1) ⋆
      BigRat.At s (scrPtr + 32#64) t2 ⋆ BigRat.At s (scrPtr + 48#64) den ⋆
      BigRat.At s (scrPtr + 80#64) rNumX ⋆ R)
    hMul hSt5Wf (by fperm hm5')
  · intro st6 m6 hSt6Wf hExt56 hm6
    exact hOom hSt6Wf (PoolState.Extends.trans hExt05 hExt56)
      (by rw [bigRatSlots6_eq scrPtr]
          have hs := scrub6 scrPtr (ScrubAt.scrub (p := xPtr) hm6); fperm hs)
  intro st6 m6 hSt6Wf hExt56 hm6
  have hExt06 := PoolState.Extends.trans hExt05 hExt56
  have hm6' := ScrubAt.scrub (p := scrPtr + 80#64) hm6
  wp_unfold; rw [scr_off5, scr_off4]
  -- 7. scr[5] = r * (2 * t)
  apply wp_br_mul_disj r twoT
    (R := fun s => BigRat.At s xPtr (BigRat.div rNumX den hDenNe) ⋆ BigRat.Slot yPtr ⋆
      BigRat.At s tPtr t ⋆ BigRat.At s scrPtr (BigRat.ofInt 1) ⋆
      BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆ BigRat.At s (scrPtr + 32#64) t2 ⋆
      BigRat.At s (scrPtr + 48#64) den ⋆ R)
    hMul hSt6Wf (by fperm hm6')
  · intro st7 m7 hSt7Wf hExt67 hm7
    exact hOom hSt7Wf (PoolState.Extends.trans hExt06 hExt67)
      (by rw [bigRatSlots6_eq scrPtr]
          have hs := scrub6 scrPtr (ScrubAt.scrub (p := xPtr) hm7); fperm hs)
  intro st7 m7 hSt7Wf hExt67 hm7
  have hExt07 := PoolState.Extends.trans hExt06 hExt67
  wp_unfold; rw [scr_off5, scr_off3]
  -- 8. y_out = scr[5] / (1 + t^2)
  apply wp_br_div_disj rNumY den
    (R := fun s => BigRat.At s xPtr (BigRat.div rNumX den hDenNe) ⋆ BigRat.At s rPtr r ⋆
      BigRat.At s tPtr t ⋆ BigRat.At s scrPtr (BigRat.ofInt 1) ⋆
      BigRat.At s (scrPtr + 16#64) (BigRat.ofInt 2) ⋆ BigRat.At s (scrPtr + 32#64) t2 ⋆
      BigRat.At s (scrPtr + 64#64) twoT ⋆ R)
    hDiv hSt7Wf hDenNe (by fperm hm7)
  · intro st8 m8 hSt8Wf hExt78 hm8
    exact hOom hSt8Wf (PoolState.Extends.trans hExt07 hExt78)
      (by rw [bigRatSlots6_eq scrPtr]
          have hs := scrub6 scrPtr (ScrubAt.scrub (p := xPtr) hm8); fperm hs)
  intro st8 m8 hSt8Wf hExt78 hm8
  have hExt08 := PoolState.Extends.trans hExt07 hExt78
  wp_unfold
  have hs := scrub6 scrPtr hm8
  exact (hQ 1#64 st8 m8 (Or.inr rfl) hSt8Wf hExt08).1 rfl hDenNe
    (by rw [bigRatSlots6_eq scrPtr]; fperm hs)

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
  have hOom : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆
       BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆ BigRat.Slot (outPtr + 32#64) ⋆
       BigRat.At st' framePtr orig.1 ⋆ BigRat.At st' (framePtr + 16#64) orig.2.1 ⋆
       BigRat.At st' (framePtr + 32#64) orig.2.2 ⋆
       BigRat.At st' (framePtr + 48#64) axU.1 ⋆ BigRat.At st' (framePtr + 64#64) axU.2.1 ⋆
       BigRat.At st' (framePtr + 80#64) axU.2.2 ⋆
       BigRat.At st' (framePtr + 96#64) axV.1 ⋆ BigRat.At st' (framePtr + 112#64) axV.2.1 ⋆
       BigRat.At st' (framePtr + 128#64) axV.2.2 ⋆
       BigRat.At st' uPtr u ⋆ BigRat.At st' vPtr v ⋆
       BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R) m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => by
    have hpack : (BiPool.At poolPtr st' ⋆ Vec3RatSlot outPtr ⋆
        PlaneFrameRatAt st' framePtr orig axU axV ⋆
        BigRat.At st' uPtr u ⋆ BigRat.At st' vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m' := by
      rw [planeFrameRatAt_flat, bigRatSlots3_eq scrPtr]
      unfold Vec3RatSlot
      fperm hm'
    exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt').2 rfl hpack
  rw [bigRatSlots3_eq scrPtr, planeFrameRatAt_flat] at hm
  unfold Vec3RatSlot at hm
  unfold Func.wp brep_plane_eval_rat_body
  wp_unfold
  -- X.1: scr[0] = u * ax_u.x
  apply wp_br_mul_disj u axU.1
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 64#64) axU.2.1 ⋆ BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s vPtr v ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R)
    hMul hStWf (by fperm hm)
  · intro st1 m1 hSt1Wf hExt01 hm1
    exact hOom hSt1Wf hExt01 (by have hs := scrub3 outPtr (scrub3 scrPtr hm1); fperm hs)
  intro st1 m1 hSt1Wf hExt01 hm1
  wp_unfold; rw [scr_off1]
  -- X.2: scr[1] = v * ax_v.x
  apply wp_br_mul_disj v axV.1
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 112#64) axV.2.1 ⋆ BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s scrPtr uAx ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R)
    hMul hSt1Wf (by fperm hm1)
  · intro st2 m2 hSt2Wf hExt12 hm2
    exact hOom hSt2Wf (PoolState.Extends.trans hExt01 hExt12)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm2); fperm hs)
  intro st2 m2 hSt2Wf hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  wp_unfold; rw [scr_off2]
  -- X.3: scr[2] = orig.x + scr[0]
  apply wp_br_add_disj orig.1 uAx
    (R := fun s => BigRat.Slot outPtr ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s (framePtr + 16#64) orig.2.1 ⋆ BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s (scrPtr + 16#64) vAx ⋆ R)
    hAdd hSt2Wf (by fperm hm2)
  · intro st3 m3 hSt3Wf hExt23 hm3
    exact hOom hSt3Wf (PoolState.Extends.trans hExt02 hExt23)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm3); fperm hs)
  intro st3 m3 hSt3Wf hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  wp_unfold; rw [scr_off2, scr_off1]
  -- X.4: out.x = scr[2] + scr[1]
  apply wp_br_add_disj sAx vAx
    (R := fun s => BigRat.Slot (outPtr + 16#64) ⋆ BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s scrPtr uAx ⋆ R)
    hAdd hSt3Wf (by fperm hm3)
  · intro st4 m4 hSt4Wf hExt34 hm4
    exact hOom hSt4Wf (PoolState.Extends.trans hExt03 hExt34)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm4); fperm hs)
  intro st4 m4 hSt4Wf hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  have hm4s := scrub3 scrPtr hm4
  wp_unfold
  -- Y.1: scr[0] = u * ax_u.y
  apply wp_br_mul_disj u axU.2.1
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s vPtr v ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R)
    hMul hSt4Wf (by fperm hm4s)
  · intro st5 m5 hSt5Wf hExt45 hm5
    exact hOom hSt5Wf (PoolState.Extends.trans hExt04 hExt45)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm5); fperm hs)
  intro st5 m5 hSt5Wf hExt45 hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  wp_unfold; rw [scr_off1]
  -- Y.2: scr[1] = v * ax_v.y
  apply wp_br_mul_disj v axV.2.1
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s scrPtr uAy ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R)
    hMul hSt5Wf (by fperm hm5)
  · intro st6 m6 hSt6Wf hExt56 hm6
    exact hOom hSt6Wf (PoolState.Extends.trans hExt05 hExt56)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm6); fperm hs)
  intro st6 m6 hSt6Wf hExt56 hm6
  have hExt06 := PoolState.Extends.trans hExt05 hExt56
  wp_unfold; rw [scr_off2]
  -- Y.3: scr[2] = orig.y + scr[0]
  apply wp_br_add_disj orig.2.1 uAy
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.Slot (outPtr + 16#64) ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s (scrPtr + 16#64) vAy ⋆ R)
    hAdd hSt6Wf (by fperm hm6)
  · intro st7 m7 hSt7Wf hExt67 hm7
    exact hOom hSt7Wf (PoolState.Extends.trans hExt06 hExt67)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm7); fperm hs)
  intro st7 m7 hSt7Wf hExt67 hm7
  have hExt07 := PoolState.Extends.trans hExt06 hExt67
  wp_unfold; rw [scr_off2, scr_off1]
  -- Y.4: out.y = scr[2] + scr[1]
  apply wp_br_add_disj sAy vAy
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s scrPtr uAy ⋆ R)
    hAdd hSt7Wf (by fperm hm7)
  · intro st8 m8 hSt8Wf hExt78 hm8
    exact hOom hSt8Wf (PoolState.Extends.trans hExt07 hExt78)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm8); fperm hs)
  intro st8 m8 hSt8Wf hExt78 hm8
  have hExt08 := PoolState.Extends.trans hExt07 hExt78
  have hm8s := scrub3 scrPtr hm8
  wp_unfold
  -- Z.1: scr[0] = u * ax_u.z
  apply wp_br_mul_disj u axU.2.2
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.At s (outPtr + 16#64) py ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s vPtr v ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R)
    hMul hSt8Wf (by fperm hm8s)
  · intro st9 m9 hSt9Wf hExt89 hm9
    exact hOom hSt9Wf (PoolState.Extends.trans hExt08 hExt89)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm9); fperm hs)
  intro st9 m9 hSt9Wf hExt89 hm9
  have hExt09 := PoolState.Extends.trans hExt08 hExt89
  wp_unfold; rw [scr_off1]
  -- Z.2: scr[1] = v * ax_v.z
  apply wp_br_mul_disj v axV.2.2
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.At s (outPtr + 16#64) py ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s scrPtr uAz ⋆ BigRat.Slot (scrPtr + 32#64) ⋆ R)
    hMul hSt9Wf (by fperm hm9)
  · intro st10 m10 hSt10Wf hExt910 hm10
    exact hOom hSt10Wf (PoolState.Extends.trans hExt09 hExt910)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm10); fperm hs)
  intro st10 m10 hSt10Wf hExt910 hm10
  have hExt010 := PoolState.Extends.trans hExt09 hExt910
  wp_unfold; rw [scr_off2]
  -- Z.3: scr[2] = orig.z + scr[0]
  apply wp_br_add_disj orig.2.2 uAz
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.At s (outPtr + 16#64) py ⋆
      BigRat.Slot (outPtr + 32#64) ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s (scrPtr + 16#64) vAz ⋆ R)
    hAdd hSt10Wf (by fperm hm10)
  · intro st11 m11 hSt11Wf hExt1011 hm11
    exact hOom hSt11Wf (PoolState.Extends.trans hExt010 hExt1011)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm11); fperm hs)
  intro st11 m11 hSt11Wf hExt1011 hm11
  have hExt011 := PoolState.Extends.trans hExt010 hExt1011
  wp_unfold; rw [scr_off2, scr_off1]
  -- Z.4: out.z = scr[2] + scr[1]
  apply wp_br_add_disj sAz vAz
    (R := fun s => BigRat.At s outPtr px ⋆ BigRat.At s (outPtr + 16#64) py ⋆
      BigRat.At s framePtr orig.1 ⋆ BigRat.At s (framePtr + 16#64) orig.2.1 ⋆
      BigRat.At s (framePtr + 32#64) orig.2.2 ⋆
      BigRat.At s (framePtr + 48#64) axU.1 ⋆ BigRat.At s (framePtr + 64#64) axU.2.1 ⋆
      BigRat.At s (framePtr + 80#64) axU.2.2 ⋆
      BigRat.At s (framePtr + 96#64) axV.1 ⋆ BigRat.At s (framePtr + 112#64) axV.2.1 ⋆
      BigRat.At s (framePtr + 128#64) axV.2.2 ⋆
      BigRat.At s uPtr u ⋆ BigRat.At s vPtr v ⋆ BigRat.At s scrPtr uAz ⋆ R)
    hAdd hSt11Wf (by fperm hm11)
  · intro st12 m12 hSt12Wf hExt1112 hm12
    exact hOom hSt12Wf (PoolState.Extends.trans hExt011 hExt1112)
      (by have hs := scrub3 outPtr (scrub3 scrPtr hm12); fperm hs)
  intro st12 m12 hSt12Wf hExt1112 hm12
  have hExt012 := PoolState.Extends.trans hExt011 hExt1112
  wp_unfold
  have hs := scrub3 scrPtr hm12
  have hmOut : (BiPool.At poolPtr st12 ⋆ Vec3RatAt st12 outPtr (px, py, pz) ⋆
      PlaneFrameRatAt st12 framePtr orig axU axV ⋆
      BigRat.At st12 uPtr u ⋆ BigRat.At st12 vPtr v ⋆ BigRatSlotsAt scrPtr 3 ⋆ R) m12 := by
    rw [planeFrameRatAt_flat, bigRatSlots3_eq scrPtr]
    unfold Vec3RatAt
    fperm hs
  exact (hQ 1#64 st12 m12 (Or.inr rfl) hSt12Wf hExt012).1 rfl hmOut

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
    unfold TorusGeomRatAt at hm; fperm hm
  rw [bigRat_at_eq_atRat st (torPtr + 48#64) rMaj] at hmUnp
  obtain ⟨hRmNum, hRmDen, hdRmNum, _hdRmDen, hmCells⟩ := bigRat_atRat_unpack hmUnp
  rw [BigRat.ofRat_toRat] at hdRmNum
  have hLdRm : loadVal m i64 (torPtr + 48#64) = some hRmNum :=
    loadVal_cell64 (by framecalc using hmCells : (cell64 (torPtr + 48#64) hRmNum ⋆ _) m)
  unfold Func.wp brep_torus_inv_rho_rat_body
  wp_unfold
  refine ⟨hRmNum, hLdRm, ?_⟩
  constructor
  · -- Degenerate branch: `tor->R_maj.num == BI_ZERO` -> `BREP_ERR_DEGENERATE` (`3#64`)
    intro hRmEq1
    have hRmZero : rMaj.num = 0 := (biDenotes_eq_biZero_iff hdRmNum).mp hRmEq1
    exact (hQ 3#64 st m (Or.inr (Or.inr rfl)) hStWf (PoolState.Extends.refl st)
      ⟨fun _ => hRmZero, fun _ => rfl⟩).2 (by decide) hm
  -- Non-degenerate branch: `rMaj.num ≠ 0`, hence `den.num ≠ 0`
  intro hRmNe1
  have hRmNe0 : rMaj.num ≠ 0 := fun h0 => hRmNe1 ((biDenotes_eq_biZero_iff hdRmNum).mpr h0)
  have hDenNe : den.num ≠ 0 := torus_den_num_ne_zero hRmNe0
  have hOom : ∀ {st' : PoolState} {m' : Mem 64},
      st'.Wf → st.Extends st' →
      (BiPool.At poolPtr st' ⋆ BigRat.Slot rhoPtr ⋆
       BigRat.At st' torPtr center.1 ⋆ BigRat.At st' (torPtr + 16#64) center.2.1 ⋆
       BigRat.At st' (torPtr + 32#64) center.2.2 ⋆
       BigRat.At st' (torPtr + 48#64) rMaj ⋆ BigRat.At st' (torPtr + 64#64) rMin ⋆
       BigRat.At st' ptPtr pt.1 ⋆ BigRat.At st' (ptPtr + 16#64) pt.2.1 ⋆
       BigRat.At st' (ptPtr + 32#64) pt.2.2 ⋆
       BigRat.Slot scrPtr ⋆ BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
       BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
       BigRat.Slot (scrPtr + 80#64) ⋆ R) m' →
      Q (0#64, ()) m' := fun {st' m'} hWf' hExt' hm' => by
    have hpack : (BiPool.At poolPtr st' ⋆ BigRat.Slot rhoPtr ⋆
        TorusGeomRatAt st' torPtr center rMaj rMin ⋆ Vec3RatAt st' ptPtr pt ⋆
        BigRatSlotsAt scrPtr 6 ⋆ R) m' := by
      rw [bigRatSlots6_eq scrPtr]
      unfold TorusGeomRatAt Vec3RatAt
      fperm hm'
    exact (hQ 0#64 st' m' (Or.inl rfl) hWf' hExt'
      ⟨fun h => absurd h (by decide), fun h => absurd h hRmNe0⟩).2 (by decide) hpack
  rw [bigRatSlots6_eq scrPtr] at hm
  unfold TorusGeomRatAt Vec3RatAt at hm
  -- 1. scr[0] = pt.x - center.x = dx
  apply wp_br_sub_disj pt.1 center.1
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s (torPtr + 16#64) center.2.1 ⋆ BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆ BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.Slot (scrPtr + 16#64) ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
      BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hSub hStWf (by fperm hm)
  · intro st1 m1 hSt1Wf hExt01 hm1
    exact hOom hSt1Wf hExt01 (by have hs := scrub6 scrPtr hm1; fperm hs)
  intro st1 m1 hSt1Wf hExt01 hm1
  wp_unfold; rw [scr_off1]
  -- 2. scr[1] = dx^2
  apply wp_br_mul_sqr dx
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.Slot (scrPtr + 32#64) ⋆ BigRat.Slot (scrPtr + 48#64) ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hMul hSt1Wf (by fperm hm1)
  · intro st2 m2 hSt2Wf hExt12 hm2
    exact hOom hSt2Wf (PoolState.Extends.trans hExt01 hExt12)
      (by have hs := scrub6 scrPtr hm2; fperm hs)
  intro st2 m2 hSt2Wf hExt12 hm2
  have hExt02 := PoolState.Extends.trans hExt01 hExt12
  have hm2' := ScrubAt.scrub (p := scrPtr) hm2
  wp_unfold
  -- 3. scr[0] = pt.y - center.y = dy
  apply wp_br_sub_disj pt.2.1 center.2.1
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s (scrPtr + 16#64) dx2 ⋆ BigRat.Slot (scrPtr + 32#64) ⋆
      BigRat.Slot (scrPtr + 48#64) ⋆ BigRat.Slot (scrPtr + 64#64) ⋆
      BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hSub hSt2Wf (by fperm hm2')
  · intro st3 m3 hSt3Wf hExt23 hm3
    exact hOom hSt3Wf (PoolState.Extends.trans hExt02 hExt23)
      (by have hs := scrub6 scrPtr hm3; fperm hs)
  intro st3 m3 hSt3Wf hExt23 hm3
  have hExt03 := PoolState.Extends.trans hExt02 hExt23
  wp_unfold; rw [scr_off2]
  -- 4. scr[2] = dy^2
  apply wp_br_mul_sqr dy
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s (scrPtr + 16#64) dx2 ⋆ BigRat.Slot (scrPtr + 48#64) ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hMul hSt3Wf (by fperm hm3)
  · intro st4 m4 hSt4Wf hExt34 hm4
    exact hOom hSt4Wf (PoolState.Extends.trans hExt03 hExt34)
      (by have hs := scrub6 scrPtr hm4; fperm hs)
  intro st4 m4 hSt4Wf hExt34 hm4
  have hExt04 := PoolState.Extends.trans hExt03 hExt34
  wp_unfold; rw [scr_off3, scr_off1, scr_off2]
  -- 5. scr[3] = dx^2 + dy^2 = dxy2
  apply wp_br_add_disj dx2 dy2
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr dy ⋆ BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hAdd hSt4Wf (by fperm hm4)
  · intro st5 m5 hSt5Wf hExt45 hm5
    exact hOom hSt5Wf (PoolState.Extends.trans hExt04 hExt45)
      (by have hs := scrub6 scrPtr hm5; fperm hs)
  intro st5 m5 hSt5Wf hExt45 hm5
  have hExt05 := PoolState.Extends.trans hExt04 hExt45
  have hm5' := ScrubAt.scrub (p := scrPtr) hm5
  wp_unfold
  -- 6. scr[0] = pt.z - center.z = dz
  apply wp_br_sub_disj pt.2.2 center.2.2
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (scrPtr + 16#64) dx2 ⋆ BigRat.At s (scrPtr + 32#64) dy2 ⋆
      BigRat.At s (scrPtr + 48#64) dxy2 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hSub hSt5Wf (by fperm hm5')
  · intro st6 m6 hSt6Wf hExt56 hm6
    exact hOom hSt6Wf (PoolState.Extends.trans hExt05 hExt56)
      (by have hs := scrub6 scrPtr hm6; fperm hs)
  intro st6 m6 hSt6Wf hExt56 hm6
  have hExt06 := PoolState.Extends.trans hExt05 hExt56
  have hm6' := ScrubAt.scrub (p := scrPtr + 32#64) hm6
  wp_unfold; rw [scr_off2]
  -- 7. scr[2] = dz^2
  apply wp_br_mul_sqr dz
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s (scrPtr + 16#64) dx2 ⋆ BigRat.At s (scrPtr + 48#64) dxy2 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hMul hSt6Wf (by fperm hm6')
  · intro st7 m7 hSt7Wf hExt67 hm7
    exact hOom hSt7Wf (PoolState.Extends.trans hExt06 hExt67)
      (by have hs := scrub6 scrPtr hm7; fperm hs)
  intro st7 m7 hSt7Wf hExt67 hm7
  have hExt07 := PoolState.Extends.trans hExt06 hExt67
  have hm7' := ScrubAt.scrub (p := scrPtr + 16#64) hm7
  wp_unfold; rw [scr_off1, scr_off3, scr_off2]
  -- 8. scr[1] = dxy2 + dz^2 = dist2
  apply wp_br_add_disj dxy2 dz2
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr dz ⋆ BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hAdd hSt7Wf (by fperm hm7')
  · intro st8 m8 hSt8Wf hExt78 hm8
    exact hOom hSt8Wf (PoolState.Extends.trans hExt07 hExt78)
      (by have hs := scrub6 scrPtr hm8; fperm hs)
  intro st8 m8 hSt8Wf hExt78 hm8
  have hExt08 := PoolState.Extends.trans hExt07 hExt78
  have hm8' := ScrubAt.scrub (p := scrPtr + 32#64) hm8
  wp_unfold; rw [scr_off2]
  -- 9. scr[2] = R_maj^2
  apply wp_br_mul_sqr rMaj
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr dz ⋆ BigRat.At s (scrPtr + 16#64) dist2 ⋆
      BigRat.At s (scrPtr + 48#64) dxy2 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hMul hSt8Wf (by fperm hm8')
  · intro st9 m9 hSt9Wf hExt89 hm9
    exact hOom hSt9Wf (PoolState.Extends.trans hExt08 hExt89)
      (by have hs := scrub6 scrPtr hm9; fperm hs)
  intro st9 m9 hSt9Wf hExt89 hm9
  have hExt09 := PoolState.Extends.trans hExt08 hExt89
  have hm9' := ScrubAt.scrub (p := scrPtr + 48#64) hm9
  wp_unfold; rw [scr_off3]
  -- 10. scr[3] = r_min^2
  apply wp_br_mul_sqr rMin
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr dz ⋆ BigRat.At s (scrPtr + 16#64) dist2 ⋆
      BigRat.At s (scrPtr + 32#64) rMaj2 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ BigRat.Slot (scrPtr + 80#64) ⋆ R)
    hMul hSt9Wf (by fperm hm9')
  · intro st10 m10 hSt10Wf hExt910 hm10
    exact hOom hSt10Wf (PoolState.Extends.trans hExt09 hExt910)
      (by have hs := scrub6 scrPtr hm10; fperm hs)
  intro st10 m10 hSt10Wf hExt910 hm10
  have hExt010 := PoolState.Extends.trans hExt09 hExt910
  wp_unfold; rw [scr_off5, scr_off1, scr_off2]
  -- 11. scr[5] = dist2 + R_maj^2
  apply wp_br_add_disj dist2 rMaj2
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr dz ⋆ BigRat.At s (scrPtr + 48#64) rMin2 ⋆
      BigRat.Slot (scrPtr + 64#64) ⋆ R)
    hAdd hSt10Wf (by fperm hm10)
  · intro st11 m11 hSt11Wf hExt1011 hm11
    exact hOom hSt11Wf (PoolState.Extends.trans hExt010 hExt1011)
      (by have hs := scrub6 scrPtr hm11; fperm hs)
  intro st11 m11 hSt11Wf hExt1011 hm11
  have hExt011 := PoolState.Extends.trans hExt010 hExt1011
  wp_unfold; rw [scr_off4, scr_off5, scr_off3]
  -- 12. scr[4] = (dist2 + R_maj^2) - r_min^2 = num
  apply wp_br_sub_disj dist2PlusR rMin2
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr dz ⋆ BigRat.At s (scrPtr + 16#64) dist2 ⋆
      BigRat.At s (scrPtr + 32#64) rMaj2 ⋆ R)
    hSub hSt11Wf (by fperm hm11)
  · intro st12 m12 hSt12Wf hExt1112 hm12
    exact hOom hSt12Wf (PoolState.Extends.trans hExt011 hExt1112)
      (by have hs := scrub6 scrPtr hm12; fperm hs)
  intro st12 m12 hSt12Wf hExt1112 hm12
  have hExt012 := PoolState.Extends.trans hExt011 hExt1112
  have hm12s := ScrubAt.scrub (p := scrPtr + 80#64) (ScrubAt.scrub (p := scrPtr) hm12)
  obtain ⟨hst2a, hst2b, hm12Two⟩ := bigRat_slot_store_two (st := st12)
    (by framecalc using hm12s : (BigRat.Slot scrPtr ⋆ _) m12)
  wp_unfold; rw [scr_off0, scr_off5]
  refine ⟨hst2a, hst2b, ?_⟩
  -- 13. scr[5] = 2 * R_maj = den
  apply wp_br_mul_disj (BigRat.ofInt 2) rMaj
    (R := fun s => BigRat.Slot rhoPtr ⋆
      BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s (scrPtr + 16#64) dist2 ⋆ BigRat.At s (scrPtr + 32#64) rMaj2 ⋆
      BigRat.At s (scrPtr + 48#64) rMin2 ⋆ BigRat.At s (scrPtr + 64#64) num ⋆ R)
    hMul hSt12Wf (by fperm hm12Two)
  · intro st13 m13 hSt13Wf hExt1213 hm13
    exact hOom hSt13Wf (PoolState.Extends.trans hExt012 hExt1213)
      (by have hs := scrub6 scrPtr hm13; fperm hs)
  intro st13 m13 hSt13Wf hExt1213 hm13
  have hExt013 := PoolState.Extends.trans hExt012 hExt1213
  wp_unfold; rw [scr_off4, scr_off5]
  -- 14. rho_out = num / den
  apply wp_br_div_disj num den
    (R := fun s => BigRat.At s torPtr center.1 ⋆ BigRat.At s (torPtr + 16#64) center.2.1 ⋆
      BigRat.At s (torPtr + 32#64) center.2.2 ⋆
      BigRat.At s (torPtr + 48#64) rMaj ⋆ BigRat.At s (torPtr + 64#64) rMin ⋆
      BigRat.At s ptPtr pt.1 ⋆ BigRat.At s (ptPtr + 16#64) pt.2.1 ⋆
      BigRat.At s (ptPtr + 32#64) pt.2.2 ⋆
      BigRat.At s scrPtr (BigRat.ofInt 2) ⋆ BigRat.At s (scrPtr + 16#64) dist2 ⋆
      BigRat.At s (scrPtr + 32#64) rMaj2 ⋆ BigRat.At s (scrPtr + 48#64) rMin2 ⋆ R)
    hDiv hSt13Wf hDenNe (by fperm hm13)
  · intro st14 m14 hSt14Wf hExt1314 hm14
    exact hOom hSt14Wf (PoolState.Extends.trans hExt013 hExt1314)
      (by have hs := scrub6 scrPtr hm14; fperm hs)
  intro st14 m14 hSt14Wf hExt1314 hm14
  have hExt014 := PoolState.Extends.trans hExt013 hExt1314
  wp_unfold
  have hs := scrub6 scrPtr hm14
  have hmOut : (BiPool.At poolPtr st14 ⋆ BigRat.At st14 rhoPtr (BigRat.div num den hDenNe) ⋆
      TorusGeomRatAt st14 torPtr center rMaj rMin ⋆ Vec3RatAt st14 ptPtr pt ⋆
      BigRatSlotsAt scrPtr 6 ⋆ R) m14 := by
    rw [bigRatSlots6_eq scrPtr]
    unfold TorusGeomRatAt Vec3RatAt
    fperm hs
  exact (hQ 1#64 st14 m14 (Or.inr (Or.inl rfl)) hSt14Wf hExt014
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
