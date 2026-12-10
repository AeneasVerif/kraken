/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Proofs.BigNumOom
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Omega

/-!
# Unbudgeted Aliasing-Safe `BigRat` OOM WP Proofs & Array Helpers (`Flint/Proofs/FmpqMatBrOom.lean`)

Provides:
* `Γ`-parametric FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for
  the `5` unbudgeted aliasing-safe `BigRat` operations in `fmpqMatBigNumOomSpecs`:
  `br_from_i64_oom_wp`, `br_add_oom_alias_wp`, `br_sub_oom_alias_wp`, `br_mul_oom_alias_wp`,
  `br_div_oom_alias_wp`.
* Closed `44`-row `fmpqMatBigNumOomSegCert : SegCert [] bigNumMod.fns fmpqMatBigNumOomSpecs`.
* Reusable `BigRatBinPre`/`Post`/`Fail`, `BigRatArrayAt`, and `BigRatSlotsAt` helpers (indexing,
  random-access splitting, two-index splitting, and `region`/`MemDom` arena bridges) for
  `FmpqMatCore`, `FmpqMatDet`, and `FmpqMatCharpoly`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Flint.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Src.BigInt
open LeanQbe.T.Std.BigNum.Src.BigRat
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. `BigRat.ofRat` Homomorphisms & Cell/Slot Helpers -/

theorem bigRat_ofRat_zero : BigRat.ofRat (0 : Rat) = BigRat.zero := rfl

theorem bigRat_ofRat_one : BigRat.ofRat (1 : Rat) = BigRat.one := rfl

theorem bigRat_ofRat_intCast (z : Int) : BigRat.ofRat (z : Rat) = BigRat.ofInt z := rfl

theorem bigRat_ofRat_neg (q : Rat) : BigRat.ofRat (-q) = (BigRat.ofRat q).neg := by
  have h1 := BigRat.toRat_neg (BigRat.ofRat q)
  rw [BigRat.toRat_ofRat] at h1
  have h2 := congrArg BigRat.ofRat h1
  simpa [BigRat.ofRat_toRat] using h2.symm

theorem bigRat_ofRat_add (qa qb : Rat) :
    BigRat.ofRat (qa + qb) = (BigRat.ofRat qa).add (BigRat.ofRat qb) := by
  have h1 := BigRat.toRat_add (BigRat.ofRat qa) (BigRat.ofRat qb)
  rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
  have h2 := congrArg BigRat.ofRat h1
  simpa [BigRat.ofRat_toRat] using h2.symm

theorem bigRat_ofRat_sub (qa qb : Rat) :
    BigRat.ofRat (qa - qb) = (BigRat.ofRat qa).sub (BigRat.ofRat qb) := by
  have h1 := BigRat.toRat_sub (BigRat.ofRat qa) (BigRat.ofRat qb)
  rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
  have h2 := congrArg BigRat.ofRat h1
  simpa [BigRat.ofRat_toRat] using h2.symm

theorem bigRat_ofRat_mul (qa qb : Rat) :
    BigRat.ofRat (qa * qb) = (BigRat.ofRat qa).mul (BigRat.ofRat qb) := by
  have h1 := BigRat.toRat_mul (BigRat.ofRat qa) (BigRat.ofRat qb)
  rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
  have h2 := congrArg BigRat.ofRat h1
  simpa [BigRat.ofRat_toRat] using h2.symm

theorem bigRat_ofRat_div (qa qb : Rat) (hb : (BigRat.ofRat qb).num ≠ 0) :
    BigRat.ofRat (qa / qb) = (BigRat.ofRat qa).div (BigRat.ofRat qb) hb := by
  have h1 := BigRat.toRat_div (BigRat.ofRat qa) (BigRat.ofRat qb) hb
  rw [BigRat.toRat_ofRat, BigRat.toRat_ofRat] at h1
  have h2 := congrArg BigRat.ofRat h1
  simpa [BigRat.ofRat_toRat] using h2.symm

theorem bigRat_ofRat_num_eq_zero_iff (q : Rat) : (BigRat.ofRat q).num = 0 ↔ q = 0 := by
  constructor
  · intro h
    have h1 : (BigRat.ofRat q) = BigRat.zero := by
      apply BigRat.eq_of_cross_eq; simp [BigRat.zero, h]
    have h2 := congrArg BigRat.toRat h1
    simpa [BigRat.toRat_ofRat, BigRat.toRat_zero] using h2
  · intro h; subst h; rfl

theorem bigRat_slot_store {out hn hd : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot out ⋆ R) m) :
    storeOk m i64 out ∧
    storeOk (storeMem m i64 out hn) i64 (out + 8#64) ∧
    (cell64 out hn ⋆ cell64 (out + 8#64) hd ⋆ R)
      (storeMem (storeMem m i64 out hn) i64 (out + 8#64) hd) := by
  change (Pair64Slot out ⋆ R) m at hm
  obtain ⟨h1, h2, hm'⟩ := Pair64Slot.store_cells (w0 := hn) (w1 := hd) hm
  exact ⟨h1, h2, by framecalc using hm'⟩

theorem bigRat_atRat_pack {st : PoolState} {out hn hd : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hdn : BigInt.Denotes st hn (BigRat.ofRat q).num)
    (hdd : BigInt.Denotes st hd ((BigRat.ofRat q).den : Int))
    (hm : (cell64 out hn ⋆ cell64 (out + 8#64) hd ⋆ R) m) :
    (BigRat.AtRat st out q ⋆ R) m := by
  have hm' : ((cell64 out hn ⋆ cell64 (out + 8#64) hd) ⋆ R) m := by framecalc using hm
  rcases sep_iff.mp hm' with ⟨m1, m2, hu, hdisj, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩

theorem bigRat_atRat_unpack {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      BigInt.Denotes st hn (BigRat.ofRat q).num ∧
      BigInt.Denotes st hd ((BigRat.ofRat q).den : Int) ∧
      (cell64 p hn ⋆ cell64 (p + 8#64) hd ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hdisj, ⟨hn, hd, hm1, hdn, hdd⟩, hm2⟩
  refine ⟨hn, hd, hdn, hdd, ?_⟩
  have h12 : ((cell64 p hn ⋆ cell64 (p + 8#64) hd) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hdisj, hm1, hm2⟩
  framecalc using h12

theorem bigRat_atRat_to_slot {st : PoolState} {p : BitVec 64} {q : Rat} {m : Mem 64}
    (hm : BigRat.AtRat st p q m) : BigRat.Slot p m := by
  rcases hm with ⟨hn, hd, hm1, _, _⟩
  exact ⟨hn, hd, hm1⟩

theorem bigRat_atRat_to_slot_sep {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    (BigRat.Slot p ⋆ R) m :=
  sep_mono (fun _ h => bigRat_atRat_to_slot h) hm

theorem bigRat_slot_sep_ne {p q : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.Slot q ⋆ R) m) : p ≠ q := by
  have hm0 : (BigRat.Slot p ⋆ (BigRat.Slot q ⋆ R)) m := by framecalc using hm
  rcases sep_iff.mp hm0 with ⟨m1, m2, hu, hd, ⟨w0, w1, hm1⟩, hm2⟩
  rcases sep_iff.mp hm2 with ⟨m21, m22, hu2, hd2, ⟨u0, u1, hm21⟩, hm22⟩
  have hfull : ((cell64 p w0 ⋆ cell64 (p + 8#64) w1) ⋆
      ((cell64 q u0 ⋆ cell64 (q + 8#64) u1) ⋆ R)) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, sep_iff.mpr ⟨m21, m22, hu2, hd2, hm21, hm22⟩⟩
  exact cell64_sep_ne (by framecalc using hfull :
    (cell64 p w0 ⋆ cell64 q u0 ⋆ (cell64 (p + 8#64) w1 ⋆ cell64 (q + 8#64) u1 ⋆ R)) m)

theorem bigRat_atRat_sep_ne {st : PoolState} {p q : BitVec 64} {qp qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st p qp ⋆ BigRat.AtRat st q qq ⋆ R) m) : p ≠ q := by
  have h1 := bigRat_atRat_to_slot_sep
    (by framecalc using hm : (BigRat.AtRat st p qp ⋆ (BigRat.AtRat st q qq ⋆ R)) m)
  have h2 := bigRat_atRat_to_slot_sep
    (by framecalc using h1 : (BigRat.AtRat st q qq ⋆ (BigRat.Slot p ⋆ R)) m)
  exact bigRat_slot_sep_ne (by framecalc using h2 : (BigRat.Slot p ⋆ BigRat.Slot q ⋆ R) m)

theorem bigRat_slot_atRat_sep_ne {st : PoolState} {p q : BitVec 64} {qq : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ BigRat.AtRat st q qq ⋆ R) m) : p ≠ q := by
  have h1 := bigRat_atRat_to_slot_sep
    (by framecalc using hm : (BigRat.AtRat st q qq ⋆ (BigRat.Slot p ⋆ R)) m)
  exact bigRat_slot_sep_ne (by framecalc using h1 : (BigRat.Slot p ⋆ BigRat.Slot q ⋆ R) m)

/-! ## 2. `BigRatBinRest` / `BigRatBinPre` / `BigRatBinPost` / `BigRatBinFail` Lemmas -/

theorem BigRatBinRest.mono {st st' : PoolState} {out a b : BitVec 64} {qa qb : Rat}
    {m : Mem 64} (hExt : st.Extends st') (hm : BigRatBinRest st out a b qa qb m) :
    BigRatBinRest st' out a b qa qb m := by
  unfold BigRatBinRest at hm ⊢
  by_cases h1 : out = a
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : a = b
    · simp only [h2, ↓reduceIte] at hm ⊢; exact hm
    · simp only [h2, ↓reduceIte] at hm ⊢; exact BigRat.AtRat.mono hExt hm
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : out = b
    · simp only [h2, ↓reduceIte] at hm ⊢; exact BigRat.AtRat.mono hExt hm
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : a = b
      · simp only [h3, ↓reduceIte] at hm ⊢; exact BigRat.AtRat.mono hExt hm
      · simp only [h3, ↓reduceIte] at hm ⊢
        have hA : (BigRat.AtRat st' a qa ⋆ BigRat.AtRat st b qb) m :=
          sep_mono (P' := BigRat.AtRat st' a qa) (fun _ h => BigRat.AtRat.mono hExt h) hm
        have hB : (BigRat.AtRat st' b qb ⋆ BigRat.AtRat st' a qa) m :=
          sep_mono (P' := BigRat.AtRat st' b qb) (fun _ h => BigRat.AtRat.mono hExt h)
            (by framecalc using hA : (BigRat.AtRat st b qb ⋆ BigRat.AtRat st' a qa) m)
        framecalc using hB

theorem BigRatBinRest.mono_sep {st st' : PoolState} {out a b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hExt : st.Extends st')
    (hm : (BigRatBinRest st out a b qa qb ⋆ R) m) :
    (BigRatBinRest st' out a b qa qb ⋆ R) m :=
  sep_mono (P' := BigRatBinRest st' out a b qa qb) (fun _ h => BigRatBinRest.mono hExt h) hm

instance (out a b : BitVec 64) (qa qb : Rat) :
    MonoHeap (fun st : PoolState => BigRatBinRest st out a b qa qb) where
  mono hExt h := BigRatBinRest.mono hExt h

/-- Unified load + slot/rest decomposition for all 5 pointer-aliasing modes of `BigRatBinPre`. -/
theorem bigRatBinPre_load_and_split {st : PoolState} {out a b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRatBinPre st out a b qa qb ⋆ R) m) :
    ∃ an ad bn bd : BitVec 64,
      BigInt.Denotes st an (BigRat.ofRat qa).num ∧
      BigInt.Denotes st ad ((BigRat.ofRat qa).den : Int) ∧
      BigInt.Denotes st bn (BigRat.ofRat qb).num ∧
      BigInt.Denotes st bd ((BigRat.ofRat qb).den : Int) ∧
      loadVal m i64 a = some an ∧ loadVal m i64 (a + 8#64) = some ad ∧
      loadVal m i64 b = some bn ∧ loadVal m i64 (b + 8#64) = some bd ∧
      (BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R) m := by
  unfold BigRatBinPre at hm; unfold BigRatBinRest
  by_cases h1 : out = a
  · subst h1; simp only [↓reduceIte] at hm ⊢
    by_cases h2 : out = b
    · subst h2; simp only [↓reduceIte] at hm ⊢
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hdisj, ⟨hqEq, hm1⟩, hm2⟩
      subst hqEq
      have hmAt : (BigRat.AtRat st out qa ⋆ R) m := sep_iff.mpr ⟨m1, m2, hu, hdisj, hm1, hm2⟩
      obtain ⟨an, ad, hdan, hdad, hcells⟩ := bigRat_atRat_unpack hmAt
      refine ⟨an, ad, an, ad, hdan, hdad, hdan, hdad,
        loadVal_cell64 (by framecalc using hcells), loadVal_cell64 (by framecalc using hcells),
        loadVal_cell64 (by framecalc using hcells), loadVal_cell64 (by framecalc using hcells), ?_⟩
      have hslot := bigRat_atRat_to_slot_sep hmAt
      framecalc using hslot
    · simp only [h2, ↓reduceIte] at hm ⊢
      obtain ⟨an, ad, hdan, hdad, hca⟩ := bigRat_atRat_unpack
        (by framecalc using hm : (BigRat.AtRat st out qa ⋆ (BigRat.AtRat st b qb ⋆ R)) m)
      obtain ⟨bn, bd, hdbn, hdbd, hcab⟩ := bigRat_atRat_unpack
        (by framecalc using hca : (BigRat.AtRat st b qb ⋆ _) m)
      refine ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd,
        loadVal_cell64 (by framecalc using hcab), loadVal_cell64 (by framecalc using hcab),
        loadVal_cell64 (by framecalc using hcab), loadVal_cell64 (by framecalc using hcab), ?_⟩
      have hslot := bigRat_atRat_to_slot_sep
        (by framecalc using hm : (BigRat.AtRat st out qa ⋆ (BigRat.AtRat st b qb ⋆ R)) m)
      framecalc using hslot
  · simp only [h1, ↓reduceIte] at hm ⊢
    by_cases h2 : out = b
    · subst h2; simp only [↓reduceIte] at hm ⊢
      obtain ⟨bn, bd, hdbn, hdbd, hcb⟩ := bigRat_atRat_unpack
        (by framecalc using hm : (BigRat.AtRat st out qb ⋆ (BigRat.AtRat st a qa ⋆ R)) m)
      obtain ⟨an, ad, hdan, hdad, hcba⟩ := bigRat_atRat_unpack
        (by framecalc using hcb : (BigRat.AtRat st a qa ⋆ _) m)
      refine ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd,
        loadVal_cell64 (by framecalc using hcba), loadVal_cell64 (by framecalc using hcba),
        loadVal_cell64 (by framecalc using hcba), loadVal_cell64 (by framecalc using hcba), ?_⟩
      have hslot := bigRat_atRat_to_slot_sep
        (by framecalc using hm : (BigRat.AtRat st out qb ⋆ (BigRat.AtRat st a qa ⋆ R)) m)
      framecalc using hslot
    · simp only [h2, ↓reduceIte] at hm ⊢
      by_cases h3 : a = b
      · subst h3; simp only [↓reduceIte] at hm ⊢
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hdisj, ⟨hqEq, hm1⟩, hm2⟩
        subst hqEq
        have hm0 : ((BigRat.Slot out ⋆ BigRat.AtRat st a qa) ⋆ R) m :=
          sep_iff.mpr ⟨m1, m2, hu, hdisj, hm1, hm2⟩
        obtain ⟨an, ad, hdan, hdad, hca⟩ := bigRat_atRat_unpack
          (by framecalc using hm0 : (BigRat.AtRat st a qa ⋆ (BigRat.Slot out ⋆ R)) m)
        refine ⟨an, ad, an, ad, hdan, hdad, hdan, hdad,
          loadVal_cell64 (by framecalc using hca), loadVal_cell64 (by framecalc using hca),
          loadVal_cell64 (by framecalc using hca), loadVal_cell64 (by framecalc using hca), ?_⟩
        framecalc using hm0
      · simp only [h3, ↓reduceIte] at hm ⊢
        obtain ⟨an, ad, hdan, hdad, hca⟩ := bigRat_atRat_unpack
          (by framecalc using hm :
            (BigRat.AtRat st a qa ⋆ (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ R)) m)
        obtain ⟨bn, bd, hdbn, hdbd, hcab⟩ := bigRat_atRat_unpack
          (by framecalc using hca : (BigRat.AtRat st b qb ⋆ _) m)
        refine ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd,
          loadVal_cell64 (by framecalc using hcab), loadVal_cell64 (by framecalc using hcab),
          loadVal_cell64 (by framecalc using hcab), loadVal_cell64 (by framecalc using hcab), ?_⟩
        framecalc using hm

theorem bigRatBinPre_disjoint {st : PoolState} {out a b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R) m) :
    out ≠ a ∧ out ≠ b ∧ a ≠ b ∧ (BigRatBinPre st out a b qa qb ⋆ R) m := by
  have h1 := bigRat_slot_atRat_sep_ne
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ _) m)
  have h2 := bigRat_slot_atRat_sep_ne
    (by framecalc using hm : (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ _) m)
  have h3 := bigRat_atRat_sep_ne
    (by framecalc using hm : (BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ _) m)
  refine ⟨h1, h2, h3, ?_⟩
  unfold BigRatBinPre; simp only [h1, h2, h3, ↓reduceIte]; framecalc using hm

theorem bigRatBinPre_inplace_l {st : PoolState} {out b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R) m) :
    out ≠ b ∧ (BigRatBinPre st out out b qa qb ⋆ R) m := by
  have h1 := bigRat_atRat_sep_ne hm
  refine ⟨h1, ?_⟩
  unfold BigRatBinPre; simp only [h1, ↓reduceIte]; framecalc using hm

theorem bigRatBinPre_inplace_r {st : PoolState} {out a : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ R) m) :
    out ≠ a ∧ (BigRatBinPre st out a out qa qb ⋆ R) m := by
  have h1 := bigRat_atRat_sep_ne hm
  refine ⟨h1, ?_⟩
  unfold BigRatBinPre; simp only [h1, ↓reduceIte]; framecalc using hm

theorem bigRatBinPost_disjoint {st : PoolState} {out a b : BitVec 64} {qa qb qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a) (h2 : out ≠ b) (h3 : a ≠ b)
    (hm : (BigRatBinPost st out a b qa qb qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm; simp only [h1, h2, h3, ↓reduceIte] at hm
  framecalc using hm

theorem bigRatBinPost_inplace_l {st : PoolState} {out b : BitVec 64} {qa qb qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ b)
    (hm : (BigRatBinPost st out out b qa qb qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ BigRat.AtRat st b qb ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm; simp only [h1, ↓reduceIte] at hm
  framecalc using hm

theorem bigRatBinPost_inplace_r {st : PoolState} {out a : BitVec 64} {qa qb qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinPost st out a out qa qb qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm; simp only [h1, ↓reduceIte] at hm
  framecalc using hm

theorem bigRatBinFail_disjoint {st : PoolState} {out a b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a) (h2 : out ≠ b) (h3 : a ≠ b)
    (hm : (BigRatBinFail st out a b qa qb ⋆ R) m) :
    (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm; simp only [h1, h2, h3, ↓reduceIte] at hm
  framecalc using hm

theorem bigRatBinFail_inplace_l {st : PoolState} {out b : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ b)
    (hm : (BigRatBinFail st out out b qa qb ⋆ R) m) :
    (BigRat.Slot out ⋆ BigRat.AtRat st b qb ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm; simp only [h1, ↓reduceIte] at hm
  framecalc using hm

theorem bigRatBinFail_inplace_r {st : PoolState} {out a : BitVec 64} {qa qb : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinFail st out a out qa qb ⋆ R) m) :
    (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm; simp only [h1, ↓reduceIte] at hm
  framecalc using hm

/-! ## 3. Five Unbudgeted Aliasing-Safe `BigRat` OOM WP Proofs -/

theorem br_from_i64_oom_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec) :
    ∀ xs m Q X, brFromI64OomSpec xs m Q X → Func.wp Γ br_from_i64.body xs m Q X := by
  rintro ⟨pool, out, x, ⟨⟩⟩ m Q X ⟨st, R, hwf, hm, hQ⟩
  dsimp only [Func.wp, br_from_i64, br_from_i64_body]
  refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
  refine ⟨st, BigRat.Slot out ⋆ R, hwf, by framecalc using hm, ?_⟩
  dsimp only; intro h st1 m1 hwf1 hExt1 hRes hm1
  fbranch hOom hOk
  · wp_unfold
    exact (hQ 0#64 st1 m1 (Or.inl rfl) hwf1 hExt1).2 rfl (by framecalc using hm1)
  · have hdh : BigInt.Denotes st1 h x.toInt := hRes.resolve_left hOk
    obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := h) (hd := 3#64)
      (by framecalc using hm1 : (BigRat.Slot out ⋆ (BiPool.At pool st1 ⋆ R)) m1)
    wp_unfold; refine ⟨hok1, hok2, ?_⟩
    have hbr := bigRat_atRat_pack (st := st1) (q := (x.toInt : Rat)) hdh
      (BigInt.Denotes.one st1) hm2
    exact (hQ 1#64 st1 _ (Or.inr rfl) hwf1 hExt1).1 rfl (by framecalc using hbr)

private def brAddSubOomBody (opName : String) (xs : Tup Val [i64, i64, i64, i64]) :
    Expr Val Cont [i64] :=
  Expr.load i64 (Arg.var xs.snd.snd.fst) fun ld =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.snd.fst, Arg.imm 8, ())) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld_1 =>
  Expr.load i64 (Arg.var xs.snd.snd.snd.fst) fun ld_2 =>
  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.snd.snd.fst, Arg.imm 8, ())) fun p =>
  Expr.load i64 (Arg.var p.fst) fun ld_3 =>
  Expr.group (sig := [[]]) (fun _Js => Blocks.cons (fun _ =>
    Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
      (Arg.var xs.fst, Arg.var ld, Arg.var ld_3, ()) fun p =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
      (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
    Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
        (Arg.var xs.fst, Arg.var ld_2, Arg.var ld_1, ()) fun p_2 =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p_2.fst, Arg.imm 0, ())) fun p_3 =>
      Expr.jnz (Arg.var p_3.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.call (as := [i64, i64, i64]) (bs := [i64]) opName
          (Arg.var xs.fst, Arg.var p.fst, Arg.var p_2.fst, ()) fun p =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
          (Arg.var p.fst, Arg.imm 0, ())) fun p_4 =>
        Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 0, ()))
          (Expr.call (as := [i64, i64, i64]) (bs := [i64]) "bi_mul"
            (Arg.var xs.fst, Arg.var ld_1, Arg.var ld_3, ()) fun p_5 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_5.fst, Arg.imm 0, ())) fun p_6 =>
          Expr.jnz (Arg.var p_6.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_normalize"
              (Arg.var xs.fst, Arg.var xs.snd.fst, Arg.var p.fst, Arg.var p_5.fst, ()) fun p =>
            (Expr.ret (Arg.var p.fst, ())))))))
    Blocks.nil)
  fun Js =>
  Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_1, Arg.imm 3, ())) fun p =>
  Expr.jnz (Arg.var p.fst)
    (Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl) (Arg.var ld_3, Arg.imm 3, ())) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.call (as := [i64, i64, i64]) (bs := [i64]) opName
        (Arg.var xs.fst, Arg.var ld, Arg.var ld_2, ()) fun p =>
      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
        (Arg.var p.fst, Arg.imm 0, ())) fun p_1 =>
      Expr.jnz (Arg.var p_1.fst) (Expr.ret (Arg.imm 0, ()))
        (Expr.store (t := i64) (Arg.var p.fst) (Arg.var xs.snd.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.snd.fst, Arg.imm 8, ())) fun p =>
          Expr.store (t := i64) (Arg.imm 3) (Arg.var p.fst) (Expr.ret (Arg.imm 1, ())))))
      (Expr.jump Js.fst ()))
    (Expr.jump Js.fst ())

private theorem br_addsub_oom_alias_wp (Γ : Env) (opName : String)
    (opInt : Int → Int → Int) (opRat : Rat → Rat → Rat)
    (hOpOom : Γ.Has (as := [i64, i64, i64]) (bs := [i64]) opName
      (fun (xs : Tup Val [i64, i64, i64]) m (Q : Post [i64]) _ =>
      let (pool, a, b, ()) := xs
      ∃ (st : PoolState) (za zb : Int) (R : Mem 64 → Prop),
        st.Wf ∧ BigInt.Denotes st a za ∧ BigInt.Denotes st b zb ∧
        (BiPool.At pool st ⋆ R) m ∧
        ∀ (res : Val i64) st' m',
          st'.Wf → st.Extends st' →
          (res = 0#64 ∨ BigInt.Denotes st' res (opInt za zb)) →
          (BiPool.At pool st' ⋆ R) m' → Q (res, ()) m'))
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec)
    (hNormEq : ∀ (qa qb : Rat)
      (h : ((BigRat.ofRat qa).den : Int) * ((BigRat.ofRat qb).den : Int) ≠ 0),
      BigRat.mkNorm
        (opInt ((BigRat.ofRat qa).num * ((BigRat.ofRat qb).den : Int))
               ((BigRat.ofRat qb).num * ((BigRat.ofRat qa).den : Int)))
        (((BigRat.ofRat qa).den : Int) * ((BigRat.ofRat qb).den : Int)) h =
      BigRat.ofRat (opRat qa qb))
    (hDen1 : ∀ {qa qb : Rat}, (BigRat.ofRat qa).den = 1 → (BigRat.ofRat qb).den = 1 →
      BigRat.ofRat (opRat qa qb) =
        BigRat.ofInt (opInt (BigRat.ofRat qa).num (BigRat.ofRat qb).num)) :
    ∀ (xs : Tup Val [i64, i64, i64, i64]) (m : Mem 64) (Q : Post [i64]) (X : XPost),
      (let (pool, out, a, b, ()) := xs
      ∃ (st : PoolState) (qa qb : Rat) (R : Mem 64 → Prop),
        st.Wf ∧ (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R) m ∧
        ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
          (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
          (rc = 1#64 →
            (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (opRat qa qb) ⋆ R) m' →
              Q (1#64, ()) m') ∧
          (rc = 0#64 →
            (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R) m' → Q (0#64, ()) m')) →
      wp Γ Q X (brAddSubOomBody opName xs) m := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2, hmSplit⟩ :=
    bigRatBinPre_load_and_split
      (by framecalc using hm : (BigRatBinPre st out a b qa qb ⋆ (BiPool.At pool st ⋆ R)) m)
  have hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro st' m' hwf' hExt' hm'
    have hR := BigRatBinRest.mono_sep hExt'
      (by framecalc using hm' :
        (BigRatBinRest st out a b qa qb ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R)) m')
    exact (hQ 0#64 st' m' (Or.inl rfl) hwf' hExt').2 rfl
      (by unfold BigRatBinFail; framecalc using hR)
  dsimp only [brAddSubOomBody]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_⟩
  · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
    let R0 := BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, (rqb.den : Int), R0, hwf, hdan, hdbd,
      by dsimp only [R0]; framecalc using hmSplit, ?_⟩
    dsimp only; intro n1 st1 m1 hwf1 hExt1 hn1Res hm1
    fbranch hn1Oom hn1Ok
    · exact hFail st1 m1 hwf1 hExt1 (by dsimp only [R0] at hm1; framecalc using hm1)
    have hdn1 := hn1Res.resolve_left hn1Ok
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, rqb.num, (rqa.den : Int), R0, hwf1,
      BigInt.Denotes.mono hExt1 hdbn, BigInt.Denotes.mono hExt1 hdad, hm1, ?_⟩
    dsimp only; intro n2 st2 m2 hwf2 hExt12 hn2Res hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    fbranch hn2Oom hn2Ok
    · exact hFail st2 m2 hwf2 hExt02 (by dsimp only [R0] at hm2; framecalc using hm2)
    have hdn2 := hn2Res.resolve_left hn2Ok
    refine wp_call_spec hOpOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, rqa.num * (rqb.den : Int), rqb.num * (rqa.den : Int), R0, hwf2,
      BigInt.Denotes.mono hExt12 hdn1, hdn2, hm2, ?_⟩
    intro rn st3 m3 hwf3 hExt23 hrnRes hm3
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    fbranch hrnOom hrnOk
    · exact hFail st3 m3 hwf3 hExt03 (by dsimp only [R0] at hm3; framecalc using hm3)
    have hdrn := hrnRes.resolve_left hrnOk
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st3, (rqa.den : Int), (rqb.den : Int), R0, hwf3,
      BigInt.Denotes.mono hExt03 hdad, BigInt.Denotes.mono hExt03 hdbd, hm3, ?_⟩
    dsimp only; intro rd st4 m4 hwf4 hExt34 hrdRes hm4
    have hExt04 := PoolState.Extends.trans hExt03 hExt34
    fbranch hrdOom hrdOk
    · exact hFail st4 m4 hwf4 hExt04 (by dsimp only [R0] at hm4; framecalc using hm4)
    have hdrd := hrdRes.resolve_left hrdOk
    refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st4, opInt (rqa.num * (rqb.den : Int)) (rqb.num * (rqa.den : Int)),
      (rqa.den : Int) * (rqb.den : Int), BigRatBinRest st out a b qa qb ⋆ R, hwf4,
      BigInt.Denotes.mono hExt34 hdrn, hdrd, by dsimp only [R0] at hm4; framecalc using hm4, ?_⟩
    dsimp only; intro rc st5 m5 hrc hwf5 hExt45
    have hExt05 := PoolState.Extends.trans hExt04 hExt45
    constructor
    · intro hrc1 hdenNe hm5; subst hrc1
      rw [hNormEq qa qb hdenNe] at hm5
      change (BiPool.At pool st5 ⋆ BigRat.AtRat st5 out (opRat qa qb) ⋆
        (BigRatBinRest st out a b qa qb ⋆ R)) m5 at hm5
      have hR := BigRatBinRest.mono_sep hExt05
        (by framecalc using hm5 :
          (BigRatBinRest st out a b qa qb ⋆
            (BiPool.At pool st5 ⋆ BigRat.AtRat st5 out (opRat qa qb) ⋆ R)) m5)
      wp_unfold
      exact (hQ 1#64 st5 m5 (Or.inr rfl) hwf5 hExt05).1 rfl
        (by unfold BigRatBinPost; framecalc using hR)
    · intro hrc0 hm5; subst hrc0
      wp_unfold
      exact hFail st5 m5 hwf5 hExt05 (by framecalc using hm5)
  · intro J hJ; wp_unfold
    refine ⟨fun had1 => ⟨fun hbd1 => ?_, fun _ => hJ () m rfl⟩, fun _ => hJ () m rfl⟩
    have hqa1 : rqa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp had1)
    have hqb1 : rqb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hbd1)
    refine wp_call_spec hOpOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, rqb.num, BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R,
      hwf, hdan, hdbn, by framecalc using hmSplit, ?_⟩
    intro res st1 m1 hwf1 hExt1 hres hm1
    fbranch hresOom hresOk
    · exact hFail st1 m1 hwf1 hExt1 (by framecalc using hm1)
    have hdres := hres.resolve_left hresOk
    obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := res) (hd := 3#64)
      (by framecalc using hm1 :
        (BigRat.Slot out ⋆ (BiPool.At pool st1 ⋆ BigRatBinRest st out a b qa qb ⋆ R)) m1)
    wp_unfold; refine ⟨hok1, hok2, ?_⟩
    have hdnEq : BigInt.Denotes st1 res (BigRat.ofRat (opRat qa qb)).num := by
      rw [hDen1 hqa1 hqb1]; exact hdres
    have hddEq : BigInt.Denotes st1 3#64 ((BigRat.ofRat (opRat qa qb)).den : Int) := by
      rw [hDen1 hqa1 hqb1]; exact BigInt.Denotes.one st1
    let m2 := storeMem (storeMem m1 i64 out res) i64 (out + 8#64) 3#64
    have hbr : (BigRat.AtRat st1 out (opRat qa qb) ⋆
        (BiPool.At pool st1 ⋆ BigRatBinRest st out a b qa qb ⋆ R)) m2 :=
      bigRat_atRat_pack (st := st1) (q := opRat qa qb) hdnEq hddEq hm2
    have hR := BigRatBinRest.mono_sep hExt1
      (by framecalc using hbr :
        (BigRatBinRest st out a b qa qb ⋆
          (BiPool.At pool st1 ⋆ BigRat.AtRat st1 out (opRat qa qb) ⋆ R)) m2)
    exact (hQ 1#64 st1 m2 (Or.inr rfl) hwf1 hExt1).1 rfl
      (by unfold BigRatBinPost; framecalc using hR)

theorem br_add_oom_alias_wp (Γ : Env)
    (hAddOom : Γ.Has "bi_add" biAddOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, brAddOomAliasSpec xs m Q X → Func.wp Γ br_add.body xs m Q X :=
  fun xs m Q X h => by
    unfold brAddOomAliasSpec at h
    dsimp only [Func.wp, br_add, br_add_body]
    exact br_addsub_oom_alias_wp Γ "bi_add" HAdd.hAdd HAdd.hAdd
      (fun _ _ _ _ h1 => hAddOom _ _ _ _ h1) hMulOom hNormOom
      (fun qa qb _ => by
        rw [bigRat_ofRat_add]; unfold BigRat.add; simp only [Int.natCast_mul])
      (fun h1 h2 => by
        rw [bigRat_ofRat_add]; exact BigRat.add_of_den_one h1 h2) xs m Q X h

theorem br_sub_oom_alias_wp (Γ : Env)
    (hSubOom : Γ.Has "bi_sub" biSubOomSpec)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, brSubOomAliasSpec xs m Q X → Func.wp Γ br_sub.body xs m Q X :=
  fun xs m Q X h => by
    unfold brSubOomAliasSpec at h
    dsimp only [Func.wp, br_sub, br_sub_body]
    exact br_addsub_oom_alias_wp Γ "bi_sub" HSub.hSub HSub.hSub
      (fun _ _ _ _ h1 => hSubOom _ _ _ _ h1) hMulOom hNormOom
      (fun qa qb _ => by
        rw [bigRat_ofRat_sub]; unfold BigRat.sub; simp only [Int.natCast_mul])
      (fun h1 h2 => by
        rw [bigRat_ofRat_sub]; exact BigRat.sub_of_den_one h1 h2) xs m Q X h

theorem br_mul_oom_alias_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, brMulOomAliasSpec xs m Q X → Func.wp Γ br_mul.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2, hmSplit⟩ :=
    bigRatBinPre_load_and_split
      (by framecalc using hm : (BigRatBinPre st out a b qa qb ⋆ (BiPool.At pool st ⋆ R)) m)
  have hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro st' m' hwf' hExt' hm'
    have hR := BigRatBinRest.mono_sep hExt'
      (by framecalc using hm' :
        (BigRatBinRest st out a b qa qb ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R)) m')
    exact (hQ 0#64 st' m' (Or.inl rfl) hwf' hExt').2 rfl
      (by unfold BigRatBinFail; framecalc using hR)
  dsimp only [Func.wp, br_mul, br_mul_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, ?_⟩
  refine wp_join_group (ts := []) (fun _ m' => m' = m ∧ (rqa.num = 0 ∨ rqb.num = 0)) ?_ ?_
  · rintro _ _ m0 ⟨rfl, hzero⟩; dsimp only [Blocks.get_here]; wp_unfold
    obtain ⟨hok1, hok2, hm1⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
      (by framecalc using hmSplit :
        (BigRat.Slot out ⋆ (BiPool.At pool st ⋆ BigRatBinRest st out a b qa qb ⋆ R)) m0)
    refine ⟨hok1, hok2, ?_⟩
    have hmul0 : BigRat.ofRat (qa * qb) = BigRat.zero := by
      rw [bigRat_ofRat_mul]
      rcases hzero with h0 | h0
      · exact BigRat.mul_zero_left h0
      · exact BigRat.mul_zero_right h0
    have hbr := bigRat_atRat_pack (st := st) (q := qa * qb)
      (by rw [hmul0]; exact BigInt.Denotes.zero st)
      (by rw [hmul0]; exact BigInt.Denotes.one st) hm1
    exact (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (by unfold BigRatBinPost; framecalc using hbr)
  · intro J0 hJ0; wp_unfold
    refine ⟨fun han0 => hJ0 () m ⟨rfl, Or.inl ((BigInt.Denotes.eq_one_iff hdan).mp han0)⟩,
      fun _ => ⟨fun hbn0 => hJ0 () m ⟨rfl, Or.inr ((BigInt.Denotes.eq_one_iff hdbn).mp hbn0)⟩,
        fun _ => ?_⟩⟩
    refine wp_join_group (ts := []) (fun _ m' => m' = m) ?_ ?_
    · rintro _ _ _ rfl; dsimp only [Blocks.get_here]
      let R0 := BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, rqa.num, rqb.num, R0, hwf, hdan, hdbn,
        by dsimp only [R0]; framecalc using hmSplit, ?_⟩
      dsimp only; intro rn st1 m1 hwf1 hExt1 hrnRes hm1
      fbranch hrnOom hrnOk
      · exact hFail st1 m1 hwf1 hExt1 (by dsimp only [R0] at hm1; framecalc using hm1)
      have hdrn := hrnRes.resolve_left hrnOk
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st1, (rqa.den : Int), (rqb.den : Int), R0, hwf1,
        BigInt.Denotes.mono hExt1 hdad, BigInt.Denotes.mono hExt1 hdbd, hm1, ?_⟩
      dsimp only; intro rd st2 m2 hwf2 hExt12 hrdRes hm2
      have hExt02 := PoolState.Extends.trans hExt1 hExt12
      fbranch hrdOom hrdOk
      · exact hFail st2 m2 hwf2 hExt02 (by dsimp only [R0] at hm2; framecalc using hm2)
      have hdrd := hrdRes.resolve_left hrdOk
      refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st2, rqa.num * rqb.num, (rqa.den : Int) * (rqb.den : Int),
        BigRatBinRest st out a b qa qb ⋆ R, hwf2,
        BigInt.Denotes.mono hExt12 hdrn, hdrd, by dsimp only [R0] at hm2; framecalc using hm2, ?_⟩
      dsimp only; intro rc st3 m3 hrc hwf3 hExt23
      have hExt03 := PoolState.Extends.trans hExt02 hExt23
      constructor
      · intro hrc1 hdenNe hm3; subst hrc1
        have hmk : BigRat.mkNorm (rqa.num * rqb.num) ((rqa.den : Int) * (rqb.den : Int)) hdenNe =
            BigRat.ofRat (qa * qb) := by
          rw [bigRat_ofRat_mul]; unfold BigRat.mul
          dsimp only [rqa, rqb]; simp only [Int.natCast_mul]
        rw [hmk] at hm3
        change (BiPool.At pool st3 ⋆ BigRat.AtRat st3 out (qa * qb) ⋆
          (BigRatBinRest st out a b qa qb ⋆ R)) m3 at hm3
        have hR := BigRatBinRest.mono_sep hExt03
          (by framecalc using hm3 :
            (BigRatBinRest st out a b qa qb ⋆
              (BiPool.At pool st3 ⋆ BigRat.AtRat st3 out (qa * qb) ⋆ R)) m3)
        wp_unfold
        exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl
          (by unfold BigRatBinPost; framecalc using hR)
      · intro hrc0 hm3; subst hrc0
        wp_unfold
        exact hFail st3 m3 hwf3 hExt03 (by framecalc using hm3)
    · intro J1 hJ1; wp_unfold
      refine ⟨fun had1 => ⟨fun hbd1 => ?_, fun _ => hJ1 () m rfl⟩, fun _ => hJ1 () m rfl⟩
      have hqa1 : rqa.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdad).mp had1)
      have hqb1 : rqb.den = 1 := Int.ofNat.inj ((BigInt.Denotes.eq_three_iff hdbd).mp hbd1)
      refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
      refine ⟨st, rqa.num, rqb.num, BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R,
        hwf, hdan, hdbn, by framecalc using hmSplit, ?_⟩
      dsimp only; intro res st1 m1 hwf1 hExt1 hres hm1
      fbranch hresOom hresOk
      · exact hFail st1 m1 hwf1 hExt1 (by framecalc using hm1)
      have hdres := hres.resolve_left hresOk
      obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := res) (hd := 3#64)
        (by framecalc using hm1 :
          (BigRat.Slot out ⋆ (BiPool.At pool st1 ⋆ BigRatBinRest st out a b qa qb ⋆ R)) m1)
      wp_unfold; refine ⟨hok1, hok2, ?_⟩
      have hmul1 : BigRat.ofRat (qa * qb) = BigRat.ofInt (rqa.num * rqb.num) := by
        rw [bigRat_ofRat_mul]; exact BigRat.mul_of_den_one hqa1 hqb1
      let m2 := storeMem (storeMem m1 i64 out res) i64 (out + 8#64) 3#64
      have hbr : (BigRat.AtRat st1 out (qa * qb) ⋆
          (BiPool.At pool st1 ⋆ BigRatBinRest st out a b qa qb ⋆ R)) m2 :=
        bigRat_atRat_pack (st := st1) (q := qa * qb)
          (by rw [hmul1]; exact hdres) (by rw [hmul1]; exact BigInt.Denotes.one st1) hm2
      have hR := BigRatBinRest.mono_sep hExt1
        (by framecalc using hbr :
          (BigRatBinRest st out a b qa qb ⋆
            (BiPool.At pool st1 ⋆ BigRat.AtRat st1 out (qa * qb) ⋆ R)) m2)
      exact (hQ 1#64 st1 m2 (Or.inr rfl) hwf1 hExt1).1 rfl
        (by unfold BigRatBinPost; framecalc using hR)

theorem br_div_oom_alias_wp (Γ : Env)
    (hMulOom : Γ.Has "bi_mul" biMulOomSpec)
    (hNormOom : Γ.Has "br_normalize" brNormalizeOomSpec) :
    ∀ xs m Q X, brDivOomAliasSpec xs m Q X → Func.wp Γ br_div.body xs m Q X := by
  rintro ⟨pool, out, a, b, ⟨⟩⟩ m Q X ⟨st, qa, qb, R, hwf, hm, hQ⟩
  let rqa := BigRat.ofRat qa; let rqb := BigRat.ofRat qb
  obtain ⟨an, ad, bn, bd, hdan, hdad, hdbn, hdbd, la1, la2, lb1, lb2, hmSplit⟩ :=
    bigRatBinPre_load_and_split
      (by framecalc using hm : (BigRatBinPre st out a b qa qb ⋆ (BiPool.At pool st ⋆ R)) m)
  have hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R) m' →
      Q (0#64, ()) m' := by
    intro st' m' hwf' hExt' hm'
    have hR := BigRatBinRest.mono_sep hExt'
      (by framecalc using hm' :
        (BigRatBinRest st out a b qa qb ⋆ (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R)) m')
    exact (hQ 0#64 st' m' (Or.inl rfl) hwf' hExt').2 rfl
      (by unfold BigRatBinFail; framecalc using hR)
  dsimp only [Func.wp, br_div, br_div_body]; wp_unfold
  refine ⟨an, la1, ad, la2, bn, lb1, bd, lb2, ?_⟩
  fbranch hbn0 hbnNe0
  · exact hFail st m hwf (PoolState.Extends.refl st) (by framecalc using hmSplit)
  have hqbNumNe0 : rqb.num ≠ 0 := fun h => hbnNe0 ((BigInt.Denotes.eq_one_iff hdbn).mpr h)
  have hqbNe0 : qb ≠ 0 := fun h => hqbNumNe0 ((bigRat_ofRat_num_eq_zero_iff qb).mpr h)
  fbranch han0 hanNe0
  · have hqa0 : qa = 0 := (bigRat_ofRat_num_eq_zero_iff qa).mp
      ((BigInt.Denotes.eq_one_iff hdan).mp han0)
    obtain ⟨hok1, hok2, hm1⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
      (by framecalc using hmSplit :
        (BigRat.Slot out ⋆ (BiPool.At pool st ⋆ BigRatBinRest st out a b qa qb ⋆ R)) m)
    refine ⟨hok1, hok2, ?_⟩
    have hdiv0 : BigRat.ofRat (qa / qb) = BigRat.zero := by
      have hz : qa / qb = 0 := by rw [hqa0, Rat.div_def, Rat.zero_mul]
      rw [hz]; rfl
    have hbr := bigRat_atRat_pack (st := st) (q := qa / qb)
      (by rw [hdiv0]; exact BigInt.Denotes.zero st)
      (by rw [hdiv0]; exact BigInt.Denotes.one st) hm1
    exact (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl hqbNe0
      (by unfold BigRatBinPost; framecalc using hbr)
  · let R0 := BigRat.Slot out ⋆ BigRatBinRest st out a b qa qb ⋆ R
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st, rqa.num, (rqb.den : Int), R0, hwf, hdan, hdbd,
      by dsimp only [R0]; framecalc using hmSplit, ?_⟩
    dsimp only; intro rn st1 m1 hwf1 hExt1 hrnRes hm1
    fbranch hrnOom hrnOk
    · exact hFail st1 m1 hwf1 hExt1 (by dsimp only [R0] at hm1; framecalc using hm1)
    have hdrn := hrnRes.resolve_left hrnOk
    refine wp_call_spec hMulOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st1, (rqa.den : Int), rqb.num, R0, hwf1,
      BigInt.Denotes.mono hExt1 hdad, BigInt.Denotes.mono hExt1 hdbn, hm1, ?_⟩
    dsimp only; intro rd st2 m2 hwf2 hExt12 hrdRes hm2
    have hExt02 := PoolState.Extends.trans hExt1 hExt12
    fbranch hrdOom hrdOk
    · exact hFail st2 m2 hwf2 hExt02 (by dsimp only [R0] at hm2; framecalc using hm2)
    have hdrd := hrdRes.resolve_left hrdOk
    refine wp_call_spec hNormOom ?_; dsimp only [vals, Arg.val]
    refine ⟨st2, rqa.num * (rqb.den : Int), (rqa.den : Int) * rqb.num,
      BigRatBinRest st out a b qa qb ⋆ R, hwf2,
      BigInt.Denotes.mono hExt12 hdrn, hdrd, by dsimp only [R0] at hm2; framecalc using hm2, ?_⟩
    dsimp only; intro rc st3 m3 hrc hwf3 hExt23
    have hExt03 := PoolState.Extends.trans hExt02 hExt23
    constructor
    · intro hrc1 hdenNe hm3; subst hrc1
      have hmk : BigRat.mkNorm (rqa.num * (rqb.den : Int)) ((rqa.den : Int) * rqb.num) hdenNe =
          BigRat.ofRat (qa / qb) := by
        rw [bigRat_ofRat_div qa qb hqbNumNe0]; rfl
      rw [hmk] at hm3
      change (BiPool.At pool st3 ⋆ BigRat.AtRat st3 out (qa / qb) ⋆
        (BigRatBinRest st out a b qa qb ⋆ R)) m3 at hm3
      have hR := BigRatBinRest.mono_sep hExt03
        (by framecalc using hm3 :
          (BigRatBinRest st out a b qa qb ⋆
            (BiPool.At pool st3 ⋆ BigRat.AtRat st3 out (qa / qb) ⋆ R)) m3)
      wp_unfold
      exact (hQ 1#64 st3 m3 (Or.inr rfl) hwf3 hExt03).1 rfl hqbNe0
        (by unfold BigRatBinPost; framecalc using hR)
    · intro hrc0 hm3; subst hrc0
      wp_unfold
      exact hFail st3 m3 hwf3 hExt03 (by framecalc using hm3)

/-! ## 4. Closed `44`-Row `fmpqMatBigNumOomSegCert` -/

theorem fmpqMatBigNumOomSegCert : SegCert [] bigNumMod.fns fmpqMatBigNumOomSpecs := by
  intro Γ hDeps hOwn
  have hBase : Γ.Sat bigNumOomSpecs := sat_bigNumOomSpecs_of_fmpqMat hOwn
  have hBaseImpl : TableImpl Γ bigNumMod.fns bigNumOomSpecs :=
    bigNumOomSegCert Γ hDeps hBase
  have hFromOom := has_bi_from_i64_oom hBase
  have hAddOom := has_bi_add_oom hBase
  have hSubOom := has_bi_sub_oom hBase
  have hMulOom := has_bi_mul_oom hBase
  have hNormOom := has_br_normalize_oom hBase
  simp only [TableImpl, bigNumMod, biLimbPrims, biLimbOps_fns, biCore_fns, brCore_fns,
    fmpqMatBigNumOomSpecs, bigNumOomSpecs, limbPrimSpecs, biCoreOomSpecs, fmpqMatBrCoreOomSpecs,
    brCoreOomSpecs, List.cons_append, List.nil_append] at hBaseImpl ⊢
  rcases hBaseImpl with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31, h32, h33, h34, h35, h36, h37, h38, h39, h40, h41, h42, h43, h44, _⟩
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14,
    h15, h16, h17, h18, h19, h20, h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
    h31,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h32.2 (br_from_i64_oom_wp Γ hFromOom)⟩,
    h33,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h34.2 (br_add_oom_alias_wp Γ hAddOom hMulOom hNormOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h35.2 (br_sub_oom_alias_wp Γ hSubOom hMulOom hNormOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h36.2 (br_mul_oom_alias_wp Γ hMulOom hNormOom)⟩,
    ⟨⟨rfl, rfl, rfl⟩, Spec.impl_or h37.2 (br_div_oom_alias_wp Γ hMulOom hNormOom)⟩,
    h38, h39, h40, h41, h42, h43, h44, trivial⟩

/-! ## 5. Reusable `BigRatArrayAt` & `BigRatSlotsAt` Indexing, Splitting, & Arena Bridges -/

theorem bv64_ptr_add_mul16 (a i : BitVec 64) :
    a + i * 16#64 = a + BitVec.ofNat 64 (16 * i.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl, BitVec.toNat_ofNat,
    Nat.mul_comm]

theorem bv64_ptr_add16_mul (a : BitVec 64) (n : Nat) :
    a + 16#64 + BitVec.ofNat 64 (16 * n) = a + BitVec.ofNat 64 (16 * (n + 1)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

theorem bigRatSlotsAt_add (p : BitVec 64) (n1 n2 : Nat) :
    BigRatSlotsAt p (n1 + n2) =
      (BigRatSlotsAt p n1 ⋆ BigRatSlotsAt (p + BitVec.ofNat 64 (16 * n1)) n2) := by
  induction n1 generalizing p with
  | zero =>
    simp only [Nat.zero_add, BigRatSlotsAt, Nat.mul_zero, BitVec.add_zero, emp_sep]
  | succ k ih =>
    rw [Nat.succ_add, BigRatSlotsAt, BigRatSlotsAt, ih (p + 16#64), bv64_ptr_add16_mul, sep_assoc]

theorem bigRatArrayAt_append (st : PoolState) (p : BitVec 64) (xs ys : List Rat) :
    BigRatArrayAt st p (xs ++ ys) =
      (BigRatArrayAt st p xs ⋆ BigRatArrayAt st (p + BitVec.ofNat 64 (16 * xs.length)) ys) := by
  induction xs generalizing p with
  | nil =>
    simp only [List.nil_append, BigRatArrayAt, List.length_nil, Nat.mul_zero, BitVec.add_zero,
      emp_sep]
  | cons x xs ih =>
    simp only [List.cons_append, BigRatArrayAt, List.length_cons]
    rw [ih (p + 16#64), bv64_ptr_add16_mul, sep_assoc]

theorem bigRatArrayAt_to_slotsAt {st : PoolState} {p : BitVec 64} :
    ∀ {xs : List Rat} {m : Mem 64}, BigRatArrayAt st p xs m → BigRatSlotsAt p xs.length m
  | [], _, hm => hm
  | _ :: _, _, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, bigRat_atRat_to_slot h1, bigRatArrayAt_to_slotsAt h2⟩

theorem bigRatArrayAt_to_slotsAt_sep {st : PoolState} {p : BitVec 64} {xs : List Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    (BigRatSlotsAt p xs.length ⋆ R) m :=
  sep_mono (fun _ h => bigRatArrayAt_to_slotsAt h) hm

/-- Focus on index `i < xs.length` inside `BigRatArrayAt st p xs`, returning both the focused
`BigRat.AtRat` and the exact reassembly closure for updating `xs.set i q'`. -/
theorem bigRatArrayAt_focus {st : PoolState} {p : BitVec 64} {xs : List Rat} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m := by
  have hsp : xs = xs.take i ++ [xs[i]'hi] ++ xs.drop (i + 1) := by
    rw [List.append_assoc, show [xs[i]'hi] ++ xs.drop (i + 1) = xs.drop i from
      (List.drop_eq_getElem_cons hi).symm, List.take_append_drop]
  have htLen : (xs.take i).length = i := List.length_take_of_le (by omega)
  have h1 : BigRatArrayAt st p xs =
      (BigRatArrayAt st p (xs.take i) ⋆
       BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆
       BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1))) := by
    conv => lhs; rw [hsp]
    rw [bigRatArrayAt_append, bigRatArrayAt_append, List.length_append, htLen,
      List.length_singleton]
    simp only [BigRatArrayAt, sep_emp, sep_assoc]
  rw [h1] at hm; framecalc using hm

theorem bigRatArrayAt_unfocus {st : PoolState} {p : BitVec 64} {xs : List Rat} {i : Nat}
    {q' : Rat} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) q' ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m) :
    (BigRatArrayAt st p (xs.set i q') ⋆ R) m := by
  have hsp : xs.set i q' = xs.take i ++ [q'] ++ xs.drop (i + 1) := by
    apply List.ext_getElem
    · simp only [List.length_set, List.length_append, List.length_take, List.length_singleton,
        List.length_drop]; omega
    · intro k hk1 hk2
      rw [List.length_set] at hk1
      by_cases hlt : k < i
      · rw [List.getElem_set_ne (by omega), List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega), List.getElem_take]
      · by_cases heq : k = i
        · subst heq
          rw [List.getElem_set_self, List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)]
          have hlen : (xs.take k).length = k := List.length_take_of_le (by omega)
          simp [hlen]
        · rw [List.getElem_set_ne (by omega), List.getElem_append_right (by simp; omega)]
          have hlen : (xs.take i ++ [q']).length = i + 1 := by simp; omega
          simp only [hlen, List.getElem_drop]; congr 1; omega
  have htLen : (xs.take i).length = i := List.length_take_of_le (by omega)
  have h1 : BigRatArrayAt st p (xs.set i q') =
      (BigRatArrayAt st p (xs.take i) ⋆
       BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) q' ⋆
       BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1))) := by
    conv => lhs; rw [hsp]
    rw [bigRatArrayAt_append, bigRatArrayAt_append, List.length_append, htLen,
      List.length_singleton]
    simp only [BigRatArrayAt, sep_emp, sep_assoc]
  rw [h1]; framecalc using hm

/-- Focus on TWO distinct indices `i < j < xs.length` inside `BigRatArrayAt st p xs` simultaneously
(used by Gaussian elimination row swaps and row eliminations in `fmpq_mat_det`). -/
theorem bigRatArrayAt_focus2 {st : PoolState} {p : BitVec 64} {xs : List Rat} {i j : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hij : i < j) (hj : j < xs.length)
    (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    let mid := (xs.drop (i + 1)).take (j - (i + 1))
    (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) (xs[i]'(by omega)) ⋆
     BigRat.AtRat st (p + BitVec.ofNat 64 (16 * j)) (xs[j]'hj) ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) mid ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (j + 1))) (xs.drop (j + 1)) ⋆ R)) m := by
  dsimp only
  have hm1 := bigRatArrayAt_focus (i := i) (by omega) hm
  have hrel : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
  have hm2 := bigRatArrayAt_focus (i := j - (i + 1)) hrel
    (by framecalc using hm1 :
      (BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ _) m)
  have hptrJ : p + BitVec.ofNat 64 (16 * (i + 1)) + BitVec.ofNat 64 (16 * (j - (i + 1))) =
      p + BitVec.ofNat 64 (16 * j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hptrJ1 : p + BitVec.ofNat 64 (16 * (i + 1)) + BitVec.ofNat 64 (16 * (j - (i + 1) + 1)) =
      p + BitVec.ofNat 64 (16 * (j + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hgetJ : (xs.drop (i + 1))[j - (i + 1)]'hrel = xs[j]'hj := by
    simp only [List.getElem_drop]; congr 1; omega
  have hdropJ : (xs.drop (i + 1)).drop (j - (i + 1) + 1) = xs.drop (j + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hptrJ, hptrJ1, hgetJ, hdropJ] at hm2
  framecalc using hm2

theorem bigRatArrayAt_unfocus2 {st : PoolState} {p : BitVec 64} {xs : List Rat} {i j : Nat}
    {qi qj : Rat} {R : Mem 64 → Prop} {m : Mem 64} (hij : i < j) (hj : j < xs.length)
    (hm : (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) qi ⋆
     BigRat.AtRat st (p + BitVec.ofNat 64 (16 * j)) qj ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1))) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (j + 1))) (xs.drop (j + 1)) ⋆ R)) m) :
    (BigRatArrayAt st p ((xs.set i qi).set j qj) ⋆ R) m := by
  have hrel : j - (i + 1) < (xs.drop (i + 1)).length := by simp; omega
  have hptrJ : p + BitVec.ofNat 64 (16 * j) =
      p + BitVec.ofNat 64 (16 * (i + 1)) + BitVec.ofNat 64 (16 * (j - (i + 1))) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hptrJ1 : p + BitVec.ofNat 64 (16 * (j + 1)) =
      p + BitVec.ofNat 64 (16 * (i + 1)) + BitVec.ofNat 64 (16 * (j - (i + 1) + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
  have hdropJ : xs.drop (j + 1) = (xs.drop (i + 1)).drop (j - (i + 1) + 1) := by
    rw [List.drop_drop]; congr 1; omega
  rw [hptrJ, hptrJ1, hdropJ] at hm
  have hm1 := bigRatArrayAt_unfocus (i := j - (i + 1)) (q' := qj) hrel
    (by framecalc using hm :
      (BigRat.AtRat st _ qj ⋆ (BigRatArrayAt st _ _ ⋆ BigRatArrayAt st _ _ ⋆ _)) m)
  have hdropSet : (xs.drop (i + 1)).set (j - (i + 1)) qj = (xs.set j qj).drop (i + 1) := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.length_set, List.length_drop] at hk1
    rw [List.getElem_drop]
    by_cases hkj : k = j - (i + 1)
    · subst hkj
      have hidx : i + 1 + (j - (i + 1)) = j := by omega
      simp [List.getElem_set_self, hidx]
    · rw [List.getElem_set_ne (by omega), List.getElem_drop,
        List.getElem_set_ne (by omega)]
  have htakeSet : xs.take i = (xs.set j qj).take i := by
    apply List.ext_getElem (by simp)
    intro k hk1 hk2
    simp only [List.length_take] at hk1
    simp only [List.getElem_take]
    rw [List.getElem_set_ne (by omega)]
  rw [hdropSet, htakeSet] at hm1
  have hm2 := bigRatArrayAt_unfocus (xs := xs.set j qj) (i := i) (q' := qi) (R := R) (m := m)
    (by simp; omega) (by framecalc using hm1)
  have hcomm : (xs.set j qj).set i qi = (xs.set i qi).set j qj :=
    List.set_comm qj qi (by omega : j ≠ i)
  rwa [hcomm] at hm2

/-- Focus on index `i < n` inside `BigRatSlotsAt p n`. -/
theorem bigRatSlotsAt_focus {p : BitVec 64} {n i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < n) (hm : (BigRatSlotsAt p n ⋆ R) m) :
    (BigRat.Slot (p + BitVec.ofNat 64 (16 * i)) ⋆
     (BigRatSlotsAt p i ⋆ BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (i + 1))) (n - (i + 1)) ⋆
       R)) m := by
  have h1 : n = i + (1 + (n - (i + 1))) := by omega
  rw [h1, bigRatSlotsAt_add, bigRatSlotsAt_add] at hm
  simp only [BigRatSlotsAt, sep_emp, Nat.mul_one] at hm
  have hptr : p + BitVec.ofNat 64 (16 * i) + BitVec.ofNat 64 16 =
      p + BitVec.ofNat 64 (16 * (i + 1)) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
  rw [hptr] at hm; framecalc using hm

/-- Convert `region p (16 * n)` into `BigRatSlotsAt p n`. -/
theorem region_to_bigRatSlotsAt {p : BitVec 64} :
    ∀ {n : Nat} {m : Mem 64}, 16 * n ≤ 2 ^ 64 → region p (16 * n) m → BigRatSlotsAt p n m
  | 0, m, _, hm => by simpa [BigRatSlotsAt, region_zero] using hm
  | n + 1, m, hfit, hm => by
    have hsum : 16 + 16 * n = 16 * (n + 1) := by omega
    rw [← hsum, region_split (by omega)] at hm
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    obtain ⟨ws, hlen, hws⟩ := region_to_array_bits (b := 8) p 2 (by decide) h1
    rcases ws with _ | ⟨w0, _ | ⟨w1, _ | _⟩⟩ <;> simp at hlen
    simp only [array, sep_emp] at hws
    have hslot : BigRat.Slot p m1 := ⟨w0, w1, hws⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, hslot, region_to_bigRatSlotsAt (by omega) h2⟩

theorem region_to_bigRatSlotsAt_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 16 * n ≤ 2 ^ 64) (hm : (region p (16 * n) ⋆ R) m) :
    (BigRatSlotsAt p n ⋆ R) m :=
  sep_mono (fun _ h => region_to_bigRatSlotsAt hfit h) hm

theorem bigRatSlot_to_region {p : BitVec 64} {m : Mem 64} (hm : BigRat.Slot p m) :
    region p 16 m := by
  rcases hm with ⟨w0, w1, hm1⟩
  rcases sep_iff.mp hm1 with ⟨m1, m2, hu, hd, h1, h2⟩
  rw [← region_merge_eq (a := p) (n1 := 8) (n2 := 8) rfl (by decide)]
  exact sep_iff.mpr ⟨m1, m2, hu, hd, cell64_to_region h1, cell64_to_region h2⟩

theorem bigRatSlotsAt_to_region {p : BitVec 64} :
    ∀ {n : Nat} {m : Mem 64}, 16 * n ≤ 2 ^ 64 → BigRatSlotsAt p n m → region p (16 * n) m
  | 0, m, _, hm => by simpa [BigRatSlotsAt, region_zero] using hm
  | n + 1, m, hfit, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    have hsum : 16 + 16 * n = 16 * (n + 1) := by omega
    rw [← region_merge_eq (a := p) hsum hfit]
    exact sep_iff.mpr ⟨m1, m2, hu, hd, bigRatSlot_to_region h1,
      bigRatSlotsAt_to_region (by omega) h2⟩

theorem bigRatSlotsAt_to_memDom_sep {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : 16 * n ≤ 2 ^ 64) (hm : (BigRatSlotsAt p n ⋆ R) m) :
    (MemDom (inRange p (16 * n)) ⋆ R) m :=
  sep_mono (fun _ h => region_to_memDom hfit (bigRatSlotsAt_to_region hfit h)) hm

theorem bigRatArrayAt_to_memDom_sep {st : PoolState} {p : BitVec 64} {xs : List Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : 16 * xs.length ≤ 2 ^ 64)
    (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    (MemDom (inRange p (16 * xs.length)) ⋆ R) m :=
  bigRatSlotsAt_to_memDom_sep hfit (bigRatArrayAt_to_slotsAt_sep hm)

theorem bigRatSlot_to_memDom_sep {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot p ⋆ R) m) : (MemDom (inRange p 16) ⋆ R) m :=
  sep_mono (fun _ h => region_to_memDom (by decide) (bigRatSlot_to_region h)) hm

theorem bigRatAtRat_to_memDom_sep {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    (MemDom (inRange p 16) ⋆ R) m :=
  bigRatSlot_to_memDom_sep (bigRat_atRat_to_slot_sep hm)

#assert_std3 fmpqMatBigNumOomSegCert

end

end LeanQbe.T.Examples.Flint.Proofs
