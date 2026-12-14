/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Ref.Poly
public import LeanQbe.T.Examples.Flint.Ref.Real
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Proofs.RealAlgebra
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath
import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
import LeanQbe.T.Examples.Flint.Proofs.RealGrind
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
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
# Shared FrameCalc V2.8 WP Helpers & `Q[x]`/`CReal` Lemmas for `ConstraintsSolve`
  (`BRep/Query/Proofs/ConstraintsSolveHelpers.lean`)

Zero-Mathlib, `[M4]`-clean (`set_option framecalc.check true`, `set_option framecalc.foldPk true`,
`<= std3`, `0` `sorry`, `100%` `#assert_std3`) shared foundation for both Part A
(`ConstraintsSolveGeomWp`) and Part B (`ConstraintsSolveSturmWp`):

1. **Pool-Monotonicity & Structural Slot-Scrubbing**:
   - `CsPoolMono` typeclass with instances for `BigRat.At`, `BigRat.AtRat`, `BigRatArrayAt`,
     `BigRatBinRest`, and separating conjunctions.
   - `CsScrubAt` typeclass + `csScrub{2,4,6,8,14}` and `bigRatSlotsAt_{2,4,6,8,14}` unfolding.
2. **Word-Level `BigRat.AtRat` Helpers**:
   - `bigRat_atRat_num_zero_iff`, `bigRat_ofRat_num_{lt,nonneg,pos}_iff`,
     `bigRat_atRat_copy`, `bigRat_atRat_overwrite_copy`,
     `bigRat_slot_write_{zero,one,two,neg_one}`.
3. **`BigRatArrayAt` Random-Access Read/Write/Slice Helpers**:
   - `bigRatArrayAt_mono`, `bigRatArrayAt_append_eq`, `bigRatArrayAt_snoc`,
     `bigRatArrayAt_split_at`, `bigRatArrayAt_focus_idx`, `bigRatArrayAt_unfocus_idx`,
     `bigRatArrayAt_focus2_idx`, `bigRatArrayAt_unfocus2_idx`, `bigRatArrayAt_load_words`,
     `bigRatSlotsAt_focus_idx`, `bigRatSlotsAt_advance`.
4. **`BigRat.AtRat` & `bi_is_neg` FrameCalc V2.8 WP Call Combinators** (`fmpqMatBigNumOomSpecs`):
   - Generalized `wp_call_nz_expr`, unified `BigRatBinPre` combinators
     `wp_br_{add,sub,mul,div}_bin`,
     and ergonomic aliasing-mode combinators (`disj`, `_l`, `_r`, `_dup`, `_self`) for
     `br_{add,sub,mul,div}` plus `wp_br_from_i64_atRat`, `wp_bi_is_neg_rat`,
     `wp_load_bi_is_neg_rat`.
5. **Pure `Q[x]` / `CReal` Polynomial & IVT Lemmas**:
   - `evalQPoly_horner_step`, `evalQPoly_drop_step`, `evalQPoly_set`,
     `qPolySubShiftPrefix` / `qPolySubShift`, `evalQPoly_sub_mul_shift`,
     `evalQPolyReal_sub_mul_shift`, `qPolySubShift_top_zero`, `evalQPoly_neg_list`,
     `evalQPolyReal_neg_list`, `evalQPolyReal_ivt_bisect`,
     `evalQPoly_bisect_step_opp`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.BRep.Query.Proofs

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.C0Grind
open LeanQbe.T.Std.BigNum
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Spec
open LeanQbe.T.Examples.Flint.Proofs
open scoped LeanQbe.T.FC LeanQbe.T.C0Grind

/-! ## 1. Pure `BigInt` / `BigRat` Handle, Sign, & Slot-Write Helpers -/

public section

theorem biDenotes_two (st : PoolState) : BigInt.Denotes st 5#64 2 :=
  Or.inl ⟨by unfold isInlineInt; omega, by decide⟩

theorem biDenotes_neg_one (st : PoolState) : BigInt.Denotes st biNegOne (-1) :=
  Or.inl ⟨by unfold isInlineInt; omega, by unfold biNegOne encodeInline; decide⟩

theorem biDenotes_eq_biZero_iff {st : PoolState} {h : BitVec 64} {z : Int}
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

theorem biDenotes_eq_biOne_iff {st : PoolState} {h : BitVec 64} {z : Int}
    (hd : BigInt.Denotes st h z) : h = 3#64 ↔ z = 1 :=
  BigInt.Denotes.eq_three_iff hd

theorem bigRat_atRat_num_zero_iff {st : PoolState} {hn : BitVec 64} {q : Rat}
    (hdn : BigInt.Denotes st hn (BigRat.ofRat q).num) : hn = 1#64 ↔ q = 0 :=
  (biDenotes_eq_biZero_iff hdn).trans (bigRat_ofRat_num_eq_zero_iff q)

theorem bigRat_ofRat_num_lt_zero_iff (q : Rat) : (BigRat.ofRat q).num < 0 ↔ q < 0 := by
  change q.num < 0 ↔ q < 0
  have hmul : q * (q.den : Rat) = (q.num : Rat) := by
    have hne : (q.den : Rat) ≠ 0 := Rat.ne_of_gt (Rat.natCast_pos.mpr q.den_pos)
    conv => lhs; arg 1; rw [← Rat.mkRat_self q, Rat.mkRat_eq_div]
    exact Rat.div_mul_cancel hne
  have hden : (0 : Rat) < (q.den : Rat) := Rat.natCast_pos.mpr q.den_pos
  constructor
  · intro hlt
    have hq : (q.num : Rat) < 0 := by
      have := Rat.intCast_lt_intCast.mpr hlt
      simpa using this
    rw [← hmul] at hq
    apply Classical.byContradiction; intro hge
    have hnn : (0 : Rat) ≤ q := by grind
    have := Rat.mul_nonneg hnn (Rat.le_of_lt hden)
    grind
  · intro hlt
    have hq : q * (q.den : Rat) < 0 := by
      have := Rat.mul_lt_mul_of_pos_right hlt hden
      simpa using this
    rw [hmul] at hq
    have h0 : ((0 : Int) : Rat) = (0 : Rat) := rfl
    rw [← h0] at hq
    exact Rat.intCast_lt_intCast.mp hq

theorem bigRat_ofRat_num_nonneg_iff (q : Rat) : 0 ≤ (BigRat.ofRat q).num ↔ 0 ≤ q := by
  have h := bigRat_ofRat_num_lt_zero_iff q
  constructor
  · intro hnn; apply Classical.byContradiction; intro hlt
    have : q < 0 := by grind
    have := h.mpr this; omega
  · intro hnn; apply Classical.byContradiction; intro hlt
    have : (BigRat.ofRat q).num < 0 := by omega
    have := h.mp this; grind

theorem bigRat_ofRat_num_pos_iff (q : Rat) : 0 < (BigRat.ofRat q).num ↔ 0 < q := by
  have hlt := bigRat_ofRat_num_lt_zero_iff q
  have h0 := bigRat_ofRat_num_eq_zero_iff q
  constructor
  · intro hpos
    have hnn : 0 ≤ q := (bigRat_ofRat_num_nonneg_iff q).mp (by omega)
    have hne : q ≠ 0 := fun hz => by have := h0.mpr hz; omega
    grind
  · intro hpos
    have hnn : 0 ≤ (BigRat.ofRat q).num := (bigRat_ofRat_num_nonneg_iff q).mpr (Rat.le_of_lt hpos)
    have hne : (BigRat.ofRat q).num ≠ 0 := fun hz => by
      have := h0.mp hz; grind
    omega

theorem bigRat_at_eq_atRat (st : PoolState) (p : BitVec 64) (q : BigRat) :
    BigRat.At st p q = BigRat.AtRat st p q.toRat := by
  unfold BigRat.AtRat
  rw [BigRat.ofRat_toRat]

theorem bigRat_atRat_eq_at (st : PoolState) (p : BitVec 64) (q : Rat) :
    BigRat.AtRat st p q = BigRat.At st p (BigRat.ofRat q) := rfl

theorem bigRat_atRat_load_words {st : PoolState} {p : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.AtRat st p q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      BigInt.Denotes st hn (BigRat.ofRat q).num ∧
      BigInt.Denotes st hd ((BigRat.ofRat q).den : Int) ∧
      loadVal m i64 p = some hn ∧
      loadVal m i64 (p + 8#64) = some hd := by
  obtain ⟨hn, hd, hdn, hdd, hcells⟩ := bigRat_atRat_unpack hm
  exact ⟨hn, hd, hdn, hdd,
    loadVal_cell64 (by fperm hcells : (cell64 p hn ⋆ (cell64 (p + 8#64) hd ⋆ R)) m),
    loadVal_cell64 (by fperm hcells : (cell64 (p + 8#64) hd ⋆ (cell64 p hn ⋆ R)) m)⟩

theorem bigRat_atRat_copy {st : PoolState} {dst src : BitVec 64} {q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot dst ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      loadVal m i64 (src + 8#64) = some hd ∧
      storeOk m i64 dst ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  obtain ⟨hn, hd, hdn, hdd, h1, h2⟩ := bigRat_atRat_load_words
    (by fperm hm : (BigRat.AtRat st src q ⋆ (BigRat.Slot dst ⋆ R)) m)
  obtain ⟨hok1, hok2, hcells⟩ := bigRat_slot_store (hn := hn) (hd := hd)
    (by fperm hm : (BigRat.Slot dst ⋆ (BigRat.AtRat st src q ⋆ R)) m)
  refine ⟨hn, hd, h1, h2, hok1, hok2, ?_⟩
  have hpack := bigRat_atRat_pack (st := st) (q := q) hdn hdd hcells
  fperm hpack

theorem bigRat_atRat_overwrite_copy {st : PoolState} {dst src : BitVec 64} {qOld q : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st dst qOld ⋆ BigRat.AtRat st src q ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      loadVal m i64 src = some hn ∧
      loadVal m i64 (src + 8#64) = some hd ∧
      storeOk m i64 dst ∧
      storeOk (storeMem m i64 dst hn) i64 (dst + 8#64) ∧
      (BigRat.AtRat st dst q ⋆ BigRat.AtRat st src q ⋆ R)
        (storeMem (storeMem m i64 dst hn) i64 (dst + 8#64) hd) := by
  have hslot := bigRat_atRat_to_slot_sep
    (by fperm hm : (BigRat.AtRat st dst qOld ⋆ (BigRat.AtRat st src q ⋆ R)) m)
  exact bigRat_atRat_copy (by fperm hslot)

theorem bigRat_slot_write_zero {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 1#64) i64 (p + 8#64) ∧
    (BigRat.AtRat st p 0 ⋆ R)
      (storeMem (storeMem m i64 p 1#64) i64 (p + 8#64) 3#64) := by
  obtain ⟨h1, h2, hm'⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64) hm
  exact ⟨h1, h2, bigRat_atRat_pack (st := st) (q := 0)
    (BigInt.Denotes.zero st) (BigInt.Denotes.one st) hm'⟩

theorem bigRat_slot_write_one {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 3#64) i64 (p + 8#64) ∧
    (BigRat.AtRat st p 1 ⋆ R)
      (storeMem (storeMem m i64 p 3#64) i64 (p + 8#64) 3#64) := by
  obtain ⟨h1, h2, hm'⟩ := bigRat_slot_store (hn := 3#64) (hd := 3#64) hm
  exact ⟨h1, h2, bigRat_atRat_pack (st := st) (q := 1)
    (BigInt.Denotes.one st) (BigInt.Denotes.one st) hm'⟩

theorem bigRat_slot_write_two {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p 5#64) i64 (p + 8#64) ∧
    (BigRat.AtRat st p 2 ⋆ R)
      (storeMem (storeMem m i64 p 5#64) i64 (p + 8#64) 3#64) := by
  obtain ⟨h1, h2, hm'⟩ := bigRat_slot_store (hn := 5#64) (hd := 3#64) hm
  exact ⟨h1, h2, bigRat_atRat_pack (st := st) (q := 2)
    (biDenotes_two st) (BigInt.Denotes.one st) hm'⟩

theorem bigRat_slot_write_neg_one {st : PoolState} {p : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRat.Slot p ⋆ R) m) :
    storeOk m i64 p ∧
    storeOk (storeMem m i64 p biNegOne) i64 (p + 8#64) ∧
    (BigRat.AtRat st p (-1) ⋆ R)
      (storeMem (storeMem m i64 p biNegOne) i64 (p + 8#64) 3#64) := by
  obtain ⟨h1, h2, hm'⟩ := bigRat_slot_store (hn := biNegOne) (hd := 3#64) hm
  exact ⟨h1, h2, bigRat_atRat_pack (st := st) (q := (-1 : Rat))
    (biDenotes_neg_one st) (BigInt.Denotes.one st) hm'⟩

end

/-! ## 2. Pool-Monotonicity (`CsPoolMono`), Scrubbing (`CsScrubAt`), & `BigRatSlotsAt` Unfolding -/

@[expose] public section

/-- Monotonicity of a separation-logic heap predicate under `PoolState.Extends`. -/
class CsPoolMono (P : PoolState → Mem 64 → Prop) : Prop where
  mono : ∀ ⦃s1 s2 : PoolState⦄ ⦃m : Mem 64⦄, s1.Extends s2 → P s1 m → P s2 m

/-- Structural slot scrubber replacing `BigRat.At` / `BigRat.AtRat` at address `p` with
`BigRat.Slot p` inside a nested separating conjunction. -/
class CsScrubAt (p : BitVec 64) (P : Mem 64 → Prop)
    (Q : outParam (Mem 64 → Prop)) : Prop where
  scrub : ∀ {m : Mem 64}, P m → Q m

end

public section

theorem bigRatArrayAt_mono {st st' : PoolState} (hExt : st.Extends st') :
    ∀ {p : BitVec 64} {xs : List Rat} {m : Mem 64},
      BigRatArrayAt st p xs m → BigRatArrayAt st' p xs m
  | _, [], _, hm => hm
  | _, _ :: _, _, hm => by
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, BigRat.AtRat.mono hExt h1, bigRatArrayAt_mono hExt h2⟩

instance (priority := low) csPoolMonoConst (P : Mem 64 → Prop) : CsPoolMono (fun _ => P) :=
  ⟨fun _ _ _ _ h => h⟩

instance csPoolMonoSep (P Q : PoolState → Mem 64 → Prop) [CsPoolMono P] [CsPoolMono Q] :
    CsPoolMono (fun st => P st ⋆ Q st) :=
  ⟨fun _ _ _ hExt h => by
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr ⟨m1, m2, hu, hd, CsPoolMono.mono hExt h1, CsPoolMono.mono hExt h2⟩⟩

instance csPoolMonoAt (p : BitVec 64) (q : BigRat) :
    CsPoolMono (fun st => BigRat.At st p q) :=
  ⟨fun _ _ _ hExt h => BigRat.At.mono hExt h⟩

instance csPoolMonoAtRat (p : BitVec 64) (q : Rat) :
    CsPoolMono (fun st => BigRat.AtRat st p q) :=
  ⟨fun _ _ _ hExt h => BigRat.AtRat.mono hExt h⟩

instance csPoolMonoArrayAt (p : BitVec 64) (xs : List Rat) :
    CsPoolMono (fun st => BigRatArrayAt st p xs) :=
  ⟨fun _ _ _ hExt h => bigRatArrayAt_mono hExt h⟩

instance csPoolMonoBinRest (out a b : BitVec 64) (qa qb : Rat) :
    CsPoolMono (fun st => BigRatBinRest st out a b qa qb) :=
  ⟨fun _ _ _ hExt h => BigRatBinRest.mono hExt h⟩

theorem csPoolMono_sep {P : PoolState → Mem 64 → Prop} [CsPoolMono P]
    {s1 s2 : PoolState} {R : Mem 64 → Prop} {m : Mem 64}
    (hExt : s1.Extends s2) (hm : (P s1 ⋆ R) m) : (P s2 ⋆ R) m :=
  sep_mono (P' := P s2) (fun _ h => CsPoolMono.mono hExt h) hm

instance csScrubAtBigRat (st : PoolState) (p : BitVec 64) (q : BigRat) :
    CsScrubAt p (BigRat.At st p q) (BigRat.Slot p) :=
  ⟨fun ⟨hn, hd, hm1, _, _⟩ => ⟨hn, hd, hm1⟩⟩

instance csScrubAtBigRatAtRat (st : PoolState) (p : BitVec 64) (q : Rat) :
    CsScrubAt p (BigRat.AtRat st p q) (BigRat.Slot p) :=
  ⟨fun h => bigRat_atRat_to_slot h⟩

instance csScrubAtSep (p : BitVec 64) (P1 P2 Q1 Q2 : Mem 64 → Prop)
    [CsScrubAt p P1 Q1] [CsScrubAt p P2 Q2] :
    CsScrubAt p (P1 ⋆ P2) (Q1 ⋆ Q2) :=
  ⟨fun h => by
    rcases sep_iff.mp h with ⟨m1, m2, hu, hd, h1, h2⟩
    exact sep_iff.mpr
      ⟨m1, m2, hu, hd, CsScrubAt.scrub (p := p) h1, CsScrubAt.scrub (p := p) h2⟩⟩

instance (priority := low) csScrubAtSkip (p : BitVec 64) (P : Mem 64 → Prop) :
    CsScrubAt p P P :=
  ⟨fun h => h⟩

theorem csScrub2 (p : BitVec 64) {P Q0 Q1 : Mem 64 → Prop}
    [CsScrubAt p P Q0] [CsScrubAt (p + 16#64) Q0 Q1]
    {m : Mem 64} (hm : P m) : Q1 m :=
  CsScrubAt.scrub (p := p + 16#64) (CsScrubAt.scrub (p := p) hm)

theorem csScrub4 (p : BitVec 64) {P Q0 Q1 Q2 Q3 : Mem 64 → Prop}
    [CsScrubAt p P Q0] [CsScrubAt (p + 16#64) Q0 Q1]
    [CsScrubAt (p + 32#64) Q1 Q2] [CsScrubAt (p + 48#64) Q2 Q3]
    {m : Mem 64} (hm : P m) : Q3 m :=
  CsScrubAt.scrub (p := p + 48#64) (CsScrubAt.scrub (p := p + 32#64)
    (CsScrubAt.scrub (p := p + 16#64) (CsScrubAt.scrub (p := p) hm)))

theorem csScrub6 (p : BitVec 64) {P Q0 Q1 Q2 Q3 Q4 Q5 : Mem 64 → Prop}
    [CsScrubAt p P Q0] [CsScrubAt (p + 16#64) Q0 Q1]
    [CsScrubAt (p + 32#64) Q1 Q2] [CsScrubAt (p + 48#64) Q2 Q3]
    [CsScrubAt (p + 64#64) Q3 Q4] [CsScrubAt (p + 80#64) Q4 Q5]
    {m : Mem 64} (hm : P m) : Q5 m :=
  CsScrubAt.scrub (p := p + 80#64) (CsScrubAt.scrub (p := p + 64#64)
    (CsScrubAt.scrub (p := p + 48#64) (CsScrubAt.scrub (p := p + 32#64)
      (CsScrubAt.scrub (p := p + 16#64) (CsScrubAt.scrub (p := p) hm)))))

theorem csScrub8 (p : BitVec 64) {P Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 : Mem 64 → Prop}
    [CsScrubAt p P Q0] [CsScrubAt (p + 16#64) Q0 Q1]
    [CsScrubAt (p + 32#64) Q1 Q2] [CsScrubAt (p + 48#64) Q2 Q3]
    [CsScrubAt (p + 64#64) Q3 Q4] [CsScrubAt (p + 80#64) Q4 Q5]
    [CsScrubAt (p + 96#64) Q5 Q6] [CsScrubAt (p + 112#64) Q6 Q7]
    {m : Mem 64} (hm : P m) : Q7 m :=
  CsScrubAt.scrub (p := p + 112#64) (CsScrubAt.scrub (p := p + 96#64)
    (csScrub6 p hm))

theorem csScrub14 (p : BitVec 64)
    {P Q0 Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13 : Mem 64 → Prop}
    [CsScrubAt p P Q0] [CsScrubAt (p + 16#64) Q0 Q1]
    [CsScrubAt (p + 32#64) Q1 Q2] [CsScrubAt (p + 48#64) Q2 Q3]
    [CsScrubAt (p + 64#64) Q3 Q4] [CsScrubAt (p + 80#64) Q4 Q5]
    [CsScrubAt (p + 96#64) Q5 Q6] [CsScrubAt (p + 112#64) Q6 Q7]
    [CsScrubAt (p + 128#64) Q7 Q8] [CsScrubAt (p + 144#64) Q8 Q9]
    [CsScrubAt (p + 160#64) Q9 Q10] [CsScrubAt (p + 176#64) Q10 Q11]
    [CsScrubAt (p + 192#64) Q11 Q12] [CsScrubAt (p + 208#64) Q12 Q13]
    {m : Mem 64} (hm : P m) : Q13 m :=
  CsScrubAt.scrub (p := p + 208#64) (CsScrubAt.scrub (p := p + 192#64)
    (CsScrubAt.scrub (p := p + 176#64) (CsScrubAt.scrub (p := p + 160#64)
      (CsScrubAt.scrub (p := p + 144#64) (CsScrubAt.scrub (p := p + 128#64)
        (csScrub8 p hm))))))

private theorem ptr_add_step (p : BitVec 64) (a b c : Nat) (h : a + b = c) :
    p + BitVec.ofNat 64 a + BitVec.ofNat 64 b = p + BitVec.ofNat 64 c := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, h]

theorem bigRatSlotsAt_2 (p : BitVec 64) :
    BigRatSlotsAt p 2 = (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]

theorem bigRatSlotsAt_4 (p : BitVec 64) :
    BigRatSlotsAt p 4 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
       BigRat.Slot (p + 48#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  rw [ptr_add_step p 16 16 32 rfl, ptr_add_step p 32 16 48 rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

theorem bigRatSlotsAt_6 (p : BitVec 64) :
    BigRatSlotsAt p 6 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
       BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  rw [ptr_add_step p 16 16 32 rfl, ptr_add_step p 32 16 48 rfl,
      ptr_add_step p 48 16 64 rfl, ptr_add_step p 64 16 80 rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

theorem bigRatSlotsAt_8 (p : BitVec 64) :
    BigRatSlotsAt p 8 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
       BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆
       BigRat.Slot (p + 96#64) ⋆ BigRat.Slot (p + 112#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  rw [ptr_add_step p 16 16 32 rfl, ptr_add_step p 32 16 48 rfl,
      ptr_add_step p 48 16 64 rfl, ptr_add_step p 64 16 80 rfl,
      ptr_add_step p 80 16 96 rfl, ptr_add_step p 96 16 112 rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

theorem bigRatSlotsAt_14 (p : BitVec 64) :
    BigRatSlotsAt p 14 =
      (BigRat.Slot p ⋆ BigRat.Slot (p + 16#64) ⋆ BigRat.Slot (p + 32#64) ⋆
       BigRat.Slot (p + 48#64) ⋆ BigRat.Slot (p + 64#64) ⋆ BigRat.Slot (p + 80#64) ⋆
       BigRat.Slot (p + 96#64) ⋆ BigRat.Slot (p + 112#64) ⋆ BigRat.Slot (p + 128#64) ⋆
       BigRat.Slot (p + 144#64) ⋆ BigRat.Slot (p + 160#64) ⋆ BigRat.Slot (p + 176#64) ⋆
       BigRat.Slot (p + 192#64) ⋆ BigRat.Slot (p + 208#64)) := by
  funext m
  simp only [BigRatSlotsAt, sep_emp]
  rw [ptr_add_step p 16 16 32 rfl, ptr_add_step p 32 16 48 rfl,
      ptr_add_step p 48 16 64 rfl, ptr_add_step p 64 16 80 rfl,
      ptr_add_step p 80 16 96 rfl, ptr_add_step p 96 16 112 rfl,
      ptr_add_step p 112 16 128 rfl, ptr_add_step p 128 16 144 rfl,
      ptr_add_step p 144 16 160 rfl, ptr_add_step p 160 16 176 rfl,
      ptr_add_step p 176 16 192 rfl, ptr_add_step p 192 16 208 rfl]
  exact propext ⟨fun h => by fperm h, fun h => by fperm h⟩

theorem cs_ptr_add_mul16 (p i : BitVec 64) :
    p + i * 16#64 = p + BitVec.ofNat 64 (16 * i.toNat) :=
  bv64_ptr_add_mul16 p i

theorem cs_ptr_add16_mul (p : BitVec 64) (n : Nat) :
    p + 16#64 + BitVec.ofNat 64 (16 * n) = p + BitVec.ofNat 64 (16 * (n + 1)) :=
  bv64_ptr_add16_mul p n

theorem cs_ptr_add_mul16_nat (p : BitVec 64) (k : Nat) :
    p + BitVec.ofNat 64 k * 16#64 = p + BitVec.ofNat 64 (16 * k) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (16#64 : BitVec 64).toNat = 16 from rfl,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.mul_comm]

theorem cs_ptr_add_mul16_add (p : BitVec 64) (a b : Nat) :
    p + BitVec.ofNat 64 (16 * a) + BitVec.ofNat 64 (16 * b) =
      p + BitVec.ofNat 64 (16 * (a + b)) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega

/-! ## 3. `BigRatArrayAt` & `BigRatSlotsAt` Random-Access Read / Write / Slice Helpers -/

theorem cs_bigRatSlotsAt_add (p : BitVec 64) (n1 n2 : Nat) :
    BigRatSlotsAt p (n1 + n2) =
      (BigRatSlotsAt p n1 ⋆ BigRatSlotsAt (p + BitVec.ofNat 64 (16 * n1)) n2) :=
  bigRatSlotsAt_add p n1 n2

theorem cs_bigRatArrayAt_append (st : PoolState) (p : BitVec 64) (xs ys : List Rat) :
    BigRatArrayAt st p (xs ++ ys) =
      (BigRatArrayAt st p xs ⋆ BigRatArrayAt st (p + BitVec.ofNat 64 (16 * xs.length)) ys) :=
  bigRatArrayAt_append st p xs ys

theorem cs_bigRatArrayAt_snoc (st : PoolState) (p : BitVec 64) (xs : List Rat) (q : Rat) :
    BigRatArrayAt st p (xs ++ [q]) =
      (BigRatArrayAt st p xs ⋆ BigRat.AtRat st (p + BitVec.ofNat 64 (16 * xs.length)) q) := by
  rw [bigRatArrayAt_append]
  simp only [BigRatArrayAt, sep_emp]

theorem cs_bigRatArrayAt_split_at (st : PoolState) (p : BitVec 64) (xs : List Rat) (k : Nat)
    (hk : k ≤ xs.length) :
    BigRatArrayAt st p xs =
      (BigRatArrayAt st p (xs.take k) ⋆
       BigRatArrayAt st (p + BitVec.ofNat 64 (16 * k)) (xs.drop k)) := by
  have hlen : (xs.take k).length = k := List.length_take_of_le hk
  conv => lhs; rw [← List.take_append_drop k xs]
  rw [bigRatArrayAt_append, hlen]

theorem cs_bigRatArrayAt_to_slotsAt {st : PoolState} {p : BitVec 64} {xs : List Rat}
    {m : Mem 64} (hm : BigRatArrayAt st p xs m) : BigRatSlotsAt p xs.length m :=
  bigRatArrayAt_to_slotsAt hm

theorem cs_bigRatArrayAt_to_slotsAt_sep {st : PoolState} {p : BitVec 64} {xs : List Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    (BigRatSlotsAt p xs.length ⋆ R) m :=
  bigRatArrayAt_to_slotsAt_sep hm

theorem cs_bigRatArrayAt_focus {st : PoolState} {p : BitVec 64} {xs : List Rat} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) (xs[i]'hi) ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m :=
  bigRatArrayAt_focus hi hm

theorem cs_bigRatArrayAt_unfocus {st : PoolState} {p : BitVec 64} {xs : List Rat} {i : Nat}
    {q' : Rat} {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) q' ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m) :
    (BigRatArrayAt st p (xs.set i q') ⋆ R) m :=
  bigRatArrayAt_unfocus hi hm

theorem cs_bigRatArrayAt_focus2 {st : PoolState} {p : BitVec 64} {xs : List Rat} {i j : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hij : i < j) (hj : j < xs.length)
    (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    let mid := (xs.drop (i + 1)).take (j - (i + 1))
    (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) (xs[i]'(by omega)) ⋆
     BigRat.AtRat st (p + BitVec.ofNat 64 (16 * j)) (xs[j]'hj) ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) mid ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (j + 1))) (xs.drop (j + 1)) ⋆ R)) m :=
  bigRatArrayAt_focus2 hij hj hm

theorem cs_bigRatArrayAt_unfocus2 {st : PoolState} {p : BitVec 64} {xs : List Rat} {i j : Nat}
    {qi qj : Rat} {R : Mem 64 → Prop} {m : Mem 64} (hij : i < j) (hj : j < xs.length)
    (hm : (BigRat.AtRat st (p + BitVec.ofNat 64 (16 * i)) qi ⋆
     BigRat.AtRat st (p + BitVec.ofNat 64 (16 * j)) qj ⋆
     (BigRatArrayAt st p (xs.take i) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (i + 1))) ((xs.drop (i + 1)).take (j - (i + 1))) ⋆
      BigRatArrayAt st (p + BitVec.ofNat 64 (16 * (j + 1))) (xs.drop (j + 1)) ⋆ R)) m) :
    (BigRatArrayAt st p ((xs.set i qi).set j qj) ⋆ R) m :=
  bigRatArrayAt_unfocus2 hij hj hm

theorem cs_bigRatArrayAt_load_words {st : PoolState} {p : BitVec 64} {xs : List Rat} {i : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hi : i < xs.length)
    (hm : (BigRatArrayAt st p xs ⋆ R) m) :
    ∃ hn hd : BitVec 64,
      BigInt.Denotes st hn (BigRat.ofRat (xs[i]'hi)).num ∧
      BigInt.Denotes st hd ((BigRat.ofRat (xs[i]'hi)).den : Int) ∧
      loadVal m i64 (p + BitVec.ofNat 64 (16 * i)) = some hn ∧
      loadVal m i64 (p + BitVec.ofNat 64 (16 * i) + 8#64) = some hd :=
  bigRat_atRat_load_words (bigRatArrayAt_focus hi hm)

theorem cs_bigRatSlotsAt_focus {p : BitVec 64} {n i : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hi : i < n) (hm : (BigRatSlotsAt p n ⋆ R) m) :
    (BigRat.Slot (p + BitVec.ofNat 64 (16 * i)) ⋆
     (BigRatSlotsAt p i ⋆ BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (i + 1))) (n - (i + 1)) ⋆
       R)) m :=
  bigRatSlotsAt_focus hi hm

theorem cs_bigRatSlotsAt_split_head {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hpos : 0 < n) (hm : (BigRatSlotsAt p n ⋆ R) m) :
    (BigRat.Slot p ⋆ BigRatSlotsAt (p + 16#64) (n - 1) ⋆ R) m := by
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨k, rfl⟩
  simp only [BigRatSlotsAt] at hm ⊢
  fperm hm

theorem cs_bigRatArrayAt_advance {st : PoolState} {p : BitVec 64} {xs : List Rat} {q : Rat}
    {rem : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRatArrayAt st p xs ⋆ BigRat.AtRat st (p + BitVec.ofNat 64 (16 * xs.length)) q ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (xs.length + 1))) rem ⋆ R) m) :
    (BigRatArrayAt st p (xs ++ [q]) ⋆
      BigRatSlotsAt (p + BitVec.ofNat 64 (16 * (xs ++ [q]).length)) rem ⋆ R) m := by
  rw [cs_bigRatArrayAt_snoc, List.length_append, List.length_singleton]
  fperm hm

/-! ## 4. Additional `BigRatBinPre` / `Post` / `Fail` Aliasing Modes (`dup` & `self`) -/

theorem bigRatBinPre_dup {st : PoolState} {out a : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m) :
    out ≠ a ∧ (BigRatBinPre st out a a qa qa ⋆ R) m := by
  have h1 := bigRat_slot_atRat_sep_ne hm
  refine ⟨h1, ?_⟩
  unfold BigRatBinPre
  simp only [h1, ↓reduceIte]
  have h0 : ((BigRat.Slot out ⋆ BigRat.AtRat st a qa) ⋆ R) m := by fperm hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hm1⟩, hm2⟩

theorem bigRatBinPost_dup {st : PoolState} {out a : BitVec 64} {qa qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinPost st out a a qa qa qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm
  simp only [h1, ↓reduceIte] at hm
  fperm hm

theorem bigRatBinFail_dup {st : PoolState} {out a : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64} (h1 : out ≠ a)
    (hm : (BigRatBinFail st out a a qa qa ⋆ R) m) :
    (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm
  simp only [h1, ↓reduceIte] at hm
  fperm hm

theorem bigRatBinPre_self {st : PoolState} {out : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRat.AtRat st out qa ⋆ R) m) :
    (BigRatBinPre st out out out qa qa ⋆ R) m := by
  unfold BigRatBinPre
  simp only [↓reduceIte]
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨trivial, hm1⟩, hm2⟩

theorem bigRatBinPost_self {st : PoolState} {out : BitVec 64} {qa qr : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRatBinPost st out out out qa qa qr ⋆ R) m) :
    (BigRat.AtRat st out qr ⋆ R) m := by
  unfold BigRatBinPost BigRatBinRest at hm
  simp only [↓reduceIte, sep_emp] at hm
  fperm hm

theorem bigRatBinFail_self {st : PoolState} {out : BitVec 64} {qa : Rat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (BigRatBinFail st out out out qa qa ⋆ R) m) :
    (BigRat.Slot out ⋆ R) m := by
  unfold BigRatBinFail BigRatBinRest at hm
  simp only [↓reduceIte, sep_emp] at hm
  fperm hm

/-! ## 5. FrameCalc V2.8 `BigRat.AtRat` & `bi_is_neg` WP Call Combinators -/

/-- Generalized CPS combinator for `h = fn(...); if (h == 0) failExpr else k(h)` supporting
both `.ret failArgs` and `.jump J failArgs` inside loops. -/
theorem wp_call_nz_expr {Γ : Env} {fn : String} {as rs : List Ty}
    {S : Spec as [i64]} {args : Tup (Arg Val) as}
    {failExpr : Expr Val Cont rs} {k : Val i64 → Expr Val Cont rs}
    {m : Mem 64} {Q : Post rs} {X : XPost}
    (hHas : Γ.Has fn S)
    (hPre : S (vals args) m (fun r m' =>
      (r.1 = 0#64 → wp Γ Q X failExpr m') ∧ (r.1 ≠ 0#64 → wp Γ Q X (k r.1) m')) X) :
    wp Γ Q X
      (.call (bs := [i64]) fn args fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr (k p.1)) m := by
  refine ⟨_, X, hHas _ m _ X hPre, fun ⟨r, ⟨⟩⟩ m' hr => ?_, fun _ _ _ _ h => h⟩
  wp_unfold
  exact hr

/-- Unified `BigRatBinPre` combinator for `br_add`. -/
theorem wp_br_add_bin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa + qb) ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  refine wp_call_nz_expr (k := fun _ => k) hAdd ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, R st, hWf, by fperm hm, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hOk st' m' hWf' hExt (by fperm hm1)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hFail st' m' hWf' hExt (by fperm hm1)

/-- Unified `BigRatBinPre` combinator for `br_sub`. -/
theorem wp_br_sub_bin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa - qb) ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  refine wp_call_nz_expr (k := fun _ => k) hSub ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, R st, hWf, by fperm hm, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hOk st' m' hWf' hExt (by fperm hm1)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hFail st' m' hWf' hExt (by fperm hm1)

/-- Unified `BigRatBinPre` combinator for `br_mul`. -/
theorem wp_br_mul_bin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa * qb) ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  refine wp_call_nz_expr (k := fun _ => k) hMul ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, R st, hWf, by fperm hm, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hOk st' m' hWf' hExt (by fperm hm1)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hFail st' m' hWf' hExt (by fperm hm1)

/-- Unified `BigRatBinPre` combinator for `br_div`. -/
theorem wp_br_div_bin {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRatBinPre st out a b qa qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRatBinFail st' out a b qa qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' → qb ≠ 0 →
      (BiPool.At pool st' ⋆ BigRatBinPost st' out a b qa qb (qa / qb) ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  refine wp_call_nz_expr (k := fun _ => k) hDiv ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, qa, qb, R st, hWf, by fperm hm, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hqb hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hOk st' m' hWf' hExt hqb (by fperm hm1)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hFail st' m' hWf' hExt (by fperm hm1)

/-! ### Ergonomic `br_add` Combinators (Disjoint, In-Place Left/Right, Dup, Self) -/

theorem wp_br_add_atRat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
           BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qb) ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆
      (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_add_bin qa qb hAdd hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinFail st' out a b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinPost st' out a b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_add_atRat_l {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qb) ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_l
    (by fperm hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_add_bin qa qb hAdd hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_l h1
            (by fperm hm' : (BigRatBinFail st' out out b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_inplace_l h1
            (by fperm hm' : (BigRatBinPost st' out out b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_add_atRat_r {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qb) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_r
    (by fperm hm : (BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_add_bin qa qb hAdd hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_r h1
            (by fperm hm' : (BigRatBinFail st' out a out qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_inplace_r h1
            (by fperm hm' : (BigRatBinPost st' out a out qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_add_atRat_dup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qa) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var a, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_dup
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_add_bin qa qa hAdd hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_dup h1
            (by fperm hm' : (BigRatBinFail st' out a a qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_dup h1
            (by fperm hm' : (BigRatBinPost st' out a a qa qa _ ⋆ _) m')
          fperm h))

theorem wp_br_add_atRat_self {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hAdd : Γ.Has "br_add" brAddOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa + qa) ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  have hPre := bigRatBinPre_self
    (by fperm hm : (BigRat.AtRat st out qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_add_bin qa qa hAdd hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_self
            (by fperm hm' : (BigRatBinFail st' out out out qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_self
            (by fperm hm' : (BigRatBinPost st' out out out qa qa _ ⋆ _) m')
          fperm h))

/-! ### Ergonomic `br_sub` Combinators (Disjoint, In-Place Left/Right, Dup, Self) -/

theorem wp_br_sub_atRat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
           BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa - qb) ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆
      (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_sub_bin qa qb hSub hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinFail st' out a b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinPost st' out a b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_sub_atRat_l {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa - qb) ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_l
    (by fperm hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_sub_bin qa qb hSub hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_l h1
            (by fperm hm' : (BigRatBinFail st' out out b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_inplace_l h1
            (by fperm hm' : (BigRatBinPost st' out out b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_sub_atRat_r {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa - qb) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_r
    (by fperm hm : (BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_sub_bin qa qb hSub hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_r h1
            (by fperm hm' : (BigRatBinFail st' out a out qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_inplace_r h1
            (by fperm hm' : (BigRatBinPost st' out a out qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_sub_atRat_dup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa - qa) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var a, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_dup
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_sub_bin qa qa hSub hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_dup h1
            (by fperm hm' : (BigRatBinFail st' out a a qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_dup h1
            (by fperm hm' : (BigRatBinPost st' out a a qa qa _ ⋆ _) m')
          fperm h))

theorem wp_br_sub_atRat_self {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hSub : Γ.Has "br_sub" brSubOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa - qa) ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_sub"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  have hPre := bigRatBinPre_self
    (by fperm hm : (BigRat.AtRat st out qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_sub_bin qa qa hSub hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_self
            (by fperm hm' : (BigRatBinFail st' out out out qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_self
            (by fperm hm' : (BigRatBinPost st' out out out qa qa _ ⋆ _) m')
          fperm h))

/-! ### Ergonomic `br_mul` Combinators (Disjoint, In-Place Left/Right, Dup/Square, Self) -/

theorem wp_br_mul_atRat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
           BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qb) ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆
      (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_mul_bin qa qb hMul hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinFail st' out a b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinPost st' out a b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_mul_atRat_l {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qb) ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_l
    (by fperm hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_mul_bin qa qb hMul hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_l h1
            (by fperm hm' : (BigRatBinFail st' out out b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_inplace_l h1
            (by fperm hm' : (BigRatBinPost st' out out b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_mul_atRat_r {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qb) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_r
    (by fperm hm : (BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_mul_bin qa qb hMul hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_r h1
            (by fperm hm' : (BigRatBinFail st' out a out qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_inplace_r h1
            (by fperm hm' : (BigRatBinPost st' out a out qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_mul_atRat_dup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qa) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var a, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_dup
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_mul_bin qa qa hMul hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_dup h1
            (by fperm hm' : (BigRatBinFail st' out a a qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_dup h1
            (by fperm hm' : (BigRatBinPost st' out a a qa qa _ ⋆ _) m')
          fperm h))

theorem wp_br_mul_atRat_self {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hMul : Γ.Has "br_mul" brMulOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa * qa) ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  have hPre := bigRatBinPre_self
    (by fperm hm : (BigRat.AtRat st out qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_mul_bin qa qa hMul hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_self
            (by fperm hm' : (BigRatBinFail st' out out out qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hm' => hOk st' m' hwf' hExt
      (by have h := bigRatBinPost_self
            (by fperm hm' : (BigRatBinPost st' out out out qa qa _ ⋆ _) m')
          fperm h))

/-! ### Ergonomic `br_div` Combinators (Disjoint, In-Place Left/Right, Dup, Self) -/

theorem wp_br_div_atRat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆
           BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' → qb ≠ 0 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa / qb) ⋆ BigRat.AtRat st' a qa ⋆
       BigRat.AtRat st' b qb ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, h2, h3, hPre⟩ := bigRatBinPre_disjoint
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ BigRat.AtRat st b qb ⋆
      (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_div_bin qa qb hDiv hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinFail st' out a b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hqb hm' => hOk st' m' hwf' hExt hqb
      (by have h := bigRatBinPost_disjoint h1 h2 h3
            (by fperm hm' : (BigRatBinPost st' out a b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_div_atRat_l {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out b : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' → qb ≠ 0 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa / qb) ⋆ BigRat.AtRat st' b qb ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var b, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_l
    (by fperm hm : (BigRat.AtRat st out qa ⋆ BigRat.AtRat st b qb ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_div_bin qa qb hDiv hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_l h1
            (by fperm hm' : (BigRatBinFail st' out out b qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hqb hm' => hOk st' m' hwf' hExt hqb
      (by have h := bigRatBinPost_inplace_l h1
            (by fperm hm' : (BigRatBinPost st' out out b qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_div_atRat_r {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa qb : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' → qb ≠ 0 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa / qb) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_inplace_r
    (by fperm hm : (BigRat.AtRat st out qb ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_div_bin qa qb hDiv hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_inplace_r h1
            (by fperm hm' : (BigRatBinFail st' out a out qa qb ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hqb hm' => hOk st' m' hwf' hExt hqb
      (by have h := bigRatBinPost_inplace_r h1
            (by fperm hm' : (BigRatBinPost st' out a out qa qb _ ⋆ _) m')
          fperm h))

theorem wp_br_div_atRat_dup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out a : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' → qa ≠ 0 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa / qa) ⋆ BigRat.AtRat st' a qa ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var a, Arg.var a, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  obtain ⟨h1, hPre⟩ := bigRatBinPre_dup
    (by fperm hm : (BigRat.Slot out ⋆ BigRat.AtRat st a qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_div_bin qa qa hDiv hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_dup h1
            (by fperm hm' : (BigRatBinFail st' out a a qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hqa hm' => hOk st' m' hwf' hExt hqa
      (by have h := bigRatBinPost_dup h1
            (by fperm hm' : (BigRatBinPost st' out a a qa qa _ ⋆ _) m')
          fperm h))

theorem wp_br_div_atRat_self {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out : BitVec 64} {st : PoolState} (qa : Rat)
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hDiv : Γ.Has "br_div" brDivOomAliasSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st out qa ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' → qa ≠ 0 →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (qa / qa) ⋆ R st') m' → wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_div"
        (Arg.var pool, Arg.var out, Arg.var out, Arg.var out, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  have hPre := bigRatBinPre_self
    (by fperm hm : (BigRat.AtRat st out qa ⋆ (BiPool.At pool st ⋆ R st)) m)
  exact wp_br_div_bin qa qa hDiv hWf (by fperm hPre)
    (fun st' m' hwf' hExt hm' => hFail st' m' hwf' hExt
      (by have h := bigRatBinFail_self
            (by fperm hm' : (BigRatBinFail st' out out out qa qa ⋆ _) m')
          fperm h))
    (fun st' m' hwf' hExt hqa hm' => hOk st' m' hwf' hExt hqa
      (by have h := bigRatBinPost_self
            (by fperm hm' : (BigRatBinPost st' out out out qa qa _ ⋆ _) m')
          fperm h))

/-- Combinator for `br_from_i64(pool, out, x)` under `brFromI64OomSpec`. -/
theorem wp_br_from_i64_atRat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool out x : BitVec 64} {st : PoolState}
    {R : PoolState → Mem 64 → Prop} [CsPoolMono R]
    {failExpr k : Expr Val Cont rs} {m : Mem 64}
    (hFrom : Γ.Has "br_from_i64" brFromI64OomSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.Slot out ⋆ R st) m)
    (hFail : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot out ⋆ R st') m' → wp Γ Q X failExpr m')
    (hOk : ∀ st' m', st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.AtRat st' out (x.toInt : Rat) ⋆ R st') m' →
      wp Γ Q X k m') :
    wp Γ Q X
      (.call (as := [i64, i64, i64]) (bs := [i64]) "br_from_i64"
        (Arg.var pool, Arg.var out, Arg.var x, ()) fun p =>
        .let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.eq i64 Ty.bool rfl,
                args := (Arg.var p.1, Arg.imm 0#64, ()) } fun p1 =>
          .jnz (Arg.var p1.1) failExpr k) m := by
  refine wp_call_nz_expr (k := fun _ => k) hFrom ?_
  dsimp only [vals, Arg.val]
  refine ⟨st, R st, hWf, by fperm hm, ?_⟩
  intro rc st' m' _ hWf' hExt
  constructor
  · intro hrc1 hm'; subst hrc1
    refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hOk st' m' hWf' hExt (by fperm hm1)
  · intro hrc0 hm'; subst hrc0
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    have hm1 := csPoolMono_sep hExt (by fperm hm' : (R st ⋆ _) m')
    exact hFail st' m' hWf' hExt (by fperm hm1)

/-- Calling `bi_is_neg(pool, hn)` on the `.num` handle of `BigRat.AtRat st p q`, certifying the
return value is `1#64` iff `q < 0` and `0#64` iff `0 ≤ q`. -/
theorem wp_bi_is_neg_rat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool hn : BitVec 64} {st : PoolState} {q : Rat}
    {R : Mem 64 → Prop} {k : Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec) (hWf : st.Wf)
    (hdn : BigInt.Denotes st hn (BigRat.ofRat q).num)
    (hm : (BiPool.At pool st ⋆ R) m)
    (hk : ∀ r : BitVec 64,
      r = (if q < 0 then 1#64 else 0#64) →
      (r = 1#64 ↔ q < 0) →
      (r = 0#64 ↔ 0 ≤ q) →
      wp Γ Q X (k (r, ())) m) :
    wp Γ Q X
      (.call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
        (Arg.var pool, Arg.var hn, ()) k) m := by
  refine ⟨fun r m' => wp Γ Q X (k r) m', X, hNeg _ m _ X ?_,
    fun _ _ h => h, fun _ _ _ _ h => h⟩
  dsimp only [vals, Arg.val]
  refine ⟨st, (BigRat.ofRat q).num, R, hWf, hdn, hm, ?_⟩
  have hlt := bigRat_ofRat_num_lt_zero_iff q
  have hEq : (if (BigRat.ofRat q).num < 0 then (1#64 : BitVec 64) else 0#64) =
      (if q < 0 then 1#64 else 0#64) := by
    by_cases hq : q < 0
    · simp only [hq, hlt.mpr hq, ↓reduceIte]
    · have hnn : ¬ (BigRat.ofRat q).num < 0 := fun hc => hq (hlt.mp hc)
      simp only [hq, hnn, ↓reduceIte]
  rw [hEq]
  refine hk (if q < 0 then 1#64 else 0#64) rfl ?_ ?_
  · by_cases hq : q < 0
    · simp [hq]
    · simp [hq]
  · by_cases hq : q < 0
    · have hnot : ¬ (0 : Rat) ≤ q := by grind
      simp [hq, hnot]
    · have hnn : (0 : Rat) ≤ q := by grind
      simp [hq, hnn]

/-- Load `.num` from `BigRat.AtRat st p q` and immediately call `bi_is_neg(pool, hn)`. -/
theorem wp_load_bi_is_neg_rat {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {pool p : BitVec 64} {st : PoolState} {q : Rat}
    {R : Mem 64 → Prop} {k : Val i64 → Tup Val [i64] → Expr Val Cont rs} {m : Mem 64}
    (hNeg : Γ.Has "bi_is_neg" biIsNegSpec) (hWf : st.Wf)
    (hm : (BiPool.At pool st ⋆ BigRat.AtRat st p q ⋆ R) m)
    (hk : ∀ hn r : BitVec 64,
      BigInt.Denotes st hn (BigRat.ofRat q).num →
      (hn = 1#64 ↔ q = 0) →
      r = (if q < 0 then 1#64 else 0#64) →
      (r = 1#64 ↔ q < 0) →
      (r = 0#64 ↔ 0 ≤ q) →
      wp Γ Q X (k hn (r, ())) m) :
    wp Γ Q X
      (.load i64 (Arg.var p) fun hn =>
        .call (as := [i64, i64]) (bs := [i64]) "bi_is_neg"
          (Arg.var pool, Arg.var hn, ()) (k hn)) m := by
  obtain ⟨hn, _, hdn, _, hload, _⟩ := bigRat_atRat_load_words
    (by fperm hm : (BigRat.AtRat st p q ⋆ (BiPool.At pool st ⋆ R)) m)
  wp_unfold
  refine ⟨hn, hload, ?_⟩
  exact wp_bi_is_neg_rat hNeg hWf hdn
    (by fperm hm : (BiPool.At pool st ⋆ (BigRat.AtRat st p q ⋆ R)) m)
    (fun r hr h1 h0 => hk hn r hdn (bigRat_atRat_num_zero_iff hdn) hr h1 h0)

end

/-! ## 6. Pure `Q[x]` & `CReal` Polynomial, Horner, Euclidean-Step, & IVT Lemmas -/

@[expose] public section

/-- Prefix-updated rational polynomial executing the first `j` iterations of one Euclidean
elimination step `a[shift + k] -= c * b[k]` (`0 ≤ k < j`). -/
def qPolySubShiftPrefix (a b : FmpqPoly) (c : Rat) (shift : Nat) : Nat → FmpqPoly
  | 0 => a
  | j + 1 =>
    let prev := qPolySubShiftPrefix a b c shift j
    prev.set (shift + j) (prev.getD (shift + j) 0 - c * b.getD j 0)

/-- Full single Euclidean elimination step `A - (c * x^shift) * B` in-place on `a`. -/
def qPolySubShift (a b : FmpqPoly) (c : Rat) (shift : Nat) : FmpqPoly :=
  qPolySubShiftPrefix a b c shift b.length

end

public section

theorem evalQPoly_drop_len (cs : FmpqPoly) (x : Rat) :
    evalQPoly (cs.drop cs.length) x = 0 := by
  simp [evalQPoly]

theorem evalQPoly_drop_zero (cs : FmpqPoly) (x : Rat) :
    evalQPoly (cs.drop 0) x = evalQPoly cs x := rfl

theorem evalQPoly_drop_step (cs : FmpqPoly) (x : Rat) {i : Nat} (hi : i < cs.length) :
    evalQPoly (cs.drop (i + 1)) x * x + cs[i]'hi = evalQPoly (cs.drop i) x := by
  rw [List.drop_eq_getElem_cons hi, evalQPoly]
  grind

/-- Horner loop invariant step: if `acc = evalQPoly (coeffs.drop (i + 1)) x`, then
`acc * x + coeffs[i] = evalQPoly (coeffs.drop i) x`. -/
theorem evalQPoly_horner_step (coeffs : FmpqPoly) (x acc : Rat) {i : Nat} (hi : i < coeffs.length)
    (hacc : acc = evalQPoly (coeffs.drop (i + 1)) x) :
    acc * x + coeffs[i]'hi = evalQPoly (coeffs.drop i) x := by
  rw [hacc]
  exact evalQPoly_drop_step coeffs x hi

theorem evalQPoly_drop_last (cs : FmpqPoly) (x : Rat) (hne : 0 < cs.length) :
    evalQPoly (cs.drop (cs.length - 1)) x = cs[cs.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) := by
  have hi : cs.length - 1 < cs.length := Nat.sub_lt hne Nat.zero_lt_one
  have hstep := evalQPoly_drop_step cs x hi
  have hge : cs.length ≤ cs.length - 1 + 1 := by omega
  rw [List.drop_eq_nil_of_le hge, evalQPoly] at hstep
  grind

private theorem rat_pow_add (x : Rat) (m n : Nat) : x ^ (m + n) = x ^ m * x ^ n := by
  induction n with
  | zero => simp [Rat.pow_zero]
  | succ k ih => rw [Nat.add_succ, Rat.pow_succ, Rat.pow_succ, ih]; grind

theorem evalQPoly_append (a b : FmpqPoly) (x : Rat) :
    evalQPoly (a ++ b) x = evalQPoly a x + x ^ a.length * evalQPoly b x := by
  induction a with
  | nil => simp [evalQPoly]; grind
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons, evalQPoly, ih, Rat.pow_succ]
    grind

theorem evalQPoly_append_zero (a : FmpqPoly) (x : Rat) :
    evalQPoly (a ++ [0]) x = evalQPoly a x := by
  rw [evalQPoly_append]
  simp [evalQPoly]; grind

theorem evalQPoly_append_replicate_zero (a : FmpqPoly) (k : Nat) (x : Rat) :
    evalQPoly (a ++ List.replicate k 0) x = evalQPoly a x := by
  induction k generalizing a with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, ← List.singleton_append, ← List.append_assoc,
      ih (a ++ [0]), evalQPoly_append_zero]

theorem evalQPoly_take_of_last_zero {a : FmpqPoly} (hne : 0 < a.length)
    (hlast : a[a.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one) = 0) (x : Rat) :
    evalQPoly (a.take (a.length - 1)) x = evalQPoly a x := by
  have hsp : a = a.take (a.length - 1) ++ [a[a.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)] := by
    have hdrop : a.drop (a.length - 1) = [a[a.length - 1]'(Nat.sub_lt hne Nat.zero_lt_one)] := by
      rw [List.drop_eq_getElem_cons (Nat.sub_lt hne Nat.zero_lt_one),
        List.drop_eq_nil_of_le (by omega)]
    rw [← hdrop, List.take_append_drop]
  conv => rhs; rw [hsp]
  rw [hlast, evalQPoly_append_zero]

theorem evalQPoly_set (a : FmpqPoly) {i : Nat} (hi : i < a.length) (v x : Rat) :
    evalQPoly (a.set i v) x = evalQPoly a x + (v - a[i]'hi) * x ^ i := by
  induction a generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, evalQPoly, Rat.pow_zero]
      grind
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, evalQPoly, Rat.pow_succ]
      rw [ih (by simp at hi; omega)]
      grind

theorem evalQPoly_neg_list (p : FmpqPoly) (x : Rat) :
    evalQPoly (p.map fun c => -c) x = -evalQPoly p x := by
  induction p with
  | nil => simp [evalQPoly]
  | cons c cs ih =>
    simp only [List.map_cons, evalQPoly, ih]
    grind

theorem evalQPolyReal_neg_list (p : FmpqPoly) (x : CReal) :
    evalQPolyReal (p.map fun c => -c) x = -evalQPolyReal p x := by
  induction p with
  | nil => simp [evalQPolyReal, evalRealPoly, CReal.neg_zero]
  | cons c cs ih =>
    simp only [List.map_cons, evalQPolyReal, evalRealPoly] at ih ⊢
    rw [ih, CReal.ofRat_neg, CReal.mul_neg, CReal.neg_add]

theorem evalQPoly_scale_list (c : Rat) (p : FmpqPoly) (x : Rat) :
    evalQPoly (p.map fun q => c * q) x = c * evalQPoly p x := by
  induction p with
  | nil => simp [evalQPoly]
  | cons a as ih =>
    simp only [List.map_cons, evalQPoly, ih]
    grind

theorem qPolySubShiftPrefix_length (a b : FmpqPoly) (c : Rat) (shift j : Nat) :
    (qPolySubShiftPrefix a b c shift j).length = a.length := by
  induction j with
  | zero => rfl
  | succ k ih => simp [qPolySubShiftPrefix, ih]

theorem qPolySubShiftPrefix_getElem (a b : FmpqPoly) (c : Rat) (shift j k : Nat)
    (hk : k < a.length) :
    (qPolySubShiftPrefix a b c shift j)[k]'(by rw [qPolySubShiftPrefix_length]; exact hk) =
      if shift ≤ k ∧ k < shift + j then a[k]'hk - c * b.getD (k - shift) 0 else a[k]'hk := by
  induction j with
  | zero =>
    simp only [qPolySubShiftPrefix, Nat.add_zero]
    have hnot : ¬ (shift ≤ k ∧ k < shift) := by omega
    simp [hnot]
  | succ m ih =>
    simp only [qPolySubShiftPrefix]
    by_cases hkm : k = shift + m
    · subst hkm
      rw [List.getElem_set_self]
      have hget : (qPolySubShiftPrefix a b c shift m).getD (shift + m) 0 = a[shift + m]'hk := by
        rw [List.getD_eq_getElem?_getD,
          List.getElem?_eq_getElem (by rw [qPolySubShiftPrefix_length]; exact hk),
          Option.getD_some, ih]
        simp
      rw [hget]
      have hcond : shift ≤ shift + m ∧ shift + m < shift + (m + 1) := by omega
      have hsub : shift + m - shift = m := by omega
      simp [hcond, hsub]
    · rw [List.getElem_set_ne (by omega), ih]
      have hiff : (shift ≤ k ∧ k < shift + m) ↔ (shift ≤ k ∧ k < shift + (m + 1)) := by omega
      by_cases hc : shift ≤ k ∧ k < shift + m
      · simp [hc, hiff.mp hc]
      · simp [hc, show ¬ (shift ≤ k ∧ k < shift + (m + 1)) from fun h => hc (hiff.mpr h)]

theorem qPolySubShiftPrefix_step (a b : FmpqPoly) (c : Rat) (shift j : Nat)
    (hj : j < b.length) (hfit : shift + j < a.length) :
    let cur := qPolySubShiftPrefix a b c shift j
    cur.set (shift + j)
      (cur[shift + j]'(by rw [qPolySubShiftPrefix_length]; exact hfit) - c * b[j]'hj) =
    qPolySubShiftPrefix a b c shift (j + 1) := by
  dsimp only [qPolySubShiftPrefix]
  congr 1
  have h1 : (qPolySubShiftPrefix a b c shift j).getD (shift + j) 0 =
      (qPolySubShiftPrefix a b c shift j)[shift + j]'(by
        rw [qPolySubShiftPrefix_length]; exact hfit) := by
    rw [List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem (by rw [qPolySubShiftPrefix_length]; exact hfit), Option.getD_some]
  have h2 : b.getD j 0 = b[j]'hj := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
  rw [h1, h2]

theorem evalQPoly_sub_mul_shift_prefix (a b : FmpqPoly) (c : Rat) (shift j : Nat)
    (hj : j ≤ b.length) (hfit : shift + j ≤ a.length) (x : Rat) :
    evalQPoly (qPolySubShiftPrefix a b c shift j) x =
      evalQPoly a x - c * x ^ shift * evalQPoly (b.take j) x := by
  induction j with
  | zero =>
    simp [qPolySubShiftPrefix, evalQPoly]; grind
  | succ m ih =>
    have hm : m < b.length := by omega
    have hfitm : shift + m < a.length := by omega
    have hprev := ih (by omega) (by omega)
    have hlen : shift + m < (qPolySubShiftPrefix a b c shift m).length := by
      rw [qPolySubShiftPrefix_length]; exact hfitm
    rw [← qPolySubShiftPrefix_step a b c shift m hm hfitm, evalQPoly_set _ hlen, hprev]
    have htake : b.take (m + 1) = b.take m ++ [b[m]'hm] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_singleton]; omega
      · intro k hk1 hk2
        simp only [List.length_take] at hk1
        by_cases hkm : k < m
        · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
        · have heq : k = m := by omega
          subst heq
          rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
          have htl : (b.take k).length = k := List.length_take_of_le (by omega)
          simp [htl]
    rw [htake, evalQPoly_append, List.length_take_of_le (by omega), rat_pow_add]
    simp only [evalQPoly, Rat.mul_zero, Rat.add_zero]
    grind

/-- Exact evaluation identity for one Euclidean elimination step `A - (c * x^shift) * B`. -/
theorem evalQPoly_sub_mul_shift (a b : FmpqPoly) (c : Rat) (shift : Nat)
    (hfit : shift + b.length ≤ a.length) (x : Rat) :
    evalQPoly (qPolySubShift a b c shift) x =
      evalQPoly a x - c * x ^ shift * evalQPoly b x := by
  unfold qPolySubShift
  have h := evalQPoly_sub_mul_shift_prefix a b c shift b.length (Nat.le_refl _) hfit x
  rwa [List.take_length] at h

/-- Congruence mod `B`: one elimination step preserves `evalQPoly` at every root of `B`. -/
theorem evalQPoly_sub_mul_shift_mod (a b : FmpqPoly) (c : Rat) (shift : Nat)
    (hfit : shift + b.length ≤ a.length) {x : Rat} (hb : evalQPoly b x = 0) :
    evalQPoly (qPolySubShift a b c shift) x = evalQPoly a x := by
  rw [evalQPoly_sub_mul_shift a b c shift hfit x, hb]
  grind

private theorem evalQPolyReal_append (a b : FmpqPoly) (x : CReal) :
    evalQPolyReal (a ++ b) x = evalQPolyReal a x + CReal.pow x a.length * evalQPolyReal b x := by
  induction a with
  | nil =>
    simp [evalQPolyReal, evalRealPoly, CReal.pow, CReal.zero_add, CReal.one_mul]
  | cons c cs ih =>
    simp only [List.cons_append, List.length_cons, evalQPolyReal, evalRealPoly, List.map_cons,
      CReal.pow] at ih ⊢
    rw [ih, CReal.mul_add, CReal.add_assoc, CReal.mul_assoc]

private theorem evalQPolyReal_set (a : FmpqPoly) {i : Nat} (hi : i < a.length) (v : Rat)
    (x : CReal) :
    evalQPolyReal (a.set i v) x =
      evalQPolyReal a x + (CReal.ofRat v - CReal.ofRat (a[i]'hi)) * CReal.pow x i := by
  induction a generalizing i with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | cons c cs ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, evalQPolyReal, evalRealPoly,
        List.map_cons, CReal.pow]
      grind
    | succ k =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, evalQPolyReal, evalRealPoly,
        List.map_cons, CReal.pow] at ih ⊢
      rw [ih (by simp at hi; omega)]
      grind

private theorem evalQPolyReal_sub_mul_shift_prefix (a b : FmpqPoly) (c : Rat) (shift j : Nat)
    (hj : j ≤ b.length) (hfit : shift + j ≤ a.length) (x : CReal) :
    evalQPolyReal (qPolySubShiftPrefix a b c shift j) x =
      evalQPolyReal a x - CReal.ofRat c * CReal.pow x shift * evalQPolyReal (b.take j) x := by
  induction j with
  | zero =>
    simp [qPolySubShiftPrefix, evalQPolyReal, evalRealPoly, CReal.mul_zero, CReal.sub_zero]
  | succ m ih =>
    have hm : m < b.length := by omega
    have hfitm : shift + m < a.length := by omega
    have hprev := ih (by omega) (by omega)
    have hlen : shift + m < (qPolySubShiftPrefix a b c shift m).length := by
      rw [qPolySubShiftPrefix_length]; exact hfitm
    rw [← qPolySubShiftPrefix_step a b c shift m hm hfitm, evalQPolyReal_set _ hlen, hprev]
    have htake : b.take (m + 1) = b.take m ++ [b[m]'hm] := by
      apply List.ext_getElem
      · simp only [List.length_take, List.length_append, List.length_singleton]; omega
      · intro k hk1 hk2
        simp only [List.length_take] at hk1
        by_cases hkm : k < m
        · rw [List.getElem_take, List.getElem_append_left (by simp; omega), List.getElem_take]
        · have heq : k = m := by omega
          subst heq
          rw [List.getElem_take, List.getElem_append_right (by simp; omega)]
          have htl : (b.take k).length = k := List.length_take_of_le (by omega)
          simp [htl]
    rw [htake, evalQPolyReal_append, List.length_take_of_le (by omega), CReal.pow_add]
    simp only [evalQPolyReal, evalRealPoly, List.map_cons, List.map_nil, CReal.mul_zero,
      CReal.add_zero]
    rw [CReal.ofRat_sub, CReal.ofRat_mul]
    grind

/-- Real (`CReal`) evaluation identity for one elimination step `A - (c * x^shift) * B`. -/
theorem evalQPolyReal_sub_mul_shift (a b : FmpqPoly) (c : Rat) (shift : Nat)
    (hfit : shift + b.length ≤ a.length) (x : CReal) :
    evalQPolyReal (qPolySubShift a b c shift) x =
      evalQPolyReal a x - CReal.ofRat c * CReal.pow x shift * evalQPolyReal b x := by
  unfold qPolySubShift
  have h := evalQPolyReal_sub_mul_shift_prefix a b c shift b.length (Nat.le_refl _) hfit x
  rwa [List.take_length] at h

/-- Top-coefficient cancellation for Euclidean division: choosing `c = a[lenA-1] / b[lenB-1]`
with `shift + lenB = lenA` zeros the top entry of `qPolySubShift a b c shift`. -/
theorem qPolySubShift_top_zero (a b : FmpqPoly) {shift : Nat}
    (hbPos : 0 < b.length) (hsum : shift + b.length = a.length)
    (hlc : b[b.length - 1]'(Nat.sub_lt hbPos Nat.zero_lt_one) ≠ 0) :
    let hiA : a.length - 1 < a.length := by omega
    let hiB : b.length - 1 < b.length := Nat.sub_lt hbPos Nat.zero_lt_one
    let c : Rat := (a[a.length - 1]'hiA) / (b[b.length - 1]'hiB)
    (qPolySubShift a b c shift)[a.length - 1]'(by
      unfold qPolySubShift; rw [qPolySubShiftPrefix_length]; exact hiA) = 0 := by
  intro hiA hiB c
  have hEq := qPolySubShiftPrefix_getElem a b c shift b.length (a.length - 1) hiA
  have hcond : shift ≤ a.length - 1 ∧ a.length - 1 < shift + b.length := by omega
  simp only [hcond] at hEq
  have hidx : a.length - 1 - shift = b.length - 1 := by omega
  rw [hidx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiB, Option.getD_some] at hEq
  dsimp only [c] at hEq
  rw [Rat.div_mul_cancel hlc, Rat.sub_self] at hEq
  exact hEq

/-- Strict constructive IVT over `CReal` for `evalQPolyReal`: if `lo < hi` and `P(lo), P(hi)`
have opposite strict signs, then `P` has a real root `r` strictly inside `(lo, hi)`. -/
theorem evalQPolyReal_ivt_bisect (p : FmpqPoly) {lo hi : Rat} (hlt : lo < hi)
    (hOpp : (evalQPoly p lo < 0 ∧ 0 < evalQPoly p hi) ∨
            (0 < evalQPoly p lo ∧ evalQPoly p hi < 0)) :
    ∃ r : CReal, CReal.ofRat lo < r ∧ r < CReal.ofRat hi ∧ evalQPolyReal p r = 0 := by
  rcases hOpp with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
  · obtain ⟨r, hlr, hrh, hroot⟩ :=
      poly_ivt_exists_root p hlt (Rat.le_of_lt hlo) (Rat.le_of_lt hhi)
    have hneL : CReal.ofRat lo ≠ r := fun heq => by
      rw [← heq, evalQPolyReal_ofRat] at hroot
      have hz := CReal.ofRat_inj.mp hroot
      grind
    have hneR : r ≠ CReal.ofRat hi := fun heq => by
      rw [heq, evalQPolyReal_ofRat] at hroot
      have hz := CReal.ofRat_inj.mp hroot
      grind
    exact ⟨r, ⟨hlr, hneL⟩, ⟨hrh, hneR⟩, hroot⟩
  · obtain ⟨r, hlr, hrh, hroot⟩ :=
      poly_ivt_exists_root_rev p hlt (Rat.le_of_lt hlo) (Rat.le_of_lt hhi)
    have hneL : CReal.ofRat lo ≠ r := fun heq => by
      rw [← heq, evalQPolyReal_ofRat] at hroot
      have hz := CReal.ofRat_inj.mp hroot
      grind
    have hneR : r ≠ CReal.ofRat hi := fun heq => by
      rw [heq, evalQPolyReal_ofRat] at hroot
      have hz := CReal.ofRat_inj.mp hroot
      grind
    exact ⟨r, ⟨hlr, hneL⟩, ⟨hrh, hneR⟩, hroot⟩

/-- One bisection refinement step on an opposite-sign bracket `(lo, hi)` preserves either
an exact rational root at `mid = (lo + hi) / 2` or an opposite-sign half-bracket. -/
theorem evalQPoly_bisect_step_opp (p : FmpqPoly) {lo hi : Rat} (hlt : lo < hi)
    (hOpp : (evalQPoly p lo < 0 ∧ 0 < evalQPoly p hi) ∨
            (0 < evalQPoly p lo ∧ evalQPoly p hi < 0)) :
    let mid : Rat := (lo + hi) / 2
    lo < mid ∧ mid < hi ∧
    (evalQPoly p mid = 0 → evalQPolyReal p (CReal.ofRat mid) = 0) ∧
    (evalQPoly p mid ≠ 0 →
      let sameAsLo := (evalQPoly p lo < 0 ↔ evalQPoly p mid < 0)
      (sameAsLo →
        (evalQPoly p mid < 0 ∧ 0 < evalQPoly p hi) ∨
        (0 < evalQPoly p mid ∧ evalQPoly p hi < 0)) ∧
      (¬ sameAsLo →
        (evalQPoly p lo < 0 ∧ 0 < evalQPoly p mid) ∨
        (0 < evalQPoly p lo ∧ evalQPoly p mid < 0))) := by
  intro mid
  refine ⟨by dsimp only [mid]; grind, by dsimp only [mid]; grind, ?_, ?_⟩
  · intro hm0; rw [evalQPolyReal_ofRat, hm0]; rfl
  · intro hmne
    constructor
    · intro hsame
      rcases hOpp with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
      · exact Or.inl ⟨hsame.mp hlo, hhi⟩
      · have hnotlo : ¬ evalQPoly p lo < 0 := by grind
        have hnotm : ¬ evalQPoly p mid < 0 := fun h => hnotlo (hsame.mpr h)
        exact Or.inr ⟨by grind, hhi⟩
    · intro hdiff
      rcases hOpp with ⟨hlo, _⟩ | ⟨hlo, _⟩
      · have hnotm : ¬ evalQPoly p mid < 0 := fun hm => hdiff ⟨fun _ => hm, fun _ => hlo⟩
        exact Or.inl ⟨hlo, by grind⟩
      · have hnotlo : ¬ evalQPoly p lo < 0 := by grind
        have hm : evalQPoly p mid < 0 := by
          apply Classical.byContradiction; intro hnotm
          exact hdiff ⟨fun h => absurd h hnotlo, fun h => absurd h hnotm⟩
        exact Or.inr ⟨hlo, hm⟩

#assert_std3 biDenotes_two
#assert_std3 biDenotes_neg_one
#assert_std3 biDenotes_eq_biZero_iff
#assert_std3 biDenotes_eq_biOne_iff
#assert_std3 bigRat_atRat_num_zero_iff
#assert_std3 bigRat_ofRat_num_lt_zero_iff
#assert_std3 bigRat_ofRat_num_nonneg_iff
#assert_std3 bigRat_ofRat_num_pos_iff
#assert_std3 bigRat_at_eq_atRat
#assert_std3 bigRat_atRat_eq_at
#assert_std3 bigRat_atRat_load_words
#assert_std3 bigRat_atRat_copy
#assert_std3 bigRat_atRat_overwrite_copy
#assert_std3 bigRat_slot_write_zero
#assert_std3 bigRat_slot_write_one
#assert_std3 bigRat_slot_write_two
#assert_std3 bigRat_slot_write_neg_one
#assert_std3 bigRatArrayAt_mono
#assert_std3 csPoolMono_sep
#assert_std3 csScrub2
#assert_std3 csScrub4
#assert_std3 csScrub6
#assert_std3 csScrub8
#assert_std3 csScrub14
#assert_std3 bigRatSlotsAt_2
#assert_std3 bigRatSlotsAt_4
#assert_std3 bigRatSlotsAt_6
#assert_std3 bigRatSlotsAt_8
#assert_std3 bigRatSlotsAt_14
#assert_std3 cs_ptr_add_mul16
#assert_std3 cs_ptr_add16_mul
#assert_std3 cs_ptr_add_mul16_nat
#assert_std3 cs_ptr_add_mul16_add
#assert_std3 cs_bigRatSlotsAt_add
#assert_std3 cs_bigRatArrayAt_append
#assert_std3 cs_bigRatArrayAt_snoc
#assert_std3 cs_bigRatArrayAt_split_at
#assert_std3 cs_bigRatArrayAt_to_slotsAt
#assert_std3 cs_bigRatArrayAt_to_slotsAt_sep
#assert_std3 cs_bigRatArrayAt_focus
#assert_std3 cs_bigRatArrayAt_unfocus
#assert_std3 cs_bigRatArrayAt_focus2
#assert_std3 cs_bigRatArrayAt_unfocus2
#assert_std3 cs_bigRatArrayAt_load_words
#assert_std3 cs_bigRatSlotsAt_focus
#assert_std3 cs_bigRatSlotsAt_split_head
#assert_std3 cs_bigRatArrayAt_advance
#assert_std3 bigRatBinPre_dup
#assert_std3 bigRatBinPost_dup
#assert_std3 bigRatBinFail_dup
#assert_std3 bigRatBinPre_self
#assert_std3 bigRatBinPost_self
#assert_std3 bigRatBinFail_self
#assert_std3 wp_call_nz_expr
#assert_std3 wp_br_add_bin
#assert_std3 wp_br_sub_bin
#assert_std3 wp_br_mul_bin
#assert_std3 wp_br_div_bin
#assert_std3 wp_br_add_atRat
#assert_std3 wp_br_add_atRat_l
#assert_std3 wp_br_add_atRat_r
#assert_std3 wp_br_add_atRat_dup
#assert_std3 wp_br_add_atRat_self
#assert_std3 wp_br_sub_atRat
#assert_std3 wp_br_sub_atRat_l
#assert_std3 wp_br_sub_atRat_r
#assert_std3 wp_br_sub_atRat_dup
#assert_std3 wp_br_sub_atRat_self
#assert_std3 wp_br_mul_atRat
#assert_std3 wp_br_mul_atRat_l
#assert_std3 wp_br_mul_atRat_r
#assert_std3 wp_br_mul_atRat_dup
#assert_std3 wp_br_mul_atRat_self
#assert_std3 wp_br_div_atRat
#assert_std3 wp_br_div_atRat_l
#assert_std3 wp_br_div_atRat_r
#assert_std3 wp_br_div_atRat_dup
#assert_std3 wp_br_div_atRat_self
#assert_std3 wp_br_from_i64_atRat
#assert_std3 wp_bi_is_neg_rat
#assert_std3 wp_load_bi_is_neg_rat
#assert_std3 evalQPoly_drop_len
#assert_std3 evalQPoly_drop_zero
#assert_std3 evalQPoly_drop_step
#assert_std3 evalQPoly_horner_step
#assert_std3 evalQPoly_drop_last
#assert_std3 evalQPoly_append
#assert_std3 evalQPoly_append_zero
#assert_std3 evalQPoly_append_replicate_zero
#assert_std3 evalQPoly_take_of_last_zero
#assert_std3 evalQPoly_set
#assert_std3 evalQPoly_neg_list
#assert_std3 evalQPolyReal_neg_list
#assert_std3 evalQPoly_scale_list
#assert_std3 qPolySubShiftPrefix_length
#assert_std3 qPolySubShiftPrefix_getElem
#assert_std3 qPolySubShiftPrefix_step
#assert_std3 evalQPoly_sub_mul_shift_prefix
#assert_std3 evalQPoly_sub_mul_shift
#assert_std3 evalQPoly_sub_mul_shift_mod
#assert_std3 evalQPolyReal_sub_mul_shift
#assert_std3 qPolySubShift_top_zero
#assert_std3 evalQPolyReal_ivt_bisect
#assert_std3 evalQPoly_bisect_step_opp

end

end LeanQbe.T.Examples.BRep.Query.Proofs
