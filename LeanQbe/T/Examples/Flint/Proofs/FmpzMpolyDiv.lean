/-
Copyright (c) 2026 LeanQbe Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanQbe Contributors
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpzMpoly
public import LeanQbe.T.Examples.Flint.Spec.FmpzMpolyFull
import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Flint.Proofs.PolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMath
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyHeap
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolySortHelpers
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyBin
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyRing
import LeanQbe.T.Examples.Flint.Proofs.FmpzMpolyMul
import LeanQbe.T.Std.BigNum.Proofs.BigIntMath
import LeanQbe.T.Std.BigNum.Proofs.BigRatMath

/-!
# FLINT `fmpz_mpoly`: Exact Division & Univariate PRS GCD WP Proofs (`28`, `31`)

Weakest-precondition proofs (`<= std3`, `0` `sorry`, `set_option framecalc.check true`) for:
* `28` `fmpz_mpoly_divexact` — aliasing-safe exact division verifying `Qp * B = A` with strict
  `mpolyLeadMeasure` termination.
* `31` `fmpz_mpoly_gcd_univar` — univariate primitive PRS GCD candidate with positive leading
  coefficient and strict degree-measure termination.
Also exports reusable multi-temp arena conservation helpers (`OptDom`, `arena_conserves_*`,
`fmpzMpolyBinCapPre_focus_a/b`, `fmpzMpolySlotCapNv_steal_tmp`).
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
open LeanQbe.T.Std.BigNum.Proofs
open LeanQbe.T.Examples.Flint.Ref
open LeanQbe.T.Examples.Flint.Src.FmpzMpoly
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

public section

/-! ## 1. Reusable Multi-Temp Arena, `OptDom`, Focus & Single-Slot Steal Helpers -/

private theorem div_bv64_lt56 {n : Nat} (h : n < 2 ^ 56) : (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans h (by decide))]
private theorem div_8lt64 {n : Nat} (h : n < 2 ^ 56) : 8 * n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_trans (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 8)) (by decide))
private theorem div_row0_le {m n k al nv : Nat} (h1 : m = n) (h2 : m + k = al) (hp : 0 < n) :
    nv ≤ al * nv := by
  have hal1 : 1 ≤ al := Nat.le_trans hp (by rw [← h1, ← h2]; exact Nat.le_add_right m k)
  exact Nat.le_trans (Nat.le_of_eq (Nat.one_mul nv).symm) (Nat.mul_le_mul_right nv hal1)
private theorem div_align8_ge (req : Nat) : req ≤ ((req + 7) / 8) * 8 := by
  have hdm := Nat.div_add_mod (req + 7) 8
  have hlt : (req + 7) % 8 ≤ 7 := Nat.le_of_lt_succ (Nat.mod_lt (req + 7) (by decide))
  rw [Nat.mul_comm] at hdm
  exact Nat.le_of_add_le_add_right
    (Nat.le_trans (Nat.le_of_eq hdm.symm) (Nat.add_le_add_left hlt _))
private theorem div_align8_le64 {nv : Nat} (h4 : 4 * nv < 2 ^ 64) :
    ((4 * nv + 7) / 8) * 8 ≤ 2 ^ 64 := by
  have hnv : nv < 2 ^ 62 := Nat.lt_of_mul_lt_mul_left (a := 4) h4
  have hle : 4 * nv + 7 ≤ 2 ^ 64 + 3 := by
    have h1 : 4 * (nv + 1) ≤ 2 ^ 64 := Nat.mul_le_mul_left 4 hnv
    rw [Nat.mul_add, Nat.mul_one] at h1
    exact Nat.add_le_add_right h1 3
  exact Nat.mul_le_mul_right 8
    (Nat.le_trans (Nat.div_le_div_right hle) (by decide : (2 ^ 64 + 3) / 8 ≤ 2 ^ 61))

theorem arena_conserves_update_left {ar0 ar1 ar2 : ArenaState}
    {d1 d1' dRest : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 (fun _ => False) (fun k => d1 k ∨ dRest k))
    (hC12 : ar1.Conserves ar2 d1 d1') :
    ar0.Conserves ar2 (fun _ => False) (fun k => d1' k ∨ dRest k) := by
  intro k
  have hc01 := hC01 k; have hc12 := hC12 k
  have hd02 := ArenaState.Delta.trans hExt01 hExt12 hwf2 k
  simp only [false_or] at hc01 ⊢
  constructor
  · rintro ((h1' | hR) | hr2)
    · rcases hc12.mp (Or.inl h1') with h1 | hr1 | hd1
      · rcases hc01.mp (Or.inl (Or.inl h1)) with hr0 | hd0
        · exact Or.inl hr0
        · exact Or.inr (hd02.mpr (Or.inl hd0))
      · rcases hc01.mp (Or.inr hr1) with hr0 | hd0
        · exact Or.inl hr0
        · exact Or.inr (hd02.mpr (Or.inl hd0))
      · exact Or.inr (hd02.mpr (Or.inr hd1))
    · rcases hc01.mp (Or.inl (Or.inr hR)) with hr0 | hd0
      · exact Or.inl hr0
      · exact Or.inr (hd02.mpr (Or.inl hd0))
    · rcases hc12.mp (Or.inr hr2) with h1 | hr1 | hd1
      · rcases hc01.mp (Or.inl (Or.inl h1)) with hr0 | hd0
        · exact Or.inl hr0
        · exact Or.inr (hd02.mpr (Or.inl hd0))
      · rcases hc01.mp (Or.inr hr1) with hr0 | hd0
        · exact Or.inl hr0
        · exact Or.inr (hd02.mpr (Or.inl hd0))
      · exact Or.inr (hd02.mpr (Or.inr hd1))
  · rintro (hr0 | hd)
    · rcases hc01.mpr (Or.inl hr0) with (h1 | hR) | hr1
      · rcases hc12.mpr (Or.inl h1) with h1' | hr2
        · exact Or.inl (Or.inl h1')
        · exact Or.inr hr2
      · exact Or.inl (Or.inr hR)
      · rcases hc12.mpr (Or.inr (Or.inl hr1)) with h1' | hr2
        · exact Or.inl (Or.inl h1')
        · exact Or.inr hr2
    · rcases hd02.mp hd with hd0 | hd1
      · rcases hc01.mpr (Or.inr hd0) with (h1 | hR) | hr1
        · rcases hc12.mpr (Or.inl h1) with h1' | hr2
          · exact Or.inl (Or.inl h1')
          · exact Or.inr hr2
        · exact Or.inl (Or.inr hR)
        · rcases hc12.mpr (Or.inr (Or.inl hr1)) with h1' | hr2
          · exact Or.inl (Or.inl h1')
          · exact Or.inr hr2
      · rcases hc12.mpr (Or.inr (Or.inr hd1)) with h1' | hr2
        · exact Or.inl (Or.inl h1')
        · exact Or.inr hr2

theorem arena_conserves_add_temp {ar0 ar1 ar2 : ArenaState}
    {dOld dNew : BitVec 64 → Prop}
    (hExt01 : ar0.Extends ar1) (hExt12 : ar1.Extends ar2) (hwf2 : ar2.Wf)
    (hC01 : ar0.Conserves ar1 (fun _ => False) dOld)
    (hC12 : ar1.Conserves ar2 (fun _ => False) dNew) :
    ar0.Conserves ar2 (fun _ => False) (fun k => dNew k ∨ dOld k) := by
  intro k
  have hc01 := hC01 k; have hc12 := hC12 k
  have hd02 := ArenaState.Delta.trans hExt01 hExt12 hwf2 k
  simp only [false_or] at hc01 hc12 ⊢
  constructor
  · rintro ((hn | ho) | hr2)
    · rcases hc12.mp (Or.inl hn) with hr1 | hd1
      · rcases hc01.mp (Or.inr hr1) with hr0 | hd0
        · exact Or.inl hr0
        · exact Or.inr (hd02.mpr (Or.inl hd0))
      · exact Or.inr (hd02.mpr (Or.inr hd1))
    · rcases hc01.mp (Or.inl ho) with hr0 | hd0
      · exact Or.inl hr0
      · exact Or.inr (hd02.mpr (Or.inl hd0))
    · rcases hc12.mp (Or.inr hr2) with hr1 | hd1
      · rcases hc01.mp (Or.inr hr1) with hr0 | hd0
        · exact Or.inl hr0
        · exact Or.inr (hd02.mpr (Or.inl hd0))
      · exact Or.inr (hd02.mpr (Or.inr hd1))
  · rintro (hr0 | hd)
    · rcases hc01.mpr (Or.inl hr0) with ho | hr1
      · exact Or.inl (Or.inr ho)
      · rcases hc12.mpr (Or.inl hr1) with hn | hr2
        · exact Or.inl (Or.inl hn)
        · exact Or.inr hr2
    · rcases hd02.mp hd with hd0 | hd1
      · rcases hc01.mpr (Or.inr hd0) with ho | hr1
        · exact Or.inl (Or.inr ho)
        · rcases hc12.mpr (Or.inl hr1) with hn | hr2
          · exact Or.inl (Or.inl hn)
          · exact Or.inr hr2
      · rcases hc12.mpr (Or.inr hd1) with hn | hr2
        · exact Or.inl (Or.inl hn)
        · exact Or.inr hr2

theorem arena_conserves_iff {ar0 ar1 : ArenaState} {d1 d2 : BitVec 64 → Prop}
    (hEq : ∀ k, d1 k ↔ d2 k)
    (hC : ar0.Conserves ar1 (fun _ => False) d1) :
    ar0.Conserves ar1 (fun _ => False) d2 := by
  intro k; simpa only [hEq k] using hC k

theorem or_reord5_5 (a b c d e : Prop) : (a ∨ b ∨ c ∨ d ∨ e) ↔ (e ∨ a ∨ b ∨ c ∨ d) := by
  simp only [or_left_comm, or_comm]
theorem or_reord5_4 (a b c d e : Prop) : (a ∨ b ∨ c ∨ d ∨ e) ↔ (d ∨ a ∨ b ∨ c ∨ e) := by
  simp only [or_left_comm]
theorem or_reord5_3 (a b c d e : Prop) : (a ∨ b ∨ c ∨ d ∨ e) ↔ (c ∨ a ∨ b ∨ d ∨ e) := by
  simp only [or_left_comm]
theorem or_reord4_4 (a b c d : Prop) : (a ∨ b ∨ c ∨ d) ↔ (d ∨ a ∨ b ∨ c) := by
  simp only [or_left_comm, or_comm]
theorem or_reord4_3 (a b c d : Prop) : (a ∨ b ∨ c ∨ d) ↔ (c ∨ a ∨ b ∨ d) := by
  simp only [or_left_comm]
theorem or_reord4_2 (a b c d : Prop) : (a ∨ b ∨ c ∨ d) ↔ (b ∨ a ∨ c ∨ d) := by
  simp only [or_left_comm]
theorem or_reord4_swap34 (a b c d : Prop) : (a ∨ b ∨ c ∨ d) ↔ (a ∨ b ∨ d ∨ c) := by
  simp only [or_comm]

theorem fmpzMpolySlotCapNv_atCap_ne {st : PoolState} {p q : BitVec 64} {A : FmpzMpoly}
    {nv alP alQ : Nat} {dP dQ : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolySlotCapNv p nv alP) dP ⋆ WithDom (FmpzMpolyAtCap st q A alQ) dQ ⋆
          R) m) :
    p ≠ q := by
  have h1 : (WithDom (FmpzMpolySlotCapNv p nv alP) dP ⋆
        (WithDom (FmpzMpolyAtCap st q A alQ) dQ ⋆ R)) m := by
    fperm hm
  have h2 := sep_mono (P' := FmpzMpolySlot p)
    (fun _ hw => fmpzMpolySlotCap_to_slot (fmpzMpolySlotCapNv_to_slotCap hw.1)) h1
  have h3 := sep_mono (P' := FmpzMpolyAt st q A) (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
    (by fperm h2 : (WithDom (FmpzMpolyAtCap st q A alQ) dQ ⋆ (FmpzMpolySlot p ⋆ R)) m)
  exact fmpzMpolySlot_at_ne (m := m) (by fperm h3)

theorem fmpzMpolyBinCapPre_self_left {st : PoolState} {p b : BitVec 64} {A B : FmpzMpoly}
    {alA alB : Nat} {dA dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hNe : p ≠ b)
    (hm : (WithDom (FmpzMpolyAtCap st p A alA) dA ⋆ WithDom (FmpzMpolyAtCap st b B alB) dB ⋆ R) m) :
    (FmpzMpolyBinCapPre st p p b A B alA alA alB dA dA dB ⋆ R) m := by
  unfold FmpzMpolyBinCapPre; simp only [hNe, ↓reduceIte]; fperm hm

theorem fmpzMpolyAtCap_withDom_disj_ne {st : PoolState} {p q : BitVec 64} {A B : FmpzMpoly}
    {alP alQ : Nat} {dP dQ : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (WithDom (FmpzMpolyAtCap st p A alP) dP ⋆ WithDom (FmpzMpolyAtCap st q B alQ) dQ ⋆ R) m) :
    p ≠ q := by
  have h1 : (WithDom (FmpzMpolyAtCap st p A alP) dP ⋆
        (WithDom (FmpzMpolyAtCap st q B alQ) dQ ⋆ R)) m := by
    fperm hm
  have h2 := sep_mono (P' := FmpzMpolyAt st p A) (fun _ hw => fmpzMpolyAtCap_to_at hw.1) h1
  have h3 := sep_mono (P' := FmpzMpolyAt st q B) (fun _ hw => fmpzMpolyAtCap_to_at hw.1)
    (by fperm h2 : (WithDom (FmpzMpolyAtCap st q B alQ) dQ ⋆ (FmpzMpolyAt st p A ⋆ R)) m)
  exact fmpzMpolyAt_at_ne (m := m) (by fperm h3)

/-- Optional arena-allocated resource with exact domain `d` (empty iff `p = 0#64`). -/
@[expose] def OptDom (p : BitVec 64) (P : Mem 64 → Prop) (d : BitVec 64 → Prop) : Mem 64 → Prop :=
  if p = 0#64 then (fun m => (∀ k, ¬d k) ∧ emp m) else WithDom P d

theorem optDom_nil {P : Mem 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64} (hm : R m) :
    (OptDom 0#64 P (fun _ => False) ⋆ R) m := by
  unfold OptDom; simp only [↓reduceIte]
  have h : (emp ⋆ R) m := by fperm hm
  exact sep_mono (P' := fun m => (∀ k, ¬False) ∧ emp m) (fun _ he => ⟨fun _ h => h, he⟩) h

theorem optDom_some {p : BitVec 64} {P : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p ≠ 0#64) (hm : (WithDom P d ⋆ R) m) :
    (OptDom p P d ⋆ R) m := by
  unfold OptDom; simp only [hp, ↓reduceIte]; exact hm

theorem optDom_unwrap {p : BitVec 64} {P : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : p ≠ 0#64) (hm : (OptDom p P d ⋆ R) m) :
    (WithDom P d ⋆ R) m := by
  unfold OptDom at hm; simp only [hp, ↓reduceIte] at hm; exact hm

theorem optDom_nil_elim {P : Mem 64 → Prop} {d : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (OptDom 0#64 P d ⋆ R) m) : R m := by
  unfold OptDom at hm; simp only [↓reduceIte] at hm
  have h := sep_mono (P := fun m => (∀ k, ¬d k) ∧ emp m) (P' := emp) (fun _ h => h.2) hm
  fperm h

theorem optDom_to_memDom {p : BitVec 64} {P : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {m : Mem 64} (hm : OptDom p P d m) : MemDom d m := by
  unfold OptDom at hm
  by_cases hp : p = 0#64
  · simp only [hp, ↓reduceIte] at hm
    have he : MemDom (fun _ => False) m := by rw [memDom_empty]; exact hm.2
    rw [memDom_congr (fun k => ⟨fun h => False.elim h, fun hd => False.elim (hm.1 k hd)⟩)] at he
    exact he
  · simp only [hp, ↓reduceIte] at hm; exact hm.2

theorem optDom_sep_to_memDom {p : BitVec 64} {P : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (OptDom p P d ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (P' := MemDom d) (fun _ h => optDom_to_memDom h) hm

theorem withDom_sep_to_memDom {P : Mem 64 → Prop} {d : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (WithDom P d ⋆ R) m) : (MemDom d ⋆ R) m :=
  sep_mono (P' := MemDom d) (fun _ h => h.2) hm

theorem fmpzMpolyBufAt_zero_to_atCap {st : PoolState} {p : BitVec 64} {nv : Nat}
    {cs : List (BitVec 64)} {es : List (BitVec 32)} {m : Mem 64}
    (hm : FmpzMpolyBufAt p nv 0 cs es m) :
    FmpzMpolyAtCap st p (mpolyZero nv) cs.length m := by
  rcases hm with ⟨cPtr, ePtr, _, hcsLt, hnvLt, hesLen, hcells⟩
  refine ⟨⟨(fun _ h => by cases h), trivial⟩,
    ⟨cPtr, ePtr, [], cs, es, (fun _ h => by cases h), (fun _ h => by cases h),
     hnvLt, rfl, by simp, hcsLt, by rw [hesLen]; rfl, trivial, ?_⟩⟩
  simp only [mpolyZero, List.length_nil, List.nil_append, mpolyEncodeExps_nil]
  exact hcells

/-- Call-site combinator for `fmpz_mpoly_alloc_temp` unifying `0` and non-`0` into `OptDom`
with `FmpzMpolySlotCapNv ret nv.toNat al`. -/
theorem fmpzMpolyAllocTempSpec_opt {ar : ArenaState} {arena cap nv : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : ar.Wf) (hm : (FlintArenaAt arena ar ⋆ R) m)
    (hCont : ∀ (ret : BitVec 64) (ar' : ArenaState) (d : BitVec 64 → Prop) (al : Nat) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' (fun _ => False) d →
      (FlintArenaAt arena ar' ⋆ OptDom ret (FmpzMpolySlotCapNv ret nv.toNat al) d ⋆ R) m' →
      Q (ret, ()) m') :
    fmpzMpolyAllocTempSpec (arena, cap, nv, ()) m Q X := by
  refine ⟨ar, R, hwf, hm, fun ret ar' d cs es m' hwf' hExt' =>
    ⟨fun h0 hc hm' => ?_, fun hnz _ _ hc hm' => ?_⟩⟩
  · subst h0
    have h := optDom_nil (P := FmpzMpolySlotCapNv 0#64 nv.toNat 0) hm'
    exact hCont 0#64 ar' (fun _ => False) 0 m' hwf' hExt' hc (by fperm h)
  · have hSl : (WithDom (FmpzMpolySlotCapNv ret nv.toNat cs.length) d ⋆
        (FlintArenaAt arena ar' ⋆ R)) m' :=
      sep_mono (P := WithDom (FmpzMpolyBufAt ret nv.toNat 0 cs es) d)
        (P' := WithDom (FmpzMpolySlotCapNv ret nv.toNat cs.length) d)
        (fun _ hw => ⟨⟨0, cs, es, rfl, hw.1⟩, hw.2⟩)
        (by fperm hm')
    exact hCont ret ar' d cs.length m' hwf' hExt' hc
      (by have h := optDom_some hnz hSl; fperm h)

/-- Call-site combinator for `fmpz_mpoly_alloc_temp` unifying `0` and non-`0` into `OptDom`
with `FmpzMpolyAtCap st ret (mpolyZero nv.toNat) al`. -/
theorem fmpzMpolyAllocTempSpec_zero_opt {st : PoolState} {ar : ArenaState}
    {arena cap nv : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : ar.Wf) (hm : (FlintArenaAt arena ar ⋆ R) m)
    (hCont : ∀ (ret : BitVec 64) (ar' : ArenaState) (d : BitVec 64 → Prop) (al : Nat) (m' : Mem 64),
      ar'.Wf → ar.Extends ar' → ar.Conserves ar' (fun _ => False) d →
      (FlintArenaAt arena ar' ⋆ OptDom ret (FmpzMpolyAtCap st ret (mpolyZero nv.toNat) al) d ⋆
        R) m' →
      Q (ret, ()) m') :
    fmpzMpolyAllocTempSpec (arena, cap, nv, ()) m Q X := by
  refine ⟨ar, R, hwf, hm, fun ret ar' d cs es m' hwf' hExt' =>
    ⟨fun h0 hc hm' => ?_, fun hnz _ _ hc hm' => ?_⟩⟩
  · subst h0
    have h := optDom_nil (P := FmpzMpolyAtCap st 0#64 (mpolyZero nv.toNat) 0) hm'
    exact hCont 0#64 ar' (fun _ => False) 0 m' hwf' hExt' hc (by fperm h)
  · have hAt : (WithDom (FmpzMpolyAtCap st ret (mpolyZero nv.toNat) cs.length) d ⋆
        (FlintArenaAt arena ar' ⋆ R)) m' :=
      sep_mono (P := WithDom (FmpzMpolyBufAt ret nv.toNat 0 cs es) d)
        (P' := WithDom (FmpzMpolyAtCap st ret (mpolyZero nv.toNat) cs.length) d)
        (fun _ hw => ⟨fmpzMpolyBufAt_zero_to_atCap hw.1, hw.2⟩)
        (by fperm hm')
    exact hCont ret ar' d cs.length m' hwf' hExt' hc
      (by have h := optDom_some hnz hAt; fperm h)

/-- Focus `aPtr` inside `FmpzMpolyBinCapPre` with a `PoolState`-monotone restorer. -/
theorem fmpzMpolyBinCapPre_focus_a {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    ∃ (alA' : Nat) (dA' : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (WithDom (FmpzMpolyAtCap st aPtr A alA') dA' ⋆ F st ⋆ R) m ∧
      ∀ (st' : PoolState) (m' : Mem 64) (R' : Mem 64 → Prop),
        st.Extends st' →
        (WithDom (FmpzMpolyAtCap st' aPtr A alA') dA' ⋆ F st' ⋆ R') m' →
        (FmpzMpolyBinCapPre st' resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R') m' :=
          by
  unfold FmpzMpolyBinCapPre at hm
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt⟩, hR⟩
      have h0 : (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hR⟩
      refine ⟨allocRes, dRes, fun _ => emp, by dsimp only; fperm h0,
        fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'
      unfold FmpzMpolyBinCapPre; simp only [↓reduceIte]
      rcases sep_iff.mp (by fperm hm' :
          (WithDom (FmpzMpolyAtCap st' resPtr A allocRes) dRes ⋆ R') m') with ⟨mA, mB, hu', hd', h1,
            h2⟩
      exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨hAB, h1⟩, h2⟩
    · simp only [hrb, ↓reduceIte] at hm
      refine ⟨allocRes, dRes, fun st' => WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB,
        by dsimp only; fperm hm, fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hrb, ↓reduceIte]; fperm hm'
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm
      refine ⟨allocA, dA, fun st' => WithDom (FmpzMpolyAtCap st' resPtr B allocRes) dRes,
        by dsimp only; fperm hm, fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hra, ↓reduceIte]; fperm hm'
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hRest⟩, hR⟩
        refine ⟨allocA, dA, fun _ => WithDom (FmpzMpolySlotCap resPtr allocRes) dRes,
          by dsimp only; have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩; fperm h0,
          fun st' m' R' _ hm' => ?_⟩
        dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hra, ↓reduceIte]
        rcases sep_iff.mp (by fperm hm' :
            ((WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
              WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA) ⋆ R') m') with ⟨mA, mB, hu', hd', h1,
                h2⟩
        exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨hAB, h1⟩, h2⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm
        refine ⟨allocA, dA, fun st' =>
            WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            WithDom (FmpzMpolyAtCap st' bPtr B allocB) dB,
          by dsimp only; fperm hm, fun st' m' R' _ hm' => ?_⟩
        dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hra, hrb, hab, ↓reduceIte];
        fperm hm'

/-- Focus `bPtr` inside `FmpzMpolyBinCapPre` with a `PoolState`-monotone restorer. -/
theorem fmpzMpolyBinCapPre_focus_b {st : PoolState} {resPtr aPtr bPtr : BitVec 64}
    {A B : FmpzMpoly} {allocRes allocA allocB : Nat} {dRes dA dB : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpzMpolyBinCapPre st resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R) m) :
    ∃ (alB' : Nat) (dB' : BitVec 64 → Prop) (F : PoolState → Mem 64 → Prop),
      (WithDom (FmpzMpolyAtCap st bPtr B alB') dB' ⋆ F st ⋆ R) m ∧
      (∀ (st1 st2 : PoolState) (m1 : Mem 64), st1.Extends st2 → F st1 m1 → F st2 m1) ∧
      ∀ (st' : PoolState) (m' : Mem 64) (R' : Mem 64 → Prop),
        st.Extends st' →
        (WithDom (FmpzMpolyAtCap st' bPtr B alB') dB' ⋆ F st' ⋆ R') m' →
        (FmpzMpolyBinCapPre st' resPtr aPtr bPtr A B allocRes allocA allocB dRes dA dB ⋆ R') m' :=
          by
  unfold FmpzMpolyBinCapPre at hm
  by_cases hra : resPtr = aPtr
  · subst hra; by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [↓reduceIte] at hm
      rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hAt⟩, hR⟩
      subst hAB
      have h0 : (WithDom (FmpzMpolyAtCap st resPtr A allocRes) dRes ⋆ R) m :=
        sep_iff.mpr ⟨m1, m2, hu, hd, hAt, hR⟩
      refine ⟨allocRes, dRes, fun _ => emp, by dsimp only; fperm h0,
        fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [↓reduceIte]
      rcases sep_iff.mp (by fperm hm' :
          (WithDom (FmpzMpolyAtCap st' resPtr A allocRes) dRes ⋆ R') m') with ⟨mA, mB, hu', hd', h1,
            h2⟩
      exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨trivial, h1⟩, h2⟩
    · simp only [hrb, ↓reduceIte] at hm
      refine ⟨allocB, dB, fun st' => WithDom (FmpzMpolyAtCap st' resPtr A allocRes) dRes,
        by dsimp only; fperm hm,
        fun _ _ _ hExt h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩,
        fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hrb, ↓reduceIte]; fperm hm'
  · by_cases hrb : resPtr = bPtr
    · subst hrb; simp only [hra, ↓reduceIte] at hm
      refine ⟨allocRes, dRes, fun st' => WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA,
        by dsimp only; fperm hm,
        fun _ _ _ hExt h => ⟨FmpzMpolyAtCap.mono hExt h.1, h.2⟩,
        fun st' m' R' _ hm' => ?_⟩
      dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hra, ↓reduceIte]; fperm hm'
    · by_cases hab : aPtr = bPtr
      · subst hab; simp only [hra, ↓reduceIte] at hm
        rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨hAB, hRest⟩, hR⟩
        subst hAB
        refine ⟨allocA, dA, fun _ => WithDom (FmpzMpolySlotCap resPtr allocRes) dRes,
          by dsimp only; have h0 := sep_iff.mpr ⟨m1, m2, hu, hd, hRest, hR⟩; fperm h0,
          fun _ _ _ _ h => h, fun st' m' R' _ hm' => ?_⟩
        dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hra, ↓reduceIte]
        rcases sep_iff.mp (by fperm hm' :
            ((WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
              WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA) ⋆ R') m') with ⟨mA, mB, hu', hd', h1,
                h2⟩
        exact sep_iff.mpr ⟨mA, mB, hu', hd', ⟨trivial, h1⟩, h2⟩
      · simp only [hra, hrb, hab, ↓reduceIte] at hm
        refine ⟨allocB, dB, fun st' =>
            WithDom (FmpzMpolySlotCap resPtr allocRes) dRes ⋆
            WithDom (FmpzMpolyAtCap st' aPtr A allocA) dA,
          by dsimp only; fperm hm,
          fun _ _ m1 hExt h => by
            dsimp only at h ⊢
            have h1 := sep_mono (P' := WithDom (FmpzMpolyAtCap _ aPtr A allocA) dA)
              (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt hw.1, hw.2⟩)
              (by fperm h : (WithDom (FmpzMpolyAtCap _ aPtr A allocA) dA ⋆
                WithDom (FmpzMpolySlotCap resPtr allocRes) dRes) m1)
            fperm h1,
          fun st' m' R' _ hm' => ?_⟩
        dsimp only at hm'; unfold FmpzMpolyBinCapPre; simp only [hra, hrb, hab, ↓reduceIte];
        fperm hm'

/-- Single-slot version of `fmpzMpolyBinCap_steal_tmp` for `gcd_univar` and `divrem_ideal_monic`. -/
theorem fmpzMpolySlotCapNv_steal_tmp {arena resPtr tmpPtr : BitVec 64}
    {st' : PoolState} {ar arF : ArenaState} {Res : FmpzMpoly}
    {nvRes allocRes allocT : Nat} {dRes dTmp dDead : BitVec 64 → Prop}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwfF : arF.Wf) (hExtF : ar.clearRetired.Extends arF)
    (hConsF : ar.clearRetired.Conserves arF (fun _ => False) (fun k => dTmp k ∨ dDead k))
    (hm : (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
      WithDom (FmpzMpolyAtCap st' tmpPtr Res allocT) dTmp ⋆
      WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆ R) m) :
    ∃ (cT eT : BitVec 64) (ar' : ArenaState) (dRes' : BitVec 64 → Prop),
      let m1 := storeMem m i64 resPtr cT
      let m2 := storeMem m1 i64 (resPtr + 8#64) eT
      let m3 := storeMem m2 i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length)
      let m4 := storeMem m3 i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT)
      let m5 := storeMem m4 i64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
      loadVal m i64 tmpPtr = some cT ∧
      loadVal m1 i64 (tmpPtr + 8#64) = some eT ∧
      loadVal m2 i64 (tmpPtr + 16#64) = some (BitVec.ofNat 64 Res.terms.length) ∧
      loadVal m3 i64 (tmpPtr + 24#64) = some (BitVec.ofNat 64 allocT) ∧
      loadVal m4 i64 (tmpPtr + 32#64) = some (BitVec.ofNat 64 Res.nvars) ∧
      storeOk m i64 resPtr ∧ storeOk m1 i64 (resPtr + 8#64) ∧
      storeOk m2 i64 (resPtr + 16#64) ∧ storeOk m3 i64 (resPtr + 24#64) ∧
      storeOk m4 i64 (resPtr + 32#64) ∧
      ar'.Wf ∧ ar.Extends ar' ∧ ar.Conserves ar' dRes dRes' ∧
      (FlintArenaAt arena ar' ⋆ WithDom (FmpzMpolyAtCap st' resPtr Res allocT) dRes' ⋆ R) m5 := by
  have hcanT : mpolyIsCanonical Res := by
    rcases sep_iff.mp (by fperm hm :
        (WithDom (FmpzMpolyAtCap st' tmpPtr Res allocT) dTmp ⋆ _) m) with ⟨_, _, _, _, ⟨ha, _⟩, _⟩
    exact ha.1
  obtain ⟨cT, eT, hsT, cTailT, eTailT, _, hu32T, hnvTLt, hlenT, halT, hltT, hetT, _, hdenT,
      hDT, hflatT⟩ := fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
    (by fperm hm : (WithDom (FmpzMpolyAtCap st' tmpPtr Res allocT) dTmp ⋆ _) m))
  have hBufR : ∃ nR csR esR, csR.length = allocRes ∧
      (WithDom (FmpzMpolyBufAt resPtr nvRes nR csR esR) dRes ⋆
       (cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
        cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
        cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
        cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
        array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
        FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ R)) m := by
    rcases sep_iff.mp (by fperm hflatT :
        (WithDom (FmpzMpolySlotCapNv resPtr nvRes allocRes) dRes ⋆
         (cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
          cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
          cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
          cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
          array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
          FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆ R)) m)
      with ⟨m1, m2, hu, hd, ⟨⟨nR, csR, esR, hlR, hbR⟩, hdR⟩, hr⟩
    exact ⟨nR, csR, esR, hlR, sep_iff.mpr ⟨m1, m2, hu, hd, ⟨hbR, hdR⟩, hr⟩⟩
  obtain ⟨nR, csR, esR, _, hmBufR⟩ := hBufR
  obtain ⟨cR, eR, _, hcsRLt, _, hesRLen, hesRBytesLt, hDR, hflatAll⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBufR
  have hld0 : loadVal m i64 tmpPtr = some cT := loadVal_cell64 (by fperm hflatAll)
  obtain ⟨hs0, hm1⟩ := store_cell64 (m := m) cT
    (by fperm hflatAll : (cell64 resPtr cR ⋆ _) m)
  have hld1 : loadVal (storeMem m i64 resPtr cT) i64 (tmpPtr + 8#64) = some eT :=
    loadVal_cell64 (by fperm hm1)
  obtain ⟨hs1, hm2⟩ := store_cell64 (m := storeMem m i64 resPtr cT) eT
    (by fperm hm1 : (cell64 (resPtr + 8#64) eR ⋆ _) _)
  have hld2 : loadVal (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (tmpPtr + 16#64) = some (BitVec.ofNat 64 Res.terms.length) :=
    loadVal_cell64 (by fperm hm2)
  obtain ⟨hs2, hm3⟩ :=
    store_cell64 (m := storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
    (BitVec.ofNat 64 Res.terms.length)
    (by fperm hm2 : (cell64 (resPtr + 16#64) (BitVec.ofNat 64 nR) ⋆ _) _)
  have hld3 : loadVal (storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (tmpPtr + 24#64) = some (BitVec.ofNat 64 allocT) :=
    loadVal_cell64 (by fperm hm3)
  obtain ⟨hs3, hm4⟩ := store_cell64
    (m := storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
    (BitVec.ofNat 64 allocT)
    (by fperm hm3 : (cell64 (resPtr + 24#64) (BitVec.ofNat 64 csR.length) ⋆ _) _)
  have hld4 :
    loadVal (storeMem (storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT))
      i64 (tmpPtr + 32#64) = some (BitVec.ofNat 64 Res.nvars) :=
    loadVal_cell64 (by fperm hm4)
  obtain ⟨hs4, hm5⟩ := store_cell64
    (m := storeMem (storeMem (storeMem (storeMem m i64 resPtr cT) i64 (resPtr + 8#64) eT)
      i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
      i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT))
    (BitVec.ofNat 64 Res.nvars)
    (by fperm hm4 : (cell64 (resPtr + 32#64) (BitVec.ofNat 64 nvRes) ⋆ _) _)
  let m5 := storeMem (storeMem (storeMem (storeMem (storeMem m i64 resPtr cT)
    i64 (resPtr + 8#64) eT) i64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length))
    i64 (resPtr + 24#64) (BitVec.ofNat 64 allocT)) i64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars)
  have hTmpReg : (region tmpPtr 40 ⋆
      (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
       array64 cR csR ⋆ array (t := i32) eR esR ⋆
       cell64 resPtr cT ⋆ cell64 (resPtr + 8#64) eT ⋆
       cell64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
       cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
       cell64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
       array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
       R)) m5 := by
    have hHdr0 : ((cell64 tmpPtr cT ⋆ cell64 (tmpPtr + 8#64) eT ⋆
        cell64 (tmpPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
        cell64 (tmpPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
        cell64 (tmpPtr + 32#64) (BitVec.ofNat 64 Res.nvars)) ⋆
        (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ MemDom dDead ⋆
         array64 cR csR ⋆ array (t := i32) eR esR ⋆
         cell64 resPtr cT ⋆ cell64 (resPtr + 8#64) eT ⋆
         cell64 (resPtr + 16#64) (BitVec.ofNat 64 Res.terms.length) ⋆
         cell64 (resPtr + 24#64) (BitVec.ofNat 64 allocT) ⋆
         cell64 (resPtr + 32#64) (BitVec.ofNat 64 Res.nvars) ⋆
         array64 cT (hsT ++ cTailT) ⋆ array (t := i32) eT (mpolyEncodeExps Res.terms ++ eTailT) ⋆
         R)) m5 := by dsimp only [m5]; fperm hm5
    exact sep_mono (fun _ hh => fmpzMpolyHdr_to_region hh) hHdr0
  have hAbs0 := arena_absorb_memDom (by fperm hTmpReg :
    (FlintArenaAt arena arF ⋆ MemDom ar.retired ⋆ _) m5)
  have hAbs1 := arena_absorb_memDom (by fperm hAbs0 :
    (FlintArenaAt arena _ ⋆ MemDom dDead ⋆ _) m5)
  have hAbs2 := arena_absorb_region (by decide : 40 ≤ 2 ^ 64) (by fperm hAbs1 :
    (FlintArenaAt arena _ ⋆ region tmpPtr 40 ⋆ _) m5)
  have hAbs3 :=
    arena_absorb_array64 (div_8lt64 hcsRLt) (fperm% hAbs2 :
    (FlintArenaAt arena _ ⋆ array64 cR csR ⋆ _) m5)
  have hAbs4 := arena_absorb_array32 (Nat.le_of_lt hesRBytesLt) (by fperm hAbs3 :
    (FlintArenaAt arena _ ⋆ array (t := i32) eR esR ⋆ _) m5)
  let ar' := ((((arF.retire ar.retired).retire dDead).retire (inRange tmpPtr 40)).retire
    (inRange cR (8 * csR.length))).retire (inRange eR (4 * esR.length))
  let dRes' : BitVec 64 → Prop :=
    fun k =>
      inRange resPtr 40 k ∨ inRange cT (8 * allocT) k ∨ inRange eT (4 * (allocT * Res.nvars)) k
  have hwf' : ar'.Wf :=
    ArenaState.Wf.retire (ArenaState.Wf.retire (ArenaState.Wf.retire
      (ArenaState.Wf.retire (ArenaState.Wf.retire hwfF))))
  have hExt' : ar.Extends ar' := by
    refine ⟨hExtF.1, hExtF.2.1, hExtF.2.2.1, fun k hk => ?_⟩
    dsimp only [ar', ArenaState.retire]; exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hk))))
  have hCons' : ar.Conserves ar' dRes dRes' := by
    intro k
    have hcF := hConsF k; have hdT := hDT k; have hdR := hDR k
    dsimp only [ar', dRes', ArenaState.clearRetired, ArenaState.retire, ArenaState.Delta] at hcF ⊢
    rw [hesRLen] at hdR ⊢; grind
  have hpack : (WithDom (FmpzMpolyAtCap st' resPtr Res allocT) dRes' ⋆
      (FlintArenaAt arena ar' ⋆ R)) m5 :=
    fmpzMpolyAtCap_withDom_pack (p := resPtr) (cPtr := cT) (ePtr := eT)
      (hs := hsT) (cTail := cTailT) (eTail := eTailT) hcanT hu32T hnvTLt hlenT halT hltT hetT
      hdenT (fun _ => Iff.rfl) (by fperm hAbs4)
  refine ⟨cT, eT, ar', dRes', hld0, hld1, hld2, hld3, hld4, hs0, hs1, hs2, hs3, hs4,
    hwf', hExt', hCons', ?_⟩
  dsimp only [m5] at hpack; fperm hpack

/-! ## 2. Pure Math Helpers for `divexact` & `gcd_univar` -/

private theorem mpolyExpAdd_comm_eq {e1 e2 : MpolyExp} :
    mpolyExpAdd e1 e2 = mpolyExpAdd e2 e1 := mpolyExpAdd_comm e1 e2

private theorem mpolyMulTerm_lead {B : FmpzMpoly} {b0 : MpolyTerm} {bRest : List MpolyTerm}
    {qc : Int} {qexp : MpolyExp}
    (hcanB : mpolyIsCanonical B) (hB : B.terms = b0 :: bRest)
    (hqc : qc ≠ 0) (hqe : qexp.length = B.nvars) :
    (mpolyMulTermSpec B qc qexp).terms =
      ⟨b0.coeff * qc, mpolyExpAdd b0.exp qexp⟩ ::
        (bRest.map fun t => ⟨t.coeff * qc, mpolyExpAdd t.exp qexp⟩) := by
  have h := mpolyMulTerm_direct hcanB hqc hqe
  change (mpolyMulTerm B qc qexp).terms = _
  rw [h, hB]; rfl

private theorem mpolyDivexact_step {A B Rem Qp : FmpzMpoly}
    {r0 b0 : MpolyTerm} {rRest bRest : List MpolyTerm} {qc : Int} {qexp : MpolyExp}
    (hnvEq : A.nvars = B.nvars) (hRemNv : Rem.nvars = A.nvars) (hQpNv : Qp.nvars = A.nvars)
    (hcanB : mpolyIsCanonical B) (hcanRem : mpolyIsCanonical Rem) (hcanQp : mpolyIsCanonical Qp)
    (_hu32B : mpolyExpsU32 B.terms) (hu32Rem : mpolyExpsU32 Rem.terms)
    (hRem : Rem.terms = r0 :: rRest) (hB : B.terms = b0 :: bRest)
    (hdiv : mpolyExpDivides r0.exp b0.exp = true)
    (hqexp : qexp = mpolyExpSub r0.exp b0.exp)
    (hcoef : b0.coeff * qc = r0.coeff)
    (hInvEq : mpolyAdd (mpolyMul Qp B) Rem = A)
    (hOrder : ∀ t ∈ Qp.terms, ∀ r ∈ Rem.terms,
      mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt) :
    let Qp' : FmpzMpoly := ⟨A.nvars, Qp.terms ++ [⟨qc, qexp⟩]⟩
    let Prod : FmpzMpoly := mpolyMulTermSpec B qc qexp
    let Rem' : FmpzMpoly := mpolySub Rem Prod
    qc ≠ 0 ∧ qexp.length = A.nvars ∧ mpolyExpU32 qexp ∧
    mpolyIsCanonical Qp' ∧
    mpolyAdd (mpolyMul Qp' B) Rem' = A ∧
    (∀ t ∈ Qp'.terms, ∀ r ∈ Rem'.terms,
      mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt) ∧
    (mpolyExpsU32 Prod.terms → mpolyLeadMeasure Rem' < mpolyLeadMeasure Rem) := by
  have hr0Mem : r0 ∈ Rem.terms := by rw [hRem]; exact List.mem_cons_self ..
  have hb0Mem : b0 ∈ B.terms := by rw [hB]; exact List.mem_cons_self ..
  have hr0Nz : r0.coeff ≠ 0 := (hcanRem.1 r0 hr0Mem).1
  have hr0Len : r0.exp.length = A.nvars := (hcanRem.1 r0 hr0Mem).2.trans hRemNv
  have hb0Len : b0.exp.length = B.nvars := (hcanB.1 b0 hb0Mem).2
  have hqcNz : qc ≠ 0 := fun h => hr0Nz (by rw [← hcoef, h, Int.mul_zero])
  have hqeLen : qexp.length = A.nvars := by
    rw [hqexp, mpolyExpSub_length _ _ (hr0Len.trans (hnvEq.trans hb0Len.symm)), hr0Len]
  have hqeU32 : mpolyExpU32 qexp := by
    rw [hqexp]; exact mpolyExpSub_u32 (hu32Rem r0 hr0Mem)
  have haddCancel : mpolyExpAdd qexp b0.exp = r0.exp := by
    rw [hqexp]; exact mpolyExpAdd_sub_cancel hdiv
  have haddCancel' : mpolyExpAdd b0.exp qexp = r0.exp := by
    rw [mpolyExpAdd_comm]; exact haddCancel
  let tNew : MpolyTerm := ⟨qc, qexp⟩
  let Qp' : FmpzMpoly := ⟨A.nvars, Qp.terms ++ [tNew]⟩
  have hcanQp' : mpolyIsCanonical Qp' := by
    have hQpEq : Qp = ⟨A.nvars, Qp.terms⟩ := by cases Qp; simp at hQpNv; subst hQpNv; rfl
    have hcanQp0 : mpolyIsCanonical ⟨A.nvars, Qp.terms⟩ := by rwa [← hQpEq]
    refine mpolyIsCanonical_append_term hcanQp0 hqcNz hqeLen (fun hne => ?_)
    have hlastIdx : Qp.terms.length - 1 < Qp.terms.length :=
      Nat.sub_lt (list_length_pos_of_ne_nil hne) Nat.zero_lt_one
    have hlastMem : Qp.terms[Qp.terms.length - 1]'hlastIdx ∈ Qp.terms := List.getElem_mem _
    have hgt := hOrder _ hlastMem r0 hr0Mem
    rw [← haddCancel] at hgt
    have hlastLen : (Qp.terms[Qp.terms.length - 1]'hlastIdx).exp.length = b0.exp.length :=
      (hcanQp0.1 _ hlastMem).2.trans (hnvEq.trans hb0Len.symm)
    rwa [mpolyExpCmp_add_right hlastLen (hqeLen.trans (hnvEq.trans hb0Len.symm))] at hgt
  let Prod : FmpzMpoly := mpolyMulTermSpec B qc qexp
  have hqeLenB : qexp.length = B.nvars := hqeLen.trans hnvEq
  have hProdCan : mpolyIsCanonical Prod :=
    mpolyMulTerm_isCanonical qc (fun t ht => (hcanB.1 t ht).2) hqeLenB
  have hProdLead : Prod.terms = r0 :: (bRest.map fun t => ⟨t.coeff * qc,
        mpolyExpAdd t.exp qexp⟩) := by
    have h := mpolyMulTerm_lead (qexp := qexp) hcanB hB hqcNz hqeLenB
    dsimp only [Prod]; rw [h, hcoef, haddCancel']
  have hMonNv : (mpolyMonomial A.nvars qc qexp).nvars = A.nvars := by simp [mpolyMonomial, hqcNz]
  have hQp'Eq : Qp' = mpolyAdd Qp (mpolyMonomial A.nvars qc qexp) := by
    have hcanM := mpolyMonomial_isCanonical qc hqeLen
    have hlenQ : mpolyExpLenOk Qp := fun t ht => (hcanQp.1 t ht).2
    have hlenM : mpolyExpLenOk (mpolyMonomial A.nvars qc qexp) := fun t ht => (hcanM.1 t ht).2
    apply mpolyIsCanonical_ext hcanQp'
      (mpolyAdd_isCanonical hlenQ hlenM (by rw [hQpNv, hMonNv])) hQpNv.symm
    intro e
    rw [mpolyCoeffAt_add, mpolyCoeffAt, mpolyCoeffAt, mpolyTermsCoeffAt_append_singleton]
    have hmon : mpolyCoeffAt (mpolyMonomial A.nvars qc qexp) e =
        if qexp = e then qc else 0 := by
      simp [mpolyMonomial, hqcNz, mpolyCoeffAt, mpolyTermsCoeffAt]
    rw [hmon]
  have hProdEq : Prod = mpolyMul (mpolyMonomial A.nvars qc qexp) B := by
    have hlenB : mpolyExpLenOk B := fun t ht => (hcanB.1 t ht).2
    have hlenM : mpolyExpLenOk (mpolyMonomial B.nvars qc qexp) :=
      fun t ht => ((mpolyMonomial_isCanonical qc hqeLenB).1 t ht).2
    have h1 := mpolyMulTerm_eq_mul (p := B) qc (e := qexp) hlenB hqeLenB
    have h2 := mpolyMul_comm hlenB hlenM (by simp [mpolyMonomial, hqcNz])
    change mpolyMulTerm B qc qexp = _; rw [h1, h2, hnvEq]
  let Rem' : FmpzMpoly := mpolySub Rem Prod
  have hRemProdNv : Rem.nvars = Prod.nvars := by
    dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; exact hRemNv.trans hnvEq
  have hInvEq' : mpolyAdd (mpolyMul Qp' B) Rem' = A := by
    have hcanA : mpolyIsCanonical A := by
      rw [← hInvEq]
      exact mpolyAdd_isCanonical
        (fun t ht => ((mpolyMul_isCanonical (fun u hu => (hcanQp.1 u hu).2)
          (fun u hu => (hcanB.1 u hu).2) (hQpNv.trans hnvEq)).1 t ht).2)
        (fun t ht => (hcanRem.1 t ht).2)
        (by dsimp [mpolyMul, mpolyCanon]; exact hQpNv.trans hRemNv.symm)
    have hlenQp' : mpolyExpLenOk Qp' := fun t ht => (hcanQp'.1 t ht).2
    have hlenB : mpolyExpLenOk B := fun t ht => (hcanB.1 t ht).2
    have hlenQ : mpolyExpLenOk Qp := fun t ht => (hcanQp.1 t ht).2
    have hlenM : mpolyExpLenOk (mpolyMonomial A.nvars qc qexp) :=
      fun t ht => ((mpolyMonomial_isCanonical qc hqeLen).1 t ht).2
    have hlenRem : mpolyExpLenOk Rem := fun t ht => (hcanRem.1 t ht).2
    have hlenProd : mpolyExpLenOk Prod := fun t ht => (hProdCan.1 t ht).2
    have hcanL : mpolyIsCanonical (mpolyAdd (mpolyMul Qp' B) Rem') :=
      mpolyAdd_isCanonical
        (fun t ht => ((mpolyMul_isCanonical hlenQp' hlenB hnvEq).1 t ht).2)
        (fun t ht => ((mpolySub_isCanonical hlenRem hlenProd hRemProdNv).1 t ht).2)
        (by dsimp [mpolyMul, mpolySub, mpolyCanon, Qp', Rem']; exact hRemNv.symm)
    apply mpolyIsCanonical_ext hcanL hcanA (by dsimp [mpolyAdd, mpolyMul, mpolyCanon, Qp'])
    intro e
    have hmulAdd : mpolyMul Qp' B = mpolyAdd (mpolyMul Qp B) Prod := by
      rw [hQp'Eq, mpolyAdd_mul hlenQ hlenM hlenB (by rw [hQpNv, hMonNv]) (by rw [hMonNv, hnvEq]),
        ← hProdEq]
    rw [mpolyCoeffAt_add, hmulAdd, mpolyCoeffAt_add, mpolyCoeffAt_sub, ← hInvEq, mpolyCoeffAt_add]
    rw [Int.sub_eq_add_neg, Int.add_assoc (mpolyCoeffAt (mpolyMul Qp B) e),
      Int.add_left_comm (mpolyCoeffAt Prod e), Int.add_right_neg, Int.add_zero]
  have hSubLt : ∀ r ∈ Rem'.terms, mpolyExpCmp r.exp r0.exp = .lt :=
    mpolySub_cancel_lead hcanRem hProdCan hRemProdNv hRem hProdLead
  have hOrder' : ∀ t ∈ Qp'.terms, ∀ r ∈ Rem'.terms,
      mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt := by
    intro t ht r hr
    have hrGt : mpolyExpCmp r0.exp r.exp = .gt :=
      (mpolyExpCmp_gt_iff_lt _ _).mpr (hSubLt r hr)
    simp only [Qp', List.mem_append, List.mem_singleton] at ht
    rcases ht with hOld | rfl
    · exact mpolyExpCmp_gt_trans (hOrder t hOld r0 hr0Mem) hrGt
    · rw [haddCancel]; exact hrGt
  refine ⟨hqcNz, hqeLen, hqeU32, hcanQp', hInvEq', hOrder', fun hu32Prod => ?_⟩
  exact mpolySub_cancel_lead_measure hcanRem hProdCan hRemProdNv hu32Rem hu32Prod hRem hProdLead

theorem arena_alloc_exp_pack {arena p : BitVec 64} {ar0 : ArenaState}
    {nv : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hnvPos : 0 < nv) (h4nvLt : 4 * nv < 2 ^ 64)
    (hpEq : p = ar0.bufPtr + BitVec.ofNat 64 ar0.top)
    (hwf1 : (ar0.bump (((4 * nv + 7) / 8) * 8)).Wf)
    (hExt1 : ar0.Extends (ar0.bump (((4 * nv + 7) / 8) * 8)))
    (hm : (FlintArenaAt arena (ar0.bump (((4 * nv + 7) / 8) * 8)) ⋆
      region p (((4 * nv + 7) / 8) * 8) ⋆ R) m) :
    ∃ (ar' : ArenaState) (ws : List (BitVec 32)),
      ar'.Wf ∧ ar0.Extends ar' ∧ ws.length = nv ∧
      ar0.Conserves ar' (fun _ => False) (inRange p (4 * nv)) ∧
      (FlintArenaAt arena ar' ⋆ array (t := i32) p ws ⋆ R) m := by
  have _ := hnvPos
  let req := 4 * nv
  let al := ((req + 7) / 8) * 8
  have hpad : req + (al - req) = al := Nat.add_sub_of_le (div_align8_ge req)
  have halLe64 : al ≤ 2 ^ 64 := div_align8_le64 h4nvLt
  have hsp : region p al = region p req ⋆ region (p + BitVec.ofNat 64 req) (al - req) := by
    simpa [hpad] using region_split (a := p) (n1 := req) (n2 := al - req) (hpad.symm ▸ halLe64)
  have hmSp := hm; rw [hsp] at hmSp
  have hAbs := arena_absorb_region (Nat.le_trans (Nat.sub_le al req) halLe64)
    (fperm% hmSp : (FlintArenaAt arena (ar0.bump al) ⋆
      region (p + BitVec.ofNat 64 req) (al - req) ⋆ _) m)
  let ar' := (ar0.bump al).retire (inRange (p + BitVec.ofNat 64 req) (al - req))
  have hwf' : ar'.Wf := ArenaState.Wf.retire hwf1
  have hExt' : ar0.Extends ar' := ArenaState.Extends.trans hExt1 (ArenaState.Extends.retire _ _)
  obtain ⟨ws, hwsL, hmA⟩ := region_to_array32_sep (n := nv) (Nat.le_of_lt h4nvLt)
    (fperm% hAbs : (region p (4 * nv) ⋆ _) m)
  have hCons : ar0.Conserves ar' (fun _ => False) (inRange p (4 * nv)) := by
    intro k
    have h1 : ar0.Delta ar' k ↔ inRange p al k := by
      rw [hpEq]; simp [ar', ArenaState.retire, ArenaState.bump, ArenaState.Delta]
    have hadd := inRange_add_iff (a := p) (k := k) (n1 := req) (n2 := al - req)
      (hpad.symm ▸ halLe64)
    rw [hpad] at hadd
    dsimp only [ar', ArenaState.retire, ArenaState.bump, req] at h1 hadd ⊢
    grind
  exact ⟨ar', ws, hwf', hExt', hwsL, hCons, fperm% hmA⟩

theorem region8_to_cell64M {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  obtain ⟨xs, hlen, hmA⟩ := region_to_array64_sep_mp (n := 1) (by decide) hm
  rcases xs with _ | ⟨v, _ | _⟩
  · simp at hlen
  · rw [array64_cons, array64_nil] at hmA; exact ⟨v, by fperm hmA⟩
  · simp at hlen

theorem cell64_to_memDom_inRange {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : (MemDom (inRange p 8) ⋆ R) m :=
  sep_mono (P' :=
        MemDom (inRange p 8)) (fun _ hc => region_to_memDom (by decide) (cell64_to_region hc)) hm

/-- Call-site combinator for `fmpz_mpoly_arena_alloc(arena, 8)` producing `OptDom` `cell64`. -/
theorem fmpzPolyArenaAllocSpec_cell8_opt {arPrev : ArenaState} {arena : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwfPrev : arPrev.Wf) (hm : (FlintArenaAt arena arPrev ⋆ R) m)
    (hCont : ∀ (ret : BitVec 64) (arNew : ArenaState) (d : BitVec 64 → Prop) (v0 : BitVec 64)
        (m' : Mem 64),
      arNew.Wf → arPrev.Extends arNew → arPrev.Conserves arNew (fun _ => False) d →
      (ret ≠ 0#64 → d = inRange ret 8) →
      (FlintArenaAt arena arNew ⋆ OptDom ret (cell64 ret v0) d ⋆ R) m' → Q (ret, ()) m') :
    fmpzPolyArenaAllocSpec (arena, 8#64, ()) m Q X := by
  refine ⟨arPrev, R, hwfPrev, hm, fun ret m' hAlloc => ?_⟩
  have hal8 : ((if (8#64 : BitVec 64).toNat = 0 then 8 else (8#64 : BitVec 64).toNat) + 7) / 8 * 8 =
    8 := by decide
  rcases hAlloc with ⟨rfl, hm'⟩ | ⟨heq, hnz, _, hwf, hExt, hm'⟩
  · have h := optDom_nil (P := cell64 0#64 0#64) hm'
    exact hCont 0#64 arPrev (fun _ => False) 0#64 m' hwfPrev (ArenaState.Extends.refl arPrev)
      (ArenaState.Conserves.refl arPrev _) (fun h => absurd rfl h) (by fperm h)
  · rw [hal8] at hwf hExt hm'
    obtain ⟨v0, hmC⟩ := region8_to_cell64M (by fperm hm' : (region ret 8 ⋆ _) m')
    have hCons : arPrev.Conserves (arPrev.bump 8) (fun _ => False) (inRange ret 8) := by
      intro k; rw [heq]; dsimp only [ArenaState.bump, ArenaState.Delta]
      simp only [Nat.add_sub_cancel_left, false_or, or_comm]
    have hmW : (WithDom (cell64 ret v0) (inRange ret 8) ⋆
          (FlintArenaAt arena (arPrev.bump 8) ⋆ R)) m' :=
      sep_mono (P := cell64 ret v0) (P' := WithDom (cell64 ret v0) (inRange ret 8))
        (fun _ hc => ⟨hc, region_to_memDom (by decide) (cell64_to_region hc)⟩)
        (by fperm hmC)
    exact hCont ret (arPrev.bump 8) (inRange ret 8) v0 m' hwf hExt hCons (fun _ => rfl)
      (by have h := optDom_some hnz hmW; fperm h)

theorem array32_to_memDom_inRange {p : BitVec 64} {ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hbytes : 4 * ws.length < 2 ^ 64)
    (hm : (array (t := i32) p ws ⋆ R) m) : (MemDom (inRange p (4 * ws.length)) ⋆ R) m :=
  sep_mono (P' := MemDom (inRange p (4 * ws.length)))
    (fun _ ha => region_to_memDom (Nat.le_of_lt hbytes) (array_bits_to_region (b :=
      4) (Nat.le_of_lt hbytes) ha)) hm

theorem optExpArrayAt_to_memDom {p : BitVec 64} {nv : Nat} {ws : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : ws.length = nv) (hbytes : 4 * nv < 2 ^ 64)
    (hm : (optExpArrayAt p nv ws ⋆ R) m) :
    (MemDom (if nv = 0 then (fun _ => False) else inRange p (4 * nv)) ⋆ R) m := by
  by_cases hnv : nv = 0
  · subst hnv; simp only [↓reduceIte, optExpArrayAt] at hm ⊢
    rw [memDom_empty]; fperm hm
  · simp only [hnv, ↓reduceIte, optExpArrayAt] at hm ⊢
    have h := array32_to_memDom_inRange (hlen.symm ▸ hbytes) hm
    rwa [hlen] at h

/-! ## 3. `fmpz_mpoly_divexact` (`28`) WP Proof -/

theorem mpoly_focus_expDiv_lead {st : PoolState} {remPtr qPtr aPtr bPtr eR eB : BitVec 64}
    {A B Rem : FmpzMpoly} {allocQ allocA allocB alRem : Nat}
    {dQ dA dB dRem : BitVec 64 → Prop} {R : Mem 64 → Prop} {m : Mem 64}
    {r0 b0 : MpolyTerm} {rRest bRest : List MpolyTerm} {Q : Post [i64]} {X : XPost}
    (hnvEq : A.nvars = B.nvars) (hRemNv : Rem.nvars = A.nvars) (hnvPos : 0 < A.nvars)
    (hRemH : Rem.terms = r0 :: rRest) (hBH : B.terms = b0 :: bRest)
    (heRLd : loadVal m i64 (remPtr + 8#64) = some eR)
    (heBLd : loadVal m i64 (bPtr + 8#64) = some eB)
    (hm : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m)
    (hQ : Q (if mpolyExpDivides r0.exp b0.exp then 1#64 else 0#64, ()) m) :
    mpolyExpDividesSpec (eR, eB, BitVec.ofNat 64 A.nvars, ()) m Q X := by
  have _ := hnvPos
  obtain ⟨alB', dB', FB, hFB, _, _⟩ := fmpzMpolyBinCapPre_focus_b (m := m) (fperm% hm)
  obtain ⟨cR', eR', hsR, cTailR, eTailR, hlenER, hu32R, hnvRLt, hlenR, halR, _, hetR, _, _, _,
        hfl1⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hFB : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ _) m))
  obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, _, hetB, _, _, _,
        hfl2⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2)
      (fperm% hfl1 : (WithDom (FmpzMpolyAtCap st bPtr B alB') dB' ⋆ _) m))
  have heREq : eR = eR' :=
    Option.some.inj (heRLd.symm.trans (loadVal_cell64 (fperm% hfl2)))
  have heBEq : eB = eB' :=
    Option.some.inj (heBLd.symm.trans (loadVal_cell64 (fperm% hfl2)))
  rw [heREq, heBEq]
  have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hRemNv ▸ hnvRLt)]
  have heRLen : (mpolyEncodeExps Rem.terms ++ eTailR).length = alRem * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenER, hetR, ← hlenR, ← Nat.add_mul, halR,
        hRemNv]
  have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB' * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul, halB,
        hnvEq]
  have hRpos : 0 < Rem.terms.length := by rw [hRemH]; simp
  have hBpos : 0 < B.terms.length := by rw [hBH]; simp
  have hleR : A.nvars ≤ (mpolyEncodeExps Rem.terms ++ eTailR).length :=
    heRLen.symm ▸ div_row0_le hlenR halR hRpos
  have hleB : A.nvars ≤ (mpolyEncodeExps B.terms ++ eTailB).length :=
    heBLen.symm ▸ div_row0_le hlenB halB hBpos
  have hFocR := array32_slice_focus (a := eR') (xs := mpolyEncodeExps Rem.terms ++ eTailR)
    (off := 0) (len := A.nvars) (by rw [Nat.zero_add]; exact hleR)
  have hFocB := array32_slice_focus (a := eB') (xs := mpolyEncodeExps B.terms ++ eTailB)
    (off := 0) (len := A.nvars) (by rw [Nat.zero_add]; exact hleB)
  simp only [List.take_zero, List.drop_zero, Nat.mul_zero, BitVec.add_zero] at hFocR hFocB
  have hmF := hfl2; rw [hFocR, hFocB] at hmF
  have hdecR : ((mpolyEncodeExps Rem.terms ++ eTailR).take A.nvars).map BitVec.toNat = r0.exp := by
    have h := mpolyEncodeExps_row (eTail := eTailR) hlenER 0 hRpos
    simp only [Nat.zero_mul, List.drop_zero, hRemNv] at h; rw [h]
    have h0 : Rem.terms[0]'hRpos = r0 := by simp [hRemH]
    rw [h0]; exact bv32_map_ofNat_toNat (hu32R r0 (by rw [hRemH]; exact List.mem_cons_self ..))
  have hdecB : ((mpolyEncodeExps B.terms ++ eTailB).take A.nvars).map BitVec.toNat = b0.exp := by
    have h := mpolyEncodeExps_row (eTail := eTailB) hlenEB 0 hBpos
    simp only [Nat.zero_mul, List.drop_zero, ← hnvEq] at h; rw [h]
    have h0 : B.terms[0]'hBpos = b0 := by simp [hBH]
    rw [h0]; exact bv32_map_ofNat_toNat (hu32B b0 (by rw [hBH]; exact List.mem_cons_self ..))
  refine ⟨(mpolyEncodeExps Rem.terms ++ eTailR).take A.nvars,
    (mpolyEncodeExps B.terms ++ eTailB).take A.nvars, _,
    by rw [List.length_take_of_le hleR, hnvNat],
    by rw [List.length_take_of_le hleB, hnvNat],
    fperm% hmF, by rw [hdecR, hdecB]; exact hQ⟩

theorem mpoly_focus_expSub_lead {st : PoolState} {qexp remPtr qPtr aPtr bPtr eR eB : BitVec 64}
    {A B Rem : FmpzMpoly} {allocQ allocA allocB alRem : Nat}
    {dQ dA dB dRem : BitVec 64 → Prop} {qeWs : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {r0 b0 : MpolyTerm} {rRest bRest : List MpolyTerm}
    {Q : Post []} {X : XPost}
    (hnvEq : A.nvars = B.nvars) (hRemNv : Rem.nvars = A.nvars) (hnvPos : 0 < A.nvars)
    (hRemH : Rem.terms = r0 :: rRest) (hBH : B.terms = b0 :: bRest)
    (hdiv : mpolyExpDivides r0.exp b0.exp = true) (hqeLen : qeWs.length = A.nvars)
    (heRLd : loadVal m i64 (remPtr + 8#64) = some eR)
    (heBLd : loadVal m i64 (bPtr + 8#64) = some eB)
    (hm : (optExpArrayAt qexp A.nvars qeWs ⋆
      WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m)
    (hCont : ∀ (qeWs' : List (BitVec 32)) (m' : Mem 64),
      qeWs'.length = A.nvars → qeWs'.map BitVec.toNat = mpolyExpSub r0.exp b0.exp →
      (optExpArrayAt qexp A.nvars qeWs' ⋆
       WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
       FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m' → Q () m') :
    mpolyExpSubSpec (qexp, eR, eB, BitVec.ofNat 64 A.nvars, ()) m Q X := by
  have hnvNe0 : A.nvars ≠ 0 := Nat.ne_of_gt hnvPos
  have hmQ : (array (t := i32) qexp qeWs ⋆
      WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m := by
    unfold optExpArrayAt at hm; simp only [hnvNe0, ↓reduceIte] at hm; exact hm
  obtain ⟨alB', dB', FB, hFB, _,
        hRestB⟩ := fmpzMpolyBinCapPre_focus_b (m := m) (fperm% hmQ)
  have hcanR : mpolyIsCanonical Rem := by
    rcases sep_iff.mp (fperm% hFB : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
          _) m)
      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
  have hcanB : mpolyIsCanonical B := by
    rcases sep_iff.mp (fperm% hFB : (WithDom (FmpzMpolyAtCap st bPtr B alB') dB' ⋆ _) m)
      with ⟨_, _, _, _, ⟨hb, _⟩, _⟩; exact hb.1
  obtain ⟨cR', eR', hsR, cTailR, eTailR, hlenER, hu32R, hnvRLt, hlenR, halR, hltR, hetR, _, hdenR,
        hDR, hfl1⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hFB : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ _) m))
  obtain ⟨cB', eB', hsB, cTailB, eTailB, hlenEB, hu32B, hnvBLt, hlenB, halB, hltB, hetB, _, hdenB,
        hDB, hfl2⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hb => hb.2)
      (fperm% hfl1 : (WithDom (FmpzMpolyAtCap st bPtr B alB') dB' ⋆ _) m))
  have heREq : eR = eR' :=
    Option.some.inj (heRLd.symm.trans (loadVal_cell64 (fperm% hfl2)))
  have heBEq : eB = eB' :=
    Option.some.inj (heBLd.symm.trans (loadVal_cell64 (fperm% hfl2)))
  rw [heREq, heBEq]
  have hnvNat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (hRemNv ▸ hnvRLt)]
  have heRLen : (mpolyEncodeExps Rem.terms ++ eTailR).length = alRem * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenER, hetR, ← hlenR, ← Nat.add_mul, halR,
        hRemNv]
  have heBLen : (mpolyEncodeExps B.terms ++ eTailB).length = alB' * A.nvars := by
    rw [List.length_append, mpolyEncodeExps_length hlenEB, hetB, ← hlenB, ← Nat.add_mul, halB,
        hnvEq]
  have hRpos : 0 < Rem.terms.length := by rw [hRemH]; simp
  have hBpos : 0 < B.terms.length := by rw [hBH]; simp
  have hleR : A.nvars ≤ (mpolyEncodeExps Rem.terms ++ eTailR).length :=
    heRLen.symm ▸ div_row0_le hlenR halR hRpos
  have hleB : A.nvars ≤ (mpolyEncodeExps B.terms ++ eTailB).length :=
    heBLen.symm ▸ div_row0_le hlenB halB hBpos
  have hFocR := array32_slice_focus (a := eR') (xs := mpolyEncodeExps Rem.terms ++ eTailR)
    (off := 0) (len := A.nvars) (by rw [Nat.zero_add]; exact hleR)
  have hFocB := array32_slice_focus (a := eB') (xs := mpolyEncodeExps B.terms ++ eTailB)
    (off := 0) (len := A.nvars) (by rw [Nat.zero_add]; exact hleB)
  simp only [List.take_zero, List.drop_zero, Nat.mul_zero, BitVec.add_zero] at hFocR hFocB
  have hmF := hfl2; rw [hFocR, hFocB] at hmF
  have hdecR : ((mpolyEncodeExps Rem.terms ++ eTailR).take A.nvars).map BitVec.toNat = r0.exp := by
    have h := mpolyEncodeExps_row (eTail := eTailR) hlenER 0 hRpos
    simp only [Nat.zero_mul, List.drop_zero, hRemNv] at h; rw [h]
    have h0 : Rem.terms[0]'hRpos = r0 := by simp [hRemH]
    rw [h0]; exact bv32_map_ofNat_toNat (hu32R r0 (by rw [hRemH]; exact List.mem_cons_self ..))
  have hdecB : ((mpolyEncodeExps B.terms ++ eTailB).take A.nvars).map BitVec.toNat = b0.exp := by
    have h := mpolyEncodeExps_row (eTail := eTailB) hlenEB 0 hBpos
    simp only [Nat.zero_mul, List.drop_zero, ← hnvEq] at h; rw [h]
    have h0 : B.terms[0]'hBpos = b0 := by simp [hBH]
    rw [h0]; exact bv32_map_ofNat_toNat (hu32B b0 (by rw [hBH]; exact List.mem_cons_self ..))
  refine ⟨qeWs, (mpolyEncodeExps Rem.terms ++ eTailR).take A.nvars,
    (mpolyEncodeExps B.terms ++ eTailB).take A.nvars, _,
    by rw [hqeLen, hnvNat],
    by rw [List.length_take_of_le hleR, hnvNat],
    by rw [List.length_take_of_le hleB, hnvNat],
    by rw [hdecR, hdecB]; exact hdiv,
    fperm% hmF, ?_⟩
  intro qeWs' m' hqe'L hqe'Map hm'
  rw [hnvNat] at hqe'L; rw [hdecR, hdecB] at hqe'Map
  have hRpack : (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      (cell64 bPtr cB' ⋆ cell64 (bPtr + 8#64) eB' ⋆
       cell64 (bPtr + 16#64) (BitVec.ofNat 64 B.terms.length) ⋆
       cell64 (bPtr + 24#64) (BitVec.ofNat 64 alB') ⋆
       cell64 (bPtr + 32#64) (BitVec.ofNat 64 B.nvars) ⋆
       array64 cB' (hsB ++ cTailB) ⋆ array (t := i32) eB' (mpolyEncodeExps B.terms ++ eTailB) ⋆
       array (t := i32) qexp qeWs' ⋆ FB st ⋆ R)) m' := by
    refine fmpzMpolyAtCap_withDom_pack (p := remPtr) (cPtr := cR') (ePtr := eR')
      (hs := hsR) (cTail := cTailR) (eTail := eTailR) hcanR hu32R hnvRLt hlenR halR hltR hetR
      hdenR hDR ?_
    rw [hFocR, hFocB]; fperm hm'
  have hBpack : (WithDom (FmpzMpolyAtCap st bPtr B alB') dB' ⋆
      (WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
       array (t := i32) qexp qeWs' ⋆ FB st ⋆ R)) m' :=
    fmpzMpolyAtCap_withDom_pack (p := bPtr) (cPtr := cB') (ePtr := eB')
      (hs := hsB) (cTail := cTailB) (eTail := eTailB) hcanB hu32B hnvBLt hlenB halB hltB hetB
      hdenB hDB (by fperm hRpack)
  have hBin := hRestB st m' (array (t := i32) qexp qeWs' ⋆
      WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆ R)
    (PoolState.Extends.refl st) (by fperm hBpack)
  have hOpt' : (optExpArrayAt qexp A.nvars qeWs' ⋆
      WithDom (FmpzMpolyAtCap st remPtr Rem alRem) dRem ⋆
      FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m' := by
    unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]; fperm hBin
  exact hCont qeWs' m' hqe'L hqe'Map hOpt'

private noncomputable abbrev divELet0 : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .let_ (ts := [Ty.bits 64]) _ k => k (0#64, ())
  | .let_ (ts := [Ty.bits 32]) _ k => k (0#32, ())
  | .let_ (ts := [Ty.bool]) _ k => k (false, ())
  | e => e

private noncomputable abbrev divELoad64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .load (Ty.bits 64) _ k => k v
  | e => e

private noncomputable abbrev divECall64 (v : Val i64) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .call _ (bs := [Ty.bits 64]) _ k => k (v, ())
  | e => e

private noncomputable abbrev divEThen : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ t _ => t
  | e => e

private noncomputable abbrev divEElse : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .jnz _ _ e => e
  | e => e

private noncomputable abbrev divEGrp0Body (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) bodies _ => (bodies (J, ())).get .here ()
  | e => e

private noncomputable abbrev divEGrp0Entry (J : Cont []) : Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[]]) _ k => k (J, ())
  | e => e

private noncomputable abbrev divEGrp1Body (J : Cont [i64]) (a : Val i64) :
    Expr Val Cont [i64] → Expr Val Cont [i64]
  | .group (sig := [[Ty.bits 64]]) bodies _ => (bodies (J, ())).get .here (a, ())
  | e => e

private noncomputable abbrev divLoopBody
    (ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp blc : Val i64)
    (Jloop : Cont []) : Expr Val Cont [i64] :=
  fmpz_mpoly_divexact.body Val Cont (ctx, qPtr, aPtr, bPtr, ())
    |> divELet0 |> divELoad64 0#64 |> divELet0 |> divELoad64 0#64 |> divELet0 |> divEElse
    |> divELet0 |> divELoad64 0#64 |> divELet0 |> divEElse
    |> divELet0 |> divELoad64 nv |> divELet0 |> divELoad64 0#64 |> divELet0 |> divEElse
    |> divELet0 |> divELoad64 arena |> divELoad64 pool |> divELet0 |> divELoad64 savedTop
    |> divELet0 |> divELoad64 0#64 |> divECall64 rem
    |> divECall64 qtmp
    |> divELet0 |> divELoad64 0#64 |> divECall64 prod
    |> divECall64 rslot
    |> divEGrp1Body (fun _ _ => True) qexp
    |> divEGrp0Entry (fun _ _ => True)
    |> divELet0 |> divEElse |> divELet0 |> divEElse |> divELet0 |> divEElse
    |> divELet0 |> divEElse
    |> divEGrp0Body (fun _ _ => True)
    |> divECall64 1#64 |> divELet0 |> divEElse
    |> divELoad64 0#64 |> divELet0 |> divELet0 |> divELoad64 blc
    |> divEGrp0Body Jloop

private noncomputable abbrev divStepExpr
    (ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp blc : Val i64)
    (Jloop : Cont []) : Expr Val Cont [i64] :=
  divLoopBody ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp blc Jloop
    |> divELet0 |> divELoad64 0#64 |> divELet0 |> divEThen

private noncomputable abbrev divExitExpr
    (ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp : Val i64) :
    Expr Val Cont [i64] :=
  divLoopBody ctx qPtr aPtr bPtr nv arena pool savedTop rem qtmp prod rslot qexp 0#64
    (fun _ _ => True)
    |> divELet0 |> divELoad64 0#64 |> divELet0 |> divEElse

private theorem divexact_fail_alloc {ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp :
      BitVec 64}
    {st : PoolState} {ar ar5 : ArenaState} {A B : FmpzMpoly}
    {allocQ allocA allocB : Nat} {dQ dA dB dRem dQtmp dProd dSlot dQexp : BitVec 64 → Prop}
    {PRem PQtmp PProd PSlot PQexp R : Mem 64 → Prop} {m5 : Mem 64} {Q : Post [i64]}
    (hwf5 : ar5.Wf) (hExt05 : ar.clearRetired.Extends ar5)
    (hCons5 : ar.clearRetired.Conserves ar5 (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k))
    (hm5O : (FlintArenaAt arena ar5 ⋆
      OptDom qexp PQexp dQexp ⋆ OptDom rslot PSlot dSlot ⋆ OptDom prod PProd dProd ⋆
      OptDom qtmp PQtmp dQtmp ⋆ OptDom rem PRem dRem ⋆
      MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
      FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m5)
    (hQ0 : (MpolyCtxPtrs ctx pool arena st ar ⋆
      FmpzMpolyBinCapFail st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R)
        (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk m5 i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := optDom_sep_to_memDom (by fperm hm5O : (OptDom qexp _ dQexp ⋆ _) m5)
  have h2 := optDom_sep_to_memDom (by fperm h1 : (OptDom rslot _ dSlot ⋆ _) m5)
  have h3 := optDom_sep_to_memDom (by fperm h2 : (OptDom prod _ dProd ⋆ _) m5)
  have h4 := optDom_sep_to_memDom (by fperm h3 : (OptDom qtmp _ dQtmp ⋆ _) m5)
  have h5 := optDom_sep_to_memDom (by fperm h4 : (OptDom rem _ dRem ⋆ _) m5)
  have hmA := memDom_merge (by fperm h5 : (MemDom dQtmp ⋆ MemDom dRem ⋆ _) m5)
  have hmB := memDom_merge (by fperm hmA :
    (MemDom dProd ⋆ MemDom (fun k => dQtmp k ∨ dRem k) ⋆ _) m5)
  have hmC := memDom_merge (by fperm hmB :
    (MemDom dSlot ⋆ MemDom (fun k => dProd k ∨ dQtmp k ∨ dRem k) ⋆ _) m5)
  have hmD := memDom_merge (by fperm hmC :
    (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k) ⋆ _) m5)
  have hcov : ∀ k, ((dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k) ∨ ar5.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar5.top - ar.top) k := by
    intro k; have hc := hCons5 k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := ar5) (m := m5) hwf5 hExt05.1 hExt05.2.1 hExt05.2.2.1 hcov (by fperm hmD)
  have hCtx' := mpolyCtxPtrs_pack
    (m := storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hmRel)
  have hFail' := fmpzMpolyBinCapPre_to_fail
    (m := storeMem m5 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hCtx')
  exact ⟨hstTop, hQ0 (by fperm hFail')⟩

private theorem divexact_fail_loop {ctx pool arena qPtr aPtr bPtr rslot qexp : BitVec 64}
    {stl : PoolState} {ar arl : ArenaState} {A B : FmpzMpoly}
    {allocQ allocA allocB : Nat} {dQ dA dB dQexp dSlot dRemL dQtmpL dProdL : BitVec 64 → Prop}
    {PRemL PQtmpL PProdL R : Mem 64 → Prop} {rvL : BitVec 64} {qeL : List (BitVec 32)}
    {ml : Mem 64} {Q : Post [i64]}
    (h4nvLt : 4 * A.nvars < 2 ^ 64)
    (hdSlot5 : dSlot = inRange rslot 8)
    (hdQexp5 : dQexp = (if A.nvars = 0 then (fun _ => False) else inRange qexp (4 * A.nvars)))
    (hwfArL : arl.Wf) (hExtArL : ar.clearRetired.Extends arl)
    (hqeLL : qeL.length = A.nvars)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k))
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
      WithDom PRemL dRemL ⋆ WithDom PQtmpL dQtmpL ⋆ WithDom PProdL dProdL ⋆
      cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R) ml)
    (hQ0 : (MpolyCtxPtrs ctx pool arena stl ar ⋆
      FmpzMpolyBinCapFail stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R)
        (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) →
      Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))) :
    storeOk ml i64 (arena + 8#64) ∧
    Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have h1 := withDom_sep_to_memDom (by fperm hml : (WithDom PRemL dRemL ⋆ _) ml)
  have h2 := withDom_sep_to_memDom (by fperm h1 : (WithDom PQtmpL dQtmpL ⋆ _) ml)
  have h3 := withDom_sep_to_memDom (by fperm h2 : (WithDom PProdL dProdL ⋆ _) ml)
  have h4 := cell64_to_memDom_inRange (by fperm h3 : (cell64 rslot rvL ⋆ _) ml)
  rw [← hdSlot5] at h4
  have h5 := optExpArrayAt_to_memDom hqeLL h4nvLt (by fperm h4 :
    (optExpArrayAt qexp A.nvars qeL ⋆ _) ml)
  rw [← hdQexp5] at h5
  have hmA := memDom_merge (by fperm h5 : (MemDom dQtmpL ⋆ MemDom dRemL ⋆ _) ml)
  have hmB := memDom_merge (by fperm hmA :
    (MemDom dProdL ⋆ MemDom (fun k => dQtmpL k ∨ dRemL k) ⋆ _) ml)
  have hmC := memDom_merge (by fperm hmB :
    (MemDom dSlot ⋆ MemDom (fun k => dProdL k ∨ dQtmpL k ∨ dRemL k) ⋆ _) ml)
  have hmD := memDom_merge (by fperm hmC :
    (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ⋆ _) ml)
  have hcov : ∀ k, ((dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ∨ arl.retired k) ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arl.top - ar.top) k := by
    intro k; have hc := hConsL k
    dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
    simp only [false_or] at hc ⊢; exact hc
  obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
    (arF := arl) (m := ml) hwfArL hExtArL.1 hExtArL.2.1 hExtArL.2.2.1 hcov (by fperm hmD)
  have hCtx' := mpolyCtxPtrs_pack
    (m := storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hmRel)
  have hFail' := fmpzMpolyBinCapPre_to_fail
    (m := storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) (by fperm hCtx')
  exact ⟨hstTop, hQ0 (by fperm hFail')⟩

private def divexactLoopInv (ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp : BitVec 64)
    (st : PoolState) (ar : ArenaState) (A B : FmpzMpoly) (b0 : MpolyTerm)
    (allocQ allocA allocB : Nat) (dQ dA dB dQexp dSlot : BitVec 64 → Prop) (R : Mem 64 → Prop)
    (meas : Nat) (_ : Tup Val []) (ml : Mem 64) : Prop :=
  ∃ (stl : PoolState) (arl : ArenaState) (Rem Qp : FmpzMpoly)
    (alRemL alQtmpL alProdL : Nat) (dRemL dQtmpL dProdL : BitVec 64 → Prop)
    (rvL : BitVec 64) (qeL : List (BitVec 32)),
    mpolyLeadMeasure Rem = meas ∧
    stl.Wf ∧ st.Extends stl ∧ arl.Wf ∧ ar.clearRetired.Extends arl ∧
    Rem.nvars = A.nvars ∧ Qp.nvars = A.nvars ∧ qeL.length = A.nvars ∧
    mpolyAdd (mpolyMul Qp B) Rem = A ∧
    (∀ t ∈ Qp.terms, ∀ r ∈ Rem.terms, mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt) ∧
    ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ∧
    (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
     FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
     WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
     WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
     WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
     cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R) ml

private theorem divexact_loop_step_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec)
    {ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp blc : Val i64} {Jloop : Cont []}
    {st stl : PoolState} {ar arl : ArenaState} {A B Rem Qp : FmpzMpoly}
    {b0 : MpolyTerm} {bRest : List MpolyTerm}
    {allocQ allocA allocB alRemL alQtmpL alProdL meas : Nat}
    {dQ dA dB dQexp dSlot dRemL dQtmpL dProdL : BitVec 64 → Prop}
    {cRem eRem rvL : BitVec 64} {hsRem cTailR : List (BitVec 64)}
    {eTailR qeL : List (BitVec 32)} {R : Mem 64 → Prop} {ml : Mem 64}
    (_hwfAr : ar.Wf) (hnvEq : A.nvars = B.nvars) (hnvALt : A.nvars < 2 ^ 64)
    (h4nvLt : 4 * A.nvars < 2 ^ 64) (hcanB : mpolyIsCanonical B) (hu32B : mpolyExpsU32 B.terms)
    (hBHead : B.terms = b0 :: bRest) (hrslNz : rslot ≠ 0#64)
    (hdSlot5 : dSlot = inRange rslot 8)
    (hdQexp5 : dQexp = (if A.nvars = 0 then (fun _ => False) else inRange qexp (4 * A.nvars)))
    (hdBlc : BigInt.Denotes st blc b0.coeff)
    (hMeas : mpolyLeadMeasure Rem = meas) (hwfL : stl.Wf) (hExtL : st.Extends stl)
    (hwfArL : arl.Wf) (hExtArL : ar.clearRetired.Extends arl)
    (hRemNv : Rem.nvars = A.nvars) (hQpNv : Qp.nvars = A.nvars) (hqeLL : qeL.length = A.nvars)
    (hDivEq : mpolyAdd (mpolyMul Qp B) Rem = A)
    (hOrder : ∀ t ∈ Qp.terms, ∀ r ∈ Rem.terms, mpolyExpCmp (mpolyExpAdd t.exp b0.exp) r.exp = .gt)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k))
    (hcanRem : mpolyIsCanonical Rem) (hu32Rem : mpolyExpsU32 Rem.terms)
    (hlenR : hsRem.length = Rem.terms.length) (_halR : hsRem.length + cTailR.length = alRemL)
    (_hltR : alRemL < 2 ^ 56) (hdenRem : BigIntListDenotes stl hsRem (Rem.terms.map (·.coeff)))
    (hflRem : (cell64 rem cRem ⋆ cell64 (rem + 8#64) eRem ⋆
      cell64 (rem + 16#64) (BitVec.ofNat 64 Rem.terms.length) ⋆
      cell64 (rem + 24#64) (BitVec.ofNat 64 alRemL) ⋆
      cell64 (rem + 32#64) (BitVec.ofNat 64 Rem.nvars) ⋆
      array64 cRem (hsRem ++ cTailR) ⋆ array (t := i32) eRem (mpolyEncodeExps Rem.terms ++ eTailR) ⋆
      (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
       FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
       WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
       WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
       cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R)) ml)
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
      WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
      WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
      WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
      cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R) ml)
    (hremPos : 0 < (BitVec.ofNat 64 Rem.terms.length).toNat)
    (hBack : ∀ m' xs' ml', m' < meas →
      divexactLoopInv ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp st ar A B b0
        allocQ allocA allocB dQ dA dB dQexp dSlot R m' xs' ml' → Jloop xs' ml')
    (hQ0 : ∀ (stl' : PoolState) (m' : Mem 64), stl'.Wf → st.Extends stl' →
      (MpolyCtxPtrs ctx pool arena stl' ar ⋆
       FmpzMpolyBinCapFail stl' qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m' →
      Q (0#64, ()) m') :
    wp Γ Q X (divStepExpr ctx qPtr aPtr bPtr (BitVec.ofNat 64 A.nvars) arena pool
      (BitVec.ofNat 64 ar.top) rem qtmp prod rslot qexp blc Jloop) ml := by
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hFailLoop : ∀ (stl' : PoolState) (arl' : ArenaState)
      (dRemL' dQtmpL' dProdL' : BitVec 64 → Prop) (PRemL' PQtmpL' PProdL' : Mem 64 → Prop)
      (rvL' : BitVec 64) (qeL' : List (BitVec 32)) (ml' : Mem 64),
      stl'.Wf → st.Extends stl' → arl'.Wf → ar.clearRetired.Extends arl' →
      qeL'.length = A.nvars →
      ar.clearRetired.Conserves arl' (fun _ => False)
        (fun k => dQexp k ∨ dSlot k ∨ dProdL' k ∨ dQtmpL' k ∨ dRemL' k) →
      (FlintArenaAt arena arl' ⋆ MemDom ar.retired ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl' ⋆
       FmpzMpolyBinCapPre stl' qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
       WithDom PRemL' dRemL' ⋆ WithDom PQtmpL' dQtmpL' ⋆ WithDom PProdL' dProdL' ⋆
       cell64 rslot rvL' ⋆ optExpArrayAt qexp A.nvars qeL' ⋆ R) ml' →
      storeOk ml' i64 (arena + 8#64) ∧
      Q (0#64, ()) (storeMem ml' i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
    fun stl' arl' dRemL' dQtmpL' dProdL' _ _ _ rvL' qeL' ml' h1 h2 h3 h4 h5 h6 h7 =>
      divexact_fail_loop h4nvLt hdSlot5 hdQexp5 h3 h4 h5 h6 h7 (hQ0 stl' _ h1 h2)
  dsimp only [divStepExpr, divLoopBody, divEThen, divEElse, divEGrp0Body, divEGrp0Entry,
    divEGrp1Body, divECall64, divELoad64, divELet0, fmpz_mpoly_divexact, fmpz_mpoly_divexact_body,
    Blocks.get]
  have hRemNe : Rem.terms ≠ [] := by
    intro h; rw [h] at hremPos; simp at hremPos
  rcases hRemHead : Rem.terms with _ | ⟨r0, rRest⟩
  · exact absurd hRemHead hRemNe
  -- Step A: if (nv > 0 && mpoly_exp_divides(rem->exps, b->exps, nv) == 0) fail
  refine wp_join0 (fun ml1 => ml1 = ml ∧ mpolyExpDivides r0.exp b0.exp = true)
    (fun _ ml1 ⟨hml1Eq, hExpDivOk⟩ => ?_) (fun Jdiv hJdiv => ?_)
  · rw [hml1Eq]; simp only [Blocks.get]; fsteps_straight
    -- Step B: qc = bi_divmod(pool, rem->coeffs[0], b_lc, rem_slot)
    have hldCR : loadVal ml i64 rem = some cRem := loadVal_cell64 (fperm% hflRem)
    have hldR0 : loadVal ml i64 (cRem + 0#64 * 8#64) =
      some (hsRem[0]'(by rw [hlenR, hRemHead]; simp)) := by
      have h := array64_load_idx_mp (m := ml) (a := cRem) (xs := hsRem ++ cTailR) (i := 0#64)
        (by rw [List.length_append, hlenR, hRemHead]; exact Nat.add_pos_left (Nat.succ_pos _) _)
        (fperm% hflRem)
      simp only [BitVec.toNat_ofNat, Nat.zero_mod,
            List.getElem_append_left
              (by rw [hlenR, hRemHead]; simp : 0 < hsRem.length)] at h; exact h
    have hdR0 : BigInt.Denotes stl (hsRem[0]'(by rw [hlenR, hRemHead]; simp)) r0.coeff := by
      have h := BigIntListDenotes.getElem hdenRem 0 (by rw [hlenR, hRemHead]; simp)
        (by simp [hRemHead])
      simpa [hRemHead, List.getElem_map] using h
    have hdBlcL : BigInt.Denotes stl blc b0.coeff :=
      BigInt.Denotes.mono hExtL hdBlc
    have hrslNe0 : rslot ≠ 0#64 := hrslNz
    refine ⟨cRem, hldCR, ?_⟩; fsteps_straight
    refine ⟨hsRem[0]'(by rw [hlenR, hRemHead]; simp), hldR0, ?_⟩; fsteps_straight
    refine wp_call_spec hDivMod ?_; dsimp only [vals, Arg.val]
    refine ⟨stl, r0.coeff, b0.coeff, rvL, _, hwfL, hdR0, hdBlcL,
      by unfold optCell64; simp only [hrslNe0, ↓reduceIte]; fperm hml, ?_⟩
    dsimp only; intro qc rh stl1 ml1 hwf1 hExtL1 hDivRes hml1
    have hExt01 := PoolState.Extends.trans hExtL hExtL1
    unfold optCell64 at hml1; simp only [hrslNe0, ↓reduceIte] at hml1
    have hml1M : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
        FmpzMpolyBinCapPre stl1 qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
        WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
        WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆
        WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
        cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R) ml1 := by
      have h1 :=
        sep_mono (P' := FmpzMpolyBinCapPre stl1 qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB)
        (fun _ hb => FmpzMpolyBinCapPre.mono hExtL1 hb)
        (fperm% hml1 : (FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB
              dQ dA dB ⋆ _) ml1)
      have h2 := sep_mono (P' := WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtL1 hw.1, hw.2⟩)
        (fperm% h1 : (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml1)
      have h3 := sep_mono (P' := WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL)
        (fun _ hw => ⟨FmpzMpolyAtCap.mono hExtL1 hw.1, hw.2⟩)
        (fperm% h2 : (WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆ _) ml1)
      fperm h3
    -- if (qc == BI_OOM || *rem_slot != BI_ZERO) fail
    fsteps_straight
    refine wp_join0_same (qc = 0#64 ∨ rh ≠ 1#64) (fun _ _ => ?_) (fun Jdf hJdf => ?_)
    · simp only [Blocks.get]; fsteps_straight
      obtain ⟨hsT, hQ0⟩ := hFailLoop stl1 arl dRemL dQtmpL dProdL _ _ _ rh qeL ml1
        hwf1 hExt01 hwfArL hExtArL hqeLL hConsL hml1M
      refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0
    · fbranch hqc0 hqcNz
      · fsteps_straight; exact hJdf (Or.inl hqc0)
      · have hldRs : loadVal ml1 i64 rslot = some rh := loadVal_cell64 (fperm% hml1M)
        fsteps_straight; refine ⟨rh, hldRs, ?_⟩
        fbranch hrhNe1 hrhEq1
        · fsteps_straight; exact hJdf (Or.inr hrhNe1)
        · rcases hDivRes with h0 | ⟨hb0Nz, hdqc, hdrh⟩
          · exact absurd h0 hqcNz
          have hremMod0 : r0.coeff.emod b0.coeff = 0 :=
            (BigInt.Denotes.eq_one_iff (hdrh hrslNe0).2).mp hrhEq1
          have hcoefMul : b0.coeff * (r0.coeff.ediv b0.coeff) = r0.coeff := by
            rw [Int.mul_comm]; exact Int.ediv_mul_cancel (Int.dvd_of_emod_eq_zero hremMod0)
          -- Step C: if (nv > 0) mpoly_exp_sub(qexp, rem->exps, b->exps, nv)
          fsteps_straight
          refine wp_join0 (fun ml2 =>
              ∃ qeL2 : List (BitVec 32),
                qeL2.length = A.nvars ∧
                qeL2.map BitVec.toNat = mpolyExpSub r0.exp b0.exp ∧
                (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl1 ⋆
                 FmpzMpolyBinCapPre stl1 qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                 WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
                 WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆
                 WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
                 cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ R) ml2)
            (fun _ ml2 ⟨qeL2, hqeL2L, hqeL2Map, hml2⟩ => ?_)
            (fun Jsub hJsub => ?_)
          · fsteps_straight
            -- Step D: fmpz_mpoly_push_term(arena, qtmp, qc, qexp)
            have hQtmpRaw :=
              sep_mono (P' := WithDom (FmpzMpolyRawAtCap stl1 qtmp Qp alQtmpL) dQtmpL)
                (fun _ hw => ⟨hw.1.2, hw.2⟩)
                (fperm% hml2 :
                  (WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆ _) ml2)
            refine wp_call_spec hPush ?_; dsimp only [vals, Arg.val]
            refine ⟨stl1, arl, Qp, r0.coeff.ediv b0.coeff, alQtmpL, qeL2, dQtmpL, _,
              hwf1, hwfArL, hdqc, by rw [hqeL2L, hQpNv],
              by rw [hQpNv]; fperm hQtmpRaw, ?_⟩
            dsimp only; intro rcP arP alQtmpP dQtmpP mP _ hwfArP hExtLP hConsLP
            have hExt0P := ArenaState.Extends.trans hExtArL hExtLP
            have hConsP : ar.clearRetired.Conserves arP (fun _ => False)
                (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpP k ∨ dRemL k) :=
              arena_conserves_iff (fun _ => (or_reord5_4 _ _ _ _ _).symm)
                (arena_conserves_update_left hExtArL hExtLP hwfArP
                  (arena_conserves_iff (fun _ => or_reord5_4 _ _ _ _ _) hConsL) hConsLP)
            refine ⟨fun h1 hmP => ?_, fun h0 hdEq hmP => ?_⟩
            · subst h1; fguard; fsteps_straight
              have hStepMath := mpolyDivexact_step hnvEq hRemNv hQpNv
                hcanB hcanRem
                (by rcases sep_iff.mp (fperm% hml2 :
                      (WithDom (FmpzMpolyAtCap stl1 qtmp Qp alQtmpL) dQtmpL ⋆ _) ml2)
                      with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1)
                hu32B hu32Rem hRemHead hBHead hExpDivOk
                hqeL2Map hcoefMul hDivEq hOrder
              rcases hStepMath with ⟨_, _, _, hcanQp', hDivEq', hOrder', hMeasFn⟩
              let Qp' : FmpzMpoly := ⟨A.nvars,
                    Qp.terms ++ [⟨r0.coeff.ediv b0.coeff, qeL2.map BitVec.toNat⟩]⟩
              rw [hQpNv] at hmP
              have hQp'At :=
                sep_mono (P' := WithDom (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP)
                  (fun _ hw => ⟨⟨hcanQp', hw.1⟩, hw.2⟩)
                  (fperm% hmP : (WithDom
                        (FmpzMpolyRawAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ _) mP)
              -- Step E: if (mul_term == 0 || sub == 0) fail
              refine wp_join0 (fun mFail =>
                  ∃ (stF : PoolState) (arF' : ArenaState)
                    (dRemF dProdF : BitVec 64 → Prop) (PRemF PProdF : Mem 64 → Prop),
                    stF.Wf ∧ st.Extends stF ∧ arF'.Wf ∧ ar.clearRetired.Extends arF' ∧
                    ar.clearRetired.Conserves arF' (fun _ => False)
                      (fun k => dQexp k ∨ dSlot k ∨ dProdF k ∨ dQtmpP k ∨ dRemF k) ∧
                    (FlintArenaAt arena arF' ⋆ MemDom ar.retired ⋆
                     cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stF ⋆
                     FmpzMpolyBinCapPre stF qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                     WithDom PRemF dRemF ⋆
                     WithDom (FmpzMpolyAtCap stF qtmp Qp' alQtmpP) dQtmpP ⋆
                     WithDom PProdF dProdF ⋆
                     cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ R) mFail)
                (fun _ mFail ⟨stF, arF', dRemF, dProdF, PRemF, PProdF,
                    hwfF', hExtF', hwfArF', hExtArF', hConsF', hmFail⟩ => by
                  simp only [Blocks.get]; fsteps_straight
                  obtain ⟨hsT, hQ0⟩ := hFailLoop stF arF' dRemF dQtmpP dProdF PRemF _ PProdF rh
                    qeL2 mFail hwfF' hExtF' hwfArF' hExtArF' hqeL2L hConsF' hmFail
                  refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0)
                (fun Jms hJms => ?_)
              obtain ⟨alB', dB', FB, hFB, hFBmono, hRestB⟩ :=
                fmpzMpolyBinCapPre_focus_b (m := mP) (fperm% hQp'At)
              have hCtxP := mpolyCtxPtrs_pack (m := mP) (fperm% hFB)
              have hProdSl :=
                sep_mono (P' := WithDom (FmpzMpolySlotCap prod alProdL) dProdL)
                  (fun _ hw => ⟨fmpzMpolySlotCapNv_to_slotCap hw.1, hw.2⟩)
                  (fperm% hCtxP :
                    (WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆ _) mP)
              fsteps_straight; refine wp_call_spec hMulTerm ?_; dsimp only [vals, Arg.val]
              refine ⟨pool, arena, stl1, arP, B, r0.coeff.ediv b0.coeff,
                alProdL, alB', qeL2, dProdL, dB', _,
                hwf1, hwfArP, hdqc, by rw [hqeL2L, hnvEq],
                by rw [← hnvEq]; fperm hProdSl, ?_⟩
              dsimp only; intro rcM stlM arM alProdM dProdM mM _ hwfM hExt1M hwfArM hExtPM hConsPM
              have hExt0M := PoolState.Extends.trans hExt01 hExt1M
              have hExtAr0M := ArenaState.Extends.trans hExt0P hExtPM
              have hConsM : ar.clearRetired.Conserves arM (fun _ => False)
                  (fun k => dQexp k ∨ dSlot k ∨ dProdM k ∨ dQtmpP k ∨ dRemL k) :=
                arena_conserves_iff (fun _ => (or_reord5_3 _ _ _ _ _).symm)
                  (arena_conserves_update_left hExt0P hExtPM hwfArM
                    (arena_conserves_iff (fun _ => or_reord5_3 _ _ _ _ _) hConsP) hConsPM)
              refine ⟨fun h1 hmM => ?_, fun h0 hmM => ?_⟩
              · subst h1; fguard; fsteps_straight
                rw [← hnvEq] at hmM
                have hFBm := sep_mono (P' := FB stlM) (fun _ hf => hFBmono stl1 stlM _ hExt1M hf)
                  (fperm% hmM : (FB stl1 ⋆ _) mM)
                have hBinM := hRestB stlM mM _ hExt1M (fperm% hFBm)
                have hRemM := sep_mono (P' := WithDom (FmpzMpolyAtCap stlM rem Rem alRemL) dRemL)
                  (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt1M hw.1, hw.2⟩)
                  (fperm% hBinM : (WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆
                        _) mM)
                have hQtmpM :=
                  sep_mono (P' := WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP)
                  (fun _ hw => ⟨FmpzMpolyAtCap.mono hExt1M hw.1, hw.2⟩)
                  (fperm% hRemM : (WithDom
                        (FmpzMpolyAtCap stl1 qtmp Qp' alQtmpP) dQtmpP ⋆ _) mM)
                let Prod := mpolyMulTermSpec B (r0.coeff.ediv b0.coeff) (qeL2.map BitVec.toNat)
                have hu32Prod : mpolyExpsU32 Prod.terms := by
                  obtain ⟨_, _, _, _, _, _, hu32, _, _, _, _, _, _, _, _, _⟩ :=
                    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ hp => hp.2)
                      (fperm% hQtmpM : (WithDom
                            (FmpzMpolyAtCap stlM prod Prod alProdM) dProdM ⋆ _) mM))
                  exact hu32
                have hNeRP : rem ≠ prod := by
                  have h1 : (WithDom (FmpzMpolyAtCap stlM rem Rem alRemL) dRemL ⋆
                      (WithDom (FmpzMpolyAtCap stlM prod Prod alProdM) dProdM ⋆
                       (MpolyCtxPtrs ctx pool arena stlM arM ⋆ MemDom ar.retired ⋆
                        FmpzMpolyBinCapPre stlM qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                        WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP ⋆
                        cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ R))) mM := fperm% hQtmpM
                  have h2 := sep_mono (P' := FmpzMpolyAt stlM rem Rem)
                    (fun _ hw => fmpzMpolyAtCap_to_at hw.1) h1
                  have h3 := sep_mono (P' := FmpzMpolyAt stlM prod Prod)
                    (fun _ hw => fmpzMpolyAtCap_to_at hw.1) (fperm% h2 :
                      (WithDom (FmpzMpolyAtCap stlM prod Prod alProdM) dProdM ⋆
                       (FmpzMpolyAt stlM rem Rem ⋆
                        (MpolyCtxPtrs ctx pool arena stlM arM ⋆ MemDom ar.retired ⋆
                         FmpzMpolyBinCapPre stlM qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                         WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP ⋆
                         cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ R))) mM)
                  exact fmpzMpolyAt_at_ne (m := mM) (fperm% h3)
                have hSubPre :
                  (FmpzMpolyBinCapPre stlM rem rem prod Rem Prod alRemL alRemL alProdM dRemL dRemL
                    dProdM ⋆
                    (MpolyCtxPtrs ctx pool arena stlM arM ⋆ MemDom ar.retired ⋆
                     FmpzMpolyBinCapPre stlM qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                     WithDom (FmpzMpolyAtCap stlM qtmp Qp' alQtmpP) dQtmpP ⋆
                     cell64 rslot rh ⋆ optExpArrayAt qexp A.nvars qeL2 ⋆ R)) mM :=
                  fmpzMpolyBinCapPre_self_left hNeRP (fperm% hQtmpM)
                refine wp_call_spec hSubCap ?_; dsimp only [vals, Arg.val]
                refine ⟨pool, arena, stlM, arM, Rem, Prod, alRemL, alRemL, alProdM,
                  dRemL, dRemL, dProdM, _, hwfM, hwfArM,
                  by dsimp [Prod, mpolyMulTermSpec, mpolyCanon]; exact hRemNv.trans hnvEq,
                  fperm% hSubPre, ?_⟩
                dsimp only;
                intro rcSub stlS arS alRemS dRemS mS _ hwfS hExtMS hwfArS hExtArMS hConsMS
                have hExt0S := PoolState.Extends.trans hExt0M hExtMS
                have hExtAr0S := ArenaState.Extends.trans hExtAr0M hExtArMS
                have hConsS : ar.clearRetired.Conserves arS (fun _ => False)
                    (fun k => dQexp k ∨ dSlot k ∨ dProdM k ∨ dQtmpP k ∨ dRemS k) :=
                  arena_conserves_iff (fun _ => (or_reord5_5 _ _ _ _ _).symm)
                    (arena_conserves_update_left hExtAr0M hExtArMS hwfArS
                      (arena_conserves_iff (fun _ => or_reord5_5 _ _ _ _ _) hConsM) hConsMS)
                refine ⟨fun h1 hmS => ?_, fun h0 hmS => ?_⟩
                · subst h1; fguard; fsteps_straight
                  unfold FmpzMpolyBinCapPost FmpzMpolyBinCapRest at hmS
                  simp only [hNeRP, ↓reduceIte] at hmS
                  fsep_apply [mpolyCtxPtrs_unpack, FmpzMpolyBinCapPre.mono hExtMS,
                    withDom_mono_pred (D := dQtmpP) (fun _ ha => FmpzMpolyAtCap.mono hExtMS ha),
                    withDom_mono_pred (P := FmpzMpolyAtCap stlS prod Prod alProdM)
                      (P' := FmpzMpolySlotCapNv prod A.nvars alProdM) (D := dProdM) (fun _ ha => by
                        have h := fmpzMpolyAtCap_to_slotCapNv ha
                        dsimp [Prod, mpolyMulTermSpec, mpolyCanon] at h; rwa [← hnvEq] at h)] at hmS
                  exact hBack (mpolyLeadMeasure (mpolySub Rem Prod)) () mS
                    (by rw [← hMeas]; exact hMeasFn hu32Prod)
                    ⟨stlS, arS, mpolySub Rem Prod, Qp', alRemS, alQtmpP, alProdM,
                     dRemS, dQtmpP, dProdM, rh, qeL2, rfl, hwfS, hExt0S, hwfArS, hExtAr0S,
                     by dsimp [mpolySub, mpolyCanon]; exact hRemNv, rfl, hqeL2L,
                     hDivEq', hOrder', hConsS, fperm% hmS⟩
                · subst h0; fguard; fsteps_straight
                  unfold FmpzMpolyBinCapFail FmpzMpolyBinCapRest at hmS
                  simp only [hNeRP, ↓reduceIte] at hmS
                  fsep_apply [mpolyCtxPtrs_unpack, FmpzMpolyBinCapPre.mono hExtMS,
                    withDom_mono_pred (D := dQtmpP)
                      (fun _ ha => FmpzMpolyAtCap.mono hExtMS ha)] at hmS
                  exact hJms mS ⟨stlS, arS, dRemS, dProdM, _, _,
                    hwfS, hExt0S, hwfArS, hExtAr0S, hConsS, fperm% hmS⟩
              · subst h0; fguard; fsteps_straight
                rw [← hnvEq] at hmM
                fsep_apply [mpolyCtxPtrs_unpack,
                  fun m0 (hf : FB stl1 m0) => hFBmono stl1 stlM m0 hExt1M hf,
                  withDom_mono_pred (D := dQtmpP)
                    (fun _ ha => FmpzMpolyAtCap.mono hExt1M ha)] at hmM
                have hBinM := hRestB stlM mM _ hExt1M (fperm% hmM)
                exact hJms mM ⟨stlM, arM, dRemL, dProdM, _, _,
                  hwfM, hExt0M, hwfArM, hExtAr0M, hConsM, fperm% hBinM⟩
            · subst h0; subst dQtmpP; fguard; fsteps_straight
              rw [hQpNv] at hmP
              obtain ⟨hsT, hQ0⟩ := hFailLoop stl1 arP dRemL dQtmpL dProdL _ _ _ rh qeL2 mP
                hwf1 hExt01 hwfArP hExt0P hqeL2L hConsP (fperm% hmP)
              refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0
          · -- Compute `if (nv > 0) mpoly_exp_sub(qexp, rem->exps, b->exps, nv)`
            fbranch hnvPos hnvZ
            · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
              obtain ⟨_, eR1, _, _, _, _, _, _, _, _, _, _, _, _, _, hflR1⟩ :=
                fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                  (fperm% hml1M :
                    (WithDom (FmpzMpolyAtCap stl1 rem Rem alRemL) dRemL ⋆ _) ml1))
              have hldER1 : loadVal ml1 i64 (rem + 8#64) = some eR1 :=
                loadVal_cell64 (fperm% hflR1)
              obtain ⟨_, _, _, _, _, _, _, eB1, _, _, _, _, hldEB1, _⟩ :=
                fmpzMpolyBinCapPre_read_b (m := ml1) (fperm% hml1M)
              fsteps_straight; refine ⟨eR1, hldER1, ?_⟩; fsteps_straight; refine ⟨eB1, hldEB1, ?_⟩
              fsteps_straight; refine wp_call_spec hExpSub ?_; dsimp only [vals, Arg.val]
              exact mpoly_focus_expSub_lead hnvEq hRemNv hnvGt0 hRemHead hBHead
                hExpDivOk hqeLL hldER1 hldEB1 (fperm% hml1M)
                (fun qeL2 ml2 hqeL2L hqeL2Map hml2 => by
                  fsteps_straight; exact hJsub ml2 ⟨qeL2, hqeL2L, hqeL2Map, fperm% hml2⟩)
            · have hnv0 : A.nvars = 0 := by
                have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
                rw [hnvANat] at this; exact this
              have hr0E : r0.exp = [] := List.eq_nil_of_length_eq_zero
                (((hcanRem.1 r0
                   (by rw [hRemHead]; exact List.mem_cons_self ..)).2.trans hRemNv).trans hnv0)
              have hb0E : b0.exp = [] := List.eq_nil_of_length_eq_zero
                (((hcanB.1 b0
                   (by rw [hBHead]; exact List.mem_cons_self ..)).2.trans hnvEq.symm).trans hnv0)
              have hqeNil : qeL = [] := List.eq_nil_of_length_eq_zero (hqeLL.trans hnv0)
              fsteps_straight
              exact hJsub ml1 ⟨qeL, hqeLL, by simp [hqeNil, hr0E, hb0E, mpolyExpSub], hml1M⟩
  · -- `if (nv > 0 && mpoly_exp_divides(rem->exps, b->exps, nv) == 0)`
    fbranch hnvPos hnvZ
    · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
      have hldER : loadVal ml i64 (rem + 8#64) = some eRem := loadVal_cell64 (fperm% hflRem)
      obtain ⟨_, _, _, _, _, _, _, eBL, _, _, _, _, hldEBL, _⟩ :=
        fmpzMpolyBinCapPre_read_b (m := ml) (fperm% hml)
      fsteps_straight; refine ⟨eRem, hldER, ?_⟩; fsteps_straight; refine ⟨eBL, hldEBL, ?_⟩
      fsteps_straight; refine wp_call_spec hExpDiv ?_; dsimp only [vals, Arg.val]
      refine mpoly_focus_expDiv_lead hnvEq hRemNv hnvGt0 hRemHead hBHead
        hldER hldEBL (fperm% hml) ?_
      fbranch hdiv0 hdivNz
      · obtain ⟨hsT, hQ0⟩ := hFailLoop stl arl dRemL dQtmpL dProdL _ _ _ rvL qeL ml
          hwfL hExtL hwfArL hExtArL hqeLL hConsL hml
        fsteps_straight; refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0
      · have hdivT : mpolyExpDivides r0.exp b0.exp = true := by
          cases hd : mpolyExpDivides r0.exp b0.exp with
          | true => rfl
          | false => simp [hd] at hdivNz
        fsteps_straight; exact hJdiv ml ⟨rfl, hdivT⟩
    · have hnv0 : A.nvars = 0 := by
        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
        rw [hnvANat] at this; exact this
      have hr0E : r0.exp = [] := List.eq_nil_of_length_eq_zero
        (((hcanRem.1 r0 (by rw [hRemHead]; exact List.mem_cons_self ..)).2.trans hRemNv).trans hnv0)
      have hb0E : b0.exp = [] := List.eq_nil_of_length_eq_zero
        (((hcanB.1 b0 (by rw [hBHead]; exact List.mem_cons_self ..)).2.trans hnvEq.symm).trans hnv0)
      fsteps_straight; exact hJdiv ml ⟨rfl, by simp [hr0E, hb0E, mpolyExpDivides]⟩

private theorem divexact_loop_exit_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    {ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp : Val i64}
    {st stl : PoolState} {ar arl : ArenaState} {A B Rem Qp : FmpzMpoly}
    {allocQ allocA allocB alRemL alQtmpL alProdL : Nat}
    {dQ dA dB dQexp dSlot dRemL dQtmpL dProdL : BitVec 64 → Prop}
    {rvL : BitVec 64} {qeL : List (BitVec 32)} {R : Mem 64 → Prop} {ml : Mem 64}
    (hwfAr : ar.Wf) (hnvEq : A.nvars = B.nvars) (hnvALt : A.nvars < 2 ^ 64)
    (h4nvLt : 4 * A.nvars < 2 ^ 64) (hcanB : mpolyIsCanonical B) (hBNe : B.terms ≠ [])
    (hdSlot5 : dSlot = inRange rslot 8)
    (hdQexp5 : dQexp = (if A.nvars = 0 then (fun _ => False) else inRange qexp (4 * A.nvars)))
    (hwfL : stl.Wf) (hExtL : st.Extends stl) (hwfArL : arl.Wf)
    (hExtArL : ar.clearRetired.Extends arl)
    (hRemNv : Rem.nvars = A.nvars) (hQpNv : Qp.nvars = A.nvars) (hqeLL : qeL.length = A.nvars)
    (hDivEq : mpolyAdd (mpolyMul Qp B) Rem = A)
    (hConsL : ar.clearRetired.Conserves arl (fun _ => False)
      (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k))
    (hRemLenNat : (BitVec.ofNat 64 Rem.terms.length).toNat = Rem.terms.length)
    (hremZero : ¬0 < (BitVec.ofNat 64 Rem.terms.length).toNat)
    (hml : (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
      FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
      WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
      WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
      WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
      cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R) ml)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (ar' : ArenaState) (allocQ' : Nat)
        (dQ' : BitVec 64 → Prop) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' → ar'.Wf → ar.Extends ar' →
        ar.Conserves ar' dQ dQ' →
        (rc = 1#64 → ∀ Qp' : FmpzMpoly, B.terms ≠ [] → Qp'.nvars = A.nvars → mpolyMul Qp' B = A →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆
           FmpzMpolyBinCapPost st' qPtr aPtr bPtr A B Qp' allocQ' allocA allocB dQ' dA dB ⋆ R) m' →
          Q (1#64, ()) m') ∧
        (rc = 0#64 →
          (MpolyCtxPtrs ctx pool arena st' ar' ⋆
           FmpzMpolyBinCapFail st' qPtr aPtr bPtr A B allocQ' allocA allocB dQ' dA dB ⋆ R) m' →
          Q (0#64, ()) m')) :
    wp Γ Q X (divExitExpr ctx qPtr aPtr bPtr (BitVec.ofNat 64 A.nvars) arena pool
      (BitVec.ofNat 64 ar.top) rem qtmp prod rslot qexp) ml := by
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  dsimp only [divExitExpr, divLoopBody, divEThen, divEElse, divEGrp0Body, divEGrp0Entry,
    divEGrp1Body, divECall64, divELoad64, divELet0, fmpz_mpoly_divexact, fmpz_mpoly_divexact_body,
    Blocks.get]
  have hRemNil : Rem.terms = [] := List.eq_nil_of_length_eq_zero (by
    have : (BitVec.ofNat 64 Rem.terms.length).toNat = 0 := by
      have : BitVec.ofNat 64 Rem.terms.length = 0#64 := by
        apply BitVec.eq_of_toNat_eq; simpa using hremZero
      rw [this]; rfl
    rw [hRemLenNat] at this; exact this)
  have hRemZ : Rem = mpolyZero A.nvars := by
    cases Rem; simp at hRemNil hRemNv; subst hRemNil; subst hRemNv; rfl
  have hMulEqA : mpolyMul Qp B = A := by
    have hcanQB : mpolyIsCanonical (mpolyMul Qp B) :=
      mpolyMul_isCanonical
        (fun t ht => by
          rcases sep_iff.mp (by fperm hml :
              (WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆ _) ml)
            with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact (ha.1.1 t ht).2)
        (fun t ht => (hcanB.1 t ht).2) (hQpNv.trans hnvEq)
    rw [hRemZ, ← hQpNv] at hDivEq
    have h1 : mpolyAdd (mpolyMul Qp B) (mpolyZero Qp.nvars) = mpolyMul Qp B := mpolyAdd_zero hcanQB
    rw [h1] at hDivEq; exact hDivEq
  obtain ⟨nvQ, hExtRes⟩ := fmpzMpolyBinCapPre_extract_res (by fperm hml :
    (FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ _) ml)
  have hBufQ : ∃ nQ csQ esQ, csQ.length = allocQ ∧
      (WithDom (FmpzMpolyBufAt qPtr nvQ nQ csQ esQ) dQ ⋆
       (FmpzMpolyBinCapRest stl qPtr aPtr bPtr A B allocA allocB dA dB ⋆
        WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
        WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
        WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
        cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆
        FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ R)) ml := by
    rcases sep_iff.mp (by fperm hExtRes :
        (WithDom (FmpzMpolySlotCapNv qPtr nvQ allocQ) dQ ⋆
         (FmpzMpolyBinCapRest stl qPtr aPtr bPtr A B allocA allocB dA dB ⋆
          WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆
          WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
          WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
          cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆
          FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
          cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ R)) ml)
      with ⟨mA, mB, hu, hd, ⟨⟨nQ, csQ, esQ, hlQ, hbQ⟩, hdQ⟩, hB⟩
    exact ⟨nQ, csQ, esQ, hlQ, sep_iff.mpr ⟨mA, mB, hu, hd, ⟨hbQ, hdQ⟩, hB⟩⟩
  obtain ⟨nQ, csQ, esQ, hcsQLen, hmBufQ⟩ := hBufQ
  obtain ⟨cQ, eQ, _, hcsQLt, hnvQLt, _, _, _, hflatQ⟩ :=
    fmpzMpolyBufAt_withDom_unpack hmBufQ
  have hnvQNat : (BitVec.ofNat 64 nvQ).toNat = nvQ := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvQLt]
  have hallocQNat : (BitVec.ofNat 64 allocQ).toNat = allocQ := div_bv64_lt56 (hcsQLen ▸ hcsQLt)
  have hldNvQ : loadVal ml i64 (qPtr + 32#64) = some (BitVec.ofNat 64 nvQ) :=
    loadVal_cell64 (fperm% hflatQ)
  have hldAlQ : loadVal ml i64 (qPtr + 24#64) = some (BitVec.ofNat 64 allocQ) := by
    rw [hcsQLen] at hflatQ; exact loadVal_cell64 (fperm% hflatQ)
  obtain ⟨_, _, _, _, _, _, _, _, hlenQp, halQp, hltQp, _, _, _, _, hflQp⟩ :=
    fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
      (fperm% hExtRes :
        (WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆ _) ml))
  have hQpLenNat : (BitVec.ofNat 64 Qp.terms.length).toNat = Qp.terms.length :=
    div_bv64_lt56 (Nat.lt_of_le_of_lt (hlenQp ▸ halQp ▸ Nat.le_add_right _ _) hltQp)
  have hldLenQtmp : loadVal ml i64 (qtmp + 16#64) =
      some (BitVec.ofNat 64 Qp.terms.length) := loadVal_cell64 (fperm% hflQp)
  fsteps_straight
  refine wp_join0_same (nvQ ≠ A.nvars ∨ allocQ < Qp.terms.length)
    (fun _ _ => ?_) (fun Jst hJst => ?_)
  · simp only [Blocks.get]; fsteps_straight
    have hd1 := withDom_sep_to_memDom (fperm% hExtRes :
      (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml)
    have hd2 := withDom_sep_to_memDom (fperm% hd1 :
      (WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆ _) ml)
    have hd3 := cell64_to_memDom_inRange (fperm% hd2 : (cell64 rslot rvL ⋆ _) ml)
    rw [← hdSlot5] at hd3
    have hd4 := optExpArrayAt_to_memDom hqeLL h4nvLt (fperm% hd3 :
      (optExpArrayAt qexp A.nvars qeL ⋆ _) ml)
    rw [← hdQexp5] at hd4
    have hmA := memDom_merge (fperm% hd4 : (MemDom dProdL ⋆ MemDom dRemL ⋆ _) ml)
    have hmB := memDom_merge (fperm% hmA :
      (MemDom dSlot ⋆ MemDom (fun k => dProdL k ∨ dRemL k) ⋆ _) ml)
    have hmC := memDom_merge (fperm% hmB :
      (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProdL k ∨ dRemL k) ⋆ _) ml)
    let dDead : BitVec 64 → Prop := fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dRemL k
    obtain ⟨cT', eT', ar', dQ', h0, h1, h2, h3, h4, hs0, hs1, hs2, hs3, hs4,
      hwf', hExt', hCons', hmPost⟩ :=
      fmpzMpolyBinCap_steal_tmp (m := ml) (dDead := dDead) hwfArL hExtArL
        (arena_conserves_iff (fun _ => or_reord5_4 _ _ _ _ _) hConsL)
        (by dsimp [dDead]; fperm hmC)
    rw [hQpNv] at hmPost
    have hCtx' := mpolyCtxPtrs_pack (m := storeMem (storeMem (storeMem (storeMem
        (storeMem ml i64 qPtr cT') i64 (qPtr + 8#64) eT')
        i64 (qPtr + 16#64) (BitVec.ofNat 64 Qp.terms.length))
        i64 (qPtr + 24#64) (BitVec.ofNat 64 alQtmpL))
        i64 (qPtr + 32#64) (BitVec.ofNat 64 A.nvars))
      (fperm% hmPost)
    refine ⟨cT', h0, ?_⟩; fsteps_straight; refine ⟨hs0, ?_⟩
    fsteps_straight; refine ⟨eT', h1, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 Qp.terms.length, h2, ?_⟩
    fsteps_straight; refine ⟨hs2, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 alQtmpL, h3, ?_⟩
    fsteps_straight; refine ⟨hs3, ?_⟩; fsteps_straight; refine ⟨hs4, ?_⟩
    dsimp only [Arg.val]; fsteps_straight
    exact (hQ 1#64 stl ar' alQtmpL dQ' _ (Or.inr rfl) hwfL hExtL hwf' hExt' hCons').1
      rfl Qp hBNe hQpNv hMulEqA (fperm% hCtx')
  · fsteps_straight; refine ⟨BitVec.ofNat 64 nvQ, hldNvQ, ?_⟩
    fbranch hnvQ_eq hnvQ_ne
    · have hnvQEqNat : nvQ = A.nvars := by
        have := congrArg BitVec.toNat hnvQ_eq; rw [hnvQNat, hnvANat] at this; exact this
      fsteps_straight; refine ⟨BitVec.ofNat 64 allocQ, hldAlQ, ?_⟩
      fsteps_straight; refine ⟨BitVec.ofNat 64 Qp.terms.length, hldLenQtmp, ?_⟩
      fbranch halGe halLt
      · have halGeNat : Qp.terms.length ≤ allocQ := by
          rw [hallocQNat, hQpLenNat] at halGe; exact halGe
        have hNeQtmp : qPtr ≠ qtmp := fmpzMpolySlotCapNv_atCap_ne (m := ml) (fperm% hExtRes)
        have hUnaryPre : (FmpzMpolyUnaryCapPre stl qPtr qtmp Qp nvQ allocQ alQtmpL dQ dQtmpL ⋆
            (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
             FmpzMpolyBinCapRest stl qPtr aPtr bPtr A B allocA allocB dA dB ⋆
             WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆
             WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆
             cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆ R)) ml := by
          unfold FmpzMpolyUnaryCapPre; simp only [hNeQtmp, ↓reduceIte]; fperm hExtRes
        fsteps_straight; refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
        refine ⟨stl, arl, Qp, nvQ, allocQ, alQtmpL, dQ, dQtmpL, _,
          hwfL, hwfArL, fperm% hUnaryPre, ?_⟩
        dsimp only; intro rcSet arSet alSet dQSet mSet _ _ _ _ hNoRealloc
        have ⟨hrc1, harEq, hdEq, halEq⟩ :=
          hNoRealloc (Or.inr ⟨by rw [hQpNv, hnvQEqNat], halGeNat⟩)
        refine ⟨fun _ hmSet => ?_, fun h0 _ => absurd (hrc1.symm.trans h0) (by decide)⟩
        subst arSet; subst dQSet; subst alSet
        unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hmSet
        simp only [hNeQtmp, ↓reduceIte] at hmSet
        have h1 := withDom_sep_to_memDom (fperm% hmSet :
          (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) mSet)
        have h2 := withDom_sep_to_memDom (fperm% h1 :
          (WithDom (FmpzMpolyAtCap stl qtmp Qp alQtmpL) dQtmpL ⋆ _) mSet)
        have h3 := withDom_sep_to_memDom (fperm% h2 :
          (WithDom (FmpzMpolySlotCapNv prod A.nvars alProdL) dProdL ⋆ _) mSet)
        have h4 := cell64_to_memDom_inRange (fperm% h3 : (cell64 rslot rvL ⋆ _) mSet)
        rw [← hdSlot5] at h4
        have h5 := optExpArrayAt_to_memDom hqeLL h4nvLt (fperm% h4 :
          (optExpArrayAt qexp A.nvars qeL ⋆ _) mSet)
        rw [← hdQexp5] at h5
        have hmA := memDom_merge (fperm% h5 : (MemDom dQtmpL ⋆ MemDom dRemL ⋆ _) mSet)
        have hmB := memDom_merge (fperm% hmA :
          (MemDom dProdL ⋆ MemDom (fun k => dQtmpL k ∨ dRemL k) ⋆ _) mSet)
        have hmC := memDom_merge (fperm% hmB :
          (MemDom dSlot ⋆ MemDom (fun k => dProdL k ∨ dQtmpL k ∨ dRemL k) ⋆ _) mSet)
        have hmD := memDom_merge (fperm% hmC :
          (MemDom dQexp ⋆ MemDom (fun k => dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ⋆ _) mSet)
        have hcov : ∀ k, ((dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) ∨ arl.retired k) ↔
            inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (arl.top - ar.top) k := by
          intro k; have hc := hConsL k
          dsimp only [ArenaState.clearRetired, ArenaState.Delta] at hc
          simp only [false_or] at hc ⊢; exact hc
        obtain ⟨hstTop, hmRel⟩ := arena_release_frame (arenaPtr := arena) (ar0 := ar)
          (arF := arl) (m := mSet) hwfArL hExtArL.1 hExtArL.2.1 hExtArL.2.2.1 hcov
          (fperm% hmD)
        have hCtx' :=
          mpolyCtxPtrs_pack (m := storeMem mSet i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
          (fperm% hmRel)
        have hPost : (MpolyCtxPtrs ctx pool arena stl ar ⋆
            FmpzMpolyBinCapPost stl qPtr aPtr bPtr A B Qp allocQ allocA allocB dQ dA dB ⋆ R)
            (storeMem mSet i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
          unfold FmpzMpolyBinCapPost; fperm hCtx'
        fsteps_straight; refine ⟨hstTop, ?_⟩; dsimp only [Arg.val]; fsteps_straight
        exact (hQ 1#64 stl ar allocQ dQ _ (Or.inr rfl) hwfL hExtL hwfAr
          (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dQ)).1
          rfl Qp hBNe hQpNv hMulEqA hPost
      · fsteps_straight; exact hJst (Or.inr (by rw [hallocQNat, hQpLenNat] at halLt; exact halLt))
    · fsteps_straight; exact hJst (Or.inl (fun h => hnvQ_ne (by rw [h])))

/-- `fmpz_mpoly_divexact(ctx, q, a, b) -> {0, 1}`: aliasing-safe exact division verifying
`Qp * B = A` with strict `mpolyLeadMeasure` termination. -/
theorem fmpz_mpoly_divexact_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpz_mpoly_arena_alloc" fmpzPolyArenaAllocSpec)
    (hAllocTemp : Γ.Has "fmpz_mpoly_alloc_temp" fmpzMpolyAllocTempSpec)
    (hSet : Γ.Has "fmpz_mpoly_set" fmpzMpolySetSpec)
    (hExpDiv : Γ.Has "mpoly_exp_divides" mpolyExpDividesSpec)
    (hDivMod : Γ.Has "bi_divmod" biDivModOomSpec)
    (hExpSub : Γ.Has "mpoly_exp_sub" mpolyExpSubSpec)
    (hPush : Γ.Has "fmpz_mpoly_push_term" fmpzMpolyPushTermSpec)
    (hMulTerm : Γ.Has "fmpz_mpoly_mul_term" fmpzMpolyMulTermSpec)
    (hSubCap : Γ.Has "fmpz_mpoly_sub" fmpzMpolySubCapSpec) :
    ∀ xs m Q X, fmpzMpolyDivexactSpec xs m Q X →
      Func.wp Γ fmpz_mpoly_divexact.body xs m Q X := by
  rintro ⟨ctx, qPtr, aPtr, bPtr, ⟨⟩⟩ m Q X
    ⟨pool, arena, st, ar, A, B, allocQ, allocA, allocB, dQ, dA, dB, R,
     hwfSt, hwfAr, hnvEq, hm, hQ⟩
  have hUnpCtx := mpolyCtxPtrs_unpack (by fperm hm :
    (MpolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  obtain ⟨hcanA, hu32A, hnvALt, hlaLt, hldLenA, hldNvA, cA, eA, hsA, hlenA, hdenA,
    hldCA, hldEA, hldAi⟩ := fmpzMpolyBinCapPre_read_a (m := m) (by fperm hUnpCtx)
  obtain ⟨hcanB, hu32B, hnvBLt, hlbLt, hldLenB, hldNvB, cB, eB, hsB, hlenB, hdenB,
    hldCB, hldEB, hldBi⟩ := fmpzMpolyBinCapPre_read_b (m := m) (by fperm hUnpCtx)
  have hnvANat : (BitVec.ofNat 64 A.nvars).toNat = A.nvars := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvALt]
  have hlaNat : (BitVec.ofNat 64 A.terms.length).toNat = A.terms.length := div_bv64_lt56 hlaLt
  have hlbNat : (BitVec.ofNat 64 B.terms.length).toNat = B.terms.length := div_bv64_lt56 hlbLt
  have hldAr : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hUnpCtx)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hUnpCtx)
  dsimp only [Func.wp, fmpz_mpoly_divexact, fmpz_mpoly_divexact_body]
  fsteps_straight; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.nvars, hldNvB, ?_⟩
  have hnvEqBv : BitVec.ofNat 64 A.nvars = BitVec.ofNat 64 B.nvars := by rw [hnvEq]
  fguard
  fsteps_straight; refine ⟨BitVec.ofNat 64 B.terms.length, hldLenB, ?_⟩
  fbranch hlb0 hlbNz
  · have hFail := fmpzMpolyBinCapPre_to_fail (fperm% hm :
      (FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ _) m)
    fsteps_straight
    exact (hQ 0#64 st ar allocQ dQ m (Or.inl rfl) hwfSt (PoolState.Extends.refl st)
      hwfAr (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dQ)).2 rfl
      (fperm% hFail)
  · have hBNe : B.terms ≠ [] := fun h => hlbNz (by rw [h]; rfl)
    have hBPos : 0 < B.terms.length := list_length_pos_of_ne_nil hBNe
    fsteps_straight; refine ⟨BitVec.ofNat 64 A.nvars, hldNvA, ?_⟩
    fsteps_straight; refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
    fbranch hla0 hlaNz
    · have hANil : A.terms = [] := List.eq_nil_of_length_eq_zero (by
        have := congrArg BitVec.toNat hla0; rw [hlaNat] at this; exact this)
      have hAZero : A = mpolyZero A.nvars := by cases A; simp at hANil; subst hANil; rfl
      obtain ⟨nvQ, hExtQ⟩ := fmpzMpolyBinCapPre_extract_res (fperm% hUnpCtx :
        (FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ _) m)
      obtain ⟨hnvQLt, hldNvQ, hSameNv, hDiffNv⟩ := fmpzMpolySlotCapNv_zero_reset hwfAr hnvALt
        (fperm% hExtQ :
          (FlintArenaAt arena ar ⋆ WithDom (FmpzMpolySlotCapNv qPtr nvQ allocQ) dQ ⋆ _) m)
      have hnvQNat : (BitVec.ofNat 64 nvQ).toNat = nvQ := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hnvQLt]
      fsteps_straight
      refine wp_join0 (fun m1 =>
          ∃ (ar1 : ArenaState) (alloc1 : Nat) (dQ1 : BitVec 64 → Prop),
            ar1.Wf ∧ ar.Extends ar1 ∧ ar.Conserves ar1 dQ dQ1 ∧
            storeOk m1 i64 (qPtr + 16#64) ∧
            (FlintArenaAt arena ar1 ⋆
             WithDom (FmpzMpolyAtCap st qPtr (mpolyZero A.nvars) alloc1) dQ1 ⋆
             FmpzMpolyBinCapRest st qPtr aPtr bPtr A B allocA allocB dA dB ⋆
             cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆ R)
              (storeMem m1 i64 (qPtr + 16#64) 0#64))
        (fun _ m1 ⟨ar1, alloc1, dQ1, hwf1, hExt1, hCons1, hstL, hm2⟩ => by
          simp only [Blocks.get]; fsteps_straight
          have hCtx1 := mpolyCtxPtrs_pack (m := storeMem m1 i64 (qPtr + 16#64) 0#64)
            (fperm% hm2)
          have hPost : (MpolyCtxPtrs ctx pool arena st ar1 ⋆
              FmpzMpolyBinCapPost st qPtr aPtr bPtr A B (mpolyZero A.nvars) alloc1 allocA allocB
                dQ1 dA dB ⋆ R) (storeMem m1 i64 (qPtr + 16#64) 0#64) := by
            unfold FmpzMpolyBinCapPost; fperm hCtx1
          have hmul0 : mpolyMul (mpolyZero A.nvars) B = A := by
            rw [hnvEq, mpolyZero_mul (fun t ht => (hcanB.1 t ht).2), ← hnvEq, hAZero]; rfl
          refine ⟨hstL, ?_⟩; dsimp only [Arg.val]; fsteps_straight
          exact (hQ 1#64 st ar1 alloc1 dQ1 _ (Or.inr rfl) hwfSt
            (PoolState.Extends.refl st) hwf1 hExt1 hCons1).1 rfl (mpolyZero A.nvars) hBNe rfl
            hmul0 hPost)
        (fun J0 hJ0 => ?_)
      fsteps_straight; refine ⟨BitVec.ofNat 64 nvQ, hldNvQ, ?_⟩
      fbranch hnvNe hnvEqQ
      · have hneNat : nvQ ≠ A.nvars := fun h => hnvNe (by rw [h])
        obtain ⟨hs0, hs1, hs2, ar1, dQ1, hwf1, hExt1, hCons1, hmZero⟩ := hDiffNv hneNat
        have hz := hmZero st
        fsteps_straight; refine ⟨hs0, ?_⟩; fsteps_straight; refine ⟨hs1, ?_⟩
        dsimp only [Arg.val]; fsteps_straight
        exact hJ0 _ ⟨ar1, 0, dQ1, hwf1, hExt1, hCons1, hs2, fperm% hz⟩
      · have heqNat : nvQ = A.nvars := by
          have := congrArg BitVec.toNat hnvEqQ; rw [hnvQNat, hnvANat] at this; exact this
        obtain ⟨hs2, hmZero⟩ := hSameNv heqNat
        have hz := hmZero st; fsteps_straight
        exact hJ0 m ⟨ar, allocQ, dQ, hwfAr, ArenaState.Extends.refl ar,
          ArenaState.Conserves.refl ar dQ, hs2, fperm% hz⟩
    · have hANe : A.terms ≠ [] := fun h => hlaNz (by rw [h]; rfl)
      have hAPos : 0 < A.terms.length := list_length_pos_of_ne_nil hANe
      have h4nvLt : 4 * A.nvars < 2 ^ 64 := by
        obtain ⟨alA', dA', FA, hFA, _⟩ := fmpzMpolyBinCapPre_focus_a (m := m) (fperm% hUnpCtx)
        obtain ⟨_, _, _, _, _, _, _, _, hlen, hal, _, _, hesBytes, _, _, _⟩ :=
          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
            (fperm% hFA : (WithDom (FmpzMpolyAtCap st aPtr A alA') dA' ⋆ _) m))
        exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left 4 (div_row0_le hlen hal hAPos)) hesBytes
      have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
        loadVal_cell64 (by unfold FlintArenaAt at hUnpCtx; fperm hUnpCtx)
      have hmFrm := arena_enter_frame (arenaPtr := arena) (ar := ar)
        (fperm% hUnpCtx : (FlintArenaAt arena ar ⋆ _) m)
      fsteps_straight; refine ⟨arena, hldAr, ?_⟩
      fsteps_straight; refine ⟨pool, hldPool, ?_⟩
      fsteps_straight; refine ⟨BitVec.ofNat 64 ar.top, hldTop, ?_⟩
      fsteps_straight; refine ⟨BitVec.ofNat 64 A.terms.length, hldLenA, ?_⟩
      -- 1) alloc rem
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt (ArenaState.Wf.clearRetired hwfAr) (fperm% hmFrm)
        fun rem ar1 dRem alRem m1 hwf1 hExt01 hCons1 hm1O => ?_
      rw [hnvANat] at hm1O
      -- 2) alloc qtmp
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_zero_opt (st := st) hwf1 (fperm% hm1O)
        fun qtmp ar2 dQtmp alQtmp m2 hwf2 hExt12 hCons12 hm2O => ?_
      rw [hnvANat] at hm2O
      have hExt02 := ArenaState.Extends.trans hExt01 hExt12
      have hCons2 := arena_conserves_add_temp hExt01 hExt12 hwf2 hCons1 hCons12
      -- 3) alloc prod
      obtain ⟨_, _, _, _, hldLenB2, _, _, _, _, _, _, _, _, _⟩ :=
        fmpzMpolyBinCapPre_read_b (m := m2) (fperm% hm2O)
      fsteps_straight; refine ⟨BitVec.ofNat 64 B.terms.length, hldLenB2, ?_⟩
      fsteps_straight; refine wp_call_spec hAllocTemp ?_; dsimp only [vals, Arg.val]
      refine fmpzMpolyAllocTempSpec_opt hwf2 (fperm% hm2O)
        fun prod ar3 dProd alProd m3 hwf3 hExt23 hCons23 hm3O => ?_
      rw [hnvANat] at hm3O
      have hExt03 := ArenaState.Extends.trans hExt02 hExt23
      have hCons3 := arena_conserves_add_temp hExt02 hExt23 hwf3 hCons2 hCons23
      -- 4) alloc rem_slot (8B)
      fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
      refine fmpzPolyArenaAllocSpec_cell8_opt hwf3 (fperm% hm3O)
        fun rslot ar4 dSlot rVal0 m4 hwf4 hExt34 hCons34 hdSlotEq hm4O => ?_
      have hExt04 := ArenaState.Extends.trans hExt03 hExt34
      have hCons4 := arena_conserves_add_temp hExt03 hExt34 hwf4 hCons3 hCons34
      -- 5) qexp = (nv > 0) ? alloc(nv * 4) : 0
      fsteps_straight
      fjoin_vars (inv := fun qexp m5 =>
        ∃ (ar5 : ArenaState) (dQexp : BitVec 64 → Prop) (qexpWs : List (BitVec 32)),
          ar5.Wf ∧ ar.clearRetired.Extends ar5 ∧
          ar.clearRetired.Conserves ar5 (fun _ => False)
            (fun k => dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem k) ∧
          (A.nvars = 0 → qexp = 0#64 ∧ qexpWs = [] ∧ dQexp = (fun _ => False)) ∧
          (0 < A.nvars → qexp ≠ 0#64 → qexpWs.length = A.nvars ∧
            dQexp = inRange qexp (4 * A.nvars)) ∧
          (FlintArenaAt arena ar5 ⋆
           OptDom qexp (optExpArrayAt qexp A.nvars qexpWs) dQexp ⋆
           OptDom rslot (cell64 rslot rVal0) dSlot ⋆
           OptDom prod (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
           OptDom qtmp (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
           OptDom rem (FmpzMpolySlotCapNv rem A.nvars alRem) dRem ⋆
           MemDom ar.retired ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           BiPool.At pool st ⋆
           FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆ R) m5)
      · rintro ⟨ar5, dQexp, qexpWs, hwf5, hExt05, hCons5, hqe0, hqePos, hm5O⟩
        fsteps_straight
        refine wp_join0_same (rem = 0#64 ∨ qtmp = 0#64 ∨ prod = 0#64 ∨
            rslot = 0#64 ∨ (0 < A.nvars ∧ qexp = 0#64))
          (fun _ _ => ?_) (fun Joom hJoom => ?_)
        · simp only [Blocks.get]; fsteps_straight
          obtain ⟨hsT, hQ0⟩ := divexact_fail_alloc hwf5 hExt05 hCons5 (fperm% hm5O)
            ((hQ 0#64 st ar allocQ dQ _ (Or.inl rfl) hwfSt (PoolState.Extends.refl st) hwfAr
              (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dQ)).2 rfl)
          refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0
        · fbranch hrem0 hremNz
          · fsteps_straight; exact hJoom (Or.inl hrem0)
          · fbranch hqtmp0 hqtmpNz
            · fsteps_straight; exact hJoom (Or.inr (Or.inl hqtmp0))
            · fbranch hprod0 hprodNz
              · fsteps_straight; exact hJoom (Or.inr (Or.inr (Or.inl hprod0)))
              · fbranch hrsl0 hrslNz
                · fsteps_straight; exact hJoom (Or.inr (Or.inr (Or.inr (Or.inl hrsl0))))
                · fsteps_straight
                  refine wp_join0 (fun m5' => m5' = m5 ∧ (0 < A.nvars → qexp ≠ 0#64))
                    (fun _ m5' ⟨hm5'Eq, hqexpOk⟩ => ?_) (fun Jgo hJgo => ?_)
                  · rw [hm5'Eq]; fsteps_straight
                    have hRemU := optDom_unwrap hremNz (fperm% hm5O :
                      (OptDom rem _ dRem ⋆ _) m5)
                    have hQtmpU := optDom_unwrap hqtmpNz (fperm% hRemU :
                      (OptDom qtmp _ dQtmp ⋆ _) m5)
                    have hProdU := optDom_unwrap hprodNz (fperm% hQtmpU :
                      (OptDom prod _ dProd ⋆ _) m5)
                    have hSlotU := optDom_unwrap hrslNz (fperm% hProdU :
                      (OptDom rslot _ dSlot ⋆ _) m5)
                    have hqeLen5 : qexpWs.length = A.nvars := by
                      by_cases hnv : A.nvars = 0
                      · rw [(hqe0 hnv).2.1, hnv]; rfl
                      · exact (hqePos (Nat.pos_of_ne_zero hnv) (hqexpOk (Nat.pos_of_ne_zero hnv))).1
                    have hQexpU : (optExpArrayAt qexp A.nvars qexpWs ⋆
                        WithDom (cell64 rslot rVal0) dSlot ⋆
                        WithDom (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
                        WithDom (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
                        WithDom (FmpzMpolySlotCapNv rem A.nvars alRem) dRem ⋆
                        FlintArenaAt arena ar5 ⋆ MemDom ar.retired ⋆
                        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                        FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                          R) m5 := by
                      by_cases hnv : A.nvars = 0
                      · have hq0 := (hqe0 hnv).1
                        have hrest := optDom_nil_elim (by rw [← hq0]; fperm hSlotU :
                          (OptDom 0#64 (optExpArrayAt qexp A.nvars qexpWs) dQexp ⋆ _) m5)
                        rw [show optExpArrayAt qexp A.nvars qexpWs = emp from by
                              unfold optExpArrayAt; simp only [hnv, ↓reduceIte], emp_sep]
                        fperm hrest
                      · have hqNz := hqexpOk (Nat.pos_of_ne_zero hnv)
                        have h0 := optDom_unwrap hqNz (fperm% hSlotU :
                          (OptDom qexp _ dQexp ⋆ _) m5)
                        have h1 := sep_mono (P' := optExpArrayAt qexp A.nvars qexpWs)
                          (fun _ hw => hw.1) h0
                        fperm h1
                    have hdSlot5 : dSlot = inRange rslot 8 := hdSlotEq hrslNz
                    have hdQexp5 : dQexp = (if A.nvars = 0 then (fun _ =>
                          False) else inRange qexp (4 * A.nvars)) := by
                      by_cases hnv : A.nvars = 0
                      · simp only [hnv, ↓reduceIte]; exact (hqe0 hnv).2.2
                      · simp only [hnv, ↓reduceIte];
                        exact (hqePos (Nat.pos_of_ne_zero hnv) (hqexpOk (Nat.pos_of_ne_zero hnv))).2
                    have hSlotCell : (cell64 rslot rVal0 ⋆
                        optExpArrayAt qexp A.nvars qexpWs ⋆
                        WithDom (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
                        WithDom (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
                        WithDom (FmpzMpolySlotCapNv rem A.nvars alRem) dRem ⋆
                        FlintArenaAt arena ar5 ⋆ MemDom ar.retired ⋆
                        cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                        FmpzMpolyBinCapPre st qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                          R) m5 := by
                      have h0 := sep_mono (P' := cell64 rslot rVal0) (fun _ hw => hw.1)
                        (fperm% hQexpU : (WithDom (cell64 rslot rVal0) dSlot ⋆ _) m5)
                      fperm h0
                    have hQ0Fn : ∀ (stl' : PoolState) (m' : Mem 64), stl'.Wf → st.Extends stl' →
                        (MpolyCtxPtrs ctx pool arena stl' ar ⋆
                         FmpzMpolyBinCapFail stl' qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                           R) m' →
                        Q (0#64, ()) m' :=
                      fun stl' m' h1 h2 => (hQ 0#64 stl' ar allocQ dQ m' (Or.inl rfl) h1 h2 hwfAr
                        (ArenaState.Extends.refl ar) (ArenaState.Conserves.refl ar dQ)).2 rfl
                    have hFailLoop : ∀ (stl : PoolState) (arl : ArenaState)
                        (dRemL dQtmpL dProdL : BitVec 64 → Prop)
                        (PRemL PQtmpL PProdL : Mem 64 → Prop)
                        (rvL : BitVec 64) (qeL : List (BitVec 32)) (ml : Mem 64),
                        stl.Wf → st.Extends stl → arl.Wf → ar.clearRetired.Extends arl →
                        qeL.length = A.nvars →
                        ar.clearRetired.Conserves arl (fun _ => False)
                          (fun k => dQexp k ∨ dSlot k ∨ dProdL k ∨ dQtmpL k ∨ dRemL k) →
                        (FlintArenaAt arena arl ⋆ MemDom ar.retired ⋆
                         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool stl ⋆
                         FmpzMpolyBinCapPre stl qPtr aPtr bPtr A B allocQ allocA allocB dQ dA dB ⋆
                         WithDom PRemL dRemL ⋆ WithDom PQtmpL dQtmpL ⋆ WithDom PProdL dProdL ⋆
                         cell64 rslot rvL ⋆ optExpArrayAt qexp A.nvars qeL ⋆ R) ml →
                        storeOk ml i64 (arena + 8#64) ∧
                        Q (0#64, ()) (storeMem ml i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) :=
                      fun stl arl dRemL dQtmpL dProdL _ _ _ rvL qeL ml h1 h2 h3 h4 h5 h6 h7 =>
                        divexact_fail_loop h4nvLt hdSlot5 hdQexp5 h3 h4 h5 h6 h7 (hQ0Fn stl _ h1 h2)
                    -- Call fmpz_mpoly_set(arena, rem, a)
                    obtain ⟨alA', dA', FA, hFA, hRestA⟩ := fmpzMpolyBinCapPre_focus_a (m := m5)
                      (fperm% hSlotCell)
                    have hNeRemA : rem ≠ aPtr :=
                      fmpzMpolySlotCapNv_atCap_ne (m := m5) (fperm% hFA)
                    have hSetPre : (FmpzMpolyUnaryCapPre st rem aPtr A A.nvars alRem alA' dRem dA' ⋆
                        (FlintArenaAt arena ar5 ⋆ FA st ⋆ MemDom ar.retired ⋆
                         cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
                         WithDom (FmpzMpolyAtCap st qtmp (mpolyZero A.nvars) alQtmp) dQtmp ⋆
                         WithDom (FmpzMpolySlotCapNv prod A.nvars alProd) dProd ⋆
                         cell64 rslot rVal0 ⋆ optExpArrayAt qexp A.nvars qexpWs ⋆ R)) m5 := by
                      unfold FmpzMpolyUnaryCapPre; simp only [hNeRemA, ↓reduceIte]; fperm hFA
                    refine wp_call_spec hSet ?_; dsimp only [vals, Arg.val]
                    refine ⟨st, ar5, A, A.nvars, alRem, alA', dRem, dA', _,
                      hwfSt, hwf5, fperm% hSetPre, ?_⟩
                    dsimp only; intro rcSet ar6 alRem6 dRem6 m6 _ hwf6 hExt56 hCons56 _
                    have hExt06 := ArenaState.Extends.trans hExt05 hExt56
                    have hCons6 : ar.clearRetired.Conserves ar6 (fun _ => False)
                        (fun k => dQexp k ∨ dSlot k ∨ dProd k ∨ dQtmp k ∨ dRem6 k) :=
                      arena_conserves_iff (fun _ => (or_reord5_5 _ _ _ _ _).symm)
                        (arena_conserves_update_left hExt05 hExt56 hwf6
                          (arena_conserves_iff (fun _ => or_reord5_5 _ _ _ _ _) hCons5) hCons56)
                    refine ⟨fun h1 hm6 => ?_, fun h0 hm6 => ?_⟩
                    · subst h1; fguard; fsteps_straight
                      unfold FmpzMpolyUnaryCapPost FmpzMpolyUnaryCapRest at hm6
                      simp only [hNeRemA, ↓reduceIte] at hm6
                      have hBin6 :=
                        hRestA st m6 _ (PoolState.Extends.refl st) (fperm% hm6)
                      obtain ⟨_, _, _, _, _, _, cB6, eB6, hsB6, hlenB6, hdenB6, hldCB6, _,
                            hldBi6⟩ := fmpzMpolyBinCapPre_read_b (m := m6) (fperm% hBin6)
                      have h0B6 : 0 < hsB6.length := hlenB6.symm ▸ hBPos
                      have hldBlc : loadVal m6 i64 (cB6 + 0#64 * 8#64) = some (hsB6[0]'h0B6) :=
                        hldBi6 0#64 hBPos
                      have hdBlc :
                        BigInt.Denotes st (hsB6[0]'h0B6) (B.terms[0]'hBPos).coeff := by
                        have h := BigIntListDenotes.getElem hdenB6 0 h0B6 (by simp [hBPos])
                        simpa [List.getElem_map] using h
                      refine ⟨cB6, hldCB6, ?_⟩; fsteps_straight
                      refine ⟨hsB6[0]'h0B6, hldBlc, ?_⟩; fsteps_straight
                      rcases hBHead : B.terms with _ | ⟨b0, bRest⟩
                      · exact absurd hBHead hBNe
                      have hb0Eq : B.terms[0]'hBPos = b0 := by simp [hBHead]
                      rw [hb0Eq] at hdBlc
                      refine wp_loop_group
                        (divexactLoopInv ctx pool arena qPtr aPtr bPtr rem qtmp prod rslot qexp
                          st ar A B b0 allocQ allocA allocB dQ dA dB dQexp dSlot R)
                        (fun J meas _ ml hBack hInv => ?_)
                        (fun J hJ => ?_)
                      · simp only [Blocks.get]; fsteps_straight
                        rcases hInv with ⟨stl, arl, Rem, Qp, alRemL, alQtmpL, alProdL,
                          dRemL, dQtmpL, dProdL, rvL, qeL, hMeas, hwfL, hExtL, hwfArL, hExtArL,
                          hRemNv, hQpNv, hqeLL, hDivEq, hOrder, hConsL, hml⟩
                        have hcanRem : mpolyIsCanonical Rem := by
                          rcases sep_iff.mp (fperm% hml :
                              (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml)
                            with ⟨_, _, _, _, ⟨ha, _⟩, _⟩; exact ha.1
                        obtain ⟨cRem, eRem, hsRem, cTailR, eTailR, hlenER, hu32Rem, _,
                            hlenR, halR, hltR, hetR, _, hdenRem, hDRem, hflRem⟩ :=
                          fmpzMpolyRawAtCap_withDom_unpack (withDom_mono_pred (fun _ ha => ha.2)
                            (fperm% hml :
                              (WithDom (FmpzMpolyAtCap stl rem Rem alRemL) dRemL ⋆ _) ml))
                        have hldLenR : loadVal ml i64 (rem + 16#64) =
                            some (BitVec.ofNat 64 Rem.terms.length) :=
                          loadVal_cell64 (fperm% hflRem)
                        have hRemLenNat : (BitVec.ofNat 64 Rem.terms.length).toNat =
                            Rem.terms.length :=
                          div_bv64_lt56
                            (Nat.lt_of_le_of_lt (hlenR ▸ halR ▸ Nat.le_add_right _ _) hltR)
                        refine ⟨BitVec.ofNat 64 Rem.terms.length, hldLenR, ?_⟩
                        fbranch hremPos hremZero
                        · exact divexact_loop_step_wp (cRem := cRem) (eRem := eRem)
                            (eTailR := eTailR) (ml := ml) hExpDiv hDivMod hExpSub hPush hMulTerm
                            hSubCap hwfAr hnvEq hnvALt h4nvLt hcanB hu32B hBHead hrslNz hdSlot5
                            hdQexp5 hdBlc hMeas hwfL hExtL hwfArL hExtArL hRemNv hQpNv hqeLL hDivEq
                            hOrder hConsL hcanRem hu32Rem hlenR halR hltR hdenRem
                            (fperm% hflRem) hml hremPos hBack hQ0Fn
                        · exact divexact_loop_exit_wp hSet hwfAr hnvEq hnvALt h4nvLt hcanB hBNe
                            hdSlot5 hdQexp5 hwfL hExtL hwfArL hExtArL hRemNv hQpNv hqeLL hDivEq
                            hConsL hRemLenNat (Nat.not_lt.mpr (by simpa using hremZero)) hml hQ
                      · -- Loop entry
                        fsteps_straight
                        exact hJ (mpolyLeadMeasure A) () m6 ⟨st, ar6, A, mpolyZero A.nvars,
                          alRem6, alQtmp, alProd, dRem6, dQtmp, dProd, rVal0, qexpWs, rfl,
                          hwfSt, PoolState.Extends.refl st, hwf6, hExt06, rfl, rfl, hqeLen5,
                          by rw [hnvEq, mpolyZero_mul (fun t ht => (hcanB.1 t ht).2),
                                 ← hnvEq, mpolyZero_add hcanA],
                          (fun _ h => by cases h), hCons6, fperm% hBin6⟩
                    · subst h0; fguard; fsteps_straight
                      unfold FmpzMpolyUnaryCapFail FmpzMpolyUnaryCapRest at hm6
                      simp only [hNeRemA, ↓reduceIte] at hm6
                      have hBin6 :=
                        hRestA st m6 _ (PoolState.Extends.refl st) (fperm% hm6)
                      obtain ⟨hsT, hQ0⟩ := hFailLoop st ar6 dRem6 dQtmp dProd _ _ _ rVal0 qexpWs m6
                        hwfSt (PoolState.Extends.refl st) hwf6 hExt06 hqeLen5 hCons6 (fperm% hBin6)
                      refine ⟨hsT, ?_⟩; dsimp only [Arg.val]; fsteps_straight; exact hQ0
                  · fbranch hnvPos hnvZ
                    · fbranch hqe0 hqeNz
                      · fsteps_straight
                        exact hJoom
                          (Or.inr (Or.inr (Or.inr (Or.inr ⟨by rw [← hnvANat]; exact hnvPos,
                                hqe0⟩))))
                      · fsteps_straight; exact hJgo m5 ⟨rfl, fun _ => hqeNz⟩
                    · have hnv0 : A.nvars = 0 := by
                        have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
                        rw [hnvANat] at this; exact this
                      fsteps_straight
                      exact hJgo m5 ⟨rfl, fun h => absurd (hnv0 ▸ h) (Nat.lt_irrefl 0)⟩
      · -- Evaluate `qexp = (nv > 0) ? alloc(nv * 4) : 0`
        fbranch hnvPos hnvZ
        · have hnvGt0 : 0 < A.nvars := by rw [← hnvANat]; exact hnvPos
          have h4nvBv : (BitVec.ofNat 64 A.nvars * (4 : BitVec 64)).toNat = 4 * A.nvars := by
            rw [BitVec.toNat_mul, hnvANat, show (4 : BitVec 64).toNat = 4 from rfl,
              Nat.mul_comm, Nat.mod_eq_of_lt h4nvLt]
          have halEq : ((if (BitVec.ofNat 64 A.nvars * (4 : BitVec 64)).toNat = 0 then 8
              else (BitVec.ofNat 64 A.nvars * (4 : BitVec 64)).toNat) + 7) / 8 * 8 =
              ((4 * A.nvars + 7) / 8) * 8 := by
            rw [h4nvBv, ite_eq_right (Nat.ne_of_gt (Nat.mul_pos (by decide) hnvGt0))]
          fsteps_straight; refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val, lift2]
          refine ⟨ar4, _, hwf4, fperm% hm4O, ?_⟩
          dsimp only; intro qexp m5 hAlloc5
          rcases hAlloc5 with ⟨rfl, hm5⟩ | ⟨hqeEq, hqeNz, _, hwf5b, hExt45b, hm5⟩
          · fsteps_straight
            have hNil := optDom_nil (P := optExpArrayAt 0#64 A.nvars []) hm5
            exact hJ 0#64 m5 ⟨ar4, fun _ => False, [], hwf4, hExt04,
              arena_conserves_iff (fun _ => by simp) hCons4,
              fun h => absurd h (Nat.ne_of_gt hnvGt0), fun _ h => absurd rfl h,
              fperm% hNil⟩
          · rw [halEq] at hwf5b hExt45b hm5
            obtain ⟨ar5, qexpWs, hwf5, hExt45, hwsL, hCons45, hm5A⟩ :=
              arena_alloc_exp_pack (m := m5) hnvGt0 h4nvLt hqeEq hwf5b hExt45b (fperm% hm5)
            have hCons5 := arena_conserves_add_temp hExt04 hExt45 hwf5 hCons4 hCons45
            have hnvNe0 : A.nvars ≠ 0 := Nat.ne_of_gt hnvGt0
            have hm5W := sep_mono (P := array (t := i32) qexp qexpWs)
              (P' := WithDom (optExpArrayAt qexp A.nvars qexpWs) (inRange qexp (4 * A.nvars)))
              (fun _ ha => ⟨by unfold optExpArrayAt; simp only [hnvNe0, ↓reduceIte]; exact ha, by
                rw [← hwsL]
                exact region_to_memDom (Nat.le_of_lt (hwsL.symm ▸ h4nvLt))
                  (array_bits_to_region (b := 4) (Nat.le_of_lt (hwsL.symm ▸ h4nvLt)) ha)⟩)
              (fperm% hm5A : (array (t := i32) qexp qexpWs ⋆ _) m5)
            fsteps_straight
            exact hJ qexp m5 ⟨ar5, inRange qexp (4 * A.nvars), qexpWs, hwf5,
              ArenaState.Extends.trans hExt04 hExt45, hCons5,
              fun h => absurd h hnvNe0, fun _ _ => ⟨hwsL, rfl⟩,
              by have h := optDom_some hqeNz hm5W; fperm h⟩
        · have hnv0 : A.nvars = 0 := by
            have : (BitVec.ofNat 64 A.nvars).toNat = 0 := by simpa using hnvZ
            rw [hnvANat] at this; exact this
          have hNil := optDom_nil (P := optExpArrayAt 0#64 A.nvars []) hm4O
          fsteps_straight
          exact hJ 0#64 m4 ⟨ar4, fun _ => False, [], hwf4, hExt04,
            arena_conserves_iff (fun _ => by simp) hCons4,
            fun _ => ⟨rfl, rfl, rfl⟩, fun h => absurd (hnv0 ▸ h) (Nat.lt_irrefl 0),
            fperm% hNil⟩

end

end LeanQbe.T.Examples.Flint.Proofs
