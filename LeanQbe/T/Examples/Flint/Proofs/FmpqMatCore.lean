/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Flint.Src.FmpqMat
public import LeanQbe.T.Examples.Flint.Spec.FmpqMatFull
public import LeanQbe.T.Examples.Flint.Proofs.MatrixCharpolyMath
public import LeanQbe.T.Examples.Flint.Proofs.FrameCalcKit
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatBrOom
public import LeanQbe.T.Examples.Flint.Proofs.FmpqMatPolyKit
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.Std.Join
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.WPLemmas
import Kraken.Separation
import Init.Data.Rat.Lemmas
import Init.Grind.Ordered.Rat
import Init.Omega

/-!
# Core `fmpq_mat` WP Proofs (`Flint/Proofs/FmpqMatCore.lean`)

`Γ`-parametric FrameCalc WP proofs (`set_option framecalc.check true`, `<= std3`, `0` `sorry`) for
the `7` core matrix operations in `Flint/Src/FmpqMat.lean`:
* `fmpq_mat_zero_wp`, `fmpq_mat_one_wp`, `fmpq_mat_set_wp`, `fmpq_mat_equal_wp`,
  `fmpq_mat_hilbert_wp`, `fmpq_mat_mul_ptrs_wp` / `fmpq_mat_mul_full_wp`,
  `fmpq_mat_trace_ptrs_wp` / `fmpq_mat_trace_full_wp`.
Also exports reusable `FmpqMatAt` / `FmpqMatSlot` / `FmpqMat.ofFn` pack/unpack and 24-byte header
region/domain helpers for `FmpqMatDet` and `FmpqMatCharpoly`.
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
open LeanQbe.T.Examples.Flint.Src.FmpqMat
open LeanQbe.T.Examples.Flint.Spec
open scoped LeanQbe.T.FC LeanQbe.T.FC.Ext LeanQbe.T.C0Grind

private theorem wp_ld {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Val i64 → Expr Val Cont rs}
    (h : loadVal m i64 p = some v) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i64 (Arg.var p) k) m := ⟨v, h, hk⟩

private theorem wp_st {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.var v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_st_imm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {p v : BitVec 64} {k : Expr Val Cont rs}
    (h : storeOk m i64 p) (hk : wp Γ Q X k (storeMem m i64 p v)) :
    wp Γ Q X (.store (t := i64) (Arg.imm v) (Arg.var p) k) m := ⟨h, hk⟩

private theorem wp_ret_store_off {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {p off v : BitVec 64} {rv : Arg Val i64}
    (h : storeOk m i64 (p + off)) (hk : Q (rv.val, ()) (storeMem m i64 (p + off) v)) :
    wp Γ Q X (.let_ (op2 (OpCode.add i64) (Arg.var p) (Arg.imm off)) fun p1 =>
      .store (t := i64) (Arg.var v) (Arg.var p1.1) (.ret (rv, ()))) m := by
  fsteps_straight; exact ⟨h, by fsteps_straight; exact hk⟩

public section

/-! ## 1. Reusable `FmpqMat` Heap, `24`-Byte Header, & Pure Reference Helpers -/

theorem fmpqMatAt_unpack {st : PoolState} {p : BitVec 64} {M : FmpqMat}
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (FmpqMatAt st p M ⋆ R) m) :
    ∃ ePtr : BitVec 64,
      M.Wf ∧ M.rows * M.cols < 2 ^ 56 ∧
      (cell64 p ePtr ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆
       BigRatArrayAt st ePtr M.entries ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨ePtr, hwf, hlt, hm1⟩, hm2⟩
  refine ⟨ePtr, hwf, hlt, ?_⟩
  have h12 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  fperm h12

theorem fmpqMatAt_pack {st : PoolState} {p ePtr : BitVec 64} {M : FmpqMat}
    {R : Mem 64 → Prop} {m : Mem 64} (hwf : M.Wf) (hlt : M.rows * M.cols < 2 ^ 56)
    (hm : (cell64 p ePtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆
      BigRatArrayAt st ePtr M.entries ⋆ R) m) :
    (FmpqMatAt st p M ⋆ R) m := by
  have h0 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st ePtr M.entries) ⋆ R) m :=
    fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨ePtr, hwf, hlt, hm1⟩, hm2⟩

theorem fmpqMatSlot_unpack {p : BitVec 64} {r c : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqMatSlot p r c ⋆ R) m) :
    ∃ ePtr : BitVec 64,
      r * c < 2 ^ 56 ∧
      (cell64 p ePtr ⋆
       cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆
       BigRatSlotsAt ePtr (r * c) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨ePtr, hlt, hm1⟩, hm2⟩
  refine ⟨ePtr, hlt, ?_⟩
  have h12 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c)) ⋆ R) m :=
    sep_iff.mpr ⟨m1, m2, hu, hd, hm1, hm2⟩
  fperm h12

theorem fmpqMatSlot_pack {p ePtr : BitVec 64} {r c : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hlt : r * c < 2 ^ 56)
    (hm : (cell64 p ePtr ⋆
      cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆
      BigRatSlotsAt ePtr (r * c) ⋆ R) m) :
    (FmpqMatSlot p r c ⋆ R) m := by
  have h0 : ((cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c)) ⋆ R) m := fperm% hm
  rcases sep_iff.mp h0 with ⟨m1, m2, hu, hd, hm1, hm2⟩
  exact sep_iff.mpr ⟨m1, m2, hu, hd, ⟨ePtr, hlt, hm1⟩, hm2⟩

theorem fmpqMatAt_to_slot {st : PoolState} {p : BitVec 64} {M : FmpqMat} {m : Mem 64}
    (hm : FmpqMatAt st p M m) : FmpqMatSlot p M.rows M.cols m := by
  rcases hm with ⟨ePtr, hwf, hlt, hmem⟩
  refine ⟨ePtr, hlt, ?_⟩
  have h1 : (BigRatArrayAt st ePtr M.entries ⋆
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 M.rows) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 M.cols))) m := fperm% hmem
  have h2 := bigRatArrayAt_to_slotsAt_sep h1
  rw [hwf] at h2; fperm h2

theorem fm_region_to_hdr24_sep {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a 24 ⋆ R) m) :
    ∃ w0 w1 w2 : BitVec 64,
      (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆ R) m := by
  obtain ⟨ws, hlen, hws⟩ := fm_region_to_array64_sep (n := 3) (by decide) hm
  rcases ws with _ | ⟨w0, _ | ⟨w1, _ | ⟨w2, _ | _⟩⟩⟩ <;> simp at hlen
  refine ⟨w0, w1, w2, ?_⟩
  simp only [array64] at hws; fperm! hws

theorem fm_hdr24_to_memDom_sep {a w0 w1 w2 : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 a w0 ⋆ cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2 ⋆ R) m) :
    (MemDom (inRange a 24) ⋆ R) m := by
  have h0 : (((cell64 a w0 ⋆ cell64 (a + 8#64) w1) ⋆ cell64 (a + 16#64) w2) ⋆ R) m := fperm% hm
  have h1 : (((region a 8 ⋆ region (a + 8#64) 8) ⋆ region (a + 16#64) 8) ⋆ R) m :=
    sep_mono (fun _ h => fm_sep_mono2
      (fun _ h01 => fm_sep_mono2 (fun _ h0 => cell64_to_region h0)
        (fun _ h1 => cell64_to_region h1) h01)
      (fun _ h2 => cell64_to_region h2) h) h0
  have hm01 : (region a 8 ⋆ region (a + 8#64) 8) = region a 16 :=
    region_merge_eq rfl (by decide)
  rw [hm01] at h1
  have hm02 : (region a 16 ⋆ region (a + 16#64) 8) = region a 24 :=
    region_merge_eq rfl (by decide)
  rw [hm02] at h1
  exact sep_mono (fun _ h => region_to_memDom (by decide) h) h1

theorem fm_fmpqMatSlot_to_memDom_sep {p : BitVec 64} {r c : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (FmpqMatSlot p r c ⋆ R) m) :
    ∃ ePtr : BitVec 64,
      (MemDom (inRange p 24) ⋆ MemDom (inRange ePtr (16 * (r * c))) ⋆ R) m := by
  obtain ⟨ePtr, hlt, hm1⟩ := fmpqMatSlot_unpack hm
  have h1 := fm_hdr24_to_memDom_sep
    (fperm% hm1 :
      (cell64 p ePtr ⋆ cell64 (p + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (p + 16#64) (BitVec.ofNat 64 c) ⋆ (BigRatSlotsAt ePtr (r * c) ⋆ R)) m)
  have h2 := bigRatSlotsAt_to_memDom_sep (by omega : 16 * (r * c) ≤ 2 ^ 64)
    (fperm% h1 : (BigRatSlotsAt ePtr (r * c) ⋆ (MemDom (inRange p 24) ⋆ R)) m)
  exact ⟨ePtr, fperm% h2⟩

theorem fm_qMatOfFn_entries_getElem (r c : Nat) (f : Nat → Nat → Rat) {i j : Nat}
    (hi : i < r) (hj : j < c)
    (hidx : i * c + j < (FmpqMat.ofFn r c f).entries.length) :
    (FmpqMat.ofFn r c f).entries[i * c + j]'hidx = f i j := by
  have hget := qMatOfFn_get r c f hi hj
  unfold FmpqMat.get at hget
  have hcols : (FmpqMat.ofFn r c f).cols = c := rfl
  rw [hcols, list_getD_lt hidx] at hget
  exact hget

theorem fm_qMat_get_eq_getElem {M : FmpqMat} (hwf : M.Wf) {i j : Nat}
    (hi : i < M.rows) (hj : j < M.cols) :
    M.get i j = M.entries[i * M.cols + j]'(by
      rw [hwf]
      have h1 : (i + 1) * M.cols ≤ M.rows * M.cols := Nat.mul_le_mul_right M.cols hi
      rw [Nat.add_mul, Nat.one_mul] at h1; omega) := by
  unfold FmpqMat.get
  exact list_getD_lt _

theorem fm_qMatZero_entries (r c : Nat) :
    (qMatZero r c).entries = List.replicate (r * c) (0 : Rat) := by
  have hwf := qMatOfFn_wf r c (fun _ _ => (0 : Rat))
  apply List.ext_getElem
  · rw [qMatZero, hwf, List.length_replicate]; rfl
  · intro k hk1 hk2
    rw [List.getElem_replicate]
    have hlt : k < r * c := by rw [List.length_replicate] at hk2; exact hk2
    have hcPos : 0 < c := by
      by_cases hc : c = 0
      · subst hc; simp at hlt
      · omega
    have hi : k / c < r := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
    have hj : k % c < c := Nat.mod_lt k hcPos
    have hdiv : (k / c) * c + k % c = k := by
      have := Nat.div_add_mod k c; rw [Nat.mul_comm] at this; exact this
    have hk' : (k / c) * c + k % c < (FmpqMat.ofFn r c fun _ _ => (0 : Rat)).entries.length := by
      rw [hdiv]; exact hk1
    have h := fm_qMatOfFn_entries_getElem r c (fun _ _ => (0 : Rat)) hi hj hk'
    simpa [qMatZero, hdiv] using h

theorem fm_qMat_rows_lt_of_sq {M : FmpqMat} (hsq : M.rows = M.cols)
    (hlt : M.rows * M.cols < 2 ^ 56) : M.rows < 2 ^ 28 := by
  rw [← hsq] at hlt
  apply Classical.byContradiction; intro hge
  have h1 : 2 ^ 28 ≤ M.rows := by omega
  have h2 : 2 ^ 28 * 2 ^ 28 ≤ M.rows * M.rows := Nat.mul_le_mul h1 h1
  have h3 : 2 ^ 28 * 2 ^ 28 = 2 ^ 56 := by decide
  omega

theorem fm_mul_pos_bounds {r c : Nat} (hr : 0 < r) (hc : 0 < c) (hlt : r * c < 2 ^ 56) :
    r < 2 ^ 56 ∧ c < 2 ^ 56 := by
  have h1 : r ≤ r * c := Nat.le_mul_of_pos_right r hc
  have h2 : c ≤ r * c := Nat.le_mul_of_pos_left c hr
  omega

theorem fm_hilbert_bigRat (i j : Nat) :
    BigRat.ofRat (hilbertEntry i j) =
      ⟨1, i + j + 1, by omega, by simp⟩ := by
  have hdPos : (0 : Int) < ((i + j + 1 : Nat) : Int) := by omega
  have hdNe : ((i + j + 1 : Nat) : Int) ≠ 0 := by omega
  have hdiv : (BigRat.one).div (BigRat.ofInt ((i + j + 1 : Nat) : Int)) hdNe =
      ⟨1, i + j + 1, by omega, by simp⟩ := by
    unfold BigRat.div BigRat.one BigRat.ofInt
    have h1 := BigRat.mkNorm_pos_gcd_one (n := 1) (d := ((i + j + 1 : Nat) : Int)) hdPos (by simp)
    apply BigRat.ext
    · simpa [Int.one_mul, Int.natCast_one] using congrArg BigRat.num h1
    · have h2 := congrArg BigRat.den h1
      dsimp only at h2
      rw [Int.natAbs_natCast] at h2
      simpa [Int.one_mul, Int.natCast_one] using h2
  have hto := BigRat.toRat_div BigRat.one (BigRat.ofInt ((i + j + 1 : Nat) : Int)) hdNe
  rw [hdiv, BigRat.toRat_one, BigRat.toRat_ofInt] at hto
  have h : (⟨1, i + j + 1, by omega, by simp⟩ : BigRat).toRat = hilbertEntry i j := hto
  have h2 := congrArg BigRat.ofRat h
  simpa [BigRat.ofRat_toRat] using h2.symm

/-! ## 2. `fmpq_mat_zero_wp` & `fmpq_mat_one_wp` -/

theorem fmpq_mat_zero_wp (Γ : Env) :
    ∀ xs m Q X, fmpqMatZeroSpec xs m Q X → Func.wp Γ fmpq_mat_zero.body xs m Q X := by
  rintro ⟨mat, ⟨⟩⟩ m Q X ⟨st, r, c, R, hwf, hm, hQ⟩
  obtain ⟨ePtr, hlt, hflat⟩ := fmpqMatSlot_unpack hm
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 r) := loadVal_cell64 (fperm% hflat)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 c) :=
    loadVal_cell64 (fperm% hflat)
  have hnEq : BitVec.ofNat 64 r * BitVec.ofNat 64 c = BitVec.ofNat 64 (r * c) :=
    (BitVec.ofNat_mul ..).symm
  have hnNat : (BitVec.ofNat 64 (r * c)).toNat = r * c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  dsimp only [Func.wp, fmpq_mat_zero, fmpq_mat_zero_body]
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
  rw [hnEq]
  fwhile_vars (μ := fun i => r * c - i.toNat)
    (inv := fun i ml =>
      i.toNat ≤ r * c ∧
      (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
       BigRatArrayAt st ePtr (List.replicate i.toNat (0 : Rat)) ⋆
       BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * i.toNat)) (r * c - i.toNat) ⋆ R) ml)
  · rintro ⟨hile, hml⟩
    fbranch hilt hige
    · rw [hnNat] at hilt
      have hldE : loadVal ml i64 mat = some ePtr := loadVal_cell64 (fperm% hml)
      have hrem : r * c - i.toNat = 1 + (r * c - (i.toNat + 1)) := by omega
      have hsp : BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * i.toNat)) (r * c - i.toNat) =
          (BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * i.toNat)) ⋆
           BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat + 1)))
             (r * c - (i.toNat + 1))) := by
        rw [hrem, bigRatSlotsAt_add]
        simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
        congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hsp] at hml
      have hmS : (BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * i.toNat)) ⋆
          (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
           cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
           BigRatArrayAt st ePtr (List.replicate i.toNat (0 : Rat)) ⋆
           BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat + 1)))
             (r * c - (i.toNat + 1)) ⋆ R)) ml := fperm% hml
      rcases sep_iff.mp hmS with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
      have hx0 : (cell64 (ePtr + BitVec.ofNat 64 (16 * i.toNat)) w0 ⋆
          (cell64 (ePtr + BitVec.ofNat 64 (16 * i.toNat) + 8#64) w1 ⋆
            (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
             BigRatArrayAt st ePtr (List.replicate i.toNat (0 : Rat)) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat + 1)))
               (r * c - (i.toNat + 1)) ⋆ R))) ml := by
        have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) ml := sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
        fperm hy
      obtain ⟨hok1, hml1⟩ := store_cell64 1#64 hx0
      have hldE1 : loadVal (storeMem ml i64 (ePtr + BitVec.ofNat 64 (16 * i.toNat)) 1#64)
          i64 mat = some ePtr := loadVal_cell64 (fperm% hml1)
      obtain ⟨hok2, hml2⟩ := store_cell64 3#64
        (m := storeMem ml i64 (ePtr + BitVec.ofNat 64 (16 * i.toNat)) 1#64)
        (fperm% hml1 :
          (cell64 (ePtr + BitVec.ofNat 64 (16 * i.toNat) + 8#64) w1 ⋆ _)
            (storeMem ml i64 (ePtr + BitVec.ofNat 64 (16 * i.toNat)) 1#64))
      have hbr := bigRat_atRat_pack (st := st) (q := (0 : Rat))
        (m := storeMem (storeMem ml i64 (ePtr + BitVec.ofNat 64 (16 * i.toNat)) 1#64) i64
          (ePtr + BitVec.ofNat 64 (16 * i.toNat) + 8#64) 3#64)
        (BigInt.Denotes.zero st) (BigInt.Denotes.one st) (fperm% hml2)
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hptr : ePtr + i * (16 : BitVec 64) = ePtr + BitVec.ofNat 64 (16 * i.toNat) :=
        bv64_ptr_add_mul16 ePtr i
      fsteps_straight; refine wp_ld hldE ?_; fsteps_straight; rw [hptr]
      refine wp_st_imm hok1 ?_; fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; rw [hptr]
      refine wp_st_imm hok2 ?_; fsteps_straight
      refine hBack (i + 1#64) _ (by omega) ⟨by omega, ?_⟩
      have happ : BigRatArrayAt st ePtr (List.replicate (i.toNat + 1) (0 : Rat)) =
          (BigRatArrayAt st ePtr (List.replicate i.toNat (0 : Rat)) ⋆
           BigRat.AtRat st (ePtr + BitVec.ofNat 64 (16 * i.toNat)) (0 : Rat)) := by
        rw [List.replicate_succ', bigRatArrayAt_append, List.length_replicate]
        simp only [BigRatArrayAt, sep_emp]
      rw [hi1, happ]; fperm hbr
    · rw [hnNat] at hige
      have hiEq : i.toNat = r * c := by omega
      rw [hiEq, Nat.sub_self] at hml
      simp only [BigRatSlotsAt] at hml
      rw [← fm_qMatZero_entries] at hml
      have hpack : (FmpqMatAt st mat (qMatZero r c) ⋆ R) ml :=
        fmpqMatAt_pack (M := qMatZero r c) (qMatOfFn_wf r c _) hlt
          (by change (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
                BigRatArrayAt st ePtr (qMatZero r c).entries ⋆ R) ml
              fperm hml)
      fsteps_straight; exact hQ ml hpack
  · fsteps_straight
    refine hJ 0#64 m ⟨Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, BigRatArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero]
    fperm hflat

/-- Inner `j`-loop helper for `fmpq_mat_one_wp` (when `0 < r` and `0 < c`). -/
private theorem fmpq_mat_one_inner_wp {Γ : Env} {mat ePtr i : BitVec 64} {st : PoolState}
    {r c : Nat} {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post []} {X : XPost}
    {Jout : Cont [i64]}
    (hrLt : r < 2 ^ 56) (hcLt : c < 2 ^ 56) (hlt : r * c < 2 ^ 56) (hiLt : i.toNat < r)
    (hBackOut : ∀ (y : BitVec 64) (m' : Mem 64), r - y.toNat < r - i.toNat →
      (y.toNat ≤ r ∧
       (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
        cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
        BigRatArrayAt st ePtr
          ((FmpqMat.ofFn r c fun a b => if a =
            b then (1 : Rat) else 0).entries.take (y.toNat * c)) ⋆
        BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (y.toNat * c))) (r * c - y.toNat * c) ⋆ R) m') →
      Jout (y, ()) m')
    (hml : (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
      BigRatArrayAt st ePtr
        ((FmpqMat.ofFn r c fun a b => if a = b then (1 : Rat) else 0).entries.take (i.toNat * c)) ⋆
      BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c))) (r * c - i.toNat * c) ⋆ R) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun xs =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 c), ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.var (BitVec.ofNat 64 c), ()))
            fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_1.fst, Arg.var xs.fst, ())) fun p_2 =>
          Expr.load i64 (Arg.var mat) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_3.fst, ())) fun p_4 =>
          Expr.group (sig := [[i64]]) (fun _Js2 => Blocks.cons (fun ys =>
            Expr.store (t := i64) (Arg.var ys.fst) (Arg.var p_4.fst)
              (Expr.load i64 (Arg.var mat) fun ld_1 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_5 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_1, Arg.var p_5.fst, ())) fun p_6 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_6.fst, Arg.imm 8, ())) fun p_7 =>
              Expr.store (t := i64) (Arg.imm 3) (Arg.var p_7.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_8 =>
                Expr.jump Js.fst (Arg.var p_8.fst, ())))) Blocks.nil) fun Js2 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var i, Arg.var xs.fst, ())) fun p_9 =>
          Expr.jnz (Arg.var p_9.fst) (Expr.jump Js2.fst (Arg.imm 3, ()))
            (Expr.jump Js2.fst (Arg.imm 1, ())))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var i, Arg.imm 1, ())) fun p_10 =>
          Expr.jump Jout (Arg.var p_10.fst, ()))) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.imm 0, ())) ml := by
  let M1 := FmpqMat.ofFn r c fun a b => if a = b then (1 : Rat) else 0
  have hM1wf : M1.entries.length = r * c := qMatOfFn_wf r c _
  have hcNat : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun j => c - j.toNat)
    (inv := fun j mj =>
      j.toNat ≤ c ∧
      (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
       BigRatArrayAt st ePtr (M1.entries.take (i.toNat * c + j.toNat)) ⋆
       BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
         (r * c - (i.toNat * c + j.toNat)) ⋆ R) mj)
  · rintro ⟨hjle, hmj⟩
    fbranch hjlt hjge
    · rw [hcNat] at hjlt
      have hidxLt : i.toNat * c + j.toNat < r * c := by
        have h1 : (i.toNat + 1) * c ≤ r * c := Nat.mul_le_mul_right c hiLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hidxBv : (i * BitVec.ofNat 64 c + j).toNat = i.toNat * c + j.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, hcNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hldE : loadVal mj i64 mat = some ePtr := loadVal_cell64 (fperm% hmj)
      have hptr : ePtr + (i * BitVec.ofNat 64 c + j) * (16 : BitVec 64) =
          ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) := by
        change ePtr + (i * BitVec.ofNat 64 c + j) * 16#64 = _
        rw [bv64_ptr_add_mul16, hidxBv]
      fsteps_straight; refine wp_ld hldE ?_; fsteps_straight
      fjoin_vars (inv := fun numH m0 =>
        m0 = mj ∧ numH = if i.toNat = j.toNat then 3#64 else 1#64)
      · rintro ⟨rfl, rfl⟩
        have hrem : r * c - (i.toNat * c + j.toNat) = 1 + (r * c - (i.toNat * c + j.toNat + 1)) :=
          by
          omega
        have hsp : BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
              (r * c - (i.toNat * c + j.toNat)) =
            (BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
               (r * c - (i.toNat * c + j.toNat + 1))) := by
          rw [hrem, bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        rw [hsp] at hmj
        let numV : BitVec 64 := if i.toNat = j.toNat then 3#64 else 1#64
        have hmS : (BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) ⋆
            (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
             BigRatArrayAt st ePtr (M1.entries.take (i.toNat * c + j.toNat)) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
               (r * c - (i.toNat * c + j.toNat + 1)) ⋆ R)) m0 := fperm% hmj
        rcases sep_iff.mp hmS with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
        have hx0 : (cell64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) w0 ⋆
            (cell64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) w1 ⋆
              (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
               cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
               BigRatArrayAt st ePtr (M1.entries.take (i.toNat * c + j.toNat)) ⋆
               BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
                 (r * c - (i.toNat * c + j.toNat + 1)) ⋆ R))) m0 := by
          have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) m0 :=
            sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
          fperm hy
        obtain ⟨hok1, hm1⟩ := store_cell64 numV hx0
        have hldE1 : loadVal
          (storeMem m0 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) numV)
            i64 mat = some ePtr := loadVal_cell64 (fperm% hm1)
        obtain ⟨hok2, hm2⟩ := store_cell64 3#64
          (m := storeMem m0 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) numV)
          (fperm% hm1 :
            (cell64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) w1 ⋆ _)
              (storeMem m0 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) numV))
        let qv : Rat := if i.toNat = j.toNat then 1 else 0
        have hdn : BigInt.Denotes st numV (BigRat.ofRat qv).num := by
          dsimp only [numV, qv]; split
          · exact BigInt.Denotes.one st
          · exact BigInt.Denotes.zero st
        have hdd : BigInt.Denotes st 3#64 ((BigRat.ofRat qv).den : Int) := by
          dsimp only [qv]; split
          · exact BigInt.Denotes.one st
          · exact BigInt.Denotes.one st
        have hbr := bigRat_atRat_pack (st := st) (q := qv)
          (m := storeMem
            (storeMem m0 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) numV)
            i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) 3#64)
          hdn hdd (fperm% hm2)
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        fsteps_straight; rw [hptr]
        refine wp_st hok1 ?_; fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; rw [hptr]
        refine wp_st_imm hok2 ?_; fsteps_straight
        refine hBack (j + 1#64) _ (by omega) ⟨by omega, ?_⟩
        have hget : M1.entries[i.toNat * c + j.toNat]'(by omega) = qv :=
          fm_qMatOfFn_entries_getElem r c (fun a b => if a = b then (1 : Rat) else 0) hiLt hjlt _
        have htake : M1.entries.take (i.toNat * c + (j.toNat + 1)) =
            M1.entries.take (i.toNat * c + j.toNat) ++ [qv] := by
          rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega), hget]
        have htLen : (M1.entries.take (i.toNat * c + j.toNat)).length = i.toNat * c + j.toNat :=
          List.length_take_of_le (by omega)
        rw [hj1, htake, bigRatArrayAt_append, htLen]
        simp only [BigRatArrayAt, sep_emp]
        rw [show i.toNat * c + (j.toNat + 1) = i.toNat * c + j.toNat + 1 by omega]
        fperm hbr
      · fsteps_straight; fbranch hij hne
        · fsteps_straight; exact hJ 3#64 mj ⟨rfl, by simp [hij]⟩
        · fsteps_straight
          have hneN : i.toNat ≠ j.toNat := fun h => hne (BitVec.eq_of_toNat_eq h)
          exact hJ 1#64 mj ⟨rfl, by simp [hneN]⟩
    · rw [hcNat] at hjge
      have hjEq : j.toNat = c := by omega
      have hmul : i.toNat * c + j.toNat = (i.toNat + 1) * c := by
        rw [hjEq, Nat.add_mul, Nat.one_mul]
      rw [hmul] at hmj
      fsteps_straight
      exact hBackOut (i + 1#64) mj (by omega) ⟨by omega, by rw [hi1]; exact hmj⟩
  · fsteps_straight
    refine hJ 0#64 ml ⟨Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
    exact hml

theorem fmpq_mat_one_wp (Γ : Env) :
    ∀ xs m Q X, fmpqMatOneSpec xs m Q X → Func.wp Γ fmpq_mat_one.body xs m Q X := by
  rintro ⟨mat, ⟨⟩⟩ m Q X ⟨st, r, c, R, hwf, hm, hQ⟩
  obtain ⟨ePtr, hlt, hflat⟩ := fmpqMatSlot_unpack hm
  let M1 := FmpqMat.ofFn r c fun a b => if a = b then (1 : Rat) else 0
  have hM1wf : M1.Wf := qMatOfFn_wf r c _
  have hM1len : M1.entries.length = r * c := hM1wf
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 r) := loadVal_cell64 (fperm% hflat)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 c) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_mat_one, fmpq_mat_one_body]
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
  by_cases hrc : r = 0 ∨ c = 0
  · have hmul0 : r * c = 0 := by rcases hrc with rfl | rfl <;> simp
    have hnil : M1.entries = [] := List.eq_nil_of_length_eq_zero (by rw [hM1len, hmul0])
    have hpack : (FmpqMatAt st mat M1 ⋆ R) m := by
      rw [hmul0] at hflat
      exact fmpqMatAt_pack (M := M1) hM1wf hlt
        (by change (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatArrayAt st ePtr M1.entries ⋆ R) m
            rw [hnil]; simpa [BigRatArrayAt, BigRatSlotsAt] using hflat)
    fwhile_vars (μ := fun i => (BitVec.ofNat 64 r).toNat - i.toNat)
      (inv := fun i ml => ml = m ∧ i.toNat ≤ (BitVec.ofNat 64 r).toNat)
    · rintro ⟨rfl, hile⟩
      fbranch hilt hige
      · rcases hrc with rfl | rfl
        · simp at hilt
        · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hBackOut := hBack
          fwhile_vars (μ := fun j => j.toNat) (inv := fun j mj => mj = ml ∧ j = 0#64)
          · rintro ⟨rfl, rfl⟩
            fbranch hjlt hjge
            · simp at hjlt
            · fsteps_straight; exact hBackOut (i + 1#64) mj (by omega) ⟨rfl, by omega⟩
          · fsteps_straight; exact hJ 0#64 ml ⟨rfl, rfl⟩
      · fsteps_straight; exact hQ ml hpack
    · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩
  · have hrPos : 0 < r := by omega
    have hcPos : 0 < c := by omega
    have ⟨hrLt, hcLt⟩ := fm_mul_pos_bounds hrPos hcPos hlt
    have hrNat : (BitVec.ofNat 64 r).toNat = r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fwhile_vars (μ := fun i => r - i.toNat)
      (inv := fun i ml =>
        i.toNat ≤ r ∧
        (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
         cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
         BigRatArrayAt st ePtr (M1.entries.take (i.toNat * c)) ⋆
         BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c))) (r * c - i.toNat * c) ⋆ R) ml)
    · rintro ⟨hile, hml⟩
      fbranch hilt hige
      · rw [hrNat] at hilt
        exact fmpq_mat_one_inner_wp hrLt hcLt hlt hilt hBack hml
      · rw [hrNat] at hige
        have hiEq : i.toNat = r := by omega
        rw [hiEq, Nat.sub_self, List.take_of_length_le (by rw [hM1len]; exact Nat.le_refl _)] at hml
        simp only [BigRatSlotsAt] at hml
        have hpack : (FmpqMatAt st mat M1 ⋆ R) ml :=
          fmpqMatAt_pack (M := M1) hM1wf hlt
            (by change (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
                  cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
                  BigRatArrayAt st ePtr M1.entries ⋆ R) ml
                fperm hml)
        fsteps_straight; exact hQ ml hpack
    · fsteps_straight
      refine hJ 0#64 m ⟨Nat.zero_le _, ?_⟩
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, List.take_zero, BigRatArrayAt,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      fperm hflat

/-! ## 3. `fmpq_mat_set_wp`, `fmpq_mat_equal_wp`, & `fmpq_mat_hilbert_wp` -/

theorem fmpq_mat_set_wp (Γ : Env) :
    ∀ xs m Q X, fmpqMatSetSpec xs m Q X → Func.wp Γ fmpq_mat_set.body xs m Q X := by
  rintro ⟨res, mat, ⟨⟩⟩ m Q X ⟨st, M, r, c, dRes, R, hwf, hr64, hc64, hMr64, hMc64, hm, hQ⟩
  obtain ⟨eRes, hltRes, hDRes, hm1⟩ := fm_fmpqMatSlot_withDom_unpack
    (fperm% hm : (WithDom (FmpqMatSlot res r c) dRes ⋆ (FmpqMatAt st mat M ⋆ R)) m)
  obtain ⟨eMat, hMwf, hltMat, hflat⟩ := fmpqMatAt_unpack
    (fperm% hm1 : (FmpqMatAt st mat M ⋆ _) m)
  have hnePtr : res ≠ mat := cell64_sep_ne
    (fperm% hflat : (cell64 res eRes ⋆ cell64 mat eMat ⋆ _) m)
  have hldRR : loadVal m i64 (res + 8#64) = some (BitVec.ofNat 64 r) :=
    loadVal_cell64 (fperm% hflat)
  have hldRC : loadVal m i64 (res + 16#64) = some (BitVec.ofNat 64 c) :=
    loadVal_cell64 (fperm% hflat)
  have hldMR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 M.rows) :=
    loadVal_cell64 (fperm% hflat)
  have hldMC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 M.cols) :=
    loadVal_cell64 (fperm% hflat)
  have hfail : ∀ hne : ¬ (r = M.rows ∧ c = M.cols), Q (0#64, ()) m := fun hne =>
    (hQ 0#64 m (by simp [hne])).2 rfl hm
  dsimp only [Func.wp, fmpq_mat_set, fmpq_mat_set_body]
  fsteps_straight; refine wp_ld hldRR ?_; fsteps_straight; refine wp_ld hldMR ?_; fsteps_straight
  fbranch hneR heqR
  · fsteps_straight; exact hfail (fun ⟨hr, _⟩ => hneR (by rw [hr]))
  have hrEq : r = M.rows := by
    have := congrArg BitVec.toNat heqR
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hr64,
      Nat.mod_eq_of_lt hMr64] at this
  fsteps_straight; refine wp_ld hldRC ?_; fsteps_straight; refine wp_ld hldMC ?_; fsteps_straight
  fbranch hneC heqC
  · fsteps_straight; exact hfail (fun ⟨_, hc⟩ => hneC (by rw [hc]))
  have hcEq : c = M.cols := by
    have := congrArg BitVec.toNat heqC
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64,
      Nat.mod_eq_of_lt hMc64] at this
  fsteps_straight; fbranch heqPtr hnePtr'
  · exact absurd heqPtr hnePtr
  have hnEq : BitVec.ofNat 64 M.rows * BitVec.ofNat 64 M.cols =
      BitVec.ofNat 64 (M.rows * M.cols) := (BitVec.ofNat_mul ..).symm
  have hnNat : (BitVec.ofNat 64 (M.rows * M.cols)).toNat = M.rows * M.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fsteps_straight; refine wp_ld hldMR ?_; fsteps_straight; refine wp_ld hldMC ?_; fsteps_straight
  rw [hnEq]
  fwhile_vars (μ := fun i => M.rows * M.cols - i.toNat)
    (inv := fun i ml =>
      i.toNat ≤ M.rows * M.cols ∧
      (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 M.rows) ⋆
       cell64 (res + 16#64) (BitVec.ofNat 64 M.cols) ⋆
       BigRatArrayAt st eRes (M.entries.take i.toNat) ⋆
       BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * i.toNat)) (M.rows * M.cols - i.toNat) ⋆
       FmpqMatAt st mat M ⋆ R) ml)
  · rintro ⟨hile, hml⟩
    fbranch hilt hige
    · rw [hnNat] at hilt
      have hiLen : i.toNat < M.entries.length := by rw [hMwf]; exact hilt
      obtain ⟨eMat', _, _, hmM⟩ := fmpqMatAt_unpack
        (fperm% hml : (FmpqMatAt st mat M ⋆ _) ml)
      have hmFoc := bigRatArrayAt_focus (i := i.toNat) hiLen
        (fperm% hmM : (BigRatArrayAt st eMat' M.entries ⋆ _) ml)
      obtain ⟨hn, hd, hdn, hdd, hmCells⟩ := bigRat_atRat_unpack hmFoc
      have hldEM : loadVal ml i64 mat = some eMat' := loadVal_cell64 (fperm% hmCells)
      have hldER : loadVal ml i64 res = some eRes := loadVal_cell64 (fperm% hmCells)
      have hldN : loadVal ml i64 (eMat' + i * 16#64) = some hn := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCells)
      have hldD : loadVal ml i64 (eMat' + i * 16#64 + 8#64) = some hd := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCells)
      have hrem : M.rows * M.cols - i.toNat = 1 + (M.rows * M.cols - (i.toNat + 1)) := by omega
      have hsp : BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * i.toNat)) (M.rows * M.cols - i.toNat) =
          (BigRat.Slot (eRes + BitVec.ofNat 64 (16 * i.toNat)) ⋆
           BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * (i.toNat + 1)))
             (M.rows * M.cols - (i.toNat + 1))) := by
        rw [hrem, bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
        congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
      rw [hsp] at hml
      have hmS : (BigRat.Slot (eRes + BitVec.ofNat 64 (16 * i.toNat)) ⋆
          (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 M.rows) ⋆
           cell64 (res + 16#64) (BitVec.ofNat 64 M.cols) ⋆
           BigRatArrayAt st eRes (M.entries.take i.toNat) ⋆
           BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * (i.toNat + 1)))
             (M.rows * M.cols - (i.toNat + 1)) ⋆ FmpqMatAt st mat M ⋆ R)) ml := fperm% hml
      rcases sep_iff.mp hmS with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
      have hx0 : (cell64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) w0 ⋆
          (cell64 (eRes + BitVec.ofNat 64 (16 * i.toNat) + 8#64) w1 ⋆
            (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 M.rows) ⋆
             cell64 (res + 16#64) (BitVec.ofNat 64 M.cols) ⋆
             BigRatArrayAt st eRes (M.entries.take i.toNat) ⋆
             BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * (i.toNat + 1)))
               (M.rows * M.cols - (i.toNat + 1)) ⋆ FmpqMatAt st mat M ⋆ R))) ml := by
        have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) ml := sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
        fperm hy
      obtain ⟨hok1, hml1⟩ := store_cell64 hn hx0
      have hldER1 : loadVal (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn)
          i64 res = some eRes := loadVal_cell64 (fperm% hml1)
      obtain ⟨eMat1, _, _, hmM1⟩ := fmpqMatAt_unpack
        (fperm% hml1 :
          (FmpqMatAt st mat M ⋆ _) (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn))
      have hmFoc1 := bigRatArrayAt_focus (i := i.toNat) hiLen
        (fperm% hmM1 :
          (BigRatArrayAt st eMat1 M.entries ⋆ _)
            (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn))
      obtain ⟨hn1, hd1, hdn1, hdd1, hmCells1⟩ := bigRat_atRat_unpack hmFoc1
      have hldEM1 : loadVal (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn)
          i64 mat = some eMat1 := loadVal_cell64 (fperm% hmCells1)
      have hldD1 : loadVal (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn)
          i64 (eMat1 + i * 16#64 + 8#64) = some hd1 := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCells1)
      obtain ⟨hok2', hml2'⟩ := store_cell64 hd1
        (m := storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn)
        (fperm% hml1 :
          (cell64 (eRes + BitVec.ofNat 64 (16 * i.toNat) + 8#64) w1 ⋆ _)
            (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn))
      have hbr := bigRat_atRat_pack (st := st) (q := M.entries[i.toNat]'hiLen)
        (m := storeMem (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn) i64
          (eRes + BitVec.ofNat 64 (16 * i.toNat) + 8#64) hd1) hdn hdd1
        (fperm% hml2')
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hptrR : eRes + i * (16 : BitVec 64) = eRes + BitVec.ofNat 64 (16 * i.toNat) :=
        bv64_ptr_add_mul16 eRes i
      have hldN' : loadVal ml i64 (eMat' + i * (16 : BitVec 64)) = some hn := hldN
      have hldD1' : loadVal (storeMem ml i64 (eRes + BitVec.ofNat 64 (16 * i.toNat)) hn)
          i64 (eMat1 + i * (16 : BitVec 64) + 8#64) = some hd1 := hldD1
      fsteps_straight; refine wp_ld hldER ?_; fsteps_straight; refine wp_ld hldEM ?_
      fsteps_straight; refine wp_ld hldN' ?_; fsteps_straight; rw [hptrR]
      refine wp_st hok1 ?_; fsteps_straight; refine wp_ld hldER1 ?_; fsteps_straight
      refine wp_ld hldEM1 ?_; fsteps_straight; refine wp_ld hldD1' ?_; fsteps_straight; rw [hptrR]
      refine wp_st hok2' ?_; fsteps_straight
      refine hBack (i + 1#64) _ (by omega) ⟨by omega, ?_⟩
      have htake : M.entries.take (i.toNat + 1) =
        M.entries.take i.toNat ++ [M.entries[i.toNat]'hiLen] :=
        List.take_succ_eq_append_getElem hiLen
      have htLen : (M.entries.take i.toNat).length = i.toNat := List.length_take_of_le (by omega)
      rw [hi1, htake, bigRatArrayAt_append, htLen]; simp only [BigRatArrayAt, sep_emp]
      fperm hbr
    · rw [hnNat] at hige
      have hiEq : i.toNat = M.rows * M.cols := by omega
      rw [hiEq, Nat.sub_self, List.take_of_length_le (by rw [hMwf]; exact Nat.le_refl _)] at hml
      simp only [BigRatSlotsAt] at hml
      have hresAt := fm_fmpqMatAt_withDom_pack (D := dRes) hMwf hltMat
        (by simpa [hrEq, hcEq] using hDRes)
        (fperm% hml :
          (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 M.rows) ⋆
           cell64 (res + 16#64) (BitVec.ofNat 64 M.cols) ⋆ BigRatArrayAt st eRes M.entries ⋆
           (FmpqMatAt st mat M ⋆ R)) ml)
      fsteps_straight; exact (hQ 1#64 ml (by simp [hrEq, hcEq])).1 rfl (fperm% hresAt)
  · fsteps_straight
    refine hJ 0#64 m ⟨Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, BigRatArrayAt, Nat.mul_zero,
      BitVec.add_zero, Nat.sub_zero]
    rw [hrEq, hcEq] at hm1
    fperm hm1

theorem fmpq_mat_equal_wp (Γ : Env)
    (hCmp : Γ.Has "bi_cmp" biCmpSpec) :
    ∀ xs m Q X, fmpqMatEqualSpec xs m Q X → Func.wp Γ fmpq_mat_equal.body xs m Q X := by
  rintro ⟨pool, a, b, ⟨⟩⟩ m Q X ⟨st, A, B, R, hwf, hAr64, hAc64, hBr64, hBc64, hm, hQ⟩
  obtain ⟨eA, hAwf, hltA, hm1⟩ := fmpqMatAt_unpack
    (fperm% hm : (FmpqMatAt st a A ⋆ (BiPool.At pool st ⋆ FmpqMatAt st b B ⋆ R)) m)
  obtain ⟨eB, hBwf, hltB, hflat⟩ := fmpqMatAt_unpack
    (fperm% hm1 : (FmpqMatAt st b B ⋆ _) m)
  have hldAR : loadVal m i64 (a + 8#64) = some (BitVec.ofNat 64 A.rows) :=
    loadVal_cell64 (fperm% hflat)
  have hldAC : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 A.cols) :=
    loadVal_cell64 (fperm% hflat)
  have hldBR : loadVal m i64 (b + 8#64) = some (BitVec.ofNat 64 B.rows) :=
    loadVal_cell64 (fperm% hflat)
  have hldBC : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 B.cols) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_mat_equal, fmpq_mat_equal_body]
  fsteps_straight; refine wp_ld hldAR ?_; fsteps_straight; refine wp_ld hldBR ?_; fsteps_straight
  fbranch hneR heqR
  · fsteps_straight; have hne : A ≠ B := fun h => hneR (by rw [h])
    simpa [hne] using hQ
  have hrEq : A.rows = B.rows := by
    have := congrArg BitVec.toNat heqR
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAr64,
      Nat.mod_eq_of_lt hBr64] at this
  fsteps_straight; refine wp_ld hldAC ?_; fsteps_straight; refine wp_ld hldBC ?_; fsteps_straight
  fbranch hneC heqC
  · fsteps_straight; have hne : A ≠ B := fun h => hneC (by rw [h])
    simpa [hne] using hQ
  have hcEq : A.cols = B.cols := by
    have := congrArg BitVec.toNat heqC
    rwa [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hAc64,
      Nat.mod_eq_of_lt hBc64] at this
  have hnEq : BitVec.ofNat 64 A.rows * BitVec.ofNat 64 A.cols =
      BitVec.ofNat 64 (A.rows * A.cols) := (BitVec.ofNat_mul ..).symm
  have hnNat : (BitVec.ofNat 64 (A.rows * A.cols)).toNat = A.rows * A.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fsteps_straight; refine wp_ld hldAR ?_; fsteps_straight; refine wp_ld hldAC ?_; fsteps_straight
  rw [hnEq]
  fwhile_vars (μ := fun i => A.rows * A.cols - i.toNat)
    (inv := fun i ml =>
      ml = m ∧ i.toNat ≤ A.rows * A.cols ∧
      ∀ k (hkA : k < A.entries.length) (hkB : k < B.entries.length),
        k < i.toNat → A.entries[k]'hkA = B.entries[k]'hkB)
  · rintro ⟨rfl, hile, hall⟩
    fbranch hilt hige
    · rw [hnNat] at hilt
      have hiA : i.toNat < A.entries.length := by rw [hAwf]; exact hilt
      have hiB : i.toNat < B.entries.length := by rw [hBwf, ← hrEq, ← hcEq]; exact hilt
      have hldEA : loadVal ml i64 a = some eA := loadVal_cell64 (fperm% hflat)
      have hldEB : loadVal ml i64 b = some eB := loadVal_cell64 (fperm% hflat)
      have hFA := bigRatArrayAt_focus (i := i.toNat) hiA
        (fperm% hflat : (BigRatArrayAt st eA A.entries ⋆ _) ml)
      obtain ⟨an, ad, hdan, hdad, hCA⟩ := bigRat_atRat_unpack hFA
      have hFB := bigRatArrayAt_focus (i := i.toNat) hiB
        (fperm% hflat : (BigRatArrayAt st eB B.entries ⋆ _) ml)
      obtain ⟨bn, bd, hdbn, hdbd, hCB⟩ := bigRat_atRat_unpack hFB
      have hldAN : loadVal ml i64 (eA + i * 16#64) = some an := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hCA)
      have hldAD : loadVal ml i64 (eA + i * 16#64 + 8#64) = some ad := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hCA)
      have hldBN : loadVal ml i64 (eB + i * 16#64) = some bn := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hCB)
      have hldBD : loadVal ml i64 (eB + i * 16#64 + 8#64) = some bd := by
        rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hCB)
      fsteps_straight; refine wp_ld hldEA ?_; fsteps_straight; refine wp_ld hldAN ?_
      fsteps_straight; refine wp_ld hldEB ?_; fsteps_straight; refine wp_ld hldBN ?_
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, (BigRat.ofRat (A.entries[i.toNat]'hiA)).num,
        (BigRat.ofRat (B.entries[i.toNat]'hiB)).num, _, hwf, hdan, hdbn,
        fperm% hm, ?_⟩
      fsteps_straight; fbranch hneN heqN
      · fsteps_straight; have hne : A ≠ B := fun h => by
          subst h; exact hneN ((cmpInt64_eq_zero_iff_kit _ _).mpr rfl)
        simpa [hne] using hQ
      have hnumEq : (BigRat.ofRat (A.entries[i.toNat]'hiA)).num =
          (BigRat.ofRat (B.entries[i.toNat]'hiB)).num :=
        (cmpInt64_eq_zero_iff_kit _ _).mp heqN
      fsteps_straight; refine wp_ld hldEA ?_; fsteps_straight; refine wp_ld hldAD ?_
      fsteps_straight; refine wp_ld hldEB ?_; fsteps_straight; refine wp_ld hldBD ?_
      refine wp_call_spec hCmp ?_; dsimp only [vals, Arg.val]
      refine ⟨st, ((BigRat.ofRat (A.entries[i.toNat]'hiA)).den : Int),
        ((BigRat.ofRat (B.entries[i.toNat]'hiB)).den : Int), _, hwf, hdad, hdbd,
        fperm% hm, ?_⟩
      fsteps_straight; fbranch hneD heqD
      · fsteps_straight; have hne : A ≠ B := fun h => by
          subst h; exact hneD ((cmpInt64_eq_zero_iff_kit _ _).mpr rfl)
        simpa [hne] using hQ
      have hdenEq : (BigRat.ofRat (A.entries[i.toNat]'hiA)).den =
          (BigRat.ofRat (B.entries[i.toNat]'hiB)).den :=
        Int.ofNat.inj ((cmpInt64_eq_zero_iff_kit _ _).mp heqD)
      have hqEq : A.entries[i.toNat]'hiA = B.entries[i.toNat]'hiB := by
        have hbr : BigRat.ofRat (A.entries[i.toNat]'hiA) = BigRat.ofRat (B.entries[i.toNat]'hiB) :=
          BigRat.ext hnumEq hdenEq
        have := congrArg BigRat.toRat hbr
        simpa [BigRat.toRat_ofRat] using this
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      fsteps_straight
      refine hBack (i + 1#64) ml (by omega) ⟨rfl, by omega, fun k hkA hkB hk => ?_⟩
      rw [hi1] at hk
      by_cases hki : k = i.toNat
      · subst hki; exact hqEq
      · exact hall k hkA hkB (by omega)
    · rw [hnNat] at hige
      have hiEq : i.toNat = A.rows * A.cols := by omega
      have hAB : A = B := by
        unfold FmpqMat.Wf at hAwf hBwf
        cases A with | mk rA cA eA =>
        cases B with | mk rB cB eB =>
        dsimp only at hrEq hcEq hAwf hBwf hiEq hall
        subst hrEq; subst hcEq; congr 1
        apply List.ext_getElem (by omega)
        intro k hk1 hk2; exact hall k hk1 hk2 (by omega)
      fsteps_straight; simpa [hAB] using hQ
  · fsteps_straight
    exact hJ 0#64 m ⟨rfl, Nat.zero_le _, fun _ _ _ hk => by simp at hk⟩

/-- Inner `j`-loop helper for `fmpq_mat_hilbert_wp` (`0 < r ∧ 0 < c`). -/
private theorem fmpq_mat_hilbert_inner_wp {Γ : Env}
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec)
    {pool mat ePtr i : BitVec 64} {st stI : PoolState} {r c : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64} {Q : Post [i64]} {X : XPost}
    {Jout : Cont [i64]}
    (hwfI : stI.Wf) (hExtI : st.Extends stI)
    (hrLt : r < 2 ^ 56) (hcLt : c < 2 ^ 56) (hlt : r * c < 2 ^ 56) (hiLt : i.toNat < r)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 → (BiPool.At pool st' ⋆ FmpqMatAt st' mat (qMatHilbert r c) ⋆ R) m' →
        Q (1#64, ()) m') ∧
      (rc = 0#64 → (BiPool.At pool st' ⋆ FmpqMatSlot mat r c ⋆ R) m' → Q (0#64, ()) m'))
    (hBackOut : ∀ (y : BitVec 64) (m' : Mem 64), r - y.toNat < r - i.toNat →
      (∃ st' : PoolState, st'.Wf ∧ st.Extends st' ∧ y.toNat ≤ r ∧
       (BiPool.At pool st' ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
        cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
        BigRatArrayAt st' ePtr ((qMatHilbert r c).entries.take (y.toNat * c)) ⋆
        BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (y.toNat * c))) (r * c - y.toNat * c) ⋆ R) m') →
      Jout (y, ()) m')
    (hml : (BiPool.At pool stI ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
      cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
      BigRatArrayAt stI ePtr ((qMatHilbert r c).entries.take (i.toNat * c)) ⋆
      BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c))) (r * c - i.toNat * c) ⋆ R) ml) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun xs =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 c), ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var i, Arg.var xs.fst, ())) fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_1.fst, Arg.imm 1, ())) fun p_2 =>
          Expr.call (as := [i64, i64]) (bs := [i64]) "bi_from_i64"
            (Arg.var pool, Arg.var p_2.fst, ()) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
            (Arg.var p_3.fst, Arg.imm 0, ())) fun p_4 =>
          Expr.jnz (Arg.var p_4.fst) (Expr.ret (Arg.imm 0, ()))
            (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.var (BitVec.ofNat 64 c), ()))
              fun p_5 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_5.fst, Arg.var xs.fst, ())) fun p_6 =>
            Expr.load i64 (Arg.var mat) fun ld =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_6.fst, Arg.imm 16, ())) fun p_7 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_7.fst, ())) fun p_8 =>
            Expr.store (t := i64) (Arg.imm 3) (Arg.var p_8.fst)
              (Expr.load i64 (Arg.var mat) fun ld_1 =>
              Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_6.fst, Arg.imm 16, ())) fun p_9 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_1, Arg.var p_9.fst, ())) fun p_10 =>
              Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_10.fst, Arg.imm 8, ())) fun p_11 =>
              Expr.store (t := i64) (Arg.var p_3.fst) (Arg.var p_11.fst)
                (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_12 =>
                Expr.jump Js.fst (Arg.var p_12.fst, ())))))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var i, Arg.imm 1, ())) fun p_13 =>
          Expr.jump Jout (Arg.var p_13.fst, ()))) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.imm 0, ())) ml := by
  let H := qMatHilbert r c
  have hHwf : H.entries.length = r * c := qMatOfFn_wf r c _
  have hcNat : (BitVec.ofNat 64 c).toNat = c := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun j => c - j.toNat)
    (inv := fun j mj =>
      ∃ stj : PoolState, stj.Wf ∧ st.Extends stj ∧ j.toNat ≤ c ∧
      (BiPool.At pool stj ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
       cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
       BigRatArrayAt stj ePtr (H.entries.take (i.toNat * c + j.toNat)) ⋆
       BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
         (r * c - (i.toNat * c + j.toNat)) ⋆ R) mj)
  · rintro ⟨stj, hwfJ, hExtJ, hjle, hmj⟩
    fbranch hjlt hjge
    · rw [hcNat] at hjlt
      have hidxLt : i.toNat * c + j.toNat < r * c := by
        have h1 : (i.toNat + 1) * c ≤ r * c := Nat.mul_le_mul_right c hiLt
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hsumNat : (i + j + 1#64).toNat = i.toNat + j.toNat + 1 := by
        rw [BitVec.toNat_add, BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      have hsumInt : (i + j + 1#64).toInt = ((i.toNat + j.toNat + 1 : Nat) : Int) := by
        rw [BitVec.toInt_eq_toNat_cond]; split
        · rw [hsumNat]
        · omega
      refine wp_call_spec hFromOom ?_; dsimp only [vals, Arg.val]
      refine ⟨stj, _, hwfJ, fperm% hmj, ?_⟩
      dsimp only; intro dH st2 m2 hwf2 hExtJ2 hdRes hm2
      have hExt02 := PoolState.Extends.trans hExtJ hExtJ2
      fbranch hdOom hdOk
      · -- OOM: downgrade prefix `BigRatArrayAt` to `BigRatSlotsAt` and merge!
        have hm2' := bigRatArrayAt_to_slotsAt_sep
          (fperm% hm2 : (BigRatArrayAt stj ePtr _ ⋆ _) m2)
        have htLen : (H.entries.take (i.toNat * c + j.toNat)).length = i.toNat * c + j.toNat :=
          List.length_take_of_le (by omega)
        rw [htLen] at hm2'
        have hmerge : (BigRatSlotsAt ePtr (i.toNat * c + j.toNat) ⋆
            BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
              (r * c - (i.toNat * c + j.toNat))) = BigRatSlotsAt ePtr (r * c) := by
          rw [← bigRatSlotsAt_add,
            show (i.toNat * c + j.toNat) + (r * c - (i.toNat * c + j.toNat)) =
            r * c by omega]
        have hm2'' : ((BigRatSlotsAt ePtr (i.toNat * c + j.toNat) ⋆
            BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
              (r * c - (i.toNat * c + j.toNat))) ⋆
            (BiPool.At pool st2 ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆ R)) m2 := fperm% hm2'
        rw [hmerge] at hm2''
        have hslot := fmpqMatSlot_pack hlt
          (fperm% hm2'' :
            (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatSlotsAt ePtr (r * c) ⋆
             (BiPool.At pool st2 ⋆ R)) m2)
        exact (hQ 0#64 st2 m2 (Or.inl rfl) hwf2 hExt02).2 rfl (fperm% hslot)
      · have hdDen : BigInt.Denotes st2 dH ((i.toNat + j.toNat + 1 : Nat) : Int) := by
          have h := hdRes.resolve_left hdOk
          change BigInt.Denotes st2 dH (i + j + 1#64).toInt at h
          rwa [hsumInt] at h
        have hidxBv : (i * BitVec.ofNat 64 c + j).toNat = i.toNat * c + j.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, hcNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hldE : loadVal m2 i64 mat = some ePtr := loadVal_cell64 (fperm% hm2)
        have hrem : r * c - (i.toNat * c + j.toNat) = 1 + (r * c - (i.toNat * c + j.toNat + 1)) :=
          by
          omega
        have hsp : BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
              (r * c - (i.toNat * c + j.toNat)) =
            (BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
               (r * c - (i.toNat * c + j.toNat + 1))) := by
          rw [hrem, bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
          congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
        rw [hsp] at hm2
        have hmS : (BigRat.Slot (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) ⋆
            (BiPool.At pool st2 ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
             BigRatArrayAt stj ePtr (H.entries.take (i.toNat * c + j.toNat)) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
               (r * c - (i.toNat * c + j.toNat + 1)) ⋆ R)) m2 := fperm% hm2
        rcases sep_iff.mp hmS with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
        have hx0 : (cell64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) w0 ⋆
            (cell64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) w1 ⋆
              (BiPool.At pool st2 ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
               cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
               BigRatArrayAt stj ePtr (H.entries.take (i.toNat * c + j.toNat)) ⋆
               BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
                 (r * c - (i.toNat * c + j.toNat + 1)) ⋆ R))) m2 := by
          have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) m2 :=
            sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
          fperm hy
        obtain ⟨hok1, hm2a⟩ := store_cell64 3#64 hx0
        have hldE1 : loadVal
          (storeMem m2 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) 3#64)
            i64 mat = some ePtr := loadVal_cell64 (fperm% hm2a)
        obtain ⟨hok2, hm3⟩ := store_cell64 dH
          (m := storeMem m2 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) 3#64)
          (fperm% hm2a :
            (cell64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) w1 ⋆ _)
              (storeMem m2 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) 3#64))
        have hbr := bigRat_atRat_pack (st := st2)
          (out := ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
          (q := hilbertEntry i.toNat j.toNat)
          (m := storeMem
            (storeMem m2 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) 3#64)
            i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) dH)
          (by rw [fm_hilbert_bigRat]; exact BigInt.Denotes.one st2)
          (by rw [fm_hilbert_bigRat]; exact hdDen) (fperm% hm3)
        have hbrMono : (BigRatArrayAt st2 ePtr (H.entries.take (i.toNat * c + j.toNat)) ⋆
            (BiPool.At pool st2 ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
             cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
             BigRat.AtRat st2 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)))
               (hilbertEntry i.toNat j.toNat) ⋆
             BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat + 1)))
               (r * c - (i.toNat * c + j.toNat + 1)) ⋆ R))
            (storeMem (storeMem m2 i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat))) 3#64)
              i64 (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) + 8#64) dH) :=
          sep_mono (P' := BigRatArrayAt st2 ePtr (H.entries.take (i.toNat * c + j.toNat)))
            (fun _ h => BigRatArrayAt.mono hExtJ2 h) (fperm% hbr)
        have hptr : ePtr + (i * BitVec.ofNat 64 c + j) * (16 : BitVec 64) =
            ePtr + BitVec.ofNat 64 (16 * (i.toNat * c + j.toNat)) := by
          change ePtr + (i * BitVec.ofNat 64 c + j) * 16#64 = _
          rw [bv64_ptr_add_mul16, hidxBv]
        have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        fsteps_straight; refine wp_ld hldE ?_; fsteps_straight; rw [hptr]
        refine wp_st_imm hok1 ?_; fsteps_straight; refine wp_ld hldE1 ?_; fsteps_straight; rw [hptr]
        refine wp_st hok2 ?_; fsteps_straight
        refine hBack (j + 1#64) _ (by omega) ⟨st2, hwf2, hExt02, by omega, ?_⟩
        have hget : H.entries[i.toNat * c + j.toNat]'(by omega) = hilbertEntry i.toNat j.toNat :=
          fm_qMatOfFn_entries_getElem r c hilbertEntry hiLt hjlt _
        have htake : H.entries.take (i.toNat * c + (j.toNat + 1)) =
            H.entries.take (i.toNat * c + j.toNat) ++ [hilbertEntry i.toNat j.toNat] := by
          rw [← Nat.add_assoc, List.take_succ_eq_append_getElem (by omega), hget]
        have htLen : (H.entries.take (i.toNat * c + j.toNat)).length = i.toNat * c + j.toNat :=
          List.length_take_of_le (by omega)
        rw [hj1, htake, bigRatArrayAt_append, htLen]
        simp only [BigRatArrayAt, sep_emp]
        rw [show i.toNat * c + (j.toNat + 1) = i.toNat * c + j.toNat + 1 by omega]
        fperm hbrMono
    · rw [hcNat] at hjge
      have hjEq : j.toNat = c := by omega
      have hmul : i.toNat * c + j.toNat = (i.toNat + 1) * c := by
        rw [hjEq, Nat.add_mul, Nat.one_mul]
      rw [hmul] at hmj
      fsteps_straight
      exact hBackOut (i + 1#64) mj (by omega) ⟨stj, hwfJ, hExtJ, by omega, by rw [hi1]; exact hmj⟩
  · fsteps_straight
    refine hJ 0#64 ml ⟨stI, hwfI, hExtI, Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
    exact hml

theorem fmpq_mat_hilbert_wp (Γ : Env)
    (hFromOom : Γ.Has "bi_from_i64" biFromI64OomSpec) :
    ∀ xs m Q X, fmpqMatHilbertSpec xs m Q X → Func.wp Γ fmpq_mat_hilbert.body xs m Q X := by
  rintro ⟨pool, mat, ⟨⟩⟩ m Q X ⟨st, r, c, R, hwf, hm, hQ⟩
  obtain ⟨ePtr, hlt, hflat⟩ := fmpqMatSlot_unpack
    (fperm% hm : (FmpqMatSlot mat r c ⋆ (BiPool.At pool st ⋆ R)) m)
  let H := qMatHilbert r c
  have hHwf : H.Wf := qMatOfFn_wf r c _
  have hHlen : H.entries.length = r * c := hHwf
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 r) := loadVal_cell64 (fperm% hflat)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 c) :=
    loadVal_cell64 (fperm% hflat)
  dsimp only [Func.wp, fmpq_mat_hilbert, fmpq_mat_hilbert_body]
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
  by_cases hrc : r = 0 ∨ c = 0
  · have hmul0 : r * c = 0 := by rcases hrc with rfl | rfl <;> simp
    have hnil : H.entries = [] := List.eq_nil_of_length_eq_zero (by rw [hHlen, hmul0])
    have hpack : (BiPool.At pool st ⋆ FmpqMatAt st mat H ⋆ R) m := by
      rw [hmul0] at hflat
      have hAt := fmpqMatAt_pack (M := H) hHwf hlt
        (by change (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
              cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatArrayAt st ePtr H.entries ⋆
              (BiPool.At pool st ⋆ R)) m
            rw [hnil]; simpa [BigRatArrayAt, BigRatSlotsAt] using hflat)
      fperm hAt
    fwhile_vars (μ := fun i => (BitVec.ofNat 64 r).toNat - i.toNat)
      (inv := fun i ml => ml = m ∧ i.toNat ≤ (BitVec.ofNat 64 r).toNat)
    · rintro ⟨rfl, hile⟩
      fbranch hilt hige
      · rcases hrc with rfl | rfl
        · simp at hilt
        · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hBackOut := hBack
          fwhile_vars (μ := fun j => j.toNat) (inv := fun j mj => mj = ml ∧ j = 0#64)
          · rintro ⟨rfl, rfl⟩
            fbranch hjlt hjge
            · simp at hjlt
            · fsteps_straight; exact hBackOut (i + 1#64) mj (by omega) ⟨rfl, by omega⟩
          · fsteps_straight; exact hJ 0#64 ml ⟨rfl, rfl⟩
      · fsteps_straight
        exact (hQ 1#64 st ml (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl hpack
    · fsteps_straight; exact hJ 0#64 m ⟨rfl, Nat.zero_le _⟩
  · have hrPos : 0 < r := by omega
    have hcPos : 0 < c := by omega
    have ⟨hrLt, hcLt⟩ := fm_mul_pos_bounds hrPos hcPos hlt
    have hrNat : (BitVec.ofNat 64 r).toNat = r := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    fwhile_vars (μ := fun i => r - i.toNat)
      (inv := fun i ml =>
        ∃ stI : PoolState, stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ r ∧
        (BiPool.At pool stI ⋆ cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
         cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆
         BigRatArrayAt stI ePtr (H.entries.take (i.toNat * c)) ⋆
         BigRatSlotsAt (ePtr + BitVec.ofNat 64 (16 * (i.toNat * c))) (r * c - i.toNat * c) ⋆ R) ml)
    · rintro ⟨stI, hwfI, hExtI, hile, hml⟩
      fbranch hilt hige
      · rw [hrNat] at hilt
        exact fmpq_mat_hilbert_inner_wp hFromOom hwfI hExtI hrLt hcLt hlt hilt hQ hBack hml
      · rw [hrNat] at hige
        have hiEq : i.toNat = r := by omega
        rw [hiEq, Nat.sub_self, List.take_of_length_le (by rw [hHlen]; exact Nat.le_refl _)] at hml
        simp only [BigRatSlotsAt] at hml
        have hAt := fmpqMatAt_pack (M := H) hHwf hlt
          (by change (cell64 mat ePtr ⋆ cell64 (mat + 8#64) (BitVec.ofNat 64 r) ⋆
                cell64 (mat + 16#64) (BitVec.ofNat 64 c) ⋆ BigRatArrayAt stI ePtr H.entries ⋆
                (BiPool.At pool stI ⋆ R)) ml
              fperm hml)
        fsteps_straight
        exact (hQ 1#64 stI ml (Or.inr rfl) hwfI hExtI).1 rfl (fperm% hAt)
    · fsteps_straight
      refine hJ 0#64 m ⟨st, hwf, PoolState.Extends.refl st, Nat.zero_le _, ?_⟩
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, List.take_zero, BigRatArrayAt,
        Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
      fperm hflat

/-! ## 4. `fmpq_mat_trace_ptrs_wp` & `fmpq_mat_trace_full_wp` -/

theorem fmpq_mat_trace_ptrs_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec) :
    ∀ xs m Q X, fmpqMatTracePtrsSpec xs m Q X → Func.wp Γ fmpq_mat_trace.body xs m Q X := by
  rintro ⟨ctx, res, mat, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, M, dMat, R, hwf, harWf, hsq, hm, hQ⟩
  obtain ⟨eMat, hMwf, hltM, hDMat, hmFlat⟩ := fm_fmpqMatAt_withDom_unpack
    (fperm% hm :
      (WithDom (FmpqMatAt st mat M) dMat ⋆ (FlintPolyCtxPtrs ctx pool arena st ar ⋆
        BigRat.Slot res ⋆ R)) m)
  have hctxFlat := fm_ctxPtrs_unpack
    (fperm% hmFlat : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hnLt : M.rows < 2 ^ 28 := fm_qMat_rows_lt_of_sq hsq hltM
  have hnNat : (BitVec.ofNat 64 M.rows).toNat = M.rows := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hldR : loadVal m i64 (mat + 8#64) = some (BitVec.ofNat 64 M.rows) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldC : loadVal m i64 (mat + 16#64) = some (BitVec.ofNat 64 M.cols) :=
    loadVal_cell64 (fperm% hctxFlat)
  dsimp only [Func.wp, fmpq_mat_trace, fmpq_mat_trace_body]
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight; refine wp_ld hldC ?_; fsteps_straight
  fbranch hneRC heqRC
  · exact absurd (by rw [hsq]) hneRC
  fsteps_straight; refine wp_ld hldR ?_; fsteps_straight
  fbranch hn0 hnNz
  · have h0 : M.rows = 0 := by have := bv64_eq_zero_toNat hn0; rwa [hnNat] at this
    obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
      (fperm% hm :
        (BigRat.Slot res ⋆ (FlintPolyCtxPtrs ctx pool arena st ar ⋆
          WithDom (FmpqMatAt st mat M) dMat ⋆ R)) m)
    have hbr := bigRat_atRat_pack (st := st) (q := qMatTrace M)
      (by unfold qMatTrace; rw [h0]; exact BigInt.Denotes.zero st)
      (by unfold qMatTrace; rw [h0]; exact BigInt.Denotes.one st) hm2
    fsteps_straight; refine wp_st_imm hok1 ?_; fsteps_straight; refine wp_st_imm hok2 ?_
    fsteps_straight
    exact (hQ 1#64 st _ (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl (fperm% hbr)
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hctxFlat)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctxFlat)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hctxFlat; fperm hctxFlat)
  fsteps_straight; refine wp_ld hldArena ?_; fsteps_straight; refine wp_ld hldPool ?_
  fsteps_straight; refine wp_ld hldTop ?_
  -- Enter clean mark/release arena frame
  have hmFrame := arena_enter_frame
    (fperm% hctxFlat : (FlintArenaAt arena ar ⋆ _) m)
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, fperm% hmFrame, ?_⟩
  dsimp only; intro acc m1 hAllocRes
  fbranch hnull hnn
  · rcases hAllocRes with ⟨_, hm1⟩ | ⟨_, hne, _⟩
    · have hm1' : (FlintArenaAt arena ar ⋆ (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          BiPool.At pool st ⋆ BigRat.Slot res ⋆ cell64 mat eMat ⋆
          cell64 (mat + 8#64) (BitVec.ofNat 64 M.rows) ⋆
          cell64 (mat + 16#64) (BitVec.ofNat 64 M.cols) ⋆
          BigRatArrayAt st eMat M.entries ⋆ R)) m1 := by
        unfold FlintArenaAt at hm1 ⊢; dsimp only [ArenaState.clearRetired] at hm1
        rw [memDom_empty] at hm1; fperm hm1
      have hctx1 := fm_ctxPtrs_pack (fperm% hm1' :
        (cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆ BiPool.At pool st ⋆
         FlintArenaAt arena ar ⋆ _) m1)
      have hmat1 := fm_fmpqMatAt_withDom_pack (D := dMat) hMwf hltM hDMat (m := m1)
        (fperm% hctx1)
      fsteps_straight
      exact (hQ 0#64 st m1 (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl
        (fperm% hmat1)
    · exact absurd hnull hne
  · rcases hAllocRes with ⟨h0, _⟩ | ⟨haccEq, _, halLe, hwf1, hExt1, hm1⟩
    · exact absurd h0 hnn
    have hal16 : (((if (16 : BitVec 64).toNat =
      0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
        16 := by decide
    rw [hal16] at halLe hwf1 hExt1 hm1
    have hm1Slot := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
      (fperm% hm1 : (region acc 16 ⋆ _) m1)
    simp only [BigRatSlotsAt] at hm1Slot
    obtain ⟨hok1, hok2, hm2⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
      (fperm% hm1Slot : (BigRat.Slot acc ⋆ _) m1)
    have hacc0 := bigRat_atRat_pack (st := st) (q := (0 : Rat))
      (m := storeMem (storeMem m1 i64 acc 1#64) i64 (acc + 8#64) 3#64)
      (BigInt.Denotes.zero st) (BigInt.Denotes.one st) hm2
    have hmat0 := fm_fmpqMatAt_withDom_pack (D := dMat) hMwf hltM hDMat
      (m := storeMem (storeMem m1 i64 acc 1#64) i64 (acc + 8#64) 3#64)
      (fperm% hacc0)
    fsteps_straight; refine wp_st_imm hok1 ?_; fsteps_straight; refine wp_st_imm hok2 ?_
    fsteps_straight
    fwhile_vars (μ := fun i => M.rows - i.toNat)
      (inv := fun i ml =>
        ∃ stI : PoolState, stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ M.rows ∧
        (BiPool.At pool stI ⋆ BigRat.AtRat stI acc (polyRatSum (fun k => M.get k k) i.toNat) ⋆
         WithDom (FmpqMatAt stI mat M) dMat ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
         FlintArenaAt arena (ar.clearRetired.bump 16) ⋆ MemDom ar.retired ⋆
         BigRat.Slot res ⋆ R) ml)
    · rintro ⟨stI, hwfI, hExtI, hile, hml⟩
      fbranch hilt hige
      · rw [hnNat] at hilt
        obtain ⟨eMatI, _, _, hDMatI, hmMI⟩ := fm_fmpqMatAt_withDom_unpack
          (fperm% hml : (WithDom (FmpqMatAt stI mat M) dMat ⋆ _) ml)
        have hldEM : loadVal ml i64 mat = some eMatI := loadVal_cell64 (fperm% hmMI)
        have hdiagLt : i.toNat * M.rows + i.toNat < M.entries.length := by
          rw [hMwf, ← hsq]
          have h1 : (i.toNat + 1) * M.rows ≤ M.rows * M.rows := Nat.mul_le_mul_right M.rows hilt
          rw [Nat.add_mul, Nat.one_mul] at h1; omega
        have hmulLt : i.toNat * M.rows < 2 ^ 56 := by
          have h1 : i.toNat * M.rows ≤ M.rows * M.rows := Nat.mul_le_mul_right M.rows (by omega)
          rw [← hsq] at hltM; omega
        have hdiagBv : (i * BitVec.ofNat 64 M.rows + i).toNat = i.toNat * M.rows + i.toNat := by
          rw [BitVec.toNat_add, BitVec.toNat_mul, hnNat, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt (by omega)]
        have hptrD : eMatI + (i * BitVec.ofNat 64 M.rows + i) * (16 : BitVec 64) =
            eMatI + BitVec.ofNat 64 (16 * (i.toNat * M.rows + i.toNat)) := by
          change eMatI + (i * BitVec.ofNat 64 M.rows + i) * 16#64 = _
          rw [bv64_ptr_add_mul16, hdiagBv]
        have hmFoc := bigRatArrayAt_focus (i := i.toNat * M.rows + i.toNat) hdiagLt
          (fperm% hmMI : (BigRatArrayAt stI eMatI M.entries ⋆ _) ml)
        obtain ⟨hneAcc, hmPre⟩ := bigRatBinPre_inplace_l
          (fperm% hmFoc :
            (BigRat.AtRat stI acc _ ⋆ BigRat.AtRat stI _ _ ⋆ _) ml)
        fsteps_straight; refine wp_ld hldEM ?_; fsteps_straight; rw [hptrD]
        refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
        refine ⟨stI, polyRatSum (fun k => M.get k k) i.toNat,
          M.entries[i.toNat * M.rows + i.toNat]'hdiagLt, _, hwfI, by fperm hmPre, ?_⟩
        dsimp only; intro rc st2 m2 hrc hwf2 hExtI2
        have hExt02 := PoolState.Extends.trans hExtI hExtI2
        constructor
        · intro hrc1 hm2; subst hrc1
          have hmPost := bigRatBinPost_inplace_l hneAcc
            (fperm% hm2 : (BigRatBinPost st2 acc acc _ _ _ _ ⋆ _) m2)
          have htakeM : (BigRatArrayAt st2 eMatI (M.entries.take (i.toNat * M.rows + i.toNat)) ⋆
            _) m2 :=
            sep_mono (P' := BigRatArrayAt st2 eMatI _) (fun _ h => BigRatArrayAt.mono hExtI2 h)
              (fperm% hmPost)
          have hdropM :
            (BigRatArrayAt st2 (eMatI + BitVec.ofNat 64 (16 * (i.toNat * M.rows + i.toNat + 1)))
              (M.entries.drop (i.toNat * M.rows + i.toNat + 1)) ⋆ _) m2 :=
            sep_mono (P' := BigRatArrayAt st2 _ _) (fun _ h => BigRatArrayAt.mono hExtI2 h)
              (fperm% htakeM)
          have hArr2 := bigRatArrayAt_unfocus (m := m2) (i := i.toNat * M.rows + i.toNat)
            (q' := M.entries[i.toNat * M.rows + i.toNat]'hdiagLt) hdiagLt
            (by fperm hdropM)
          rw [List.set_getElem_self] at hArr2
          have hmat2 := fm_fmpqMatAt_withDom_pack (D := dMat) hMwf hltM hDMatI (m := m2)
            (fperm% hArr2)
          have hgetEq : M.entries[i.toNat * M.rows + i.toNat]'hdiagLt = M.get i.toNat i.toNat := by
            have := fm_qMat_get_eq_getElem hMwf hilt (hsq ▸ hilt)
            simpa [hsq] using this.symm
          have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          fguard; fsteps_straight
          refine hBack (i + 1#64) m2 (by omega) ⟨st2, hwf2, hExt02, by omega, ?_⟩
          rw [hi1, polyRatSum, ← hgetEq]; fperm hmat2
        · intro hrc0 hm2; subst hrc0
          have hmFail := bigRatBinFail_inplace_l hneAcc
            (fperm% hm2 : (BigRatBinFail st2 acc acc _ _ _ ⋆ _) m2)
          have htakeM : (BigRatArrayAt st2 eMatI (M.entries.take (i.toNat * M.rows + i.toNat)) ⋆
            _) m2 :=
            sep_mono (P' := BigRatArrayAt st2 eMatI _) (fun _ h => BigRatArrayAt.mono hExtI2 h)
              (fperm% hmFail)
          have hdropM :
            (BigRatArrayAt st2 (eMatI + BitVec.ofNat 64 (16 * (i.toNat * M.rows + i.toNat + 1)))
              (M.entries.drop (i.toNat * M.rows + i.toNat + 1)) ⋆ _) m2 :=
            sep_mono (P' := BigRatArrayAt st2 _ _) (fun _ h => BigRatArrayAt.mono hExtI2 h)
              (fperm% htakeM)
          have hArr2 := bigRatArrayAt_unfocus (m := m2) (i := i.toNat * M.rows + i.toNat)
            (q' := M.entries[i.toNat * M.rows + i.toNat]'hdiagLt) hdiagLt
            (by fperm hdropM)
          rw [List.set_getElem_self] at hArr2
          have hmat2 := fm_fmpqMatAt_withDom_pack (D := dMat) hMwf hltM hDMatI (m := m2)
            (fperm% hArr2)
          have haccDom := bigRatSlot_to_memDom_sep
            (fperm% hmat2 : (BigRat.Slot acc ⋆ _) m2)
          obtain ⟨hokRel, hmRel⟩ := arena_release_frame (ar0 := ar) (m := m2) hwf1 rfl rfl
            (by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega)
            (fun k => by
              dsimp only [ArenaState.bump, ArenaState.clearRetired] at haccEq ⊢
              rw [haccEq, Nat.add_sub_cancel_left]; simp)
            (fperm% haccDom :
              (FlintArenaAt arena (ar.clearRetired.bump 16) ⋆ MemDom (inRange acc 16) ⋆
               MemDom ar.retired ⋆ _) m2)
          have hctxRel := fm_ctxPtrs_pack (m :=
            storeMem m2 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
            (fperm% hmRel)
          fguard
          exact wp_ret_store_off hokRel ((hQ 0#64 st2 _ (Or.inl rfl) hwf2 hExt02).2 rfl
            (by change (FlintPolyCtxPtrs ctx pool arena st2 ar ⋆ BigRat.Slot res ⋆
                  WithDom (FmpqMatAt st2 mat M) dMat ⋆ R)
                  (storeMem m2 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
                fperm hctxRel))
      · rw [hnNat] at hige
        have hiEq : i.toNat = M.rows := by omega
        rw [hiEq] at hml
        change (BiPool.At pool stI ⋆ BigRat.AtRat stI acc (qMatTrace M) ⋆
          WithDom (FmpqMatAt stI mat M) dMat ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
          FlintArenaAt arena (ar.clearRetired.bump 16) ⋆ MemDom ar.retired ⋆
          BigRat.Slot res ⋆ R) ml at hml
        obtain ⟨an, ad, hdan, hdad, hmAcc⟩ := bigRat_atRat_unpack
          (fperm% hml : (BigRat.AtRat stI acc (qMatTrace M) ⋆ _) ml)
        have hldN : loadVal ml i64 acc = some an := loadVal_cell64 (fperm% hmAcc)
        have hldD : loadVal ml i64 (acc + 8#64) = some ad := loadVal_cell64 (fperm% hmAcc)
        obtain ⟨hok1, hok2, hmRes⟩ := bigRat_slot_store (hn := an) (hd := ad)
          (fperm% hmAcc : (BigRat.Slot res ⋆ _) ml)
        have hldD1 : loadVal (storeMem ml i64 res an) i64 (acc + 8#64) = some ad := by
          have hm0 : (BigRat.Slot res ⋆
              (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ BiPool.At pool stI ⋆
               WithDom (FmpqMatAt stI mat M) dMat ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               FlintArenaAt arena (ar.clearRetired.bump 16) ⋆ MemDom ar.retired ⋆ R)) ml :=
            fperm% hmAcc
          rcases sep_iff.mp hm0 with ⟨ma, mb, hu, hd, ⟨w0, w1, hma⟩, hmb⟩
          have hx : (cell64 res w0 ⋆ (cell64 (res + 8#64) w1 ⋆
              (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ BiPool.At pool stI ⋆
               WithDom (FmpqMatAt stI mat M) dMat ⋆ cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               FlintArenaAt arena (ar.clearRetired.bump 16) ⋆ MemDom ar.retired ⋆ R))) ml := by
            have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) ml := sep_iff.mpr ⟨ma, mb, hu, hd, hma, hmb⟩
            fperm hy
          obtain ⟨_, hx1⟩ := store_cell64 an hx
          exact loadVal_cell64 (fperm% hx1)
        have hresAt := bigRat_atRat_pack (st := stI) (q := qMatTrace M) hdan hdad hmRes
        have haccAt := bigRat_atRat_pack (st := stI) (q := qMatTrace M)
          (m := storeMem (storeMem ml i64 res an) i64 (res + 8#64) ad) hdan hdad
          (fperm% hresAt :
            (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ _)
              (storeMem (storeMem ml i64 res an) i64 (res + 8#64) ad))
        have haccDom := bigRatAtRat_to_memDom_sep haccAt
        obtain ⟨hokRel, hmRel⟩ := arena_release_frame (ar0 := ar)
          (m := storeMem (storeMem ml i64 res an) i64 (res + 8#64) ad) hwf1 rfl rfl
          (by dsimp [ArenaState.bump, ArenaState.clearRetired]; omega)
          (fun k => by
            dsimp only [ArenaState.bump, ArenaState.clearRetired] at haccEq ⊢
            rw [haccEq, Nat.add_sub_cancel_left]; simp)
          (fperm% haccDom :
            (FlintArenaAt arena (ar.clearRetired.bump 16) ⋆ MemDom (inRange acc 16) ⋆
             MemDom ar.retired ⋆ _)
              (storeMem (storeMem ml i64 res an) i64 (res + 8#64) ad))
        have hctxRel := fm_ctxPtrs_pack
          (m := storeMem (storeMem (storeMem ml i64 res an) i64 (res + 8#64) ad)
            i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
          (fperm% hmRel)
        fsteps_straight; refine wp_ld hldN ?_; fsteps_straight; refine wp_st hok1 ?_
        fsteps_straight; refine wp_ld hldD1 ?_; fsteps_straight; refine wp_st hok2 ?_
        exact wp_ret_store_off hokRel
          ((hQ 1#64 stI _ (Or.inr rfl) hwfI hExtI).1 rfl (fperm% hctxRel))
    · fsteps_straight
      refine hJ 0#64 _ ⟨st, hwf, PoolState.Extends.refl st, Nat.zero_le _, ?_⟩
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, polyRatSum]
      fperm hmat0

theorem fmpq_mat_trace_full_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec) :
    ∀ xs m Q X, fmpqMatTraceFullSpec xs m Q X → Func.wp Γ fmpq_mat_trace.body xs m Q X := by
  refine Spec.impl_or (fun xs m Q X h => ?_) (fmpq_mat_trace_ptrs_wp Γ hAlloc hBrAdd)
  rcases xs with ⟨ctx, res, mat, ⟨⟩⟩
  rcases h with ⟨st, ar, M, R, hwf, harWf, hsq, hm, hQ⟩
  obtain ⟨pool, arena, hmP⟩ := fm_ctxAt_to_ptrs
    (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨dMat, hmD⟩ := fm_withDom_intro_sep
    (fperm% hmP : (FmpqMatAt st mat M ⋆ _) m)
  refine fmpq_mat_trace_ptrs_wp Γ hAlloc hBrAdd _ m Q X
    ⟨pool, arena, st, ar, M, dMat, R, hwf, harWf, hsq, fperm% hmD,
      fun rc st' m' hrc hwf' hExt' => ?_⟩
  exact ⟨fun h1 hm' => (hQ rc st' ar m' hrc hwf' hExt' harWf (ArenaState.Extends.refl ar)).1 h1
      (by have h0 := fm_withDom_drop_sep
            (fperm% hm' : (WithDom (FmpqMatAt st' mat M) dMat ⋆ _) m')
          have h := fm_ctxPtrs_to_at (fperm% h0 :
            (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ (BigRat.AtRat st' res (qMatTrace M) ⋆
              FmpqMatAt st' mat M ⋆ R)) m')
          fperm h),
    fun h0 hm' => (hQ rc st' ar m' hrc hwf' hExt' harWf (ArenaState.Extends.refl ar)).2 h0
      (by have h1 := fm_withDom_drop_sep
            (fperm% hm' : (WithDom (FmpqMatAt st' mat M) dMat ⋆ _) m')
          have h := fm_ctxPtrs_to_at (fperm% h1 :
            (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ (BigRat.Slot res ⋆
              FmpqMatAt st' mat M ⋆ R)) m')
          fperm h)⟩

/-! ## 5. `fmpq_mat_mul_ptrs_wp` & `fmpq_mat_mul_full_wp` -/

/-- Release 3 scratch regions `(tmp, acc, prod)` back to `saved_top = ar.top`. -/
private theorem fmpq_mat_mul_release3 {arena : BitVec 64} {ar ar1 ar2 ar3 : ArenaState}
    {tmp acc prod : BitVec 64} {d1 d2 d3 : Nat}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hwf3 : ar3.Wf)
    (h1 : ar1 = ar.clearRetired.bump d1)
    (h2 : ar2 = ar1.bump d2)
    (h3 : ar3 = ar2.bump d3)
    (htmp : d1 > 0 → tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hacc : d2 > 0 → acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + d1))
    (hprod : d3 > 0 → prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2))
    (hm : (FlintArenaAt arena ar3 ⋆
      MemDom (inRange tmp d1) ⋆ MemDom (inRange acc d2) ⋆ MemDom (inRange prod d3) ⋆
      MemDom ar.retired ⋆ R) m) :
    storeOk m i64 (arena + 8#64) ∧
    (FlintArenaAt arena ar ⋆ R) (storeMem m i64 (arena + 8#64) (BitVec.ofNat 64 ar.top)) := by
  have htop3 : ar3.top = ar.top + d1 + d2 + d3 := by
    rw [h3, h2, h1]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have hbuf3 : ar3.bufPtr = ar.bufPtr := by rw [h3, h2, h1]; rfl
  have hcap3 : ar3.cap = ar.cap := by rw [h3, h2, h1]; rfl
  have hret3 : ar3.retired = fun _ => False := by rw [h3, h2, h1]; rfl
  have hm12 := memDom_merge (fperm% hm :
    (MemDom (inRange tmp d1) ⋆ MemDom (inRange acc d2) ⋆ _) m)
  have hm123 := memDom_merge (fperm% hm12 :
    (MemDom (fun k => inRange tmp d1 k ∨ inRange acc d2 k) ⋆ MemDom (inRange prod d3) ⋆ _) m)
  have hfit : d1 + d2 + d3 ≤ 2 ^ 64 := by
    have := hwf3.1; have := hwf3.2.1; omega
  have hcov : ∀ k, ((inRange tmp d1 k ∨ inRange acc d2 k) ∨ inRange prod d3 k) ∨ ar3.retired k ↔
      inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) (ar3.top - ar.top) k := by
    intro k
    rw [hret3, htop3, show ar.top + d1 + d2 + d3 - ar.top = (d1 + d2) + d3 by omega]
    rw [inRange_add_iff hfit, inRange_add_iff (by omega : d1 + d2 ≤ 2 ^ 64)]
    have hp1 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 d1 =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + d1) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have hp2 : ar.bufPtr + BitVec.ofNat 64 ar.top + BitVec.ofNat 64 (d1 + d2) =
        ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    rw [hp1, hp2]
    have e1 : inRange tmp d1 k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 ar.top) d1 k := by
      by_cases h : d1 = 0
      · subst h; simp [inRange_zero]
      · rw [htmp (by omega)]
    have e2 : inRange acc d2 k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + d1)) d2 k := by
      by_cases h : d2 = 0
      · subst h; simp [inRange_zero]
      · rw [hacc (by omega)]
    have e3 : inRange prod d3 k ↔ inRange (ar.bufPtr + BitVec.ofNat 64 (ar.top + d1 + d2)) d3 k :=
      by
      by_cases h : d3 = 0
      · subst h; simp [inRange_zero]
      · rw [hprod (by omega)]
    grind
  exact arena_release_frame hwf3 hbuf3 hcap3 (by omega) hcov (fperm% hm123)

/-- Inner `t`-loop dot product `acc = ∑_{t < A.cols} A[i, t] * B[t, j]` for `fmpq_mat_mul`. -/
private theorem fmpq_mat_mul_dot_wp {Γ : Env}
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    {pool arena savedTop acc prod a b i j : BitVec 64} {st st0 : PoolState} {A B : FmpqMat}
    {dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m0 : Mem 64} {Q : Post [i64]} {X : XPost}
    {eDone : Expr Val Cont [i64]}
    (hwf0 : st0.Wf) (hExt0 : st.Extends st0)
    (hAB : A.cols = B.rows) (hi : i.toNat < A.rows) (hj : j.toNat < B.cols)
    (hkLt : A.cols < 2 ^ 56) (hcLt : B.cols < 2 ^ 56)
    (hFail : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
       FmpqMatAt st' a A ⋆ WithDom (FmpqMatAt st' b B) dB ⋆ R) m' →
      wp Γ Q X
        (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
         Expr.store (t := i64) (Arg.var savedTop) (Arg.var p.fst)
           (Expr.ret (Arg.imm 0, ()))) m')
    (hDone : ∀ (st' : PoolState) (m' : Mem 64), st'.Wf → st.Extends st' →
      (BiPool.At pool st' ⋆
       BigRat.AtRat st' acc (polyRatSum (fun t => A.get i.toNat t * B.get t j.toNat) A.cols) ⋆
       BigRat.Slot prod ⋆ FmpqMatAt st' a A ⋆ WithDom (FmpqMatAt st' b B) dB ⋆ R) m' →
      wp Γ Q X eDone m')
    (hm0 : (BiPool.At pool st0 ⋆ BigRat.AtRat st0 acc (0 : Rat) ⋆ BigRat.Slot prod ⋆
      FmpqMatAt st0 a A ⋆ WithDom (FmpqMatAt st0 b B) dB ⋆ R) m0) :
    wp Γ Q X
      (Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun xs =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 A.cols), ())) fun p =>
        Expr.jnz (Arg.var p.fst)
          (Expr.load i64 (Arg.var a) fun ld =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var i, Arg.var (BitVec.ofNat 64 A.cols), ()))
            fun p_1 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_1.fst, Arg.var xs.fst, ())) fun p_2 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_2.fst, Arg.imm 16, ())) fun p_3 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld, Arg.var p_3.fst, ())) fun p_4 =>
          Expr.load i64 (Arg.var b) fun ld_1 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 B.cols), ()))
            fun p_5 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_5.fst, Arg.var j, ())) fun p_6 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_6.fst, Arg.imm 16, ())) fun p_7 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_1, Arg.var p_7.fst, ())) fun p_8 =>
          Expr.group (sig := [[]]) (fun _Js2 => Blocks.cons (fun _ =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_9 =>
            Expr.jump Js.fst (Arg.var p_9.fst, ())) Blocks.nil) fun Js2 =>
          Expr.load i64 (Arg.var p_4.fst) fun ld_2 =>
          Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ld_2, Arg.imm 1, ()))
            fun p_10 =>
          Expr.jnz (Arg.var p_10.fst)
            (Expr.load i64 (Arg.var p_8.fst) fun ld_3 =>
            Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl) (Arg.var ld_3, Arg.imm 1, ()))
              fun p_11 =>
            Expr.jnz (Arg.var p_11.fst)
              (Expr.group (sig := [[]]) (fun _JsFail => Blocks.cons (fun _ =>
                Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_14 =>
                Expr.store (t := i64) (Arg.var savedTop) (Arg.var p_14.fst)
                  (Expr.ret (Arg.imm 0, ()))) Blocks.nil) fun JsFail =>
              Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                (Arg.var pool, Arg.var prod, Arg.var p_4.fst, Arg.var p_8.fst, ()) fun p_12 =>
              Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                (Arg.var p_12.fst, Arg.imm 0, ())) fun p_13 =>
              Expr.jnz (Arg.var p_13.fst) (Expr.jump JsFail.fst ())
                (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
                  (Arg.var pool, Arg.var acc, Arg.var acc, Arg.var prod, ()) fun p_15 =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                  (Arg.var p_15.fst, Arg.imm 0, ())) fun p_16 =>
                Expr.jnz (Arg.var p_16.fst) (Expr.jump JsFail.fst ())
                  (Expr.jump Js2.fst ())))
              (Expr.jump Js2.fst ()))
            (Expr.jump Js2.fst ()))
          eDone) Blocks.nil) fun Js =>
        Expr.jump Js.fst (Arg.imm 0, ())) m0 := by
  have hkNat : (BitVec.ofNat 64 A.cols).toNat = A.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcNat : (BitVec.ofNat 64 B.cols).toNat = B.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun t => A.cols - t.toNat)
    (inv := fun t mt =>
      ∃ stT : PoolState, stT.Wf ∧ st.Extends stT ∧ t.toNat ≤ A.cols ∧
      (BiPool.At pool stT ⋆
       BigRat.AtRat stT acc (polyRatSum (fun u => A.get i.toNat u * B.get u j.toNat) t.toNat) ⋆
       BigRat.Slot prod ⋆ FmpqMatAt stT a A ⋆ WithDom (FmpqMatAt stT b B) dB ⋆ R) mt)
  · rintro ⟨stT, hwfT, hExtT, htle, hmt⟩
    fbranch htlt htge
    · rw [hkNat] at htlt
      obtain ⟨eA, hAwf, hltA, hmA⟩ := fmpqMatAt_unpack
        (fperm% hmt : (FmpqMatAt stT a A ⋆ _) mt)
      obtain ⟨eB, hBwf, hltB, hDB, hmAB⟩ := fm_fmpqMatAt_withDom_unpack
        (fperm% hmA : (WithDom (FmpqMatAt stT b B) dB ⋆ _) mt)
      have hldEA : loadVal mt i64 a = some eA := loadVal_cell64 (fperm% hmAB)
      have hldEB : loadVal mt i64 b = some eB := loadVal_cell64 (fperm% hmAB)
      have hidxALt : i.toNat * A.cols + t.toNat < A.entries.length := by
        rw [hAwf]
        have h1 : (i.toNat + 1) * A.cols ≤ A.rows * A.cols := Nat.mul_le_mul_right A.cols hi
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hidxBLt : t.toNat * B.cols + j.toNat < B.entries.length := by
        rw [hBwf]
        have h1 : (t.toNat + 1) * B.cols ≤ B.rows * B.cols :=
          Nat.mul_le_mul_right B.cols (by omega)
        rw [Nat.add_mul, Nat.one_mul] at h1; omega
      have hiMulLt : i.toNat * A.cols < 2 ^ 56 := by
        have h1 : i.toNat * A.cols ≤ A.rows * A.cols := Nat.mul_le_mul_right A.cols (by omega)
        omega
      have htMulLt : t.toNat * B.cols < 2 ^ 56 := by
        have h1 : t.toNat * B.cols ≤ B.rows * B.cols := Nat.mul_le_mul_right B.cols (by omega)
        omega
      have hidxABv : (i * BitVec.ofNat 64 A.cols + t).toNat = i.toNat * A.cols + t.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, hkNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hidxBBv : (t * BitVec.ofNat 64 B.cols + j).toNat = t.toNat * B.cols + j.toNat := by
        rw [BitVec.toNat_add, BitVec.toNat_mul, hcNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)]
      have hptrA : eA + (i * BitVec.ofNat 64 A.cols + t) * (16 : BitVec 64) =
          eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat)) := by
        change eA + (i * BitVec.ofNat 64 A.cols + t) * 16#64 = _
        rw [bv64_ptr_add_mul16, hidxABv]
      have hptrB : eB + (t * BitVec.ofNat 64 B.cols + j) * (16 : BitVec 64) =
          eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat)) := by
        change eB + (t * BitVec.ofNat 64 B.cols + j) * 16#64 = _
        rw [bv64_ptr_add_mul16, hidxBBv]
      have hgetA : A.entries[i.toNat * A.cols + t.toNat]'hidxALt = A.get i.toNat t.toNat :=
        (fm_qMat_get_eq_getElem hAwf hi htlt).symm
      have hgetB : B.entries[t.toNat * B.cols + j.toNat]'hidxBLt = B.get t.toNat j.toNat :=
        (fm_qMat_get_eq_getElem hBwf (hAB ▸ htlt) hj).symm
      have hmFocA := bigRatArrayAt_focus (i := i.toNat * A.cols + t.toNat) hidxALt
        (fperm% hmAB : (BigRatArrayAt stT eA A.entries ⋆ _) mt)
      have hmFocAB := bigRatArrayAt_focus (i := t.toNat * B.cols + j.toNat) hidxBLt
        (fperm% hmFocA : (BigRatArrayAt stT eB B.entries ⋆ _) mt)
      obtain ⟨an, ad, hdan, hdad, hmCA⟩ := bigRat_atRat_unpack
        (fperm% hmFocAB :
          (BigRat.AtRat stT (eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat))) _ ⋆ _) mt)
      obtain ⟨bn, bd, hdbn, hdbd, hmCAB⟩ := bigRat_atRat_unpack
        (fperm% hmCA :
          (BigRat.AtRat stT (eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat))) _ ⋆ _) mt)
      have hldAN : loadVal mt i64 (eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat))) =
          some an := loadVal_cell64 (fperm% hmCAB)
      have hldBN : loadVal mt i64 (eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat))) =
          some bn := loadVal_cell64 (fperm% hmCAB)
      have ht1 : (t + 1#64).toNat = t.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      let qAcc := polyRatSum (fun u => A.get i.toNat u * B.get u j.toNat) t.toNat
      let qA := A.entries[i.toNat * A.cols + t.toNat]'hidxALt
      let qB := B.entries[t.toNat * B.cols + j.toNat]'hidxBLt
      fsteps_straight; refine wp_ld hldEA ?_; fsteps_straight; refine wp_ld hldEB ?_
      fsteps_straight; rw [hptrA, hptrB]
      refine wp_join_state0 (α := Unit) (fun _ mN =>
        ∃ stN : PoolState, stN.Wf ∧ st.Extends stN ∧
        (BiPool.At pool stN ⋆ BigRat.AtRat stN acc (qAcc + qA * qB) ⋆
         BigRat.Slot prod ⋆ FmpqMatAt stN a A ⋆ WithDom (FmpqMatAt stN b B) dB ⋆ R) mN)
        (fun _ _ mN hmN => by
          rcases hmN with ⟨stN, hwfN, hExtN, hmN'⟩
          fsteps_straight
          refine hBack (t + 1#64) mN (by omega) ⟨stN, hwfN, hExtN, by omega, ?_⟩
          rw [ht1, polyRatSum, ← hgetA, ← hgetB]; exact hmN')
        (fun J2 hJ2 => ?_)
      fsteps_straight; refine wp_ld hldAN ?_; fsteps_straight; fbranch hanNz han0
      · fsteps_straight; refine wp_ld hldBN ?_; fsteps_straight; fbranch hbnNz hbn0
        · -- Both nonzero: shared OOM join + `br_mul` + `br_add`
          refine wp_join_state0 (α := Unit) (fun _ mF =>
            ∃ stF : PoolState, stF.Wf ∧ st.Extends stF ∧
            (BiPool.At pool stF ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
             FmpqMatAt stF a A ⋆ WithDom (FmpqMatAt stF b B) dB ⋆ R) mF)
            (fun _ _ mF ⟨stF, hwfF, hExtF, hmF⟩ => hFail stF mF hwfF hExtF hmF)
            (fun Jf hJf => ?_)
          obtain ⟨h1, h2, h3, hmMulPre⟩ := bigRatBinPre_disjoint
            (fperm% hmFocAB :
              (BigRat.Slot prod ⋆ BigRat.AtRat stT _ qA ⋆ BigRat.AtRat stT _ qB ⋆ _) mt)
          refine wp_call_spec hBrMul ?_; dsimp only [vals, Arg.val]
          refine ⟨stT, qA, qB, _, hwfT, fperm% hmMulPre, ?_⟩
          dsimp only; intro rc1 st1 m1 hrc1 hwf1 hExtT1
          have hExt01 := PoolState.Extends.trans hExtT hExtT1
          have hReMat : ∀ (stX : PoolState) (mX : Mem 64) (P0 : Mem 64 → Prop),
              stT.Extends stX →
              (BigRat.AtRat stX (eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat))) qA ⋆
               BigRat.AtRat stX (eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat))) qB ⋆
               BigRatArrayAt stT eA (A.entries.take (i.toNat * A.cols + t.toNat)) ⋆
               BigRatArrayAt stT (eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat + 1)))
                 (A.entries.drop (i.toNat * A.cols + t.toNat + 1)) ⋆
               BigRatArrayAt stT eB (B.entries.take (t.toNat * B.cols + j.toNat)) ⋆
               BigRatArrayAt stT (eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat + 1)))
                 (B.entries.drop (t.toNat * B.cols + j.toNat + 1)) ⋆
               cell64 a eA ⋆ cell64 (a + 8#64) (BitVec.ofNat 64 A.rows) ⋆
               cell64 (a + 16#64) (BitVec.ofNat 64 A.cols) ⋆
               cell64 b eB ⋆ cell64 (b + 8#64) (BitVec.ofNat 64 B.rows) ⋆
               cell64 (b + 16#64) (BitVec.ofNat 64 B.cols) ⋆ P0) mX →
              (FmpqMatAt stX a A ⋆ WithDom (FmpqMatAt stX b B) dB ⋆ P0) mX := by
            intro stX mX P0 hExtTX hmX
            have s1 := sep_mono (P' := BigRatArrayAt stX eA _)
              (fun _ h => BigRatArrayAt.mono hExtTX h)
              (fperm% hmX : (BigRatArrayAt stT eA _ ⋆ _) mX)
            have s2 := sep_mono
              (P' := BigRatArrayAt stX (eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat +
                1))) _)
              (fun _ h => BigRatArrayAt.mono hExtTX h)
              (fperm% s1 :
                (BigRatArrayAt stT (eA + BitVec.ofNat 64 (16 * (i.toNat * A.cols + t.toNat + 1))) _
                  ⋆ _) mX)
            have s3 := sep_mono (P' := BigRatArrayAt stX eB _)
              (fun _ h => BigRatArrayAt.mono hExtTX h)
              (fperm% s2 : (BigRatArrayAt stT eB _ ⋆ _) mX)
            have s4 := sep_mono
              (P' := BigRatArrayAt stX (eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat +
                1))) _)
              (fun _ h => BigRatArrayAt.mono hExtTX h)
              (fperm% s3 :
                (BigRatArrayAt stT (eB + BitVec.ofNat 64 (16 * (t.toNat * B.cols + j.toNat + 1))) _
                  ⋆ _) mX)
            have uA := bigRatArrayAt_unfocus (m := mX) (i := i.toNat * A.cols + t.toNat) (q' := qA)
              hidxALt (fperm% s4)
            rw [List.set_getElem_self] at uA
            have uB := bigRatArrayAt_unfocus (m := mX) (i := t.toNat * B.cols + j.toNat) (q' := qB)
              hidxBLt (fperm% uA)
            rw [List.set_getElem_self] at uB
            have pA := fmpqMatAt_pack hAwf hltA (m := mX) (fperm% uB)
            have pB := fm_fmpqMatAt_withDom_pack (D := dB) hBwf hltB hDB (m := mX)
              (fperm% pA)
            fperm pB
          constructor
          · intro hrc1Eq hm1; subst hrc1Eq
            have hm1Post := bigRatBinPost_disjoint h1 h2 h3
              (fperm% hm1 : (BigRatBinPost st1 prod _ _ qA qB (qA * qB) ⋆ _) m1)
            have hm1Mat := hReMat st1 m1
              (BiPool.At pool st1 ⋆ BigRat.AtRat st1 prod (qA * qB) ⋆
               BigRat.AtRat stT acc qAcc ⋆ R) hExtT1 (fperm% hm1Post)
            have hm1Acc := sep_mono (P' := BigRat.AtRat st1 acc qAcc)
              (fun _ h => BigRat.AtRat.mono hExtT1 h)
              (fperm% hm1Mat : (BigRat.AtRat stT acc qAcc ⋆ _) m1)
            obtain ⟨hneAP, hmAddPre⟩ := bigRatBinPre_inplace_l
              (fperm% hm1Acc :
                (BigRat.AtRat st1 acc qAcc ⋆ BigRat.AtRat st1 prod (qA * qB) ⋆ _) m1)
            fbranch h0 hne0
            · exact absurd h0 (by decide)
            refine wp_call_spec hBrAdd ?_; dsimp only [vals, Arg.val]
            refine ⟨st1, qAcc, qA * qB, _, hwf1, fperm% hmAddPre, ?_⟩
            dsimp only; intro rc2 st2 m2 hrc2 hwf2 hExt12
            have hExt02 := PoolState.Extends.trans hExt01 hExt12
            constructor
            · intro hrc2Eq hm2; subst hrc2Eq
              have hm2Post := bigRatBinPost_inplace_l hneAP
                (fperm% hm2 : (BigRatBinPost st2 acc acc prod qAcc (qA * qB) _ ⋆ _) m2)
              have hm2A := sep_mono (P' := FmpqMatAt st2 a A)
                (fun _ h => FmpqMatAt.mono hExt12 h)
                (fperm% hm2Post : (FmpqMatAt st1 a A ⋆ _) m2)
              have hm2B := sep_mono (P' := WithDom (FmpqMatAt st2 b B) dB)
                (fun _ h => fm_fmpqMatAt_withDom_mono hExt12 h)
                (fperm% hm2A : (WithDom (FmpqMatAt st1 b B) dB ⋆ _) m2)
              have hm2Prod := bigRat_atRat_to_slot_sep
                (fperm% hm2B : (BigRat.AtRat st2 prod (qA * qB) ⋆ _) m2)
              fguard; fsteps_straight
              exact hJ2 () m2 ⟨st2, hwf2, hExt02, fperm% hm2Prod⟩
            · intro hrc2Eq hm2; subst hrc2Eq
              have hm2Fail := bigRatBinFail_inplace_l hneAP
                (fperm% hm2 : (BigRatBinFail st2 acc acc prod qAcc (qA * qB) ⋆ _) m2)
              have hm2A := sep_mono (P' := FmpqMatAt st2 a A)
                (fun _ h => FmpqMatAt.mono hExt12 h)
                (fperm% hm2Fail : (FmpqMatAt st1 a A ⋆ _) m2)
              have hm2B := sep_mono (P' := WithDom (FmpqMatAt st2 b B) dB)
                (fun _ h => fm_fmpqMatAt_withDom_mono hExt12 h)
                (fperm% hm2A : (WithDom (FmpqMatAt st1 b B) dB ⋆ _) m2)
              have hm2Prod := bigRat_atRat_to_slot_sep
                (fperm% hm2B : (BigRat.AtRat st2 prod (qA * qB) ⋆ _) m2)
              fguard; fsteps_straight; exact hJf () m2 ⟨st2, hwf2, hExt02, fperm% hm2Prod⟩
          · intro hrc1Eq hm1; subst hrc1Eq
            have hm1Fail := bigRatBinFail_disjoint h1 h2 h3
              (fperm% hm1 : (BigRatBinFail st1 prod _ _ qA qB ⋆ _) m1)
            have hm1Mat := hReMat st1 m1
              (BiPool.At pool st1 ⋆ BigRat.Slot prod ⋆ BigRat.AtRat stT acc qAcc ⋆ R)
              hExtT1 (fperm% hm1Fail)
            have hm1AccSlot := bigRat_atRat_to_slot_sep
              (fperm% hm1Mat : (BigRat.AtRat stT acc qAcc ⋆ _) m1)
            fguard; fsteps_straight; exact hJf () m1 ⟨st1, hwf1, hExt01, fperm% hm1AccSlot⟩
        · have hqB0 : qB = 0 := (bigRat_ofRat_num_eq_zero_iff qB).mp
            ((BigInt.Denotes.eq_one_iff hdbn).mp hbn0)
          fsteps_straight; refine hJ2 () mt ⟨stT, hwfT, hExtT, ?_⟩
          rw [hqB0, Rat.mul_zero, Rat.add_zero]; exact hmt
      · have hqA0 : qA = 0 := (bigRat_ofRat_num_eq_zero_iff qA).mp
          ((BigInt.Denotes.eq_one_iff hdan).mp han0)
        fsteps_straight; refine hJ2 () mt ⟨stT, hwfT, hExtT, ?_⟩
        rw [hqA0, Rat.zero_mul, Rat.add_zero]; exact hmt
    · rw [hkNat] at htge
      have htEq : t.toNat = A.cols := by omega
      rw [htEq] at hmt
      exact hDone stT mt hwfT hExtT hmt
  · fsteps_straight
    refine hJ 0#64 m0 ⟨st0, hwf0, hExt0, Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, polyRatSum]
    exact hm0

private noncomputable abbrev fmpqMatMulBodyExpr (pool arena res a b tmp acc prod : BitVec 64)
    (arTop rA cA cB : Nat) : Expr Val Cont [i64] :=
  Expr.group (sig := [[i64]]) (fun Js => Blocks.cons (fun xs =>
    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
      (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 rA), ())) fun p =>
    Expr.jnz (Arg.var p.fst)
      (Expr.group (sig := [[i64]]) (fun JsJ => Blocks.cons (fun ys =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var ys.fst, Arg.var (BitVec.ofNat 64 cB), ())) fun p_1 =>
        Expr.jnz (Arg.var p_1.fst)
          (Expr.store (t := i64) (Arg.imm 1) (Arg.var acc)
            (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var acc, Arg.imm 8, ())) fun p_2 =>
            Expr.store (t := i64) (Arg.imm 3) (Arg.var p_2.fst)
              (Expr.group (sig := [[i64]]) (fun JsT => Blocks.cons (fun zs =>
                Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
                  (Arg.var zs.fst, Arg.var (BitVec.ofNat 64 cA), ())) fun p_12 =>
                Expr.jnz (Arg.var p_12.fst)
                  (Expr.load i64 (Arg.var a) fun ld_2 =>
                  Expr.let_ (Op.mk (OpCode.mul i64)
                    (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 cA), ())) fun p_13 =>
                  Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var p_13.fst, Arg.var zs.fst, ())) fun p_14 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_14.fst, Arg.imm 16, ())) fun p_15 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_2, Arg.var p_15.fst, ()))
                    fun p_16 =>
                  Expr.load i64 (Arg.var b) fun ld_3 =>
                  Expr.let_ (Op.mk (OpCode.mul i64)
                    (Arg.var zs.fst, Arg.var (BitVec.ofNat 64 cB), ())) fun p_17 =>
                  Expr.let_ (Op.mk (OpCode.add i64)
                    (Arg.var p_17.fst, Arg.var ys.fst, ())) fun p_18 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_18.fst, Arg.imm 16, ())) fun p_19 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_3, Arg.var p_19.fst, ()))
                    fun p_20 =>
                  Expr.group (sig := [[]]) (fun _JsS => Blocks.cons (fun _ =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var zs.fst, Arg.imm 1, ())) fun p_21 =>
                    Expr.jump JsT.fst (Arg.var p_21.fst, ())) Blocks.nil) fun JsS =>
                  Expr.load i64 (Arg.var p_16.fst) fun ld_4 =>
                  Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                    (Arg.var ld_4, Arg.imm 1, ())) fun p_22 =>
                  Expr.jnz (Arg.var p_22.fst)
                    (Expr.load i64 (Arg.var p_20.fst) fun ld_5 =>
                    Expr.let_ (Op.mk (OpCode.cmp CmpOp.ne i64 Ty.bool rfl)
                      (Arg.var ld_5, Arg.imm 1, ())) fun p_23 =>
                    Expr.jnz (Arg.var p_23.fst)
                      (Expr.group (sig := [[]]) (fun _JsFail => Blocks.cons (fun _ =>
                        Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ()))
                          fun p_26 =>
                        Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 arTop)) (Arg.var p_26.fst)
                          (Expr.ret (Arg.imm 0, ()))) Blocks.nil) fun JsFail =>
                      Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_mul"
                        (Arg.var pool, Arg.var prod, Arg.var p_16.fst, Arg.var p_20.fst, ())
                        fun p_24 =>
                      Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                        (Arg.var p_24.fst, Arg.imm 0, ())) fun p_25 =>
                      Expr.jnz (Arg.var p_25.fst) (Expr.jump JsFail.fst ())
                        (Expr.call (as := [i64, i64, i64, i64]) (bs := [i64]) "br_add"
                          (Arg.var pool, Arg.var acc, Arg.var acc, Arg.var prod, ()) fun p_27 =>
                        Expr.let_ (Op.mk (OpCode.cmp CmpOp.eq i64 Ty.bool rfl)
                          (Arg.var p_27.fst, Arg.imm 0, ())) fun p_28 =>
                        Expr.jnz (Arg.var p_28.fst) (Expr.jump JsFail.fst ())
                          (Expr.jump JsS.fst ())))
                      (Expr.jump JsS.fst ()))
                    (Expr.jump JsS.fst ()))
                  (Expr.let_ (Op.mk (OpCode.mul i64)
                    (Arg.var xs.fst, Arg.var (BitVec.ofNat 64 cB), ())) fun p_3 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_3.fst, Arg.var ys.fst, ()))
                    fun p_4 =>
                  Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_5 =>
                  Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p_5.fst, ())) fun p_6 =>
                  Expr.load i64 (Arg.var acc) fun ld =>
                  Expr.store (t := i64) (Arg.var ld) (Arg.var p_6.fst)
                    (Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var p_4.fst, Arg.imm 16, ())) fun p_8 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p_8.fst, ())) fun p_9 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_9.fst, Arg.imm 8, ())) fun p_10 =>
                    Expr.let_ (Op.mk (OpCode.add i64) (Arg.var acc, Arg.imm 8, ())) fun p_7 =>
                    Expr.load i64 (Arg.var p_7.fst) fun ld_1 =>
                    Expr.store (t := i64) (Arg.var ld_1) (Arg.var p_10.fst)
                      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ys.fst, Arg.imm 1, ()))
                        fun p_11 =>
                      Expr.jump JsJ.fst (Arg.var p_11.fst, ()))))) Blocks.nil) fun JsT =>
                Expr.jump JsT.fst (Arg.imm 0, ()))))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var xs.fst, Arg.imm 1, ())) fun p_30 =>
          Expr.jump Js.fst (Arg.var p_30.fst, ()))) Blocks.nil) fun JsJ =>
        Expr.jump JsJ.fst (Arg.imm 0, ()))
      (Expr.group (sig := [[i64]]) (fun JsC => Blocks.cons (fun ws =>
        Expr.let_ (Op.mk (OpCode.cmp CmpOp.ult i64 Ty.bool rfl)
          (Arg.var ws.fst, Arg.var (BitVec.ofNat 64 (rA * cB)), ())) fun p_31 =>
        Expr.jnz (Arg.var p_31.fst)
          (Expr.load i64 (Arg.var res) fun ld_7 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ws.fst, Arg.imm 16, ())) fun p_34 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_7, Arg.var p_34.fst, ())) fun p_35 =>
          Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ws.fst, Arg.imm 16, ())) fun p_32 =>
          Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p_32.fst, ())) fun p_33 =>
          Expr.load i64 (Arg.var p_33.fst) fun ld_6 =>
          Expr.store (t := i64) (Arg.var ld_6) (Arg.var p_35.fst)
            (Expr.load i64 (Arg.var res) fun ld_9 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ws.fst, Arg.imm 16, ())) fun p_39 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ld_9, Arg.var p_39.fst, ())) fun p_40 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_40.fst, Arg.imm 8, ())) fun p_41 =>
            Expr.let_ (Op.mk (OpCode.mul i64) (Arg.var ws.fst, Arg.imm 16, ())) fun p_36 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var tmp, Arg.var p_36.fst, ())) fun p_37 =>
            Expr.let_ (Op.mk (OpCode.add i64) (Arg.var p_37.fst, Arg.imm 8, ())) fun p_38 =>
            Expr.load i64 (Arg.var p_38.fst) fun ld_8 =>
            Expr.store (t := i64) (Arg.var ld_8) (Arg.var p_41.fst)
              (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var ws.fst, Arg.imm 1, ())) fun p_42 =>
              Expr.jump JsC.fst (Arg.var p_42.fst, ()))))
          (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p_43 =>
          Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 arTop)) (Arg.var p_43.fst)
            (Expr.ret (Arg.imm 1, ())))) Blocks.nil) fun JsC =>
        Expr.jump JsC.fst (Arg.imm 0, ()))) Blocks.nil) fun Js =>
    Expr.jump Js.fst (Arg.imm 0, ())

/-- Main body of `fmpq_mat_mul_ptrs_wp` after the 3 scratch buffers `(tmp, acc, prod)` are
allocated: computes `tmp = A * B`, copies `tmp` into `res`, releases the arena, and returns `1`. -/
private theorem fmpq_mat_mul_body_wp {Γ : Env}
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec)
    {ctx pool arena res a b tmp acc prod : BitVec 64}
    {st : PoolState} {ar ar1 ar2 ar3 : ArenaState} {A B : FmpqMat}
    {dRes dB : BitVec 64 → Prop} {R : Mem 64 → Prop} {m3 : Mem 64} {Q : Post [i64]} {X : XPost}
    (hwf : st.Wf) (_harWf : ar.Wf) (hwf3 : ar3.Wf)
    (hAB : A.cols = B.rows) (hrPos : 0 < A.rows) (hcPos : 0 < B.cols)
    (hrLe : A.rows ≤ 0x00FFFFFF) (hcLe : B.cols ≤ 0x00FFFFFF) (hkLt : A.cols < 2 ^ 56)
    (h1 : ar1 = ar.clearRetired.bump (16 * (A.rows * B.cols)))
    (h2 : ar2 = ar1.bump 16) (h3 : ar3 = ar2.bump 16)
    (htmp : tmp = ar.bufPtr + BitVec.ofNat 64 ar.top)
    (hacc : acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (A.rows * B.cols)))
    (hprod : prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (A.rows * B.cols) + 16))
    (hm3 : (BiPool.At pool st ⋆ BigRatSlotsAt tmp (A.rows * B.cols) ⋆
      BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
      WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ FmpqMatAt st a A ⋆
      WithDom (FmpqMatAt st b B) dB ⋆
      cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
      FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R) m3)
    (hQ : ∀ (rc : BitVec 64) (st' : PoolState) (m' : Mem 64),
      (rc = 0#64 ∨ rc = 1#64) → st'.Wf → st.Extends st' →
      (rc = 1#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqMatAt st' res (qMatMul A B)) dRes ⋆
         FmpqMatAt st' a A ⋆ WithDom (FmpqMatAt st' b B) dB ⋆ R) m' → Q (1#64, ()) m') ∧
      (rc = 0#64 →
        (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆
         FmpqMatAt st' a A ⋆ WithDom (FmpqMatAt st' b B) dB ⋆ R) m' → Q (0#64, ()) m')) :
    wp Γ Q X (fmpqMatMulBodyExpr pool arena res a b tmp acc prod ar.top A.rows A.cols B.cols)
      m3 := by
  let P := qMatMul A B
  have hPwf : P.Wf := qMatOfFn_wf A.rows B.cols _
  have hPlen : P.entries.length = A.rows * B.cols := hPwf
  have hrcLt : A.rows * B.cols < 2 ^ 48 := by
    have h1 : A.rows * B.cols ≤ 0x00FFFFFF * 0x00FFFFFF := Nat.mul_le_mul hrLe hcLe
    have h2 : 0x00FFFFFF * 0x00FFFFFF < 2 ^ 48 := by decide
    omega
  have hrNat : (BitVec.ofNat 64 A.rows).toNat = A.rows := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcNat : (BitVec.ofNat 64 B.cols).toNat = B.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcntNat : (BitVec.ofNat 64 (A.rows * B.cols)).toNat = A.rows * B.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fwhile_vars (μ := fun i => A.rows - i.toNat)
    (inv := fun i mi =>
      ∃ stI : PoolState, stI.Wf ∧ st.Extends stI ∧ i.toNat ≤ A.rows ∧
      (BiPool.At pool stI ⋆
       BigRatArrayAt stI tmp (P.entries.take (i.toNat * B.cols)) ⋆
       BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * (i.toNat * B.cols)))
         (A.rows * B.cols - i.toNat * B.cols) ⋆
       BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
       WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ FmpqMatAt stI a A ⋆
       WithDom (FmpqMatAt stI b B) dB ⋆
       cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
       FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R) mi)
  · rintro ⟨stI, hwfI, hExtI, hile, hmi⟩
    fbranch hilt hige
    · rw [hrNat] at hilt
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      have hBackOut := hBack
      fwhile_vars (μ := fun j => B.cols - j.toNat)
        (inv := fun j mj =>
          ∃ stJ : PoolState, stJ.Wf ∧ st.Extends stJ ∧ j.toNat ≤ B.cols ∧
          (BiPool.At pool stJ ⋆
           BigRatArrayAt stJ tmp (P.entries.take (i.toNat * B.cols + j.toNat)) ⋆
           BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * (i.toNat * B.cols + j.toNat)))
             (A.rows * B.cols - (i.toNat * B.cols + j.toNat)) ⋆
           BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
           WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ FmpqMatAt stJ a A ⋆
           WithDom (FmpqMatAt stJ b B) dB ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R) mj)
      · rintro ⟨stJ, hwfJ, hExtJ, hjle, hmj⟩
        fbranch hjlt hjge
        · rw [hcNat] at hjlt
          obtain ⟨hokA1, hokA2, hmj2⟩ := bigRat_slot_store (hn := 1#64) (hd := 3#64)
            (fperm% hmj : (BigRat.Slot acc ⋆ _) mj)
          have hacc0 := bigRat_atRat_pack (st := stJ) (q := (0 : Rat))
            (BigInt.Denotes.zero stJ) (BigInt.Denotes.one stJ) hmj2
          fsteps_straight; refine wp_st_imm hokA1 ?_; fsteps_straight; refine wp_st_imm hokA2 ?_
          fsteps_straight
          let kDone := i.toNat * B.cols + j.toNat
          have hkDoneLt : kDone < A.rows * B.cols := by
            have h1 : (i.toNat + 1) * B.cols ≤ A.rows * B.cols := Nat.mul_le_mul_right B.cols hilt
            rw [Nat.add_mul, Nat.one_mul] at h1; omega
          refine fmpq_mat_mul_dot_wp hBrMul hBrAdd (savedTop := BitVec.ofNat 64 ar.top)
            (st := stJ) hwfJ (PoolState.Extends.refl stJ)
            hAB hilt hjlt hkLt (by omega) ?_ ?_ (fperm% hacc0)
          · intro stF mF hwfF hExtJF hmF
            have hExt0F := PoolState.Extends.trans hExtJ hExtJF
            have htmpS := bigRatArrayAt_to_slotsAt_sep
              (fperm% hmF : (BigRatArrayAt stJ tmp (P.entries.take kDone) ⋆ _) mF)
            have htLen : (P.entries.take kDone).length = kDone :=
              List.length_take_of_le (by rw [hPlen]; omega)
            rw [htLen] at htmpS
            have hmerge : (BigRatSlotsAt tmp kDone ⋆
                BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * kDone)) (A.rows * B.cols - kDone)) =
                BigRatSlotsAt tmp (A.rows * B.cols) := by
              rw [← bigRatSlotsAt_add, show kDone + (A.rows * B.cols - kDone) =
                A.rows * B.cols by omega]
            have hmTmp : ((BigRatSlotsAt tmp kDone ⋆
                BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * kDone)) (A.rows * B.cols - kDone)) ⋆
                (BiPool.At pool stF ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
                 FmpqMatAt stF a A ⋆ WithDom (FmpqMatAt stF b B) dB ⋆
                 WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R)) mF := fperm% htmpS
            rw [hmerge] at hmTmp
            have d1 := bigRatSlotsAt_to_memDom_sep (by omega : 16 * (A.rows * B.cols) ≤ 2 ^ 64)
              (fperm% hmTmp : (BigRatSlotsAt tmp (A.rows * B.cols) ⋆ _) mF)
            have d2 := bigRatSlot_to_memDom_sep (fperm% d1 : (BigRat.Slot acc ⋆ _) mF)
            have d3 := bigRatSlot_to_memDom_sep (fperm% d2 : (BigRat.Slot prod ⋆ _) mF)
            obtain ⟨hokRel, hmRel⟩ := fmpq_mat_mul_release3 (tmp := tmp) (acc := acc) (prod := prod)
              (m := mF) hwf3 h1 h2 h3
              (fun _ => htmp) (fun _ => hacc) (fun _ => hprod)
              (fperm% d3 :
                (FlintArenaAt arena ar3 ⋆ MemDom (inRange tmp (16 * (A.rows * B.cols))) ⋆
                 MemDom (inRange acc 16) ⋆ MemDom (inRange prod 16) ⋆ MemDom ar.retired ⋆ _) mF)
            have hctxRel := fm_ctxPtrs_pack
              (m := storeMem mF i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
              (fperm% hmRel)
            exact wp_ret_store_off hokRel
              ((hQ 0#64 stF _ (Or.inl rfl) hwfF hExt0F).2 rfl (fperm% hctxRel))
          · intro stD md hwfD hExtJD hmd'
            have hExt0D := PoolState.Extends.trans hExtJ hExtJD
            let qSum := polyRatSum (fun u => A.get i.toNat u * B.get u j.toNat) A.cols
            obtain ⟨an, ad, hdan, hdad, hmAcc⟩ := bigRat_atRat_unpack
              (fperm% hmd' : (BigRat.AtRat stD acc qSum ⋆ _) md)
            have hldAN : loadVal md i64 acc = some an := loadVal_cell64 (fperm% hmAcc)
            have hrem : A.rows * B.cols - kDone = 1 + (A.rows * B.cols - (kDone + 1)) := by omega
            have hsp : BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * kDone)) (A.rows * B.cols - kDone)
              =
                (BigRat.Slot (tmp + BitVec.ofNat 64 (16 * kDone)) ⋆
                 BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * (kDone + 1)))
                   (A.rows * B.cols - (kDone + 1))) := by
              rw [hrem, bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
              congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
            rw [hsp] at hmAcc
            have hmS0 : (BigRat.Slot (tmp + BitVec.ofNat 64 (16 * kDone)) ⋆
                (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆
                 BiPool.At pool stD ⋆ BigRat.Slot prod ⋆ FmpqMatAt stD a A ⋆
                 WithDom (FmpqMatAt stD b B) dB ⋆
                 BigRatArrayAt stJ tmp (P.entries.take kDone) ⋆
                 BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * (kDone + 1)))
                   (A.rows * B.cols - (kDone + 1)) ⋆
                 WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ cell64 ctx pool ⋆
                 cell64 (ctx + 8#64) arena ⋆
                 FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R)) md := fperm% hmAcc
            rcases sep_iff.mp hmS0 with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
            have hx0 : (cell64 (tmp + BitVec.ofNat 64 (16 * kDone)) w0 ⋆
                (cell64 (tmp + BitVec.ofNat 64 (16 * kDone) + 8#64) w1 ⋆
                  (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆
                   BiPool.At pool stD ⋆ BigRat.Slot prod ⋆ FmpqMatAt stD a A ⋆
                   WithDom (FmpqMatAt stD b B) dB ⋆
                   BigRatArrayAt stJ tmp (P.entries.take kDone) ⋆
                   BigRatSlotsAt (tmp + BitVec.ofNat 64 (16 * (kDone + 1)))
                     (A.rows * B.cols - (kDone + 1)) ⋆
                   WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ cell64 ctx pool ⋆
                   cell64 (ctx + 8#64) arena ⋆
                   FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R))) md := by
              have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) md :=
                sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
              fperm hy
            obtain ⟨hok1, hm1⟩ := store_cell64 an hx0
            have hldAD1 : loadVal (storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an)
                i64 (acc + 8#64) = some ad := loadVal_cell64 (fperm% hm1)
            obtain ⟨hok2, hm2⟩ := store_cell64 ad
              (m := storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an)
              (fperm% hm1 :
                (cell64 (tmp + BitVec.ofNat 64 (16 * kDone) + 8#64) w1 ⋆ _)
                  (storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an))
            have hbrTmp := bigRat_atRat_pack (st := stD)
              (out := tmp + BitVec.ofNat 64 (16 * kDone)) (q := qSum)
              (m := storeMem (storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an) i64
                (tmp + BitVec.ofNat 64 (16 * kDone) + 8#64) ad) hdan hdad
              (fperm% hm2)
            have haccSlot : (BigRat.Slot acc ⋆ _)
                (storeMem (storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an) i64
                  (tmp + BitVec.ofNat 64 (16 * kDone) + 8#64) ad) := bigRat_atRat_to_slot_sep
                (bigRat_atRat_pack (st := stD) (q := qSum)
                  (m := storeMem (storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an) i64
                    (tmp + BitVec.ofNat 64 (16 * kDone) + 8#64) ad) hdan hdad
                  (fperm% hbrTmp : (cell64 acc an ⋆ cell64 (acc + 8#64) ad ⋆ _) _))
            have htmpMono : (BigRatArrayAt stD tmp (P.entries.take kDone) ⋆ _)
                (storeMem (storeMem md i64 (tmp + BitVec.ofNat 64 (16 * kDone)) an) i64
                  (tmp + BitVec.ofNat 64 (16 * kDone) + 8#64) ad) :=
              sep_mono (P' := BigRatArrayAt stD tmp _) (fun _ h => BigRatArrayAt.mono hExtJD h)
                (fperm% haccSlot)
            have hidxBv : (i * BitVec.ofNat 64 B.cols + j).toNat = kDone := by
              rw [BitVec.toNat_add, BitVec.toNat_mul, hcNat, Nat.mod_eq_of_lt (by omega),
                Nat.mod_eq_of_lt (by omega)]
            have hptrT : tmp + (i * BitVec.ofNat 64 B.cols + j) * (16 : BitVec 64) =
                tmp + BitVec.ofNat 64 (16 * kDone) := by
              change tmp + (i * BitVec.ofNat 64 B.cols + j) * 16#64 = _
              rw [bv64_ptr_add_mul16, hidxBv]
            have hj1 : (j + 1#64).toNat = j.toNat + 1 := by
              rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                Nat.mod_eq_of_lt (by omega)]
            fsteps_straight; refine wp_ld hldAN ?_; fsteps_straight; rw [hptrT]
            refine wp_st hok1 ?_; fsteps_straight; refine wp_ld hldAD1 ?_; fsteps_straight
            rw [hptrT]; refine wp_st hok2 ?_; fsteps_straight
            refine hBack (j + 1#64) _ (by omega) ⟨stD, hwfD, hExt0D, by omega, ?_⟩
            have hget : P.entries[kDone]'(by rw [hPlen]; exact hkDoneLt) = qSum :=
              fm_qMatOfFn_entries_getElem A.rows B.cols _ hilt hjlt _
            have htake : P.entries.take (i.toNat * B.cols + (j.toNat + 1)) =
                P.entries.take kDone ++ [qSum] := by
              rw [show i.toNat * B.cols + (j.toNat + 1) = kDone + 1 by omega,
                List.take_succ_eq_append_getElem (by rw [hPlen]; exact hkDoneLt), hget]
            have htLen : (P.entries.take kDone).length = kDone :=
              List.length_take_of_le (by rw [hPlen]; omega)
            rw [hj1, htake, bigRatArrayAt_append, htLen]; simp only [BigRatArrayAt, sep_emp]
            rw [show i.toNat * B.cols + (j.toNat + 1) = kDone + 1 by omega]
            fperm htmpMono
        · rw [hcNat] at hjge
          have hjEq : j.toNat = B.cols := by omega
          have hmul : i.toNat * B.cols + j.toNat = (i.toNat + 1) * B.cols := by
            rw [hjEq, Nat.add_mul, Nat.one_mul]
          rw [hmul] at hmj; fsteps_straight
          exact hBackOut (i + 1#64) mj
            (by omega) ⟨stJ, hwfJ, hExtJ, by omega, by rw [hi1]; exact hmj⟩
      · fsteps_straight
        refine hJ 0#64 mi ⟨stI, hwfI, hExtI, Nat.zero_le _, ?_⟩
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.add_zero]
        exact hmi
    · rw [hrNat] at hige
      have hiEq : i.toNat = A.rows := by omega
      rw [hiEq, Nat.sub_self, List.take_of_length_le (by rw [hPlen]; exact Nat.le_refl _)] at hmi
      simp only [BigRatSlotsAt] at hmi
      obtain ⟨eRes, hltRes, hDRes, hmRes⟩ := fm_fmpqMatSlot_withDom_unpack
        (fperm% hmi : (WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ _) mi)
      fwhile_vars (μ := fun w => A.rows * B.cols - w.toNat)
        (inv := fun w mw =>
          w.toNat ≤ A.rows * B.cols ∧
          (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.rows) ⋆
           cell64 (res + 16#64) (BitVec.ofNat 64 B.cols) ⋆
           BigRatArrayAt stI eRes (P.entries.take w.toNat) ⋆
           BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * w.toNat)) (A.rows * B.cols - w.toNat) ⋆
           BigRatArrayAt stI tmp P.entries ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
           BiPool.At pool stI ⋆ FmpqMatAt stI a A ⋆ WithDom (FmpqMatAt stI b B) dB ⋆
           cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
           FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R) mw)
      · rintro ⟨hwle, hmw⟩
        fbranch hwlt hwge
        · rw [hcntNat] at hwlt
          have hwLen : w.toNat < P.entries.length := by rw [hPlen]; exact hwlt
          have hFoc := bigRatArrayAt_focus (i := w.toNat) hwLen
            (fperm% hmw : (BigRatArrayAt stI tmp P.entries ⋆ _) mw)
          obtain ⟨tn, td, hdtn, hdtd, hmCT⟩ := bigRat_atRat_unpack hFoc
          have hldTN : loadVal mw i64 (tmp + w * 16#64) = some tn := by
            rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCT)
          have hldER : loadVal mw i64 res = some eRes := loadVal_cell64 (fperm% hmCT)
          have hrem : A.rows * B.cols - w.toNat = 1 + (A.rows * B.cols - (w.toNat + 1)) := by omega
          have hsp : BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * w.toNat)) (A.rows * B.cols -
            w.toNat) =
              (BigRat.Slot (eRes + BitVec.ofNat 64 (16 * w.toNat)) ⋆
               BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * (w.toNat + 1)))
                 (A.rows * B.cols - (w.toNat + 1))) := by
            rw [hrem, bigRatSlotsAt_add]; simp only [BigRatSlotsAt, sep_emp, Nat.mul_one]
            congr 2; rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2
          rw [hsp] at hmw
          have hmSlot0 : (BigRat.Slot (eRes + BitVec.ofNat 64 (16 * w.toNat)) ⋆
              (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.rows) ⋆
               cell64 (res + 16#64) (BitVec.ofNat 64 B.cols) ⋆
               BigRatArrayAt stI eRes (P.entries.take w.toNat) ⋆
               BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * (w.toNat + 1)))
                 (A.rows * B.cols - (w.toNat + 1)) ⋆
               BigRatArrayAt stI tmp P.entries ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
               BiPool.At pool stI ⋆ FmpqMatAt stI a A ⋆ WithDom (FmpqMatAt stI b B) dB ⋆
               cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
               FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R)) mw := fperm% hmw
          rcases sep_iff.mp hmSlot0 with ⟨ma, mb, hu, hdisj, ⟨w0, w1, hma⟩, hmb⟩
          have hx0 : (cell64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) w0 ⋆
              (cell64 (eRes + BitVec.ofNat 64 (16 * w.toNat) + 8#64) w1 ⋆
                (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.rows) ⋆
                 cell64 (res + 16#64) (BitVec.ofNat 64 B.cols) ⋆
                 BigRatArrayAt stI eRes (P.entries.take w.toNat) ⋆
                 BigRatSlotsAt (eRes + BitVec.ofNat 64 (16 * (w.toNat + 1)))
                   (A.rows * B.cols - (w.toNat + 1)) ⋆
                 BigRatArrayAt stI tmp P.entries ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
                 BiPool.At pool stI ⋆ FmpqMatAt stI a A ⋆ WithDom (FmpqMatAt stI b B) dB ⋆
                 cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                 FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R))) mw := by
            have hy : ((cell64 _ w0 ⋆ cell64 _ w1) ⋆ _) mw :=
              sep_iff.mpr ⟨ma, mb, hu, hdisj, hma, hmb⟩
            fperm hy
          obtain ⟨hok1, hmw1⟩ := store_cell64 tn hx0
          have hFoc1 := bigRatArrayAt_focus (i := w.toNat) hwLen
            (fperm% hmw1 :
              (BigRatArrayAt stI tmp P.entries ⋆ _)
                (storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn))
          obtain ⟨tn1, td1, hdtn1, hdtd1, hmCT1⟩ := bigRat_atRat_unpack hFoc1
          have hldTD1 : loadVal (storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn)
              i64 (tmp + w * 16#64 + 8#64) = some td1 := by
            rw [bv64_ptr_add_mul16]; exact loadVal_cell64 (fperm% hmCT1)
          have hldER1 : loadVal (storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn)
              i64 res = some eRes := loadVal_cell64 (fperm% hmCT1)
          obtain ⟨hok2, hmw2⟩ := store_cell64 td1
            (m := storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn)
            (fperm% hmw1 :
              (cell64 (eRes + BitVec.ofNat 64 (16 * w.toNat) + 8#64) w1 ⋆ _)
                (storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn))
          have hbr := bigRat_atRat_pack (st := stI) (q := P.entries[w.toNat]'hwLen)
            (m := storeMem (storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn) i64
              (eRes + BitVec.ofNat 64 (16 * w.toNat) + 8#64) td1) hdtn hdtd1
            (fperm% hmw2)
          have hw1 : (w + 1#64).toNat = w.toNat + 1 := by
            rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
              Nat.mod_eq_of_lt (by omega)]
          have hptrR : eRes + w * (16 : BitVec 64) = eRes + BitVec.ofNat 64 (16 * w.toNat) :=
            bv64_ptr_add_mul16 eRes w
          have hldTN' : loadVal mw i64 (tmp + w * (16 : BitVec 64)) = some tn := hldTN
          have hldTD1' : loadVal (storeMem mw i64 (eRes + BitVec.ofNat 64 (16 * w.toNat)) tn)
              i64 (tmp + w * (16 : BitVec 64) + 8#64) = some td1 := hldTD1
          fsteps_straight; refine wp_ld hldER ?_; fsteps_straight; refine wp_ld hldTN' ?_
          fsteps_straight; rw [hptrR]; refine wp_st hok1 ?_; fsteps_straight
          refine wp_ld hldER1 ?_; fsteps_straight; refine wp_ld hldTD1' ?_; fsteps_straight
          rw [hptrR]; refine wp_st hok2 ?_; fsteps_straight
          refine hBack (w + 1#64) _ (by omega) ⟨by omega, ?_⟩
          have htake : P.entries.take (w.toNat + 1) =
            P.entries.take w.toNat ++ [P.entries[w.toNat]'hwLen] :=
            List.take_succ_eq_append_getElem hwLen
          have htLen : (P.entries.take w.toNat).length = w.toNat :=
            List.length_take_of_le (by omega)
          rw [hw1, htake, bigRatArrayAt_append, htLen]; simp only [BigRatArrayAt, sep_emp]
          fperm hbr
        · rw [hcntNat] at hwge
          have hwEq : w.toNat = A.rows * B.cols := by omega
          rw [hwEq, Nat.sub_self, List.take_of_length_le
            (by rw [hPlen]; exact Nat.le_refl _)] at hmw
          simp only [BigRatSlotsAt] at hmw
          have hresAt := fm_fmpqMatAt_withDom_pack (M := P) (D := dRes) hPwf hltRes hDRes
            (by change (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.rows) ⋆
                  cell64 (res + 16#64) (BitVec.ofNat 64 B.cols) ⋆ BigRatArrayAt stI eRes P.entries ⋆
                  (BigRatArrayAt stI tmp P.entries ⋆ BigRat.Slot acc ⋆ BigRat.Slot prod ⋆
                   BiPool.At pool stI ⋆ FmpqMatAt stI a A ⋆ WithDom (FmpqMatAt stI b B) dB ⋆
                   cell64 ctx pool ⋆ cell64 (ctx + 8#64) arena ⋆
                   FlintArenaAt arena ar3 ⋆ MemDom ar.retired ⋆ R)) mw
                fperm hmw)
          have d1 := bigRatArrayAt_to_memDom_sep (by rw [hPlen]; omega)
            (fperm% hresAt : (BigRatArrayAt stI tmp P.entries ⋆ _) mw)
          rw [hPlen] at d1
          have d2 := bigRatSlot_to_memDom_sep (fperm% d1 : (BigRat.Slot acc ⋆ _) mw)
          have d3 := bigRatSlot_to_memDom_sep (fperm% d2 : (BigRat.Slot prod ⋆ _) mw)
          obtain ⟨hokRel, hmRel⟩ := fmpq_mat_mul_release3 (m := mw) hwf3 h1 h2 h3
            (fun _ => htmp) (fun _ => hacc) (fun _ => hprod)
            (fperm% d3 :
              (FlintArenaAt arena ar3 ⋆ MemDom (inRange tmp (16 * (A.rows * B.cols))) ⋆
               MemDom (inRange acc 16) ⋆ MemDom (inRange prod 16) ⋆ MemDom ar.retired ⋆ _) mw)
          have hctxRel := fm_ctxPtrs_pack (m :=
            storeMem mw i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
            (fperm% hmRel)
          exact wp_ret_store_off hokRel
            ((hQ 1#64 stI _ (Or.inr rfl) hwfI hExtI).1 rfl (fperm% hctxRel))
      · fsteps_straight
        refine hJ 0#64 mi ⟨Nat.zero_le _, ?_⟩
        simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.take_zero, BigRatArrayAt, Nat.mul_zero,
          BitVec.add_zero, Nat.sub_zero]
        fperm hmRes
  · fsteps_straight
    refine hJ 0#64 m3 ⟨st, hwf, PoolState.Extends.refl st, Nat.zero_le _, ?_⟩
    simp only [BitVec.toNat_ofNat, Nat.zero_mod, Nat.zero_mul, List.take_zero, BigRatArrayAt,
      Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
    fperm hm3

private theorem fmpq_mat_core_alloc_step {arena p req : BitVec 64} {ar0 : ArenaState}
    {dWant : Nat} {P : Mem 64 → Prop} {m : Mem 64} (hwf0 : ar0.Wf)
    (hal : (((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8 = dWant)
    (hRes : (p = 0#64 ∧ (FlintArenaAt arena ar0 ⋆ P) m) ∨
      (p = ar0.bufPtr + BitVec.ofNat 64 ar0.top ∧ p ≠ 0#64 ∧
       (((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8 ≤ ar0.cap - ar0.top ∧
       (ar0.bump ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8)).Wf ∧
       ar0.Extends (ar0.bump ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8)) ∧
       (FlintArenaAt arena (ar0.bump ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8)) ⋆
         region p ((((if req.toNat = 0 then 8 else req.toNat) + 7) / 8) * 8) ⋆ P) m)) :
    ∃ (ar1 : ArenaState) (d : Nat), ar1.Wf ∧ ar1 = ar0.bump d ∧
      (p = 0#64 → d = 0) ∧
      (p ≠ 0#64 → d = dWant ∧ p = ar0.bufPtr + BitVec.ofNat 64 ar0.top) ∧
      (FlintArenaAt arena ar1 ⋆ region p d ⋆ P) m := by
  rcases hRes with ⟨h0, hm'⟩ | ⟨hEq, hNe, _, hwf1, _, hm'⟩
  · refine ⟨ar0, 0, hwf0, by simp [ArenaState.bump], fun _ => rfl, fun h => absurd h0 h, ?_⟩
    rw [region_zero]; fperm hm'
  · rw [hal] at hwf1 hm'
    exact ⟨ar0.bump dWant, dWant, hwf1, rfl, fun h => absurd h hNe, fun _ => ⟨rfl, hEq⟩, hm'⟩

theorem fmpq_mat_mul_ptrs_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec) :
    ∀ xs m Q X, fmpqMatMulPtrsSpec xs m Q X → Func.wp Γ fmpq_mat_mul.body xs m Q X := by
  rintro ⟨ctx, res, a, b, ⟨⟩⟩ m Q X ⟨pool, arena, st, ar, A, B, dRes, dB, R, hwf, harWf, hAB, hm,
    hQ⟩
  obtain ⟨eRes, hltRes, hDRes, hm1⟩ := fm_fmpqMatSlot_withDom_unpack
    (fperm% hm : (WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ _) m)
  obtain ⟨eA, hAwf, hltA, hm2⟩ := fmpqMatAt_unpack
    (fperm% hm1 : (FmpqMatAt st a A ⋆ _) m)
  obtain ⟨eB, hBwf, hltB, _, hm3⟩ := fm_fmpqMatAt_withDom_unpack
    (fperm% hm2 : (WithDom (FmpqMatAt st b B) dB ⋆ _) m)
  have hctxFlat := fm_ctxPtrs_unpack
    (fperm% hm3 : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hldAR : loadVal m i64 (a + 8#64) = some (BitVec.ofNat 64 A.rows) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldAC : loadVal m i64 (a + 16#64) = some (BitVec.ofNat 64 A.cols) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldBR : loadVal m i64 (b + 8#64) = some (BitVec.ofNat 64 B.rows) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldBC : loadVal m i64 (b + 16#64) = some (BitVec.ofNat 64 B.cols) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldRR : loadVal m i64 (res + 8#64) = some (BitVec.ofNat 64 A.rows) :=
    loadVal_cell64 (fperm% hctxFlat)
  have hldRC : loadVal m i64 (res + 16#64) = some (BitVec.ofNat 64 B.cols) :=
    loadVal_cell64 (fperm% hctxFlat)
  dsimp only [Func.wp, fmpq_mat_mul, fmpq_mat_mul_body]
  fsteps_straight; refine wp_ld hldAR ?_; fsteps_straight; refine wp_ld hldAC ?_
  fsteps_straight; refine wp_ld hldBC ?_; fsteps_straight; refine wp_ld hldBR ?_; fsteps_straight
  fbranch hneK heqK
  · exact absurd (by rw [hAB]) hneK
  fsteps_straight; refine wp_ld hldRR ?_; fsteps_straight; fbranch hneR heqR
  · exact absurd rfl hneR
  fsteps_straight; refine wp_ld hldRC ?_; fsteps_straight; fbranch hneC heqC
  · exact absurd rfl hneC
  have hEmptyOk : ∀ hmul0 : A.rows * B.cols = 0, Q (1#64, ()) m := by
    intro hmul0
    have hPwf : (qMatMul A B).Wf := qMatOfFn_wf A.rows B.cols _
    have hPlen : (qMatMul A B).entries.length = A.rows * B.cols := hPwf
    have hnil : (qMatMul A B).entries = [] := List.eq_nil_of_length_eq_zero (by rw [hPlen, hmul0])
    have hresAt := fm_fmpqMatAt_withDom_pack (M := qMatMul A B) (D := dRes) hPwf hltRes hDRes
      (by change (cell64 res eRes ⋆ cell64 (res + 8#64) (BitVec.ofNat 64 A.rows) ⋆
            cell64 (res + 16#64) (BitVec.ofNat 64 B.cols) ⋆
            BigRatArrayAt st eRes (qMatMul A B).entries ⋆ _) m
          rw [hmul0] at hm1; rw [hnil]
          simpa [BigRatArrayAt, BigRatSlotsAt] using hm1)
    exact (hQ 1#64 st m (Or.inr rfl) hwf (PoolState.Extends.refl st)).1 rfl
      (fperm% hresAt)
  fsteps_straight; fbranch hr0 hrNz
  · fsteps_straight; have hmul0 : A.rows * B.cols = 0 := by
      apply Classical.byContradiction; intro hne
      have hrPos : 0 < A.rows := by
        cases h : A.rows with | zero => rw [h] at hne; simp at hne | succ _ => omega
      have hcPos : 0 < B.cols := by
        cases h : B.cols with | zero => rw [h] at hne; simp at hne | succ _ => omega
      have ⟨hrLt, _⟩ := fm_mul_pos_bounds hrPos hcPos hltRes
      have h0 := bv64_eq_zero_toNat hr0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
    exact hEmptyOk hmul0
  fsteps_straight; fbranch hc0 hcNz
  · fsteps_straight; have hmul0 : A.rows * B.cols = 0 := by
      apply Classical.byContradiction; intro hne
      have hrPos : 0 < A.rows := by
        cases h : A.rows with | zero => rw [h] at hne; simp at hne | succ _ => omega
      have hcPos : 0 < B.cols := by
        cases h : B.cols with | zero => rw [h] at hne; simp at hne | succ _ => omega
      have ⟨_, hcLt⟩ := fm_mul_pos_bounds hrPos hcPos hltRes
      have h0 := bv64_eq_zero_toNat hc0
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0; omega
    exact hEmptyOk hmul0
  have hrPos : 0 < A.rows :=
    Classical.byContradiction fun h => hrNz (by rw [show A.rows = 0 by omega]; rfl)
  have hcPos : 0 < B.cols :=
    Classical.byContradiction fun h => hcNz (by rw [show B.cols = 0 by omega]; rfl)
  have ⟨hrLt, hcLt⟩ := fm_mul_pos_bounds hrPos hcPos hltRes
  have hkLt : A.cols < 2 ^ 56 := by
    have : A.cols ≤ A.rows * A.cols := Nat.le_mul_of_pos_left A.cols hrPos
    omega
  have hrNat : (BitVec.ofNat 64 A.rows).toNat = A.rows := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hcNat : (BitVec.ofNat 64 B.cols).toNat = B.cols := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  fsteps_straight; fbranch hrBig hrSmall
  · fsteps_straight; exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  fsteps_straight; fbranch hcBig hcSmall
  · fsteps_straight; exact (hQ 0#64 st m (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl hm
  have hrLe : A.rows ≤ 0x00FFFFFF := by rw [hrNat] at hrSmall; exact hrSmall
  have hcLe : B.cols ≤ 0x00FFFFFF := by rw [hcNat] at hcSmall; exact hcSmall
  have hrcPos : 0 < A.rows * B.cols := Nat.mul_pos hrPos hcPos
  have hrcLt : A.rows * B.cols < 2 ^ 48 := by
    have h1 : A.rows * B.cols ≤ 0x00FFFFFF * 0x00FFFFFF := Nat.mul_le_mul hrLe hcLe
    have h2 : 0x00FFFFFF * 0x00FFFFFF < 2 ^ 48 := by decide
    omega
  have hldPool : loadVal m i64 ctx = some pool := loadVal_cell64 (fperm% hctxFlat)
  have hldArena : loadVal m i64 (ctx + 8#64) = some arena := loadVal_cell64 (fperm% hctxFlat)
  have hldTop : loadVal m i64 (arena + 8#64) = some (BitVec.ofNat 64 ar.top) :=
    loadVal_cell64 (by unfold FlintArenaAt at hctxFlat; fperm hctxFlat)
  fsteps_straight; refine wp_ld hldArena ?_; fsteps_straight; refine wp_ld hldPool ?_
  fsteps_straight; refine wp_ld hldTop ?_; fsteps_straight
  have hcntEq : BitVec.ofNat 64 A.rows * BitVec.ofNat 64 B.cols =
      BitVec.ofNat 64 (A.rows * B.cols) := (BitVec.ofNat_mul ..).symm
  rw [hcntEq]
  have hbytes1 : (BitVec.ofNat 64 (A.rows * B.cols) * (16 : BitVec 64)).toNat =
      16 * (A.rows * B.cols) := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, show (16 : BitVec 64).toNat = 16 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  have hal1 : (((if (BitVec.ofNat 64 (A.rows * B.cols) * (16 : BitVec 64)).toNat = 0 then 8
      else (BitVec.ofNat 64 (A.rows * B.cols) * (16 : BitVec 64)).toNat) + 7) / 8) * 8 =
      16 * (A.rows * B.cols) := by rw [hbytes1]; split <;> omega
  have hal16 : (((if (16 : BitVec 64).toNat = 0 then 8 else (16 : BitVec 64).toNat) + 7) / 8) * 8 =
      16 := by decide
  have hmCtx := fm_ctxPtrs_unpack
    (fperm% hm : (FlintPolyCtxPtrs ctx pool arena st ar ⋆ _) m)
  have hmFrame := arena_enter_frame
    (fperm% hmCtx : (FlintArenaAt arena ar ⋆ _) m)
  -- Call 1-3: alloc `tmp`, `acc`, `prod`
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar.clearRetired, _, ArenaState.Wf.clearRetired harWf, fperm% hmFrame, ?_⟩
  dsimp only; intro tmp m1 hRes1
  obtain ⟨ar1, d1, hwf1, har1Eq, hd1Z, hd1Nz, hmS1⟩ :=
    fmpq_mat_core_alloc_step (ArenaState.Wf.clearRetired harWf) hal1 hRes1
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar1, _, hwf1, fperm% hmS1, ?_⟩
  dsimp only; intro acc m2 hRes2
  obtain ⟨ar2, d2, hwf2, har2Eq, hd2Z, hd2Nz, hmS2⟩ := fmpq_mat_core_alloc_step hwf1 hal16 hRes2
  refine wp_call_spec hAlloc ?_; dsimp only [vals, Arg.val]
  refine ⟨ar2, _, hwf2, fperm% hmS2, ?_⟩
  dsimp only; intro prod m3 hRes3
  obtain ⟨ar3, d3, hwf3, har3Eq, hd3Z, hd3Nz, hmS3⟩ := fmpq_mat_core_alloc_step hwf2 hal16 hRes3
  have hOom3 : wp Γ Q X
      (Expr.let_ (Op.mk (OpCode.add i64) (Arg.var arena, Arg.imm 8, ())) fun p =>
       Expr.store (t := i64) (Arg.var (BitVec.ofNat 64 ar.top)) (Arg.var p.fst)
         (Expr.ret (Arg.imm 0, ()))) m3 := by
    have htop3 : ar.top + d1 + d2 + d3 < 2 ^ 58 := by
      have := hwf3.1; have := hwf3.2.1; rw [har3Eq, har2Eq, har1Eq] at *
      simp [ArenaState.bump, ArenaState.clearRetired] at *; omega
    rw [region_eq_memDom (by omega : d1 ≤ 2 ^ 64), region_eq_memDom (by omega : d2 ≤ 2 ^ 64),
      region_eq_memDom (by omega : d3 ≤ 2 ^ 64)] at hmS3
    obtain ⟨hokRel, hmRel⟩ := fmpq_mat_mul_release3 (tmp := tmp) (acc := acc) (prod := prod)
      (m := m3) hwf3 har1Eq har2Eq har3Eq
      (fun h => if h0 : tmp = 0#64 then absurd (hd1Z h0) (by omega) else (hd1Nz h0).2)
      (fun h => if h0 : acc = 0#64 then absurd (hd2Z h0) (by omega) else by
        rw [(hd2Nz h0).2, har1Eq]; rfl)
      (fun h => if h0 : prod = 0#64 then absurd (hd3Z h0) (by omega) else by
        rw [(hd3Nz h0).2, har2Eq, har1Eq];
        simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc])
      (fperm% hmS3 :
        (FlintArenaAt arena ar3 ⋆ MemDom (inRange tmp d1) ⋆ MemDom (inRange acc d2) ⋆
         MemDom (inRange prod d3) ⋆ MemDom ar.retired ⋆ _) m3)
    have hctxRel := fm_ctxPtrs_pack (m := storeMem m3 i64 (arena + 8#64) (BitVec.ofNat 64 ar.top))
      (fperm% hmRel)
    exact wp_ret_store_off hokRel
      ((hQ 0#64 st _ (Or.inl rfl) hwf (PoolState.Extends.refl st)).2 rfl (fperm% hctxRel))
  refine wp_join_group (ts := []) (fun _ m' => m' = m3)
    (fun _ _ m' hm' => by subst hm'; dsimp only [Blocks.get_here]; exact hOom3)
    (fun Joom hJoom => ?_)
  fbranch htNull htNn; · exact hJoom () m3 rfl
  fbranch haNull haNn; · exact hJoom () m3 rfl
  fbranch hpNull hpNn; · exact hJoom () m3 rfl
  obtain ⟨hd1Eq, htmpEq⟩ := hd1Nz htNn
  obtain ⟨hd2Eq, haccEq0⟩ := hd2Nz haNn
  obtain ⟨hd3Eq, hprodEq0⟩ := hd3Nz hpNn
  subst hd1Eq; subst hd2Eq; subst hd3Eq
  have haccEq : acc = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (A.rows * B.cols)) := by
    rw [haccEq0, har1Eq]; rfl
  have hprodEq : prod = ar.bufPtr + BitVec.ofNat 64 (ar.top + 16 * (A.rows * B.cols) + 16) := by
    rw [hprodEq0, har2Eq, har1Eq]; simp [ArenaState.bump, ArenaState.clearRetired, Nat.add_assoc]
  have hmTmpS := region_to_bigRatSlotsAt_sep (n := A.rows * B.cols) (by omega)
    (fperm% hmS3 : (region tmp (16 * (A.rows * B.cols)) ⋆ _) m3)
  have hmAccS := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hmTmpS : (region acc 16 ⋆ _) m3)
  have hmProdS := region_to_bigRatSlotsAt_sep (n := 1) (by decide)
    (fperm% hmAccS : (region prod 16 ⋆ _) m3)
  simp only [BigRatSlotsAt] at hmAccS hmProdS
  exact fmpq_mat_mul_body_wp hBrMul hBrAdd hwf harWf hwf3 hAB hrPos hcPos hrLe hcLe hkLt
    har1Eq har2Eq har3Eq htmpEq haccEq hprodEq (fperm% hmProdS) hQ

theorem fmpq_mat_mul_full_wp (Γ : Env)
    (hAlloc : Γ.Has "fmpq_mat_arena_alloc" fmpqMatArenaAllocSpec)
    (hBrMul : Γ.Has "br_mul" brMulOomAliasSpec)
    (hBrAdd : Γ.Has "br_add" brAddOomAliasSpec) :
    ∀ xs m Q X, fmpqMatMulFullSpec xs m Q X → Func.wp Γ fmpq_mat_mul.body xs m Q X := by
  refine Spec.impl_or (fun xs m Q X h => ?_) (fmpq_mat_mul_ptrs_wp Γ hAlloc hBrMul hBrAdd)
  rcases xs with ⟨ctx, res, a, b, ⟨⟩⟩
  rcases h with ⟨st, ar, A, B, R, hwf, harWf, hAB, hm, hQ⟩
  obtain ⟨pool, arena, hmP⟩ := fm_ctxAt_to_ptrs
    (fperm% hm : (FlintPolyCtxAt ctx st ar ⋆ _) m)
  obtain ⟨dRes, hmD1⟩ := fm_withDom_intro_sep
    (fperm% hmP : (FmpqMatSlot res A.rows B.cols ⋆ _) m)
  obtain ⟨dB, hmD2⟩ := fm_withDom_intro_sep
    (fperm% hmD1 : (FmpqMatAt st b B ⋆ _) m)
  refine fmpq_mat_mul_ptrs_wp Γ hAlloc hBrMul hBrAdd _ m Q X
    ⟨pool, arena, st, ar, A, B, dRes, dB, R, hwf, harWf, hAB, fperm% hmD2,
      fun rc st' m' hrc hwf' hExt' => ?_⟩
  exact ⟨fun h1 hm' => (hQ rc st' ar m' hrc hwf' hExt' harWf (ArenaState.Extends.refl ar)).1 h1
      (by have h0 := fm_withDom_drop_sep
            (fperm% hm' : (WithDom (FmpqMatAt st' res (qMatMul A B)) dRes ⋆ _) m')
          have h1' := fm_withDom_drop_sep
            (fperm% h0 : (WithDom (FmpqMatAt st' b B) dB ⋆ _) m')
          have h := fm_ctxPtrs_to_at (fperm% h1' :
            (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ (FmpqMatAt st' res (qMatMul A B) ⋆
              FmpqMatAt st' a A ⋆ FmpqMatAt st' b B ⋆ R)) m')
          fperm h),
    fun h0 hm' => (hQ rc st' ar m' hrc hwf' hExt' harWf (ArenaState.Extends.refl ar)).2 h0
      (by have h1' := fm_withDom_drop_sep
            (fperm% hm' : (WithDom (FmpqMatSlot res A.rows B.cols) dRes ⋆ _) m')
          have h2' := fm_withDom_drop_sep
            (fperm% h1' : (WithDom (FmpqMatAt st' b B) dB ⋆ _) m')
          have h := fm_ctxPtrs_to_at (fperm% h2' :
            (FlintPolyCtxPtrs ctx pool arena st' ar ⋆ (FmpqMatSlot res A.rows B.cols ⋆
              FmpqMatAt st' a A ⋆ FmpqMatAt st' b B ⋆ R)) m')
          fperm h)⟩

end

end LeanQbe.T.Examples.Flint.Proofs
