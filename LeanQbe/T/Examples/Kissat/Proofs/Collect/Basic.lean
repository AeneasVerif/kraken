/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Shared Pure Helper Lemmas for `Proofs.Collect` (`Proofs.Collect.Basic`)

Pure BitVec, `MoveRangeChain`, `RefInChain`, `markReasonsEff`, and `array (t := i32)` split
lemmas shared by the per-function WP proofs in `Proofs/Collect/*.lean` (`0` `Src.*` imports,
`0` `Proof.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open LeanQbe.T
open LeanQbe.T.FC
open Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec.Collect

/-! ## 1. BitVec & `array (t := i32)` Split Helpers -/

public theorem array_i32_split_at (a : BitVec 64) (xs : List (BitVec 32)) (k : Nat)
    (hk : k ≤ xs.length) :
    array (t := i32) a xs =
      (array (t := i32) a (xs.take k) ⋆
        array (t := i32) (a + BitVec.ofNat 64 (4 * k)) (xs.drop k)) := by
  have h := (array_isArray i32 4 rfl).append a (xs.take k) (xs.drop k)
  rwa [List.take_append_drop, List.length_take_of_le hk] at h

public theorem bv64_add3_zext_toNat (sz : BitVec 32) :
    ((3 : BitVec 64) + sz.setWidth 64).toNat = 3 + sz.toNat := by
  have hlt := sz.isLt
  have h3 : (3 : BitVec 64).toNat = 3 := rfl
  rw [BitVec.toNat_add, BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans hlt (by decide)), h3, Nat.mod_eq_of_lt (by omega)]

public theorem bv8_sgt_zero_iff (b : BitVec 8)
    (hb : b = 0#8 ∨ b = 1#8 ∨ b = 255#8) :
    BitVec.slt (BitVec.signExtend 32 (BitVec.setWidth 8 0#32)) (BitVec.signExtend 32 b) ↔
      b = 1#8 := by
  rcases hb with rfl | rfl | rfl <;> decide

public theorem lit_ushiftRight_one (lit : BitVec 32) :
    (lit >>> 1#32).toNat = lit.toNat / 2 := by
  change (lit >>> 1).toNat = lit.toNat / 2
  rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.pow_one]

public theorem lit_div2_lt {lit : BitVec 32} {cv : Nat}
    (hlt : (lit >>> 1#32).toNat < cv) : lit.toNat < 2 * cv := by
  rw [lit_ushiftRight_one] at hlt
  omega

public theorem bv32_clear_0020_props {w : BitVec 32} (hclean : (w &&& 0x00880000#32) = 0#32) :
    ((w &&& ~~~0x00200000#32) &&& 0x00880000#32) = 0#32 ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00400000#32) = (w &&& 0x00400000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00200000#32) = 0#32 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (w &&& ~~~0x00200000#32) &&& 0x00880000#32 =
        (w &&& 0x00880000#32) &&& ~~~0x00200000#32 := by
      rw [BitVec.and_assoc, BitVec.and_comm (~~~0x00200000#32) 0x00880000#32, ← BitVec.and_assoc]
    rw [h1, hclean]; decide
  · have h1 : (w &&& ~~~0x00200000#32) &&& 0x00400000#32 =
        w &&& (~~~0x00200000#32 &&& 0x00400000#32) := BitVec.and_assoc _ _ _
    have h2 : (~~~0x00200000#32 &&& 0x00400000#32) = 0x00400000#32 := by decide
    rw [h1, h2]
  · have h1 : (w &&& ~~~0x00200000#32) &&& 0x00200000#32 =
        w &&& (~~~0x00200000#32 &&& 0x00200000#32) := BitVec.and_assoc _ _ _
    have h2 : (~~~0x00200000#32 &&& 0x00200000#32) = 0#32 := by decide
    rw [h1, h2, BitVec.and_zero]

/-! ## 2. `markReasonsLoop` Fold Lemmas -/

public theorem markReasonOne_length (set_flag : Bool) (cv alen : Nat)
    (lvl rsns ar : List (BitVec 32)) (trl_i : BitVec 32) :
    (markReasonOne set_flag cv alen lvl rsns ar trl_i).length = ar.length := by
  unfold markReasonOne
  dsimp only
  split
  · split
    · simp only [List.length_set]
    · rfl
  · rfl

public theorem markReasonsLoop_length (set_flag : Bool) (cv alen : Nat)
    (trl lvl rsns : List (BitVec 32)) (n i : Nat) (ar : List (BitVec 32)) :
    (markReasonsLoop set_flag cv alen trl lvl rsns n i ar).length = ar.length := by
  induction n generalizing i ar with
  | zero => rfl
  | succ n ih =>
    simp only [markReasonsLoop, ih, markReasonOne_length]

public theorem markReasonsLoop_snoc (set_flag : Bool) (cv alen : Nat)
    (trl lvl rsns : List (BitVec 32)) (n i : Nat) (ar : List (BitVec 32)) :
    markReasonsLoop set_flag cv alen trl lvl rsns (n + 1) i ar =
      markReasonOne set_flag cv alen lvl rsns
        (markReasonsLoop set_flag cv alen trl lvl rsns n i ar)
        (trl[i + n]?.getD 0#32) := by
  induction n generalizing i ar with
  | zero =>
    simp only [markReasonsLoop, Nat.add_zero]
  | succ n ih =>
    calc
      markReasonsLoop set_flag cv alen trl lvl rsns (n + 2) i ar
          = markReasonsLoop set_flag cv alen trl lvl rsns (n + 1) (i + 1)
              (markReasonOne set_flag cv alen lvl rsns ar (trl[i]?.getD 0#32)) := rfl
      _ = markReasonOne set_flag cv alen lvl rsns
            (markReasonsLoop set_flag cv alen trl lvl rsns n (i + 1)
              (markReasonOne set_flag cv alen lvl rsns ar (trl[i]?.getD 0#32)))
            (trl[i + 1 + n]?.getD 0#32) := ih (i + 1) _
      _ = markReasonOne set_flag cv alen lvl rsns
            (markReasonsLoop set_flag cv alen trl lvl rsns (n + 1) i ar)
            (trl[i + (n + 1)]?.getD 0#32) := by
          rw [show i + 1 + n = i + (n + 1) by omega]
          rfl

/-! ## 3. `MoveRangeChain` & `RefInChain` Lemmas -/

public theorem moveRangeChain_le {ar : List (BitVec 32)} {lo hi rw : Nat}
    (h : MoveRangeChain ar lo hi rw) : lo ≤ hi ∧ rw ≤ hi - lo := by
  induction h with
  | empty => exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | @step p hi rw _ _ _ _ _ ih => split <;> omega

public theorem moveRangeChain_congr {ar1 ar2 : List (BitVec 32)} {lo hi rw : Nat}
    (h : MoveRangeChain ar1 lo hi rw) (heq : ∀ i, lo ≤ i → i < hi → ar2[i]? = ar1[i]?) :
    MoveRangeChain ar2 lo hi rw := by
  induction h with
  | empty => exact .empty
  | @step p hi rw h3 hfl hsz hfit _ ih =>
    have h0 : ar2[p]? = ar1[p]? := heq p (Nat.le_refl _) (by omega)
    have h2 : ar2[p + 2]? = ar1[p + 2]? := heq (p + 2) (by omega) (by omega)
    have hstp := MoveRangeChain.step h3 (by rw [h0]; exact hfl) (by rw [h2]; exact hsz)
      (by rw [h2]; exact hfit) (by rw [h2]; exact ih fun i hi1 hi2 => heq i (by omega) hi2)
    simpa [h0, h2] using hstp

public theorem refInChain_bounds {ar : List (BitVec 32)} {lo hi r : Nat}
    (h : RefInChain ar lo hi r) : lo ≤ r ∧ r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ hi := by
  induction h with
  | head _ _ _ hfit => exact ⟨Nat.le_refl _, hfit⟩
  | tail _ _ _ _ _ ih => exact ⟨by omega, ih.2⟩

public theorem refInChain_congr {ar1 ar2 : List (BitVec 32)} {lo hi r : Nat}
    (h : RefInChain ar1 lo hi r) (heq : ∀ i, lo ≤ i → i < hi → ar2[i]? = ar1[i]?) :
    RefInChain ar2 lo hi r := by
  induction h with
  | @head p hi h3 hfl hsz hfit =>
    have h0 : ar2[p]? = ar1[p]? := heq p (Nat.le_refl _) (by omega)
    have h2 : ar2[p + 2]? = ar1[p + 2]? := heq (p + 2) (by omega) (by omega)
    exact .head h3 (by rw [h0]; exact hfl) (by rw [h2]; exact hsz) (by rw [h2]; exact hfit)
  | @tail p hi r h3 hfl hsz hfit _ ih =>
    have h0 : ar2[p]? = ar1[p]? := heq p (Nat.le_refl _) (by omega)
    have h2 : ar2[p + 2]? = ar1[p + 2]? := heq (p + 2) (by omega) (by omega)
    refine .tail h3 (by rw [h0]; exact hfl) (by rw [h2]; exact hsz) (by rw [h2]; exact hfit) ?_
    have ih' := ih fun i hi1 hi2 => heq i (by omega) hi2
    simpa [h2] using ih'

public theorem moveRangeChain_append {ar : List (BitVec 32)} {a b c rw1 rw2 : Nat}
    (h1 : MoveRangeChain ar a b rw1) (h2 : MoveRangeChain ar b c rw2) :
    MoveRangeChain ar a c (rw1 + rw2) := by
  induction h1 with
  | empty => simpa using h2
  | @step p hi rw _ hfl hsz _ _ ih =>
    have hb := (moveRangeChain_le h2).1
    rw [Nat.add_assoc]
    exact MoveRangeChain.step (by omega) hfl hsz (by omega) (ih h2)

public theorem moveRangeChain_snoc {ar : List (BitVec 32)} {a p p' rw : Nat}
    (h : MoveRangeChain ar a p rw) (h3 : p + 3 ≤ p')
    (hfl : (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hsz : 3 ≤ (ar[p + 2]?.getD 0#32).toNat)
    (hp_eq : p + 3 + (ar[p + 2]?.getD 0#32).toNat = p') :
    MoveRangeChain ar a p'
      (rw + if (ar[p]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
        3 + (ar[p + 2]?.getD 0#32).toNat else 0) :=
  moveRangeChain_append h
    (.step h3 hfl hsz (Nat.le_of_eq hp_eq) (by rw [hp_eq]; exact .empty))

public theorem moveRangeChain_snoc_rw {ar : List (BitVec 32)} {a p p' rw rw' : Nat}
    (hmv : MoveRangeChain ar a p rw) (h3 : p + 3 ≤ p')
    (hc : (ar[p]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hsz : 3 ≤ (ar[p + 2]?.getD 0#32).toNat)
    (hp' : p + 3 + (ar[p + 2]?.getD 0#32).toNat = p')
    (hrw' : rw + (if (ar[p]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
      3 + (ar[p + 2]?.getD 0#32).toNat else 0) = rw') :
    MoveRangeChain ar a p' rw' := by
  subst hrw'
  exact moveRangeChain_snoc hmv h3 hc hsz hp'

public theorem moveRangeChain_empty_rw {ar : List (BitVec 32)} {p rw : Nat}
    (hmv : MoveRangeChain ar p p rw) : rw = 0 := by
  cases hmv with
  | empty => rfl
  | step hp1 => omega

public theorem moveRangeChain_uncons {ar : List (BitVec 32)} {lo hi rw : Nat}
    (hmv : MoveRangeChain ar lo hi rw) (hlt : lo < hi) :
    ∃ rw', (ar[lo]?.getD 0#32 &&& 0x00880000#32) = 0#32 ∧
      3 ≤ (ar[lo + 2]?.getD 0#32).toNat ∧
      lo + 3 + (ar[lo + 2]?.getD 0#32).toNat ≤ hi ∧
      (if (ar[lo]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
        3 + (ar[lo + 2]?.getD 0#32).toNat else 0) + rw' = rw ∧
      MoveRangeChain ar (lo + 3 + (ar[lo + 2]?.getD 0#32).toNat) hi rw' := by
  cases hmv with
  | empty => exact absurd hlt (Nat.lt_irrefl _)
  | step _ hc hsz hfit hrest => exact ⟨_, hc, hsz, hfit, rfl, hrest⟩

public theorem moveRangeChain_head_of_lt {ar : List (BitVec 32)} {lo hi rw : Nat}
    (hmv : MoveRangeChain ar lo hi rw) (hlt : lo < hi) : RefInChain ar lo hi lo := by
  cases hmv with
  | empty => exact absurd hlt (Nat.lt_irrefl _)
  | step hp1 hp2 hp3 hp4 => exact RefInChain.head hp1 hp2 hp3 hp4

public theorem refInChain_split {ar : List (BitVec 32)} {a b c rw1 r : Nat}
    (h1 : MoveRangeChain ar a b rw1) (hr : RefInChain ar a c r) :
    RefInChain ar a b r ∨ RefInChain ar b c r := by
  induction h1 with
  | empty => exact Or.inr hr
  | @step p b rw h3 hfl hsz hfit _ ih =>
    cases hr with
    | head => exact Or.inl (.head h3 hfl hsz hfit)
    | tail _ _ _ _ hr_tl =>
      rcases ih hr_tl with hr1 | hr2
      · exact Or.inl (.tail h3 hfl hsz hfit hr1)
      · exact Or.inr hr2

public theorem refInChain_append_left {ar : List (BitVec 32)} {a b c r : Nat}
    (hb : b ≤ c) (hr : RefInChain ar a b r) : RefInChain ar a c r := by
  induction hr with
  | head h3 hfl hsz hfit => exact .head (by omega) hfl hsz (by omega)
  | tail h3 hfl hsz hfit _ ih => exact .tail (by omega) hfl hsz (by omega) (ih hb)

public theorem refInChain_append_right {ar : List (BitVec 32)} {a b c rw1 r : Nat}
    (h1 : MoveRangeChain ar a b rw1) (hr : RefInChain ar b c r) :
    RefInChain ar a c r := by
  induction h1 with
  | empty => exact hr
  | @step p b rw h3 hfl hsz hfit _ ih =>
    have _ : b ≤ c := Nat.le_trans (refInChain_bounds hr).1
      (by have := (refInChain_bounds hr).2; omega)
    exact .tail (by omega) hfl hsz (by omega) (ih hr)

public theorem refInChain_of_moveRangeChain {ar : List (BitVec 32)} {lo hi rw r : Nat}
    (hmv : MoveRangeChain ar lo hi rw) (hr : RefInChain ar lo hi r) :
    r < hi ∧ (ar[r]?.getD 0#32 &&& 0x00880000#32) = 0#32 ∧
    3 ≤ (ar[r + 2]?.getD 0#32).toNat ∧
    r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ hi := by
  induction hmv generalizing r with
  | empty => exfalso; have := refInChain_bounds hr; omega
  | @step p hi rw _ hfl hsz hfit _ ih =>
    cases hr with
    | head => exact ⟨by omega, hfl, hsz, hfit⟩
    | tail _ _ _ _ htl => exact ih htl

private theorem moveRangeChain_full_all_red_aux {ar : List (BitVec 32)} {lo hi rw r : Nat}
    (hmv : MoveRangeChain ar lo hi rw) (hrw : rw = hi - lo) (hr : RefInChain ar lo hi r) :
    (ar[r]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 := by
  induction hmv generalizing r with
  | empty => exfalso; have := refInChain_bounds hr; omega
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    have hle := moveRangeChain_le htl
    have hred_eq : (ar[p]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 ∧
        rw = hi - (p + 3 + (ar[p + 2]?.getD 0#32).toNat) := by
      split at hrw
      next hc => exact ⟨hc, by omega⟩
      next => exfalso; omega
    cases hr with
    | head => exact hred_eq.1
    | tail _ _ _ _ htlr => exact ih hred_eq.2 htlr

public theorem moveRangeChain_full_all_red {ar : List (BitVec 32)} {lo hi r : Nat}
    (hmv : MoveRangeChain ar lo hi (hi - lo)) (hr : RefInChain ar lo hi r) :
    (ar[r]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 :=
  moveRangeChain_full_all_red_aux hmv rfl hr

public theorem refInChain_single {ar : List (BitVec 32)} {p hi r : Nat}
    (hsz : hi = p + 3 + (ar[p + 2]?.getD 0#32).toNat)
    (hrc : RefInChain ar p hi r) : r = p := by
  cases hrc with
  | head => rfl
  | tail _ _ _ _ hrest =>
    have hb := refInChain_bounds hrest
    omega

public theorem refInChain_next_of_range {ar : List (BitVec 32)} {p hi rw r : Nat}
    (hmv : MoveRangeChain ar p hi rw) (hrc : RefInChain ar p hi r)
    (hlt : r + 3 + (ar[r + 2]?.getD 0#32).toNat < hi) :
    RefInChain ar p hi (r + 3 + (ar[r + 2]?.getD 0#32).toNat) := by
  induction hmv with
  | empty => exact absurd (refInChain_bounds hrc) (by omega)
  | @step p hi rw h3 hfl hsz hfit htl ih =>
    cases hrc with
    | head =>
      cases htl with
      | empty => omega
      | step h3' hfl' hsz' hfit' _ => exact .tail h3 hfl hsz hfit (.head h3' hfl' hsz' hfit')
    | tail _ _ _ _ hrc' => exact .tail h3 hfl hsz hfit (ih hrc' hlt)

public theorem refInChain_disjoint {ar : List (BitVec 32)} {p hi r1 r2 : Nat}
    (h1 : RefInChain ar p hi r1) (h2 : RefInChain ar p hi r2) (hlt : r1 < r2) :
    r1 + 3 + (ar[r1 + 2]?.getD 0#32).toNat ≤ r2 := by
  induction h1 with
  | head _ _ _ _ =>
    cases h2 with
    | head => omega
    | tail _ _ _ _ h2' => exact (refInChain_bounds h2').1
  | tail _ _ _ _ h1' ih =>
    cases h2 with
    | head => have := refInChain_bounds h1'; omega
    | tail _ _ _ _ h2' => exact ih h2' hlt

public theorem refInChain_in_prefix_or_curr {ar : List (BitVec 32)}
    {fr r dst rw1 r0 : Nat}
    (hmv_pre : MoveRangeChain ar fr r rw1)
    (hnext : ar[r]?.getD 0#32 &&& 0x00880000#32 = 0#32)
    (hsz3 : 3 ≤ (ar[r + 2]?.getD 0#32).toNat)
    (_hr_dst : r + 3 + (ar[r + 2]?.getD 0#32).toNat ≤ dst)
    (hrc : RefInChain ar fr dst r0)
    (hr0_lt : r0 < r + 3 + (ar[r + 2]?.getD 0#32).toNat) :
    RefInChain ar fr r r0 ∨ r0 = r := by
  have hmv_pre' : MoveRangeChain ar fr (r + 3 + (ar[r + 2]?.getD 0#32).toNat)
      (rw1 + if (ar[r]?.getD 0#32 &&& 0x00400000#32) ≠ 0#32 then
        3 + (ar[r + 2]?.getD 0#32).toNat else 0) :=
    moveRangeChain_snoc hmv_pre (by omega) hnext hsz3 rfl
  rcases refInChain_split hmv_pre' hrc with hin | hout
  · rcases refInChain_split hmv_pre hin with hin_r | hsingle
    · exact Or.inl hin_r
    · exact Or.inr (refInChain_single rfl hsingle)
  · have hb := refInChain_bounds hout
    omega

/-! ## 4. Literal-Scan & Move-Redundant Step Helpers -/

public theorem noHitBefore_none_live {arPre : List (BitVec 32)} {vals : List (BitVec 8)}
    {rsns : List (BitVec 32)} {cv fr dst r sz : Nat}
    (hsz : (arPre[r + 2]?.getD 0#32).toNat = sz)
    (hno : ∀ k < sz, (arPre[r + 3 + k]?.getD 0#32).toNat / 2 < cv →
      vals[(arPre[r + 3 + k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 →
      (rsns[(arPre[r + 3 + k]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ r) :
    ∀ v < cv, MoveLiveRsn arPre vals rsns fr dst v →
      (rsns[v]?.getD 0xFFFFFFFF#32).toNat ≠ r := by
  intro v hv hml hrs
  obtain ⟨j, hj, hlit, hval⟩ := hml.2.2.2.2
  rw [hrs] at hj hlit hval
  rw [hsz] at hj
  have hne := hno j hj (by rw [hlit]; exact hv) hval
  rw [hlit, hrs] at hne
  exact hne rfl

public theorem litScan_hit_moveLiveRsn {arPre : List (BitVec 32)} {vals : List (BitVec 8)}
    {rsns : List (BitVec 32)} {fr r dst rwPre j : Nat}
    {hdr sz lit v32 : BitVec 32}
    (hmv_pre : MoveRangeChain arPre fr r rwPre)
    (hhdr : arPre[r]? = some hdr)
    (hsz : arPre[r + 2]? = some sz)
    (hclean : (hdr &&& 0x00880000#32) = 0#32)
    (hfl_ne : (hdr &&& 0x00200000#32) ≠ 0#32)
    (hsz3 : 3 ≤ sz.toNat)
    (hfit : r + 3 + sz.toNat ≤ dst)
    (hfr_r : fr ≤ r)
    (hr_dst : r < dst)
    (hj_lt : j < sz.toNat)
    (hlit_ar : arPre[r + 3 + j]? = some lit)
    (hv_nat : v32.toNat = lit.toNat / 2)
    (hb_1 : vals[lit.toNat]? = some 1#8)
    (hrs_r : (rsns[v32.toNat]?.getD 0xFFFFFFFF#32).toNat = r) :
    MoveLiveRsn arPre vals rsns fr dst v32.toNat := by
  have hclean_r : (arPre[r]?.getD 0#32 &&& 0x00880000#32) = 0#32 := by
    rw [hhdr, Option.getD_some]; exact hclean
  have hsz_r : 3 ≤ (arPre[r + 2]?.getD 0#32).toNat := by
    rw [hsz, Option.getD_some]; exact hsz3
  have hfit_r : r + 3 + (arPre[r + 2]?.getD 0#32).toNat ≤ dst := by
    rw [hsz, Option.getD_some]; exact hfit
  have hrc : RefInChain arPre fr dst r :=
    refInChain_append_left hfit_r
      (refInChain_append_right hmv_pre (RefInChain.head (by omega) hclean_r hsz_r (Nat.le_refl _)))
  refine ⟨by rw [hrs_r]; exact hfr_r, by rw [hrs_r]; exact hr_dst,
    by rw [hrs_r]; exact hrc, by rw [hrs_r, hhdr, Option.getD_some]; exact hfl_ne,
    j, by rw [hrs_r, hsz, Option.getD_some]; exact hj_lt,
    by rw [hrs_r, hlit_ar, Option.getD_some]; exact hv_nat.symm,
    by rw [hrs_r, hlit_ar, Option.getD_some, hb_1, Option.getD_some]⟩

public abbrev LitNotHitRsn (arPre rsns : List (BitVec 32)) (vals : List (BitVec 8))
    (cv rIdx idx : Nat) : Prop :=
  (arPre[idx]?.getD 0#32).toNat / 2 < cv →
    vals[(arPre[idx]?.getD 0#32).toNat]?.getD 0#8 = 1#8 →
    (rsns[(arPre[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat ≠ rIdx

public theorem litNotHit_of_ge {arPre rsns : List (BitVec 32)} {vals : List (BitVec 8)}
    {cv rIdx idx : Nat} {lit v32 : BitVec 32}
    (hlit : arPre[idx]? = some lit) (hv_nat : v32.toNat = lit.toNat / 2)
    (hv_ge : ¬ v32.toNat < cv) : LitNotHitRsn arPre rsns vals cv rIdx idx := by
  intro hlt _
  rw [hlit, Option.getD_some, ← hv_nat] at hlt
  exact False.elim (hv_ge hlt)

public theorem litNotHit_of_val_ne {arPre rsns : List (BitVec 32)} {vals : List (BitVec 8)}
    {cv rIdx idx : Nat} {lit : BitVec 32} {bval : BitVec 8}
    (hlit : arPre[idx]? = some lit) (hbval : vals[lit.toNat]? = some bval)
    (htri : bval = 0#8 ∨ bval = 1#8 ∨ bval = 255#8)
    (hnot_pos : ¬ BitVec.slt (BitVec.signExtend 32 (BitVec.setWidth 8 0#32))
      (BitVec.signExtend 32 bval)) : LitNotHitRsn arPre rsns vals cv rIdx idx := by
  intro _ hval1
  rw [hlit, Option.getD_some, hbval, Option.getD_some] at hval1
  exact False.elim (hnot_pos ((bv8_sgt_zero_iff bval htri).mpr hval1))

public theorem litNotHit_of_rsn_ne {arPre rsns : List (BitVec 32)} {vals : List (BitVec 8)}
    {cv idx : Nat} {r : BitVec 64} {lit v32 r0 : BitVec 32}
    (hlit : arPre[idx]? = some lit) (hv_nat : v32.toNat = lit.toNat / 2)
    (hr0 : rsns[v32.toNat]? = some r0) (hne : r0.setWidth 64 ≠ r) :
    LitNotHitRsn arPre rsns vals cv r.toNat idx := by
  intro _ _ hrs_eq
  rw [hlit, Option.getD_some, ← hv_nat, hr0, Option.getD_some] at hrs_eq
  exact hne (by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans r0.isLt (by decide))]
    exact hrs_eq)

public theorem end_buf_red_copy_step {arPre bufCurr bufC : List (BitVec 32)}
    {bufLen blen r j bj : Nat} {v : BitVec 32}
    (hbuf_len : bufC.length = bufLen) (hbj_eq : bj = blen + j) (hbj_lt : bj < bufC.length)
    (hv_eq : arPre[r + j]? = some v)
    (hpre : ∀ k < blen, bufC[k]? = bufCurr[k]?)
    (hcp : ∀ k < j, bufC[blen + k]? = arPre[r + k]?) :
    (bufC.set bj v).length = bufLen ∧
    (∀ k < blen, (bufC.set bj v)[k]? = bufCurr[k]?) ∧
    (∀ k < j + 1, (bufC.set bj v)[blen + k]? = arPre[r + k]?) := by
  refine ⟨by simp [hbuf_len], fun k hk => by rw [List.getElem?_set_ne (by omega)]; exact hpre k hk,
    fun k hk => ?_⟩
  subst hbj_eq
  by_cases hkj : k = j
  · subst hkj; rw [List.getElem?_set_self hbj_lt, hv_eq]
  · rw [List.getElem?_set_ne (by omega)]
    exact hcp k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)

public theorem end_buf_irred_copy_step {arCurr arPre arC : List (BitVec 32)}
    {dstLen mid r sz3 j mj : Nat} {v : BitVec 32}
    (har_len : arC.length = dstLen) (hmj_eq : mj = mid + j) (hmj_lt : mj < arC.length)
    (hrs_lt : mj < r + sz3) (hv_eq : arPre[r + j]? = some v)
    (hpre : ∀ i < mid, arC[i]? = arCurr[i]?)
    (hsuf : ∀ i, r + sz3 ≤ i → i < dstLen → arC[i]? = arCurr[i]?)
    (hmr : ∀ i, mid + j ≤ i → i < r + sz3 → i < dstLen → arC[i]? = arPre[i]?)
    (hcp : ∀ k < j, arC[mid + k]? = arPre[r + k]?) :
    (arC.set mj v).length = dstLen ∧
    (∀ i < mid, (arC.set mj v)[i]? = arCurr[i]?) ∧
    (∀ i, r + sz3 ≤ i → i < dstLen → (arC.set mj v)[i]? = arCurr[i]?) ∧
    (∀ i, mid + (j + 1) ≤ i → i < r + sz3 → i < dstLen → (arC.set mj v)[i]? = arPre[i]?) ∧
    (∀ k < j + 1, (arC.set mj v)[mid + k]? = arPre[r + k]?) := by
  subst hmj_eq
  refine ⟨by simp [har_len],
    fun i hi => by rw [List.getElem?_set_ne (by omega)]; exact hpre i hi,
    fun i hi1 hi2 => by rw [List.getElem?_set_ne (by omega)]; exact hsuf i hi1 hi2,
    fun i hi1 hi2 hi3 => by rw [List.getElem?_set_ne (by omega)]; exact hmr i (by omega) hi2 hi3,
    fun k hk => ?_⟩
  by_cases hkj : k = j
  · subst hkj; rw [List.getElem?_set_self hmj_lt, hv_eq]
  · rw [List.getElem?_set_ne (by omega)]
    exact hcp k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkj)

end LeanQbe.T.Examples.Kissat.Proofs.Collect
