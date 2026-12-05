/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
import LeanQbe.T.Logic.FrameCalc

/-!
# Shared Pure Helpers for `Proofs.Backtrack` (`Proofs.Backtrack.Basic`)

Pure `BitVec`, list/prefix, `btKeptList` unwind/composition, and `BacktrackTrailInv` preservation
lemmas shared across `Proofs/Backtrack/*.lean` (`set_option framecalc.check true`, `0` `Src.*`
imports, `0` `Proof.*` imports, `0` `FullMem`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Backtrack

open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Backtrack

/-! ## 1. Pure `BitVec` & `Nat` Arithmetic Helpers -/

public theorem bv32_lshr1_toNat (lit : BitVec 32) : (lit >>> 1#32).toNat = lit.toNat / 2 := by
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv32_zext64_lshr1_toNat (lit : BitVec 32) :
    ((lit >>> 1#32).setWidth 64).toNat = lit.toNat / 2 := by grind

public theorem bv64_zext32_toNat (x : BitVec 32) : (x.setWidth 64).toNat = x.toNat := by grind

public theorem bv32_trunc64_eq_ofNat (x : BitVec 64) :
    x.setWidth 32 = BitVec.ofNat 32 x.toNat := by grind

public theorem bv32_trunc64_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by grind

public theorem bv32_xor1_toNat (lit : BitVec 32) : (lit ^^^ 1#32).toNat = lit.toNat ^^^ 1 := by
  simp

public theorem nat_xor1_div2 (l : Nat) : (l ^^^ 1) / 2 = l / 2 := by
  apply Nat.eq_of_testBit_eq; intro k; grind

public theorem nat_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have h := nat_xor1_div2 l; omega

public theorem nat_ne_xor1 (l : Nat) : l ≠ l ^^^ 1 := by
  intro h; have := congrArg (·.testBit 0) h; grind

public theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by grind

public theorem bv64_sub1_toNat {x : BitVec 64} (hx : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by grind

public theorem bv64_shl1_toNat {k : BitVec 64} (hk : 2 * k.toNat < 2 ^ 64) :
    (k <<< 1#64).toNat = 2 * k.toNat := by grind

public theorem bv64_ult_iff_lt (a b : BitVec 64) : a.ult b = true ↔ a.toNat < b.toNat := by
  simp [BitVec.ult]

public theorem bv64_ule_iff_le (a b : BitVec 64) : a.ule b = true ↔ a.toNat ≤ b.toNat := by
  simp [BitVec.ule]

public theorem bv64_ult_false_le {a b : BitVec 64} (h : a.ult b = false) :
    b.toNat ≤ a.toNat := by
  simp [BitVec.ult] at h; exact h

public theorem bv64_ule_false_lt {a b : BitVec 64} (h : a.ule b = false) :
    b.toNat < a.toNat := by
  simp [BitVec.ule] at h; exact h

/-! ## 2. Pure `List` & Loop-Prefix Helpers -/

public theorem list_getD_eq_getElem {α : Type _} [Inhabited α] {l : List α} {d : α} {i : Nat}
    (hi : i < l.length) : l[i]?.getD d = l[i] := by
  simp [List.getElem?_eq_getElem hi]

public theorem list_take_succ_eq {α : Type _} {l : List α} {p : Nat} (hp : p < l.length) :
    List.take (p + 1) l = List.take p l ++ [l[p]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hp, Option.toList_some]

public theorem list_drop_take_succ {α : Type _} {l : List α} {q p : Nat}
    (hqp : q ≤ p) (hp : p < l.length) :
    List.drop q (List.take (p + 1) l) = List.drop q (List.take p l) ++ [l[p]] := by
  rw [list_take_succ_eq hp, List.drop_append_of_le_length]
  rw [List.length_take]; omega

public theorem list_nodup_map_get_ne {α β : Type _} {l : List α} {f : α → β} {n i j : Nat}
    (hnd : ((l.take n).map f).Nodup) (hi : i < n) (hj : j < n) (hij : i ≠ j)
    (hin : i < l.length) (hjn : j < l.length) : f l[i] ≠ f l[j] := by
  have hlen : ((l.take n).map f).length = min n l.length := by simp
  have hi' : i < ((l.take n).map f).length := by rw [hlen]; exact Nat.lt_min.mpr ⟨hi, hin⟩
  have hj' : j < ((l.take n).map f).length := by rw [hlen]; exact Nat.lt_min.mpr ⟨hj, hjn⟩
  have hpw := List.pairwise_iff_getElem.mp hnd
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · simpa [List.getElem_map, List.getElem_take] using hpw i j hi' hj' hlt
  · exact Ne.symm (by simpa [List.getElem_map, List.getElem_take] using hpw j i hj' hi' hgt)

/-! ## 3. Backtrack Trail Loop-Invariant & Filter Equivalences -/

/-- Exact kept trail prefix produced after scanning `[q_start ..< p)` in
`kissat_backtrack_without_updating_phases`. -/
@[expose] public def btLoopKept (q_start p target_lvl : Nat)
    (lvl trl : List (BitVec 32)) : List (BitVec 32) :=
  List.take q_start trl ++
    List.filter (fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
      (List.drop q_start (List.take p trl))

public theorem btLoopKept_base (q_start target_lvl : Nat) (lvl trl : List (BitVec 32)) :
    btLoopKept q_start q_start target_lvl lvl trl = List.take q_start trl := by
  unfold btLoopKept
  have : List.drop q_start (List.take q_start trl) = [] := by
    rw [List.drop_eq_nil_iff, List.length_take]; exact Nat.min_le_left _ _
  simp [this]

public theorem btLoopKept_end (target_lvl tend : Nat) (lvl trl ftrl : List (BitVec 32)) :
    btLoopKept (min (ftrl[target_lvl + 1]?.getD 0#32).toNat tend) tend target_lvl lvl trl =
      btKeptList target_lvl tend lvl trl ftrl := rfl

public theorem btLoopKept_step_true {q_start p target_lvl : Nat} {lvl trl : List (BitVec 32)}
    (hqp : q_start ≤ p) (hp : p < trl.length)
    (hkeep : (lvl[trl[p].toNat / 2]?.getD 0#32).toNat ≤ target_lvl) :
    btLoopKept q_start (p + 1) target_lvl lvl trl =
      btLoopKept q_start p target_lvl lvl trl ++ [trl[p]] := by
  unfold btLoopKept
  rw [list_drop_take_succ hqp hp, List.filter_append, List.filter_cons,
    decide_eq_true hkeep, List.filter_nil]
  simp [List.append_assoc]

public theorem btLoopKept_step_false {q_start p target_lvl : Nat} {lvl trl : List (BitVec 32)}
    (hqp : q_start ≤ p) (hp : p < trl.length)
    (hdrop : target_lvl < (lvl[trl[p].toNat / 2]?.getD 0#32).toNat) :
    btLoopKept q_start (p + 1) target_lvl lvl trl =
      btLoopKept q_start p target_lvl lvl trl := by
  unfold btLoopKept
  rw [list_drop_take_succ hqp hp, List.filter_append, List.filter_cons,
    decide_eq_false (Nat.not_le_of_lt hdrop), List.filter_nil]
  simp

public theorem btLoopKept_length_le {q_start p target_lvl : Nat} {lvl trl : List (BitVec 32)}
    (hqp : q_start ≤ p) (hp : p ≤ trl.length) :
    (btLoopKept q_start p target_lvl lvl trl).length ≤ p := by
  unfold btLoopKept
  have h1 : (List.take q_start trl).length = q_start := by
    rw [List.length_take]; omega
  have h2 : (List.filter
      (fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
      (List.drop q_start (List.take p trl))).length ≤
      (List.drop q_start (List.take p trl)).length := List.length_filter_le _ _
  have h3 : (List.drop q_start (List.take p trl)).length = p - q_start := by
    rw [List.length_drop, List.length_take]; omega
  rw [List.length_append, h1]; omega

public theorem btLoopKept_sublist_take {q_start p target_lvl : Nat} {lvl trl : List (BitVec 32)}
    (hqp : q_start ≤ p) :
    (btLoopKept q_start p target_lvl lvl trl).Sublist (List.take p trl) := by
  unfold btLoopKept
  have htake : List.take q_start trl = List.take q_start (List.take p trl) := by
    rw [List.take_take, Nat.min_eq_left hqp]
  rw [htake]
  have hsub := List.Sublist.append
    (List.Sublist.refl (List.take q_start (List.take p trl)))
    (List.filter_sublist (p := fun lit =>
      decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
      (l := List.drop q_start (List.take p trl)))
  rwa [List.take_append_drop] at hsub

public theorem btLoopKept_mem_take_idx {q_start p target_lvl : Nat} {lvl trl : List (BitVec 32)}
    {x : BitVec 32} (hqp : q_start ≤ p) (hp : p ≤ trl.length)
    (hx : x ∈ btLoopKept q_start p target_lvl lvl trl) :
    ∃ j < p, trl[j]?.getD 0#32 = x := by
  have hm := (btLoopKept_sublist_take hqp).mem hx
  rw [List.mem_iff_getElem] at hm
  obtain ⟨j, hj, hget⟩ := hm
  have hjp : j < p := by rw [List.length_take] at hj; omega
  have hjlen : j < trl.length := Nat.lt_of_lt_of_le hjp hp
  refine ⟨j, hjp, ?_⟩
  rw [list_getD_eq_getElem hjlen]
  simpa [List.getElem_take] using hget

public theorem btKeptList_eq_filter {h : FullHdr} {vals : List (BitVec 8)}
    {lvl trl tpos ftrl : List (BitVec 32)} {target_lvl : Nat}
    (inv : BacktrackTrailInv h vals lvl trl tpos ftrl) (hlt : target_lvl < h.cur_level.toNat)
    (htrl_len : h.trail_end.toNat ≤ trl.length) :
    btKeptList target_lvl h.trail_end.toNat lvl trl ftrl =
      List.filter (fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
        (List.take h.trail_end.toNat trl) := by
  unfold btKeptList
  have hqs_le : (ftrl[target_lvl + 1]?.getD 0#32).toNat ≤ h.trail_end.toNat :=
    inv.frame_trail_lt (target_lvl + 1) (by omega)
  have hmin : min (ftrl[target_lvl + 1]?.getD 0#32).toNat h.trail_end.toNat =
      (ftrl[target_lvl + 1]?.getD 0#32).toNat := Nat.min_eq_left hqs_le
  dsimp only; rw [hmin]
  let q_start := (ftrl[target_lvl + 1]?.getD 0#32).toNat
  let pred : BitVec 32 → Bool :=
    fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl)
  change List.take q_start trl ++
      List.filter pred (List.drop q_start (List.take h.trail_end.toNat trl)) =
    List.filter pred (List.take h.trail_end.toNat trl)
  have htake : List.take q_start trl = List.take q_start (List.take h.trail_end.toNat trl) := by
    rw [List.take_take, Nat.min_eq_left hqs_le]
  have hfilt : List.filter pred (List.take q_start trl) = List.take q_start trl := by
    rw [List.filter_eq_self]
    intro lit hmem
    rw [List.mem_iff_getElem] at hmem
    obtain ⟨i, hi, heq⟩ := hmem
    have hiq : i < q_start := by rw [List.length_take] at hi; omega
    have hitrl : i < trl.length := Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le hiq hqs_le) htrl_len
    have hbef := inv.frame_trail_before_lt (target_lvl + 1) (by omega) (by omega) i hiq
    rw [list_getD_eq_getElem hitrl, show trl[i] = lit by
      simpa [List.getElem_take] using heq] at hbef
    exact decide_eq_true (by omega)
  have hrhs : List.filter pred (List.take q_start (List.take h.trail_end.toNat trl) ++
      List.drop q_start (List.take h.trail_end.toNat trl)) =
      List.take q_start trl ++
        List.filter pred (List.drop q_start (List.take h.trail_end.toNat trl)) := by
    rw [List.filter_append, ← htake, hfilt]
  rw [List.take_append_drop] at hrhs
  exact hrhs.symm

public theorem take_eq_of_toNat_eq {trl' kept : List (BitVec 32)} {n : Nat}
    (hlen : kept.length = n) (hle : n ≤ trl'.length)
    (heq : ∀ i < n, (trl'[i]?.getD 0#32).toNat = (kept[i]?.getD 0#32).toNat) :
    List.take n trl' = kept := by
  apply List.ext_getElem
  · rw [List.length_take, Nat.min_eq_left hle, hlen]
  · intro i hi1 hi2
    have hin : i < n := by rw [hlen] at hi2; exact hi2
    have hget := heq i hin
    rw [list_getD_eq_getElem (Nat.lt_of_lt_of_le hin hle), list_getD_eq_getElem hi2] at hget
    rw [List.getElem_take]
    exact BitVec.eq_of_toNat_eq hget

/-! ## 4. `BacktrackTrailInv` Preservation Across Backtracking -/

private theorem mem_take_iff_ex_toNat {trl : List (BitVec 32)} {n : Nat}
    (hlen : n ≤ trl.length) {x : BitVec 32} :
    x ∈ List.take n trl ↔ ∃ i < n, (trl[i]?.getD 0#32).toNat = x.toNat := by
  rw [List.mem_iff_getElem]; constructor
  · rintro ⟨i, hi, rfl⟩
    have hin : i < n := by rw [List.length_take] at hi; omega
    have hil : i < trl.length := Nat.lt_of_lt_of_le hin hlen
    exact ⟨i, hin, by simp [list_getD_eq_getElem hil]⟩
  · rintro ⟨i, hin, heq⟩
    have hil : i < trl.length := Nat.lt_of_lt_of_le hin hlen
    refine ⟨i, by rw [List.length_take, Nat.min_eq_left hlen]; exact hin, ?_⟩
    rw [List.getElem_take]; apply BitVec.eq_of_toNat_eq
    rw [list_getD_eq_getElem hil] at heq; exact heq

private theorem btKept_vals_props {h : FullHdr} {vals vals' : List (BitVec 8)}
    {lvl lvl' trl trl' tpos ftrl : List (BitVec 32)} {target_lvl : Nat}
    {te' : BitVec 64}
    (inv : BacktrackTrailInv h vals lvl trl tpos ftrl) (hlt : target_lvl < h.cur_level.toNat)
    (hcv_lt : h.cur_vars.toNat < 2 ^ 31)
    (htrl_len : h.trail_end.toNat ≤ trl.length) (htrl'_len : te'.toNat ≤ trl'.length)
    (htake_eq : List.take te'.toNat trl' = btKeptList target_lvl h.trail_end.toNat lvl trl ftrl)
    (hvals_eq : ∀ l < 2 * h.cur_vars.toNat, vals'[l]?.getD 0#8 =
      if (lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl then vals[l]?.getD 0#8 else 0#8)
    (hlvl_kept : ∀ v < h.cur_vars.toNat,
      (lvl[v]?.getD 0#32).toNat ≤ target_lvl → lvl'[v]?.getD 0#32 = lvl[v]?.getD 0#32) :
    (∀ l < 2 * h.cur_vars.toNat,
      vals'[l]?.getD 0#8 = 0xFF#8 ↔ vals'[l ^^^ 1]?.getD 0#8 = 1#8) ∧
    (∀ i < te'.toNat, vals'[(trl'[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8) ∧
    (∀ l < 2 * h.cur_vars.toNat, vals'[l]?.getD 0#8 = 1#8 →
      0 < (lvl'[l / 2]?.getD 0#32).toNat →
      ∃ i < te'.toNat, (trl'[i]?.getD 0#32).toNat = l) ∧
    (∀ l < 2 * h.cur_vars.toNat, vals'[l]?.getD 0#8 = 1#8 →
      (lvl'[l / 2]?.getD 0#32).toNat ≤ target_lvl) := by
  have hfilt := btKeptList_eq_filter inv hlt htrl_len
  have htake_filt : List.take te'.toNat trl' =
      List.filter (fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
        (List.take h.trail_end.toNat trl) := htake_eq.trans hfilt
  have hofnat_lt : ∀ l < 2 * h.cur_vars.toNat, (BitVec.ofNat 32 l).toNat = l := by grind
  have hmem_filt : ∀ l < 2 * h.cur_vars.toNat,
      (∃ i < te'.toNat, (trl'[i]?.getD 0#32).toNat = l) ↔
        (lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl ∧
          ∃ i < h.trail_end.toNat, (trl[i]?.getD 0#32).toNat = l := by
    intro l hl
    rw [← hofnat_lt l hl, ← mem_take_iff_ex_toNat htrl'_len, htake_filt, List.mem_filter,
      mem_take_iff_ex_toNat htrl_len, hofnat_lt l hl, decide_eq_true_eq, and_comm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl
    have hl1 : l ^^^ 1 < 2 * h.cur_vars.toNat := nat_xor1_lt hl
    rw [hvals_eq l hl, hvals_eq (l ^^^ 1) hl1, nat_xor1_div2]
    split
    · exact inv.vals_neg_iff l hl
    · constructor <;> simp
  · intro i hi
    have hmem : trl'[i]?.getD 0#32 ∈ List.take te'.toNat trl' := by
      rw [list_getD_eq_getElem (Nat.lt_of_lt_of_le hi htrl'_len)]
      exact List.mem_iff_getElem.mpr
        ⟨i, by rw [List.length_take, Nat.min_eq_left htrl'_len]; exact hi,
          by simp [List.getElem_take]⟩
    rw [htake_filt, List.mem_filter, decide_eq_true_eq, mem_take_iff_ex_toNat htrl_len] at hmem
    obtain ⟨⟨j, hj, heq⟩, hlv⟩ := hmem
    have hlt' : (trl'[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
      rw [← heq]; exact inv.trail_lits_lt j hj
    rw [hvals_eq _ hlt', ← heq]
    have hlv' : (lvl[(trl[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl := by
      rw [heq]; exact hlv
    simp only [hlv', ↓reduceIte]
    exact inv.trail_vals_true j hj
  · intro l hl h1 hpos
    rw [hvals_eq l hl] at h1
    split at h1
    · rename_i hlv
      have hk := hlvl_kept (l / 2) (by omega) hlv
      rw [hk] at hpos
      exact (hmem_filt l hl).mpr ⟨hlv, inv.vals_pos_on_trail l hl h1 hpos⟩
    · cases h1
  · intro l hl h1
    rw [hvals_eq l hl] at h1
    split at h1
    · rename_i hlv
      rw [hlvl_kept (l / 2) (by omega) hlv]; exact hlv
    · cases h1

/-- Reconstructs `BacktrackTrailInv` on the post-backtrack state from the `btKeptList`
equalites and pointwise `vals`/`lvl`/`trail_pos` equations. -/
public theorem btKept_preserves_BacktrackTrailInv {h h' : FullHdr}
    {vals vals' : List (BitVec 8)} {lvl lvl' trl trl' tpos tpos' ftrl : List (BitVec 32)}
    {target_lvl : Nat}
    (inv : BacktrackTrailInv h vals lvl trl tpos ftrl)
    (hlt : target_lvl < h.cur_level.toNat)
    (hcv_lt : h.cur_vars.toNat < 2 ^ 31)
    (htrl_len : h.trail_end.toNat ≤ trl.length) (htrl'_len : h'.trail_end.toNat ≤ trl'.length)
    (hcv' : h'.cur_vars = h.cur_vars) (hcl' : h'.cur_level.toNat = target_lvl)
    (hte_eq : h'.trail_end.toNat = (btKeptList target_lvl h.trail_end.toNat lvl trl ftrl).length)
    (htrl_eq : ∀ i < h'.trail_end.toNat, (trl'[i]?.getD 0#32).toNat =
      ((btKeptList target_lvl h.trail_end.toNat lvl trl ftrl)[i]?.getD 0#32).toNat)
    (hvals_eq : ∀ l < 2 * h.cur_vars.toNat, vals'[l]?.getD 0#8 =
      if (lvl[l / 2]?.getD 0#32).toNat ≤ target_lvl then vals[l]?.getD 0#8 else 0#8)
    (hlvl_kept : ∀ v < h.cur_vars.toNat,
      (lvl[v]?.getD 0#32).toNat ≤ target_lvl → lvl'[v]?.getD 0#32 = lvl[v]?.getD 0#32)
    (hlvl_eq : ∀ i < h.trail_end.toNat, let v := (trl[i]?.getD 0#32).toNat / 2
      lvl'[v]?.getD 0#32 =
        if (lvl[v]?.getD 0#32).toNat ≤ target_lvl then lvl[v]?.getD 0#32 else 0#32)
    (htp_inv : ∀ i < h'.trail_end.toNat,
      (tpos'[(trl'[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i) :
    BacktrackTrailInv h' vals' lvl' trl' tpos' ftrl := by
  have htake_eq : List.take h'.trail_end.toNat trl' =
      btKeptList target_lvl h.trail_end.toNat lvl trl ftrl :=
    take_eq_of_toNat_eq hte_eq.symm htrl'_len htrl_eq
  have hfilt := btKeptList_eq_filter inv hlt htrl_len
  have htake_filt := htake_eq.trans hfilt
  obtain ⟨hv_neg, htr_vals, hpos_tr, hvl_le⟩ :=
    btKept_vals_props inv hlt hcv_lt htrl_len htrl'_len htake_eq hvals_eq hlvl_kept
  have hq_len : (ftrl[target_lvl + 1]?.getD 0#32).toNat ≤ h'.trail_end.toNat := by
    have hltf : (ftrl[target_lvl + 1]?.getD 0#32).toNat ≤ h.trail_end.toNat := by
      simpa only [Nat.add_one_ne_zero, ↓reduceIte] using
        inv.frame_trail_lt (target_lvl + 1) (by omega)
    have hle : (List.take (min (ftrl[target_lvl + 1]?.getD 0#32).toNat h.trail_end.toNat)
        trl).length ≤ (btKeptList target_lvl h.trail_end.toNat lvl trl ftrl).length := by
      unfold btKeptList; dsimp only; rw [List.length_append]; exact Nat.le_add_right _ _
    rw [List.length_take, Nat.min_eq_left hltf, Nat.min_eq_left (Nat.le_trans hltf htrl_len),
      ← hte_eq] at hle
    exact hle
  refine
    { trail_lits_lt := ?_
      trail_vars_nodup := ?_
      vals_domain := ?_
      vals_neg_iff := fun l hl => by rw [hcv'] at hl; exact hv_neg l hl
      trail_vals_true := htr_vals
      vals_pos_on_trail := fun l hl h1 hpos => by rw [hcv'] at hl; exact hpos_tr l hl h1 hpos
      vals_lvl_le := fun l hl h1 => by rw [hcv'] at hl; rw [hcl']; exact hvl_le l hl h1
      trail_pos_inv := htp_inv
      frame_trail_lt := fun k hk =>
        Nat.le_trans (inv.frame_trail_mono k (target_lvl + 1) (by omega) (by omega)) hq_len
      frame_trail_mono := fun k1 k2 h12 hk2 =>
        inv.frame_trail_mono k1 k2 h12 (by omega)
      frame_trail_before_lt := ?_ }
  · intro i hi
    have hmem : trl'[i]?.getD 0#32 ∈ List.take h'.trail_end.toNat trl' := by
      rw [list_getD_eq_getElem (Nat.lt_of_lt_of_le hi htrl'_len)]
      exact List.mem_iff_getElem.mpr
        ⟨i, by rw [List.length_take, Nat.min_eq_left htrl'_len]; exact hi,
          by simp [List.getElem_take]⟩
    rw [htake_filt, List.mem_filter, mem_take_iff_ex_toNat htrl_len] at hmem
    obtain ⟨⟨j, hj, heq⟩, _⟩ := hmem
    rw [hcv', ← heq]; exact inv.trail_lits_lt j hj
  · rw [htake_filt]
    exact (List.Sublist.map _ List.filter_sublist).nodup inv.trail_vars_nodup
  · intro l hl
    rw [hcv'] at hl; rw [hvals_eq l hl]
    split
    · exact inv.vals_domain l hl
    · exact Or.inl rfl
  · intro k hk1 hk i hi
    have hm : (ftrl[k]?.getD 0#32).toNat ≤ (ftrl[target_lvl + 1]?.getD 0#32).toNat := by
      simpa only [show k ≠ 0 by omega, Nat.add_one_ne_zero, ↓reduceIte] using
        inv.frame_trail_mono k (target_lvl + 1) (by omega) (by omega)
    have hltf : (ftrl[target_lvl + 1]?.getD 0#32).toNat ≤ h.trail_end.toNat := by
      simpa only [Nat.add_one_ne_zero, ↓reduceIte] using
        inv.frame_trail_lt (target_lvl + 1) (by omega)
    have hi_qs : i < (ftrl[target_lvl + 1]?.getD 0#32).toNat := Nat.lt_of_lt_of_le hi hm
    have hi_te : i < h.trail_end.toNat := Nat.lt_of_lt_of_le hi_qs hltf
    have hi_te' : i < h'.trail_end.toNat := Nat.lt_of_lt_of_le hi_qs hq_len
    have hkept_i : (btKeptList target_lvl h.trail_end.toNat lvl trl ftrl)[i]?.getD 0#32 =
        trl[i]?.getD 0#32 := by
      have hmin : min (ftrl[target_lvl + 1]?.getD 0#32).toNat h.trail_end.toNat =
          (ftrl[target_lvl + 1]?.getD 0#32).toNat := Nat.min_eq_left hltf
      have hlen_p : i < (List.take (ftrl[target_lvl + 1]?.getD 0#32).toNat trl).length := by
        rw [List.length_take, Nat.min_eq_left (Nat.le_trans hltf htrl_len)]; exact hi_qs
      unfold btKeptList; dsimp only; rw [hmin]
      have hap := List.getElem?_append_left hlen_p (l₂ := List.filter
        (fun lit => decide ((lvl[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl))
        (List.drop (ftrl[target_lvl + 1]?.getD 0#32).toNat
          (List.take h.trail_end.toNat trl)))
      rw [hap, list_getD_eq_getElem (Nat.lt_of_lt_of_le hlen_p (Nat.le_refl _)),
        List.getElem_take, list_getD_eq_getElem (Nat.lt_of_lt_of_le hi_te htrl_len)]
    have htrl_i : trl'[i]?.getD 0#32 = trl[i]?.getD 0#32 := by
      apply BitVec.eq_of_toNat_eq; rw [htrl_eq i hi_te', hkept_i]
    have hbef := inv.frame_trail_before_lt k hk1 (by omega) i hi
    have hlv := hlvl_eq i hi_te; dsimp only at hlv
    simp only [show (lvl[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl by omega,
      ↓reduceIte] at hlv
    rw [htrl_i, hlv]; exact hbef

/-! ## 5. Two-Step Backtrack Composition (`kissat_backtrack_after_conflict`) -/

public theorem btKeptList_compose {h0 h1 : FullHdr} {vals0 vals1 : List (BitVec 8)}
    {lvl0 lvl1 trl0 trl1 tpos0 tpos1 ftrl : List (BitVec 32)} {back target_lvl : Nat}
    (inv0 : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl)
    (inv1 : BacktrackTrailInv h1 vals1 lvl1 trl1 tpos1 ftrl)
    (hlt1 : back < h0.cur_level.toNat) (hlt2 : target_lvl < back)
    (hcl1 : h1.cur_level.toNat = back)
    (htrl0_len : h0.trail_end.toNat ≤ trl0.length)
    (htrl1_len : h1.trail_end.toNat ≤ trl1.length)
    (h1_te : h1.trail_end.toNat = (btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl).length)
    (h1_trl : ∀ i < h1.trail_end.toNat, (trl1[i]?.getD 0#32).toNat =
      ((btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl)[i]?.getD 0#32).toNat)
    (h1_lvl : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl1[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then lvl0[v]?.getD 0#32 else 0#32) :
    btKeptList target_lvl h1.trail_end.toNat lvl1 trl1 ftrl =
      btKeptList target_lvl h0.trail_end.toNat lvl0 trl0 ftrl := by
  have h1_lt : target_lvl < h1.cur_level.toNat := by omega
  have h0_lt : target_lvl < h0.cur_level.toNat := by omega
  rw [btKeptList_eq_filter inv1 h1_lt htrl1_len,
      btKeptList_eq_filter inv0 h0_lt htrl0_len]
  have htake1 : List.take h1.trail_end.toNat trl1 =
      btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl :=
    take_eq_of_toNat_eq h1_te.symm htrl1_len h1_trl
  rw [htake1, btKeptList_eq_filter inv0 hlt1 htrl0_len]
  have hfg : ∀ lit ∈ List.filter
      (fun lit => decide ((lvl0[lit.toNat / 2]?.getD 0#32).toNat ≤ back))
      (List.take h0.trail_end.toNat trl0),
      decide ((lvl1[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl) =
        decide ((lvl0[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl) := by
    intro lit hmem
    rw [List.mem_filter, decide_eq_true_eq, mem_take_iff_ex_toNat htrl0_len] at hmem
    obtain ⟨⟨i, hi, heq⟩, hback⟩ := hmem
    have hl := h1_lvl i hi; dsimp only at hl
    simp only [heq, hback, ↓reduceIte] at hl
    rw [hl]
  rw [List.filter_congr hfg, List.filter_filter]
  congr 1; funext lit
  by_cases ht : (lvl0[lit.toNat / 2]?.getD 0#32).toNat ≤ target_lvl
  · simp [ht, show (lvl0[lit.toNat / 2]?.getD 0#32).toNat ≤ back by omega]
  · simp [ht]

public theorem btVals_compose {h0 : FullHdr} {vals0 vals1 vals2 : List (BitVec 8)}
    {lvl0 lvl1 trl0 tpos0 ftrl : List (BitVec 32)} {back target_lvl : Nat}
    (inv0 : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl)
    (hlt : target_lvl < back)
    (h1_vals : ∀ l < 2 * h0.cur_vars.toNat, vals1[l]?.getD 0#8 =
      if (lvl0[l / 2]?.getD 0#32).toNat ≤ back then vals0[l]?.getD 0#8 else 0#8)
    (h1_lvl_kept : ∀ v < h0.cur_vars.toNat,
      (lvl0[v]?.getD 0#32).toNat ≤ back → lvl1[v]?.getD 0#32 = lvl0[v]?.getD 0#32)
    (h1_lvl : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl1[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then lvl0[v]?.getD 0#32 else 0#32)
    (h2_vals : ∀ l < 2 * h0.cur_vars.toNat, vals2[l]?.getD 0#8 =
      if (lvl1[l / 2]?.getD 0#32).toNat ≤ target_lvl then vals1[l]?.getD 0#8 else 0#8) :
    ∀ l < 2 * h0.cur_vars.toNat, vals2[l]?.getD 0#8 =
      if (lvl0[l / 2]?.getD 0#32).toNat ≤ target_lvl then vals0[l]?.getD 0#8 else 0#8 := by
  intro l hl
  rw [h2_vals l hl, h1_vals l hl]
  have hzero : ∀ {v : Nat}, (if (lvl1[v]?.getD 0#32).toNat ≤ target_lvl then 0#8 else 0#8) =
      0#8 := fun {_} => by split <;> rfl
  by_cases h0t : (lvl0[l / 2]?.getD 0#32).toNat ≤ target_lvl
  · have h0b : (lvl0[l / 2]?.getD 0#32).toNat ≤ back := by omega
    simp only [h0t, h0b, ↓reduceIte]
    rw [h1_lvl_kept (l / 2) (by omega) h0b]
    simp [h0t]
  · simp only [h0t, ↓reduceIte]
    by_cases h0b : (lvl0[l / 2]?.getD 0#32).toNat ≤ back
    · simp only [h0b, ↓reduceIte]
      rcases inv0.vals_domain l hl with hz | h1 | hff
      · rw [hz, hzero]
      · obtain ⟨i, hi, heq⟩ := inv0.vals_pos_on_trail l hl h1 (by omega)
        have hlv := h1_lvl i hi; dsimp only at hlv
        simp only [heq, h0b, ↓reduceIte] at hlv
        simp [hlv, h0t]
      · have h1 := (inv0.vals_neg_iff l hl).mp hff
        obtain ⟨i, hi, heq⟩ := inv0.vals_pos_on_trail (l ^^^ 1) (nat_xor1_lt hl) h1
          (by rw [nat_xor1_div2]; omega)
        have hlv := h1_lvl i hi; dsimp only at hlv
        simp only [heq, nat_xor1_div2, h0b, ↓reduceIte] at hlv
        simp [hlv, h0t]
    · simp only [h0b, ↓reduceIte]; exact hzero

private theorem btArr_compose {h0 h1 : FullHdr} {vals0 : List (BitVec 8)}
    {lvl0 lvl1 a0 a1 a2 trl0 trl1 tpos0 ftrl : List (BitVec 32)} {back target_lvl : Nat}
    (defVal : BitVec 32)
    (hlt : target_lvl < back)
    (htrl0_bd : ∀ i < h0.trail_end.toNat, (trl0[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htrl1_len : h1.trail_end.toNat ≤ trl1.length)
    (h1_te : h1.trail_end.toNat = (btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl).length)
    (h1_trl : ∀ i < h1.trail_end.toNat, (trl1[i]?.getD 0#32).toNat =
      ((btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl)[i]?.getD 0#32).toNat)
    (h1_lvl : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl1[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then lvl0[v]?.getD 0#32 else 0#32)
    (h1_arr : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      a1[v]?.getD defVal =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then a0[v]?.getD defVal else defVal)
    (h2_kept : ∀ v < h0.cur_vars.toNat, (lvl1[v]?.getD 0#32).toNat ≤ target_lvl →
      a2[v]?.getD defVal = a1[v]?.getD defVal)
    (h2_arr : ∀ i < h1.trail_end.toNat, let v := (trl1[i]?.getD 0#32).toNat / 2
      a2[v]?.getD defVal =
        if (lvl1[v]?.getD 0#32).toNat ≤ target_lvl then a1[v]?.getD defVal else defVal)
    (htrl0_len : h0.trail_end.toNat ≤ trl0.length)
    (inv0 : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl)
    (hlt1 : back < h0.cur_level.toNat) :
    ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      a2[v]?.getD defVal =
        if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl then a0[v]?.getD defVal else defVal := by
  intro i hi
  dsimp only
  have hv_lt : (trl0[i]?.getD 0#32).toNat / 2 < h0.cur_vars.toNat := by
    have := htrl0_bd i hi; omega
  have hl1 := h1_lvl i hi; have ha1 := h1_arr i hi; dsimp only at hl1 ha1
  by_cases h0t : (lvl0[(trl0[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ target_lvl
  · have h0b : (lvl0[(trl0[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ back := by omega
    simp only [h0t, ↓reduceIte]
    simp only [h0b, ↓reduceIte] at hl1 ha1
    rw [h2_kept _ hv_lt (by rw [hl1]; exact h0t), ha1]
  · simp only [h0t, ↓reduceIte]
    by_cases h0b : (lvl0[(trl0[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤ back
    · have htake1 : List.take h1.trail_end.toNat trl1 =
          btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl :=
        take_eq_of_toNat_eq h1_te.symm htrl1_len h1_trl
      have hmem : trl0[i]?.getD 0#32 ∈ List.take h1.trail_end.toNat trl1 := by
        rw [htake1, btKeptList_eq_filter inv0 hlt1 htrl0_len, List.mem_filter,
          decide_eq_true_eq, mem_take_iff_ex_toNat htrl0_len]
        exact ⟨⟨i, hi, rfl⟩, h0b⟩
      rw [mem_take_iff_ex_toNat htrl1_len] at hmem
      obtain ⟨j, hj, heqj⟩ := hmem
      have ha2 := h2_arr j hj; dsimp only at ha2
      simp only [h0b, ↓reduceIte] at hl1
      simp only [heqj, hl1, h0t, ↓reduceIte] at ha2
      exact ha2
    · simp only [h0b, ↓reduceIte] at hl1 ha1
      exact (h2_kept _ hv_lt (by rw [hl1]; simp)).trans ha1

public theorem btLvl_compose {h0 h1 : FullHdr} {vals0 : List (BitVec 8)}
    {lvl0 lvl1 lvl2 trl0 trl1 tpos0 ftrl : List (BitVec 32)} {back target_lvl : Nat}
    (hlt : target_lvl < back)
    (htrl0_bd : ∀ i < h0.trail_end.toNat, (trl0[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htrl1_len : h1.trail_end.toNat ≤ trl1.length)
    (h1_te : h1.trail_end.toNat = (btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl).length)
    (h1_trl : ∀ i < h1.trail_end.toNat, (trl1[i]?.getD 0#32).toNat =
      ((btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl)[i]?.getD 0#32).toNat)
    (h1_lvl : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl1[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then lvl0[v]?.getD 0#32 else 0#32)
    (h2_lvl_kept : ∀ v < h0.cur_vars.toNat,
      (lvl1[v]?.getD 0#32).toNat ≤ target_lvl → lvl2[v]?.getD 0#32 = lvl1[v]?.getD 0#32)
    (h2_lvl : ∀ i < h1.trail_end.toNat, let v := (trl1[i]?.getD 0#32).toNat / 2
      lvl2[v]?.getD 0#32 =
        if (lvl1[v]?.getD 0#32).toNat ≤ target_lvl then lvl1[v]?.getD 0#32 else 0#32)
    (htrl0_len : h0.trail_end.toNat ≤ trl0.length)
    (inv0 : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl)
    (hlt1 : back < h0.cur_level.toNat) :
    ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl2[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl then lvl0[v]?.getD 0#32 else 0#32 :=
  btArr_compose 0#32 hlt htrl0_bd htrl1_len h1_te h1_trl h1_lvl h1_lvl h2_lvl_kept h2_lvl
    htrl0_len inv0 hlt1

public theorem btRsns_compose {h0 h1 : FullHdr}
    {lvl0 lvl1 rsns0 rsns1 rsns2 trl0 trl1 ftrl : List (BitVec 32)}
    {vals0 : List (BitVec 8)} {tpos0 : List (BitVec 32)} {back target_lvl : Nat}
    (hlt : target_lvl < back)
    (htrl0_bd : ∀ i < h0.trail_end.toNat, (trl0[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat)
    (htrl1_len : h1.trail_end.toNat ≤ trl1.length)
    (h1_te : h1.trail_end.toNat = (btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl).length)
    (h1_trl : ∀ i < h1.trail_end.toNat, (trl1[i]?.getD 0#32).toNat =
      ((btKeptList back h0.trail_end.toNat lvl0 trl0 ftrl)[i]?.getD 0#32).toNat)
    (h1_lvl : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      lvl1[v]?.getD 0#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then lvl0[v]?.getD 0#32 else 0#32)
    (h1_rsns : ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      rsns1[v]?.getD 0xFFFFFFFF#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ back then rsns0[v]?.getD 0xFFFFFFFF#32
        else 0xFFFFFFFF#32)
    (h2_rsns_kept : ∀ v < h0.cur_vars.toNat, (lvl1[v]?.getD 0#32).toNat ≤ target_lvl →
      rsns2[v]?.getD 0xFFFFFFFF#32 = rsns1[v]?.getD 0xFFFFFFFF#32)
    (h2_rsns : ∀ i < h1.trail_end.toNat, let v := (trl1[i]?.getD 0#32).toNat / 2
      rsns2[v]?.getD 0xFFFFFFFF#32 =
        if (lvl1[v]?.getD 0#32).toNat ≤ target_lvl then rsns1[v]?.getD 0xFFFFFFFF#32
        else 0xFFFFFFFF#32)
    (htrl0_len : h0.trail_end.toNat ≤ trl0.length)
    (inv0 : BacktrackTrailInv h0 vals0 lvl0 trl0 tpos0 ftrl)
    (hlt1 : back < h0.cur_level.toNat) :
    ∀ i < h0.trail_end.toNat, let v := (trl0[i]?.getD 0#32).toNat / 2
      rsns2[v]?.getD 0xFFFFFFFF#32 =
        if (lvl0[v]?.getD 0#32).toNat ≤ target_lvl then rsns0[v]?.getD 0xFFFFFFFF#32
        else 0xFFFFFFFF#32 :=
  btArr_compose 0xFFFFFFFF#32 hlt htrl0_bd htrl1_len h1_te h1_trl h1_lvl h1_rsns
    h2_rsns_kept h2_rsns htrl0_len inv0 hlt1

end LeanQbe.T.Examples.Kissat.Proofs.Backtrack
