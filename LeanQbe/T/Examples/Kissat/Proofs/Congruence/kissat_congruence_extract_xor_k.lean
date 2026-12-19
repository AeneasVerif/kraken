/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Congruence
public import LeanQbe.T.Examples.Kissat.Spec.Limits
public import LeanQbe.T.Examples.Kissat.Src.Congruence
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Congruence.XorExtHelpers
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.FrameCalc.HeadRules

/-!
# FrameCalc WP Proof of `kissat_congruence_extract_xor_k`
(`Proofs.Congruence.kissat_congruence_extract_xor_k`)

Certifies `Src.Congruence.kissat_congruence_extract_xor_k` against canonical
`Spec.Congruence.congExtractXorKSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Congruence

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T FC.Head
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Congruence LeanQbe.T.Examples.Kissat.Src.Congruence
open LeanQbe.T.Examples.Kissat.Proofs.Watch LeanQbe.T.Examples.Kissat.Proofs.Lib

/-! ## 0. Pure `Nat`, `BitVec`, Separation & `ArrSet` Micro-Kit -/

private theorem exk_eq_of_le_not_lt {a b : Nat} (h1 : a ≤ b) (h2 : ¬ a < b) : a = b :=
  Nat.le_antisymm h1 (Nat.le_of_not_lt h2)
private theorem exk_sub_succ_lt {n k : Nat} (hk : k < n) : n - (k + 1) < n - k :=
  Nat.sub_lt_sub_left hk (Nat.lt_succ_self k)
private theorem exk_lt_mv {a k cv mv : Nat} (ha : a < k) (hk : k ≤ cv) (hcv : cv ≤ mv) : a < mv :=
  Nat.lt_of_lt_of_le ha (Nat.le_trans hk hcv)
private theorem exk_lt_2mv {a k cv mv : Nat} (ha : a < k) (hk : k ≤ cv) (hcv : cv ≤ mv) :
    a < 2 * mv :=
  Nat.lt_of_lt_of_le (exk_lt_mv ha hk hcv) (Nat.le_mul_of_pos_left mv (by decide : 0 < 2))
private theorem exk_le_2mv {k cv mv : Nat} (hk : k ≤ cv) (hcv : cv ≤ mv) : k ≤ 2 * mv :=
  Nat.le_trans (Nat.le_trans hk hcv) (Nat.le_mul_of_pos_left mv (by decide : 0 < 2))
private theorem exk_km1_le_mv {k cv mv : Nat} (hk : k ≤ cv) (hcv : cv ≤ mv) : k - 1 ≤ mv :=
  Nat.le_trans (Nat.sub_le k 1) (Nat.le_trans hk hcv)
private theorem exk_cg_step_le {g cg i k cap : Nat} (hi : i < k)
    (hcg : cg = g + i * (k + 1)) (hcap : g + k * (k + 1) ≤ cap) : cg + (k + 1) ≤ cap := by
  rw [hcg, Nat.add_assoc]
  exact Nat.le_trans (Nat.add_le_add_left
    (by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)) g) hcap
private theorem exk_cg_add2_km1 {cg k : Nat} (hk : 1 ≤ k) : cg + 2 + (k - 1) = cg + (k + 1) := by
  rw [Nat.add_assoc, show (2 : Nat) = 1 + 1 from rfl, Nat.add_assoc,
    Nat.add_sub_of_le hk, Nat.add_comm 1 k]
private theorem exk_bv32_add1 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]
private theorem exk_bv32_succ_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < n) (hn : n < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 :=
  exk_bv32_add1 (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hx) hn)
private theorem exk_bv32_sub1 {k : BitVec 32} (hk : 1 ≤ k.toNat) :
    (k - 1#32).toNat = k.toNat - 1 := by
  rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (show (1#32 : BitVec 32).toNat ≤ k.toNat from hk))]
  rfl
private theorem exk_bv64_add_c {x : BitVec 64} {c : Nat} (hc : c < 2 ^ 64)
    (h : x.toNat + c < 2 ^ 64) : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt h]
private theorem exk_sc_lt64 {a sc : Nat} (ha : a ≤ sc) (hsc : sc < 2 ^ 28) : a < 2 ^ 64 :=
  Nat.lt_of_le_of_lt ha (Nat.lt_trans hsc (by decide))
private theorem exk_k_cases {k : Nat} (hk3 : 3 ≤ k) (hk5 : k ≤ 5) : k = 3 ∨ k = 4 ∨ k = 5 :=
  (Nat.eq_or_lt_of_le hk3).elim (fun h => Or.inl h.symm) fun h3 =>
    (Nat.eq_or_lt_of_le (Nat.succ_le_of_lt h3)).elim (fun h => Or.inr (Or.inl h.symm)) fun h4 =>
      Or.inr (Or.inr (Nat.le_antisymm hk5 (Nat.succ_le_of_lt h4)))
private theorem exk_k_prod_le {k : Nat} (hk5 : k ≤ 5) : k * (k + 1) ≤ 30 :=
  Nat.le_trans (Nat.mul_le_mul hk5 (Nat.add_le_add_right hk5 1)) (by decide)
private theorem exk_k5_lt32 {k : Nat} (hk5 : k ≤ 5) : k < 2 ^ 32 :=
  Nat.lt_of_le_of_lt hk5 (by decide)
private theorem exk_pow2_k_lt {k : Nat} (hk5 : k ≤ 5) : 2 ^ k < 2 ^ 32 :=
  Nat.lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) hk5) (by decide)
private theorem exk_add_le_of_add_le {a c d b : Nat} (hcd : c ≤ d) (h : a + d ≤ b) : a + c ≤ b :=
  Nat.le_trans (Nat.add_le_add_left hcd a) h
private theorem exk_cnt_lt_km1 {cnt j i k : Nat} (hi_lt : i < k) (hj_lt : j < k) (hne : j ≠ i)
    (hgt : i < j → cnt = j - 1) (hle : j ≤ i → cnt = j) : cnt < k - 1 := by
  by_cases hji : j < i
  · rw [hle (Nat.le_of_lt hji)]
    exact Nat.lt_sub_of_add_lt (Nat.lt_of_le_of_lt (Nat.succ_le_of_lt hji) hi_lt)
  · have hij : i < j := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hji) hne.symm
    rw [hgt hij]
    exact Nat.sub_lt_sub_right (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)) hj_lt
private theorem exk_bv64_mul4 (a : BitVec 64) : BitVec.ofNat 64 (4 * a.toNat) = a * 4#64 :=
  BitVec.eq_of_toNat_eq (by
    rw [BitVec.toNat_ofNat, BitVec.toNat_mul, show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mul_comm])
private theorem exk_addr_g (base g : BitVec 64) :
    base + g * 4#64 = base + BitVec.ofNat 64 (i32.bytes * g.toNat) :=
  congrArg (base + ·) (exk_bv64_mul4 g).symm
private theorem exk_addr_u32 (base : BitVec 64) (idx : BitVec 32) :
    base + idx.setWidth 64 * 4#64 = base + BitVec.ofNat 64 (i32.bytes * idx.toNat) := by
  congr 1; rw [← exk_bv64_mul4, cg_bv_zext32_toNat]; rfl
private theorem exk_getElem_congr_eq {α : Type _} {xs ys : List α} {i : Nat}
    (hxy : xs = ys) (hx : i < xs.length) (hy : i < ys.length) : xs[i]'hx = ys[i]'hy := by
  subst hxy; rfl
private theorem exk_xorKClause_zero (ws : List (BitVec 32)) (k : Nat) :
    xorKClause ws k 0 = (List.range k).map fun j => (ws[j]?.getD 0#32).toNat := by
  unfold xorKClause; refine List.map_congr_left fun j _ => ?_
  rw [Nat.zero_shiftRight, Nat.zero_and, Nat.xor_zero]

private theorem exk_sep_l2r {A B C : Mem 64 → Prop} {m : Mem 64}
    (h : ((A ⋆ B) ⋆ C) m) : (A ⋆ (B ⋆ C)) m := sep_assoc A B C ▸ h
private theorem exk_sep_swap2_eq (A B C : Mem 64 → Prop) : (A ⋆ (B ⋆ C)) = (B ⋆ (A ⋆ C)) := by
  rw [← sep_assoc, sep_comm A B, sep_assoc]
private theorem exk_sep_swap2 {P Q R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Q ⋆ R)) m) : (Q ⋆ (P ⋆ R)) m := exk_sep_swap2_eq P Q R ▸ h
private theorem exk_sep_swap3 {P Q S R : Mem 64 → Prop} {m : Mem 64}
    (h : (P ⋆ (Q ⋆ (S ⋆ R))) m) : (S ⋆ (P ⋆ (Q ⋆ R))) m := by
  rw [exk_sep_swap2_eq Q S R, exk_sep_swap2_eq P S] at h; exact h
private theorem exk_sep_pull2 {H A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ B) ⋆ R) m) : (A ⋆ (H ⋆ (B ⋆ R))) m := by
  rw [sep_assoc H (A ⋆ B) R, sep_assoc A B R] at h; exact exk_sep_swap2 h
private theorem exk_sep_pull2_back {H A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (H ⋆ (B ⋆ R))) m) : (H ⋆ (A ⋆ B) ⋆ R) m := by
  have h1 := exk_sep_swap2 h; rw [← sep_assoc A B R, ← sep_assoc H (A ⋆ B) R] at h1; exact h1
private theorem exk_sep_push2 {H A B C R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (A ⋆ (B ⋆ C)) ⋆ R) m) : (A ⋆ (B ⋆ (H ⋆ (C ⋆ R)))) m := by
  rw [sep_assoc H, sep_assoc A, sep_assoc B, exk_sep_swap2_eq H A, exk_sep_swap2_eq H B] at h
  exact h
private theorem exk_sep_push3 {H T S W A R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ (T ⋆ (S ⋆ (W ⋆ A))) ⋆ R) m) : (T ⋆ (S ⋆ (W ⋆ (H ⋆ (A ⋆ R))))) m := by
  rw [sep_assoc H, sep_assoc T, sep_assoc S, sep_assoc W,
    exk_sep_swap2_eq H T, exk_sep_swap2_eq H S, exk_sep_swap2_eq H W] at h; exact h
private theorem exk_sep_pull3 {H T S W A R : Mem 64 → Prop} {m : Mem 64}
    (h : (T ⋆ (S ⋆ (W ⋆ (H ⋆ (A ⋆ R))))) m) : (H ⋆ (T ⋆ (S ⋆ (W ⋆ A))) ⋆ R) m := by
  rw [exk_sep_swap2_eq W H, exk_sep_swap2_eq S H, exk_sep_swap2_eq T H,
    ← sep_assoc W A R, ← sep_assoc S (W ⋆ A) R, ← sep_assoc T (S ⋆ (W ⋆ A)) R,
    ← sep_assoc H (T ⋆ (S ⋆ (W ⋆ A))) R] at h; exact h

private theorem exk_sepL_append (xs ys : List (Mem 64 → Prop)) :
    ArrSet.sepL (xs ++ ys) = (ArrSet.sepL xs ⋆ ArrSet.sepL ys) := by
  induction xs with
  | nil => exact (emp_sep _).symm
  | cons x xs ih =>
    change (x ⋆ ArrSet.sepL (xs ++ ys)) = ((x ⋆ ArrSet.sepL xs) ⋆ ArrSet.sepL ys)
    rw [ih, sep_assoc]
private theorem exk_arrSet_append (h : FullHdr) (xs ys : List ArrayFieldTag) (vs : ArrVals) :
    ArrSet h (xs ++ ys) vs = (ArrSet h xs vs ⋆ ArrSet h ys vs) := by
  unfold ArrSet; rw [List.map_append]; exact exk_sepL_append _ _
private theorem exk_arrSet_one (h : FullHdr) (t : ArrayFieldTag) (vs : ArrVals) :
    ArrSet h [t] vs = arrAtom h t vs := sep_emp _
private theorem exk_carve_hck (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs = (ArrSet h congHasClauseKArrs vs ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs) :=
  exk_arrSet_append h congHasClauseKArrs [.work_stk1, .work_stk2, .tarjan_reach] vs
private theorem exk_merge_ws2_rest (h : FullHdr) (vs : ArrVals) :
    (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
          (· ∉ [.work_stk2])) vs) =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs := exk_sep_swap2_eq _ _ _
private theorem exk_carve_ws2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs = (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2])) vs) := by
  rw [exk_carve_hck, ← exk_merge_ws2_rest, exk_sep_swap2_eq]
  exact congrArg (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ ·)
    (exk_arrSet_append h congHasClauseKArrs [.work_stk1, .tarjan_reach] vs).symm
private theorem exk_carve_p3 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs = (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
      (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
        ArrSet h (congExtractXorKArrs.filter (· ∉ [.work_stk2, .tarjan_reach])) vs)) := by
  rw [exk_carve_hck]
  change (ArrSet h congHasClauseKArrs vs ⋆ (arrAtom h .work_stk1 vs ⋆
    (arrAtom h .work_stk2 vs ⋆ (arrAtom h .tarjan_reach vs ⋆ emp)))) = _
  rw [sep_emp, exk_sep_swap2_eq (arrAtom h .work_stk1 vs), sep_comm (arrAtom h .work_stk1 vs),
    exk_sep_swap2_eq (ArrSet h congHasClauseKArrs vs),
    exk_sep_swap2_eq (ArrSet h congHasClauseKArrs vs), ← exk_arrSet_one h .work_stk1 vs,
    ← exk_arrSet_append h congHasClauseKArrs [.work_stk1] vs]; rfl
private theorem exk_carve_scr (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs = (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
      ArrSet h (congExtractXorKArrs.filter (· ∉ [.scratch_buf])) vs) := by
  have h1 : ArrSet h congHasClauseKArrs vs =
      (ArrSet h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .arena, .values] vs ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
    have := exk_arrSet_append h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .arena, .values]
      [.scratch_buf] vs
    rwa [exk_arrSet_one] at this
  rw [exk_carve_hck, h1, sep_assoc, exk_sep_swap2_eq]
  exact congrArg (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ·)
    (exk_arrSet_append h [.tmp_lits, .lit_mark, .watch_vec, .watch_stk, .arena, .values]
      [.work_stk1, .work_stk2, .tarjan_reach] vs).symm
private theorem exk_carve_hck_tmp_ws2 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs = (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
        (ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs ⋆
          ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
            (· ∉ [.work_stk2])) vs))) := by
  rw [exk_carve_hck, ← exk_merge_ws2_rest]
  change ((array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs) ⋆ _) = _
  rw [sep_assoc, exk_sep_swap2_eq (ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs)]
private theorem exk_carve_p5 (h : FullHdr) (vs : ArrVals) :
    ArrSet h congExtractXorKArrs vs = (array (t := i32) h.tmp_lits vs.tmp_lits ⋆
      (array (t := i32) h.scratch_buf vs.scratch_buf ⋆
        (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ ArrSet h (congExtractXorKArrs.filter
          (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs))) := by
  have hmid : ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs =
      (ArrSet h [.lit_mark, .watch_vec, .watch_stk, .arena, .values] vs ⋆
        array (t := i32) h.scratch_buf vs.scratch_buf) := by
    have := exk_arrSet_append h [.lit_mark, .watch_vec, .watch_stk, .arena, .values]
      [.scratch_buf] vs
    rwa [exk_arrSet_one] at this
  rw [exk_carve_hck_tmp_ws2, hmid, sep_assoc,
    exk_sep_swap2_eq (ArrSet h [.lit_mark, .watch_vec, .watch_stk, .arena, .values] vs),
    exk_sep_swap2_eq (array (t := i32) h.work_stk2 vs.work_stk2)]
  exact congrArg (array (t := i32) h.tmp_lits vs.tmp_lits ⋆ ·) <|
    congrArg (array (t := i32) h.scratch_buf vs.scratch_buf ⋆ ·) <|
    congrArg (array (t := i32) h.work_stk2 vs.work_stk2 ⋆ ·)
      (exk_arrSet_append h [.lit_mark, .watch_vec, .watch_stk, .arena, .values]
        [.work_stk1, .tarjan_reach] vs).symm
private theorem exk_arrs_congr_tmp_lm_scr {h : FullHdr} {vs vs' : ArrVals}
    {tmp' : List (BitVec 32)} {lm' : List (BitVec 8)} {scr' : List (BitVec 32)}
    (htmp : vs'.tmp_lits = tmp') (hlm : vs'.lit_mark = lm') (hscr : vs'.scratch_buf = scr')
    (hfr : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs'.get t = vs.get t) :
    ArrSet h congExtractXorKArrs vs' = ArrSet h congExtractXorKArrs
      (((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr') := by
  refine ArrSet.congr_vals fun t _ => ?_
  by_cases h3 : t = .scratch_buf
  · subst h3; exact hscr
  · refine Eq.trans ?_ (ArrVals.get_set_ne_get _ h3 _).symm
    by_cases h2 : t = .lit_mark
    · subst h2; exact hlm
    · refine Eq.trans ?_ (ArrVals.get_set_ne_get _ h2 _).symm
      by_cases h1 : t = .tmp_lits
      · subst h1; exact htmp
      · exact (hfr t h1 h2 h3).trans (ArrVals.get_set_ne_get _ h1 _).symm

/-! ## 1. Loop Invariants & Context Bundles (`private def`, zero `abbrev`) -/

private def ExkPost (maxA : Nat) (F_cur : List (List Nat)) (hp g_len g_cap : BitVec 64)
    (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop) (Q : Post [i64]) : Prop :=
  ∀ (ret : BitVec 64) (tmp' : List (BitVec 32)) (lm' : List (BitVec 8))
    (scr' : List (BitVec 32)) (m' : Mem 64),
    tmp'.length = h.max_vars.toNat → lm'.length = 2 * h.max_vars.toNat →
    scr'.length = h.scratch_cap.toNat → CongLitMarksClear h.max_vars.toNat lm' →
    g_len.toNat ≤ ret.toNat → ret.toNat ≤ g_cap.toNat →
    (∀ idx < g_len.toNat, scr'[idx]? = vs.scratch_buf[idx]?) →
    (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = vs.scratch_buf[idx]?) →
    CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' ret.toNat 0 →
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs
      (((vs.set .tmp_lits tmp').set .lit_mark lm').set .scratch_buf scr') ⋆ R) m' →
    Q (ret, ()) m'

private def ExkHckCtx (F0 : CNF Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (ht_off ht_sz : BitVec 64) (k : BitVec 32) : Prop :=
  DenseHdrBounds h ∧ CongCapBounds h ∧
  ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena ∧
  ArenaVarsNodup h.arena_len.toNat vs.arena ∧
  ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
    vs.arena vs.watch_vec vs.watch_stk ∧
  (∀ l < 2 * h.cur_vars.toNat,
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
    vs.values[l]?.getD 0#8 = 0xFF#8) ∧
  (∀ l < 2 * h.cur_vars.toNat, vs.values[l]?.getD 0#8 = 0xFF#8 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l ^^^ 1])) ∧
  ExtUnsatSound F0 h.cur_vars.toNat F_cur ∧
  h.cur_level = 0#64 ∧ CongClHtInv h vs ht_off.toNat ht_sz.toNat ∧
  3 ≤ k.toNat ∧ k.toNat ≤ 5 ∧ k.toNat ≤ h.cur_vars.toNat

private def ExkP5Ctx (maxA : Nat) (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (g_len g_cap : BitVec 64) (k neg_p : BitVec 32) : Prop :=
  4 ≤ maxA ∧ 3 ≤ k.toNat ∧ k.toNat ≤ 5 ∧ k.toNat ≤ h.cur_vars.toNat ∧
  h.cur_vars.toNat ≤ h.max_vars.toNat ∧ h.max_vars.toNat < 2 * 2 ^ 28 ∧
  g_len.toNat ≤ g_cap.toNat ∧ g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat ∧
  g_cap.toNat ≤ h.scratch_cap.toNat ∧ h.scratch_cap.toNat < 2 ^ 28 ∧
  vs.work_stk2.length = 2 * h.max_vars.toNat ∧
  (∀ j < k.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat) ∧
  (∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
    xorEvalList α ((List.range k.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat) =
      true) ∧
  (neg_p &&& 1#32).toNat =
    (List.range k.toNat).foldl (fun acc j => acc ^^^ (vs.work_stk2[j]?.getD 0#32).toNat % 2) 0

private def ExkPhase4Inv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (F_cur : List (List Nat)) (k : BitVec 32) (R : Mem 64 → Prop)
    (mask : BitVec 32) (m4 : Mem 64) : Prop :=
  1 ≤ mask.toNat ∧ mask.toNat ≤ 2 ^ k.toNat ∧
  ∃ vs4 : ArrVals, ArrLensOk h congExtractXorKArrs vs4 ∧
    (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t) ∧
    CongLitMarksClear h.max_vars.toNat vs4.lit_mark ∧
    (∀ mc < mask.toNat, xorKBitParity k.toNat mc = 0 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause (xorKClause vs.work_stk2 k.toNat mc))) ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs4 ⋆ R) m4

private def ExkPhase4StepPost (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (F_cur : List (List Nat)) (k mask : BitVec 32) (R : Mem 64 → Prop) (m4b : Mem 64) : Prop :=
  ∃ vs5 : ArrVals, ArrLensOk h congExtractXorKArrs vs5 ∧
    (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs5.get t = vs.get t) ∧
    CongLitMarksClear h.max_vars.toNat vs5.lit_mark ∧
    (xorKBitParity k.toNat mask.toNat = 0 → (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorKClause vs.work_stk2 k.toNat mask.toNat))) ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m4b

private def ExkPhase4bInv (hp : BitVec 64) (h : FullHdr) (vs vs4 : ArrVals) (k mask : BitVec 32)
    (R : Mem 64 → Prop) (q : BitVec 32) (m : Mem 64) : Prop :=
  q.toNat ≤ k.toNat ∧ ∃ tmp_q : List (BitVec 32), tmp_q.length = h.max_vars.toNat ∧
    (∀ r < q.toNat, (tmp_q[r]?.getD 0#32).toNat =
      ((vs.work_stk2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1))) ∧
    (array (t := i32) h.tmp_lits tmp_q ⋆
      (array (t := i32) h.work_stk2 vs4.work_stk2 ⋆
        (Eq (h.At hp) ⋆
          ((ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
            ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
              (· ∉ [.work_stk2])) vs4) ⋆ R)))) m

private def ExkP5Tail (hp : BitVec 64) (h : FullHdr) (vs5 : ArrVals)
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  array (t := i32) h.work_stk2 vs5.work_stk2 ⋆
    (Eq (h.At hp) ⋆
      (ArrSet h (congExtractXorKArrs.filter (· ∉ [.tmp_lits, .scratch_buf, .work_stk2])) vs5 ⋆ R))

private def ExkPhase5Inv (maxA : Nat) (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (F_cur : List (List Nat)) (k : BitVec 32) (g_len g_cap : BitVec 64)
    (R : Mem 64 → Prop) (cur_g : BitVec 64) (i : BitVec 32) (m5 : Mem 64) : Prop :=
  i.toNat ≤ k.toNat ∧ cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1) ∧
  ∃ vs5 : ArrVals, ArrLensOk h congExtractXorKArrs vs5 ∧
    (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs5.get t = vs.get t) ∧
    CongLitMarksClear h.max_vars.toNat vs5.lit_mark ∧
    (∀ idx < g_len.toNat, vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?) ∧
    CongGateSeqOk maxA F_cur h.cur_vars.toNat vs5.scratch_buf cur_g.toNat 0 ∧
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m5

private def ExkPhase5aInv (hp : BitVec 64) (h : FullHdr) (vs vs5 : ArrVals)
    (scr_h : List (BitVec 32)) (k i : BitVec 32) (R : Mem 64 → Prop)
    (cnt j : BitVec 32) (m5a : Mem 64) : Prop :=
  j.toNat ≤ k.toNat ∧ cnt.toNat ≤ j.toNat ∧ cnt.toNat ≤ k.toNat - 1 ∧
  (i.toNat < j.toNat → cnt.toNat = j.toNat - 1) ∧
  (j.toNat ≤ i.toNat → cnt.toNat = j.toNat) ∧
  ∃ tmp_j : List (BitVec 32), tmp_j.length = h.max_vars.toNat ∧
    List.Perm ((List.range cnt.toNat).map fun q => tmp_j[q]?.getD 0#32)
      (((List.range j.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32) ∧
    (array (t := i32) h.tmp_lits tmp_j ⋆
      (array (t := i32) h.scratch_buf scr_h ⋆ ExkP5Tail hp h vs5 R)) m5a

private def ExkPhase5bInv (hp : BitVec 64) (h : FullHdr) (vs5 : ArrVals)
    (g_cap cur_g : BitVec 64) (k : BitVec 32) (scr_h tmp_s : List (BitVec 32))
    (R : Mem 64 → Prop) (q : BitVec 32) (m5c : Mem 64) : Prop :=
  q.toNat ≤ k.toNat - 1 ∧
  ∃ scr_q : List (BitVec 32), scr_q.length = h.scratch_cap.toNat ∧
    (∀ idx < cur_g.toNat + 2, scr_q[idx]? = scr_h[idx]?) ∧
    (∀ idx, g_cap.toNat ≤ idx → scr_q[idx]? = scr_h[idx]?) ∧
    (∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?) ∧
    (array (t := i32) h.tmp_lits tmp_s ⋆
      (array (t := i32) h.scratch_buf scr_q ⋆ ExkP5Tail hp h vs5 R)) m5c

private theorem exk_p5_unpack {hp : BitVec 64} {h : FullHdr} {vs5 : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m) :
    (array (t := i32) h.tmp_lits vs5.tmp_lits ⋆
      (array (t := i32) h.scratch_buf vs5.scratch_buf ⋆ ExkP5Tail hp h vs5 R)) m := by
  rw [exk_carve_p5] at hm; exact exk_sep_push3 hm
private theorem exk_p5_pack {hp : BitVec 64} {h : FullHdr} {vs5 : ArrVals}
    {tmp_s scr_q : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tmp_lits tmp_s ⋆
      (array (t := i32) h.scratch_buf scr_q ⋆ ExkP5Tail hp h vs5 R)) m) :
    (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs
      ((vs5.set .tmp_lits tmp_s).set .scratch_buf scr_q) ⋆ R) m := by
  rw [exk_carve_p5]; exact exk_sep_pull3 hm

/-! ## 2. Fused `O(1)` Head-Step Combinators -/

section StepKit
variable {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}

private theorem exk_jnz_ult {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val.toNat < b.val.toNat → wp Γ Q X e₁ m)
    (hF : b.val.toNat ≤ a.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ult (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem exk_jnz_ugt {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : b.val.toNat < a.val.toNat → wp Γ Q X e₁ m)
    (hF : a.val.toNat ≤ b.val.toNat → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ugt (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ugt rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (of_decide_eq_true ht)) (fun hf => hF (Nat.le_of_not_lt (of_decide_eq_false hf)))
private theorem exk_jnz_eq {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val = b.val → wp Γ Q X e₁ m) (hF : a.val ≠ b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .eq (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (beq_iff_eq.mp ht)) (fun hf => hF (beq_eq_false_iff_ne.mp hf))
private theorem exk_jnz_ne {n : Nat} {a b : Arg Val (.bits n)} {e₁ e₂ : Expr Val Cont rs}
    (hT : a.val ≠ b.val → wp Γ Q X e₁ m) (hF : a.val = b.val → wp Γ Q X e₂ m) :
    wp Γ Q X (.let_ (Op.mk (.cmp .ne (.bits n) .bool rfl) (a, b, ())) fun c =>
      .jnz (.var c.fst) e₁ e₂) m :=
  head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl
    (fun ht => hT (bne_iff_ne.mp ht)) (fun hf => hF (bne_eq_false_iff_eq.mp hf))
private theorem exk_addr_zext {base : BitVec 64} {idx : BitVec 32}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (base + BitVec.ofNat 64 (i32.bytes * idx.toNat), ())) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) k) m :=
  head_wp_zext (va := idx) rfl (by decide) <|
    head_wp_mul (va := idx.setWidth 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := idx.setWidth 64 * 4#64) rfl rfl <|
    (exk_addr_u32 base idx).symm ▸ hk
private theorem exk_ld32_zext {R : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 32)}
    {idx : BitVec 32} {k : BitVec 32 → Expr Val Cont rs} (hlt : idx.toNat < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[idx.toNat]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.zext 32 64) (.var idx, ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) fun p3 =>
      .load i32 (.var p3.fst) k) m :=
  exk_addr_zext <| wp_load_array (t := i32) (by decide) rfl hlt hm hk
private theorem exk_ld32_sext_imm {R : Mem 64 → Prop} {base : BitVec 64} {xs : List (BitVec 32)}
    {c : Nat} {k : BitVec 32 → Expr Val Cont rs} (hc : c < 2 ^ 31) (hlt : c < xs.length)
    (hm : (array (t := i32) base xs ⋆ R) m) (hk : wp Γ Q X (k (xs[c]'hlt)) m) :
    wp Γ Q X (.let_ (Op.mk (.sext 32 64) (.imm (BitVec.ofNat 32 c), ())) fun p1 =>
      .let_ (Op.mk (.mul i64) (.var p1.fst, .imm 4, ())) fun p2 =>
      .let_ (Op.mk (.add i64) (.var base, .var p2.fst, ())) fun p3 =>
      .load i32 (.var p3.fst) k) m :=
  head_wp_sext (va := BitVec.ofNat 32 c) rfl (by decide) <|
    head_wp_mul (va := (BitVec.ofNat 32 c).signExtend 64) (vb := 4#64) rfl rfl <|
    head_wp_add (va := base) (vb := (BitVec.ofNat 32 c).signExtend 64 * 4#64) rfl rfl <|
    wp_load_array (t := i32) (by decide) (by
      have hc32 : c < 2 ^ 32 := Nat.lt_trans hc (by decide)
      have hc64 : c < 2 ^ 64 := Nat.lt_trans hc (by decide)
      have hs : (BitVec.ofNat 32 c).signExtend 64 = BitVec.ofNat 64 c := by
        rw [BitVec.signExtend_eq_setWidth_of_msb_false (by
          rw [BitVec.msb_eq_decide, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc32]
          exact decide_eq_false (Nat.not_le_of_lt hc))]
        exact BitVec.eq_of_toNat_eq (by
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt hc32, Nat.mod_eq_of_lt hc64])
      rw [hs, ← exk_bv64_mul4, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc64]; rfl) hlt hm hk
private theorem exk_ld_hdr {h : FullHdr} {hp : BitVec 64} {R : Mem 64 → Prop} {off : Nat}
    {val : BitVec 64} {k : Val i64 → Expr Val Cont rs} (hoff : off + 8 ≤ 1152)
    (hslice : (h.toBytes.drop off).take 8 = Int.toBytes 8 val.toInt)
    (hm : (Eq (h.At hp) ⋆ R) m) (hk : wp Γ Q X (k val) m) :
    wp Γ Q X (.let_ (Op.mk (.add i64) (.var hp, .imm (BitVec.ofNat 64 off), ())) fun p =>
      .load i64 (.var p.fst) k) m := by
  refine head_wp_add (va := hp) (vb := BitVec.ofNat 64 off) rfl rfl ?_
  have hbl := FullHdr.toBytes_length h
  have h1 : (h.toBytes.take off).length = off :=
    List.length_take_of_le (hbl.symm ▸ Nat.le_trans (Nat.le_add_right off 8) hoff)
  have h2 : ((h.toBytes.drop off).take 8).length = 8 :=
    List.length_take_of_le (by rw [List.length_drop, hbl]; exact Nat.le_sub_of_add_le' hoff)
  have h3 : (h.toBytes.drop (off + 8)).length = 1152 - (off + 8) := by rw [List.length_drop, hbl]
  have hle1 : off + (8 + (1152 - (off + 8))) ≤ 2 ^ 64 := by
    rw [← Nat.add_assoc, Nat.add_sub_of_le hoff]; decide
  have hsplit : h.toBytes =
      h.toBytes.take off ++ ((h.toBytes.drop off).take 8 ++ h.toBytes.drop (off + 8)) := by
    rw [← List.drop_drop, List.take_append_drop, List.take_append_drop]
  change (Eq (h.toBytes.At hp) ⋆ R) m at hm
  rw [hsplit, Mem.At_append_sep _ _ hp (by rw [List.length_append, h1, h2, h3]; exact hle1),
    Mem.At_append_sep _ _ _ (by rw [h2, h3]; exact Nat.le_trans (Nat.le_add_left _ off) hle1),
    h1, h2, hslice, BitVec.add_assoc, ← BitVec.ofNat_add] at hm
  exact wp_load_cell64 (exk_sep_pull2 hm) hk

private theorem exk_prologue_wp {h : FullHdr} {hp k_neg g_len g_cap : BitVec 64}
    {R : Mem 64 → Prop} {Q : Post [i64]}
    {cont : Tup Val [i32] → Tup Val [i32] → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
      Expr Val Cont [i64]}
    (hk5 : (k_neg.setWidth 32).toNat ≤ 5) (hg_le : g_len.toNat ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ h.scratch_cap.toNat) (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hm_hdr : (Eq (h.At hp) ⋆ R) m) (hNoop : Q (g_len, ()) m)
    (hcont : g_len.toNat + (k_neg.setWidth 32).toNat * ((k_neg.setWidth 32).toNat + 1) ≤
        g_cap.toNat →
      wp Γ Q X (cont (k_neg.setWidth 32, ()) ((k_neg >>> 32).setWidth 32, ())
        h.work_stk2 h.tmp_lits h.tarjan_reach h.scratch_buf) m) :
    wp Γ Q X
      (.let_ (Op.mk (.trunc 64 32) (.var k_neg, ())) fun p_1 =>
       .let_ (Op.mk (.sext 32 64) (.imm 32, ())) fun p_2 =>
       .let_ (Op.mk (.lshr i64) (.var k_neg, .var p_2.fst, ())) fun p_3 =>
       .let_ (Op.mk (.trunc 64 32) (.var p_3.fst, ())) fun p_4 =>
       .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p_1.fst, .imm 3, ())) fun p_5 =>
       .jnz (.var p_5.fst) (.ret (.var g_len, ()))
         (.let_ (Op.mk (.cmp .ugt i32 .bool rfl) (.var p_1.fst, .imm 5, ())) fun p_6 =>
          .jnz (.var p_6.fst) (.ret (.var g_len, ()))
            (.let_ (Op.mk (.zext 32 64) (.var p_1.fst, ())) fun p_7 =>
             .let_ (Op.mk (.add i64) (.var hp, .imm 776, ())) fun p_8 =>
             .load i64 (.var p_8.fst) fun ld =>
             .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p_7.fst, .var ld, ())) fun p_9 =>
             .jnz (.var p_9.fst) (.ret (.var g_len, ()))
               (.let_ (Op.mk (.zext 32 64) (.var p_1.fst, ())) fun p_10 =>
                .let_ (Op.mk (.add i32) (.var p_1.fst, .imm 1, ())) fun p_11 =>
                .let_ (Op.mk (.zext 32 64) (.var p_11.fst, ())) fun p_12 =>
                .let_ (Op.mk (.mul i64) (.var p_10.fst, .var p_12.fst, ())) fun p_13 =>
                .let_ (Op.mk (.add i64) (.var g_len, .var p_13.fst, ())) fun p_14 =>
                .let_ (Op.mk (.cmp .ugt i64 .bool rfl) (.var p_14.fst, .var g_cap, ())) fun p_15 =>
                .jnz (.var p_15.fst) (.ret (.var g_len, ()))
                  (.let_ (Op.mk (.add i64) (.var hp, .imm 856, ())) fun p_16 =>
                   .load i64 (.var p_16.fst) fun ld =>
                   .let_ (Op.mk (.add i64) (.var hp, .imm 136, ())) fun p_17 =>
                   .load i64 (.var p_17.fst) fun ld_1 =>
                   .let_ (Op.mk (.add i64) (.var hp, .imm 872, ())) fun p_18 =>
                   .load i64 (.var p_18.fst) fun ld_2 =>
                   .let_ (Op.mk (.add i64) (.var hp, .imm 920, ())) fun p_19 =>
                   .load i64 (.var p_19.fst) fun ld_3 =>
                   cont p_1 p_4 ld ld_1 ld_2 ld_3))))) m := by
  refine head_wp_trunc (va := k_neg) rfl (by decide) <|
    head_wp_sext (va := 32#32) rfl (by decide) <|
    head_wp_lshr_imm (va := k_neg) (c := 32) rfl (by decide) <|
    head_wp_trunc (va := k_neg >>> 32) rfl (by decide) <|
    exk_jnz_ult (fun _ => head_wp_ret rfl hNoop) fun _ =>
    exk_jnz_ugt (fun _ => head_wp_ret rfl hNoop) fun _ =>
    head_wp_zext rfl (by decide) <|
    exk_ld_hdr (by decide) (FullHdr.slice_cur_vars h) hm_hdr <|
    exk_jnz_ugt (fun _ => head_wp_ret rfl hNoop) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    exk_jnz_ugt (fun _ => head_wp_ret rfl hNoop) fun hcap_raw =>
    exk_ld_hdr (by decide) (FullHdr.slice_work_stk2 h) hm_hdr <|
    exk_ld_hdr (by decide) (FullHdr.slice_tmp_lits h) hm_hdr <|
    exk_ld_hdr (by decide) (FullHdr.slice_tarjan_reach h) hm_hdr <|
    exk_ld_hdr (by decide) (FullHdr.slice_scratch_buf h) hm_hdr (hcont ?_)
  let k := k_neg.setWidth 32
  have hk_prod : k.toNat * (k.toNat + 1) ≤ 30 := exk_k_prod_le hk5
  have hk1 : (k + 1#32).toNat = k.toNat + 1 :=
    exk_bv32_add1 (Nat.lt_of_le_of_lt (Nat.add_le_add_right hk5 1) (by decide))
  change (g_len + k.setWidth 64 * (k + 1#32).setWidth 64).toNat ≤ g_cap.toNat at hcap_raw
  have hnw : (k.setWidth 64 * (k + 1#32).setWidth 64).toNat = k.toNat * (k.toNat + 1) := by
    rw [BitVec.toNat_mul, cg_bv_zext32_toNat, cg_bv_zext32_toNat, hk1,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hk_prod (by decide))]
  have hsum_lt : g_len.toNat + k.toNat * (k.toNat + 1) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.le_trans hg_le hg_cap) hk_prod)
      (Nat.lt_trans (Nat.add_lt_add_right hsc 30) (by decide))
  rw [BitVec.toNat_add, hnw, Nat.mod_eq_of_lt hsum_lt] at hcap_raw
  exact hcap_raw

private theorem exk_p3_step_wp {Q : Post [i64]} {R : Mem 64 → Prop}
    {pWs2 pTrj g_len : BitVec 64} {ws2 trj : List (BitVec 32)} {i3 need : BitVec 32}
    {cont : Tup Val [i32] → Expr Val Cont [i64]}
    (hi3_ws2 : i3.toNat < ws2.length)
    (htrj_pos : (ws2[i3.toNat]'hi3_ws2 &&& ~~~1#32).toNat < trj.length)
    (htrj_neg : ((ws2[i3.toNat]'hi3_ws2 &&& ~~~1#32) ||| 1#32).toNat < trj.length)
    (hm : (array (t := i32) pWs2 ws2 ⋆ (array (t := i32) pTrj trj ⋆ R)) m)
    (hNoop : Q (g_len, ()) m) (hcont : wp Γ Q X (cont (i3 + 1#32, ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var i3, ())) fun p_28 =>
       .let_ (Op.mk (.mul i64) (.var p_28.fst, .imm 4, ())) fun p_29 =>
       .let_ (Op.mk (.add i64) (.var pWs2, .var p_29.fst, ())) fun p_30 =>
       .load i32 (.var p_30.fst) fun ld =>
       .let_ (Op.mk (.not i32) (.imm 1, ())) fun p_31 =>
       .let_ (Op.mk (.and i32) (.var ld, .var p_31.fst, ())) fun p_32 =>
       .let_ (Op.mk (.or i32) (.var p_32.fst, .imm 1, ())) fun p_33 =>
       .let_ (Op.mk (.zext 32 64) (.var p_32.fst, ())) fun p_34 =>
       .let_ (Op.mk (.mul i64) (.var p_34.fst, .imm 4, ())) fun p_35 =>
       .let_ (Op.mk (.add i64) (.var pTrj, .var p_35.fst, ())) fun p_36 =>
       .load i32 (.var p_36.fst) fun lp =>
       .let_ (Op.mk (.zext 32 64) (.var p_33.fst, ())) fun p_37 =>
       .let_ (Op.mk (.mul i64) (.var p_37.fst, .imm 4, ())) fun p_38 =>
       .let_ (Op.mk (.add i64) (.var pTrj, .var p_38.fst, ())) fun p_39 =>
       .load i32 (.var p_39.fst) fun ln =>
       .let_ (Op.mk (.zext 32 64) (.var lp, ())) fun p_40 =>
       .let_ (Op.mk (.zext 32 64) (.var need, ())) fun p_41 =>
       .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_40.fst, .var p_41.fst, ())) fun p_42 =>
       .jnz (.var p_42.fst) (.ret (.var g_len, ()))
         (.let_ (Op.mk (.zext 32 64) (.var ln, ())) fun p_43 =>
          .let_ (Op.mk (.zext 32 64) (.var need, ())) fun p_44 =>
          .let_ (Op.mk (.cmp .ult i64 .bool rfl) (.var p_43.fst, .var p_44.fst, ())) fun p_45 =>
          .jnz (.var p_45.fst) (.ret (.var g_len, ()))
            (.let_ (Op.mk (.add i32) (.var i3, .imm 1, ())) cont))) m :=
  exk_ld32_zext hi3_ws2 hm <| head_wp_not_bits rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    exk_ld32_zext htrj_pos (exk_sep_swap2 hm) <| exk_ld32_zext htrj_neg (exk_sep_swap2 hm) <|
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    exk_jnz_ult (fun _ => head_wp_ret rfl hNoop) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_zext rfl (by decide) <|
    exk_jnz_ult (fun _ => head_wp_ret rfl hNoop) fun _ =>
    head_wp_add rfl rfl hcont

private theorem exk_p4a_loop_wp {k mask : BitVec 32}
    {cont : Tup Val [i32, i32] → Expr Val Cont rs} (hk5 : k.toNat ≤ 5)
    (hcont : ∀ odd j : BitVec 32, j.toNat = k.toNat → odd.toNat = xorKBitParity k.toNat mask.toNat →
      wp Γ Q X (cont (odd, j, ())) m) :
    wp Γ Q X
      (.group (sig := [[i32, i32]]) (fun Js => Blocks.cons (fun p =>
        .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.snd.fst, .var k, ())) fun p_32 =>
        .jnz (.var p_32.fst)
          (.let_ (Op.mk (.lshr i32) (.var mask, .var p.snd.fst, ())) fun p1 =>
           .let_ (Op.mk (.and i32) (.var p1.fst, .imm 1, ())) fun p2 =>
           .let_ (Op.mk (.xor i32) (.var p.fst, .var p2.fst, ())) fun p3 =>
           .let_ (Op.mk (.add i32) (.var p.snd.fst, .imm 1, ())) fun p4 =>
           .jump Js.fst (.var p3.fst, .var p4.fst, ()))
          (cont p)) .nil)
        fun Js => .jump Js.fst (.imm 0, .imm 0, ())) m := by
  refine wp_while_state_pure (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ()))
    (fun s => k.toNat - s.2.toNat)
    (fun s => s.2.toNat ≤ k.toNat ∧ s.1.toNat = xorKBitParity s.2.toNat mask.toNat)
    (fun _ hJ => hJ (0#32, 0#32) ⟨Nat.zero_le _, rfl⟩)
    (fun _ s hs ih => ?_)
  refine exk_jnz_ult (fun hj_lt => ?_) (fun hj_ge => ?_)
  · change s.2.toNat < k.toNat at hj_lt
    have hj1 : (s.2 + 1#32).toNat = s.2.toNat + 1 := exk_bv32_succ_lt hj_lt (exk_k5_lt32 hk5)
    refine head_wp_lshr rfl rfl <| head_wp_and rfl rfl <| head_wp_xor rfl rfl <|
      head_wp_add rfl rfl <|
      ih (s.1 ^^^ ((mask >>> (s.2.toNat % 32)) &&& 1#32), s.2 + 1#32)
        (hj1 ▸ exk_sub_succ_lt hj_lt) ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt, ?_⟩
    rw [hj1]
    change _ = xorKBitParity s.2.toNat mask.toNat ^^^ ((mask.toNat >>> s.2.toNat) &&& 1)
    rw [BitVec.toNat_xor, BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
      BitVec.toNat_ushiftRight,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hj_lt (Nat.le_trans hk5 (by decide))), hs.2]
  · have hj_eq : s.2.toNat = k.toNat := exk_eq_of_le_not_lt hs.1 (Nat.not_lt_of_ge hj_ge)
    exact hcont s.1 s.2 hj_eq (hj_eq ▸ hs.2)

private theorem exk_p4b_step_wp {R : Mem 64 → Prop} {pTmp pWs2 : BitVec 64}
    {tmp ws2 : List (BitVec 32)} {mask q : BitVec 32} {cont : Tup Val [i32] → Expr Val Cont rs}
    (hq_ws2 : q.toNat < ws2.length) (hq_tmp : q.toNat < tmp.length)
    (hm : (array (t := i32) pTmp tmp ⋆ (array (t := i32) pWs2 ws2 ⋆ R)) m)
    (hcont : ∀ m', (array (t := i32) pTmp
        (tmp.set q.toNat (ws2[q.toNat]'hq_ws2 ^^^ ((mask >>> (q.toNat % 32)) &&& 1#32))) ⋆
        (array (t := i32) pWs2 ws2 ⋆ R)) m' → wp Γ Q X (cont (q + 1#32, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var q, ())) fun pa =>
       .let_ (Op.mk (.mul i64) (.var pa.fst, .imm 4, ())) fun pb =>
       .let_ (Op.mk (.add i64) (.var pTmp, .var pb.fst, ())) fun pc =>
       .let_ (Op.mk (.zext 32 64) (.var q, ())) fun p_36 =>
       .let_ (Op.mk (.mul i64) (.var p_36.fst, .imm 4, ())) fun p_37 =>
       .let_ (Op.mk (.add i64) (.var pWs2, .var p_37.fst, ())) fun p_38 =>
       .load i32 (.var p_38.fst) fun ld =>
       .let_ (Op.mk (.lshr i32) (.var mask, .var q, ())) fun p_39 =>
       .let_ (Op.mk (.and i32) (.var p_39.fst, .imm 1, ())) fun p_40 =>
       .let_ (Op.mk (.xor i32) (.var ld, .var p_40.fst, ())) fun p_41 =>
       .store (t := i32) (.var p_41.fst) (.var pc.fst)
         (.let_ (Op.mk (.add i32) (.var q, .imm 1, ())) cont)) m :=
  exk_addr_zext <| exk_ld32_zext hq_ws2 (exk_sep_swap2 hm) <|
    head_wp_lshr rfl rfl <| head_wp_and rfl rfl <| head_wp_xor rfl rfl <|
    wp_store_array (t := i32) (by decide) rfl hq_tmp hm fun m' hm' =>
    head_wp_add rfl rfl (hcont m' hm')

private theorem exk_p5_setup_wp {k neg_p : BitVec 32}
    {cont : Tup Val [i32] → Tup Val [i32] → Expr Val Cont rs}
    (hcont : wp Γ Q X (cont (k - 1#32, ()) (1#32 ^^^ (neg_p &&& 1#32), ())) m) :
    wp Γ Q X
      (.let_ (Op.mk (.sub i32) (.var k, .imm 1, ())) fun p_ar =>
       .let_ (Op.mk (.and i32) (.var neg_p, .imm 1, ())) fun p_1 =>
       .let_ (Op.mk (.xor i32) (.imm 1, .var p_1.fst, ())) fun p_2 =>
       cont p_ar p_2) m :=
  head_wp_sub rfl rfl <| head_wp_and rfl rfl <| head_wp_xor rfl rfl hcont

private theorem exk_p5_hdr_stores_wp {R : Mem 64 → Prop} {pTmp pScr pWs2 cur_g : BitVec 64}
    {tmp scr ws2 : List (BitVec 32)} {i sign arity : BitVec 32} {cont : Expr Val Cont rs}
    (hi_ws2 : i.toNat < ws2.length) (hcg0 : cur_g.toNat < scr.length)
    (hcg1 : (cur_g + 1#64).toNat < scr.length)
    (hm : (array (t := i32) pTmp tmp ⋆
      (array (t := i32) pScr scr ⋆ (array (t := i32) pWs2 ws2 ⋆ R))) m)
    (hcont : ∀ m', (array (t := i32) pTmp tmp ⋆
      (array (t := i32) pScr
        ((scr.set cur_g.toNat ((ws2[i.toNat]'hi_ws2 &&& ~~~1#32) ||| sign)).set
          (cur_g + 1#64).toNat ((1#32 <<< 28) ||| arity)) ⋆
        (array (t := i32) pWs2 ws2 ⋆ R))) m' → wp Γ Q X cont m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var i, ())) fun p_5 =>
       .let_ (Op.mk (.mul i64) (.var p_5.fst, .imm 4, ())) fun p_6 =>
       .let_ (Op.mk (.add i64) (.var pWs2, .var p_6.fst, ())) fun p_7 =>
       .load i32 (.var p_7.fst) fun ld =>
       .let_ (Op.mk (.not i32) (.imm 1, ())) fun p_8 =>
       .let_ (Op.mk (.and i32) (.var ld, .var p_8.fst, ())) fun p_9 =>
       .let_ (Op.mk (.or i32) (.var p_9.fst, .var sign, ())) fun p_10 =>
       .let_ (Op.mk (.mul i64) (.var cur_g, .imm 4, ())) fun p_11 =>
       .let_ (Op.mk (.add i64) (.var pScr, .var p_11.fst, ())) fun p_12 =>
       .store (t := i32) (.var p_10.fst) (.var p_12.fst)
         (.let_ (Op.mk (.add i64) (.var cur_g, .imm 1, ())) fun p_13 =>
          .let_ (Op.mk (.mul i64) (.var p_13.fst, .imm 4, ())) fun p_14 =>
          .let_ (Op.mk (.add i64) (.var pScr, .var p_14.fst, ())) fun p_15 =>
          .let_ (Op.mk (.shl i32) (.imm 1, .imm 28, ())) fun p_16 =>
          .let_ (Op.mk (.or i32) (.var p_16.fst, .var arity, ())) fun p_17 =>
          .store (t := i32) (.var p_17.fst) (.var p_15.fst) cont)) m :=
  exk_ld32_zext hi_ws2 (exk_sep_swap3 hm) <|
    head_wp_not_bits rfl <| head_wp_and rfl rfl <| head_wp_or rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    wp_store_array (t := i32) (by decide) (exk_addr_g pScr cur_g) hcg0 (exk_sep_swap2 hm)
      fun _ hm1 =>
    head_wp_add rfl rfl <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_shl_imm (c := 28) rfl (by decide) <| head_wp_or rfl rfl <|
    wp_store_array (t := i32) (by decide) (exk_addr_g pScr (cur_g + 1#64))
      (List.length_set.symm ▸ hcg1) hm1 fun m2 hm2 => hcont m2 (exk_sep_swap2 hm2)

private theorem exk_p5a_step_wp {R : Mem 64 → Prop} {pTmp pScr pWs2 : BitVec 64}
    {tmp scr ws2 : List (BitVec 32)} {cnt j : BitVec 32} {cont : Tup Val [i32] → Expr Val Cont rs}
    (hj_ws2 : j.toNat < ws2.length) (hcnt_tmp : cnt.toNat < tmp.length)
    (hm : (array (t := i32) pTmp tmp ⋆
      (array (t := i32) pScr scr ⋆ (array (t := i32) pWs2 ws2 ⋆ R))) m)
    (hcont : ∀ m', (array (t := i32) pTmp (tmp.set cnt.toNat (ws2[j.toNat]'hj_ws2 &&& ~~~1#32)) ⋆
      (array (t := i32) pScr scr ⋆ (array (t := i32) pWs2 ws2 ⋆ R))) m' →
      wp Γ Q X (cont (cnt + 1#32, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.zext 32 64) (.var cnt, ())) fun pa =>
       .let_ (Op.mk (.mul i64) (.var pa.fst, .imm 4, ())) fun pb =>
       .let_ (Op.mk (.add i64) (.var pTmp, .var pb.fst, ())) fun pc =>
       .let_ (Op.mk (.zext 32 64) (.var j, ())) fun pd =>
       .let_ (Op.mk (.mul i64) (.var pd.fst, .imm 4, ())) fun pe =>
       .let_ (Op.mk (.add i64) (.var pWs2, .var pe.fst, ())) fun pf =>
       .load i32 (.var pf.fst) fun ld =>
       .let_ (Op.mk (.not i32) (.imm 1, ())) fun pg =>
       .let_ (Op.mk (.and i32) (.var ld, .var pg.fst, ())) fun ph =>
       .store (t := i32) (.var ph.fst) (.var pc.fst)
         (.let_ (Op.mk (.add i32) (.var cnt, .imm 1, ())) cont)) m :=
  exk_addr_zext <| exk_ld32_zext hj_ws2 (exk_sep_swap3 hm) <|
    head_wp_not_bits rfl <| head_wp_and rfl rfl <|
    wp_store_array (t := i32) (by decide) rfl hcnt_tmp hm fun m' hm' =>
    head_wp_add rfl rfl (hcont m' hm')

private theorem exk_p5b_step_wp {R : Mem 64 → Prop} {pTmp pScr cur_g : BitVec 64}
    {tmp scr : List (BitVec 32)} {q : BitVec 32} {cont : Tup Val [i32] → Expr Val Cont rs}
    (hq_tmp : q.toNat < tmp.length) (hq_scr : (cur_g + 2#64 + q.setWidth 64).toNat < scr.length)
    (hm : (array (t := i32) pTmp tmp ⋆ (array (t := i32) pScr scr ⋆ R)) m)
    (hcont : ∀ m', (array (t := i32) pTmp tmp ⋆
      (array (t := i32) pScr (scr.set (cur_g + 2#64 + q.setWidth 64).toNat (tmp[q.toNat]'hq_tmp)) ⋆
        R)) m' → wp Γ Q X (cont (q + 1#32, ())) m') :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var cur_g, .imm 2, ())) fun p_2 =>
       .let_ (Op.mk (.zext 32 64) (.var q, ())) fun p_3 =>
       .let_ (Op.mk (.add i64) (.var p_2.fst, .var p_3.fst, ())) fun p_4 =>
       .let_ (Op.mk (.mul i64) (.var p_4.fst, .imm 4, ())) fun p_5 =>
       .let_ (Op.mk (.add i64) (.var pScr, .var p_5.fst, ())) fun p_6 =>
       .let_ (Op.mk (.zext 32 64) (.var q, ())) fun p_7 =>
       .let_ (Op.mk (.mul i64) (.var p_7.fst, .imm 4, ())) fun p_8 =>
       .let_ (Op.mk (.add i64) (.var pTmp, .var p_8.fst, ())) fun p_9 =>
       .load i32 (.var p_9.fst) fun ld =>
       .store (t := i32) (.var ld) (.var p_6.fst)
         (.let_ (Op.mk (.add i32) (.var q, .imm 1, ())) cont)) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_mul rfl rfl <| head_wp_add rfl rfl <| exk_ld32_zext hq_tmp hm <|
    wp_store_array (t := i32) (by decide) (exk_addr_g pScr (cur_g + 2#64 + q.setWidth 64))
      hq_scr (exk_sep_swap2 hm) fun m' hm' =>
    head_wp_add rfl rfl (hcont m' (exk_sep_swap2 hm'))

private theorem exk_p5_exit_step_wp {cur_g : BitVec 64} {arity i : BitVec 32}
    {J5 : Cont [i64, i32]}
    (hcont : J5 (cur_g + 2#64 + arity.setWidth 64, i + 1#32, ()) m) :
    wp Γ Q X
      (.let_ (Op.mk (.add i64) (.var cur_g, .imm 2, ())) fun p =>
       .let_ (Op.mk (.zext 32 64) (.var arity, ())) fun p_2 =>
       .let_ (Op.mk (.add i64) (.var p.fst, .var p_2.fst, ())) fun p_3 =>
       .let_ (Op.mk (.add i32) (.var i, .imm 1, ())) fun p_4 =>
       .jump J5 (.var p_3.fst, .var p_4.fst, ())) m :=
  head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
    head_wp_add rfl rfl <| head_wp_jump rfl rfl hcont

end StepKit

/-! ## 3. Call & Phase Transition Lemmas -/

private theorem exk_ret_noop {hp : BitVec 64} {h : FullHdr} {g_len g_cap : BitVec 64}
    {maxA : Nat} {F_cur : List (List Nat)} {vs vs' : ArrVals} {R : Mem 64 → Prop}
    {Q : Post [i64]} {m' : Mem 64}
    (hscrl : vs.scratch_buf.length = h.scratch_cap.toNat) (hg_le : g_len.toNat ≤ g_cap.toNat)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hl' : ArrLensOk h congExtractXorKArrs vs')
    (hfr : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs'.get t = vs.get t)
    (hmk' : CongLitMarksClear h.max_vars.toNat vs'.lit_mark)
    (hm' : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs' ⋆ R) m')
    (hQ : ExkPost maxA F_cur hp g_len g_cap h vs R Q) :
    Q (g_len, ()) m' := by
  have hscr' : vs'.scratch_buf = vs.scratch_buf := hfr .scratch_buf (by decide) (by decide)
  have hcongr := exk_arrs_congr_tmp_lm_scr (h := h) rfl rfl hscr' fun t h1 h2 _ => hfr t h1 h2
  exact hQ g_len vs'.tmp_lits vs'.lit_mark vs.scratch_buf m'
    (hl' .tmp_lits (by decide)) (hl' .lit_mark (by decide)) hscrl hmk' (Nat.le_refl _) hg_le
    (fun _ _ => rfl) (fun _ _ => rfl) hseq0 (hcongr ▸ hm')

private theorem exk_call_hasClK {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs4 : ArrVals}
    {hp ht_off ht_sz : BitVec 64} {k : BitVec 32} {tmp_q : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64} {K : Tup Val [.bool] → Expr Val Cont [i64]}
    (hctx : ExkHckCtx F0 F_cur h vs ht_off ht_sz k)
    (hlen4 : ArrLensOk h congExtractXorKArrs vs4)
    (hfr4 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t)
    (hmk4 : CongLitMarksClear h.max_vars.toNat vs4.lit_mark)
    (htmp_len : tmp_q.length = h.max_vars.toNat)
    (htmp_lt : ∀ j < k.toNat, (tmp_q[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (htmp_nd : ∀ a b, a < b → b < k.toNat →
      (tmp_q[a]?.getD 0#32).toNat / 2 ≠ (tmp_q[b]?.getD 0#32).toNat / 2)
    (hm : (array (t := i32) h.tmp_lits tmp_q ⋆
      (Eq (h.At hp) ⋆ (ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
        (ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4 ⋆ R)))) m)
    (hK : ∀ (ok : Bool) (vs5 : ArrVals) (m5 : Mem 64),
      ArrLensOk h congExtractXorKArrs vs5 →
      (∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs5.get t = vs.get t) →
      CongLitMarksClear h.max_vars.toNat vs5.lit_mark →
      (ok = true → (cnfOfClauses F_cur).EntailsClause (cnfClause
        ((List.range k.toNat).map fun j => (tmp_q[j]?.getD 0#32).toNat))) →
      (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs5 ⋆ R) m5 →
      wp Γ Q X (K (ok, ())) m5) :
    wp Γ Q X (.call (as := [i64, i32, i64, i64]) (bs := [.bool])
      "kissat_congruence_has_clause_k"
      (.var hp, .var k, .var ht_off, .var ht_sz, ()) K) m := by
  let vs4t := vs4.set .tmp_lits tmp_q
  have hlen4t : ArrLensOk h congHasClauseKArrs vs4t :=
    cg_arrLensOk_set (fun t ht => hlen4 t (congHasClauseKArrs_sub_extractXorK ht)) htmp_len
  have har4 : vs4t.arena = vs.arena := hfr4 .arena (by decide) (by decide)
  have hwv4 : vs4t.watch_vec = vs.watch_vec := hfr4 .watch_vec (by decide) (by decide)
  have hws4 : vs4t.watch_stk = vs.watch_stk := hfr4 .watch_stk (by decide) (by decide)
  have hva4 : vs4t.values = vs.values := hfr4 .values (by decide) (by decide)
  have hsc4 : vs4t.scratch_buf = vs.scratch_buf := hfr4 .scratch_buf (by decide) (by decide)
  have hrest_eq : ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4 =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4t :=
    ArrSet.congr_vals fun t ht => (ArrVals.get_set_ne_get vs4 (a := .tmp_lits)
      (fun heq => absurd (heq ▸ ht) (by decide)) tmp_q).symm
  have hm' : (Eq (h.At hp) ⋆ ArrSet h congHasClauseKArrs vs4t ⋆
      (ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4t ⋆ R)) m := by
    rw [← hrest_eq]; exact exk_sep_pull2_back hm
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hHasClK
  refine ⟨F0, F_cur, h, vs4t, _, hctx.1, hctx.2.1, hlen4t, har4 ▸ hctx.2.2.1, har4 ▸ hctx.2.2.2.1,
    har4 ▸ hwv4 ▸ hws4 ▸ hctx.2.2.2.2.1, hva4 ▸ hctx.2.2.2.2.2.1, hva4 ▸ hctx.2.2.2.2.2.2.1,
    hctx.2.2.2.2.2.2.2.1, hmk4, hctx.2.2.2.2.2.2.2.2.1,
    hctx.2.2.2.2.2.2.2.2.2.2.1, hctx.2.2.2.2.2.2.2.2.2.2.2.1, hctx.2.2.2.2.2.2.2.2.2.2.2.2,
    cg_clht_of_tmp_lm hctx.2.2.2.2.2.2.2.2.2.1 har4 hsc4,
    htmp_lt, htmp_nd, hm', fun ok lm' m5 hlml' hmk5 hent5 hm5 => ?_⟩
  let vs5 := vs4t.set .lit_mark lm'
  have hrest5 : ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4t =
      ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs5 :=
    ArrSet.congr_vals fun t ht => (ArrVals.get_set_ne_get vs4t (a := .lit_mark)
      (fun heq => absurd (heq ▸ ht) (by decide)) lm').symm
  refine hK ok vs5 m5
    (arrLensOk_set (arrLensOk_set hlen4 .tmp_lits tmp_q htmp_len) .lit_mark lm' hlml')
    (fun t h1 h2 => (ArrVals.get_set_ne_get vs4t h2 lm').trans
      ((ArrVals.get_set_ne_get vs4 h1 tmp_q).trans (hfr4 t h1 h2)))
    hmk5 hent5 ?_
  rw [exk_carve_hck h vs5, ← hrest5]
  rw [sep_assoc (Eq (h.At hp)), ← sep_assoc (ArrSet h congHasClauseKArrs vs5),
    ← sep_assoc (Eq (h.At hp))] at hm5
  exact hm5

private theorem exk_call_emit_xor4 {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {scr0 scr : List (BitVec 32)}
    {g_len g_cap g : BitVec 64} {off : Nat} {a b c d : BitVec 32}
    {R : Mem 64 → Prop} {m : Mem 64}
    {K : Tup Val [i64] → Expr Val Cont [i64]}
    (hmax3 : 3 ≤ maxA) (hmax64 : maxA ≤ congAndArityMax) (hcv : 3 ≤ h.cur_vars.toNat)
    (hg20 : g_len.toNat + 20 ≤ g_cap.toNat) (hcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (hsc : h.scratch_cap.toNat < 2 ^ 28) (hoff : off + 5 ≤ 20)
    (hg_eq : g.toNat = g_len.toNat + off) (hscrl : scr.length = h.scratch_cap.toNat)
    (ha : a.toNat < 2 * h.cur_vars.toNat) (hb : b.toNat < 2 * h.cur_vars.toNat)
    (hc : c.toNat < 2 * h.cur_vars.toNat) (hd : d.toNat < 2 * h.cur_vars.toNat)
    (hdef : XorListGateDef (cnfOfClauses F_cur) (litNeg a.toNat) [b.toNat, c.toNat, d.toNat])
    (hpres : ∀ idx < g_len.toNat, scr[idx]? = scr0[idx]?)
    (hpres_hi : ∀ idx, g_cap.toNat ≤ idx → scr[idx]? = scr0[idx]?)
    (hseq : CongGateSeqOk maxA F_cur h.cur_vars.toNat scr (g_len.toNat + off) 0)
    (hm : (array (t := i32) h.scratch_buf scr ⋆ R) m)
    (hK : ∀ scr' m',
      (g + 5#64).toNat = g_len.toNat + (off + 5) →
      scr'.length = h.scratch_cap.toNat →
      (∀ idx < g_len.toNat, scr'[idx]? = scr0[idx]?) →
      (∀ idx, g_cap.toNat ≤ idx → scr'[idx]? = scr0[idx]?) →
      CongGateSeqOk maxA F_cur h.cur_vars.toNat scr' (g_len.toNat + (off + 5)) 0 →
      (array (t := i32) h.scratch_buf scr' ⋆ R) m' →
      wp Γ Q X (K (g + 5#64, ())) m') :
    wp Γ Q X (.call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64])
      "kissat_congruence_emit_xor4"
      (.var h.scratch_buf, .var g, .var a, .var b, .var c, .var d, ()) K) m := by
  have hg_off5 : g.toNat + 5 ≤ h.scratch_cap.toNat := by
    rw [hg_eq, Nat.add_assoc]
    exact Nat.le_trans (exk_add_le_of_add_le hoff hg20) hcap
  have hg5 : (g + 5#64).toNat = g_len.toNat + (off + 5) := by
    rw [exk_bv64_add_c (by decide) (exk_sc_lt64 hg_off5 hsc), hg_eq, Nat.add_assoc]
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hEmitXor4
  refine ⟨maxA, F_cur, h.cur_vars.toNat, scr, R, hmax3, hmax64, ha, hb, hc, hd, hcv,
    hscrl.symm ▸ hg_off5, hscrl.symm ▸ Nat.lt_trans hsc (by decide), hdef, hg_eq.symm ▸ hseq, hm,
    fun scr' m' hl' hp_lo hp_hi hseq' hm' => ?_⟩
  refine hK scr' m' hg5 (hl'.trans hscrl)
    (fun idx hidx => (hp_lo idx (hg_eq.symm ▸ Nat.lt_of_lt_of_le hidx (Nat.le_add_right _ _))).trans
      (hpres idx hidx))
    (fun idx hidx => (hp_hi idx (by
      rw [hg_eq, Nat.add_assoc]
      exact Nat.le_trans (exk_add_le_of_add_le hoff hg20) hidx)).trans (hpres_hi idx hidx))
    (by rw [hg_eq, Nat.add_assoc] at hseq'; exact hseq') hm'

private theorem exk_k4_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    (hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs4 : ArrVals}
    {hp g_len g_cap : BitVec 64} {k : BitVec 32} {R : Mem 64 → Prop} {m : Mem 64}
    (hmax4 : 4 ≤ maxA) (hmax64 : maxA ≤ congAndArityMax) (hsc : h.scratch_cap.toNat < 2 ^ 28)
    (hlen4 : ArrLensOk h congExtractXorKArrs vs4)
    (hfr4 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → vs4.get t = vs.get t)
    (hmk4 : CongLitMarksClear h.max_vars.toNat vs4.lit_mark)
    (hk4 : k.toNat = 4) (hcv : 3 ≤ h.cur_vars.toNat)
    (hg20 : g_len.toNat + 20 ≤ g_cap.toNat) (hcap : g_cap.toNat ≤ h.scratch_cap.toNat)
    (h4_ws2 : 4 ≤ vs.work_stk2.length)
    (hws2_lt : ∀ j < k.toNat, (vs.work_stk2[j]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)
    (hodd : ∀ α : Nat → Bool, (cnfOfClauses F_cur).Sat α →
      xorEvalList α ((List.range k.toNat).map fun j => (vs.work_stk2[j]?.getD 0#32).toNat) =
        true)
    (hseq0 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs.scratch_buf g_len.toNat 0)
    (hm : (Eq (h.At hp) ⋆ ArrSet h congExtractXorKArrs vs4 ⋆ R) m)
    (hQ : ExkPost maxA F_cur hp g_len g_cap h vs R Q) :
    wp Γ Q X
      (.let_ (Op.mk (.sext 32 64) (.imm 0, ())) fun p =>
       .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var h.work_stk2, .var p.fst, ())) fun p =>
       .load i32 (.var p.fst) fun ld =>
       .let_ (Op.mk (.sext 32 64) (.imm 1, ())) fun p =>
       .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var h.work_stk2, .var p.fst, ())) fun p =>
       .load i32 (.var p.fst) fun ld_1 =>
       .let_ (Op.mk (.sext 32 64) (.imm 2, ())) fun p =>
       .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var h.work_stk2, .var p.fst, ())) fun p =>
       .load i32 (.var p.fst) fun ld_2 =>
       .let_ (Op.mk (.sext 32 64) (.imm 3, ())) fun p =>
       .let_ (Op.mk (.mul i64) (.var p.fst, .imm 4, ())) fun p =>
       .let_ (Op.mk (.add i64) (.var h.work_stk2, .var p.fst, ())) fun p =>
       .load i32 (.var p.fst) fun ld_3 =>
       .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64]) "kissat_congruence_emit_xor4"
         (.var h.scratch_buf, .var g_len, .var ld, .var ld_1, .var ld_2, .var ld_3, ()) fun p1 =>
       .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64]) "kissat_congruence_emit_xor4"
         (.var h.scratch_buf, .var p1.fst, .var ld_1, .var ld, .var ld_2, .var ld_3, ()) fun p2 =>
       .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64]) "kissat_congruence_emit_xor4"
         (.var h.scratch_buf, .var p2.fst, .var ld_2, .var ld, .var ld_1, .var ld_3, ()) fun p3 =>
       .call (as := [i64, i64, i32, i32, i32, i32]) (bs := [i64]) "kissat_congruence_emit_xor4"
         (.var h.scratch_buf, .var p3.fst, .var ld_3, .var ld, .var ld_1, .var ld_2, ()) fun p4 =>
       .ret (.var p4.fst, ())) m := by
  have hws24 : vs4.work_stk2 = vs.work_stk2 := hfr4 .work_stk2 (by decide) (by decide)
  have hscr4 : vs4.scratch_buf = vs.scratch_buf := hfr4 .scratch_buf (by decide) (by decide)
  have hscrl4 : vs4.scratch_buf.length = h.scratch_cap.toNat := hlen4 .scratch_buf (by decide)
  have hmax3 : 3 ≤ maxA := Nat.le_trans (by decide) hmax4
  have hm_ws2 := exk_sep_pull2 (hws24 ▸ exk_carve_ws2 h vs4 ▸ hm)
  have hm_scr := exk_sep_pull2 (exk_carve_scr h vs4 ▸ hm)
  have hgates := xorK_k4_gates hk4 hws2_lt h4_ws2 hodd
  have hl0 := hgates.1.1; have hl1 := hgates.1.2.1
  have hl2 := hgates.1.2.2.1; have hl3 := hgates.1.2.2.2
  refine exk_ld32_sext_imm (c := 0) (by decide) (Nat.lt_of_lt_of_le (by decide) h4_ws2) hm_ws2 <|
    exk_ld32_sext_imm (c := 1) (by decide) (Nat.lt_of_lt_of_le (by decide) h4_ws2) hm_ws2 <|
    exk_ld32_sext_imm (c := 2) (by decide) (Nat.lt_of_lt_of_le (by decide) h4_ws2) hm_ws2 <|
    exk_ld32_sext_imm (c := 3) (by decide) (Nat.lt_of_lt_of_le (by decide) h4_ws2) hm_ws2 <|
    exk_call_emit_xor4 hEmitXor4 (scr0 := vs.scratch_buf) (off := 0) hmax3 hmax64 hcv hg20 hcap hsc
      (by decide) rfl hscrl4 hl0 hl1 hl2 hl3 hgates.2.1 (fun _ _ => by rw [hscr4])
      (fun _ _ => by rw [hscr4]) (by rwa [hscr4]) hm_scr fun scr1 m1 hg5 hl1' hp1 hp1_hi hs1 hm1 =>
    exk_call_emit_xor4 hEmitXor4 (scr0 := vs.scratch_buf) (off := 5) hmax3 hmax64 hcv hg20 hcap hsc
      (by decide) hg5 hl1' hl1 hl0 hl2 hl3 hgates.2.2.1 hp1 hp1_hi hs1 hm1
      fun scr2 m2 hg10 hl2' hp2 hp2_hi hs2 hm2 =>
    exk_call_emit_xor4 hEmitXor4 (scr0 := vs.scratch_buf) (off := 10) hmax3 hmax64 hcv hg20 hcap hsc
      (by decide) hg10 hl2' hl2 hl0 hl1 hl3 hgates.2.2.2.1 hp2 hp2_hi hs2 hm2
      fun scr3 m3 hg15 hl3' hp3 hp3_hi hs3 hm3 =>
    exk_call_emit_xor4 hEmitXor4 (scr0 := vs.scratch_buf) (off := 15) hmax3 hmax64 hcv hg20 hcap hsc
      (by decide) hg15 hl3' hl3 hl0 hl1 hl2 hgates.2.2.2.2 hp3 hp3_hi hs3 hm3
      fun scr4 m4 hg20' hl4' hp4 hp4_hi hs4 hm4 => head_wp_ret rfl ?_
  have hcongr : ArrSet h congExtractXorKArrs (vs4.set .scratch_buf scr4) =
      ArrSet h congExtractXorKArrs
        (((vs.set .tmp_lits vs4.tmp_lits).set .lit_mark vs4.lit_mark).set .scratch_buf scr4) :=
    exk_arrs_congr_tmp_lm_scr rfl rfl rfl fun t h1 h2 h3 =>
      (ArrVals.get_set_ne_get vs4 h3 scr4).trans (hfr4 t h1 h2)
  refine hQ (g_len + 5#64 + 5#64 + 5#64 + 5#64) vs4.tmp_lits vs4.lit_mark scr4 m4
    (hlen4 .tmp_lits (by decide)) (hlen4 .lit_mark (by decide)) hl4' hmk4
    (hg20' ▸ Nat.le_add_right _ _) (hg20' ▸ hg20) hp4 hp4_hi (hg20' ▸ hs4) ?_
  rw [← hcongr, exk_carve_scr h (vs4.set .scratch_buf scr4)]; exact exk_sep_pull2_back hm4

private theorem exk_p4b_step_cov {h : FullHdr} {vs vs4 : ArrVals} {k mask q : BitVec 32}
    {tmp_q : List (BitVec 32)}
    (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat) (hws24 : vs4.work_stk2 = vs.work_stk2)
    (hq_lt : q.toNat < k.toNat)
    (hcov_q : ∀ r < q.toNat, (tmp_q[r]?.getD 0#32).toNat =
      ((vs.work_stk2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1)))
    (hq_ws2 : q.toNat < vs4.work_stk2.length) (hq_tmp : q.toNat < tmp_q.length) :
    let val := vs4.work_stk2[q.toNat]'hq_ws2 ^^^ ((mask >>> (q.toNat % 32)) &&& 1#32)
    (q + 1#32).toNat = q.toNat + 1 ∧
    ∀ r < (q + 1#32).toNat, ((tmp_q.set q.toNat val)[r]?.getD 0#32).toNat =
      ((vs.work_stk2[r]?.getD 0#32).toNat ^^^ ((mask.toNat >>> r) &&& 1)) := by
  have hq1 : (q + 1#32).toNat = q.toNat + 1 := exk_bv32_succ_lt hq_lt (exk_k5_lt32 hk5)
  have hws_q : vs4.work_stk2[q.toNat]'hq_ws2 = vs.work_stk2[q.toNat]?.getD 0#32 := by
    rw [← Option.some_inj, ← List.getElem?_eq_getElem hq_ws2, hws24,
      List.getElem?_eq_getElem (hws2l ▸ exk_lt_2mv hq_lt hkcv hcv_le), Option.getD_some]
  have hval_eq : (vs4.work_stk2[q.toNat]'hq_ws2 ^^^
      ((mask >>> (q.toNat % 32)) &&& 1#32)).toNat =
      (vs.work_stk2[q.toNat]?.getD 0#32).toNat ^^^ ((mask.toNat >>> q.toNat) &&& 1) := by
    rw [hws_q, BitVec.toNat_xor, BitVec.toNat_and, BitVec.toNat_ushiftRight,
      show (1#32 : BitVec 32).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hq_lt (Nat.le_trans hk5 (by decide)))]
  have hq_tmp' : (q.setWidth 64).toNat < tmp_q.length := by rw [cg_bv_zext32_toNat]; exact hq_tmp
  have hstep := xorK_tmp_set_step hq_tmp' hval_eq hcov_q
  rw [cg_bv_zext32_toNat] at hstep
  exact ⟨hq1, hq1 ▸ hstep⟩

private theorem exk_p4b_to_hck {hp : BitVec 64} {h : FullHdr} {vs4 : ArrVals}
    {tmp_q : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array (t := i32) h.tmp_lits tmp_q ⋆ (array (t := i32) h.work_stk2 vs4.work_stk2 ⋆
      (Eq (h.At hp) ⋆ ((ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
        ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
          (· ∉ [.work_stk2])) vs4) ⋆ R)))) m) :
    (array (t := i32) h.tmp_lits tmp_q ⋆ (Eq (h.At hp) ⋆
      (ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
        (ArrSet h (congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)) vs4 ⋆ R)))) m := by
  rw [← exk_merge_ws2_rest h vs4]
  have h1 : ∀ {T W H A B R : Mem 64 → Prop} {m : Mem 64},
      (T ⋆ (W ⋆ (H ⋆ ((A ⋆ B) ⋆ R)))) m → (T ⋆ (H ⋆ (A ⋆ ((W ⋆ B) ⋆ R)))) m := by
    intro T W H A B R m h
    rw [sep_assoc A B R, exk_sep_swap2_eq W H, exk_sep_swap2_eq W A, ← sep_assoc W B R] at h
    exact h
  exact h1 hm

private theorem exk_p5a_step_inv {hp : BitVec 64} {h : FullHdr} {vs vs5 : ArrVals}
    {scr_h : List (BitVec 32)} {k i cnt j : BitVec 32} {tmp_j : List (BitVec 32)}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hk5 : k.toNat ≤ 5) (hkcv : k.toNat ≤ h.cur_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat) (hws25 : vs5.work_stk2 = vs.work_stk2)
    (hi_lt : i.toNat < k.toNat) (hj_lt : j.toNat < k.toNat)
    (hgt : i.toNat < j.toNat → cnt.toNat = j.toNat - 1)
    (hle : j.toNat ≤ i.toNat → cnt.toNat = j.toNat)
    (htmpl_j : tmp_j.length = h.max_vars.toNat)
    (hperm_j : ((List.range cnt.toNat).map fun q => tmp_j[q]?.getD 0#32).Perm
      (((List.range j.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32))
    (hne : j.toNat ≠ i.toNat) (hcnt_tmp : cnt.toNat < tmp_j.length)
    (hj_ws2 : j.toNat < vs5.work_stk2.length)
    (hm : (array (t := i32) h.tmp_lits
      (tmp_j.set cnt.toNat (vs5.work_stk2[j.toNat]'hj_ws2 &&& ~~~1#32)) ⋆
      (array (t := i32) h.scratch_buf scr_h ⋆ ExkP5Tail hp h vs5 R)) m) :
    ExkPhase5aInv hp h vs vs5 scr_h k i R (cnt + 1#32) (j + 1#32) m := by
  have hj1 : (j + 1#32).toNat = j.toNat + 1 := exk_bv32_succ_lt hj_lt (exk_k5_lt32 hk5)
  have hcnt_lt := exk_cnt_lt_km1 hi_lt hj_lt hne hgt hle
  have hcnt_le_j : cnt.toNat ≤ j.toNat := by
    by_cases hji : j.toNat ≤ i.toNat
    · exact Nat.le_of_eq (hle hji)
    · rw [hgt (Nat.lt_of_not_le hji)]; exact Nat.sub_le _ _
  have hcnt1 : (cnt + 1#32).toNat = cnt.toNat + 1 :=
    exk_bv32_succ_lt hcnt_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (exk_k5_lt32 hk5))
  have hj_ws2_n : j.toNat < vs.work_stk2.length := hws2l ▸ exk_lt_2mv hj_lt hkcv hcv_le
  have hws_j := exk_getElem_congr_eq hws25 hj_ws2 hj_ws2_n
  refine ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt,
    hcnt1 ▸ hj1 ▸ Nat.succ_le_succ hcnt_le_j, hcnt1 ▸ Nat.succ_le_of_lt hcnt_lt,
    fun h => by
      rw [hcnt1, hj1, Nat.add_sub_cancel]; rw [hj1] at h
      have hij : i.toNat < j.toNat := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hne.symm
      rw [hgt hij, Nat.sub_add_cancel (Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) hij))],
    fun h => by
      rw [hcnt1, hj1]; rw [hj1] at h; exact congrArg (· + 1) (hle (Nat.le_of_succ_le h)),
    _, List.length_set.trans htmpl_j, ?_, hm⟩
  rw [hcnt1, hj1, hws_j]
  exact xorK_perm_set_step (cnt := cnt.toNat) (j := j.toNat) (i := i.toNat)
    hcnt_tmp hj_ws2_n hperm_j hne

private theorem exk_p5b_step_bounds {k q i : BitVec 32} {g_len g_cap cur_g : BitVec 64}
    {tmp_s tmp_j scr_q scr_h : List (BitVec 32)} {scratch_cap max_vars : Nat}
    (hk3 : 3 ≤ k.toNat) (hk5 : k.toNat ≤ 5) (hk_mv : k.toNat ≤ max_vars)
    (hi_lt : i.toNat < k.toNat) (hcg_eq : cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1))
    (hcap_k : g_len.toNat + k.toNat * (k.toNat + 1) ≤ g_cap.toNat)
    (hg_cap : g_cap.toNat ≤ scratch_cap) (hsc : scratch_cap < 2 ^ 28)
    (htmpl_j : tmp_j.length = max_vars) (htmpl_s : tmp_s.length = tmp_j.length)
    (hq_lt : q.toNat < k.toNat - 1) (hscrl_q : scr_q.length = scratch_cap)
    (hpres_q : ∀ idx < cur_g.toNat + 2, scr_q[idx]? = scr_h[idx]?)
    (hpres_q_hi : ∀ idx, g_cap.toNat ≤ idx → scr_q[idx]? = scr_h[idx]?)
    (hcov_q : ∀ r < q.toNat, scr_q[cur_g.toNat + 2 + r]? = tmp_s[r]?) :
    ∃ hq_nat : q.toNat < tmp_s.length,
      (cur_g + 2#64 + q.setWidth 64).toNat < scr_q.length ∧
      (q + 1#32).toNat = q.toNat + 1 ∧
      (∀ idx < cur_g.toNat + 2,
        (scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat (tmp_s[q.toNat]'hq_nat))[idx]? =
          scr_h[idx]?) ∧
      (∀ idx, g_cap.toNat ≤ idx →
        (scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat (tmp_s[q.toNat]'hq_nat))[idx]? =
          scr_h[idx]?) ∧
      (∀ r < (q + 1#32).toNat,
        (scr_q.set (cur_g + 2#64 + q.setWidth 64).toNat
          (tmp_s[q.toNat]'hq_nat))[cur_g.toNat + 2 + r]? = tmp_s[r]?) := by
  have hq_nat : q.toNat < tmp_s.length := by
    rw [htmpl_s, htmpl_j]
    exact Nat.lt_of_lt_of_le hq_lt (Nat.le_trans (Nat.sub_le _ _) hk_mv)
  have hq_tmp : (q.setWidth 64).toNat < tmp_s.length := by rw [cg_bv_zext32_toNat]; exact hq_nat
  have hcg_k1_cap : cur_g.toNat + 2 + (k.toNat - 1) ≤ g_cap.toNat :=
    (exk_cg_add2_km1 (Nat.le_trans (by decide) hk3)).symm ▸ exk_cg_step_le hi_lt hcg_eq hcap_k
  have hcg2q_lt_cap : cur_g.toNat + 2 + q.toNat < g_cap.toNat :=
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left hq_lt (cur_g.toNat + 2)) hcg_k1_cap
  have hcg2_lt64 : cur_g.toNat + 2 < 2 ^ 64 :=
    exk_sc_lt64 (Nat.le_trans (Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_right _ _)
      hcg2q_lt_cap)) hg_cap) hsc
  have hcg_add : (cur_g + 2#64 + q.setWidth 64).toNat = cur_g.toNat + 2 + q.toNat := by
    have h2 : (cur_g + 2#64).toNat = cur_g.toNat + 2 := exk_bv64_add_c (by decide) hcg2_lt64
    rw [BitVec.toNat_add, h2, cg_bv_zext32_toNat,
      Nat.mod_eq_of_lt (exk_sc_lt64 (Nat.le_trans (Nat.le_of_lt hcg2q_lt_cap) hg_cap) hsc)]
  have hq1 : (q + 1#32).toNat = q.toNat + 1 :=
    exk_bv32_succ_lt hq_lt (Nat.lt_of_le_of_lt (Nat.sub_le _ _) (exk_k5_lt32 hk5))
  have hq_scr : (cur_g + 2#64 + q.setWidth 64).toNat < scr_q.length := by
    rw [hcg_add, hscrl_q]; exact Nat.lt_of_lt_of_le hcg2q_lt_cap hg_cap
  have hq_eq : tmp_s[(q.setWidth 64).toNat]'hq_tmp = tmp_s[q.toNat]'hq_nat :=
    wt_list_getElem_congr hq_tmp (cg_bv_zext32_toNat q)
  have hstep := xorK_k35_q_step hq_tmp hq_nat hq_scr hcg_add hq_lt hcg_k1_cap
    hpres_q hpres_q_hi hcov_q
  exact ⟨hq_nat, hq_scr, hq1, hq_eq ▸ hstep.1, hq_eq ▸ hstep.2.1, hq1 ▸ hq_eq ▸ hstep.2.2⟩

private theorem exk_p5_sort_copy_wp {Γ : Env} {Q : Post [i64]} {X : XPost}
    {J5 : Cont [i64, i32]} (hSort : Γ.Has "kissat_sort_u32" sortU32Spec)
    {maxA : Nat} {F_cur : List (List Nat)} {h : FullHdr} {vs vs5 : ArrVals}
    {hp g_len g_cap cur_g : BitVec 64} {k neg_p i : BitVec 32}
    {tmp_j : List (BitVec 32)} {R : Mem 64 → Prop} {m5a : Mem 64}
    (hc : ExkP5Ctx maxA F_cur h vs g_len g_cap k neg_p)
    (hi_lt : i.toNat < k.toNat) (hcg_eq : cur_g.toNat = g_len.toNat + i.toNat * (k.toNat + 1))
    (hscr5l : vs5.scratch_buf.length = h.scratch_cap.toNat)
    (htmpl_j : tmp_j.length = h.max_vars.toNat)
    (hl5 : ArrLensOk h congExtractXorKArrs vs5)
    (hfr5 : ∀ t, t ≠ .tmp_lits → t ≠ .lit_mark → t ≠ .scratch_buf → vs5.get t = vs.get t)
    (hmk5 : CongLitMarksClear h.max_vars.toNat vs5.lit_mark)
    (hws25 : vs5.work_stk2 = vs.work_stk2)
    (hi_ws2 : (i.setWidth 64).toNat < vs5.work_stk2.length)
    (hpres5 : ∀ idx < g_len.toNat, vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hpres5_hi : ∀ idx, g_cap.toNat ≤ idx → vs5.scratch_buf[idx]? = vs.scratch_buf[idx]?)
    (hseq5 : CongGateSeqOk maxA F_cur h.cur_vars.toNat vs5.scratch_buf cur_g.toNat 0)
    (hkm1 : (k - 1#32).toNat = k.toNat - 1) (hk1_len : (k - 1#32).toNat ≤ tmp_j.length)
    (hperm_j : List.Perm ((List.range (k.toNat - 1)).map fun q => tmp_j[q]?.getD 0#32)
      (((List.range k.toNat).filter (· ≠ i.toNat)).map fun q =>
        vs.work_stk2[q]?.getD 0#32 &&& ~~~1#32))
    (hm5a : (array (t := i32) h.tmp_lits tmp_j ⋆
      (array (t := i32) h.scratch_buf
        ((vs5.scratch_buf.set cur_g.toNat
          ((vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
            (1#32 ^^^ (neg_p &&& 1#32)))).set
          (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32))) ⋆
        ExkP5Tail hp h vs5 R)) m5a)
    (ih5 : ∀ (st' : BitVec 64 × BitVec 32) (m' : Mem 64),
      k.toNat - st'.2.toNat < k.toNat - i.toNat →
      ExkPhase5Inv maxA hp h vs F_cur k g_len g_cap R st'.1 st'.2 m' →
      J5 (st'.1, st'.2, ()) m') :
    wp Γ Q X
      (.call (as := [i64, i32]) (bs := []) "kissat_sort_u32"
        (.var h.tmp_lits, .var (k - 1#32), ()) fun _ =>
        .group (sig := [[i32]]) (fun Js => Blocks.cons (fun p =>
          .let_ (Op.mk (.cmp .ult i32 .bool rfl) (.var p.fst, .var (k - 1#32), ())) fun p_1 =>
          .jnz (.var p_1.fst)
            (.let_ (Op.mk (.add i64) (.var cur_g, .imm 2, ())) fun p_2 =>
             .let_ (Op.mk (.zext 32 64) (.var p.fst, ())) fun p_3 =>
             .let_ (Op.mk (.add i64) (.var p_2.fst, .var p_3.fst, ())) fun p_4 =>
             .let_ (Op.mk (.mul i64) (.var p_4.fst, .imm 4, ())) fun p_5 =>
             .let_ (Op.mk (.add i64) (.var h.scratch_buf, .var p_5.fst, ())) fun p_6 =>
             .let_ (Op.mk (.zext 32 64) (.var p.fst, ())) fun p_7 =>
             .let_ (Op.mk (.mul i64) (.var p_7.fst, .imm 4, ())) fun p_8 =>
             .let_ (Op.mk (.add i64) (.var h.tmp_lits, .var p_8.fst, ())) fun p_9 =>
             .load i32 (.var p_9.fst) fun ld =>
             .store (.var ld) (.var p_6.fst)
               (.let_ (Op.mk (.add i32) (.var p.fst, .imm 1, ())) fun p =>
                .jump Js.fst (.var p.fst, ())))
            (.let_ (Op.mk (.add i64) (.var cur_g, .imm 2, ())) fun p =>
             .let_ (Op.mk (.zext 32 64) (.var (k - 1#32), ())) fun p_2 =>
             .let_ (Op.mk (.add i64) (.var p.fst, .var p_2.fst, ())) fun p =>
             .let_ (Op.mk (.add i32) (.var i, .imm 1, ())) fun p_3 =>
             .jump J5 (.var p.fst, .var p_3.fst, ()))) .nil)
          fun Js => .jump Js.fst (.imm 0, ())) m5a := by
  let lhs := (vs5.work_stk2[(i.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
    (1#32 ^^^ (neg_p &&& 1#32))
  let scr_h := (vs5.scratch_buf.set cur_g.toNat lhs).set
    (cur_g + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32))
  refine wp_call_of_spec _ _ ?_; dsimp only [vals, Arg.val]; apply hSort
  refine ⟨tmp_j, (array (t := i32) h.scratch_buf scr_h ⋆ ExkP5Tail hp h vs5 R),
    hk1_len, hm5a, fun tmp_s m5b htmpl_s hperm_s _ hm5b => ?_⟩
  refine wp_while_state1 (t := i32) (α := BitVec 32) (fun q => q)
    (fun q => k.toNat - 1 - q.toNat)
    (fun q m5c => ExkPhase5bInv hp h vs5 g_cap cur_g k scr_h tmp_s R q m5c)
    (fun _ hJ5b =>
      hJ5b 0#32 m5b ⟨Nat.zero_le _, scr_h, (List.length_set.trans List.length_set).trans hscr5l,
        fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _), hm5b⟩)
    (fun _ q m5c h5b ih5b => ?_)
  obtain ⟨scr_q, hsc⟩ := h5b.2
  refine exk_jnz_ult (fun hq_raw => ?_) (fun hq_ge => ?_)
  · have hq_lt : q.toNat < k.toNat - 1 := hkm1 ▸ hq_raw
    obtain ⟨hq_nat, hst⟩ := exk_p5b_step_bounds hc.2.1 hc.2.2.1
      (Nat.le_trans hc.2.2.2.1 hc.2.2.2.2.1) hi_lt hcg_eq hc.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.1 htmpl_j htmpl_s hq_lt hsc.1
      hsc.2.1 hsc.2.2.1 hsc.2.2.2.1
    exact exk_p5b_step_wp hq_nat hst.1 hsc.2.2.2.2 fun m hm =>
      ih5b (q + 1#32) m (hst.2.1 ▸ exk_sub_succ_lt hq_lt)
        ⟨hst.2.1 ▸ Nat.succ_le_of_lt hq_lt, _, List.length_set.trans hsc.1,
          hst.2.2.1, hst.2.2.2.1, hst.2.2.2.2, hm⟩
  · have hi1 : (i + 1#32).toNat = i.toNat + 1 := exk_bv32_succ_lt hi_lt (exk_k5_lt32 hc.2.2.1)
    have hwi := exk_getElem_congr_eq hws25 hi_ws2 (hws25 ▸ hi_ws2)
    have hpost := xorK_k35_post_ok (hmw := rfl)
      hc.1 hc.2.1 hc.2.2.1 hc.2.2.2.1 hi_lt hcg_eq hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.1
      hc.2.2.2.2.2.2.2.2.2.1 hscr5l hsc.1 htmpl_j htmpl_s
      (exk_km1_le_mv hc.2.2.2.1 hc.2.2.2.2.1) (by rwa [← hws25])
      (hc.2.2.2.2.2.2.2.2.2.2.1 ▸ exk_le_2mv hc.2.2.2.1 hc.2.2.2.2.1)
      hc.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2.2.2
      (by dsimp only [lhs]; rw [hwi]) hpres5 hpres5_hi hseq5 hsc.2.1 hsc.2.2.1
      (Nat.not_lt_of_ge hq_ge) h5b.1 hsc.2.2.2.1 hperm_s hperm_j
    let vs_next := (vs5.set .tmp_lits tmp_s).set .scratch_buf scr_q
    exact exk_p5_exit_step_wp <|
      ih5 (cur_g + 2#64 + (k - 1#32).setWidth 64, i + 1#32) m5c (hi1 ▸ exk_sub_succ_lt hi_lt)
        ⟨hi1 ▸ Nat.succ_le_of_lt hi_lt, hi1 ▸ hpost.1, vs_next,
          arrLensOk_set (arrLensOk_set hl5 .tmp_lits tmp_s (htmpl_s.trans htmpl_j))
            .scratch_buf scr_q hsc.1,
          fun t h1 h2 h3 => (ArrVals.get_set_ne_get _ h3 scr_q).trans
            ((ArrVals.get_set_ne_get vs5 h1 tmp_s).trans (hfr5 t h1 h2 h3)),
          hmk5, hpost.2.1, hpost.2.2.1, hpost.2.2.2, exk_p5_pack hsc.2.2.2.2⟩

/-! ## 4. Main WP Proof -/

/-- FrameCalc WP proof of `kissat_congruence_extract_xor_k`. -/
public theorem kissat_congruence_extract_xor_k_wp (Γ : Env)
    (hHasClK : Γ.Has "kissat_congruence_has_clause_k" congHasClauseKSpec)
    (hEmitXor4 : Γ.Has "kissat_congruence_emit_xor4" congEmitXor4Spec)
    (hSort : Γ.Has "kissat_sort_u32" sortU32Spec) :
    ∀ args m Q X, congExtractXorKSpec args m Q X →
      Func.wp Γ kissat_congruence_extract_xor_k_body args m Q X := by
  rintro ⟨hp, k_neg, g_len, g_cap, ht_off, ht_sz, ⟨⟩⟩ m0 Q X hSpec
  dsimp only [congExtractXorKSpec] at hSpec
  obtain ⟨maxA, F0, F_cur, h, vs, R, hmax4, hmax64, hwb, hcb, hlen, har, hnd, hwt,
    hvdom, hvf, hext, hmk, hcl0, hk3, hk5, hkcv, hg_le, hg_cap, hht, hseq0,
    hws2_lt, hnp_par, hent0, hm0, hQ⟩ := hSpec
  have hmx : h.max_vars.toNat < 2 * 2 ^ 28 := hwb.max_vars_lt
  have hsc : h.scratch_cap.toNat < 2 ^ 28 := hcb.scratch_cap_lt
  have hcv_le := hwb.cur_vars_le
  have hwvl : vs.watch_vec.length = 4 * h.max_vars.toNat := hlen .watch_vec (by decide)
  have hws1l : vs.work_stk1.length = 2 * h.max_vars.toNat := hlen .work_stk1 (by decide)
  have hws2l : vs.work_stk2.length = 2 * h.max_vars.toNat := hlen .work_stk2 (by decide)
  have hscrl : vs.scratch_buf.length = h.scratch_cap.toNat := hlen .scratch_buf (by decide)
  have htrjl : vs.tarjan_reach.length = 2 * h.max_vars.toNat := hlen .tarjan_reach (by decide)
  have hm0_ws2 := exk_sep_pull2 (exk_carve_ws2 h vs ▸ hm0)
  have hNoop : Q (g_len, ()) m0 :=
    exk_ret_noop hscrl hg_le hseq0 hlen (fun _ _ _ => rfl) hmk hm0 hQ
  change wp Γ Q X (kissat_congruence_extract_xor_k_body Val Cont
    (hp, k_neg, g_len, g_cap, ht_off, ht_sz, ())) m0
  refine exk_prologue_wp hk5 hg_le hg_cap hsc (exk_sep_l2r hm0) hNoop fun hcap_k => ?_
  let k : BitVec 32 := k_neg.setWidth 32
  let neg_p : BitVec 32 := (k_neg >>> 32).setWidth 32
  -- Phase 1: compute max literal and check distinct variables
  refine wp_while_state_pure (α := BitVec 32 × BitVec 32) (fun st => (st.1, st.2, ()))
    (fun st => k.toNat - st.2.toNat)
    (fun st => st.2.toNat ≤ k.toNat ∧
      ∀ a b, a < b → b < st.2.toNat →
        (vs.work_stk2[a]?.getD 0#32).toNat / 2 ≠ (vs.work_stk2[b]?.getD 0#32).toNat / 2)
    (fun _ hJl => hJl (0#32, 0#32) ⟨Nat.zero_le _, fun _ _ _ hb => absurd hb (Nat.not_lt_zero _)⟩)
    (fun _ st hst ihl => ?_)
  refine exk_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
  · have hi_ws2_n : st.2.toNat < vs.work_stk2.length := hws2l ▸ exk_lt_2mv hi_lt hkcv hcv_le
    have hi_ws2 : (st.2.setWidth 64).toNat < vs.work_stk2.length := by
      rw [cg_bv_zext32_toNat]; exact hi_ws2_n
    have hli_eq : vs.work_stk2[st.2.toNat]'hi_ws2_n =
        vs.work_stk2[(st.2.setWidth 64).toNat]'hi_ws2 :=
      wt_list_getElem_congr hi_ws2_n (cg_bv_zext32_toNat st.2).symm
    let li := vs.work_stk2[st.2.toNat]'hi_ws2_n
    have hi1 : (st.2 + 1#32).toNat = st.2.toNat + 1 := exk_bv32_succ_lt hi_lt (exk_k5_lt32 hk5)
    refine exk_ld32_zext hi_ws2_n hm0_ws2 <|
      wp_join_state_pure (ts := [i32]) (α := BitVec 32) (fun nmx => (nmx, ())) (fun _ => True)
        (fun _ next_mx _ => ?_)
        (fun _ hJ1 => exk_jnz_ugt (fun _ => hJ1 li trivial) (fun _ => hJ1 st.1 trivial))
    refine wp_while_state_pure (α := BitVec 32) (fun j => (j, ())) (fun j => st.2.toNat - j.toNat)
      (fun j => j.toNat ≤ st.2.toNat ∧
        ∀ a < j.toNat, (vs.work_stk2[a]?.getD 0#32).toNat / 2 ≠ li.toNat / 2)
      (fun _ hJ2 => hJ2 0#32 ⟨Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _)⟩)
      (fun _ j hj ihj => ?_)
    refine exk_jnz_ult (fun hj_lt => ?_) (fun hj_ge => ?_)
    · have hj_ws2_n : j.toNat < vs.work_stk2.length :=
        hws2l ▸ exk_lt_2mv (Nat.lt_trans hj_lt hi_lt) hkcv hcv_le
      have hj_ws2 : (j.setWidth 64).toNat < vs.work_stk2.length := by
        rw [cg_bv_zext32_toNat]; exact hj_ws2_n
      have hlj_eq : vs.work_stk2[j.toNat]'hj_ws2_n = vs.work_stk2[(j.setWidth 64).toNat]'hj_ws2 :=
        wt_list_getElem_congr hj_ws2_n (cg_bv_zext32_toNat j).symm
      have hj1 : (j + 1#32).toNat = j.toNat + 1 :=
        exk_bv32_succ_lt (Nat.lt_trans hj_lt hi_lt) (exk_k5_lt32 hk5)
      refine exk_ld32_zext hj_ws2_n hm0_ws2 <|
        head_wp_lshr_imm (c := 1) rfl (by decide) <| head_wp_lshr_imm (c := 1) rfl (by decide) <|
        exk_jnz_eq (fun _ => head_wp_ret rfl hNoop) fun hne => head_wp_add rfl rfl <|
        ihj (j + 1#32) (hj1 ▸ exk_sub_succ_lt hj_lt)
          ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt,
            hj1 ▸ xorK_distinct_j_step hj_ws2 hj_ws2_n hj.2 (hlj_eq ▸ hne)⟩
    · have hj_eq : j.toNat = st.2.toNat := exk_eq_of_le_not_lt hj.1 (Nat.not_lt_of_ge hj_ge)
      refine head_wp_add rfl rfl <|
        ihl (next_mx, st.2 + 1#32) (hi1 ▸ exk_sub_succ_lt hi_lt)
          ⟨hi1 ▸ Nat.succ_le_of_lt hi_lt,
            hi1 ▸ xorK_distinct_i_step hi_ws2 hi_ws2_n hst.2
              (fun a ha => hli_eq ▸ hj.2 a (hj_eq.symm ▸ ha))⟩
  · have hi_eq : st.2.toNat = k.toNat := exk_eq_of_le_not_lt hst.1 (Nat.not_lt_of_ge hi_ge)
    have hws2_nodup : ∀ a b, a < b → b < k.toNat → (vs.work_stk2[a]?.getD 0#32).toNat / 2 ≠
        (vs.work_stk2[b]?.getD 0#32).toNat / 2 := hi_eq ▸ hst.2
    -- Phase 2: parity / max-literal polarity check
    refine wp_while_state_pure (α := BitVec 32) (fun i2 => (i2, ())) (fun i2 => k.toNat - i2.toNat)
      (fun i2 => i2.toNat ≤ k.toNat) (fun _ hJ2 => hJ2 0#32 (Nat.zero_le _))
      (fun _ i2 _ ih2 => ?_)
    refine exk_jnz_ult (fun hi2_lt => ?_) (fun _ => ?_)
    · have hi2_ws2 : i2.toNat < vs.work_stk2.length := hws2l ▸ exk_lt_2mv hi2_lt hkcv hcv_le
      have hi2_1 : (i2 + 1#32).toNat = i2.toNat + 1 := exk_bv32_succ_lt hi2_lt (exk_k5_lt32 hk5)
      refine exk_ld32_zext hi2_ws2 hm0_ws2 <|
        wp_join0 (fun m2' => m2' = m0)
          (fun _ _ hm2' => by
            subst hm2'
            exact head_wp_add rfl rfl <|
              ih2 (i2 + 1#32) (hi2_1 ▸ exk_sub_succ_lt hi2_lt) (hi2_1 ▸ Nat.succ_le_of_lt hi2_lt))
          (fun _ hJskip => head_wp_and rfl rfl <|
            exk_jnz_ne (fun _ => exk_jnz_ne (fun _ => head_wp_ret rfl hNoop)
              (fun _ => hJskip m0 rfl)) (fun _ => hJskip m0 rfl))
    · have hm0_p3 : (array (t := i32) h.work_stk2 vs.work_stk2 ⋆
          (array (t := i32) h.tarjan_reach vs.tarjan_reach ⋆
            (Eq (h.At hp) ⋆ (ArrSet h (congExtractXorKArrs.filter
              (· ∉ [.work_stk2, .tarjan_reach])) vs ⋆ R)))) m0 :=
        exk_sep_push2 (exk_carve_p3 h vs ▸ hm0)
      -- Phase 3: occurrence count lower-bound check
      refine head_wp_sub rfl rfl <| head_wp_shl rfl rfl <|
        wp_while_state_pure (α := BitVec 32) (fun i3 => (i3, ())) (fun i3 => k.toNat - i3.toNat)
          (fun i3 => i3.toNat ≤ k.toNat) (fun _ hJ3 => hJ3 0#32 (Nat.zero_le _))
          (fun _ i3 _ ih3 => ?_)
      refine exk_jnz_ult (fun hi3_lt => ?_) (fun _ => ?_)
      · have hi3_ws2 : i3.toNat < vs.work_stk2.length := hws2l ▸ exk_lt_2mv hi3_lt hkcv hcv_le
        have hw3_lt : (vs.work_stk2[i3.toNat]'hi3_ws2).toNat < 2 * h.cur_vars.toNat := by
          have : vs.work_stk2[i3.toNat]'hi3_ws2 = vs.work_stk2[i3.toNat]?.getD 0#32 := by
            rw [List.getElem?_eq_getElem hi3_ws2, Option.getD_some]
          rw [this]; exact hws2_lt _ hi3_lt
        have hwb3 := xorK_wvec_bounds hw3_lt hcv_le hwvl hws1l htrjl
        have hi3_1 : (i3 + 1#32).toNat = i3.toNat + 1 := exk_bv32_succ_lt hi3_lt (exk_k5_lt32 hk5)
        exact exk_p3_step_wp hi3_ws2 (cg_bv_zext32_toNat _ ▸ hwb3.2.2.2.2.2.2.1)
          (cg_bv_zext32_toNat _ ▸ hwb3.2.2.2.2.2.2.2) hm0_p3 hNoop
          (ih3 (i3 + 1#32) (hi3_1 ▸ exk_sub_succ_lt hi3_lt) (hi3_1 ▸ Nat.succ_le_of_lt hi3_lt))
      · have hlim_shl : ((1#32 : BitVec 32) <<< (k.toNat % 32)).toNat = 2 ^ k.toNat := by
          rcases exk_k_cases hk3 hk5 with hk | hk | hk <;> rw [hk] <;> decide
        have h1_le_pow : 1 ≤ 2 ^ k.toNat :=
          Nat.le_trans (by decide : 1 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide : 0 < 2) hk3)
        have hHck : ExkHckCtx F0 F_cur h vs ht_off ht_sz k :=
          ⟨hwb, hcb, har, hnd, hwt, hvdom, hvf, hext, hcl0, hht, hk3, hk5, hkcv⟩
        -- Phase 4: verify all 2^(k-1) even-parity clauses exist
        refine head_wp_shl rfl rfl <|
          wp_while_state1 (t := i32) (α := BitVec 32) (fun mask => mask)
            (fun mask => 2 ^ k.toNat - mask.toNat)
            (fun mask m4 => ExkPhase4Inv hp h vs F_cur k R mask m4)
            (fun _ hJ4 =>
              hJ4 1#32 m0 ⟨Nat.le_refl _, h1_le_pow, vs, hlen, fun _ _ _ => rfl, hmk,
                fun mc hmc _ => by
                  have hmz : mc = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hmc)
                  rw [hmz, exk_xorKClause_zero]; exact hent0,
                hm0⟩)
            (fun _ mask m4 h4 ih4 => ?_)
        obtain ⟨vs4, hv4⟩ := h4.2.2
        have hws24 : vs4.work_stk2 = vs.work_stk2 := hv4.2.1 .work_stk2 (by decide) (by decide)
        refine exk_jnz_ult (fun hc => ?_) (fun hc => ?_)
        · have hm_lt : mask.toNat < 2 ^ k.toNat := hlim_shl ▸ hc
          have hm1 : (mask + 1#32).toNat = mask.toNat + 1 :=
            exk_bv32_succ_lt hm_lt (exk_pow2_k_lt hk5)
          refine exk_p4a_loop_wp hk5 fun odd j hj_eq hodd_eq =>
            wp_join_state1 (t := i32) (α := BitVec 32) (fun x => x)
              (fun _ m4b => ExkPhase4StepPost hp h vs F_cur k mask R m4b)
              (fun _ _ m4b hpost => by
                obtain ⟨vs5, hv5⟩ := hpost
                exact head_wp_add rfl rfl <|
                  ih4 (mask + 1#32) m4b (hm1 ▸ exk_sub_succ_lt hm_lt)
                    ⟨hm1 ▸ Nat.le_trans h4.1 (Nat.le_succ _), hm1 ▸ Nat.succ_le_of_lt hm_lt,
                      vs5, hv5.1, hv5.2.1, hv5.2.2.1, fun mc hmc hpar => by
                        rw [hm1] at hmc
                        by_cases hmeq : mc = mask.toNat
                        · subst hmeq; exact hv5.2.2.2.1 hpar
                        · exact hv4.2.2.2.1 mc (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hmc) hmeq)
                            hpar,
                      hv5.2.2.2.2⟩)
              (fun _ hJnext => exk_jnz_eq (fun _ => ?_) (fun hc_ne => ?_))
          · have hm4_t : (array (t := i32) h.tmp_lits vs4.tmp_lits ⋆
                (array (t := i32) h.work_stk2 vs4.work_stk2 ⋆
                  (Eq (h.At hp) ⋆
                    ((ArrSet h (congHasClauseKArrs.filter (· ∉ [.tmp_lits])) vs4 ⋆
                      ArrSet h ((congExtractXorKArrs.filter (· ∉ congHasClauseKArrs)).filter
                        (· ∉ [.work_stk2])) vs4) ⋆ R)))) m4 :=
              exk_sep_push2 (exk_carve_hck_tmp_ws2 h vs4 ▸ hv4.2.2.2.2)
            refine wp_while_state1 (t := i32) (α := BitVec 32) (fun q => q)
              (fun q => k.toNat - q.toNat)
              (fun q m4c => ExkPhase4bInv hp h vs vs4 k mask R q m4c)
              (fun _ hJ4b =>
                hJ4b 0#32 m4 ⟨Nat.zero_le _, vs4.tmp_lits, hv4.1 .tmp_lits (by decide),
                  fun _ hr => absurd hr (Nat.not_lt_zero _), hm4_t⟩)
              (fun _ q m4c h4b ih4b => ?_)
            obtain ⟨tmp_q, htmp⟩ := h4b.2
            refine exk_jnz_ult (fun hq_lt => ?_) (fun hq_ge => ?_)
            · have hq_ws2 : q.toNat < vs4.work_stk2.length :=
                hws24.symm ▸ hws2l ▸ exk_lt_2mv hq_lt hkcv hcv_le
              have hq_tmp : q.toNat < tmp_q.length :=
                htmp.1.symm ▸ exk_lt_mv hq_lt hkcv hcv_le
              have hscov := exk_p4b_step_cov hk5 hkcv hcv_le hws2l hws24 hq_lt htmp.2.1
                hq_ws2 hq_tmp
              exact exk_p4b_step_wp hq_ws2 hq_tmp htmp.2.2 fun m hm =>
                ih4b (q + 1#32) m (hscov.1 ▸ exk_sub_succ_lt hq_lt)
                  ⟨hscov.1 ▸ Nat.succ_le_of_lt hq_lt, _, List.length_set.trans htmp.1, hscov.2, hm⟩
            · have h_mask : q.toNat = k.toNat := exk_eq_of_le_not_lt h4b.1 (Nat.not_lt_of_ge hq_ge)
              have hcov_k := h_mask ▸ htmp.2.1
              have htb := xorK_tmp_bounds hcov_k hws2_lt hws2_nodup
              refine exk_call_hasClK hHasClK hHck hv4.1 hv4.2.1 hv4.2.2.1 htmp.1 htb.1 htb.2
                (exk_p4b_to_hck htmp.2.2) fun ok vs5 m5 hl5 hfr5 hmk5 hent5 hm5 =>
                head_wp_jnz rfl
                  (fun hok => hJnext q m5 ⟨vs5, hl5, hfr5, hmk5, fun _ => by
                    rw [← xorK_clause_map_eq hcov_k]; exact hent5 hok, hm5⟩)
                  (fun _ => head_wp_ret rfl <|
                    exk_ret_noop hscrl hg_le hseq0 hl5 hfr5 hmk5 hm5 hQ)
          · change odd ≠ 0#32 at hc_ne
            have hne0 : xorKBitParity k.toNat mask.toNat ≠ 0 := fun hpar =>
              hc_ne (BitVec.eq_of_toNat_eq (by change odd.toNat = 0; rw [hodd_eq]; exact hpar))
            exact hJnext j m4 ⟨vs4, hv4.1, hv4.2.1, hv4.2.2.1, fun h => absurd h hne0, hv4.2.2.2.2⟩
        · have hm_eq : mask.toNat = 2 ^ k.toNat :=
            exk_eq_of_le_not_lt h4.2.1 (Nat.not_lt_of_ge (hlim_shl ▸ hc))
          have hodd := xorK_eval_odd_of_even_clauses (hm_eq ▸ hv4.2.2.2.1)
          -- Phase 5: emit XOR-k gates (k = 4 specialized vs k ∈ {3, 5} general)
          refine exk_jnz_eq (fun hc4 => ?_) (fun _ => ?_)
          · have hk4 : k.toNat = 4 := congrArg BitVec.toNat hc4
            have hg20 : g_len.toNat + 20 ≤ g_cap.toNat := by rw [hk4] at hcap_k; exact hcap_k
            have h4_ws2 : 4 ≤ vs.work_stk2.length := hws2l ▸ hk4 ▸ exk_le_2mv hkcv hcv_le
            exact exk_k4_wp hEmitXor4 hmax4 hmax64 hsc hv4.1 hv4.2.1 hv4.2.2.1 hk4
              (Nat.le_trans hk3 hkcv) hg20 hg_cap h4_ws2 hws2_lt hodd hseq0 hv4.2.2.2.2 hQ
          · have hkm1 : (k - 1#32).toNat = k.toNat - 1 :=
              exk_bv32_sub1 (Nat.le_trans (by decide) hk3)
            have hscr4 : vs4.scratch_buf = vs.scratch_buf :=
              hv4.2.1 .scratch_buf (by decide) (by decide)
            have hP5 : ExkP5Ctx maxA F_cur h vs g_len g_cap k neg_p :=
              ⟨hmax4, hk3, hk5, hkcv, hcv_le, hmx, hg_le, hcap_k, hg_cap, hsc, hws2l,
                hws2_lt, hodd, hnp_par⟩
            refine exk_p5_setup_wp <|
              wp_while_state (α := BitVec 64 × BitVec 32) (fun st => (st.1, st.2, ()))
                (fun st => k.toNat - st.2.toNat)
                (fun st m5 => ExkPhase5Inv maxA hp h vs F_cur k g_len g_cap R st.1 st.2 m5)
                (fun _ hJ5 =>
                  hJ5 (g_len, 0#32) m4 ⟨Nat.zero_le _, by
                    rw [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.zero_mul, Nat.add_zero],
                    vs4, hv4.1, fun t h1 h2 _ => hv4.2.1 t h1 h2, hv4.2.2.1,
                    fun _ _ => by rw [hscr4], fun _ _ => by rw [hscr4],
                    by rw [hscr4]; exact hseq0, hv4.2.2.2.2⟩)
                (fun _ st m5 h5 ih5 => ?_)
            obtain ⟨vs5, hv5⟩ := h5.2.2
            have hws25 : vs5.work_stk2 = vs.work_stk2 :=
              hv5.2.1 .work_stk2 (by decide) (by decide) (by decide)
            have hscr5l : vs5.scratch_buf.length = h.scratch_cap.toNat :=
              hv5.1 .scratch_buf (by decide)
            have htmp5l : vs5.tmp_lits.length = h.max_vars.toNat := hv5.1 .tmp_lits (by decide)
            refine exk_jnz_ult (fun hi_lt => ?_) (fun hi_ge => ?_)
            · have hi_ws2_n : st.2.toNat < vs5.work_stk2.length :=
                hws25.symm ▸ hws2l ▸ exk_lt_2mv hi_lt hkcv hcv_le
              have hi_ws2 : (st.2.setWidth 64).toNat < vs5.work_stk2.length := by
                rw [cg_bv_zext32_toNat]; exact hi_ws2_n
              have hwi_eq : vs5.work_stk2[st.2.toNat]'hi_ws2_n =
                  vs5.work_stk2[(st.2.setWidth 64).toNat]'hi_ws2 :=
                wt_list_getElem_congr hi_ws2_n (cg_bv_zext32_toNat st.2).symm
              have hcg_sc : st.1.toNat + 2 ≤ h.scratch_cap.toNat :=
                Nat.le_trans (exk_add_le_of_add_le
                  (Nat.le_trans (by decide) (Nat.add_le_add_right hk3 1))
                  (exk_cg_step_le hi_lt h5.2.1 hcap_k)) hg_cap
              have hcg0 : st.1.toNat < vs5.scratch_buf.length :=
                hscr5l.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide : 0 < 2))
                  hcg_sc
              have hcg1_eq : (st.1 + 1#64).toNat = st.1.toNat + 1 :=
                exk_bv64_add_c (by decide) (exk_sc_lt64 (exk_add_le_of_add_le (by decide) hcg_sc)
                  hsc)
              have hcg1 : (st.1 + 1#64).toNat < vs5.scratch_buf.length :=
                hscr5l.symm ▸ hcg1_eq.symm ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hcg_sc
              let lhs := (vs5.work_stk2[(st.2.setWidth 64).toNat]'hi_ws2 &&& ~~~1#32) |||
                (1#32 ^^^ (neg_p &&& 1#32))
              let scr_h := (vs5.scratch_buf.set st.1.toNat lhs).set
                (st.1 + 1#64).toNat ((1#32 <<< 28) ||| (k - 1#32))
              refine exk_p5_hdr_stores_wp hi_ws2_n hcg0 hcg1 (exk_p5_unpack hv5.2.2.2.2.2.2)
                fun m_s2 hm_s2 => ?_
              have hm_p5_init : (array (t := i32) h.tmp_lits vs5.tmp_lits ⋆
                  (array (t := i32) h.scratch_buf scr_h ⋆ ExkP5Tail hp h vs5 R)) m_s2 := by
                rw [hwi_eq] at hm_s2; exact hm_s2
              refine wp_while_state (α := BitVec 32 × BitVec 32) (fun s => (s.1, s.2, ()))
                (fun s => k.toNat - s.2.toNat)
                (fun s m5a => ExkPhase5aInv hp h vs vs5 scr_h k st.2 R s.1 s.2 m5a)
                (fun _ hJ5a =>
                  hJ5a (0#32, 0#32) m_s2 ⟨Nat.zero_le _, Nat.le_refl _, Nat.zero_le _,
                    fun h => absurd h (Nat.not_lt_zero _), fun _ => rfl,
                    vs5.tmp_lits, htmp5l, List.Perm.refl _, hm_p5_init⟩)
                (fun _ s m5a h5a ih5a => ?_)
              obtain ⟨tmp_j, htj⟩ := h5a.2.2.2.2.2
              refine exk_jnz_ult (fun hj_lt => ?_) (fun hj_ge => ?_)
              · have hj1 : (s.2 + 1#32).toNat = s.2.toNat + 1 :=
                  exk_bv32_succ_lt hj_lt (exk_k5_lt32 hk5)
                refine wp_join_state1 (t := i32) (α := BitVec 32) (fun c => c)
                  (fun cnt' m5a' => ExkPhase5aInv hp h vs vs5 scr_h k st.2 R cnt' (s.2 + 1#32) m5a')
                  (fun _ cnt' m5a' h' =>
                    head_wp_add rfl rfl <|
                      ih5a (cnt', s.2 + 1#32) m5a' (hj1 ▸ exk_sub_succ_lt hj_lt) h')
                  (fun _ hJj => exk_jnz_ne (fun hne_bv => ?_) (fun heq_bv => ?_))
                · have hne : s.2.toNat ≠ st.2.toNat := fun h => hne_bv (BitVec.eq_of_toNat_eq h)
                  have hcnt_lt := exk_cnt_lt_km1 hi_lt hj_lt hne h5a.2.2.2.1 h5a.2.2.2.2.1
                  have hcnt_tmp : s.1.toNat < tmp_j.length :=
                    htj.1.symm ▸ Nat.lt_of_lt_of_le hcnt_lt (exk_km1_le_mv hkcv hcv_le)
                  have hj_ws2 : s.2.toNat < vs5.work_stk2.length :=
                    hws25.symm ▸ hws2l ▸ exk_lt_2mv hj_lt hkcv hcv_le
                  exact exk_p5a_step_wp hj_ws2 hcnt_tmp htj.2.2 fun m hm =>
                    hJj (s.1 + 1#32) m (exk_p5a_step_inv hk5 hkcv hcv_le hws2l hws25
                      hi_lt hj_lt h5a.2.2.2.1 h5a.2.2.2.2.1 htj.1 htj.2.1 hne hcnt_tmp hj_ws2 hm)
                · have heq : s.2.toNat = st.2.toNat := congrArg BitVec.toNat heq_bv
                  have hcnt_eq : s.1.toNat = s.2.toNat := h5a.2.2.2.2.1 (Nat.le_of_eq heq)
                  refine hJj s.1 m5a ⟨hj1 ▸ Nat.succ_le_of_lt hj_lt,
                    hj1 ▸ Nat.le_of_lt (Nat.lt_succ_of_le (Nat.le_of_eq hcnt_eq)), h5a.2.2.1,
                    fun _ => by rw [hj1, Nat.add_sub_cancel]; exact hcnt_eq,
                    fun h => absurd (hj1 ▸ h) (Nat.not_le_of_gt (heq ▸ Nat.lt_succ_self _)),
                    tmp_j, htj.1, ?_, htj.2.2⟩
                  rw [hj1, List.range_succ, List.filter_append, List.filter_cons, List.filter_nil,
                    decide_eq_false (fun h => h heq),
                    show (if false = true then [s.2.toNat] else []) = [] from rfl, List.append_nil]
                  exact htj.2.1
              · have hj_eq : s.2.toNat = k.toNat :=
                  exk_eq_of_le_not_lt h5a.1 (Nat.not_lt_of_ge hj_ge)
                have hcnt_eq : s.1.toNat = k.toNat - 1 := by
                  have := h5a.2.2.2.1 (hj_eq.symm ▸ hi_lt); rwa [hj_eq] at this
                have hk1_len : (k - 1#32).toNat ≤ tmp_j.length :=
                  htj.1.symm ▸ hkm1.symm ▸ exk_km1_le_mv hkcv hcv_le
                exact exk_p5_sort_copy_wp hSort hP5 hi_lt h5.2.1 hscr5l htj.1 hv5.1 hv5.2.1
                  hv5.2.2.1 hws25 hi_ws2 hv5.2.2.2.1 hv5.2.2.2.2.1 hv5.2.2.2.2.2.1 hkm1 hk1_len
                  (hcnt_eq ▸ hj_eq ▸ htj.2.1) htj.2.2 ih5
            · have hi_eq5 : st.2.toNat = k.toNat :=
                exk_eq_of_le_not_lt h5.1 (Nat.not_lt_of_ge hi_ge)
              have hcongr5 : ArrSet h congExtractXorKArrs vs5 = ArrSet h congExtractXorKArrs
                  (((vs.set .tmp_lits vs5.tmp_lits).set .lit_mark vs5.lit_mark).set
                    .scratch_buf vs5.scratch_buf) :=
                exk_arrs_congr_tmp_lm_scr rfl rfl rfl hv5.2.1
              exact head_wp_ret rfl <| hQ st.1 vs5.tmp_lits vs5.lit_mark vs5.scratch_buf m5
                (hv5.1 .tmp_lits (by decide)) (hv5.1 .lit_mark (by decide)) hscr5l hv5.2.2.1
                (by rw [h5.2.1]; exact Nat.le_add_right _ _)
                (by rw [h5.2.1, hi_eq5]; exact hcap_k)
                hv5.2.2.2.1 hv5.2.2.2.2.1 hv5.2.2.2.2.2.1 (hcongr5 ▸ hv5.2.2.2.2.2.2)

end LeanQbe.T.Examples.Kissat.Proofs.Congruence
