/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Bump.Base
public import LeanQbe.T.Examples.Kissat.Spec.Config.Base
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.FrameCalc.Registry
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure Helpers, Frame Lemmas & `BumpMarksCov` for `Proofs.Bump` (`Proofs.Bump.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Bump

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Bump

/-! ## 1. `framecalc` Registration & Pure `BitVec` / `List` Helpers -/

@[framecalc] public theorem bumpMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (arrs : BumpArrs) :
    BumpMem hp h ext arrs =
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
        array (t := i8) h.values arrs.values ⋆
        array (t := i8) h.mark arrs.mark ⋆
        array (t := i32) h.flags arrs.flags ⋆
        array (t := i32) h.level arrs.level ⋆
        array (t := i32) h.reason arrs.reason ⋆
        array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
        array (t := i32) h.repr arrs.repr ⋆
        array (t := i32) h.arena arrs.arena ⋆
        array (t := i32) h.heap arrs.heap ⋆
        array (t := i32) h.pos arrs.pos ⋆
        array (t := i32) h.q_prev arrs.q_prev ⋆
        array (t := i32) h.q_next arrs.q_next ⋆
        array (t := i32) h.q_stamp arrs.q_stamp ⋆
        array (t := i32) h.wsort arrs.wsort ⋆
        array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
        array64 h.score arrs.score ⋆
        array (t := i32) h.scratch_buf arrs.scratch_buf) :=
  rfl

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv64_shl1_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, Nat.mod_eq_of_lt h]

public theorem bv64_shl1_bv_toNat {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< 1#64).toNat = 2 * x.toNat :=
  bv64_shl1_toNat h

public theorem bv32_ushr1_toNat (x : BitVec 32) : (x >>> 1#32).toNat = x.toNat / 2 := by
  have h : x >>> 1#32 = x >>> (1 : Nat) := rfl
  rw [h, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

public theorem bv64_add1_toNat {x y : BitVec 64} (h : x.toNat < y.toNat) :
    (x + 1#64).toNat = x.toNat + 1 := by
  have := y.isLt
  bv_omega

public theorem bv64_sub1_toNat {x : BitVec 64} (h : 0 < x.toNat) :
    (x - 1#64).toNat = x.toNat - 1 := by
  bv_omega

public theorem list_getElem_idx_eq {α : Type _} (xs : List α) {i j : Nat}
    (h : i = j) (hi : i < xs.length) (hj : j < xs.length) :
    xs[i]'hi = xs[j]'hj := by
  subst h; rfl

public theorem list_take_succ_elem {α : Type _} (xs : List α) {n : Nat} (hn : n < xs.length) :
    xs.take (n + 1) = xs.take n ++ [xs[n]'hn] := by
  apply List.ext_getElem?
  intro k
  have hmin : min n xs.length = n := Nat.min_eq_left (Nat.le_of_lt hn)
  rw [List.getElem?_take]
  split
  · by_cases hkn : k < n
    · rw [List.getElem?_append_left (by simp [List.length_take, hmin]; exact hkn),
        List.getElem?_take]
      split
      · rfl
      · omega
    · have hke : k = n := by omega
      subst hke
      rw [List.getElem?_append_right (by simp [List.length_take, hmin]),
        List.length_take, hmin, Nat.sub_self]
      simp [List.getElem?_eq_getElem hn]
  · rw [List.getElem?_append_right (by simp [List.length_take, hmin]; omega),
      List.length_take, hmin, List.getElem?_eq_none (by simp; omega)]

public theorem list_take_succ_set {α : Type _} (xs : List α) {n : Nat}
    (hn : n < xs.length) (v : α) :
    (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  have hn' : n < (xs.set n v).length := by simp [hn]
  rw [list_take_succ_elem (xs.set n v) hn', List.getElem_set_self]
  congr 1
  apply List.ext_getElem?
  intro k
  simp only [List.getElem?_take]
  by_cases hkn : k < n
  · simp [hkn, List.getElem?_set_ne (by omega : n ≠ k)]
  · simp [hkn]

public theorem mem_map_take_iff {n : Nat} {xs : List (BitVec 32)} (hn : n ≤ xs.length) {v : Nat} :
    v ∈ (xs.take n).map BitVec.toNat ↔
      ∃ k < n, (xs[k]?.getD 0#32).toNat = v := by
  rw [List.mem_map]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [List.mem_iff_getElem] at hx
    obtain ⟨k, hk, hkx⟩ := hx
    rw [List.length_take, Nat.min_eq_left hn] at hk
    have hkx' : xs[k]'(by omega) = x := by
      simpa [List.getElem_take] using hkx
    refine ⟨k, hk, ?_⟩
    rw [List.getElem?_eq_getElem (by omega), Option.getD_some, hkx']
  · rintro ⟨k, hkn, hkv⟩
    refine ⟨xs[k]'(by omega), ?_, ?_⟩
    · rw [List.mem_iff_getElem]
      refine ⟨k, by rw [List.length_take, Nat.min_eq_left hn]; exact hkn, ?_⟩
      simp [List.getElem_take]
    · have h1 := hkv
      rw [List.getElem?_eq_getElem (by omega), Option.getD_some] at h1
      exact h1

/-! ## 2. `BumpHdrFrame` & `M6ExtW2bPres` Helpers -/

public theorem BumpHdrFrame.refl (h : FullHdr) : BumpHdrFrame h h :=
  ⟨rfl, rfl, rfl⟩

public theorem BumpHdrFrame.trans {h1 h2 h3 : FullHdr}
    (h12 : BumpHdrFrame h1 h2) (h23 : BumpHdrFrame h2 h3) : BumpHdrFrame h1 h3 :=
  ⟨h12.cfg.trans h23.cfg, h23.core.trans h12.core, h23.extend_len.trans h12.extend_len⟩

public theorem bumpHdrFrame_set_scinc (h : FullHdr) (v : BitVec 64) :
    BumpHdrFrame h (h.set_scinc v) :=
  ⟨rfl, rfl, rfl⟩

public theorem bumpHdrFrame_set_search_ticks (h : FullHdr) (v : BitVec 64) :
    BumpHdrFrame h (h.set_search_ticks v) :=
  ⟨rfl, rfl, rfl⟩

public theorem bumpHdrFrame_set_min_clr_len (h : FullHdr) (v : BitVec 64) :
    BumpHdrFrame h (h.set_min_clr_len v) :=
  ⟨rfl, rfl, rfl⟩

public theorem bumpHdrFrame_queueHdrSet (h : FullHdr) (qf ql qcs qsi qss : BitVec 64) :
    BumpHdrFrame h (queueHdrSet h qf ql qcs qsi qss) :=
  ⟨rfl, rfl, rfl⟩

public theorem m6ExtW2aRelW_refl {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_refl : ∀ ext, W2b ext ext) (ext : List (BitVec 64)) :
    M6ExtInitOk ext → M6ExtInitOk ext ∧ W2b ext ext :=
  fun hi => ⟨hi, hW2b_refl ext⟩

public theorem m6ExtW2aRelW_trans {W2b : List (BitVec 64) → List (BitVec 64) → Prop}
    (hW2b_trans : ∀ {e1 e2 e3}, W2b e1 e2 → W2b e2 e3 → W2b e1 e3)
    {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtInitOk e1 → M6ExtInitOk e2 ∧ W2b e1 e2)
    (h23 : M6ExtInitOk e2 → M6ExtInitOk e3 ∧ W2b e2 e3) :
    M6ExtInitOk e1 → M6ExtInitOk e3 ∧ W2b e1 e3 := by
  intro hi1
  obtain ⟨hi2, hw12⟩ := h12 hi1
  obtain ⟨hi3, hw23⟩ := h23 hi2
  exact ⟨hi3, hW2b_trans hw12 hw23⟩

public theorem m6ExtW2aRel_refl (ext : List (BitVec 64)) :
    M6ExtInitOk ext → M6ExtInitOk ext ∧ M6ExtW2bPres ext ext :=
  fun hi => ⟨hi, fun _ _ _ => rfl⟩

public theorem m6ExtW2aRel_trans {e1 e2 e3 : List (BitVec 64)}
    (h12 : M6ExtInitOk e1 → M6ExtInitOk e2 ∧ M6ExtW2bPres e1 e2)
    (h23 : M6ExtInitOk e2 → M6ExtInitOk e3 ∧ M6ExtW2bPres e2 e3) :
    M6ExtInitOk e1 → M6ExtInitOk e3 ∧ M6ExtW2bPres e1 e3 := by
  intro hi1
  obtain ⟨hi2, hw12⟩ := h12 hi1
  obtain ⟨hi3, hw23⟩ := h23 hi2
  exact ⟨hi3, fun k h1 h8 => (hw23 k h1 h8).trans (hw12 k h1 h8)⟩

/-! ## 3. `BumpLengthsOk` & `BumpMarksCov` Preservation -/

public theorem bumpLengthsOk_congr_hdr {h h' : FullHdr} {arrs : BumpArrs}
    (hl : BumpLengthsOk h arrs) (hfr : BumpHdrFrame h h')
    (hmcl : h'.min_clr_len.toNat ≤ h'.max_vars.toNat) :
    BumpLengthsOk h' arrs := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr.cfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hfr.cfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hfr.cfg
  have hcv : h'.cur_vars = h.cur_vars := congrArg BumpCoreHdrExceptMcl.cur_vars hfr.core
  have hal : h'.arena_len = h.arena_len := congrArg BumpCoreHdrExceptMcl.arena_len hfr.core
  have htl : h'.tmp_len = h.tmp_len := congrArg BumpCoreHdrExceptMcl.tmp_len hfr.core
  exact
    { max_vars_lt := hmv ▸ hl.max_vars_lt
      arena_cap_lt := hac ▸ hl.arena_cap_lt
      scratch_cap_lt := hsc ▸ hl.scratch_cap_lt
      cur_vars_le := hcv ▸ hmv ▸ hl.cur_vars_le
      arena_len_le := hal ▸ hac ▸ hl.arena_len_le
      tmp_len_le := htl ▸ hmv ▸ hl.tmp_len_le
      min_clr_len_le := hmcl
      values_len := hmv ▸ hl.values_len
      mark_len := hmv ▸ hl.mark_len
      flags_len := hmv ▸ hl.flags_len
      level_len := hmv ▸ hl.level_len
      reason_len := hmv ▸ hl.reason_len
      tmp_lits_len := hmv ▸ hl.tmp_lits_len
      repr_len := hmv ▸ hl.repr_len
      arena_len_arr := hac ▸ hl.arena_len_arr
      heap_len_arr := hmv ▸ hl.heap_len_arr
      pos_len := hmv ▸ hl.pos_len
      q_prev_len := hmv ▸ hl.q_prev_len
      q_next_len := hmv ▸ hl.q_next_len
      q_stamp_len := hmv ▸ hl.q_stamp_len
      wsort_len := hmv ▸ hl.wsort_len
      work_stk1_len := hmv ▸ hl.work_stk1_len
      score_len := hmv ▸ hl.score_len
      scratch_buf_len := hsc ▸ hl.scratch_buf_len }

public theorem bumpMarksCov_push {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcov : BumpMarksCov h mrk ws1) {ov : BitVec 32}
    (hov_lt : ov.toNat < h.cur_vars.toNat)
    (hmrk0 : mrk[ov.toNat]? = some 0#8)
    (hmcl_lt : h.min_clr_len.toNat < h.cur_vars.toNat) :
    BumpMarksCov (h.set_min_clr_len (h.min_clr_len + 1#64)) (mrk.set ov.toNat 1#8)
      (ws1.set h.min_clr_len.toNat ov) := by
  have hmcl_p1 : (h.min_clr_len + 1#64).toNat = h.min_clr_len.toNat + 1 := by
    have := h.cur_vars.isLt; bv_omega
  have hn_na : h.min_clr_len.toNat < ws1.length := by rw [hws1_len]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (h.min_clr_len + 1#64).toNat ≤ h.cur_vars.toNat; rw [hmcl_p1]; omega
  · change (((ws1.set h.min_clr_len.toNat ov).take (h.min_clr_len + 1#64).toNat).map
      BitVec.toNat).Nodup
    rw [hmcl_p1, list_take_succ_set ws1 hn_na ov, List.map_append, List.nodup_append]
    refine ⟨hcov.2.1, List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩, fun x hx y hy hxy => ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
    subst hy; rw [hxy] at hx
    rw [mem_map_take_iff (Nat.le_of_lt hn_na)] at hx
    obtain ⟨k, hkn, hkv⟩ := hx
    have hk_mrk := (hcov.2.2.1 k hkn).2
    rw [hkv, hmrk0, Option.getD_some] at hk_mrk
    exact hk_mrk rfl
  · intro k hk
    change k < (h.min_clr_len + 1#64).toNat at hk
    rw [hmcl_p1] at hk
    by_cases hkn : k < h.min_clr_len.toNat
    · have hk_orig := hcov.2.2.1 k hkn
      have hws_eq : (ws1.set h.min_clr_len.toNat ov)[k]? = ws1[k]? :=
        List.getElem?_set_ne (by omega)
      rw [hws_eq]
      refine ⟨hk_orig.1, ?_⟩
      have hne : (ws1[k]?.getD 0#32).toNat ≠ ov.toNat := by
        intro heq
        have hk2 := hk_orig.2
        rw [heq, hmrk0, Option.getD_some] at hk2
        exact hk2 rfl
      rw [List.getElem?_set_ne hne.symm]
      exact hk_orig.2
    · have hke : k = h.min_clr_len.toNat := by omega
      subst hke
      have hov_mrk : ov.toNat < mrk.length := by rw [hmrk_len]; omega
      rw [List.getElem?_set_self hn_na, Option.getD_some,
        List.getElem?_set_self hov_mrk, Option.getD_some]
      exact ⟨hov_lt, by decide⟩
  · intro v hv hmrk'
    change ∃ i < (h.min_clr_len + 1#64).toNat,
      ((ws1.set h.min_clr_len.toNat ov)[i]?.getD 0#32).toNat = v
    rw [hmcl_p1]
    by_cases hveq : v = ov.toNat
    · refine ⟨h.min_clr_len.toNat, by omega, ?_⟩
      rw [List.getElem?_set_self hn_na, Option.getD_some, hveq]
    · rw [List.getElem?_set_ne (Ne.symm hveq)] at hmrk'
      obtain ⟨i, hi, hiv⟩ := hcov.2.2.2 v hv hmrk'
      refine ⟨i, by omega, ?_⟩
      rw [List.getElem?_set_ne (by omega)]
      exact hiv

public theorem bumpMarksCov_pop {h : FullHdr} {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hmrk_len : mrk.length = h.max_vars.toNat)
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcov : BumpMarksCov h mrk ws1) (hgt : 0 < h.min_clr_len.toNat) :
    let n1 := h.min_clr_len.toNat - 1
    let hn1_na : n1 < ws1.length := by
      have := hcov.1; omega
    let rv := ws1[n1]'hn1_na
    rv.toNat < h.cur_vars.toNat ∧
      BumpMarksCov (h.set_min_clr_len (h.min_clr_len - 1#64)) (mrk.set rv.toNat 0#8) ws1 := by
  have hmcl_le := hcov.1
  let n1 := h.min_clr_len.toNat - 1
  have hn1_lt : n1 < h.min_clr_len.toNat := by omega
  have hn1_na : n1 < ws1.length := by rw [hws1_len]; omega
  let rv := ws1[n1]'hn1_na
  have hmcl_m1 : (h.min_clr_len - 1#64).toNat = n1 := bv64_sub1_toNat hgt
  have hrv_lt : rv.toNat < h.cur_vars.toNat := by
    have h1 := (hcov.2.2.1 n1 hn1_lt).1
    simpa [rv, List.getElem?_eq_getElem hn1_na, Option.getD_some] using h1
  have hsucc_eq : n1 + 1 = h.min_clr_len.toNat := by omega
  have htake_eq : (ws1.take h.min_clr_len.toNat).map BitVec.toNat =
      (ws1.take n1).map BitVec.toNat ++ [rv.toNat] := by
    rw [← hsucc_eq, list_take_succ_elem ws1 hn1_na, List.map_append]
    rfl
  have hnd : ((ws1.take n1).map BitVec.toNat).Nodup ∧
      rv.toNat ∉ (ws1.take n1).map BitVec.toNat := by
    have h1 := hcov.2.1
    rw [htake_eq, List.nodup_append] at h1
    refine ⟨h1.1, fun hmem => ?_⟩
    exact h1.2.2 rv.toNat hmem rv.toNat (List.mem_singleton.mpr rfl) rfl
  refine ⟨hrv_lt, ?_, ?_, ?_, ?_⟩
  · change (h.min_clr_len - 1#64).toNat ≤ h.cur_vars.toNat; rw [hmcl_m1]; omega
  · change ((ws1.take (h.min_clr_len - 1#64).toNat).map BitVec.toNat).Nodup
    rw [hmcl_m1]; exact hnd.1
  · intro k hk
    change k < (h.min_clr_len - 1#64).toNat at hk
    rw [hmcl_m1] at hk
    have hk_orig := hcov.2.2.1 k (by omega)
    refine ⟨hk_orig.1, ?_⟩
    have hne : (ws1[k]?.getD 0#32).toNat ≠ rv.toNat := by
      intro heq
      apply hnd.2
      rw [mem_map_take_iff (Nat.le_of_lt hn1_na)]
      exact ⟨k, hk, heq⟩
    rw [List.getElem?_set_ne hne.symm]
    exact hk_orig.2
  · intro v hv hmrk'
    change ∃ i < (h.min_clr_len - 1#64).toNat, (ws1[i]?.getD 0#32).toNat = v
    rw [hmcl_m1]
    by_cases hveq : v = rv.toNat
    · exfalso
      have hrv_mrk : rv.toNat < mrk.length := by rw [hmrk_len]; omega
      rw [hveq, List.getElem?_set_self hrv_mrk, Option.getD_some] at hmrk'
      exact hmrk' rfl
    · rw [List.getElem?_set_ne (Ne.symm hveq)] at hmrk'
      obtain ⟨i, hi, hiv⟩ := hcov.2.2.2 v hv hmrk'
      have hine : i ≠ n1 := by
        intro h
        subst h
        apply hveq
        rw [← hiv, List.getElem?_eq_getElem hn1_na, Option.getD_some]
      exact ⟨i, by omega, hiv⟩

public theorem bumpMarksCov_sort {h : FullHdr} {mrk : List (BitVec 8)}
    {ws1 ws1' : List (BitVec 32)}
    (hws1_len : ws1.length = 2 * h.max_vars.toNat)
    (hws1'_len : ws1'.length = 2 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hcov : BumpMarksCov h mrk ws1)
    (hpm : (ws1'.take h.min_clr_len.toNat).Perm (ws1.take h.min_clr_len.toNat))
    (hcov' : ∀ k < h.min_clr_len.toNat, (ws1'[k]?.getD 0#32).toNat < h.cur_vars.toNat) :
    BumpMarksCov h mrk ws1' := by
  have hmcl_le := hcov.1
  have hle1 : h.min_clr_len.toNat ≤ ws1.length := by rw [hws1_len]; omega
  have hle2 : h.min_clr_len.toNat ≤ ws1'.length := by rw [hws1'_len]; omega
  refine ⟨hmcl_le, (hpm.map BitVec.toNat).nodup_iff.mpr hcov.2.1, ?_, ?_⟩
  · intro k hk
    refine ⟨hcov' k hk, ?_⟩
    have hmem : (ws1'[k]?.getD 0#32).toNat ∈ (ws1'.take h.min_clr_len.toNat).map BitVec.toNat :=
      (mem_map_take_iff hle2).mpr ⟨k, hk, rfl⟩
    rw [(hpm.map BitVec.toNat).mem_iff, mem_map_take_iff hle1] at hmem
    obtain ⟨j, hj, hjv⟩ := hmem
    rw [← hjv]
    exact (hcov.2.2.1 j hj).2
  · intro v hv hmrk
    obtain ⟨i, hi, hiv⟩ := hcov.2.2.2 v hv hmrk
    have hmem : v ∈ (ws1.take h.min_clr_len.toNat).map BitVec.toNat :=
      (mem_map_take_iff hle1).mpr ⟨i, hi, hiv⟩
    rw [← (hpm.map BitVec.toNat).mem_iff, mem_map_take_iff hle2] at hmem
    exact hmem

public theorem bumpMarksCov_congr_hdr {h h' : FullHdr} {mrk : List (BitVec 8)}
    {ws1 : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars) (hmv : h'.max_vars = h.max_vars)
    (hmcl : h'.min_clr_len = h.min_clr_len) (hcov : BumpMarksCov h mrk ws1) :
    BumpMarksCov h' mrk ws1 := by
  unfold BumpMarksCov at hcov ⊢
  rw [hcv, hmv, hmcl]
  exact hcov

/-- Framed score-rescaling call contract parameterized by `P`. -/
@[expose] public def BumpScoreCallSpecWith
    (P : BitVec 64 → FullHdr → List (BitVec 64) → (Mem 64 → Prop) → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      ScoreOk h sc ∧ P hp h sc R ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

/-- Framed `kissat_bump_variable` call contract parameterized by `P`. -/
@[expose] public def BumpVariableSpecWith
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 64) →
      (Mem 64 → Prop) → Prop) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (hpArr psArr : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      BumpVarOk h hpArr psArr sc ∧ P hp h hpArr psArr sc R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.heap hpArr ⋆
        array (t := i32) h.pos psArr ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (hp' ps' : List (BitVec 32)) (sc' : List (BitVec 64))
        (m' : Mem 64),
        hp'.length = hpArr.length → ps'.length = psArr.length → sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array (t := i32) h.heap hp' ⋆
          array (t := i32) h.pos ps' ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

/-- Framed `kissat_reassign_queue_stamps` call contract parameterized by `P`. -/
@[expose] public def ReassignQueueStampsSpecWith
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop) :
    Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (qn qs : List (BitVec 32)) (R : Mem 64 → Prop),
      QueueReassignOk h qn qs ∧ P hp h qn qs R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ (qcs' qss' : BitVec 64) (qs' : List (BitVec 32)) (m' : Mem 64),
        qs'.length = qs.length →
        (Eq (((h.set_q_cur_stamp qcs').set_q_search_stamp qss').At hp) ⋆
          array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs' ⋆ R) m' →
        Q () m'

/-- Framed `kissat_move_to_front` call contract parameterized by `P`. -/
@[expose] public def MoveToFrontSpecWith
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 8) → (Mem 64 → Prop) → Prop) : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (qp qn qs : List (BitVec 32)) (vals : List (BitVec 8))
      (R : Mem 64 → Prop),
      MoveToFrontOk h qp qn qs vals ∧ P hp h qp qn qs vals R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
        array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m ∧
      ∀ (qp' qn' qs' : List (BitVec 32)) (qf' ql' qcs' qsi' qss' : BitVec 64) (m' : Mem 64),
        qp'.length = qp.length → qn'.length = qn.length → qs'.length = qs.length →
        (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆
          array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
          array (t := i32) h.q_stamp qs' ⋆ array (t := i8) h.values vals ⋆ R) m' →
        Q () m'

/-- Framed `kissat_sort_bump_queue` call contract parameterized by `P`. -/
@[expose] public def SortBumpQueueSpecWith
    (P : BitVec 64 → FullHdr → List (BitVec 32) → List (BitVec 32) → List (BitVec 32) →
      List (BitVec 32) → List (BitVec 32) → (Mem 64 → Prop) → Prop) : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (qs ana rp ws sb : List (BitVec 32)) (R : Mem 64 → Prop),
      SortBumpQueuePre h qs ana rp ws sb n ∧ P hp h qs ana rp ws sb R ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
        array (t := i32) h.scratch_buf sb ⋆ R) m ∧
      ∀ (ana' rp' ws' sb' : List (BitVec 32)) (m' : Mem 64),
        SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
        (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
          array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
          array (t := i32) h.scratch_buf sb' ⋆ R) m' →
        Q () m'

end LeanQbe.T.Examples.Kissat.Proofs.Bump
