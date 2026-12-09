/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_scan_candidates
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.FilterHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0

/-!
# Helpers for `kissat_factor_scan_candidates` (`Proofs.Factor.ScanHelpers`)

Pure BitVec, `ScanArBvaqInv`, `ScanLmBit4Inv`, `ScanCandsOk`, `FactorWatchSliceOk`, and
`ScanMem` framing helpers (`0` `public section`, `0` `FullMem`, `0` `Src.*` / `Proof.*` imports,
`0` `*_wp` theorems).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. BitVec & Watch Slice Helpers -/

public theorem scan_bv8_or4 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 4#32) = x ||| 4#8 := by
  revert x; decide

public theorem scan_bv8_and_fb (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 251#32) = x &&& ~~~4#8 := by
  revert x; decide

public theorem scan_bv8_sext_eq_zero_iff (x : BitVec 8) :
    BitVec.signExtend 32 x = BitVec.signExtend 32 (BitVec.setWidth 8 0#32) ↔ x = 0#8 := by
  revert x; decide

public theorem scan_bv8_bit4_zero_of_and_5 {x : BitVec 8}
    (h : (BitVec.setWidth 32 x &&& 5#32) = 0#32) : (x &&& 4#8) = 0#8 := by
  revert x h; decide

public theorem scan_bv8_bit2_zero_of_u32 {x : BitVec 8}
    (h : (BitVec.setWidth 32 x &&& 2#32) = 0#32) : (x &&& 2#8) = 0#8 := by
  revert x h; decide

public theorem scan_bv32_bvaq_zero_of_and_0248 {w : BitVec 32}
    (h : (w &&& 0x02480000#32) = 0#32) : (w &&& 0x02000000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x02000000#32) h
  rwa [BitVec.and_assoc, show (0x02480000#32 &&& 0x02000000#32) = 0x02000000#32 from rfl,
    BitVec.zero_and] at h1

public theorem scan_bv32_garb_zero_of_and_0248 {w : BitVec 32}
    (h : (w &&& 0x02480000#32) = 0#32) : (w &&& 0x00080000#32) = 0#32 := by
  have h1 := congrArg (· &&& 0x00080000#32) h
  rwa [BitVec.and_assoc, show (0x02480000#32 &&& 0x00080000#32) = 0x00080000#32 from rfl,
    BitVec.zero_and] at h1

public theorem scan_bv32_or_bvaq_garb (w : BitVec 32) :
    ((w ||| 0x02000000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) :=
  filter_bv32_or_bvaq_garb w

public theorem scan_bv32_clear_bvaq_cancel {w : BitVec 32} (hb0 : (w &&& 0x02000000#32) = 0#32) :
    (w ||| 0x02000000#32) &&& ~~~0x02000000#32 = w :=
  filter_bv32_bvaq_roundtrip hb0

public theorem scan_bv8_or4_and_fb {b : BitVec 8} (h0 : (b &&& 4#8) = 0#8) :
    (b ||| 4#8) &&& ~~~4#8 = b := by
  revert b h0; decide

public theorem scan_bin_slice_step {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {qNat p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws qNat p (endNat - p))
    (hlt : p < endNat) (hlen : p < ws.length) :
    FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) ∧
    ((ws[p] &&& 0x80000000#32) ≠ 0#32 →
      (cnfOfClauses F_cur).EntailsClause (cnfClause [qNat, (ws[p] &&& 0x7FFFFFFF#32).toNat]) ∧
      (ws[p] &&& 0x7FFFFFFF#32).toNat < 2 * cv) := by
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => exact absurd hrem (by omega)
  | bin hw hflg hns hlt2 hent hrest =>
    rw [List.getElem?_eq_getElem hlen] at hw
    cases hw
    have hrest' : FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) := by
      rw [show endNat - (p + 1) = (endNat - p) - 1 from by omega, hrem, Nat.add_sub_cancel]
      exact hrest
    exact ⟨hrest', fun _ => ⟨hent, hlt2⟩⟩
  | occ hw hflg _ _ hrest =>
    rw [List.getElem?_eq_getElem hlen] at hw
    cases hw
    have hrest' : FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) := by
      rw [show endNat - (p + 1) = (endNat - p) - 1 from by omega, hrem, Nat.add_sub_cancel]
      exact hrest
    exact ⟨hrest', fun hne2 => absurd hflg hne2⟩

public theorem scan_occ_slice_info {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {qNat p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws qNat p (endNat - p))
    (hlt : p < endNat) (hlen : p < ws.length) (hbin0 : (ws[p] &&& 0x80000000#32) = 0#32) :
    ws[p].toNat ∈ arenaClauseRefs ar al ∧
    FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) := by
  generalize hrem : endNat - p = rem at hs
  cases hs with
  | empty => exact absurd hrem (by omega)
  | bin hw hflg _ _ _ _ =>
    rw [List.getElem?_eq_getElem hlen] at hw
    cases hw
    exact absurd hbin0 hflg
  | occ hw _ _ href hrest =>
    rw [List.getElem?_eq_getElem hlen] at hw
    cases hw
    have hrest' : FactorWatchSliceOk F_cur cv al ar ws qNat (p + 1) (endNat - (p + 1)) := by
      rw [show endNat - (p + 1) = (endNat - p) - 1 from by omega, hrem, Nat.add_sub_cancel]
      exact hrest
    exact ⟨href, hrest'⟩

public theorem scan_watch_shl_bounds {h : FullHdr} {wv : List (BitVec 32)} {x : BitVec 32}
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat) (hmv_lt : h.max_vars.toNat < 2 * dimacsBound)
    (hwv_len : wv.length = 4 * h.max_vars.toNat) (hx : x.toNat < 2 * h.cur_vars.toNat) :
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat ∧
    (BitVec.setWidth 64 x <<< (1 : Nat)).toNat < wv.length ∧
    (BitVec.setWidth 64 x <<< 1#64 + 1#64).toNat < wv.length ∧
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat ∧
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat < wv.length ∧
    (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32 + 1#64).toNat < wv.length := by
  unfold dimacsBound at hmv_lt
  have hshl : (BitVec.setWidth 64 x <<< (1 : Nat)).toNat = 2 * x.toNat := by
    simp only [BitVec.toNat_shiftLeft, BitVec.toNat_setWidth]
    have : x.toNat < 2 ^ 63 := by omega
    omega
  have hshl_bv : (BitVec.setWidth 64 x <<< 1#64).toNat = 2 * x.toNat := hshl
  have hshl_se : (BitVec.setWidth 64 x <<< BitVec.signExtend 64 1#32).toNat = 2 * x.toNat := hshl
  have hlt1 : (BitVec.setWidth 64 x <<< 1#64 + 1#64).toNat < wv.length := by
    rw [hwv_len, BitVec.toNat_add, hshl_bv, show (1#64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega)]; omega
  refine ⟨hshl, by rw [hwv_len, hshl]; omega, hlt1, hshl_se,
    by rw [hwv_len, hshl_se]; omega, hlt1⟩

public theorem scan_watch_vec_ends {h : FullHdr} {wv : List (BitVec 32)} {q : Nat}
    (hwv_len : wv.length = 4 * h.max_vars.toNat) (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwcap_lt : h.wcap.toNat < 2 * dimacsBound) (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hq : q < 2 * h.cur_vars.toNat) (hbd : watchOff wv q + watchSize wv q ≤ h.wlen.toNat) :
    (BitVec.setWidth 64 (wv[2 * q]'(by rw [hwv_len]; omega))).toNat = watchOff wv q ∧
    (BitVec.setWidth 64 (wv[2 * q + 1]'(by rw [hwv_len]; omega))).toNat = watchSize wv q ∧
    (BitVec.setWidth 64 (wv[2 * q]'(by rw [hwv_len]; omega)) +
      BitVec.setWidth 64 (wv[2 * q + 1]'(by rw [hwv_len]; omega))).toNat =
      watchOff wv q + watchSize wv q := by
  unfold dimacsBound at hwcap_lt
  have h0 : (BitVec.setWidth 64 (wv[2 * q]'(by rw [hwv_len]; omega))).toNat = watchOff wv q := by
    rw [BitVec.toNat_setWidth, watchOff, List.getElem?_eq_getElem (by rw [hwv_len]; omega),
      Option.getD_some, Nat.mod_eq_of_lt (by
        have := (wv[2 * q]'(by rw [hwv_len]; omega)).isLt; omega)]
  have h1 : (BitVec.setWidth 64 (wv[2 * q + 1]'(by rw [hwv_len]; omega))).toNat =
      watchSize wv q := by
    rw [BitVec.toNat_setWidth, watchSize, List.getElem?_eq_getElem (by rw [hwv_len]; omega),
      Option.getD_some, Nat.mod_eq_of_lt (by
        have := (wv[2 * q + 1]'(by rw [hwv_len]; omega)).isLt; omega)]
  exact ⟨h0, h1, by rw [BitVec.toNat_add, h0, h1, Nat.mod_eq_of_lt (by omega)]⟩

/-! ## 2. `ScanArBvaqInv` (BVA-Q Trail Invariant for `work_stk2` & `arena`) -/

@[expose] public def ScanArBvaqInv (h : FullHdr) (vs : ArrVals) (lo hi : Nat)
    (ql ar : List (BitVec 32)) : Prop :=
  ar.length = h.arena_cap.toNat ∧ ql.length = 2 * h.max_vars.toNat ∧
  lo ≤ hi ∧ hi ≤ h.max_vars.toNat ∧
  (∀ t, lo ≤ t → t < hi →
    (ql[t]?.getD 0#32).toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
    (ql[t]?.getD 0#32).toNat < h.arena_cap.toNat ∧
    (vs.arena[(ql[t]?.getD 0#32).toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
    ar[(ql[t]?.getD 0#32).toNat]? =
      some (vs.arena[(ql[t]?.getD 0#32).toNat]?.getD 0#32 ||| 0x02000000#32)) ∧
  (∀ t1 t2, lo ≤ t1 → t1 < t2 → t2 < hi → ql[t1]?.getD 0#32 ≠ ql[t2]?.getD 0#32) ∧
  (∀ idx < h.arena_cap.toNat, ar[idx]? = vs.arena[idx]? ∨
    (∃ t, lo ≤ t ∧ t < hi ∧
      (ql[t]?.getD 0#32).toNat = idx ∧
      (vs.arena[idx]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
      ar[idx]? = some (vs.arena[idx]?.getD 0#32 ||| 0x02000000#32)))

public theorem scanArBvaqInv_init {h : FullHdr} {vs : ArrVals}
    (har : vs.arena.length = h.arena_cap.toNat)
    (hql : vs.work_stk2.length = 2 * h.max_vars.toNat) :
    ScanArBvaqInv h vs 0 0 vs.work_stk2 vs.arena :=
  ⟨har, hql, Nat.le_refl _, Nat.zero_le _, fun _ _ ht => by omega,
    fun _ _ _ _ ht => by omega, fun _ _ => Or.inl rfl⟩

public theorem scanArBvaqInv_congr_pt {h : FullHdr} {vs : ArrVals} {lo hi : Nat}
    {ql ar : List (BitVec 32)} (hinv : ScanArBvaqInv h vs lo hi ql ar) :
    ∀ idx < h.arena_cap.toNat, ar[idx]? = vs.arena[idx]? ∨
      ((vs.arena[idx]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
        ar[idx]? = some (vs.arena[idx]?.getD 0#32 ||| 0x02000000#32)) := by
  intro idx hidx
  rcases hinv.2.2.2.2.2.2 idx hidx with h_eq | ⟨_, _, _, _, hb, har_idx⟩
  · exact Or.inl h_eq
  · exact Or.inr ⟨hb, har_idx⟩

public theorem scanArBvaqInv_clause_eq {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {lo hi r : Nat} {ql ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hinv : ScanArBvaqInv h vs lo hi ql ar)
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    ar[r + 2]? = vs.arena[r + 2]? ∧
    ∀ j < arenaClauseSize vs.arena r, ar[r + 3 + j]? = vs.arena[r + 3 + j]? := by
  have hwf := ha.refs_wf r hr
  have hgt : ∀ idx, r < idx → idx < r + 3 + arenaClauseSize vs.arena r →
      ar[idx]? = vs.arena[idx]? := by
    intro idx hlt1 hlt2
    have hcap : idx < h.arena_cap.toNat := by
      have h1 := hwf.2.2.1; have h2 := hwf.2.2.2.1; omega
    rcases hinv.2.2.2.2.2.2 idx hcap with heq | ⟨t, ht1, ht2, heqt, _⟩
    · exact heq
    · have ht_mem := (hinv.2.2.2.2.1 t ht1 ht2).1
      rw [heqt] at ht_mem
      have hdisj := arenaScanRefs_disjoint hr ht_mem hlt1
      have h1 := hwf.2.2.1; omega
  exact ⟨hgt (r + 2) (by omega) (by have := hwf.2.1; omega),
    fun j hj => hgt (r + 3 + j) (by omega) (by omega)⟩

public theorem scanArBvaqInv_set_ql_hi {h : FullHdr} {vs : ArrVals} {lo hi idx : Nat}
    {ql ar : List (BitVec 32)} (hinv : ScanArBvaqInv h vs lo hi ql ar)
    (hhi : hi ≤ idx) (v : BitVec 32) :
    ScanArBvaqInv h vs lo hi (ql.set idx v) ar := by
  rcases hinv with ⟨har_l, hql_l, hlo, hhi_le, hmem, hnd, hpt⟩
  refine ⟨har_l, by simp [hql_l], hlo, hhi_le, fun t ht1 ht2 => ?_, fun t1 t2 ht1 h12 ht2 => ?_,
    fun i hi_cap => ?_⟩
  · have hne : idx ≠ t := by omega
    simpa [List.getElem?_set_ne hne] using hmem t ht1 ht2
  · have h1 : idx ≠ t1 := by omega
    have h2 : idx ≠ t2 := by omega
    simpa [List.getElem?_set_ne h1, List.getElem?_set_ne h2] using hnd t1 t2 ht1 h12 ht2
  · rcases hpt i hi_cap with heq | ⟨t, ht1, ht2, hwt, hbv, hset⟩
    · exact Or.inl heq
    · refine Or.inr ⟨t, ht1, ht2, ?_, hbv, hset⟩
      rw [List.getElem?_set_ne (by omega)]; exact hwt

private theorem scan_bv32_or_bvaq_nz (a : BitVec 32) :
    (a ||| 0x02000000#32) &&& 0x02000000#32 ≠ 0#32 := by
  intro h; have h1 := congrArg (·[25]) h; revert h1; simp

public theorem scanArBvaqInv_push {h : FullHdr} {vs : ArrVals} {nql : Nat}
    {ql ar : List (BitVec 32)} {dr : BitVec 32}
    (hinv : ScanArBvaqInv h vs 0 nql ql ar)
    (hnq_lt : nql < h.max_vars.toNat)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_cap : dr.toNat < h.arena_cap.toNat)
    (hdr_nbvaq : (ar[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32) :
    ScanArBvaqInv h vs 0 (nql + 1) (ql.set nql dr)
      (ar.set dr.toNat (ar[dr.toNat]?.getD 0#32 ||| 0x02000000#32)) := by
  rcases hinv with ⟨har_l, hql_l, _, _, hmem, hnd, hpt⟩
  have hvs_eq : ar[dr.toNat]? = vs.arena[dr.toNat]? := by
    rcases hpt dr.toNat hdr_cap with heq | ⟨_, _, _, _, _, hset⟩
    · exact heq
    · rw [hset, Option.getD_some] at hdr_nbvaq
      exact absurd hdr_nbvaq (scan_bv32_or_bvaq_nz _)
  have hvs_b0 : (vs.arena[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 := by
    simpa [hvs_eq] using hdr_nbvaq
  have har_cur : (ar[dr.toNat]?.getD 0#32 ||| 0x02000000#32) =
      (vs.arena[dr.toNat]?.getD 0#32 ||| 0x02000000#32) := by rw [hvs_eq]
  have hne_prev : ∀ t < nql, ql[t]?.getD 0#32 ≠ dr := by
    intro t ht heq
    have hm := hmem t (Nat.zero_le _) ht
    rw [heq] at hm
    rw [hm.2.2.2, Option.getD_some] at hdr_nbvaq
    exact scan_bv32_or_bvaq_nz _ hdr_nbvaq
  refine ⟨by simp [har_l], by simp [hql_l], Nat.zero_le _, by omega, fun t ht1 ht2 => ?_,
    fun t1 t2 ht1 h12 ht2 => ?_, fun idx hidx => ?_⟩
  · by_cases heq : t = nql
    · subst heq
      rw [List.getElem?_set_self (by rw [hql_l]; omega), Option.getD_some,
        List.getElem?_set_self (by rw [har_l]; exact hdr_cap), har_cur]
      exact ⟨hdr_ref, hdr_cap, hvs_b0, rfl⟩
    · have ht_lt : t < nql := by omega
      have hm := hmem t (Nat.zero_le _) ht_lt
      have hne_d : (ql[t]?.getD 0#32).toNat ≠ dr.toNat := fun hnat =>
        hne_prev t ht_lt (BitVec.eq_of_toNat_eq hnat)
      rw [List.getElem?_set_ne (by omega : nql ≠ t), List.getElem?_set_ne hne_d.symm]
      exact hm
  · by_cases h2 : t2 = nql
    · subst h2
      rw [List.getElem?_set_self (by rw [hql_l]; omega), Option.getD_some,
        List.getElem?_set_ne (by omega)]
      exact hne_prev t1 (by omega)
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hnd t1 t2 ht1 h12 (by omega)
  · by_cases hidx_eq : idx = dr.toNat
    · subst hidx_eq
      refine Or.inr ⟨nql, Nat.zero_le _, Nat.lt_succ_self _, ?_, hvs_b0, ?_⟩
      · rw [List.getElem?_set_self (by rw [hql_l]; omega), Option.getD_some]
      · rw [List.getElem?_set_self (by rw [har_l]; exact hdr_cap), har_cur]
    · rw [List.getElem?_set_ne (Ne.symm hidx_eq)]
      rcases hpt idx hidx with heq | ⟨t, ht1, ht2, hwt, hbv, hset⟩
      · exact Or.inl heq
      · refine Or.inr ⟨t, ht1, by omega, ?_, hbv, hset⟩
        rw [List.getElem?_set_ne (by omega)]; exact hwt

public theorem scanArBvaqInv_clear_step {h : FullHdr} {vs : ArrVals} {lo hi : Nat}
    {ql ar : List (BitVec 32)}
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hinv : ScanArBvaqInv h vs lo hi ql ar) (hlo : lo < hi) :
    let w := ql[lo]?.getD 0#32
    w.toNat < ar.length ∧
    ScanArBvaqInv h vs (lo + 1) hi ql
      (ar.set w.toNat (ar[w.toNat]?.getD 0#32 &&& ~~~0x02000000#32)) := by
  intro w
  rcases hinv with ⟨har_l, hql_l, hlo_le, hhi_le, hmem, hnd, hpt⟩
  have hm := hmem lo (Nat.le_refl _) hlo
  have hw_lt : w.toNat < ar.length := by rw [har_l]; exact hm.2.1
  have hcl_eq : (ar[w.toNat]?.getD 0#32 &&& ~~~0x02000000#32) =
      vs.arena[w.toNat]?.getD 0#32 := by
    rw [hm.2.2.2, Option.getD_some]; exact scan_bv32_clear_bvaq_cancel hm.2.2.1
  refine ⟨hw_lt, ⟨by simp [har_l], hql_l, hlo, hhi_le, fun t ht1 ht2 => ?_,
    fun t1 t2 ht1 h12 ht2 => hnd t1 t2 (by omega) h12 ht2, fun idx hidx => ?_⟩⟩
  · have hmt := hmem t (by omega) ht2
    have hne : w.toNat ≠ (ql[t]?.getD 0#32).toNat := fun hnat =>
      hnd lo t (Nat.le_refl _) (by omega) ht2 (BitVec.eq_of_toNat_eq hnat)
    rw [List.getElem?_set_ne hne]; exact hmt
  · by_cases heq : idx = w.toNat
    · subst heq; refine Or.inl ?_
      rw [List.getElem?_set_self hw_lt, hcl_eq, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      rcases hpt idx hidx with h_orig | ⟨t, ht1, ht2, hwt, hbv, hset⟩
      · exact Or.inl h_orig
      · by_cases ht_lo : t = lo
        · subst ht_lo; exact absurd hwt.symm heq
        · exact Or.inr ⟨t, by omega, ht2, hwt, hbv, hset⟩

public theorem scanArBvaqInv_done {h : FullHdr} {vs : ArrVals} {nql : Nat}
    {ql ar : List (BitVec 32)}
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hinv : ScanArBvaqInv h vs nql nql ql ar) : ar = vs.arena := by
  apply List.ext_getElem (by rw [hinv.1, har_len])
  intro i hi1 _
  have h1 : i < h.arena_cap.toNat := by rwa [← hinv.1]
  rcases hinv.2.2.2.2.2.2 i h1 with heq | ⟨t, ht1, ht2, _⟩
  · rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega)] at heq
    exact Option.some.inj heq
  · omega

/-! ## 3. `ScanLmBit4Inv` & Bit-4 Clear Invariant for `work_stk2` & `lit_mark` -/

public theorem lmBit2Inv_preserves_bit4 {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {qw lo hi : Nat}
    (hlm : LmBit2Inv h ar lm0 qw lo hi lm) {l : Nat} (hl : l < 2 * h.max_vars.toNat) :
    (lm[l]?.getD 0#8 &&& 4#8) = (lm0[l]?.getD 0#8 &&& 4#8) := by
  have h1 := congrArg (· &&& 4#8) (hlm.2.1 l hl)
  have h2 : ∀ x : BitVec 8, (x &&& ~~~2#8) &&& 4#8 = x &&& 4#8 := by decide
  rw [h2, h2] at h1
  exact h1

@[expose] public def ScanLmBit4Inv (h : FullHdr) (lm0 : List (BitVec 8))
    (ql : List (BitVec 32)) (lo hi : Nat) (lm : List (BitVec 8)) : Prop :=
  lm.length = 2 * h.max_vars.toNat ∧ ql.length = 2 * h.max_vars.toNat ∧
  lo ≤ hi ∧ hi ≤ h.max_vars.toNat ∧
  (∀ t, lo ≤ t → t < hi →
    (ql[h.max_vars.toNat + t]?.getD 0#32).toNat < 2 * h.max_vars.toNat ∧
    (lm[(ql[h.max_vars.toNat + t]?.getD 0#32).toNat]?.getD 0#8 &&& 4#8) = 4#8) ∧
  (∀ t1 t2, lo ≤ t1 → t1 < t2 → t2 < hi →
    ql[h.max_vars.toNat + t1]?.getD 0#32 ≠ ql[h.max_vars.toNat + t2]?.getD 0#32) ∧
  (∀ l < 2 * h.max_vars.toNat, lm[l]? = lm0[l]? ∨
    (∃ t, lo ≤ t ∧ t < hi ∧
      (ql[h.max_vars.toNat + t]?.getD 0#32).toNat = l ∧
      (lm0[l]?.getD 0#8 &&& 4#8) = 0#8 ∧
      lm[l]? = some (lm0[l]?.getD 0#8 ||| 4#8)))

public theorem scanLmBit4Inv_init {h : FullHdr} {lm0 : List (BitVec 8)}
    {ql : List (BitVec 32)} (hlm : lm0.length = 2 * h.max_vars.toNat)
    (hql : ql.length = 2 * h.max_vars.toNat) :
    ScanLmBit4Inv h lm0 ql 0 0 lm0 :=
  ⟨hlm, hql, Nat.le_refl _, Nat.zero_le _, fun _ _ ht => by omega,
    fun _ _ _ _ ht => by omega, fun _ _ => Or.inl rfl⟩

public theorem scanLmBit4Inv_set_ql_lo {h : FullHdr} {lm0 : List (BitVec 8)}
    {ql : List (BitVec 32)} {lo hi idx : Nat} {lm : List (BitVec 8)}
    (hinv : ScanLmBit4Inv h lm0 ql lo hi lm) (hidx : idx < h.max_vars.toNat) (v : BitVec 32) :
    ScanLmBit4Inv h lm0 (ql.set idx v) lo hi lm := by
  rcases hinv with ⟨hlm_l, hql_l, hlo, hhi, hmem, hnd, hpt⟩
  refine ⟨hlm_l, by simp [hql_l], hlo, hhi, fun t ht1 ht2 => ?_, fun t1 t2 ht1 h12 ht2 => ?_,
    fun l hl => ?_⟩
  · have hne : idx ≠ h.max_vars.toNat + t := by omega
    simpa [List.getElem?_set_ne hne] using hmem t ht1 ht2
  · rw [List.getElem?_set_ne (by omega : idx ≠ _), List.getElem?_set_ne (by omega : idx ≠ _)]
    exact hnd t1 t2 ht1 h12 ht2
  · rcases hpt l hl with heq | ⟨t, ht1, ht2, hwt, hbv, hset⟩
    · exact Or.inl heq
    · refine Or.inr ⟨t, ht1, ht2, ?_, hbv, hset⟩
      rw [List.getElem?_set_ne (by omega)]; exact hwt

private theorem scan_bv8_or4_nz (b : BitVec 8) : (b ||| 4#8) &&& 4#8 ≠ 0#8 := by
  revert b; decide

private theorem scan_bv8_or4_bit4 {b : BitVec 8} (h0 : (b &&& 4#8) = 0#8) :
    (b ||| 4#8) &&& 4#8 = 4#8 := by
  revert b h0; decide

public theorem scanLmBit4Inv_push {h : FullHdr} {lm0 : List (BitVec 8)}
    {ql : List (BitVec 32)} {nnou : Nat} {lm : List (BitVec 8)} {cand : BitVec 32}
    (hinv : ScanLmBit4Inv h lm0 ql 0 nnou lm)
    (hnn_lt : nnou < h.max_vars.toNat)
    (hcand_lt : cand.toNat < 2 * h.max_vars.toNat)
    (hcand_b4 : (lm[cand.toNat]?.getD 0#8 &&& 4#8) = 0#8) :
    ScanLmBit4Inv h lm0 (ql.set (h.max_vars.toNat + nnou) cand) 0 (nnou + 1)
      (lm.set cand.toNat (lm[cand.toNat]?.getD 0#8 ||| 4#8)) := by
  rcases hinv with ⟨hlm_l, hql_l, _, _, hmem, hnd, hpt⟩
  have hlm_eq : lm[cand.toNat]? = lm0[cand.toNat]? := by
    rcases hpt cand.toNat hcand_lt with heq | ⟨_, _, _, _, _, hset⟩
    · exact heq
    · rw [hset, Option.getD_some] at hcand_b4
      exact absurd hcand_b4 (scan_bv8_or4_nz _)
  have hlm0_b4 : (lm0[cand.toNat]?.getD 0#8 &&& 4#8) = 0#8 := by simpa [hlm_eq] using hcand_b4
  have hlm_set_val : (lm[cand.toNat]?.getD 0#8 ||| 4#8) = (lm0[cand.toNat]?.getD 0#8 ||| 4#8) := by
    rw [hlm_eq]
  have hne_prev : ∀ t < nnou, ql[h.max_vars.toNat + t]?.getD 0#32 ≠ cand := by
    intro t ht heq
    have hm := hmem t (Nat.zero_le _) ht
    rw [heq] at hm; rw [hm.2] at hcand_b4; revert hcand_b4; decide
  refine ⟨by simp [hlm_l], by simp [hql_l], Nat.zero_le _, by omega, fun t ht1 ht2 => ?_,
    fun t1 t2 ht1 h12 ht2 => ?_, fun l hl => ?_⟩
  · by_cases heq : t = nnou
    · subst heq
      rw [List.getElem?_set_self (by rw [hql_l]; omega), Option.getD_some,
        List.getElem?_set_self (by rw [hlm_l]; exact hcand_lt), Option.getD_some, hlm_set_val]
      exact ⟨hcand_lt, scan_bv8_or4_bit4 hlm0_b4⟩
    · have ht_lt : t < nnou := by omega
      have hm := hmem t (Nat.zero_le _) ht_lt
      have hne_c : (ql[h.max_vars.toNat + t]?.getD 0#32).toNat ≠ cand.toNat := fun hnat =>
        hne_prev t ht_lt (BitVec.eq_of_toNat_eq hnat)
      rw [List.getElem?_set_ne (by omega : h.max_vars.toNat + nnou ≠ h.max_vars.toNat + t),
        List.getElem?_set_ne hne_c.symm]
      exact hm
  · by_cases h2 : t2 = nnou
    · subst h2
      rw [List.getElem?_set_self (by rw [hql_l]; omega), Option.getD_some,
        List.getElem?_set_ne (by omega)]
      exact hne_prev t1 (by omega)
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hnd t1 t2 ht1 h12 (by omega)
  · by_cases hle : l = cand.toNat
    · subst hle
      refine Or.inr ⟨nnou, Nat.zero_le _, Nat.lt_succ_self _, ?_, hlm0_b4, ?_⟩
      · rw [List.getElem?_set_self (by rw [hql_l]; omega), Option.getD_some]
      · rw [List.getElem?_set_self (by rw [hlm_l]; exact hcand_lt), hlm_set_val]
    · rw [List.getElem?_set_ne (Ne.symm hle)]
      rcases hpt l hl with heq | ⟨t, ht1, ht2, hwt, hbv, hset⟩
      · exact Or.inl heq
      · refine Or.inr ⟨t, ht1, by omega, ?_, hbv, hset⟩
        rw [List.getElem?_set_ne (by omega)]; exact hwt

public theorem scanLmBit4Inv_clear_step {h : FullHdr} {lm0 : List (BitVec 8)}
    {ql : List (BitVec 32)} {lo hi : Nat} {lm : List (BitVec 8)}
    (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b4 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 4#8) = 0#8)
    (hinv : ScanLmBit4Inv h lm0 ql lo hi lm) (hlo : lo < hi) :
    let c := ql[h.max_vars.toNat + lo]?.getD 0#32
    c.toNat < lm.length ∧
    ScanLmBit4Inv h lm0 ql (lo + 1) hi
      (lm.set c.toNat (lm[c.toNat]?.getD 0#8 &&& ~~~4#8)) := by
  intro c
  rcases hinv with ⟨hlm_l, hql_l, hlo_le, hhi_le, hmem, hnd, hpt⟩
  have hm := hmem lo (Nat.le_refl _) hlo
  have hc_lt : c.toNat < lm.length := by rw [hlm_l]; exact hm.1
  have hcl_eq : (lm[c.toNat]?.getD 0#8 &&& ~~~4#8) = lm0[c.toNat]?.getD 0#8 := by
    rcases hpt c.toNat hm.1 with heq | ⟨_, _, _, _, hbv, hset⟩
    · have h0 := hlm0_b4 c.toNat hm.1
      rw [← heq] at h0; rw [h0] at hm; exact absurd hm.2 (by decide)
    · rw [hset, Option.getD_some]; exact scan_bv8_or4_and_fb hbv
  refine ⟨hc_lt, ⟨by simp [hlm_l], hql_l, hlo, hhi_le, fun t ht1 ht2 => ?_,
    fun t1 t2 ht1 h12 ht2 => hnd t1 t2 (by omega) h12 ht2, fun l hl => ?_⟩⟩
  · have hmt := hmem t (by omega) ht2
    have hne : c.toNat ≠ (ql[h.max_vars.toNat + t]?.getD 0#32).toNat := fun hnat =>
      hnd lo t (Nat.le_refl _) (by omega) ht2 (BitVec.eq_of_toNat_eq hnat)
    rw [List.getElem?_set_ne hne]; exact hmt
  · by_cases heq : l = c.toNat
    · subst heq; refine Or.inl ?_
      rw [List.getElem?_set_self hc_lt, hcl_eq, List.getElem?_eq_getElem (by omega),
        Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm heq)]
      rcases hpt l hl with h_orig | ⟨t, ht1, ht2, hwt, hbv, hset⟩
      · exact Or.inl h_orig
      · by_cases ht_lo : t = lo
        · subst ht_lo; exact absurd hwt.symm heq
        · exact Or.inr ⟨t, by omega, ht2, hwt, hbv, hset⟩

public theorem scanLmBit4Inv_done {h : FullHdr} {lm0 : List (BitVec 8)}
    {ql : List (BitVec 32)} {nnou : Nat} {lm : List (BitVec 8)}
    (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hinv : ScanLmBit4Inv h lm0 ql nnou nnou lm) : lm = lm0 := by
  apply List.ext_getElem (by rw [hinv.1, hlm0_len])
  intro i hi1 _
  have h1 : i < 2 * h.max_vars.toNat := by rwa [← hinv.1]
  rcases hinv.2.2.2.2.2.2 i h1 with heq | ⟨t, ht1, ht2, _⟩
  · rw [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem (by omega)] at heq
    exact Option.some.inj heq
  · omega

/-! ## 4. `ScanCandsOk` & `ScanMem` Separation Helpers -/

@[expose] public def ScanCandsOk (h : FullHdr) (init_lits : BitVec 64) (ncntd : Nat)
    (ws1 : List (BitVec 32)) : Prop :=
  ncntd ≤ 2 * h.max_vars.toNat ∧ ws1.length = 2 * h.max_vars.toNat ∧
  ∀ i < ncntd, (ws1[i]?.getD 0#32).toNat ≤ init_lits.toNat ∧
    (ws1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat

public theorem scanCandsOk_init {h : FullHdr} {init_lits : BitVec 64}
    {ws1 : List (BitVec 32)} (hws1 : ws1.length = 2 * h.max_vars.toNat) :
    ScanCandsOk h init_lits 0 ws1 :=
  ⟨Nat.zero_le _, hws1, fun _ hi => absurd hi (Nat.not_lt_zero _)⟩

public theorem scanCandsOk_push {h : FullHdr} {init_lits : BitVec 64} {ncntd : Nat}
    {ws1 : List (BitVec 32)} {cand : BitVec 32}
    (hok : ScanCandsOk h init_lits ncntd ws1) (hlt : ncntd < 2 * h.max_vars.toNat)
    (hc_le : cand.toNat ≤ init_lits.toNat) (hc_cv : cand.toNat < 2 * h.cur_vars.toNat) :
    ScanCandsOk h init_lits (ncntd + 1) (ws1.set ncntd cand) := by
  refine ⟨by omega, by simp [hok.2.1], fun i hi => ?_⟩
  by_cases heq : i = ncntd
  · subst heq
    rw [List.getElem?_set_self (by rw [hok.2.1]; omega), Option.getD_some]
    exact ⟨hc_le, hc_cv⟩
  · rw [List.getElem?_set_ne (Ne.symm heq)]
    exact hok.2.2 i (by omega)

public abbrev ScanMem (hp : BitVec 64) (h : FullHdr) (vals_ lm : List (BitVec 8))
    (fl wvec repr ar wstk ws ws1 ws2 sb : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vals_ ⋆ array (t := i8) h.lit_mark lm ⋆
    array (t := i32) h.flags fl ⋆ array (t := i32) h.watch_vec wvec ⋆
    array (t := i32) h.repr repr ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.watch_stk wstk ⋆ array (t := i32) h.wsort ws ⋆
    array (t := i32) h.work_stk1 ws1 ⋆ array (t := i32) h.work_stk2 ws2 ⋆
    array (t := i32) h.scratch_buf sb ⋆ R

fc_unfold ScanMem

public theorem scanMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorScanArrs vs ⋆ R) m) :
    ScanMem hp h vs.values vs.lit_mark vs.flags vs.watch_vec vs.repr vs.arena vs.watch_stk
      vs.wsort vs.work_stk1 vs.work_stk2 vs.scratch_buf R m := by
  simp only [factorScanArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map] at hm
  dsimp only [ScanMem]
  framecalc

public theorem scanMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ws ws1 ws2 : List (BitVec 32)} {ant' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ScanMem hp (h.set_ant_sz ant') vs.values vs.lit_mark vs.flags vs.watch_vec vs.repr
      vs.arena vs.watch_stk ws ws1 ws2 vs.scratch_buf R m) :
    (Eq ((h.set_ant_sz ant').At hp) ⋆
      ArrSet (h.set_ant_sz ant') factorScanArrs
        (((vs.set .wsort ws).set .work_stk1 ws1).set .work_stk2 ws2) ⋆ R) m := by
  simp only [factorScanArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
    FullHdr.set_ant_sz]
  dsimp only [ScanMem, FullHdr.set_ant_sz] at hm
  framecalc

/-! ## 5. Pure BitVec, Clause-Literal, and `ScanLmBit2ClrInv` Helpers -/

public theorem scan_bv32_mask31 (x : BitVec 32) :
    (x &&& 0x7FFFFFFF#32).toNat = x.toNat % 2 ^ 31 := by
  rw [BitVec.toNat_and, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod]

public theorem scan_bv32_shr1_lt {x : BitVec 32} {n : Nat} (hx : x.toNat < 2 * n) :
    (x >>> 1#32).toNat < n := by
  have : (x >>> 1#32).toNat = x.toNat >>> 1 := by
    rw [show x >>> 1#32 = x >>> (1 : Nat) from rfl, BitVec.toNat_ushiftRight]
  rw [this, Nat.shiftRight_eq_div_pow]
  omega

public theorem scan_entry_bin {cv al : Nat} {ar : List (BitVec 32)} {w : BitVec 32}
    (hok : FactorScanEntryOk cv al ar w) (h : ¬w &&& 2147483648#32 = 0#32) :
    (w &&& 2147483647#32).toNat < 2 * cv := by
  dsimp only [FactorScanEntryOk] at hok
  split at hok <;> first | exact hok | exact absurd h ‹_›

public theorem scan_entry_occ {cv al : Nat} {ar : List (BitVec 32)} {w : BitVec 32}
    (hok : FactorScanEntryOk cv al ar w) (h : w &&& 2147483648#32 = 0#32) :
    w.toNat ∈ arenaClauseRefs ar al ∧ arenaClauseGarb ar w.toNat = false := by
  dsimp only [FactorScanEntryOk] at hok
  split at hok <;> first | exact hok | exact absurd h ‹_›

public theorem scan_arrLensOk_set {h : FullHdr} {vs : ArrVals} {ant' : BitVec 64}
    {ws ws1 ws2 : List (BitVec 32)}
    (hlen : ArrLensOk h factorScanArrs vs)
    (hws : ws.length = 2 * h.max_vars.toNat)
    (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hws2 : ws2.length = 2 * h.max_vars.toNat) :
    ArrLensOk (h.set_ant_sz ant') factorScanArrs
      (((vs.set .wsort ws).set .work_stk1 ws1).set .work_stk2 ws2) := by
  intro tag hmem
  cases tag <;> dsimp only [ArrVals.set, FullHdr.set_ant_sz] at *
  all_goals first | exact hws | exact hws1 | exact hws2 | exact hlen _ hmem

public theorem scan_bv8_and_fd (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 253#32) = x &&& ~~~2#8 := by
  revert x; decide

public theorem scan_bv8_or2 (x : BitVec 8) :
    BitVec.setWidth 8 (BitVec.setWidth 32 x ||| 2#32) = x ||| 2#8 := by
  revert x; decide

public theorem scan_bv8_bit0_ne_u32 {x : BitVec 8}
    (h : (BitVec.setWidth 32 x &&& 1#32) ≠ 0#32) : (x &&& 1#8) ≠ 0#8 := by
  intro hz; apply h
  have h1 : ∀ a : BitVec 8, BitVec.setWidth 32 a &&& 1#32 = BitVec.setWidth 32 (a &&& 1#8) := by
    decide
  rw [h1 x, hz]; rfl

public theorem scan_lm_set_eq_of_idx {lm : List (BitVec 8)} {i1 i2 : Nat}
    {f1 f2 : BitVec 8 → BitVec 8} (hi : i1 = i2) (hf : ∀ x, f1 x = f2 x)
    (hlt1 : i1 < lm.length) (hlt2 : i2 < lm.length) :
    lm.set i1 (f1 (lm[i1]'hlt1)) = lm.set i2 (f2 (lm[i2]?.getD 0#8)) := by
  subst hi; congr 1; rw [List.getElem?_eq_getElem hlt2, Option.getD_some, hf]

public theorem scan_ar_set_bvaq_eq {ar : List (BitVec 32)} {i1 i2 : Nat}
    (hi : i1 = i2) (hlt1 : i1 < ar.length) (hlt2 : i2 < ar.length) :
    ar.set i1 (ar[i1]'hlt1 ||| 0x02000000#32) =
      ar.set i2 (ar[i2]?.getD 0#32 ||| 0x02000000#32) := by
  subst hi; congr 1; rw [List.getElem?_eq_getElem hlt2, Option.getD_some]

public theorem scan_bv32_add3_add_setWidth_lt {qw j : BitVec 32} {csz alen : Nat}
    (hj : j.toNat < csz) (hqw : qw.toNat + 3 + csz ≤ alen) (hal : alen < 2 * dimacsBound) :
    (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat = qw.toNat + 3 + j.toNat := by
  unfold dimacsBound at hal
  rw [BitVec.toNat_add, BitVec.toNat_add, show (3#64).toNat = 3 from rfl,
    BitVec.toNat_setWidth, BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega),
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

public theorem scan_clause_lit_info {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar : List (BitVec 32)} {qw j : BitVec 32} {csz : Nat}
    (hhb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har'_l : ar.length = h.arena_cap.toNat)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz = arenaClauseSize vs.arena qw.toNat)
    (har_ce : ∀ t < csz, ar[qw.toNat + 3 + t]? = vs.arena[qw.toNat + 3 + t]?)
    (hj : j.toNat < csz) :
    let idx := (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat
    idx = qw.toNat + 3 + j.toNat ∧ idx < ar.length ∧
    qw.toNat + 3 + j.toNat < ar.length ∧ qw.toNat + j.toNat + 3 < ar.length ∧
    (ar[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * h.cur_vars.toNat ∧
    ar[idx]? = ar[qw.toNat + 3 + j.toNat]? ∧
    ar[qw.toNat + j.toNat + 3]? = ar[qw.toNat + 3 + j.toNat]? := by
  rcases ha.refs_wf _ hqw_ref with ⟨_, _, hwf3, hwf4, _⟩
  have har_le := hhb.arena_len_le
  have har_lt := hhb.arena_cap_lt
  have hidx := scan_bv32_add3_add_setWidth_lt (qw := qw) (j := j) (csz := csz)
    (alen := h.arena_cap.toNat) hj (by rw [hcsz_eq]; omega) har_lt
  have har_j_lt : qw.toNat + 3 + j.toNat < ar.length := by rw [har'_l, hcsz_eq] at *; omega
  have hlt_cv : (ar[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * h.cur_vars.toNat := by
    have hl' := ha.lits_lt qw.toNat hqw_ref hqw_garb _
      (filter_arena_lit_mem har_len har_le ha hqw_ref (j := j.toNat) (by rw [hcsz_eq] at hj; omega))
    rwa [← har_ce j.toNat hj] at hl'
  refine ⟨hidx, by rw [hidx]; exact har_j_lt, har_j_lt, by rw [hcsz_eq] at hj; omega, hlt_cv,
    by rw [hidx], ?_⟩
  rw [show qw.toNat + j.toNat + 3 = qw.toNat + 3 + j.toNat from by omega]

public theorem scan_garb_false_of_and_0248 {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {hi : Nat} {ql ar : List (BitVec 32)} {dr : Nat}
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hinv : ScanArBvaqInv h vs 0 hi ql ar)
    (hdr_ref : dr ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hand0 : (ar[dr]?.getD 0#32 &&& 0x02480000#32) = 0#32) :
    arenaClauseGarb vs.arena dr = false ∧
    (ar[dr]?.getD 0#32 &&& 0x02000000#32) = 0#32 := by
  have hwf := ha.refs_wf dr hdr_ref
  have hcap : dr < h.arena_cap.toNat := by omega
  have hvs_b0 : (vs.arena[dr]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    have hg := scan_bv32_garb_zero_of_and_0248 hand0
    rcases scanArBvaqInv_congr_pt hinv dr hcap with heq | ⟨_, har_eq⟩
    · rwa [← heq]
    · rwa [har_eq, Option.getD_some, scan_bv32_or_bvaq_garb] at hg
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem (by rw [har_len]; exact hcap), Option.getD_some] at hvs_b0
  rw [List.getElem?_eq_getElem (by rw [har_len]; exact hcap), Option.getD_some, hvs_b0]
  exact ⟨rfl, scan_bv32_bvaq_zero_of_and_0248 hand0⟩

@[expose] public def ScanLmBit2ClrInv (h : FullHdr) (ar : List (BitVec 32)) (lm0 : List (BitVec 8))
    (cref j csz : Nat) (lm : List (BitVec 8)) : Prop :=
  lm.length = 2 * h.max_vars.toNat ∧
  (∀ l < 2 * h.max_vars.toNat,
    (lm[l]?.getD 0#8 &&& ~~~2#8) = (lm0[l]?.getD 0#8 &&& ~~~2#8)) ∧
  (∀ t < j, (lm[(ar[cref + 3 + t]?.getD 0#32).toNat]?.getD 0#8 &&& 2#8) = 0#8) ∧
  (∀ l < 2 * h.max_vars.toNat,
    (lm[l]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      ∃ t, t < csz ∧ (ar[cref + 3 + t]?.getD 0#32).toNat = l)

public theorem scanLmBit2ClrInv_of_lmBit2Inv {h : FullHdr} {vs : ArrVals}
    {ar1 ar2 : List (BitVec 32)} {lm0 lm : List (BitVec 8)} {cref k csz : Nat}
    (hlm : LmBit2Inv h ar1 lm0 cref 0 k lm) (hk : k ≤ csz)
    (har1 : ∀ t < csz, ar1[cref + 3 + t]? = vs.arena[cref + 3 + t]?)
    (har2 : ∀ t < csz, ar2[cref + 3 + t]? = vs.arena[cref + 3 + t]?) :
    ScanLmBit2ClrInv h ar2 lm0 cref 0 csz lm := by
  refine ⟨hlm.1, hlm.2.1, fun _ ht => absurd ht (Nat.not_lt_zero _), fun l hl hb2 => ?_⟩
  rcases (hlm.2.2 l hl).mp hb2 with ⟨t, _, ht, hteq, _⟩
  exact ⟨t, by omega, by rwa [har2 t (by omega), ← har1 t (by omega)]⟩

public theorem scanLmBit2ClrInv_step {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref j csz : Nat}
    (hlm : ScanLmBit2ClrInv h ar lm0 cref j csz lm) (hj : j < csz)
    (hj_lt : (ar[cref + 3 + j]?.getD 0#32).toNat < 2 * h.max_vars.toNat) :
    let l := (ar[cref + 3 + j]?.getD 0#32).toNat
    ScanLmBit2ClrInv h ar lm0 cref (j + 1) csz (lm.set l (lm[l]?.getD 0#8 &&& ~~~2#8)) := by
  intro l
  rcases hlm with ⟨hlm_l, hbits, hclr, hdom⟩
  have hcl_b2 : ((lm[l]?.getD 0#8 &&& ~~~2#8) &&& 2#8) = 0#8 := by
    rw [BitVec.and_assoc, show (~~~2#8 &&& 2#8 : BitVec 8) = 0#8 from rfl, BitVec.and_zero]
  refine ⟨by simp [hlm_l], fun x hx => ?_, fun t ht => ?_, fun x hx hnz => ?_⟩
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_assoc,
        show (~~~2#8 &&& ~~~2#8 : BitVec 8) = ~~~2#8 from rfl]
      exact hbits l hx
    · rw [List.getElem?_set_ne (Ne.symm hxl)]; exact hbits x hx
  · let lt := (ar[cref + 3 + t]?.getD 0#32).toNat
    by_cases hlt : lt = l
    · change ((lm.set l (lm[l]?.getD 0#8 &&& ~~~2#8))[lt]?.getD 0#8 &&& 2#8) = 0#8
      rw [hlt, List.getElem?_set_self (by omega), Option.getD_some]; exact hcl_b2
    · change ((lm.set l (lm[l]?.getD 0#8 &&& ~~~2#8))[lt]?.getD 0#8 &&& 2#8) = 0#8
      rw [List.getElem?_set_ne (Ne.symm hlt)]
      have ht_ne : t ≠ j := fun he => by subst he; exact hlt rfl
      exact hclr t (by omega)
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some] at hnz
      exact absurd hcl_b2 hnz
    · rw [List.getElem?_set_ne (Ne.symm hxl)] at hnz
      exact hdom x hx hnz

public theorem scanLmBit2ClrInv_done {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref csz : Nat}
    (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b2 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hlm : ScanLmBit2ClrInv h ar lm0 cref csz csz lm) : lm = lm0 := by
  apply filter_list_eq_of_getElem?_eq (by rw [hlm.1, hlm0_len])
  intro l hl_len
  have hl : l < 2 * h.max_vars.toNat := hlm.1 ▸ hl_len
  have hb_other := hlm.2.1 l hl
  have hb2 : (lm[l]?.getD 0#8 &&& 2#8) = 0#8 := by
    by_cases h2z : (lm[l]?.getD 0#8 &&& 2#8) = 0#8
    · exact h2z
    · exfalso
      rcases hlm.2.2.2 l hl h2z with ⟨t, ht, hteq⟩
      have h0 := hlm.2.2.1 t ht
      rw [hteq] at h0; exact absurd h0 h2z
  rw [List.getElem?_eq_getElem (by rw [hlm.1]; exact hl),
    List.getElem?_eq_getElem (by rw [hlm0_len]; exact hl)]
  congr 1
  simp only [List.getElem?_eq_getElem (by rw [hlm.1]; exact hl),
    List.getElem?_eq_getElem (by rw [hlm0_len]; exact hl), Option.getD_some] at hb_other hb2
  have hb0 := hlm0_b2 l hl
  simp only [List.getElem?_eq_getElem (by rw [hlm0_len]; exact hl), Option.getD_some] at hb0
  have hdecomp : ∀ x : BitVec 8, x = (x &&& ~~~2#8) ||| (x &&& 2#8) := by decide
  rw [hdecomp (lm[l]'(by rw [hlm.1]; exact hl)),
    hdecomp (lm0[l]'(by rw [hlm0_len]; exact hl)), hb_other, hb2, hb0]

public theorem scan_add1_32 {x : BitVec 32} (h : x.toNat + 1 < 2 ^ 32) :
    (x + 1#32).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem scan_add1_64 {x : BitVec 64} (h : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64).toNat = 1 from rfl, Nat.mod_eq_of_lt h]

public theorem scan_clause_lit_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {ar' : List (BitVec 32)} {qw j : BitVec 32} {csz : Nat}
    (hhb : FactorHdrBounds h) (har_len : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (har'_l : ar'.length = h.arena_cap.toNat)
    (hqw_ref : qw.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hqw_garb : arenaClauseGarb vs.arena qw.toNat = false)
    (hcsz_eq : csz = arenaClauseSize vs.arena qw.toNat)
    (har_ce : ∀ t < csz, ar'[qw.toNat + 3 + t]? = vs.arena[qw.toNat + 3 + t]?)
    (hj : j.toNat < csz) :
    ∃ (hk_ar : (BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat < ar'.length)
      (hkj_lt : qw.toNat + 3 + j.toNat < ar'.length)
      (har_norm_lt : qw.toNat + j.toNat + 3 < ar'.length),
      let l := ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat]'hk_ar
      l = ar'[qw.toNat + 3 + j.toNat]'hkj_lt ∧ l = ar'[qw.toNat + j.toNat + 3]'har_norm_lt ∧
      l.toNat < 2 * h.cur_vars.toNat ∧ l.toNat < 2 * h.max_vars.toNat ∧
      (j + 1#32).toNat = j.toNat + 1 ∧
      (ar'[qw.toNat + 3 + j.toNat]?.getD 0#32).toNat < 2 * h.max_vars.toNat := by
  have ⟨_, hk_ar, hkj_lt, har_norm_lt, hl_lt_cv, hget_idx, hnorm⟩ :=
    scan_clause_lit_info hhb har_len ha har'_l hqw_ref hqw_garb hcsz_eq har_ce hj
  have hcv_le := hhb.cur_vars_le; have har_lt := hhb.arena_cap_lt; unfold dimacsBound at har_lt
  refine ⟨hk_ar, hkj_lt, har_norm_lt, ?_, ?_, ?_, ?_, scan_add1_32 (by omega), by omega⟩
  · apply Option.some.inj
    rw [← List.getElem?_eq_getElem hk_ar, ← List.getElem?_eq_getElem hkj_lt, hget_idx]
  · apply Option.some.inj
    rw [← List.getElem?_eq_getElem hk_ar, ← List.getElem?_eq_getElem har_norm_lt,
      hget_idx, ← hnorm]
  · rw [← Option.getD_some (a :=
      ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat]'hk_ar),
      ← List.getElem?_eq_getElem hk_ar, hget_idx]; exact hl_lt_cv
  · rw [← Option.getD_some (a :=
      ar'[(BitVec.setWidth 64 qw + 3#64 + BitVec.setWidth 64 j).toNat]'hk_ar),
      ← List.getElem?_eq_getElem hk_ar, hget_idx]; exact Nat.lt_of_lt_of_le hl_lt_cv (by omega)

public theorem scan_bin_slice_next {F_cur : List (List Nat)} {cv al : Nat}
    {ar ws : List (BitVec 32)} {lit p endNat : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar ws lit p (endNat - p))
    (_hlt : p < endNat) (hlen : p < ws.length)
    (hbin_ne : (ws[p] &&& 0x80000000#32) ≠ 0#32) :
    FactorWatchSliceOk F_cur cv al ar ws lit (p + 1) (endNat - (p + 1)) := by
  have hsub : endNat - p = (endNat - (p + 1)) + 1 := by omega
  rw [hsub] at hs
  cases hs with
  | bin _ _ _ _ _ hs' => exact hs'
  | occ hget hz _ _ =>
    rw [List.getElem?_eq_getElem hlen] at hget
    rw [← Option.some.inj hget] at hz
    exact absurd hz hbin_ne

public theorem scan_watch_slice_of_ends {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {l : BitVec 32} (hwv_l : vs.watch_vec.length = 4 * h.max_vars.toNat)
    (hcv_le : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hwcap_lt : h.wcap.toNat < 2 * 2 ^ 28) (hwlen_le : h.wlen.toNat ≤ h.wcap.toNat)
    (hl_cv : l.toNat < 2 * h.cur_vars.toNat)
    (hw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk) :
    let moff := BitVec.setWidth 64 (vs.watch_vec[2 * l.toNat]'(by rw [hwv_l]; omega))
    let mend := moff + BitVec.setWidth 64 (vs.watch_vec[2 * l.toNat + 1]'(by rw [hwv_l]; omega))
    mend.toNat ≤ h.wlen.toNat ∧ moff.toNat ≤ mend.toNat ∧
    FactorWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      l.toNat moff.toNat (mend.toNat - moff.toNat) := by
  have hwe := scan_watch_vec_ends hwv_l hcv_le hwcap_lt hwlen_le hl_cv (hw.layout.bounds _ hl_cv)
  refine ⟨by rw [hwe.2.2]; exact hw.layout.bounds _ hl_cv, by rw [hwe.1, hwe.2.2]; omega, ?_⟩
  rw [hwe.1, hwe.2.2, Nat.add_sub_cancel_left]; exact hw.slices _ hl_cv

public theorem scan_lm_bit4_zero_of_bit2 {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref csz : Nat}
    (hlm0 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 0xFE#8) = 0#8)
    (hlm_k : LmBit2Inv h ar lm0 cref 0 csz lm) :
    ∀ l < 2 * h.max_vars.toNat, (lm[l]?.getD 0#8 &&& 4#8) = 0#8 := by
  intro l hl
  have h4 : (lm0[l]?.getD 0#8 &&& 4#8) = 0#8 := by
    rw [show (4#8 : BitVec 8) = 0xFE#8 &&& 4#8 from rfl, ← BitVec.and_assoc, hlm0 l hl,
      BitVec.zero_and]
  rw [show (4#8 : BitVec 8) = ~~~2#8 &&& 4#8 from rfl, ← BitVec.and_assoc, hlm_k.2.1 l hl,
    BitVec.and_assoc, show (~~~2#8 &&& 4#8 : BitVec 8) = 4#8 from rfl, h4]

/-! ## 6. Overflow `ScanArState` & Full-Arena `PH_BVA_Q` Sweep Helpers -/

public theorem scanMem_to_arrSet_ar {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ar ws ws1 ws2 : List (BitVec 32)} {ant' : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : ScanMem hp (h.set_ant_sz ant') vs.values vs.lit_mark vs.flags vs.watch_vec vs.repr
      ar vs.watch_stk ws ws1 ws2 vs.scratch_buf R m) :
    (Eq ((h.set_ant_sz ant').At hp) ⋆
      ArrSet (h.set_ant_sz ant') factorScanArrs
        ((((vs.set .arena ar).set .wsort ws).set .work_stk1 ws1).set .work_stk2 ws2) ⋆ R) m := by
  simp only [factorScanArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
    FullHdr.set_ant_sz]
  dsimp only [ScanMem, FullHdr.set_ant_sz] at hm
  framecalc

public theorem scan_arrLensOk_set_ar {h : FullHdr} {vs : ArrVals} {ant' : BitVec 64}
    {ar ws ws1 ws2 : List (BitVec 32)}
    (hlen : ArrLensOk h factorScanArrs vs)
    (har : ar.length = h.arena_cap.toNat)
    (hws : ws.length = 2 * h.max_vars.toNat)
    (hws1 : ws1.length = 2 * h.max_vars.toNat)
    (hws2 : ws2.length = 2 * h.max_vars.toNat) :
    ArrLensOk (h.set_ant_sz ant') factorScanArrs
      ((((vs.set .arena ar).set .wsort ws).set .work_stk1 ws1).set .work_stk2 ws2) := by
  intro tag hmem
  cases tag <;> dsimp only [ArrVals.set, FullHdr.set_ant_sz] at *
  all_goals first | exact har | exact hws | exact hws1 | exact hws2 | exact hlen _ hmem

@[expose] public def ScanArState (h : FullHdr) (vs : ArrVals) (nql : Nat)
    (ql ar : List (BitVec 32)) : Prop :=
  ar.length = h.arena_cap.toNat ∧ ql.length = 2 * h.max_vars.toNat ∧
  nql ≤ h.max_vars.toNat + 1 ∧
  (nql ≤ h.max_vars.toNat → ScanArBvaqInv h vs 0 nql ql ar) ∧
  (∀ idx < h.arena_cap.toNat, ar[idx]? = vs.arena[idx]? ∨
    (idx ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      (vs.arena[idx]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
      ar[idx]? = some (vs.arena[idx]?.getD 0#32 ||| 0x02000000#32)))

public theorem scanArState_init {h : FullHdr} {vs : ArrVals}
    (har : vs.arena.length = h.arena_cap.toNat)
    (hql : vs.work_stk2.length = 2 * h.max_vars.toNat) :
    ScanArState h vs 0 vs.work_stk2 vs.arena :=
  ⟨har, hql, Nat.zero_le _, fun _ => scanArBvaqInv_init har hql, fun _ _ => Or.inl rfl⟩

public theorem scanArState_clause_eq {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nql r : Nat} {ql ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hinv : ScanArState h vs nql ql ar)
    (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    ar[r + 2]? = vs.arena[r + 2]? ∧
    ∀ j < arenaClauseSize vs.arena r, ar[r + 3 + j]? = vs.arena[r + 3 + j]? := by
  have hwf := ha.refs_wf r hr
  have hgt : ∀ idx, r < idx → idx < r + 3 + arenaClauseSize vs.arena r →
      ar[idx]? = vs.arena[idx]? := by
    intro idx hlt1 hlt2
    have hcap : idx < h.arena_cap.toNat := by
      have h1 := hwf.2.2.1; have h2 := hwf.2.2.2.1; omega
    rcases hinv.2.2.2.2 idx hcap with heq | ⟨hmem, _⟩
    · exact heq
    · have hdisj := arenaScanRefs_disjoint hr hmem hlt1
      have h1 := hwf.2.2.1; omega
  exact ⟨hgt (r + 2) (by omega) (by have := hwf.2.1; omega),
    fun j hj => hgt (r + 3 + j) (by omega) (by omega)⟩

public theorem scanArState_set_ql_hi {h : FullHdr} {vs : ArrVals} {nql idx : Nat}
    {ql ar : List (BitVec 32)} (hinv : ScanArState h vs nql ql ar)
    (hhi : h.max_vars.toNat ≤ idx) (v : BitVec 32) :
    ScanArState h vs nql (ql.set idx v) ar := by
  rcases hinv with ⟨har_l, hql_l, hnq, hinv_sub, hpt⟩
  refine ⟨har_l, by simp [hql_l], hnq, fun hle => ?_, hpt⟩
  exact scanArBvaqInv_set_ql_hi (hinv_sub hle) (Nat.le_trans hle hhi) v

public theorem scanArState_push_lt {h : FullHdr} {vs : ArrVals} {nql : Nat}
    {ql ar : List (BitVec 32)} {dr : BitVec 32}
    (hinv : ScanArState h vs nql ql ar)
    (hnq_lt : nql < h.max_vars.toNat)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_cap : dr.toNat < h.arena_cap.toNat)
    (hdr_nbvaq : (ar[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32) :
    ScanArState h vs (nql + 1) (ql.set nql dr)
      (ar.set dr.toNat (ar[dr.toNat]?.getD 0#32 ||| 0x02000000#32)) := by
  have hsub := scanArBvaqInv_push (hinv.2.2.2.1 (Nat.le_of_lt hnq_lt))
    hnq_lt hdr_ref hdr_cap hdr_nbvaq
  refine ⟨by simp [hinv.1], by simp [hinv.2.1], by omega, fun _ => hsub, fun idx hidx => ?_⟩
  rcases hsub.2.2.2.2.2.2 idx hidx with heq | ⟨t, ht1, ht2, hwt, hbv, hset⟩
  · exact Or.inl heq
  · have hmem := (hsub.2.2.2.2.1 t ht1 ht2).1
    rw [hwt] at hmem
    exact Or.inr ⟨hmem, hbv, hset⟩

public theorem scanArState_push_overflow {h : FullHdr} {vs : ArrVals} {nql : Nat}
    {ql ar : List (BitVec 32)} {dr : BitVec 32}
    (hinv : ScanArState h vs nql ql ar)
    (_hnq_ge : h.max_vars.toNat ≤ nql)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_cap : dr.toNat < h.arena_cap.toNat)
    (hdr_nbvaq : (ar[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32) :
    ScanArState h vs (h.max_vars.toNat + 1) ql
      (ar.set dr.toNat (ar[dr.toNat]?.getD 0#32 ||| 0x02000000#32)) := by
  rcases hinv with ⟨har_l, hql_l, _, _, hpt⟩
  have hvs_eq : ar[dr.toNat]? = vs.arena[dr.toNat]? := by
    rcases hpt dr.toNat hdr_cap with heq | ⟨_, _, hset⟩
    · exact heq
    · rw [hset, Option.getD_some] at hdr_nbvaq
      have hnz : (vs.arena[dr.toNat]?.getD 0#32 ||| 0x02000000#32) &&& 0x02000000#32 ≠ 0#32 := by
        intro h0; have h1 := congrArg (·[25]) h0; revert h1; simp
      exact absurd hdr_nbvaq hnz
  have hvs_b0 : (vs.arena[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 := by
    simpa [hvs_eq] using hdr_nbvaq
  refine ⟨by simp [har_l], hql_l, Nat.le_refl _, fun hle => by omega, fun idx hidx => ?_⟩
  by_cases heq : idx = dr.toNat
  · subst heq
    refine Or.inr ⟨hdr_ref, hvs_b0, ?_⟩
    rw [List.getElem?_set_self (by rw [har_l]; exact hdr_cap), hvs_eq]
  · rw [List.getElem?_set_ne (Ne.symm heq)]
    exact hpt idx hidx

public theorem scanArState_garb_false_of_and_0248 {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} {nql : Nat} {ql ar : List (BitVec 32)} {dr : Nat}
    (har_len : vs.arena.length = h.arena_cap.toNat)
    (_hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hinv : ScanArState h vs nql ql ar)
    (hdr_ref : dr ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hand0 : (ar[dr]?.getD 0#32 &&& 0x02480000#32) = 0#32) :
    arenaClauseGarb vs.arena dr = false ∧
    (ar[dr]?.getD 0#32 &&& 0x02000000#32) = 0#32 := by
  have hwf := ha.refs_wf dr hdr_ref
  have hcap : dr < h.arena_cap.toNat := by omega
  have hvs_b0 : (vs.arena[dr]?.getD 0#32 &&& 0x00080000#32) = 0#32 := by
    have hg := scan_bv32_garb_zero_of_and_0248 hand0
    rcases hinv.2.2.2.2 dr hcap with heq | ⟨_, _, har_eq⟩
    · rwa [← heq]
    · rwa [har_eq, Option.getD_some, scan_bv32_or_bvaq_garb] at hg
  unfold arenaClauseGarb arenaHdr
  rw [List.getElem?_eq_getElem (by rw [har_len]; exact hcap), Option.getD_some] at hvs_b0
  rw [List.getElem?_eq_getElem (by rw [har_len]; exact hcap), Option.getD_some, hvs_b0]
  exact ⟨rfl, scan_bv32_bvaq_zero_of_and_0248 hand0⟩

private theorem scan_bv32_and_not_bvaq_or (x : BitVec 32) :
    (x ||| 0x02000000#32) &&& ~~~0x02000000#32 = x &&& ~~~0x02000000#32 := by
  rw [BitVec.and_or_distrib_right,
    show (0x02000000#32 &&& ~~~0x02000000#32) = 0#32 from rfl, BitVec.or_zero]

private theorem scan_bv32_and_not_bvaq_idem (x : BitVec 32) :
    (x &&& ~~~0x02000000#32) &&& ~~~0x02000000#32 = x &&& ~~~0x02000000#32 := by
  rw [BitVec.and_assoc, show (~~~0x02000000#32 &&& ~~~0x02000000#32) = ~~~0x02000000#32 from rfl]

private theorem scan_bv32_shrk_preserve_or (x : BitVec 32) :
    ((x ||| 0x02000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) := by
  rw [BitVec.and_or_distrib_right,
    show (0x02000000#32 &&& 0x00800000#32) = 0#32 from rfl, BitVec.or_zero]

private theorem scan_bv32_shrk_preserve_not (x : BitVec 32) :
    ((x &&& ~~~0x02000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) := by
  rw [BitVec.and_assoc,
    show (~~~0x02000000#32 &&& 0x00800000#32) = 0x00800000#32 from rfl]

@[expose] public def ScanBvaqSweepInv (h : FullHdr) (vs : ArrVals) (cp : Nat)
    (ar : List (BitVec 32)) : Prop :=
  cp ≤ h.arena_len.toNat ∧
  (cp < h.arena_len.toNat → cp ∈ arenaClauseRefs vs.arena h.arena_len.toNat) ∧
  ar.length = h.arena_cap.toNat ∧
  ∀ idx < h.arena_cap.toNat,
    ar[idx]? = vs.arena[idx]? ∨
    (idx ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      ar[idx]? = some (vs.arena[idx]?.getD 0#32 &&& ~~~0x02000000#32)) ∨
    (idx ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ cp ≤ idx ∧
      ar[idx]? = some (vs.arena[idx]?.getD 0#32 ||| 0x02000000#32))

public theorem scanBvaqSweepInv_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {nql : Nat} {ql ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hinv : ScanArState h vs nql ql ar) :
    ScanBvaqSweepInv h vs 0 ar := by
  refine ⟨Nat.zero_le _, fun hlt => ?_, hinv.1, fun idx hidx => ?_⟩
  · have h3 : 3 ≤ h.arena_len.toNat := by
      rcases ha.len_ok with h0 | h3
      · omega
      · exact h3
    unfold arenaClauseRefs
    cases h_al : h.arena_len.toNat with
    | zero => omega
    | succ f =>
      simp only [arenaScanRefs, show 0 + 3 ≤ f + 1 by omega, ↓reduceIte, List.mem_cons, true_or]
  · rcases hinv.2.2.2.2 idx hidx with heq | ⟨hmem, _, har_eq⟩
    · exact Or.inl heq
    · exact Or.inr (Or.inr ⟨hmem, Nat.zero_le _, har_eq⟩)

public theorem scanBvaqSweepInv_step {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {cp : Nat} {ar : List (BitVec 32)}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hsw : ScanBvaqSweepInv h vs cp ar) (hcp : cp < h.arena_len.toNat) :
    let ar1 := ar.set cp (ar[cp]?.getD 0#32 &&& ~~~0x02000000#32)
    let cnp := arenaNextOff ar1 h.arena_len.toNat cp
    cp < h.arena_cap.toNat ∧ cp < ar.length ∧
    cp < cnp ∧ cnp ≤ h.arena_len.toNat ∧
    ScanBvaqSweepInv h vs cnp ar1 := by
  have hcp_mem := hsw.2.1 hcp
  have hwf := ha.refs_wf cp hcp_mem
  have hcp_cap : cp < h.arena_cap.toNat := by omega
  have hcp_ar : cp < ar.length := by rw [hsw.2.2.1]; exact hcp_cap
  let ar1 := ar.set cp (ar[cp]?.getD 0#32 &&& ~~~0x02000000#32)
  have har1_pt : ∀ idx < h.arena_cap.toNat,
      ar1[idx]? = vs.arena[idx]? ∨
      (idx ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar1[idx]? = some (vs.arena[idx]?.getD 0#32 &&& ~~~0x02000000#32)) ∨
      (idx ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧ cp < idx ∧
        ar1[idx]? = some (vs.arena[idx]?.getD 0#32 ||| 0x02000000#32)) := by
    intro idx hidx
    by_cases heq : idx = cp
    · right; left
      refine ⟨heq ▸ hcp_mem, ?_⟩
      rw [heq, List.getElem?_set_self hcp_ar]
      congr 1
      rcases hsw.2.2.2 cp hcp_cap with h0 | ⟨_, h1⟩ | ⟨_, _, h2⟩
      · rw [h0]
      · rw [h1, Option.getD_some, scan_bv32_and_not_bvaq_idem]
      · rw [h2, Option.getD_some, scan_bv32_and_not_bvaq_or]
    · have hne : cp ≠ idx := Ne.symm heq
      dsimp only [ar1]; rw [List.getElem?_set_ne hne]
      rcases hsw.2.2.2 idx hidx with h0 | h1 | ⟨hmem, hle, h2⟩
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr ⟨hmem, by omega, h2⟩)
  have hnxt_eq : arenaNextOff ar1 h.arena_len.toNat cp =
      arenaNextOff vs.arena h.arena_len.toNat cp := by
    have h0 : (ar1[cp]?.getD 0#32 &&& 0x00800000#32) =
        (vs.arena[cp]?.getD 0#32 &&& 0x00800000#32) := by
      rcases har1_pt cp hcp_cap with he | ⟨_, he⟩ | ⟨_, hlt, _⟩
      · rw [he]
      · rw [he, Option.getD_some, scan_bv32_shrk_preserve_not]
      · exact absurd hlt (Nat.lt_irrefl _)
    have hb_vs := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) (cref := cp)
      hwf.1
    have hgt_eq : ∀ k, cp < k → k < arenaNextOff vs.arena h.arena_len.toNat cp →
        ar1[k]? = vs.arena[k]? := by
      intro k hk1 hk2
      rcases har1_pt k (by omega) with he | ⟨hmem, _⟩ | ⟨hmem, _, _⟩
      · exact he
      · have := arenaScanRefs_disjoint hcp_mem hmem hk1; omega
      · have := arenaScanRefs_disjoint hcp_mem hmem hk1; omega
    unfold arenaNextOff
    split
    · rfl
    · rename_i hnot
      have h2_eq : ar1[cp + 2]? = vs.arena[cp + 2]? := hgt_eq (cp + 2) (by omega) (by omega)
      simp only [h2_eq]
      split
      · rfl
      · rename_i hle_p
        simp only [h0]
        split
        · apply arenaSkipShrk_congr
          intro k hk1 hk2
          have hk_nxt : k < arenaNextOff vs.arena h.arena_len.toNat cp := by
            unfold arenaNextOff
            simp only [hnot, ↓reduceIte, hle_p,
              ‹(vs.arena[cp]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32›,
              ne_eq, not_false_eq_true]
            exact hk2
          exact hgt_eq k (by omega) hk_nxt
        · rfl
  have hb := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) (cref := cp) hwf.1
  have hmem_nxt : arenaNextOff vs.arena h.arena_len.toNat cp = h.arena_len.toNat ∨
      arenaNextOff vs.arena h.arena_len.toNat cp ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
    arenaScanRefs_next_mem (Nat.sub_le _ _) hcp_mem (fun x hx => (ha.refs_wf x hx).2.2.2.2)
  refine ⟨hcp_cap, hcp_ar, by rw [hnxt_eq]; omega, by rw [hnxt_eq]; exact hb.2,
    ⟨by rw [hnxt_eq]; exact hb.2, fun hlt => ?_, by simp [hsw.2.2.1], fun idx hidx => ?_⟩⟩
  · rw [hnxt_eq] at hlt ⊢
    rcases hmem_nxt with heq | hm
    · exact absurd heq (Nat.ne_of_lt hlt)
    · exact hm
  · rcases har1_pt idx hidx with h0 | h1 | ⟨hmem, hlt, h2⟩
    · exact Or.inl h0
    · exact Or.inr (Or.inl h1)
    · have hdisj := arenaScanRefs_disjoint hcp_mem hmem hlt
      exact Or.inr (Or.inr ⟨hmem, by rw [hnxt_eq]; exact hdisj, h2⟩)

public theorem scanBvaqSweepInv_done {h : FullHdr} {vs : ArrVals}
    {cp : Nat} {ar : List (BitVec 32)}
    (hsw : ScanBvaqSweepInv h vs cp ar) (hcp : cp = h.arena_len.toNat) :
    ∀ i < h.arena_cap.toNat,
      ar[i]? = vs.arena[i]? ∨
      (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar[i]? = some (vs.arena[i]?.getD 0#32 &&& ~~~0x02000000#32)) := by
  intro i hi
  rcases hsw.2.2.2 i hi with h0 | h1 | ⟨hmem, hle, _⟩
  · exact Or.inl h0
  · exact Or.inr h1
  · exfalso
    have hmb := arenaScanRefs_mem_bounds hmem
    omega

end LeanQbe.T.Examples.Kissat.Proofs.Factor