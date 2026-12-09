/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_match_large
public import LeanQbe.T.Examples.Kissat.Spec.Factor.kissat_factor_filter_row
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.Basic
public import LeanQbe.T.Examples.Kissat.Proofs.Factor.BvaHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Logic.C0Grind
import LeanQbe.T.Logic.FrameCalc

/-!
# Filter-Row Pure & Invariant Helpers (`Proofs.Factor.FilterHelpers`)

Pure `BitVec`, arena `PH_BVA_Q` congruence, `FilterArInv`, `FilterOutInv`, `LmBit2Inv`,
and separation helpers for `kissat_factor_filter_row` (`0` `public section`, `0` `Src.*`,
`0` `*_wp`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat
open LeanQbe.T
open LeanQbe.T.C0Grind
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Proofs.Clause

/-! ## 1. Pure `BitVec` & `List` Helpers -/

public theorem filter_bv8_bit0_zero_of_u32 {x : BitVec 8}
    (h : (BitVec.setWidth 32 x &&& 1#32) = 0#32) : (x &&& 1#8) = 0#8 := by
  have h1 := congrArg (BitVec.setWidth 8) h
  simpa using h1

public theorem filter_bv8_bit1_zero_of_u32 {x : BitVec 8}
    (h : (BitVec.setWidth 32 x &&& 2#32) = 0#32) : (x &&& 2#8) = 0#8 := by
  have h1 := congrArg (BitVec.setWidth 8) h
  have h2 : BitVec.setWidth 8 (BitVec.setWidth 32 x &&& 2#32) = x &&& 2#8 := by
    c0_bv_bit_grind
  rw [h2] at h1
  exact h1

public theorem filter_bv8_bit1_ne_zero_of_u32 {x : BitVec 8}
    (h : (BitVec.setWidth 32 x &&& 2#32) ≠ 0#32) : (x &&& 2#8) ≠ 0#8 := by
  intro hz
  apply h
  have : BitVec.setWidth 32 x &&& 2#32 = BitVec.setWidth 32 (x &&& 2#8) := by
    c0_bv_bit_grind
  rw [this, hz]; rfl

public theorem filter_bv32_or_bvaq_garb (x : BitVec 32) :
    ((x ||| 0x02000000#32) &&& 0x00080000#32) = (x &&& 0x00080000#32) := by
  rw [BitVec.and_or_distrib_right,
    show (0x02000000#32 &&& 0x00080000#32) = 0#32 from rfl, BitVec.or_zero]

public theorem filter_bv32_or_bvaq_shrk (x : BitVec 32) :
    ((x ||| 0x02000000#32) &&& 0x00800000#32) = (x &&& 0x00800000#32) := by
  rw [BitVec.and_or_distrib_right,
    show (0x02000000#32 &&& 0x00800000#32) = 0#32 from rfl, BitVec.or_zero]

public theorem filter_bv32_bvaq_roundtrip {x : BitVec 32} (h : (x &&& 0x02000000#32) = 0#32) :
    ((x ||| 0x02000000#32) &&& ~~~0x02000000#32) = x := by
  rw [BitVec.and_or_distrib_right,
    show (0x02000000#32 &&& ~~~0x02000000#32) = 0#32 from rfl, BitVec.or_zero]
  have h1 : x = x &&& (~~~0x02000000#32 ||| 0x02000000#32) := by
    rw [show (~~~0x02000000#32 ||| 0x02000000#32) = BitVec.allOnes 32 from rfl,
      BitVec.and_allOnes]
  conv => rhs; rw [h1, BitVec.and_or_distrib_left, h, BitVec.or_zero]

public theorem filter_list_eq_of_getElem?_eq {α : Type} {l1 l2 : List α}
    (hlen : l1.length = l2.length) (hget : ∀ i < l1.length, l1[i]? = l2[i]?) : l1 = l2 := by
  apply List.ext_getElem?; intro i
  by_cases hi : i < l1.length
  · exact hget i hi
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

public theorem arenaScanRefs_disjoint_range {ar : List (BitVec 32)} {alen : Nat} :
    ∀ {fuel pos r1 r2 : Nat},
      r1 ∈ arenaScanRefs ar alen pos fuel → r2 ∈ arenaScanRefs ar alen pos fuel →
      r1 < r2 → arenaNextOff ar alen r1 ≤ r2
  | 0, _, _, _, hr1, _, _ => by simp [arenaScanRefs] at hr1
  | fuel + 1, pos, r1, r2, hr1, hr2, hlt => by
    unfold arenaScanRefs at hr1 hr2
    by_cases hle : pos + 3 ≤ alen
    · simp only [hle, ↓reduceIte, List.mem_cons] at hr1 hr2
      rcases hr1 with rfl | hr1
      · rcases hr2 with rfl | hr2
        · omega
        · exact (arenaScanRefs_mem_bounds hr2).1
      · rcases hr2 with rfl | hr2
        · have := (arenaScanRefs_mem_bounds hr1).1
          have := arenaNextOff_bounds (ar := ar) (alen := alen) (cref := r2) hle
          omega
        · exact arenaScanRefs_disjoint_range hr1 hr2 hlt
    · simp [hle] at hr1

private theorem arenaSkipShrk_exists_sentinel {ar : List (BitVec 32)} {alen : Nat}
    (hal_ar : alen ≤ ar.length) :
    ∀ {p fuel t : Nat}, p ≤ t → t < alen → p + fuel ≥ t + 1 →
      ar[t]? = some 0xFFFFFFFF#32 →
      ∃ t0, p ≤ t0 ∧ t0 < arenaSkipShrk ar alen p fuel ∧ ar[t0]? = some 0xFFFFFFFF#32
  | _, 0, _, _, _, hf, _ => by omega
  | p, fuel + 1, t, hpt, hta, hf, hsent => by
    have hpa : p < alen := by omega
    unfold arenaSkipShrk; simp only [hpa, ↓reduceIte]
    split
    · rename_i hne
      have hp_ne : p ≠ t := by rintro rfl; simp [hsent] at hne
      obtain ⟨t0, ht01, ht02, ht0s⟩ :=
        arenaSkipShrk_exists_sentinel hal_ar (p := p + 1) (fuel := fuel) (t := t)
          (by omega) hta (by omega) hsent
      exact ⟨t0, by omega, ht02, ht0s⟩
    · rename_i heq
      have hsent_p : ar[p]? = some 0xFFFFFFFF#32 := by
        cases hget : ar[p]? with
        | none => exact absurd (List.getElem?_eq_none_iff.mp hget) (by omega)
        | some v => simp [hget] at heq; simp [heq]
      exact ⟨p, Nat.le_refl _, by omega, hsent_p⟩

/-! ## 2. Arena `PH_BVA_Q` Congruence & `FilterArInv` -/

public theorem filterArBvaq_congr {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (hal_arr : vs.arena.length = h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    {ar : List (BitVec 32)} (har_len : ar.length = h.arena_cap.toNat)
    (hpt : ∀ i < h.arena_cap.toNat, ar[i]? = vs.arena[i]? ∨
      (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar[i]? = some (vs.arena[i]?.getD 0#32 ||| 0x02000000#32))) :
    arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
    (∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb ar r = arenaClauseGarb vs.arena r ∧
      arenaClauseSize ar r = arenaClauseSize vs.arena r ∧
      arenaClauseLits ar r = arenaClauseLits vs.arena r) ∧
    ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar ∧
    ArenaVarsNodup h.arena_len.toNat ar := by
  have hgt_eq : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat, ∀ i,
      r < i → i < arenaNextOff vs.arena h.arena_len.toNat r →
      ar[i]? = vs.arena[i]? := by
    intro r hr i hgt hlt
    have hwf := ha.refs_wf r hr
    rcases hpt i (by omega) with heq | ⟨hi_ref, _⟩
    · exact heq
    · exfalso
      have := arenaScanRefs_disjoint_range hr hi_ref hgt
      omega
  have hnxt : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaNextOff ar h.arena_len.toNat r = arenaNextOff vs.arena h.arena_len.toNat r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    have h2eq : ar[r + 2]? = vs.arena[r + 2]? := hgt_eq r hr (r + 2) (by omega) (by omega)
    have ha0 : ar[r]? = vs.arena[r]? ∨
        ar[r]? = some (vs.arena[r]?.getD 0#32 ||| 0x02000000#32) := by
      rcases hpt r (by omega) with heq | ⟨_, hset⟩
      · exact Or.inl heq
      · exact Or.inr hset
    have h1 : ¬ (r + 3 > h.arena_len.toNat) := by omega
    have h2 : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
      unfold arenaClauseSize at hwf; omega
    have hsz_eq : (ar[r + 2]?.getD 0#32).toNat = (vs.arena[r + 2]?.getD 0#32).toNat := by
      rw [h2eq]
    unfold arenaNextOff
    simp only [h1, ↓reduceIte, hsz_eq, h2]
    by_cases hshrk : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) = 0#32
    · rcases ha0 with heq | hset_r
      · simp [heq, hshrk]
      · simp [hset_r, hshrk, filter_bv32_or_bvaq_shrk]
    · have hnext_vs :
          arenaNextOff vs.arena h.arena_len.toNat r =
            arenaSkipShrk vs.arena h.arena_len.toNat
              (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
              (h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)) := by
        unfold arenaNextOff
        simp only [h1, ↓reduceIte, h2, hshrk, ne_eq, not_false_eq_true]
      have hcongr_shrk := arenaSkipShrk_congr (ar1 := vs.arena) (ar2 := ar)
        (alen := h.arena_len.toNat) (p := r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
        (fuel := h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat))
        fun i hi1 hi2 =>
          hgt_eq r hr i (by unfold arenaClauseSize at hwf; omega) (by rw [hnext_vs]; exact hi2)
      rcases ha0 with heq | hset_r
      · simp only [heq, hshrk, ne_eq, not_false_eq_true, ↓reduceIte]
        exact hcongr_shrk
      · simp only [hset_r, Option.getD_some, filter_bv32_or_bvaq_shrk, hshrk, ne_eq,
          not_false_eq_true, ↓reduceIte]
        exact hcongr_shrk
  have hrefs : arenaClauseRefs ar h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat :=
    arenaScanRefs_congr hnxt
  have hsz : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseSize ar r = arenaClauseSize vs.arena r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    unfold arenaClauseSize
    rw [hgt_eq r hr (r + 2) (by omega) (by omega)]
  have hgarb : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseGarb ar r = arenaClauseGarb vs.arena r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    unfold arenaClauseGarb arenaHdr
    rcases hpt r (by omega) with heq | ⟨_, hset_r⟩
    · rw [heq]
    · rw [hset_r, Option.getD_some, filter_bv32_or_bvaq_garb]
  have hlits : ∀ r ∈ arenaClauseRefs vs.arena h.arena_len.toNat,
      arenaClauseLits ar r = arenaClauseLits vs.arena r := by
    intro r hr
    have hwf := ha.refs_wf r hr
    exact arenaClauseLits_eq_of_hold (by rw [hal_arr]; omega)
      (by rw [har_len, hsz r hr]; omega) (hsz r hr)
      fun j hj => hgt_eq r hr (r + 3 + j) (by omega) (by omega)
  have ha' : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; rw [hnxt r hr, hsz r hr]; exact ha.refs_wf r hr
    · intro r hr hsh; rw [hrefs] at hr
      have hwf := ha.refs_wf r hr
      have hsh0 : (arenaHdr vs.arena r &&& 0x00800000#32) ≠ 0#32 := by
        unfold arenaHdr at hsh ⊢
        rcases hpt r (by omega) with heq | ⟨_, hset_r⟩
        · rwa [heq] at hsh
        · rwa [hset_r, Option.getD_some, filter_bv32_or_bvaq_shrk] at hsh
      obtain ⟨t, ht1, ht2, hts⟩ := ha.shrk_term r hr hsh0
      have hp_eq : r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ≤ t := by
        unfold arenaClauseSize at ht1; exact ht1
      have hsz_bd : r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat ≤ h.arena_len.toNat := by
        unfold arenaClauseSize at hwf; omega
      have hnext_vs :
          arenaNextOff vs.arena h.arena_len.toNat r =
            arenaSkipShrk vs.arena h.arena_len.toNat
              (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
              (h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)) := by
        unfold arenaNextOff
        have h1 : ¬ (r + 3 > h.arena_len.toNat) := by omega
        have h2 : ¬ (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat > h.arena_len.toNat) := by
          omega
        have hsh0' : (vs.arena[r]?.getD 0#32 &&& 0x00800000#32) ≠ 0#32 := hsh0
        simp only [h1, ↓reduceIte, h2, hsh0', ne_eq, not_false_eq_true]
      obtain ⟨t0, ht0_p, ht0_nxt, ht0_sent⟩ :=
        arenaSkipShrk_exists_sentinel (hal_arr ▸ hal_le : h.arena_len.toNat ≤ vs.arena.length)
          (p := r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat)
          (fuel := h.arena_len.toNat - (r + 3 + (vs.arena[r + 2]?.getD 0#32).toNat))
          hp_eq ht2 (by omega) hts
      have ht0_gt : r < t0 := by omega
      have ht0_lt_len : t0 < h.arena_len.toNat := by
        have := hwf.2.2.2.1; omega
      exact ⟨t0, by rw [hsz r hr]; unfold arenaClauseSize at hwf ⊢; omega,
        ht0_lt_len, by rw [hgt_eq r hr t0 ht0_gt (by rw [hnext_vs]; exact ht0_nxt)]; exact ht0_sent⟩
    · intro r hr hng l hl; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr] at hl
      exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr]
      exact ha.entails r hr hng
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar := by
    intro r hr hng; rw [hrefs] at hr; rw [hgarb r hr] at hng; rw [hlits r hr]
    exact hnd r hr hng
  exact ⟨hrefs, fun r hr => ⟨hgarb r hr, hsz r hr, hlits r hr⟩, ha', hnd'⟩

@[expose] public def FilterArInv (h : FullHdr) (vs : ArrVals) (nrow_off lo hi : Nat)
    (sb ar : List (BitVec 32)) : Prop :=
  ar.length = h.arena_cap.toNat ∧ sb.length = h.scratch_cap.toNat ∧
  nrow_off + hi ≤ h.scratch_cap.toNat ∧
  (∀ t, lo ≤ t → t < hi →
    let w := sb[nrow_off + t]?.getD 0#32
    (w &&& 0x80000000#32) = 0#32 →
      w.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
      w.toNat < h.arena_cap.toNat ∧
      (vs.arena[w.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
      ar[w.toNat]? = some (vs.arena[w.toNat]?.getD 0#32 ||| 0x02000000#32)) ∧
  (∀ t1 t2, lo ≤ t1 → t1 < t2 → t2 < hi →
    (sb[nrow_off + t1]?.getD 0#32 &&& 0x80000000#32) = 0#32 →
    (sb[nrow_off + t2]?.getD 0#32 &&& 0x80000000#32) = 0#32 →
    sb[nrow_off + t1]?.getD 0#32 ≠ sb[nrow_off + t2]?.getD 0#32) ∧
  (∀ idx < h.arena_cap.toNat, ar[idx]? = vs.arena[idx]? ∨
    (∃ t, lo ≤ t ∧ t < hi ∧
      (sb[nrow_off + t]?.getD 0#32 &&& 0x80000000#32) = 0#32 ∧
      (sb[nrow_off + t]?.getD 0#32).toNat = idx ∧
      (vs.arena[idx]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
      ar[idx]? = some (vs.arena[idx]?.getD 0#32 ||| 0x02000000#32)))

public theorem filterArInv_init {h : FullHdr} {vs : ArrVals} {nrow_off : Nat}
    (har : vs.arena.length = h.arena_cap.toNat)
    (hsb : vs.scratch_buf.length = h.scratch_cap.toNat)
    (hno : nrow_off ≤ h.scratch_cap.toNat) :
    FilterArInv h vs nrow_off 0 0 vs.scratch_buf vs.arena :=
  ⟨har, hsb, hno, fun _ _ h => by omega, fun _ _ _ _ h => by omega,
    fun _ _ => Or.inl rfl⟩

public theorem filterArInv_congr_pt {h : FullHdr} {vs : ArrVals} {nrow_off lo hi : Nat}
    {sb ar : List (BitVec 32)} (har_inv : FilterArInv h vs nrow_off lo hi sb ar) :
    ∀ i < h.arena_cap.toNat, ar[i]? = vs.arena[i]? ∨
      (i ∈ arenaClauseRefs vs.arena h.arena_len.toNat ∧
        ar[i]? = some (vs.arena[i]?.getD 0#32 ||| 0x02000000#32)) := by
  intro i hi_c
  rcases har_inv.2.2.2.2.2 i hi_c with heq | ⟨t, ht1, ht2, hwb, hwt, _, hset⟩
  · exact Or.inl heq
  · have hmem := (har_inv.2.2.2.1 t ht1 ht2 hwb).1
    exact Or.inr ⟨hwt ▸ hmem, hset⟩

public theorem filterArInv_set_par {h : FullHdr} {vs : ArrVals} {nrow_off par_off lo hi : Nat}
    {sb ar : List (BitVec 32)} (har_inv : FilterArInv h vs nrow_off lo hi sb ar)
    (hno_po : nrow_off + hi ≤ par_off) {idx : Nat} (hidx : par_off ≤ idx) (v : BitVec 32) :
    FilterArInv h vs nrow_off lo hi (sb.set idx v) ar := by
  obtain ⟨har, hsb, hbd, hdom, hnd, hall⟩ := har_inv
  refine ⟨har, by simp [hsb], hbd, fun t ht1 ht2 hw => ?_,
    fun t1 t2 h1 h2 h3 hw1 hw2 => ?_, fun i hi_c => ?_⟩
  · have hne : idx ≠ nrow_off + t := by omega
    rw [List.getElem?_set_ne hne] at hw ⊢; exact hdom t ht1 ht2 hw
  · have hne1 : idx ≠ nrow_off + t1 := by omega
    have hne2 : idx ≠ nrow_off + t2 := by omega
    rw [List.getElem?_set_ne hne1] at hw1
    rw [List.getElem?_set_ne hne2] at hw2
    rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]
    exact hnd t1 t2 h1 h2 h3 hw1 hw2
  · rcases hall i hi_c with heq | ⟨t, ht1, ht2, hwb, hwt, h0, hset⟩
    · exact Or.inl heq
    · have hne : idx ≠ nrow_off + t := by omega
      exact Or.inr ⟨t, ht1, ht2, by rw [List.getElem?_set_ne hne]; exact hwb,
        by rw [List.getElem?_set_ne hne]; exact hwt, h0, hset⟩

public theorem filterArInv_push_bin {h : FullHdr} {vs : ArrVals} {nrow_off par_off hi : Nat}
    {sb ar : List (BitVec 32)} (har_inv : FilterArInv h vs nrow_off 0 hi sb ar)
    (hhi1 : nrow_off + (hi + 1) ≤ par_off) (hpo : par_off + (hi + 1) ≤ h.scratch_cap.toNat)
    {qw par_idx : BitVec 32} (hbin : (qw &&& 0x80000000#32) ≠ 0#32) :
    FilterArInv h vs nrow_off 0 (hi + 1)
      ((sb.set (nrow_off + hi) qw).set (par_off + hi) par_idx) ar := by
  have h0 : FilterArInv h vs nrow_off 0 (hi + 1) (sb.set (nrow_off + hi) qw) ar := by
    obtain ⟨har, hsb, hbd, hdom, hnd, hall⟩ := har_inv
    refine ⟨har, by simp [hsb], by omega, fun t ht1 ht2 hw => ?_,
      fun t1 t2 h1 h2 h3 hw1 hw2 => ?_, fun i hi_c => ?_⟩
    · by_cases ht : t = hi
      · subst ht; rw [List.getElem?_set_self (by omega), Option.getD_some] at hw
        exact absurd hw hbin
      · have hne : nrow_off + hi ≠ nrow_off + t := by omega
        rw [List.getElem?_set_ne hne] at hw ⊢; exact hdom t ht1 (by omega) hw
    · by_cases ht : t2 = hi
      · subst ht; rw [List.getElem?_set_self (by omega), Option.getD_some] at hw2
        exact absurd hw2 hbin
      · have hne1 : nrow_off + hi ≠ nrow_off + t1 := by omega
        have hne2 : nrow_off + hi ≠ nrow_off + t2 := by omega
        rw [List.getElem?_set_ne hne1] at hw1; rw [List.getElem?_set_ne hne2] at hw2
        rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]
        exact hnd t1 t2 h1 h2 (by omega) hw1 hw2
    · rcases hall i hi_c with heq | ⟨t, ht1, ht2, hwb, hwt, h0v, hset⟩
      · exact Or.inl heq
      · have hne : nrow_off + hi ≠ nrow_off + t := by omega
        exact Or.inr ⟨t, ht1, by omega, by rw [List.getElem?_set_ne hne]; exact hwb,
          by rw [List.getElem?_set_ne hne]; exact hwt, h0v, hset⟩
  exact filterArInv_set_par h0 (by omega) (by omega) par_idx

public theorem filterArInv_push_large {h : FullHdr} {vs : ArrVals}
    {nrow_off par_off hi : Nat} {sb ar : List (BitVec 32)}
    (har_inv : FilterArInv h vs nrow_off 0 hi sb ar)
    (hhi1 : nrow_off + (hi + 1) ≤ par_off) (hpo : par_off + (hi + 1) ≤ h.scratch_cap.toNat)
    {dr par_idx : BitVec 32} (hbin : (dr &&& 0x80000000#32) = 0#32)
    (hdr_ref : dr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hdr_lt : dr.toNat < h.arena_cap.toNat)
    (hdr_nbvaq : (ar[dr.toNat]'(by rw [har_inv.1]; exact hdr_lt) &&& 0x02000000#32) = 0#32) :
    (vs.arena[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 ∧
    FilterArInv h vs nrow_off 0 (hi + 1)
      ((sb.set (nrow_off + hi) dr).set (par_off + hi) par_idx)
      (ar.set dr.toNat ((ar[dr.toNat]'(by rw [har_inv.1]; exact hdr_lt)) ||| 0x02000000#32)) := by
  obtain ⟨har, hsb, hbd, hdom, hnd, hall⟩ := har_inv
  have horig : ar[dr.toNat]? = vs.arena[dr.toNat]? := by
    rcases hall dr.toNat hdr_lt with heq | ⟨_, _, _, _, _, h0v, hset⟩
    · exact heq
    · rw [List.getElem?_eq_getElem (by omega)] at hset
      have hval := Option.some.inj hset
      have h1 : ((vs.arena[dr.toNat]?.getD 0#32 ||| 0x02000000#32) &&& 0x02000000#32) =
          0x02000000#32 := by
        rw [BitVec.and_or_distrib_right,
          show (0x02000000#32 &&& 0x02000000#32) = 0x02000000#32 from rfl, h0v, BitVec.zero_or]
      rw [hval] at hdr_nbvaq; exact absurd (hdr_nbvaq.symm.trans h1) (by decide)
  have hs_nbvaq : (vs.arena[dr.toNat]?.getD 0#32 &&& 0x02000000#32) = 0#32 := by
    rw [← horig, List.getElem?_eq_getElem (by omega), Option.getD_some]; exact hdr_nbvaq
  have har_eq : ar[dr.toNat]'(by omega) = vs.arena[dr.toNat]?.getD 0#32 := by
    rw [← horig, List.getElem?_eq_getElem (by omega), Option.getD_some]
  have hne_prev : ∀ t < hi, (sb[nrow_off + t]?.getD 0#32 &&& 0x80000000#32) = 0#32 →
      sb[nrow_off + t]?.getD 0#32 ≠ dr := by
    intro t ht hw1 heq
    have ⟨_, _, _, hart⟩ := hdom t (Nat.zero_le _) ht hw1
    have hidx : (sb[nrow_off + t]?.getD 0#32).toNat = dr.toNat := congrArg BitVec.toNat heq
    rw [hidx, List.getElem?_eq_getElem (by omega)] at hart
    have hval := Option.some.inj hart
    have h1 : ((vs.arena[dr.toNat]?.getD 0#32 ||| 0x02000000#32) &&& 0x02000000#32) =
        0x02000000#32 := by
      rw [BitVec.and_or_distrib_right,
        show (0x02000000#32 &&& 0x02000000#32) = 0x02000000#32 from rfl,
        hs_nbvaq, BitVec.zero_or]
    rw [hval] at hdr_nbvaq; exact absurd (hdr_nbvaq.symm.trans h1) (by decide)
  have h1 : FilterArInv h vs nrow_off 0 (hi + 1) (sb.set (nrow_off + hi) dr)
      (ar.set dr.toNat ((ar[dr.toNat]'(by rw [har]; exact hdr_lt)) ||| 0x02000000#32)) := by
    refine ⟨by simp [har], by simp [hsb], by omega, fun t ht1 ht2 hw_b => ?_,
      fun t1 t2 h1 h2 h3 hw1 hw2 => ?_, fun i hi_c => ?_⟩
    · by_cases ht : t = hi
      · subst ht; rw [List.getElem?_set_self (by omega), Option.getD_some]
        refine ⟨hdr_ref, hdr_lt, hs_nbvaq, ?_⟩
        rw [List.getElem?_set_self (by omega), har_eq]
      · have hne_sb : nrow_off + hi ≠ nrow_off + t := by omega
        rw [List.getElem?_set_ne hne_sb] at hw_b ⊢
        obtain ⟨hr_t, hlt_t, h0_t, har_t⟩ := hdom t ht1 (by omega) hw_b
        have hne_nat : dr.toNat ≠ (sb[nrow_off + t]?.getD 0#32).toNat := fun h =>
          hne_prev t (by omega) hw_b (BitVec.eq_of_toNat_eq h.symm)
        refine ⟨hr_t, hlt_t, h0_t, ?_⟩
        rw [List.getElem?_set_ne hne_nat]; exact har_t
    · by_cases ht2' : t2 = hi
      · rw [ht2']; rw [List.getElem?_set_self (by omega), Option.getD_some]
        have hne1 : nrow_off + hi ≠ nrow_off + t1 := by omega
        rw [List.getElem?_set_ne hne1] at hw1 ⊢; exact hne_prev t1 (by omega) hw1
      · have hne1 : nrow_off + hi ≠ nrow_off + t1 := by omega
        have hne2 : nrow_off + hi ≠ nrow_off + t2 := by omega
        rw [List.getElem?_set_ne hne1] at hw1; rw [List.getElem?_set_ne hne2] at hw2
        rw [List.getElem?_set_ne hne1, List.getElem?_set_ne hne2]
        exact hnd t1 t2 h1 h2 (by omega) hw1 hw2
    · by_cases hid : i = dr.toNat
      · subst hid
        refine Or.inr ⟨hi, Nat.zero_le _, by omega,
          by rw [List.getElem?_set_self (by omega), Option.getD_some]; exact hbin,
          by rw [List.getElem?_set_self (by omega), Option.getD_some], hs_nbvaq, ?_⟩
        rw [List.getElem?_set_self (by omega), har_eq]
      · rw [List.getElem?_set_ne (Ne.symm hid)]
        rcases hall i hi_c with heq | ⟨t, ht1, ht2, hwb, hwt, h0v, hset⟩
        · exact Or.inl heq
        · have hne : nrow_off + hi ≠ nrow_off + t := by omega
          exact Or.inr ⟨t, ht1, by omega, by rw [List.getElem?_set_ne hne]; exact hwb,
            by rw [List.getElem?_set_ne hne]; exact hwt, h0v, hset⟩
  exact ⟨hs_nbvaq, filterArInv_set_par h1 (by omega) (by omega) par_idx⟩

public theorem filterArInv_clear_skip {h : FullHdr} {vs : ArrVals} {nrow_off ci hi : Nat}
    {sb ar : List (BitVec 32)} (har_inv : FilterArInv h vs nrow_off ci hi sb ar) (hci : ci < hi)
    (hbin : (sb[nrow_off + ci]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) :
    FilterArInv h vs nrow_off (ci + 1) hi sb ar := by
  obtain ⟨har, hsb, hbd, hdom, hnd, hall⟩ := har_inv
  refine ⟨har, hsb, hbd, fun t ht1 ht2 => hdom t (by omega) ht2,
    fun t1 t2 h1 h2 h3 => hnd t1 t2 (by omega) h2 h3, fun idx hidx => ?_⟩
  rcases hall idx hidx with heq | ⟨t, ht1, ht2, hwb, hwt, h0v, hset⟩
  · exact Or.inl heq
  · have htne : t ≠ ci := fun he => by subst he; exact hbin hwb
    exact Or.inr ⟨t, by omega, ht2, hwb, hwt, h0v, hset⟩

public theorem filterArInv_clear_step {h : FullHdr} {vs : ArrVals} {nrow_off ci hi : Nat}
    {sb ar : List (BitVec 32)} (har_s : vs.arena.length = h.arena_cap.toNat)
    (har_inv : FilterArInv h vs nrow_off ci hi sb ar) (hci : ci < hi)
    (hnb : (sb[nrow_off + ci]?.getD 0#32 &&& 0x80000000#32) = 0#32) :
    let idx := (sb[nrow_off + ci]?.getD 0#32).toNat
    idx < h.arena_cap.toNat ∧ FilterArInv h vs nrow_off (ci + 1) hi sb
      (ar.set idx ((ar[idx]'(by
        rw [har_inv.1]; exact (har_inv.2.2.2.1 ci (by omega) hci hnb).2.1)) &&&
        ~~~0x02000000#32)) := by
  obtain ⟨har, hsb, hbd, hdom, hnd, hall⟩ := har_inv
  intro idx
  obtain ⟨_, hidx_lt, h0_s, har_ci⟩ := hdom ci (Nat.le_refl _) hci hnb
  have hclr : (ar[idx]'(by omega) &&& ~~~0x02000000#32) = vs.arena[idx]?.getD 0#32 := by
    rw [List.getElem?_eq_getElem (by omega)] at har_ci
    rw [Option.some.inj har_ci]; exact filter_bv32_bvaq_roundtrip h0_s
  refine ⟨hidx_lt, by simp [har], hsb, hbd, fun t ht1 ht2 hw => ?_,
    fun t1 t2 h1 h2 h3 => hnd t1 t2 (by omega) h2 h3, fun i hi_c => ?_⟩
  · obtain ⟨hr_t, hlt_t, h0_t, har_t⟩ := hdom t (by omega) ht2 hw
    have hne : sb[nrow_off + ci]?.getD 0#32 ≠ sb[nrow_off + t]?.getD 0#32 :=
      hnd ci t (Nat.le_refl _) (by omega) ht2 hnb hw
    have hne_nat : idx ≠ (sb[nrow_off + t]?.getD 0#32).toNat := fun he =>
      hne (BitVec.eq_of_toNat_eq he)
    refine ⟨hr_t, hlt_t, h0_t, ?_⟩
    rw [List.getElem?_set_ne hne_nat]; exact har_t
  · by_cases hid : i = idx
    · subst hid; left
      rw [List.getElem?_set_self (by omega), hclr,
        List.getElem?_eq_getElem (by rw [har_s]; exact hidx_lt), Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hid)]
      rcases hall i hi_c with heq | ⟨t, ht1, ht2, hwb, hwt, h0v, hset⟩
      · exact Or.inl heq
      · have htne : t ≠ ci := fun he => by subst he; exact hid hwt.symm
        exact Or.inr ⟨t, by omega, ht2, hwb, hwt, h0v, hset⟩

public theorem filterArInv_done {h : FullHdr} {vs : ArrVals} {nrow_off hi : Nat}
    {sb ar : List (BitVec 32)} (har_s : vs.arena.length = h.arena_cap.toNat)
    (har_inv : FilterArInv h vs nrow_off hi hi sb ar) : ar = vs.arena := by
  apply filter_list_eq_of_getElem?_eq (by rw [har_inv.1, har_s])
  intro i hi_lt
  rcases har_inv.2.2.2.2.2 i (by rw [← har_inv.1]; exact hi_lt) with heq | ⟨_, ht1, ht2, _⟩
  · exact heq
  · omega

/-! ## 3. Output Scratch Invariant `FilterOutInv` -/

@[expose] public def FilterOutInv (F_cur : List (List Nat)) (h : FullHdr) (vs : ArrVals)
    (step row_off nrow_off par_off cur_qn best_lit new_qn : Nat)
    (sb : List (BitVec 32)) : Prop :=
  let max_new := par_off - nrow_off
  sb.length = h.scratch_cap.toNat ∧ new_qn ≤ max_new ∧
  (∀ idx < h.scratch_cap.toNat,
    ¬ (nrow_off ≤ idx ∧ idx < nrow_off + max_new) →
    ¬ (par_off ≤ idx ∧ idx < par_off + max_new) →
    sb[idx]? = vs.scratch_buf[idx]?) ∧
  ∀ nm < new_qn,
    let pi := (sb[par_off + nm]?.getD 0#32).toNat
    let nw := sb[nrow_off + nm]?.getD 0#32
    pi < cur_qn ∧
    ∃ res : List Nat,
      (∀ x ∈ res, x < 2 * h.cur_vars.toNat) ∧ (res.map (· / 2)).Nodup ∧
      FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
        (vs.scratch_buf[step - 1]?.getD 0#32).toNat
        (vs.scratch_buf[row_off + pi]?.getD 0#32) res ∧
      FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
        best_lit nw res ∧
      (∀ t < step, (cnfOfClauses F_cur).EntailsClause
        (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res))) ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit :: res))

public theorem filterOutInv_init {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {step row_off nrow_off par_off cur_qn best_lit : Nat}
    (hsb : vs.scratch_buf.length = h.scratch_cap.toNat) :
    FilterOutInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit 0 vs.scratch_buf :=
  ⟨hsb, Nat.zero_le _, fun _ _ _ _ => rfl, fun _ h => by omega⟩

public theorem filterOutInv_push {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    {step row_off nrow_off par_off cur_qn best_lit new_qn : Nat}
    {sb : List (BitVec 32)}
    (hout : FilterOutInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit new_qn sb)
    (hno_le : nrow_off ≤ par_off) (hpo_fit : par_off + (par_off - nrow_off) ≤ h.scratch_cap.toNat)
    (hnew_lt : new_qn < par_off - nrow_off) {qi : Nat} (hqi : qi < cur_qn)
    (hqi_lt32 : qi < 2 ^ 32) {nw : BitVec 32}
    {res : List Nat} (hres_lt : ∀ x ∈ res, x < 2 * h.cur_vars.toNat)
    (hres_nd : (res.map (· / 2)).Nodup)
    (hok_old : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      (vs.scratch_buf[step - 1]?.getD 0#32).toNat
      (vs.scratch_buf[row_off + qi]?.getD 0#32) res)
    (hok_new : FactorRowEntryOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena
      best_lit nw res)
    (hent_prev : ∀ t < step, (cnfOfClauses F_cur).EntailsClause
      (cnfClause ((vs.scratch_buf[t]?.getD 0#32).toNat :: res)))
    (hent_best : (cnfOfClauses F_cur).EntailsClause (cnfClause (best_lit :: res))) :
    FilterOutInv F_cur h vs step row_off nrow_off par_off cur_qn best_lit (new_qn + 1)
      ((sb.set (nrow_off + new_qn) nw).set (par_off + new_qn) (BitVec.ofNat 32 qi)) := by
  obtain ⟨hsb, hle, hpres, hrows⟩ := hout
  have hlt_no : nrow_off + new_qn < h.scratch_cap.toNat := by omega
  have hlt_po : par_off + new_qn < h.scratch_cap.toNat := by omega
  refine ⟨by simp [hsb], by omega, fun idx hidx hno hpo => ?_, fun nm hnm => ?_⟩
  · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
    exact hpres idx hidx hno hpo
  · by_cases hnm' : nm = new_qn
    · rw [hnm']
      have hpi : (((sb.set (nrow_off + new_qn) nw).set (par_off + new_qn)
          (BitVec.ofNat 32 qi))[par_off + new_qn]?.getD 0#32).toNat = qi := by
        rw [List.getElem?_set_self (by simp [hsb]; omega), Option.getD_some, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by omega)]
      have hnw : ((sb.set (nrow_off + new_qn) nw).set (par_off + new_qn)
          (BitVec.ofNat 32 qi))[nrow_off + new_qn]?.getD 0#32 = nw := by
        rw [List.getElem?_set_ne (by omega), List.getElem?_set_self (by rw [hsb]; omega),
          Option.getD_some]
      rw [hpi, hnw]
      exact ⟨hqi, res, hres_lt, hres_nd, hok_old, hok_new, hent_prev, hent_best⟩
    · rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega),
        List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
      exact hrows nm (by omega)

/-! ## 4. Bit-1 Literal-Mark Invariant `LmBit2Inv` -/

@[expose] public def LmBit2Inv (h : FullHdr) (ar : List (BitVec 32)) (lm0 : List (BitVec 8))
    (cref lo hi : Nat) (lm : List (BitVec 8)) : Prop :=
  lm.length = 2 * h.max_vars.toNat ∧
  (∀ l < 2 * h.max_vars.toNat,
    (lm[l]?.getD 0#8 &&& ~~~2#8) = (lm0[l]?.getD 0#8 &&& ~~~2#8)) ∧
  (∀ l < 2 * h.max_vars.toNat,
    (lm[l]?.getD 0#8 &&& 2#8) ≠ 0#8 ↔
      ∃ k, lo ≤ k ∧ k < hi ∧
        (ar[cref + 3 + k]?.getD 0#32).toNat = l ∧
        (lm0[l]?.getD 0#8 &&& 1#8) = 0#8)

public theorem lmBit2Inv_init {h : FullHdr} {ar : List (BitVec 32)} {lm0 : List (BitVec 8)}
    {cref : Nat} (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b2 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 2#8) = 0#8) :
    LmBit2Inv h ar lm0 cref 0 0 lm0 := by
  refine ⟨hlm0_len, fun _ _ => rfl, fun l hl => ?_⟩
  constructor
  · intro hne; exact absurd (hlm0_b2 l hl) hne
  · rintro ⟨_, _, hk, _⟩; omega

public theorem lmBit2Inv_preserves_bit0 {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref lo hi l : Nat}
    (hlm : LmBit2Inv h ar lm0 cref lo hi lm) (hl : l < 2 * h.max_vars.toNat) :
    (lm[l]?.getD 0#8 &&& 1#8) = (lm0[l]?.getD 0#8 &&& 1#8) := by
  have h1 := congrArg (· &&& 1#8) (hlm.2.1 l hl)
  have hmask : (~~~2#8 : BitVec 8) &&& 1#8 = 1#8 := rfl
  simpa only [BitVec.and_assoc, hmask] using h1

public theorem lmBit2Inv_skip {h : FullHdr} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {cref k : Nat} (hlm : LmBit2Inv h ar lm0 cref 0 k lm)
    (hk_b0 : (lm0[(ar[cref + 3 + k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) ≠ 0#8) :
    LmBit2Inv h ar lm0 cref 0 (k + 1) lm := by
  obtain ⟨hlen, hbits, hb2⟩ := hlm
  refine ⟨hlen, hbits, fun l hl => ?_⟩
  rw [hb2 l hl]
  constructor
  · rintro ⟨j, hj1, hj2, hjeq, hb0⟩; exact ⟨j, hj1, by omega, hjeq, hb0⟩
  · rintro ⟨j, hj1, hj2, hjeq, hb0⟩
    by_cases hj : j = k
    · subst hj; rw [← hjeq] at hb0; exact absurd hb0 hk_b0
    · exact ⟨j, hj1, by omega, hjeq, hb0⟩

public theorem lmBit2Inv_or2 {h : FullHdr} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {cref k : Nat} (hlm : LmBit2Inv h ar lm0 cref 0 k lm)
    (hk_lt : (ar[cref + 3 + k]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hk_b0 : (lm0[(ar[cref + 3 + k]?.getD 0#32).toNat]?.getD 0#8 &&& 1#8) = 0#8) :
    let l := (ar[cref + 3 + k]?.getD 0#32).toNat
    LmBit2Inv h ar lm0 cref 0 (k + 1) (lm.set l (lm[l]?.getD 0#8 ||| 2#8)) := by
  intro l
  obtain ⟨hlen, hbits, hb2⟩ := hlm
  refine ⟨by simp [hlen], fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_or_distrib_right,
        show (2#8 &&& ~~~2#8 : BitVec 8) = 0#8 from rfl, BitVec.or_zero]
      exact hbits l hx
    · rw [List.getElem?_set_ne (Ne.symm hxl)]; exact hbits x hx
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_or_distrib_right,
        show (2#8 &&& 2#8 : BitVec 8) = 2#8 from rfl]
      constructor
      · intro _; exact ⟨k, Nat.zero_le _, by omega, rfl, hk_b0⟩
      · intro _ hzero
        have := congrArg (· &&& 2#8) hzero
        rw [BitVec.zero_and, BitVec.and_or_distrib_right, BitVec.and_assoc,
          show (2#8 &&& 2#8 : BitVec 8) = 2#8 from rfl] at this
        have hbv : ∀ a : BitVec 8, (a ||| 2#8) ≠ 0#8 := by decide
        exact hbv _ hzero
    · rw [List.getElem?_set_ne (Ne.symm hxl), hb2 x hx]
      constructor
      · rintro ⟨j, hj1, hj2, hjeq, hb0⟩; exact ⟨j, hj1, by omega, hjeq, hb0⟩
      · rintro ⟨j, hj1, hj2, hjeq, hb0⟩
        by_cases hj : j = k
        · subst hj; exact absurd hjeq.symm hxl
        · exact ⟨j, hj1, by omega, hjeq, hb0⟩

public theorem lmBit2Inv_clear_step {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref j csz : Nat}
    (hlm : LmBit2Inv h ar lm0 cref j csz lm) (hj : j < csz)
    (hj_lt : (ar[cref + 3 + j]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hnj : ∀ t, j < t → t < csz → ar[cref + 3 + t]?.getD 0#32 ≠ ar[cref + 3 + j]?.getD 0#32) :
    let l := (ar[cref + 3 + j]?.getD 0#32).toNat
    LmBit2Inv h ar lm0 cref (j + 1) csz (lm.set l (lm[l]?.getD 0#8 &&& ~~~2#8)) := by
  intro l
  obtain ⟨hlen, hbits, hb2⟩ := hlm
  refine ⟨by simp [hlen], fun x hx => ?_, fun x hx => ?_⟩
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_assoc,
        show (~~~2#8 &&& ~~~2#8 : BitVec 8) = ~~~2#8 from rfl]
      exact hbits l hx
    · rw [List.getElem?_set_ne (Ne.symm hxl)]; exact hbits x hx
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_assoc,
        show (~~~2#8 &&& 2#8 : BitVec 8) = 0#8 from rfl, BitVec.and_zero]
      constructor
      · intro h; exact absurd rfl h
      · rintro ⟨t, ht1, ht2, hteq, _⟩
        exact absurd (BitVec.eq_of_toNat_eq hteq) (hnj t (by omega) ht2)
    · rw [List.getElem?_set_ne (Ne.symm hxl), hb2 x hx]
      constructor
      · rintro ⟨t, ht1, ht2, hteq, hb0⟩
        have ht_ne : t ≠ j := fun he => by subst he; exact hxl hteq.symm
        exact ⟨t, by omega, ht2, hteq, hb0⟩
      · rintro ⟨t, ht1, ht2, hteq, hb0⟩; exact ⟨t, by omega, ht2, hteq, hb0⟩

public theorem lmBit2Inv_done {h : FullHdr} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {cref hi : Nat} (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b2 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hlm : LmBit2Inv h ar lm0 cref hi hi lm) : lm = lm0 := by
  apply filter_list_eq_of_getElem?_eq (by rw [hlm.1, hlm0_len])
  intro l hl_len
  have hl : l < 2 * h.max_vars.toNat := hlm.1 ▸ hl_len
  have hb_other := hlm.2.1 l hl
  have hb2 : (lm[l]?.getD 0#8 &&& 2#8) = 0#8 := by
    by_cases h2z : (lm[l]?.getD 0#8 &&& 2#8) = 0#8
    · exact h2z
    · exfalso
      rcases (hlm.2.2 l hl).mp h2z with ⟨k, hk1, hk2, _⟩
      omega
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

/-! ## 5. Separating `FilterMem` & `MatchLarge` Carving -/

public abbrev FilterMem (hp : BitVec 64) (h : FullHdr)
    (lm : List (BitVec 8)) (wv rp ar ws sb : List (BitVec 32))
    (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.lit_mark lm ⋆ array (t := i32) h.watch_vec wv ⋆
    array (t := i32) h.repr rp ⋆ array (t := i32) h.arena ar ⋆
    array (t := i32) h.watch_stk ws ⋆ array (t := i32) h.scratch_buf sb ⋆ R

fc_unfold FilterMem

public theorem filterMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorFilterRowArrs vs ⋆ R) m) :
    FilterMem hp h vs.lit_mark vs.watch_vec vs.repr vs.arena vs.watch_stk vs.scratch_buf R m := by
  simp only [factorFilterRowArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map] at hm
  dsimp only [FilterMem]
  framecalc

public theorem filterMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {ant : BitVec 64} {sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FilterMem hp (h.set_ant_sz ant) vs.lit_mark vs.watch_vec vs.repr vs.arena
      vs.watch_stk sb R m) :
    (Eq ((h.set_ant_sz ant).At hp) ⋆
      ArrSet (h.set_ant_sz ant) factorFilterRowArrs (vs.set .scratch_buf sb) ⋆ R) m := by
  simp only [factorFilterRowArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map,
    FullHdr.set_ant_sz]
  dsimp only [FilterMem, FullHdr.set_ant_sz] at hm
  framecalc

public theorem filterMem_to_matchLarge {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R m) :
    (Eq (h.At hp) ⋆ ArrSet h factorMatchLargeArrs ((vs.set .lit_mark lm).set .arena ar) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf sb ⋆
        R)) m := by
  simp only [factorMatchLargeArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map]
  dsimp only [FilterMem] at hm
  framecalc

public theorem filterMem_from_matchLarge {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {lm : List (BitVec 8)} {ar sb : List (BitVec 32)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h factorMatchLargeArrs ((vs.set .lit_mark lm).set .arena ar) ⋆
      (array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.repr vs.repr ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ array (t := i32) h.scratch_buf sb ⋆
        R)) m) :
    FilterMem hp h lm vs.watch_vec vs.repr ar vs.watch_stk sb R m := by
  simp only [factorMatchLargeArrs, ArrSet, ArrSet.sepL, arrset_simp, List.map] at hm
  dsimp only [FilterMem]
  framecalc

public theorem filterArInv_clause_eq {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    {nrow_off lo hi : Nat} {sb ar : List (BitVec 32)}
    (har_inv : FilterArInv h vs nrow_off lo hi sb ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    ar[cref + 2]? = vs.arena[cref + 2]? ∧
    ∀ j < arenaClauseSize vs.arena cref, ar[cref + 3 + j]? = vs.arena[cref + 3 + j]? := by
  have hwf := ha.refs_wf cref href
  have hpt := filterArInv_congr_pt har_inv
  have hgt : ∀ i, cref < i → i < arenaNextOff vs.arena h.arena_len.toNat cref →
      ar[i]? = vs.arena[i]? := by
    intro i h1 h2
    rcases hpt i (by omega) with heq | ⟨hr, _⟩
    · exact heq
    · exact absurd (arenaScanRefs_disjoint_range href hr h1) (by omega)
  exact ⟨hgt (cref + 2) (by omega) (by omega), fun j hj => hgt (cref + 3 + j) (by omega) (by omega)⟩

public theorem filter_arena_lit_mem {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hal_arr : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    {j : Nat} (hj : j < arenaClauseSize vs.arena cref) :
    (vs.arena[cref + 3 + j]?.getD 0#32).toNat ∈ arenaClauseLits vs.arena cref := by
  have hwf := ha.refs_wf cref href
  have hlt : cref + 3 + j < vs.arena.length := by omega
  unfold arenaClauseLits
  rw [List.mem_map]
  refine ⟨vs.arena[cref + 3 + j]'hlt, ?_, ?_⟩
  · have hlen_take : ((vs.arena.drop (cref + 3)).take (arenaClauseSize vs.arena cref)).length =
        arenaClauseSize vs.arena cref := by
      simp only [List.length_take, List.length_drop]
      exact Nat.min_eq_left (by omega)
    rw [List.mem_iff_getElem]
    refine ⟨j, by rw [hlen_take]; exact hj, ?_⟩
    simp [List.getElem_take, List.getElem_drop, Nat.add_assoc]
  · rw [List.getElem?_eq_getElem hlt, Option.getD_some]

public theorem filter_arena_nodup {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hal_arr : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (ha : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hgarb : arenaClauseGarb vs.arena cref = false) :
    ∀ t1 t2, t1 < t2 → t2 < arenaClauseSize vs.arena cref →
      vs.arena[cref + 3 + t2]?.getD 0#32 ≠ vs.arena[cref + 3 + t1]?.getD 0#32 := by
  intro t1 t2 ht1 ht2 heq
  have hwf := ha.refs_wf cref href
  have hpw := List.pairwise_iff_getElem.mp (hnd cref href hgarb)
  have hlen : ((arenaClauseLits vs.arena cref).map (· / 2)).length =
      arenaClauseSize vs.arena cref := by
    unfold arenaClauseLits
    rw [List.length_map, List.length_map, List.length_take, List.length_drop, hal_arr]
    exact Nat.min_eq_left (by omega)
  have hget : ∀ k, (hk : k < arenaClauseSize vs.arena cref) →
      ((arenaClauseLits vs.arena cref).map (· / 2))[k]'(by omega) =
        (vs.arena[cref + 3 + k]?.getD 0#32).toNat / 2 := by
    intro k hk
    have hlt : cref + 3 + k < vs.arena.length := by omega
    unfold arenaClauseLits
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]
  have hne := hpw t1 t2 (by omega) (by omega) ht1
  rw [hget t1 (by omega), hget t2 ht2, heq] at hne
  exact hne rfl

public theorem filter_nodup_of_map {α β : Type _} {f : α → β} {l : List α}
    (h : (l.map f).Nodup) : l.Nodup := by
  induction l with
  | nil => exact .nil
  | cons a t ih =>
    simp only [List.map_cons, List.nodup_cons] at h
    exact List.nodup_cons.mpr ⟨fun ha => h.1 (List.mem_map_of_mem ha), ih h.2⟩

@[expose] public def LmBit2ClrInv (h : FullHdr) (ar : List (BitVec 32)) (lm0 : List (BitVec 8))
    (cref lo hi : Nat) (lm : List (BitVec 8)) : Prop :=
  lm.length = 2 * h.max_vars.toNat ∧
  (∀ l < 2 * h.max_vars.toNat,
    (lm[l]?.getD 0#8 &&& ~~~2#8) = (lm0[l]?.getD 0#8 &&& ~~~2#8)) ∧
  (∀ l < 2 * h.max_vars.toNat,
    (lm[l]?.getD 0#8 &&& 2#8) ≠ 0#8 →
      ∃ t, lo ≤ t ∧ t < hi ∧ (ar[cref + 3 + t]?.getD 0#32).toNat = l)

public theorem lmBit2ClrInv_of_lmBit2Inv {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref k csz : Nat}
    (hlm : LmBit2Inv h ar lm0 cref 0 k lm) (hk : k ≤ csz) :
    LmBit2ClrInv h ar lm0 cref 0 csz lm :=
  ⟨hlm.1, hlm.2.1, fun l hl hb2 =>
    let ⟨t, ht1, ht2, hteq, _⟩ := (hlm.2.2 l hl).mp hb2
    ⟨t, ht1, by omega, hteq⟩⟩

public theorem lmBit2ClrInv_step {h : FullHdr} {ar : List (BitVec 32)}
    {lm0 lm : List (BitVec 8)} {cref j csz : Nat}
    (hlm : LmBit2ClrInv h ar lm0 cref j csz lm) (hj : j < csz)
    (hj_lt : (ar[cref + 3 + j]?.getD 0#32).toNat < 2 * h.max_vars.toNat)
    (hnj : ∀ t, j < t → t < csz → ar[cref + 3 + t]?.getD 0#32 ≠ ar[cref + 3 + j]?.getD 0#32) :
    let l := (ar[cref + 3 + j]?.getD 0#32).toNat
    LmBit2ClrInv h ar lm0 cref (j + 1) csz (lm.set l (lm[l]?.getD 0#8 &&& ~~~2#8)) := by
  intro l
  obtain ⟨hlen, hbits, hb2⟩ := hlm
  refine ⟨by simp [hlen], fun x hx => ?_, fun x hx hb2' => ?_⟩
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_assoc,
        show (~~~2#8 &&& ~~~2#8 : BitVec 8) = ~~~2#8 from rfl]
      exact hbits l hx
    · rw [List.getElem?_set_ne (Ne.symm hxl)]; exact hbits x hx
  · by_cases hxl : x = l
    · subst hxl
      rw [List.getElem?_set_self (by omega), Option.getD_some, BitVec.and_assoc,
        show (~~~2#8 &&& 2#8 : BitVec 8) = 0#8 from rfl, BitVec.and_zero] at hb2'
      exact absurd rfl hb2'
    · rw [List.getElem?_set_ne (Ne.symm hxl)] at hb2'
      obtain ⟨t, ht1, ht2, hteq⟩ := hb2 x hx hb2'
      have ht_ne : t ≠ j := fun he => by subst he; exact hxl hteq.symm
      exact ⟨t, by omega, ht2, hteq⟩

public theorem lmBit2ClrInv_done {h : FullHdr} {ar : List (BitVec 32)} {lm0 lm : List (BitVec 8)}
    {cref hi : Nat} (hlm0_len : lm0.length = 2 * h.max_vars.toNat)
    (hlm0_b2 : ∀ l < 2 * h.max_vars.toNat, (lm0[l]?.getD 0#8 &&& 2#8) = 0#8)
    (hlm : LmBit2ClrInv h ar lm0 cref hi hi lm) : lm = lm0 := by
  apply filter_list_eq_of_getElem?_eq (by rw [hlm.1, hlm0_len])
  intro l hl_len
  have hl : l < 2 * h.max_vars.toNat := hlm.1 ▸ hl_len
  have hb_other := hlm.2.1 l hl
  have hb2 : (lm[l]?.getD 0#8 &&& 2#8) = 0#8 := by
    by_cases h2z : (lm[l]?.getD 0#8 &&& 2#8) = 0#8
    · exact h2z
    · exfalso; obtain ⟨t, ht1, ht2, _⟩ := hlm.2.2 l hl h2z; omega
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

end LeanQbe.T.Examples.Kissat.Proofs.Factor
