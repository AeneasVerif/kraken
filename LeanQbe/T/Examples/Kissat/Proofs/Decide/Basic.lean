/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Decide.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Base
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Dimacs
public import LeanQbe.T.Examples.Kissat.Spec.Ref.Sweep
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Pure & Invariant Helpers for `Proofs.Decide` (`Proofs.Decide.Basic`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `FullMem`, zero `public section`,
`set_option framecalc.check true`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Decide

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Limits
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Decide

/-! ## 1. Pure BitVec, Arithmetic & Indexing Helpers -/

public theorem bv8_sext32_eq_zero (x : BitVec 8) (h : x.signExtend 32 = 0#32) : x = 0#8 := by
  grind

public theorem bv64_shl1_toNat_lt {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  grind

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  grind

public theorem bv32_ofNat_lt32 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  grind

public theorem bv64_ofNat_lt64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  grind

public theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  grind

public theorem bv32_lit_even {ch : BitVec 64} (hlt : ch.toNat < 2 ^ 30) :
    ((ch <<< (1 : Nat)).setWidth 32).toNat = 2 * ch.toNat := by
  grind

public theorem bv32_lit_odd {ch : BitVec 64} (hlt : ch.toNat < 2 ^ 30) :
    (((ch <<< (1 : Nat)).setWidth 32) ||| 1#32).toNat = 2 * ch.toNat + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind

/-! ## 2. Footprint & Bounds Helpers -/

public theorem nextDecVarArrs_nodup : nextDecVarArrs.Nodup := by decide
public theorem randecArrs_nodup : randecArrs.Nodup := by decide
public theorem decideArrs_nodup : decideArrs.Nodup := by decide

public theorem randecArrs_sub_decide : randecArrs ⊆ decideArrs := by decide
public theorem nextDecVarArrs_sub_decide : nextDecVarArrs ⊆ decideArrs := by decide

public theorem expectedArrLen_congr_cfg {h h' : FullHdr} (hc : h.CfgEq h') (a : ArrayFieldTag) :
    expectedArrLen h' a = expectedArrLen h a :=
  expectedArrLen_congr_hdr hc a

public theorem arrLensOk_mono {h : FullHdr} {as bs : List ArrayFieldTag} {vs : ArrVals}
    (hsub : as ⊆ bs) (hlen : ArrLensOk h bs vs) : ArrLensOk h as vs :=
  fun a ha => hlen a (hsub ha)

public theorem denseHdrBounds_of_decideHdr {h h' : FullHdr}
    (hb : DenseHdrBounds h)
    (heq : h' = decideHdr h h'.trail_end h'.cur_level h'.unassigned
      h'.rng_state h'.heap_len h'.q_search_idx h'.q_search_stamp)
    (hte : h'.trail_end.toNat ≤ h.cur_vars.toNat)
    (hpr : h.propagated.toNat ≤ h'.trail_end.toNat) :
    DenseHdrBounds h' := by
  have hm : h'.max_vars = h.max_vars := by rw [heq]; rfl
  have ha : h'.arena_cap = h.arena_cap := by rw [heq]; rfl
  have hw : h'.wcap = h.wcap := by rw [heq]; rfl
  have hcv : h'.cur_vars = h.cur_vars := by rw [heq]; rfl
  have hal : h'.arena_len = h.arena_len := by rw [heq]; rfl
  have hwl : h'.wlen = h.wlen := by rw [heq]; rfl
  have hp : h'.propagated = h.propagated := by rw [heq]; rfl
  exact
    { max_vars_lt := hm ▸ hb.max_vars_lt
      arena_cap_lt := ha ▸ hb.arena_cap_lt
      wcap_lt := hw ▸ hb.wcap_lt
      cur_vars_le := hcv ▸ hm ▸ hb.cur_vars_le
      arena_len_le := hal ▸ ha ▸ hb.arena_len_le
      wlen_le := hwl ▸ hw ▸ hb.wlen_le
      trail_end_le := hcv ▸ hte
      propagated_le := hp ▸ hpr }

/-! ## 3. Core Witness Decision-Assignment Preservation Lemma -/

private theorem coreWitness_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  intro i hi hdv
  rcases (litVar_eq_iff _ l).mp hdv with h1 | h2
  · have := hw.trail_vals_true i hi; rw [h1, hz] at this; cases this
  · have htr := hw.trail_vals_true i hi
    have hff := (hw.vals_neg_iff l hl).mpr
      (by change vs.values[litNeg l]?.getD 0#8 = 1#8; rw [← h2]; exact htr)
    rw [hz] at hff; cases hff

public theorem coreWitness_trail_end_lt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hw.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hw.trail_lits_lt i hi; omega) (by omega)
    (coreWitness_vals_zero_not_trail hw hl hun)

private theorem decide_hun {F0 : CNF Nat} {F_cur : List (List Nat)} {h : FullHdr}
    {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) {v : Nat} {lit : BitVec 32}
    (hv_lt : v < h.cur_vars.toNat) (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8)
    (hlit_eq : lit.toNat = 2 * v ∨ lit.toNat = 2 * v + 1) :
    vs.values[lit.toNat]?.getD 0#8 = 0#8 := by
  rcases hlit_eq with he | ho
  · rw [he]; exact hval0
  · rw [ho]
    rcases hw.vals_domain (2 * v + 1) (by omega) with h0 | h1 | hff
    · exact h0
    · have hx1 : (2 * v) ^^^ 1 = 2 * v + 1 := by
        change litNeg (2 * v) = 2 * v + 1; rw [litNeg_eq]; simp
      have := (hw.vals_neg_iff (2 * v) (by omega)).mpr (by rw [hx1]; exact h1)
      rw [hval0] at this; cases this
    · have hx2 : (2 * v + 1) ^^^ 1 = 2 * v := by
        change litNeg (2 * v + 1) = 2 * v; rw [litNeg_eq]; simp
      have := (hw.vals_neg_iff (2 * v + 1) (by omega)).mp hff
      rw [hx2, hval0] at this; cases this

private theorem decide_frame_trail_ok {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} {nlvl : BitVec 64} {lit : BitVec 32} {v : Nat}
    (hw : CoreWitnessInv F0 F_cur h vs) (hcl' : h'.cur_level = nlvl)
    (hte'_n : h'.trail_end.toNat = h.trail_end.toNat + 1)
    (hnlvl_toNat : nlvl.toNat = h.cur_level.toNat + 1)
    (hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v)
    (htrl_get : ∀ i < h.trail_end.toNat + 1, vs'.trail[i]?.getD 0#32 =
      if i = h.trail_end.toNat then lit else vs.trail[i]?.getD 0#32)
    (hlvl_get : ∀ u < h.cur_vars.toNat, vs'.level[u]?.getD 0#32 =
      if u = v then BitVec.ofNat 32 nlvl.toNat else vs.level[u]?.getD 0#32)
    (hft_get : ∀ L ≤ nlvl.toNat, (vs'.frame_trail[L]?.getD 0#32).toNat =
      if L = nlvl.toNat then h.trail_end.toNat else (vs.frame_trail[L]?.getD 0#32).toNat) :
    (∀ L ≤ h'.cur_level.toNat,
      (if L = 0 then 0 else (vs'.frame_trail[L]?.getD 0#32).toNat) ≤ h'.trail_end.toNat) ∧
    (∀ L1 L2, L1 ≤ L2 → L2 ≤ h'.cur_level.toNat →
      (if L1 = 0 then 0 else (vs'.frame_trail[L1]?.getD 0#32).toNat) ≤
      (if L2 = 0 then 0 else (vs'.frame_trail[L2]?.getD 0#32).toNat)) ∧
    (∀ L, 1 ≤ L → L ≤ h'.cur_level.toNat → ∀ i < (vs'.frame_trail[L]?.getD 0#32).toNat,
      (vs'.level[(vs'.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat < L) := by
  refine ⟨fun L hL => ?_, fun L1 L2 h12 h2 => ?_, fun L hL1 hLle i hi => ?_⟩
  · by_cases hLz : L = 0
    · simp [hLz]
    · rw [hcl'] at hL; rw [hte'_n]
      simp only [hLz, ↓reduceIte]; rw [hft_get L hL]; split
      · omega
      · have hftL := hw.frame_trail_lt L (by omega)
        simp only [hLz, ↓reduceIte] at hftL; omega
  · rw [hcl'] at h2
    by_cases h1z : L1 = 0
    · simp [h1z]
    · have h2z : L2 ≠ 0 := by omega
      simp only [h1z, h2z, ↓reduceIte]; rw [hft_get L1 (by omega), hft_get L2 h2]
      by_cases h2e : L2 = nlvl.toNat
      · by_cases h1e : L1 = nlvl.toNat
        · simp [h1e, h2e]
        · simp only [h1e, h2e, ↓reduceIte]
          have hft1 := hw.frame_trail_lt L1 (by omega)
          simpa only [h1z, ↓reduceIte] using hft1
      · have h1n : L1 ≠ nlvl.toNat := by omega
        simp only [h1n, h2e, ↓reduceIte]
        have hfm := hw.frame_trail_mono L1 L2 h12 (by omega)
        simpa only [h1z, h2z, ↓reduceIte] using hfm
  · rw [hcl'] at hLle; rw [hft_get L hLle] at hi
    by_cases hLe : L = nlvl.toNat
    · subst hLe; simp only [↓reduceIte] at hi
      have hi_lt := hw.trail_lits_lt i hi
      rw [htrl_get i (by omega), ite_eq_right (by omega), hlvl_get _ (by omega),
        ite_eq_right (hnot_var i hi)]
      have := hw.lvl_le i hi; omega
    · simp only [hLe, ↓reduceIte] at hi
      have hftL := hw.frame_trail_lt L (by omega)
      simp only [Nat.ne_of_gt hL1, ↓reduceIte] at hftL
      have hi_te : i < h.trail_end.toNat := Nat.lt_of_lt_of_le hi hftL
      have hi_lt := hw.trail_lits_lt i hi_te
      rw [htrl_get i (by omega), ite_eq_right (by omega), hlvl_get _ (by omega),
        ite_eq_right (hnot_var i hi_te)]
      exact hw.frame_trail_before_lt L hL1 (by omega) i hi

public theorem decide_preserves_coreWitness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : DenseHdrBounds h) (hlen : ArrLensOk h decideArrs vs)
    (hw : CoreWitnessInv F0 F_cur h vs) (hfd : DecideFrameDecOk h vs.frame_dec)
    {v : Nat} {lit : BitVec 32} {flags' : List (BitVec 32)} {phases' : List (BitVec 8)}
    {unass' rng' hl' qsi' qss' : BitVec 64}
    (hfll : flags'.length = h.max_vars.toNat) (hphl : phases'.length = h.max_vars.toNat)
    (hv_lt : v < h.cur_vars.toNat) (hval0 : vs.values[2 * v]?.getD 0#8 = 0#8)
    (hlit_eq : lit.toNat = 2 * v ∨ lit.toNat = 2 * v + 1) :
    let nlvl := h.cur_level + 1#64
    let ftrl' := vs.frame_trail.set nlvl.toNat (BitVec.ofNat 32 h.trail_end.toNat)
    let fdec' := vs.frame_dec.set nlvl.toNat lit
    let h' := decideHdr h (h.trail_end + 1#64) nlvl unass' rng' hl' qsi' qss'
    let vs' : ArrVals :=
      { vs with
        values := (vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 0xFF#8
        flags := flags'
        level := vs.level.set (lit.toNat / 2) (BitVec.ofNat 32 nlvl.toNat)
        reason := vs.reason.set (lit.toNat / 2) 0xFFFFFFFF#32
        trail := vs.trail.set h.trail_end.toNat lit
        trail_pos := vs.trail_pos.set (lit.toNat / 2) (BitVec.ofNat 32 h.trail_end.toNat)
        frame_trail := ftrl'
        frame_dec := fdec'
        phases := phases' }
    DenseHdrBounds h' ∧ ArrLensOk h' decideArrs vs' ∧ CoreWitnessInv F0 F_cur h' vs' ∧
    DecideFrameDecOk h' vs'.frame_dec ∧ vs.values[lit.toNat]?.getD 0#8 = 0#8 ∧
    h.trail_end.toNat < h.cur_vars.toNat ∧ nlvl.toNat ≤ h.max_vars.toNat := by
  intro nlvl ftrl' fdec' h' vs'
  have hmaxv := hb.max_vars_lt; unfold dimacsBound at hmaxv
  have hcv := hb.cur_vars_le
  have hlit_lt : lit.toNat < 2 * h.cur_vars.toNat := by omega
  have hlit_v : lit.toNat / 2 = v := by omega
  have hneg_lt : lit.toNat ^^^ 1 < 2 * h.cur_vars.toNat := by
    change litNeg lit.toNat < 2 * h.cur_vars.toNat
    rw [litNeg_eq]; split <;> omega
  have hneg_ne : (lit.toNat ^^^ 1) ≠ lit.toNat := litNeg_ne_self lit.toNat
  have hun : vs.values[lit.toNat]?.getD 0#8 = 0#8 := decide_hun hw hv_lt hval0 hlit_eq
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat := coreWitness_trail_end_lt hw hlit_lt hun
  have hte_lt_max : h.trail_end.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hte_lt hcv
  have hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat := hw.cur_level_le
  have hnlvl_toNat : nlvl.toNat = h.cur_level.toNat + 1 := bv64_add1_toNat (by omega)
  have hnlvl_le : nlvl.toNat ≤ h.max_vars.toNat := by omega
  have hnl32 : nlvl.toNat < 2 ^ 32 := by omega
  have hte32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hte1_toNat : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := bv64_add1_toNat (by omega)
  have hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := by
    rw [← hlit_v]; exact coreWitness_vals_zero_not_trail hw hlit_lt hun
  have hvals_len : vs.values.length = 2 * h.max_vars.toNat := hlen .values (by decide)
  have hlvl_len : vs.level.length = h.max_vars.toNat := hlen .level (by decide)
  have hrsn_len : vs.reason.length = h.max_vars.toNat := hlen .reason (by decide)
  have htrl_len : vs.trail.length = h.max_vars.toNat := hlen .trail (by decide)
  have htp_len : vs.trail_pos.length = h.max_vars.toNat := hlen .trail_pos (by decide)
  have hft_len : vs.frame_trail.length = h.max_vars.toNat + 1 := hlen .frame_trail (by decide)
  have hfd_len : vs.frame_dec.length = h.max_vars.toNat + 1 := hlen .frame_dec (by decide)
  have hcfg : h.CfgEq h' := rfl
  have hcv' : h'.cur_vars = h.cur_vars := rfl
  have hcl' : h'.cur_level = nlvl := rfl
  have hte' : h'.trail_end = h.trail_end + 1#64 := rfl
  have hte'_n : h'.trail_end.toNat = h.trail_end.toNat + 1 := hte1_toNat
  have hb' : DenseHdrBounds h' :=
    denseHdrBounds_of_decideHdr hb rfl (by rw [hte'_n]; omega)
      (by rw [hte'_n]; have := hb.propagated_le; omega)
  have hlen' : ArrLensOk h' decideArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_cfg hcfg a]
    cases a <;> first
      | exact absurd ha (by decide)
      | (dsimp only [vs', ftrl', fdec', ArrVals.get, expectedArrLen, ArrayFieldTag.elemTy, Val]
         try simp only [List.length_set]
         first
          | exact hvals_len | exact hfll | exact hlvl_len | exact hrsn_len
          | exact htrl_len | exact htp_len | exact hft_len | exact hfd_len | exact hphl
          | exact hlen _ ha)
  have htrl_get : ∀ i < h.trail_end.toNat + 1,
      vs'.trail[i]?.getD 0#32 =
        if i = h.trail_end.toNat then lit else vs.trail[i]?.getD 0#32 := fun i _ => by
    dsimp only [vs']
    by_cases hie : i = h.trail_end.toNat
    · subst hie; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm hie)]; simp [hie]
  have hlvl_get : ∀ u < h.cur_vars.toNat,
      vs'.level[u]?.getD 0#32 =
        if u = v then BitVec.ofNat 32 nlvl.toNat else vs.level[u]?.getD 0#32 := fun u _ => by
    dsimp only [vs']; rw [hlit_v]
    by_cases huv : u = v
    · subst huv; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm huv)]; simp [huv]
  have hrsn_get : ∀ u < h.cur_vars.toNat,
      vs'.reason[u]?.getD 0xFFFFFFFF#32 =
        if u = v then 0xFFFFFFFF#32 else vs.reason[u]?.getD 0xFFFFFFFF#32 := fun u _ => by
    dsimp only [vs']; rw [hlit_v]
    by_cases huv : u = v
    · subst huv; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm huv)]; simp [huv]
  have htp_get : ∀ u < h.cur_vars.toNat,
      vs'.trail_pos[u]?.getD 0#32 =
        if u = v then BitVec.ofNat 32 h.trail_end.toNat else vs.trail_pos[u]?.getD 0#32 :=
    fun u _ => by
      dsimp only [vs']; rw [hlit_v]
      by_cases huv : u = v
      · subst huv; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
      · rw [List.getElem?_set_ne (Ne.symm huv)]; simp [huv]
  have hvals_get : ∀ l < 2 * h.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 =
        if l = lit.toNat then 1#8
        else if l = (lit.toNat ^^^ 1) then 0xFF#8
        else vs.values[l]?.getD 0#8 := fun l _ => by
    dsimp only [vs']
    by_cases hneg : l = (lit.toNat ^^^ 1)
    · subst hneg
      rw [List.getElem?_set_self (by simp [hvals_len]; omega), Option.getD_some]
      simp [hneg_ne]
    · rw [List.getElem?_set_ne (Ne.symm hneg)]
      by_cases hpos : l = lit.toNat
      · subst hpos; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
      · rw [List.getElem?_set_ne (Ne.symm hpos)]; simp only [hpos, hneg, ↓reduceIte]
  have hft_get : ∀ L ≤ nlvl.toNat, (ftrl'[L]?.getD 0#32).toNat =
      if L = nlvl.toNat then h.trail_end.toNat else (vs.frame_trail[L]?.getD 0#32).toNat :=
    fun L _ => by
      dsimp only [ftrl']
      by_cases hL : L = nlvl.toNat
      · subst hL
        rw [List.getElem?_set_self (by omega), Option.getD_some, bv32_ofNat_lt32 hte32]
        simp
      · rw [List.getElem?_set_ne (Ne.symm hL)]; simp [hL]
  have hfd_get : ∀ L ≤ nlvl.toNat, (fdec'[L]?.getD 0#32).toNat =
      if L = nlvl.toNat then lit.toNat else (vs.frame_dec[L]?.getD 0#32).toNat := fun L _ => by
    dsimp only [fdec']
    by_cases hL : L = nlvl.toNat
    · subst hL; rw [List.getElem?_set_self (by omega), Option.getD_some]; simp
    · rw [List.getElem?_set_ne (Ne.symm hL)]; simp [hL]
  have hte_bv_eq : h'.trail_end.toNat = h.trail_end.toNat + 1 := hte'_n
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := by rw [hcv']; exact hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := by change ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena
                  rw [hcv']; exact hw.arena
      watches := by change ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
                      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk
                    rw [hcv']; exact hw.watches
      cur_level_le := by rw [hcl', hte'_n, hnlvl_toNat]; omega
      trail_lits_lt := fun i hi => by
        rw [hte'_n] at hi; rw [hcv', htrl_get i hi]
        by_cases hie : i = h.trail_end.toNat
        · simp only [hie, ↓reduceIte]; exact hlit_lt
        · simp only [hie, ↓reduceIte]; exact hw.trail_lits_lt i (by omega)
      trail_vars_nodup := fun i j hi hj hdv => by
        rw [hte'_n] at hi hj; rw [htrl_get i hi, htrl_get j hj] at hdv
        by_cases hie : i = h.trail_end.toNat <;> by_cases hje : j = h.trail_end.toNat
        · omega
        · simp only [hie, hje, ↓reduceIte, hlit_v] at hdv
          exact absurd hdv.symm (hnot_var j (by omega))
        · simp only [hie, hje, ↓reduceIte, hlit_v] at hdv
          exact absurd hdv (hnot_var i (by omega))
        · simp only [hie, hje, ↓reduceIte] at hdv
          exact hw.trail_vars_nodup i j (by omega) (by omega) hdv
      vals_domain := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl]
        split
        · exact Or.inr (Or.inl rfl)
        · split
          · exact Or.inr (Or.inr rfl)
          · exact hw.vals_domain l hl
      vals_neg_iff := fun l hl => by
        rw [hcv'] at hl
        have hxlt := xor1_lt_two_mul hl
        rw [hvals_get l hl, hvals_get (l ^^^ 1) hxlt]
        by_cases hneg : l = (lit.toNat ^^^ 1)
        · have hpos : l ^^^ 1 = lit.toNat := by
            rw [hneg]; exact litNeg_litNeg lit.toNat
          rw [hpos, hneg]; simp only [↓reduceIte, hneg_ne]
        · by_cases hpos : l = lit.toNat
          · simp only [hpos, ↓reduceIte, hneg_ne]; decide
          · have hpos1 : l ^^^ 1 ≠ lit.toNat := fun h =>
            hneg (by rw [← h]; exact (litNeg_litNeg l).symm)
            have hneg1 : l ^^^ 1 ≠ (lit.toNat ^^^ 1) := fun h => hpos (by
              have := congrArg (· ^^^ 1) h
              change litNeg (litNeg l) = litNeg (litNeg lit.toNat) at this
              simpa [litNeg_litNeg] using this)
            simp [hpos, hneg, hpos1, hneg1, hw.vals_neg_iff l hl]
      trail_vals_true := fun i hi => by
        rw [hte'_n] at hi; rw [htrl_get i hi]
        by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte, hvals_get _ hlit_lt, ↓reduceIte]
        · simp only [hie, ↓reduceIte]
          have hi_lt := hw.trail_lits_lt i (by omega)
          have hnv := hnot_var i (by omega)
          have hne1 : (vs.trail[i]?.getD 0#32).toNat ≠ lit.toNat := fun h => hnv (by rw [h, hlit_v])
          have hne2 : (vs.trail[i]?.getD 0#32).toNat ≠ (lit.toNat ^^^ 1) := fun h => by
            have hd := congrArg (· / 2) h
            have hx : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := litVar_litNeg lit.toNat
            rw [hx, hlit_v] at hd; exact hnv hd
          rw [hvals_get _ hi_lt]; simp [hne1, hne2, hw.trail_vals_true i (by omega)]
      vals_pos_on_trail := fun l hl h1 hpos => by
        rw [hcv'] at hl; rw [hte'_n]; rw [hvals_get l hl] at h1
        by_cases hlp : l = lit.toNat
        · subst hlp
          refine ⟨h.trail_end.toNat, by omega, ?_⟩
          rw [htrl_get h.trail_end.toNat (by omega)]; simp
        · simp only [hlp, ↓reduceIte] at h1
          by_cases hln : l = (lit.toNat ^^^ 1)
          · simp [hln] at h1
          · simp only [hln, ↓reduceIte] at h1
            have hnv : l / 2 ≠ v := fun hd => by
              rw [← hlit_v] at hd
              change litVar l = litVar lit.toNat at hd
              rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
              · exact hlp h
              · exact hln h
            rw [hlvl_get _ (by omega), ite_eq_right hnv] at hpos
            obtain ⟨i, hi, heq⟩ := hw.vals_pos_on_trail l hl h1 hpos
            refine ⟨i, by omega, ?_⟩
            rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]
      vals_lvl_le := fun l hl h1 => by
        rw [hcv'] at hl; rw [hcl']; rw [hvals_get l hl] at h1
        by_cases hlp : l = lit.toNat
        · subst hlp; rw [hlit_v, hlvl_get v hv_lt]; simp only [↓reduceIte, bv32_ofNat_lt32 hnl32]
          exact Nat.le_refl _
        · simp only [hlp, ↓reduceIte] at h1
          by_cases hln : l = (lit.toNat ^^^ 1)
          · simp [hln] at h1
          · simp only [hln, ↓reduceIte] at h1
            have hnv : l / 2 ≠ v := fun hd => by
              rw [← hlit_v] at hd
              change litVar l = litVar lit.toNat at hd
              rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
              · exact hlp h
              · exact hln h
            rw [hlvl_get _ (by omega), ite_eq_right hnv]
            have := hw.vals_lvl_le l hl h1; omega
      dec_earliest := fun i j hi hj heq ⟨hpos, hrsn⟩ => by
        rw [hte'_n] at hi hj
        rw [htrl_get i hi] at heq
        rw [htrl_get j hj] at heq hpos hrsn
        by_cases hie : i = h.trail_end.toNat <;> by_cases hje : j = h.trail_end.toNat
        · omega
        · simp only [hie, hje, ↓reduceIte, hlit_v] at heq
          have hj_lt := hw.trail_lits_lt j (by omega)
          rw [hlvl_get v hv_lt, hlvl_get _ (by omega)] at heq
          simp only [↓reduceIte, hnot_var j (by omega), bv32_ofNat_lt32 hnl32] at heq
          have := hw.lvl_le j (by omega); omega
        · simp only [hie, hje, ↓reduceIte, hlit_v] at heq
          have hi_lt := hw.trail_lits_lt i (by omega)
          rw [hlvl_get _ (by omega), hlvl_get v hv_lt] at heq
          simp only [hnot_var i (by omega), ↓reduceIte, bv32_ofNat_lt32 hnl32] at heq
          have := hw.lvl_le i (by omega); omega
        · simp only [hie, hje, ↓reduceIte] at heq hpos hrsn
          have hi_lt := hw.trail_lits_lt i (by omega)
          have hj_lt := hw.trail_lits_lt j (by omega)
          rw [hlvl_get _ (by omega), hlvl_get _ (by omega)] at heq
          rw [hlvl_get _ (by omega)] at hpos
          rw [hrsn_get _ (by omega)] at hrsn
          simp only [hnot_var i (by omega), hnot_var j (by omega), ↓reduceIte] at heq hpos hrsn
          exact hw.dec_earliest i j (by omega) (by omega) heq ⟨hpos, hrsn⟩
      levels_inhabited := fun L hL1 hLle => by
        rw [hcl'] at hLle; rw [hte'_n]
        by_cases hLe : L = nlvl.toNat
        · refine ⟨h.trail_end.toNat, by omega, ?_⟩
          rw [htrl_get h.trail_end.toNat (by omega)]; simp only [↓reduceIte, hlit_v]
          rw [hlvl_get v hv_lt]; simp only [↓reduceIte, bv32_ofNat_lt32 hnl32, hLe]
        · obtain ⟨i, hi, heq⟩ := hw.levels_inhabited L hL1 (by omega)
          refine ⟨i, by omega, ?_⟩
          have hi_lt := hw.trail_lits_lt i hi
          rw [htrl_get i (by omega), ite_eq_right (by omega), hlvl_get _ (by omega),
            ite_eq_right (hnot_var i hi)]
          exact heq
      vals_level0_sound := fun l hl h1 hl0 => by
        rw [hcv'] at hl; rw [hvals_get l hl] at h1
        by_cases hlp : l = lit.toNat
        · subst hlp; rw [hlit_v, hlvl_get v hv_lt] at hl0
          simp only [↓reduceIte, bv32_ofNat_lt32 hnl32] at hl0; omega
        · simp only [hlp, ↓reduceIte] at h1
          by_cases hln : l = (lit.toNat ^^^ 1)
          · simp [hln] at h1
          · simp only [hln, ↓reduceIte] at h1
            have hnv : l / 2 ≠ v := fun hd => by
              rw [← hlit_v] at hd
              change litVar l = litVar lit.toNat at hd
              rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
              · exact hlp h
              · exact hln h
            rw [hlvl_get _ (by omega), ite_eq_right hnv] at hl0
            exact hw.vals_level0_sound l hl h1 hl0
      trail_pos_inv := fun i hi => by
        rw [hte'_n] at hi; rw [htrl_get i hi]
        by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte, hlit_v]
          rw [htp_get v hv_lt]; simp only [↓reduceIte, bv32_ofNat_lt32 hte32]
        · simp only [hie, ↓reduceIte]
          have hi_lt := hw.trail_lits_lt i (by omega)
          rw [htp_get _ (by omega), ite_eq_right (hnot_var i (by omega))]
          exact hw.trail_pos_inv i (by omega)
      vals_level0_rsn_none := fun l hl h1 hl0 => by
        rw [hcv'] at hl; rw [hvals_get l hl] at h1
        by_cases hlp : l = lit.toNat
        · subst hlp; rw [hlit_v, hlvl_get v hv_lt] at hl0
          simp only [↓reduceIte, bv32_ofNat_lt32 hnl32] at hl0; omega
        · simp only [hlp, ↓reduceIte] at h1
          by_cases hln : l = (lit.toNat ^^^ 1)
          · simp [hln] at h1
          · simp only [hln, ↓reduceIte] at h1
            have hnv : l / 2 ≠ v := fun hd => by
              rw [← hlit_v] at hd
              change litVar l = litVar lit.toNat at hd
              rcases (litVar_eq_iff l lit.toNat).mp hd with h | h
              · exact hlp h
              · exact hln h
            rw [hlvl_get _ (by omega), ite_eq_right hnv] at hl0
            rw [hrsn_get _ (by omega), ite_eq_right hnv]
            exact hw.vals_level0_rsn_none l hl h1 hl0
      frame_trail_lt := (decide_frame_trail_ok hw hcl' hte'_n hnlvl_toNat hnot_var htrl_get
        hlvl_get hft_get).1
      frame_trail_mono := (decide_frame_trail_ok hw hcl' hte'_n hnlvl_toNat hnot_var htrl_get
        hlvl_get hft_get).2.1
      frame_trail_before_lt := (decide_frame_trail_ok hw hcl' hte'_n hnlvl_toNat hnot_var
        htrl_get hlvl_get hft_get).2.2
      reason_inv := fun idx hidx hrs => by
        rw [hte'_n] at hidx; rw [htrl_get idx hidx] at hrs ⊢
        by_cases hie : idx = h.trail_end.toNat
        · simp only [hie, ↓reduceIte, hlit_v] at hrs
          rw [hrsn_get v hv_lt] at hrs; simp at hrs
        · simp only [hie, ↓reduceIte] at hrs ⊢
          have hi_te : idx < h.trail_end.toNat := by omega
          have hi_lt := hw.trail_lits_lt idx hi_te
          rw [hrsn_get _ (by omega), ite_eq_right (hnot_var idx hi_te)] at hrs ⊢
          have hrs0 := hw.reason_inv idx hi_te hrs
          dsimp only at hrs0 ⊢
          split
          · rename_i hbin
            split at hrs0
            · obtain ⟨hot_lt, hent, hres⟩ := hrs0
              refine ⟨by rw [hcv']; exact hot_lt, hent, ?_⟩
              rcases hres with ⟨hot0, hotff⟩ | ⟨k, hk_lt, hk_eq, hk_lvl⟩
              · left
                let ot := (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                  0x7FFFFFFF#32).toNat
                have hx2 : (2 * v + 1) ^^^ 1 = 2 * v := by
                  change litNeg (2 * v + 1) = 2 * v; rw [litNeg_eq]; simp
                change (vs'.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs'.values[ot]?.getD 0#8 = 255#8
                by_cases hnv_ot : ot / 2 = v
                · have hot_v : ot = 2 * v ∨ ot = 2 * v + 1 := by omega
                  have hotff' : vs.values[ot]?.getD 0#8 = 255#8 := hotff
                  rcases hot_v with h0 | h1
                  · rw [h0, hval0] at hotff'; cases hotff'
                  · have hff1 := (hw.vals_neg_iff (2 * v + 1) (by omega)).mp (h1 ▸ hotff')
                    rw [hx2, hval0] at hff1; cases hff1
                · have hne1 : ot ≠ lit.toNat := fun h => hnv_ot (by rw [h, hlit_v])
                  have hne2 : ot ≠ (lit.toNat ^^^ 1) := fun h =>
                    hnv_ot (by
                      have := congrArg (· / 2) h
                      have hx : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := litVar_litNeg lit.toNat
                      rw [hx, hlit_v] at this; exact this)
                  rw [hlvl_get _ (by omega), ite_eq_right hnv_ot, hvals_get _ hot_lt]
                  change (vs.level[ot / 2]?.getD 0#32).toNat = 0 ∧
                    (if ot = lit.toNat then 1#8 else if ot = lit.toNat ^^^ 1 then 255#8
                      else vs.values[ot]?.getD 0#8) = 255#8
                  simp only [ite_eq_right hne1, ite_eq_right hne2]; exact ⟨hot0, hotff⟩
              · right
                have hk_lt_ot := hw.trail_lits_lt k (by omega)
                have hnv_k : (vs.trail[k]?.getD 0#32).toNat / 2 ≠ v := hnot_var k (by omega)
                have hxor : ∀ n : Nat, (n ^^^ 1) / 2 = n / 2 := litVar_litNeg
                have hdiv := congrArg (· / 2) hk_eq
                rw [hxor] at hdiv; rw [hdiv] at hnv_k
                refine ⟨k, by omega, ?_, ?_⟩
                · rw [htrl_get k (by omega), ite_eq_right (by omega)]; exact hk_eq
                · rw [hlvl_get _ (by omega), ite_eq_right hnv_k,
                    hlvl_get _ (by omega), ite_eq_right (hnot_var idx hi_te)]
                  exact hk_lvl
            · exact absurd hbin ‹_›
          · rename_i hbin
            split at hrs0
            · exact absurd ‹_› hbin
            · obtain ⟨href, hng, hq⟩ := hrs0
              refine ⟨href, hng, fun q hqm => ?_⟩
              rcases hq q hqm with rfl | ⟨hq0, hqff⟩ | ⟨k, hk_lt, hk_eq, hk_lvl⟩
              · exact Or.inl rfl
              · right; left
                have hq_lt := hw.arena.lits_lt _ href hng q hqm
                have hx2 : (2 * v + 1) ^^^ 1 = 2 * v := by
                  change litNeg (2 * v + 1) = 2 * v; rw [litNeg_eq]; simp
                by_cases hnv_q : q / 2 = v
                · have hq_v : q = 2 * v ∨ q = 2 * v + 1 := by omega
                  rcases hq_v with h0 | h1
                  · rw [h0, hval0] at hqff; cases hqff
                  · have hff1 := (hw.vals_neg_iff (2 * v + 1) (by omega)).mp (h1 ▸ hqff)
                    rw [hx2, hval0] at hff1; cases hff1
                · have hne1 : q ≠ lit.toNat := fun h => hnv_q (by rw [h, hlit_v])
                  have hne2 : q ≠ (lit.toNat ^^^ 1) := fun h =>
                    hnv_q (by
                      have := congrArg (· / 2) h
                      have hx : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := litVar_litNeg lit.toNat
                      rw [hx, hlit_v] at this; exact this)
                  rw [hlvl_get _ (by omega), ite_eq_right hnv_q, hvals_get _ hq_lt]
                  simp [hne1, hne2, hq0, hqff]
              · right; right
                have hk_lt_q := hw.trail_lits_lt k (by omega)
                have hnv_k : (vs.trail[k]?.getD 0#32).toNat / 2 ≠ v := hnot_var k (by omega)
                have hq_lt := hw.arena.lits_lt _ href hng q hqm
                have hxor : (q ^^^ 1) / 2 = q / 2 := litVar_litNeg q
                have hq_v : q / 2 ≠ v := by
                  have hdiv := congrArg (· / 2) hk_eq; rw [hxor] at hdiv; rwa [← hdiv]
                refine ⟨k, by omega, ?_, ?_⟩
                · rw [htrl_get k (by omega), ite_eq_right (by omega)]; exact hk_eq
                · rw [hlvl_get _ (by omega), ite_eq_right hq_v,
                    hlvl_get _ (by omega), ite_eq_right (hnot_var idx hi_te)]
                  exact hk_lvl
      reason_lit_mem := fun idx hidx hrs hbin => by
        rw [hte'_n] at hidx; rw [htrl_get idx hidx] at hrs hbin ⊢
        by_cases hie : idx = h.trail_end.toNat
        · simp only [hie, ↓reduceIte, hlit_v] at hrs
          rw [hrsn_get v hv_lt] at hrs; simp at hrs
        · simp only [hie, ↓reduceIte] at hrs hbin ⊢
          have hi_te : idx < h.trail_end.toNat := by omega
          have hi_lt := hw.trail_lits_lt idx hi_te
          rw [hrsn_get _ (by omega), ite_eq_right (hnot_var idx hi_te)] at hrs hbin ⊢
          exact hw.reason_lit_mem idx hi_te hrs hbin
      srch_ok := hw.srch_ok }
  have hfd' : DecideFrameDecOk h' vs'.frame_dec := fun L hL1 hLle => by
    rw [hcl'] at hLle; rw [hcv']
    change (fdec'[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
    rw [hfd_get L hLle]
    split
    · exact hlit_lt
    · exact hfd L hL1 (by omega)
  exact ⟨hb', hlen', hw', hfd', hun, hte_lt, hnlvl_le⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
