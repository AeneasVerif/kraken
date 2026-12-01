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
  ext i hi
  have h1 := congrArg (·[i]) h
  simpa [BitVec.getElem_signExtend, hi, show i < 32 by omega] using h1

public theorem bv64_shl1_toNat_lt {x : BitVec 64} (h : 2 * x.toNat < 2 ^ 64) :
    (x <<< (1 : Nat)).toNat = 2 * x.toNat := by
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, show 2 ^ 1 = 2 from rfl,
    show x.toNat * 2 = 2 * x.toNat by omega, Nat.mod_eq_of_lt h]

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem bv32_ofNat_lt32 {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_ofNat_lt64 {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_add1_toNat {x : BitVec 64} (hx : x.toNat + 1 < 2 ^ 64) :
    (x + 1#64).toNat = x.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt hx]

public theorem bv32_lit_even {ch : BitVec 64} (hlt : ch.toNat < 2 ^ 30) :
    ((ch <<< (1 : Nat)).setWidth 32).toNat = 2 * ch.toNat := by
  have h1 : (ch <<< (1 : Nat)).toNat = 2 * ch.toNat := bv64_shl1_toNat_lt (by omega)
  rw [BitVec.toNat_setWidth, h1, Nat.mod_eq_of_lt (by omega)]

public theorem bv32_lit_odd {ch : BitVec 64} (hlt : ch.toNat < 2 ^ 30) :
    (((ch <<< (1 : Nat)).setWidth 32) ||| 1#32).toNat = 2 * ch.toNat + 1 := by
  have he : ((ch <<< (1 : Nat)).setWidth 32).toNat = 2 * ch.toNat := bv32_lit_even hlt
  rw [BitVec.toNat_or, he, show (1#32 : BitVec 32).toNat = 1 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ k =>
    have h1 : (2 * ch.toNat).testBit (k + 1) = ch.toNat.testBit k := by
      rw [Nat.testBit_succ, show (2 * ch.toNat) / 2 = ch.toNat by omega]
    have h2 : (1 : Nat).testBit (k + 1) = false := by
      rw [Nat.testBit_succ]; simp
    have h3 : (2 * ch.toNat + 1).testBit (k + 1) = ch.toNat.testBit k := by
      rw [Nat.testBit_succ, show (2 * ch.toNat + 1) / 2 = ch.toNat by omega]
    rw [h1, h2, h3, Bool.or_false]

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

private theorem coreWitness_vals_zero_iff {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) :
    vs.values[l]?.getD 0#8 = 0#8 ↔
      ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 := by
  constructor
  · intro hz i hi hdv
    rcases (litVar_eq_iff _ l).mp hdv with h1 | h2
    · have := (hw.vals_true_iff l hl).mpr ⟨i, hi, h1⟩; rw [hz] at this; cases this
    · have := (hw.vals_false_iff l hl).mpr ⟨i, hi, h2⟩; rw [hz] at this; cases this
  · intro hnot
    rcases hw.vals_domain l hl with h0 | h1 | hff
    · exact h0
    · obtain ⟨i, hi, heq⟩ := (hw.vals_true_iff l hl).mp h1
      exact absurd (congrArg (· / 2) heq) (hnot i hi)
    · obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff l hl).mp hff
      exact absurd ((congrArg (· / 2) heq).trans (litVar_litNeg l)) (hnot i hi)

public theorem coreWitness_trail_end_lt {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2)
    (fun i j hi hj heq => hw.trail_vars_nodup i j hi hj heq)
    (fun i hi => by have := hw.trail_lits_lt i hi; omega) (by omega)
    ((coreWitness_vals_zero_iff hw hl).mp hun)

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
  have hun : vs.values[lit.toNat]?.getD 0#8 = 0#8 := by
    rcases hlit_eq with he | ho
    · rw [he]; exact hval0
    · have hnot0 := (coreWitness_vals_zero_iff hw
        (by omega : 2 * v < 2 * h.cur_vars.toNat)).mp hval0
      rw [ho]
      exact (coreWitness_vals_zero_iff hw (by omega : 2 * v + 1 < 2 * h.cur_vars.toNat)).mpr
        fun i hi => by have := hnot0 i hi; omega
  have hte_lt : h.trail_end.toNat < h.cur_vars.toNat := coreWitness_trail_end_lt hw hlit_lt hun
  have hte_lt_max : h.trail_end.toNat < h.max_vars.toNat := Nat.lt_of_lt_of_le hte_lt hcv
  have hcl_le : h.cur_level.toNat ≤ h.trail_end.toNat := hw.cur_level_le
  have hnlvl_toNat : nlvl.toNat = h.cur_level.toNat + 1 := bv64_add1_toNat (by omega)
  have hnlvl_le : nlvl.toNat ≤ h.max_vars.toNat := by omega
  have hnl32 : nlvl.toNat < 2 ^ 32 := by omega
  have hte32 : h.trail_end.toNat < 2 ^ 32 := by omega
  have hte1_toNat : (h.trail_end + 1#64).toNat = h.trail_end.toNat + 1 := bv64_add1_toNat (by omega)
  have hnot_var : ∀ i < h.trail_end.toNat, (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := by
    rw [← hlit_v]; exact (coreWitness_vals_zero_iff hw hlit_lt).mp hun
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
      vals_true_iff := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl, hte'_n]
        constructor
        · intro h1
          by_cases hpos : l = lit.toNat
          · refine ⟨h.trail_end.toNat, by omega, ?_⟩
            rw [htrl_get h.trail_end.toNat (by omega)]; simp [hpos]
          · simp only [hpos, ↓reduceIte] at h1
            by_cases hneg : l = (lit.toNat ^^^ 1)
            · simp [hneg] at h1
            · simp only [hneg, ↓reduceIte] at h1
              obtain ⟨i, hi, heq⟩ := (hw.vals_true_iff l hl).mp h1
              refine ⟨i, by omega, ?_⟩
              rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]
        · rintro ⟨i, hi, heq⟩
          rw [htrl_get i hi] at heq
          by_cases hie : i = h.trail_end.toNat
          · simp only [hie, ↓reduceIte] at heq; subst heq; simp
          · simp only [hie, ↓reduceIte] at heq
            have hnv : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := hnot_var i (by omega)
            have hne1 : l ≠ lit.toNat := fun h => hnv (by rw [heq, h, hlit_v])
            have hne2 : l ≠ (lit.toNat ^^^ 1) := fun h => by
              have hd := congrArg (· / 2) heq
              have hx := litVar_litNeg lit.toNat
              change (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 at hx
              rw [h, hx, hlit_v] at hd; exact hnv hd
            simp only [hne1, hne2, ↓reduceIte]
            exact (hw.vals_true_iff l hl).mpr ⟨i, by omega, heq⟩
      vals_false_iff := fun l hl => by
        rw [hcv'] at hl; rw [hvals_get l hl, hte'_n]
        constructor
        · intro hff
          by_cases hpos : l = lit.toNat
          · simp [hpos] at hff
          · simp only [hpos, ↓reduceIte] at hff
            by_cases hneg : l = (lit.toNat ^^^ 1)
            · refine ⟨h.trail_end.toNat, by omega, ?_⟩
              rw [htrl_get h.trail_end.toNat (by omega)]
              simp only [↓reduceIte, hneg]
              change lit.toNat = litNeg (litNeg lit.toNat)
              exact (litNeg_litNeg lit.toNat).symm
            · simp only [hneg, ↓reduceIte] at hff
              obtain ⟨i, hi, heq⟩ := (hw.vals_false_iff l hl).mp hff
              refine ⟨i, by omega, ?_⟩
              rw [htrl_get i (by omega)]; simp [show i ≠ h.trail_end.toNat by omega, heq]
        · rintro ⟨i, hi, heq⟩
          rw [htrl_get i hi] at heq
          by_cases hie : i = h.trail_end.toNat
          · simp only [hie, ↓reduceIte] at heq
            have hnl : l = (lit.toNat ^^^ 1) := by
              have hnn := litNeg_litNeg l
              change (l ^^^ 1) ^^^ 1 = l at hnn
              rw [← hnn, heq]
            simp [hnl, hneg_ne]
          · simp only [hie, ↓reduceIte] at heq
            have hnv : (vs.trail[i]?.getD 0#32).toNat / 2 ≠ v := hnot_var i (by omega)
            have hx_l : (l ^^^ 1) / 2 = l / 2 := litVar_litNeg l
            have hx_lit : (lit.toNat ^^^ 1) / 2 = lit.toNat / 2 := litVar_litNeg lit.toNat
            have hne1 : l ≠ lit.toNat := fun h => by
              have := congrArg (· / 2) heq; rw [hx_l, h, hlit_v] at this; exact hnv this
            have hne2 : l ≠ (lit.toNat ^^^ 1) := fun h => by
              have := congrArg (· / 2) heq; rw [hx_l, h, hx_lit, hlit_v] at this; exact hnv this
            simp only [hne1, hne2, ↓reduceIte]
            exact (hw.vals_false_iff l hl).mpr ⟨i, by omega, heq⟩
      lvl_le := fun i hi => by
        rw [hte'_n] at hi; rw [hcl', htrl_get i hi]
        by_cases hie : i = h.trail_end.toNat
        · simp only [hie, ↓reduceIte, hlit_v]
          rw [hlvl_get v hv_lt]; simp only [↓reduceIte, bv32_ofNat_lt32 hnl32, Nat.le_refl]
        · simp only [hie, ↓reduceIte]
          have hlt := hw.trail_lits_lt i (by omega)
          rw [hlvl_get _ (by omega), ite_eq_right (hnot_var i (by omega))]
          have := hw.lvl_le i (by omega); omega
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
      level0_sound := fun i hi hl0 => by
        rw [hte'_n] at hi; rw [htrl_get i hi] at hl0 ⊢
        by_cases hie : i = h.trail_end.toNat
        · simp only [hie, ↓reduceIte, hlit_v] at hl0
          rw [hlvl_get v hv_lt] at hl0
          simp only [↓reduceIte, bv32_ofNat_lt32 hnl32] at hl0; omega
        · simp only [hie, ↓reduceIte] at hl0 ⊢
          have hi_lt := hw.trail_lits_lt i (by omega)
          rw [hlvl_get _ (by omega), ite_eq_right (hnot_var i (by omega))] at hl0
          exact hw.level0_sound i (by omega) hl0
      trail_pos_inv := fun i hi => by
        rw [hte'_n] at hi; rw [htrl_get i hi]
        by_cases hie : i = h.trail_end.toNat
        · subst hie; simp only [↓reduceIte, hlit_v]
          rw [htp_get v hv_lt]; simp only [↓reduceIte, bv32_ofNat_lt32 hte32]
        · simp only [hie, ↓reduceIte]
          have hi_lt := hw.trail_lits_lt i (by omega)
          rw [htp_get _ (by omega), ite_eq_right (hnot_var i (by omega))]
          exact hw.trail_pos_inv i (by omega)
      level0_rsn_none := fun idx hidx hl0 => by
        rw [hte'_n] at hidx; rw [htrl_get idx hidx] at hl0 ⊢
        by_cases hie : idx = h.trail_end.toNat
        · simp only [hie, ↓reduceIte, hlit_v] at hl0
          rw [hlvl_get v hv_lt] at hl0
          simp only [↓reduceIte, bv32_ofNat_lt32 hnl32] at hl0; omega
        · simp only [hie, ↓reduceIte] at hl0 ⊢
          have hi_lt := hw.trail_lits_lt idx (by omega)
          rw [hlvl_get _ (by omega), ite_eq_right (hnot_var idx (by omega))] at hl0
          rw [hrsn_get _ (by omega), ite_eq_right (hnot_var idx (by omega))]
          exact hw.level0_rsn_none idx (by omega) hl0
      frame_trail_lt := fun L hL => by
        rw [hcl'] at hL; rw [hte'_n]
        change (ftrl'[L]?.getD 0#32).toNat ≤ h.trail_end.toNat + 1
        rw [hft_get L hL]
        split
        · omega
        · have := hw.frame_trail_lt L (by omega); omega
      frame_trail_mono := fun L1 L2 h12 h2 => by
        rw [hcl'] at h2
        change (ftrl'[L1]?.getD 0#32).toNat ≤ (ftrl'[L2]?.getD 0#32).toNat
        rw [hft_get L1 (by omega), hft_get L2 h2]
        by_cases h2e : L2 = nlvl.toNat
        · by_cases h1e : L1 = nlvl.toNat
          · simp [h1e, h2e]
          · simp only [h1e, h2e, ↓reduceIte]; exact hw.frame_trail_lt L1 (by omega)
        · have h1n : L1 ≠ nlvl.toNat := by omega
          simp only [h1n, h2e, ↓reduceIte]; exact hw.frame_trail_mono L1 L2 h12 (by omega)
      frame_trail_before_lt := fun L hL1 hLle i hi => by
        rw [hcl'] at hLle
        change _ < L
        change i < (ftrl'[L]?.getD 0#32).toNat at hi
        rw [hft_get L hLle] at hi
        by_cases hLe : L = nlvl.toNat
        · subst hLe; simp only [↓reduceIte] at hi
          have hi_lt := hw.trail_lits_lt i hi
          rw [htrl_get i (by omega), ite_eq_right (by omega), hlvl_get _ (by omega),
            ite_eq_right (hnot_var i hi)]
          have := hw.lvl_le i hi; omega
        · simp only [hLe, ↓reduceIte] at hi
          have hi_te : i < h.trail_end.toNat :=
            Nat.lt_of_lt_of_le hi (hw.frame_trail_lt L (by omega))
          have hi_lt := hw.trail_lits_lt i hi_te
          rw [htrl_get i (by omega), ite_eq_right (by omega), hlvl_get _ (by omega),
            ite_eq_right (hnot_var i hi_te)]
          exact hw.frame_trail_before_lt L hL1 (by omega) i hi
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
            · obtain ⟨hot_lt, hent, k, hk_lt, hk_eq, hk_lvl⟩ := hrs0
              have hk_lt_ot := hw.trail_lits_lt k (by omega)
              have hnv_k : (vs.trail[k]?.getD 0#32).toNat / 2 ≠ v := hnot_var k (by omega)
              have hxor : ∀ n : Nat, (n ^^^ 1) / 2 = n / 2 := litVar_litNeg
              have hdiv := congrArg (· / 2) hk_eq
              rw [hxor] at hdiv; rw [hdiv] at hnv_k
              refine ⟨by rw [hcv']; exact hot_lt, hent, k, by omega, ?_, ?_⟩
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
              rcases hq q hqm with rfl | ⟨k, hk_lt, hk_eq, hk_lvl⟩
              · exact Or.inl rfl
              · right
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
          exact hw.reason_lit_mem idx hi_te hrs hbin }
  have hfd' : DecideFrameDecOk h' vs'.frame_dec := fun L hL1 hLle => by
    rw [hcl'] at hLle; rw [hcv']
    change (fdec'[L]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
    rw [hfd_get L hLle]
    split
    · exact hlit_lt
    · exact hfd L hL1 (by omega)
  exact ⟨hb', hlen', hw', hfd', hun, hte_lt, hnlvl_le⟩

end LeanQbe.T.Examples.Kissat.Proofs.Decide
