/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Deps
public import LeanQbe.T.Examples.Kissat.Proofs.Deduce.Basic
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_reason
public import LeanQbe.T.Examples.Kissat.Spec.Deduce.kissat_analyze_literal
public import LeanQbe.T.Examples.Kissat.Spec.Tiers.kissat_record_glue_used
public import LeanQbe.T.Examples.Kissat.Src.Deduce
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Helpers for `kissat_analyze_reason` (`Proofs.Deduce.AnalyzeReasonHelpers`)

Pure BitVec/list/invariant helpers, binary-branch adapter, glue-update preservation, and
literal-loop step lemmas for `Proofs.Deduce.kissat_analyze_reason`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true

namespace LeanQbe.T.Examples.Kissat.Proofs.Deduce

open Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Reduce
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Deduce
open LeanQbe.T.Examples.Kissat.Proofs.Common

/-! ## 1. Pure BitVec, Header, List & `AnalyzeRsnOk` Bridges -/

public theorem anaLitHdr_eq_stores (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    ((((h.set_ant_sz ant).set_res_sz res).set_min_clr_len mcl).set_tmp_cnt tc).set_tmp_len tl =
      anaLitHdr h mcl tc tl ant res := by
  cases h; rfl

public theorem anaLitHdr_cur_vars (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).cur_vars = h.cur_vars := by cases h; rfl

public theorem anaLitHdr_cur_level (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).cur_level = h.cur_level := by cases h; rfl

public theorem anaLitHdr_min_clr_len (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).min_clr_len = mcl := by cases h; rfl

public theorem anaLitHdr_set_min_clr_len (h : FullHdr) (mcl tc tl ant res mcl' : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).set_min_clr_len mcl' =
      anaLitHdr h mcl' tc tl ant res := by
  cases h; rfl

public theorem anaLitHdr_tmp_cnt (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).tmp_cnt = tc := by cases h; rfl

public theorem anaLitHdr_tmp_len (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).tmp_len = tl := by cases h; rfl

public theorem anaLitHdr_ant_sz (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).ant_sz = ant := by cases h; rfl

public theorem anaLitHdr_res_sz (h : FullHdr) (mcl tc tl ant res : BitVec 64) :
    (anaLitHdr h mcl tc tl ant res).res_sz = res := by cases h; rfl

public theorem bv32_or_bit31_ne0 (x : BitVec 32) :
    ((x ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
  intro h
  have h31 := congrArg (fun v : BitVec 32 => v.getLsbD 31) h
  simp at h31

public theorem bv32_or_and_clear {x : BitVec 32} (hx : x.toNat < 2 ^ 31) :
    ((x ||| 0x80000000#32) &&& 0x7FFFFFFF#32) = x := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or]
  by_cases h31 : k = 31
  · subst h31
    have hmsb : x.getLsbD 31 = false := by
      rw [BitVec.getLsbD_eq_getElem (by omega), BitVec.getElem_eq_testBit_toNat,
        Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.div_eq_of_lt hx]; rfl
    rw [hmsb]; rfl
  · have hk31 : k < 31 := by omega
    have h0 : (0x80000000#32 : BitVec 32).getLsbD k = false := by
      rw [show (0x80000000#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31) from rfl,
        BitVec.getLsbD_ofNat, Nat.testBit_two_pow]
      simp [Ne.symm h31]
    have h1 : (0x7FFFFFFF#32 : BitVec 32).getLsbD k = true := by
      rw [show (0x7FFFFFFF#32 : BitVec 32) = BitVec.ofNat 32 (2 ^ 31 - 1) from rfl,
        BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
      simp [hk, hk31]
    rw [h0, h1, Bool.or_false, Bool.and_true]

public theorem rsn_nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x ∈ xs, x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | a :: tl, ys, hnd, hsub => by
    rw [List.nodup_cons] at hnd
    have ha : a ∈ ys := hsub a (List.mem_cons_self ..)
    have hsub' : ∀ x ∈ tl, x ∈ ys.erase a := fun x hx =>
      (List.mem_erase_of_ne (fun h => hnd.1 (by rwa [← h]))).mpr
        (hsub x (List.mem_cons_of_mem _ hx))
    have ih := rsn_nodup_length_le_of_subset tl (ys.erase a) hnd.2 hsub'
    have hlen := List.length_erase_of_mem ha
    have hpos : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]; omega

public theorem rsn_take_set_eq_take {α : Type} {xs : List α} {n : Nat} (v : α)
    (hn : n < xs.length) : (xs.set n v).take (n + 1) = xs.take n ++ [v] := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_set, Nat.min_eq_left (Nat.le_of_lt hn),
      Nat.min_eq_left (Nat.succ_le_of_lt hn)]
  · intro i h1 _
    simp only [List.length_take, List.length_set, Nat.min_eq_left (Nat.succ_le_of_lt hn)] at h1
    rw [List.getElem_take]
    by_cases hin : i < n
    · rw [List.getElem_set_ne (by omega), List.getElem_append_left
        (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)]; omega), List.getElem_take]
    · have hie : i = n := by omega
      subst hie
      rw [List.getElem_set_self,
        List.getElem_append_right (by simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)])]
      simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hn)]

public theorem rsn_bv64_ite_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (1#64 : BitVec 64) else 0#64) = BitVec.ofNat 64 (if Q then 1 else 0) := by
  by_cases hp : P
  · have hq : Q := h.mp hp; simp [hp, hq]
  · have hnq : ¬Q := mt h.mpr hp; simp [hp, hnq]

public theorem rsn_filter_length_eq_zero_of_false {α : Type} {p : α → Bool} {xs : List α}
    (h : ∀ x ∈ xs, p x = false) : (xs.filter p).length = 0 := by
  have : xs.filter p = [] := List.filter_eq_nil_iff.mpr fun x hx => by simp [h x hx]
  simp [this]

private theorem rsn_filter_length_flip_one {α : Type} (p p' : α → Bool) (k : α) :
    ∀ (xs : List α), xs.Nodup → k ∈ xs → p k = false → p' k = true →
      (∀ x ∈ xs, x ≠ k → p' x = p x) → (xs.filter p').length = (xs.filter p).length + 1
  | [], _, hmem, _, _, _ => by simp at hmem
  | x :: xs, hnd, hmem, hpk, hp'k, hagree => by
    rw [List.nodup_cons] at hnd; rcases List.mem_cons.mp hmem with rfl | hmem'
    · have hfeq := List.filter_congr fun y hy =>
        hagree y (List.mem_cons_of_mem _ hy) (fun heq => hnd.1 (heq ▸ hy))
      simp [hpk, hp'k, hfeq]
    · have hx := hagree x List.mem_cons_self (fun heq => hnd.1 (heq ▸ hmem'))
      have ih := rsn_filter_length_flip_one p p' k xs hnd.2 hmem' hpk hp'k
        fun y hy => hagree y (List.mem_cons_of_mem _ hy)
      cases hp : p x <;> simp [hx, hp, ih] <;> omega

public theorem rsn_filter_step_of_lit {s_mrk mrk1 mrk2 : List (BitVec 8)} (P : Nat → Bool)
    {mv tc0 tc1 tc2 v : Nat}
    (hmp0 : ∀ w < mv, s_mrk[w]?.getD 0#8 ≠ 0#8 → mrk1[w]?.getD 0#8 = s_mrk[w]?.getD 0#8)
    (hmp1 : ∀ w < mv, mrk1[w]?.getD 0#8 ≠ 0#8 → mrk2[w]?.getD 0#8 = mrk1[w]?.getD 0#8)
    (hnew1 : ∀ w < mv, mrk1[w]?.getD 0#8 = 0#8 → mrk2[w]?.getD 0#8 ≠ 0#8 → v = w)
    (htc_ge : tc0 ≤ tc1) (hcnt1 : tc1 - tc0 = ((List.range mv).filter fun w =>
      decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk1[w]?.getD 0#8 ≠ 0#8) && P w).length)
    (htc2 : tc2 = tc1 + if v < mv ∧ mrk1[v]?.getD 0#8 = 0#8 ∧ mrk2[v]?.getD 0#8 ≠ 0#8 ∧
      P v = true then 1 else 0) : tc2 - tc0 = ((List.range mv).filter fun w =>
      decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk2[w]?.getD 0#8 ≠ 0#8) && P w).length := by
  have hne_iff : ∀ w < mv, w ≠ v → (mrk2[w]?.getD 0#8 ≠ 0#8 ↔ mrk1[w]?.getD 0#8 ≠ 0#8) :=
    fun w hw hne => ⟨fun h2 h1 => hne (hnew1 w hw h1 h2).symm, fun h1 => by rwa [hmp1 w hw h1]⟩
  split at htc2
  · rename_i hC; obtain ⟨hv, hm1, hm2, hcl⟩ := hC
    have hs0 : s_mrk[v]?.getD 0#8 = 0#8 :=
      Classical.byContradiction fun hnz => absurd hm1 (by rwa [hmp0 v hv hnz])
    have hflip := rsn_filter_length_flip_one
      (fun w => decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk1[w]?.getD 0#8 ≠ 0#8) && P w)
      (fun w => decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk2[w]?.getD 0#8 ≠ 0#8) && P w)
      v (List.range mv) List.nodup_range (List.mem_range.mpr hv) (by simp [hm1])
      (by simp [hs0, hm2, hcl]) (fun w hw hne => by simp [hne_iff w (List.mem_range.mp hw) hne])
    rw [hflip, ← hcnt1]; omega
  · rename_i hC; rw [Nat.add_zero] at htc2; subst htc2; rw [hcnt1]
    congr 1; apply List.filter_congr; intro w hw; have hwlt := List.mem_range.mp hw
    by_cases hwe : w = v
    · subst w; by_cases hm1 : mrk1[v]?.getD 0#8 = 0#8
      · by_cases hcl : P v = true
        · have hm2 : mrk2[v]?.getD 0#8 = 0#8 :=
            Classical.byContradiction fun hnz => hC ⟨hwlt, hm1, hnz, hcl⟩; simp [hm1, hm2]
        · simp [hcl]
      · rw [hmp1 v hwlt hm1]
    · simp [hne_iff w hwlt hwe]

public theorem rsn_res_step_of_lit {s_mrk mrk1 mrk2 : List (BitVec 8)} {mv v : Nat}
    {r0 r1 r2 : BitVec 64}
    (hmp0 : ∀ w < mv, s_mrk[w]?.getD 0#8 ≠ 0#8 → mrk1[w]?.getD 0#8 = s_mrk[w]?.getD 0#8)
    (hmp1 : ∀ w < mv, mrk1[w]?.getD 0#8 ≠ 0#8 → mrk2[w]?.getD 0#8 = mrk1[w]?.getD 0#8)
    (hnew1 : ∀ w < mv, mrk1[w]?.getD 0#8 = 0#8 → mrk2[w]?.getD 0#8 ≠ 0#8 → v = w)
    (hr1 : r1 = r0 + BitVec.ofNat 64 ((List.range mv).filter fun w =>
      decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk1[w]?.getD 0#8 ≠ 0#8)).length)
    (hr2 : r2 = r1 + if v < mv ∧ mrk1[v]?.getD 0#8 = 0#8 ∧ mrk2[v]?.getD 0#8 ≠ 0#8
      then 1#64 else 0#64) : r2 = r0 + BitVec.ofNat 64 ((List.range mv).filter fun w =>
      decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk2[w]?.getD 0#8 ≠ 0#8)).length := by
  let c1 := ((List.range mv).filter fun w =>
    decide (s_mrk[w]?.getD 0#8 = 0#8) && decide (mrk1[w]?.getD 0#8 ≠ 0#8)).length
  have hf := rsn_filter_step_of_lit (fun _ => true) (tc0 := 0) (tc1 := c1)
    (tc2 := c1 + if v < mv ∧ mrk1[v]?.getD 0#8 = 0#8 ∧ mrk2[v]?.getD 0#8 ≠ 0#8 ∧
      (true : Bool) = true then 1 else 0) hmp0 hmp1 hnew1 (Nat.zero_le _) (by simp [c1]) rfl
  simp only [Nat.sub_zero, Bool.and_true, and_true] at hf
  rw [hr2, hr1, BitVec.add_assoc]; congr 1; dsimp only [c1] at hf; rw [← hf]
  split <;> simp [BitVec.ofNat_add]

public theorem analyzeRsnOk_to_anaLitOk {h : FullHdr} {vs : ArrVals}
    (hok : AnalyzeRsnOk h vs) (hcl32 : h.cur_level.toNat < 2 ^ 32) : AnaLitOk h vs :=
  ⟨⟨hok.max_vars_lt, hok.cur_vars_le, hok.min_clr_len_le, hok.mark_len, hok.work_stk1_len⟩,
    hok.tmp_len_le, hcl32, hok.level_len, hok.tmp_lits_len⟩

public theorem analyzeRsnOk_of_anaLitOk {h : FullHdr} {vs : ArrVals}
    {mrk' : List (BitVec 8)} {tmp' ws1' mclr' arena' : List (BitVec 32)}
    {mcl' tc' tl' ant' res' : BitVec 64}
    (hok : AnalyzeRsnOk h vs)
    (hal : AnaLitOk (anaLitHdr h mcl' tc' tl' ant' res')
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' })
    (hmclr : mclr'.length = h.max_vars.toNat) (har : arena'.length = h.arena_cap.toNat) :
    AnalyzeRsnOk (anaLitHdr h mcl' tc' tl' ant' res')
      { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr', arena := arena',
                work_stk1 := ws1' } :=
  ⟨hok.max_vars_lt, hok.arena_cap_lt, hok.cur_vars_le, hok.arena_len_le, hok.trail_end_le,
    hal.tmp_len_le, hal.min_clr_len_le, har, hok.level_len, hok.frame_trail_len, hmclr,
    hal.mark_len, hal.tmp_lits_len, hal.work_stk1_len⟩

public theorem deduceCutCoreInvW_of_anaLitHdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {cut : Nat} {h : FullHdr} {vs : ArrVals}
    {mrk' : List (BitVec 8)} {tmp' ws1' mclr' : List (BitVec 32)}
    {mcl' tc' tl' ant' res' : BitVec 64}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) :
    DeduceCutCoreInvW F0 F_cur cut (anaLitHdr h mcl' tc' tl' ant' res')
      { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr', work_stk1 := ws1' } := by
  have hw0 := deduceCutCoreInvW_with_hdr hw rfl rfl rfl rfl rfl rfl rfl
    (h' := anaLitHdr h mcl' tc' tl' ant' res')
  exact ⟨{ hw0.toDeduceOtfsCoreInvW with
      arena := { hw0.arena with len_ok := hw0.arena.len_ok }
      watches := hw0.watches },
    hw0.cut_le, hw0.reason_inv_cut, hw0.reason_lit_mem_cut⟩

public theorem rsn_mem_rsnLits_bin {ar : List (BitVec 32)} {rsn : BitVec 32} {l : Nat}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hbin : (rsn &&& pwBinFlag) ≠ 0#32) :
    l ∈ rsnLits ar rsn ↔ l = (rsn &&& pwLitMask).toNat := by simp [rsnLits, hne, hbin]

public theorem rsn_mem_rsnLits_large {ar : List (BitVec 32)} {rsn : BitVec 32} {l : Nat}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32) :
    l ∈ rsnLits ar rsn ↔ l ∈ arenaClauseLits ar rsn.toNat := by simp [rsnLits, hne, hlarge]

public theorem mem_arenaClauseLits_iff {ar : List (BitVec 32)} {cref l : Nat}
    (hbd : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    l ∈ arenaClauseLits ar cref ↔
      ∃ k < arenaClauseSize ar cref, (ar[cref + 3 + k]?.getD 0#32).toNat = l := by
  unfold arenaClauseLits
  rw [List.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    obtain ⟨k, hk, hkw⟩ := List.mem_iff_getElem.mp hw
    have hk_sz : k < arenaClauseSize ar cref := by
      rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)] at hk; exact hk
    have hkar : cref + 3 + k < ar.length := by omega
    rw [List.getElem_take, List.getElem_drop] at hkw
    refine ⟨k, hk_sz, ?_⟩
    rw [List.getElem?_eq_getElem hkar, Option.getD_some, hkw]
  · rintro ⟨k, hk, rfl⟩
    have hkar : cref + 3 + k < ar.length := by omega
    refine ⟨ar[cref + 3 + k]'hkar, ?_, ?_⟩
    · refine List.mem_iff_getElem.mpr ⟨k, ?_, ?_⟩
      · rw [List.length_take, List.length_drop, Nat.min_eq_left (by omega)]; exact hk
      · rw [List.getElem_take, List.getElem_drop]
    · rw [List.getElem?_eq_getElem hkar, Option.getD_some]

/-! ## 2. Literal-Loop Step Invariant & Postcondition Bridges -/

public abbrev RsnStepPre (h : FullHdr) (vs : ArrVals) (rsn_lits : List Nat) (skip_var : BitVec 32)
    (mrk' : List (BitVec 8)) (tmp' : List (BitVec 32)) (tc' tl' : Nat)
    (res' : BitVec 64) : Prop :=
  (∀ w < h.cur_vars.toNat, vs.mark[w]?.getD 0#8 ≠ 0#8 → mrk'[w]?.getD 0#8 = vs.mark[w]?.getD 0#8) ∧
  (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) ∧
  (∀ w < h.cur_vars.toNat, vs.mark[w]?.getD 0#8 = 0#8 → mrk'[w]?.getD 0#8 ≠ 0#8 →
    ∃ l ∈ rsn_lits, l / 2 = w ∧ w ≠ skip_var.toNat ∧
      0 < (vs.level[w]?.getD 0#32).toNat ∧ (vs.level[w]?.getD 0#32).toNat ≤ h.cur_level.toNat) ∧
  (∀ j, h.tmp_len.toNat ≤ j → j < tl' → let l := (tmp'[j]?.getD 0#32).toNat
    l ∈ rsn_lits ∧ l < 2 * h.cur_vars.toNat ∧ l / 2 ≠ skip_var.toNat ∧
    vs.mark[l / 2]?.getD 0#8 = 0#8 ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
    (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧ mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
  (∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl' →
    (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2) ∧
  (tc' - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
    decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
    decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length) ∧
  (res' = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
    decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length)

public theorem rsn_comb_step {h : FullHdr} {vs : ArrVals} {l_bv skip_var : BitVec 32}
    {rsn_lits : List Nat} {mrk' mrk2 : List (BitVec 8)} {tmp' tmp2 : List (BitVec 32)}
    {tc' tl' tc2 tl2 : Nat} {res' res2 : BitVec 64}
    (htl_ge : h.tmp_len.toNat ≤ tl') (htl2_ge : tl' ≤ tl2) (htl2_inc : tl2 ≤ tl' + 1)
    (htc_ge : h.tmp_cnt.toNat ≤ tc') (hl_mem : l_bv.toNat ∈ rsn_lits)
    (hpre : RsnStepPre h vs rsn_lits skip_var mrk' tmp' tc' tl' res')
    (hmp2 : ∀ w < h.cur_vars.toNat, mrk'[w]?.getD 0#8 ≠ 0#8 → mrk2[w]?.getD 0#8 = mrk'[w]?.getD 0#8)
    (htp2 : ∀ k < tl', tmp2[k]? = tmp'[k]?)
    (hnm2 : ∀ w < h.cur_vars.toNat, mrk'[w]?.getD 0#8 = 0#8 → mrk2[w]?.getD 0#8 ≠ 0#8 →
      l_bv.toNat / 2 = w ∧ w ≠ skip_var.toNat ∧ 0 < (vs.level[w]?.getD 0#32).toNat ∧
      (vs.level[w]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hnt2 : ∀ j, tl' ≤ j → j < tl2 → (tmp2[j]?.getD 0#32).toNat = l_bv.toNat ∧
      l_bv.toNat / 2 < h.cur_vars.toNat ∧ l_bv.toNat / 2 ≠ skip_var.toNat ∧
      mrk'[l_bv.toNat / 2]?.getD 0#8 = 0#8 ∧ 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat ∧
      (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      mrk2[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8)
    (hres2 : res2 = res' + if l_bv.toNat / 2 < h.cur_vars.toNat ∧
      mrk'[l_bv.toNat / 2]?.getD 0#8 = 0#8 ∧ mrk2[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8
      then 1#64 else 0#64)
    (htc2_eq : tc2 = tc' + if l_bv.toNat / 2 < h.cur_vars.toNat ∧
      mrk'[l_bv.toNat / 2]?.getD 0#8 = 0#8 ∧ mrk2[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8 ∧
      (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat then 1 else 0) :
    RsnStepPre h vs rsn_lits skip_var mrk2 tmp2 tc2 tl2 res2 := by
  obtain ⟨hmp, htp, hnm, hnt, hnd, hcnt, hres_l⟩ := hpre
  refine ⟨fun w hw hnz => by have h1 := hmp w hw hnz; rw [hmp2 w hw (by rwa [h1]), h1],
    fun k hk => by rw [htp2 k (by omega), htp k hk], fun w hw hs0 hmnz => ?_, fun j hj1 hj2 => ?_,
    fun j1 j2 hj1 hj12 hj2 => ?_, ?_, ?_⟩
  · by_cases hm1 : mrk'[w]?.getD 0#8 = 0#8
    · obtain ⟨rfl, hne', hpos, hle⟩ := hnm2 w hw hm1 hmnz
      exact ⟨l_bv.toNat, hl_mem, rfl, hne', hpos, hle⟩
    · exact hnm w hw hs0 hm1
  · by_cases hjold : j < tl'
    · rw [htp2 j hjold]; obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hnt j hj1 hjold
      exact ⟨h1, h2, h3, h4, h5, h6, by rw [hmp2 _ (by omega) h7]; exact h7⟩
    · obtain ⟨heq, hlt, hne', hm1_0, hpos, hcl, _⟩ := hnt2 j (by omega) hj2
      have hs0 : vs.mark[l_bv.toNat / 2]?.getD 0#8 = 0#8 :=
        Classical.byContradiction fun hnz => by rw [hmp _ hlt hnz] at hm1_0; exact hnz hm1_0
      exact ⟨by rwa [heq], by omega, by omega, by rwa [heq], by rwa [heq], by rwa [heq],
        by rwa [heq]⟩
  · by_cases hj2_old : j2 < tl'
    · rw [htp2 j1 (by omega), htp2 j2 hj2_old]; exact hnd j1 j2 hj1 hj12 hj2_old
    · have hj1_old : j1 < tl' := by omega
      rw [htp2 j1 hj1_old]; have h1 := (hnt j1 hj1 hj1_old).2.2.2.2.2.2
      obtain ⟨heq, _, _, hm1_0, _⟩ := hnt2 j2 (by omega) hj2
      rw [heq]; intro heq_v; rw [← heq_v] at hm1_0; exact absurd hm1_0 h1
  · exact rsn_filter_step_of_lit
      (fun w => decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat))
      (mv := h.cur_vars.toNat) (tc0 := h.tmp_cnt.toNat) (tc1 := tc') (v := l_bv.toNat / 2)
      hmp hmp2 (fun w hw h0 hnz => (hnm2 w hw h0 hnz).1) htc_ge hcnt
      (by simpa only [decide_eq_true_eq] using htc2_eq)
  · exact rsn_res_step_of_lit (mv := h.cur_vars.toNat) (v := l_bv.toNat / 2) hmp hmp2
      (fun w hw h0 hnz => (hnm2 w hw h0 hnz).1) hres_l hres2

public theorem rsn_ant_take_succ {ar : List (BitVec 32)} {rsn : BitVec 32} {i sz : Nat}
    {l_bv : BitVec 32} {ant0 ant' ant2 : BitVec 64} {antPred : Nat → Bool}
    (hant2_eq : ant2 = ant' + (if antPred l_bv.toNat then 1#64 else 0#64))
    (hant_l : ant' =
      ant0 + BitVec.ofNat 64 (((arenaClauseLits ar rsn.toNat).take i).countP antPred))
    (hfl_len : (arenaClauseLits ar rsn.toNat).length = sz)
    (hilt : i < sz) (hl_src : l_bv = ar[rsn.toNat + 3 + i]'(by
      unfold arenaClauseLits at hfl_len
      rw [List.length_map, List.length_take, List.length_drop] at hfl_len; omega)) :
    ant2 = ant0 +
      BitVec.ofNat 64 (((arenaClauseLits ar rsn.toNat).take (i + 1)).countP antPred) := by
  rw [hant2_eq, hant_l, BitVec.add_assoc]; congr 1
  have hfl_take : (arenaClauseLits ar rsn.toNat).take (i + 1) =
      (arenaClauseLits ar rsn.toNat).take i ++ [l_bv.toNat] := by
    have := List.take_succ_eq_append_getElem (l := arenaClauseLits ar rsn.toNat) (i := i)
      (by rw [hfl_len]; exact hilt)
    rw [this]; congr 2; rw [hl_src]
    unfold arenaClauseLits
    rw [List.getElem_map, List.getElem_take, List.getElem_drop]
  rw [hfl_take, List.countP_append, List.countP_cons, List.countP_nil, Nat.zero_add,
    BitVec.ofNat_add]
  congr 1; split <;> rfl

public theorem rsn_done_ext {h : FullHdr} {vs : ArrVals} {rsn skip_var l_bv : BitVec 32}
    {mrk' mrk2 : List (BitVec 8)} {tmp' tmp2 : List (BitVec 32)} {i tl' tl2n : Nat}
    (htl_tl2 : tl' ≤ tl2n) (hvlt : l_bv.toNat / 2 < h.cur_vars.toNat)
    (hl_src : l_bv = vs.arena[rsn.toNat + 3 + i]?.getD 0#32)
    (hmp2 : ∀ w < h.cur_vars.toNat, mrk'[w]?.getD 0#8 ≠ 0#8 → mrk2[w]?.getD 0#8 = mrk'[w]?.getD 0#8)
    (htp2 : ∀ k < tl', tmp2[k]? = tmp'[k]?)
    (hdone : ∀ k < i, let l := (vs.arena[rsn.toNat + 3 + k]?.getD 0#32).toNat
      l / 2 < h.cur_vars.toNat ∧ (l / 2 ≠ skip_var.toNat →
        (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs.mark[l / 2]?.getD 0#8 = 0#8 →
          (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
          (0 < (vs.level[l / 2]?.getD 0#32).toNat →
            (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
            ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl' ∧ (tmp'[j]?.getD 0#32).toNat / 2 = l / 2))))
    (hl2_post : l_bv.toNat / 2 ≠ skip_var.toNat →
      (0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat → mrk2[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8) ∧
      (vs.mark[l_bv.toNat / 2]?.getD 0#8 = 0#8 →
        (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
        (0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat →
          (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
          ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl2n ∧ (tmp2[j]?.getD 0#32).toNat / 2 = l_bv.toNat / 2))) :
    ∀ k < i + 1, let l := (vs.arena[rsn.toNat + 3 + k]?.getD 0#32).toNat
      l / 2 < h.cur_vars.toNat ∧ (l / 2 ≠ skip_var.toNat →
        (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk2[l / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs.mark[l / 2]?.getD 0#8 = 0#8 →
          (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
          (0 < (vs.level[l / 2]?.getD 0#32).toNat →
            (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
            ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl2n ∧ (tmp2[j]?.getD 0#32).toNat / 2 = l / 2))) := by
  intro k hk
  by_cases hki : k < i
  · obtain ⟨hkv, hkrest⟩ := hdone k hki
    refine ⟨hkv, fun hne' => ?_⟩
    obtain ⟨hk_mk, hk_0⟩ := hkrest hne'
    refine ⟨fun hpos => by have h1 := hk_mk hpos; rw [hmp2 _ hkv h1]; exact h1, fun h0 => ?_⟩
    obtain ⟨hle, hlt_ex⟩ := hk_0 h0
    refine ⟨hle, fun hpos hlt => ?_⟩
    obtain ⟨j, hj1, hj2, hjeq⟩ := hlt_ex hpos hlt
    exact ⟨j, hj1, Nat.lt_of_lt_of_le hj2 htl_tl2, by rw [htp2 j hj2]; exact hjeq⟩
  · have hkeq : k = i := by omega
    subst hkeq; rw [← hl_src]; exact ⟨hvlt, hl2_post⟩

/-! ## 3. Postcondition & Binary-Branch Packaging -/

public abbrev RsnPostQ (F0 : CNF Nat) (F_cur : List (List Nat)) (cut : Nat) (hp : BitVec 64)
    (h : FullHdr) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop)
    (rsn skip_var : BitVec 32) (Q : Post [.bool]) : Prop :=
  ∀ (ok : Bool) (mrk' : List (BitVec 8)) (tmp' mclr' arena' ws1' : List (BitVec 32))
    (tc' tl' mcl' ant' res' : BitVec 64) (ext' : List (BitVec 64)) (m' : Mem 64),
    let h' := anaLitHdr h mcl' tc' tl' ant' res'
    let vs' := { vs with mark := mrk', tmp_lits := tmp', min_clr := mclr',
                          arena := arena', work_stk1 := ws1' }
    M6Geom hp ext' → M6ExtW2aRel ext ext' →
    AnalyzeRsnOk h' vs' → DeduceCutCoreInvW F0 F_cur cut h' vs' → AnaMarksCov h' mrk' ws1' →
    h.tmp_len.toNat ≤ tl'.toNat → tl'.toNat ≤ h.cur_vars.toNat → h.tmp_cnt.toNat ≤ tc'.toNat →
    arenaClauseRefs h' arena' = arenaClauseRefs h vs.arena →
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize arena' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb arena' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits arena' r = arenaClauseLits vs.arena r) →
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8) →
    (∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?) →
    (∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      ∃ l ∈ rsnLits vs.arena rsn,
        l / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧ 0 < (vs.level[v]?.getD 0#32).toNat ∧
        (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat) →
    (∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
      let l := (tmp'[j]?.getD 0#32).toNat
      l ∈ rsnLits vs.arena rsn ∧ l < 2 * h.cur_vars.toNat ∧
      l / 2 ≠ skip_var.toNat ∧ vs.mark[l / 2]?.getD 0#8 = 0#8 ∧
      0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
      (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧ mrk'[l / 2]?.getD 0#8 ≠ 0#8) →
    (∀ j1 j2, h.tmp_len.toNat ≤ j1 → j1 < j2 → j2 < tl'.toNat →
      (tmp'[j1]?.getD 0#32).toNat / 2 ≠ (tmp'[j2]?.getD 0#32).toNat / 2) →
    (tc'.toNat - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length) →
    (res' = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) &&
        decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length) → (ok = true → rsn ≠ 0xFFFFFFFF#32 ∧
      ant' = h.ant_sz + BitVec.ofNat 64 ((rsnLits vs.arena rsn).countP fun l =>
        decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
          (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) ∧
      ∀ l ∈ rsnLits vs.arena rsn, l / 2 < h.cur_vars.toNat ∧
        (l / 2 ≠ skip_var.toNat →
          (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrk'[l / 2]?.getD 0#8 ≠ 0#8) ∧
          (vs.mark[l / 2]?.getD 0#8 = 0#8 →
            (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
            (0 < (vs.level[l / 2]?.getD 0#32).toNat →
              (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
              ∃ j, h.tmp_len.toNat ≤ j ∧ j < tl'.toNat ∧
                (tmp'[j]?.getD 0#32).toNat / 2 = l / 2)))) →
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' analyzeRsnArrs vs' ⋆ R) m' →
    Q (ok, ()) m'

public theorem rsn_ret_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext ext1 : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {rsn skip_var : BitVec 32} {ok : Bool} {i : Nat}
    {arena1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)}
    {mclF tcF tlF : Nat} {antF resF : BitVec 64} {mF : Mem 64}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32)
    (hok_ars : AnalyzeRsnOk h vs) (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (hm6_1 : M6Geom hp ext1) (hwb1 : M6ExtW2aRel ext ext1)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h { vs with arena := arena1, min_clr := mclr1 })
    (har1_len : arena1.length = h.arena_cap.toNat) (hmclr1_len : mclr1.length = h.max_vars.toNat)
    (hrefs1 : arenaClauseRefs h arena1 = arenaClauseRefs h vs.arena)
    (hcl1 : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize arena1 r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb arena1 r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits arena1 r = arenaClauseLits vs.arena r)
    (hmF_len : mrkF.length = h.max_vars.toNat) (htF_len : tmpF.length = h.max_vars.toNat)
    (hwsF_len : ws1F.length = 2 * h.max_vars.toNat) (hmcl_le : mclF ≤ h.max_vars.toNat)
    (htl_ge : h.tmp_len.toNat ≤ tlF) (htl_le : tlF ≤ h.cur_vars.toNat)
    (htc_ge : h.tmp_cnt.toNat ≤ tcF) (htc_lt64 : tcF < 2 ^ 64)
    (hmcl_lt64 : mclF < 2 ^ 64) (htl_lt64 : tlF < 2 ^ 64)
    (hcovF : AnaMarksCov (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
        (BitVec.ofNat 64 tlF) antF resF) mrkF ws1F)
    (hpre : RsnStepPre h vs (arenaClauseLits vs.arena rsn.toNat) skip_var mrkF tmpF tcF tlF resF)
    (hok : ok = true →
      i = arenaClauseSize vs.arena rsn.toNat ∧
      rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length ∧
      antF = h.ant_sz + BitVec.ofNat 64 (((arenaClauseLits vs.arena rsn.toNat).take i).countP
        fun l => decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
          (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)) ∧
      ∀ k < i, let l := (vs.arena[rsn.toNat + 3 + k]?.getD 0#32).toNat
        l / 2 < h.cur_vars.toNat ∧ (l / 2 ≠ skip_var.toNat →
          (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrkF[l / 2]?.getD 0#8 ≠ 0#8) ∧
          (vs.mark[l / 2]?.getD 0#8 = 0#8 →
            (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
            (0 < (vs.level[l / 2]?.getD 0#32).toNat →
              (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
              ∃ j, h.tmp_len.toNat ≤ j ∧ j < tlF ∧ (tmpF[j]?.getD 0#32).toNat / 2 = l / 2))))
    (hmF : (Eq ((anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
        (BitVec.ofNat 64 tlF) antF resF).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
          (BitVec.ofNat 64 tlF) antF resF) analyzeRsnArrs
          { vs with mark := mrkF, tmp_lits := tmpF, min_clr := mclr1,
                    arena := arena1, work_stk1 := ws1F } ⋆ R) mF)
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    Q (ok, ()) mF := by
  obtain ⟨hmp, htp, hnm, hnt, hnd, hcnt, hres_l⟩ := hpre
  have hmcl_eq : (BitVec.ofNat 64 mclF).toNat = mclF := bv64_ofNat_toNat hmcl_lt64
  have htc_eq : (BitVec.ofNat 64 tcF).toNat = tcF := bv64_ofNat_toNat htc_lt64
  have htl_eq : (BitVec.ofNat 64 tlF).toNat = tlF := bv64_ofNat_toNat htl_lt64
  let h' := anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
    (BitVec.ofNat 64 tlF) antF resF
  let vs' := { vs with mark := mrkF, tmp_lits := tmpF, min_clr := mclr1,
                        arena := arena1, work_stk1 := ws1F }
  have hok' : AnalyzeRsnOk h' vs' :=
    ⟨hok_ars.max_vars_lt, hok_ars.arena_cap_lt, hok_ars.cur_vars_le, hok_ars.arena_len_le,
      hok_ars.trail_end_le,
      by rw [anaLitHdr_tmp_len, anaLitHdr_cur_vars, htl_eq]; exact htl_le,
      by rw [anaLitHdr_min_clr_len, anaLitHdr_max_vars, hmcl_eq]; exact hmcl_le,
      har1_len, hok_ars.level_len, hok_ars.frame_trail_len, hmclr1_len,
      hmF_len, htF_len, hwsF_len⟩
  have hw' : DeduceCutCoreInvW F0 F_cur cut h' vs' := by
    have hw0 := deduceCutCoreInvW_with_hdr hw1 rfl rfl rfl rfl rfl rfl rfl (h' := h')
    exact ⟨{ hw0.toDeduceOtfsCoreInvW with
        arena := { hw0.arena with len_ok := hw0.arena.len_ok }
        watches := hw0.watches },
      hw0.cut_le, hw0.reason_inv_cut, hw0.reason_lit_mem_cut⟩
  have hrefs' : arenaClauseRefs h' arena1 = arenaClauseRefs h vs.arena := by
    rw [show arenaClauseRefs h' arena1 = arenaClauseRefs h arena1 from rfl, hrefs1]
  refine hQ ok mrkF tmpF mclr1 arena1 ws1F (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
    (BitVec.ofNat 64 mclF) antF resF ext1 mF hm6_1 hwb1 hok' hw' hcovF
    (by rw [htl_eq]; exact htl_ge) (by rw [htl_eq]; exact htl_le)
    (by rw [htc_eq]; exact htc_ge) hrefs' hcl1
    (fun v hv hnz => by
      obtain ⟨j, hj, heq⟩ := hcov0.2.2.2 v hv hnz
      have hvlt := (hcov0.2.2.1 j hj).1; rw [heq] at hvlt
      exact hmp v hvlt hnz)
    htp
    (fun v hv hs0 hnz => by
      obtain ⟨j, hj, heq⟩ := hcovF.2.2.2 v hv hnz
      have hvlt := (hcovF.2.2.1 j hj).1; rw [anaLitHdr_cur_vars] at hvlt; rw [heq] at hvlt
      obtain ⟨l, hl, hdiv, hne', hpos, hle⟩ := hnm v hvlt hs0 hnz
      exact ⟨l, (rsn_mem_rsnLits_large hne hlarge).mpr hl, hdiv, hvlt, hne', hpos, hle⟩)
    (fun j hj1 hj2 => by
      rw [htl_eq] at hj2
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hnt j hj1 hj2
      exact ⟨(rsn_mem_rsnLits_large hne hlarge).mpr h1, h2, h3, h4, h5, h6, h7⟩)
    (fun j1 j2 hj1 hj12 hj2 => hnd j1 j2 hj1 hj12 (htl_eq ▸ hj2))
    (by rw [htc_eq]; exact hcnt) hres_l ?_ hmF
  intro hok_t; obtain ⟨rfl, hbd_l, hant_eq, hdone⟩ := hok hok_t
  have htake : (arenaClauseLits vs.arena rsn.toNat).take (arenaClauseSize vs.arena rsn.toNat) =
      rsnLits vs.arena rsn := by
    have hlen_l : (arenaClauseLits vs.arena rsn.toNat).length =
        arenaClauseSize vs.arena rsn.toNat := arenaClauseLits_length hbd_l
    rw [List.take_of_length_le (Nat.le_of_eq hlen_l)]
    simp [rsnLits, hne, hlarge]
  refine ⟨hne, by rw [← htake]; exact hant_eq, fun l hl => ?_⟩
  rw [rsn_mem_rsnLits_large hne hlarge] at hl
  obtain ⟨k, hk, hlk⟩ := (mem_arenaClauseLits_iff hbd_l).mp hl
  subst hlk
  have hres := hdone k hk
  simp only [htl_eq]
  exact hres

public theorem rsn_bin_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {rsn skip_var : BitVec 32}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hbin : (rsn &&& pwBinFlag) ≠ 0#32)
    (hm6 : M6Geom hp ext) (hok_ars : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (ok : Bool) (mrk' : List (BitVec 8)) (tmp' ws1' : List (BitVec 32))
    (tc' tl' mcl' ant' res' : BitVec 64) (m' : Mem 64)
    (hal' : AnaLitOk (anaLitHdr h mcl' tc' tl' ant' res')
      { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' })
    (hcov' : AnaMarksCov (anaLitHdr h mcl' tc' tl' ant' res') mrk' ws1')
    (htl_ge : h.tmp_len.toNat ≤ tl'.toNat) (htl_le1 : tl'.toNat ≤ h.tmp_len.toNat + 1)
    (htl_cv' : tl'.toNat ≤ h.cur_vars.toNat) (htc_ge : h.tmp_cnt.toNat ≤ tc'.toNat)
    (hant' : ant' = h.ant_sz +
      (if (rsn &&& pwLitMask).toNat / 2 < h.cur_vars.toNat ∧
          0 < (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat ∧
          (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
       then 1#64 else 0#64))
    (hres' : res' = h.res_sz +
      (if (rsn &&& pwLitMask).toNat / 2 < h.cur_vars.toNat ∧
          vs.mark[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 ≠ 0#8
       then 1#64 else 0#64))
    (htc_eq : tc' = h.tmp_cnt +
      (if (rsn &&& pwLitMask).toNat / 2 < h.cur_vars.toNat ∧
          vs.mark[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 = 0#8 ∧
          mrk'[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
          (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
       then 1#64 else 0#64))
    (hmpres : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 ≠ 0#8 →
      mrk'[v]?.getD 0#8 = vs.mark[v]?.getD 0#8)
    (htpres : ∀ k < h.tmp_len.toNat, tmp'[k]? = vs.tmp_lits[k]?)
    (hnewm : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 → mrk'[v]?.getD 0#8 ≠ 0#8 →
      (rsn &&& pwLitMask).toNat / 2 = v ∧ v < h.cur_vars.toNat ∧ v ≠ skip_var.toNat ∧
      0 < (vs.level[v]?.getD 0#32).toNat ∧ (vs.level[v]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hnewt : ∀ j, h.tmp_len.toNat ≤ j → j < tl'.toNat →
      (tmp'[j]?.getD 0#32).toNat = (rsn &&& pwLitMask).toNat ∧
      (rsn &&& pwLitMask).toNat / 2 < h.cur_vars.toNat ∧
      (rsn &&& pwLitMask).toNat / 2 ≠ skip_var.toNat ∧
      vs.mark[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 = 0#8 ∧
      0 < (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat ∧
      (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat ∧
      mrk'[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 ≠ 0#8)
    (hok : ok = true → (rsn &&& pwLitMask).toNat / 2 < h.cur_vars.toNat ∧
      ((rsn &&& pwLitMask).toNat / 2 ≠ skip_var.toNat →
        (0 < (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat →
          mrk'[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 ≠ 0#8) ∧
        (vs.mark[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 = 0#8 →
          (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
          (0 < (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat →
            (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat →
            tc' = h.tmp_cnt + 1#64) ∧
          (0 < (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat →
            (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat →
            tl' = h.tmp_len + 1#64 ∧ tmp'[h.tmp_len.toNat]? = some (rsn &&& pwLitMask)))))
    (hm' : (Eq ((anaLitHdr h mcl' tc' tl' ant' res').At hp) ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet (anaLitHdr h mcl' tc' tl' ant' res') analyzeRsnArrs
        { vs with mark := mrk', tmp_lits := tmp', work_stk1 := ws1' } ⋆ R) m')
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    Q (ok, ()) m' := by
  have hcv_le := hok_ars.cur_vars_le
  have htc_f : tc'.toNat - h.tmp_cnt.toNat = ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length := by
    refine rsn_filter_step_of_lit
      (fun w => decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat))
      (mv := h.cur_vars.toNat) (tc0 := h.tmp_cnt.toNat) (tc1 := h.tmp_cnt.toNat)
      (tc2 := tc'.toNat) (v := (rsn &&& pwLitMask).toNat / 2)
      (fun _ _ _ => rfl) (fun w hw => hmpres w (Nat.lt_of_lt_of_le hw hcv_le))
      (fun w hw h0 hnz => (hnewm w (Nat.lt_of_lt_of_le hw hcv_le) h0 hnz).1)
      (Nat.le_refl _) (by
        rw [Nat.sub_self, rsn_filter_length_eq_zero_of_false]
        intro w _; by_cases hw0 : vs.mark[w]?.getD 0#8 = 0#8 <;> simp [hw0]) ?_
    rw [htc_eq, BitVec.toNat_add]
    have htc_sum : h.tmp_cnt.toNat +
        (if (rsn &&& pwLitMask).toNat / 2 < h.cur_vars.toNat ∧
            vs.mark[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 = 0#8 ∧
            mrk'[(rsn &&& pwLitMask).toNat / 2]?.getD 0#8 ≠ 0#8 ∧
            (vs.level[(rsn &&& pwLitMask).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat
         then 1#64 else 0#64).toNat < 2 ^ 64 := by
      split
      · change h.tmp_cnt.toNat + 1 < 2 ^ 64; omega
      · change h.tmp_cnt.toNat + 0 < 2 ^ 64; omega
    rw [Nat.mod_eq_of_lt htc_sum]
    simp only [decide_eq_true_eq]
    split <;> rfl
  have hres_f : res' = h.res_sz + BitVec.ofNat 64 ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (mrk'[w]?.getD 0#8 ≠ 0#8)).length :=
    rsn_res_step_of_lit (mv := h.cur_vars.toNat) (v := (rsn &&& pwLitMask).toNat / 2)
      (r0 := h.res_sz) (r1 := h.res_sz) (fun _ _ _ => rfl)
      (fun w hw => hmpres w (Nat.lt_of_lt_of_le hw hcv_le))
      (fun w hw h0 hnz => (hnewm w (Nat.lt_of_lt_of_le hw hcv_le) h0 hnz).1)
      (by rw [rsn_filter_length_eq_zero_of_false (fun _ _ => by simp)]; simp) hres'
  refine hQ ok mrk' tmp' vs.min_clr vs.arena ws1' tc' tl' mcl' ant' res' ext m' hm6
    (M6ExtW2aRel.refl ext) (analyzeRsnOk_of_anaLitOk hok_ars hal' hok_ars.min_clr_len_arr
      hok_ars.arena_len_arr) (deduceCutCoreInvW_of_anaLitHdr hw) hcov' htl_ge htl_cv' htc_ge
    rfl (fun _ _ => ⟨rfl, rfl, rfl⟩) hmpres htpres (fun v hv h0 hnz => ?_) (fun j hj1 hj2 => ?_)
    (fun j1 j2 hj1 hj12 hj2 => by omega) htc_f hres_f ?_ hm'
  · obtain ⟨i, hi, heqv⟩ := hcov'.2.2.2 v hv hnz
    have hvlt := (hcov'.2.2.1 i hi).1; rw [anaLitHdr_cur_vars] at hvlt; rw [heqv] at hvlt
    obtain ⟨rfl, _, hne', hpos, hle⟩ := hnewm v hv h0 hnz
    exact ⟨(rsn &&& pwLitMask).toNat, (rsn_mem_rsnLits_bin hne hbin).mpr rfl, rfl,
      hvlt, hne', hpos, hle⟩
  · obtain ⟨heq, _, _, h0, hpos, hcl, hmk⟩ := hnewt j hj1 hj2
    exact ⟨(rsn_mem_rsnLits_bin hne hbin).mpr heq, by omega, by omega,
      by rwa [heq], by rwa [heq], by rwa [heq], by rwa [heq]⟩
  · intro hok'; obtain ⟨hvlt, hrest⟩ := hok hok'; refine ⟨hne, ?_, fun l hl => ?_⟩
    · rw [hant', rsnLits, ite_eq_right (fun h => hne h), ite_eq_left hbin, List.countP_cons,
        List.countP_nil, Nat.zero_add]
      exact congrArg (h.ant_sz + ·) (rsn_bv64_ite_iff (by simp only [decide_eq_true_eq]))
    · simp only [rsnLits, ite_eq_right (fun h => hne h), ite_eq_left hbin,
        List.mem_singleton] at hl; subst hl
      refine ⟨hvlt, fun hne' => ?_⟩
      obtain ⟨hm1, h0r⟩ := hrest hne'; refine ⟨hm1, fun h0 => ?_⟩
      obtain ⟨hle, _, hlow⟩ := h0r h0
      exact ⟨hle, fun hpos hlt => by
        obtain ⟨htl1, htget⟩ := hlow hpos hlt
        have htl1' : tl'.toNat = h.tmp_len.toNat + 1 := by
          rw [htl1]; exact bv64_add1_toNat (by
            have := hok_ars.tmp_len_le; have := hok_ars.cur_vars_le; have := hok_ars.max_vars_lt
            unfold dimacsBound at *; omega)
        exact ⟨h.tmp_len.toNat, Nat.le_refl _, by omega, by rw [htget]; rfl⟩⟩

/-! ## 4. Early False Return & Red-Clause Glue/Usage Helpers -/

public theorem rsn_ret_false {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {rsn skip_var : BitVec 32} {m : Mem 64}
    (hm6 : M6Geom hp ext) (hok_ars : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hcov : AnaMarksCov h vs.mark vs.work_stk1)
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h analyzeRsnArrs vs ⋆ R) m)
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    Q (false, ()) m := by
  have heq_h : anaLitHdr h h.min_clr_len h.tmp_cnt h.tmp_len h.ant_sz h.res_sz = h := by
    cases h; rfl
  let vs1 : ArrVals :=
    { vs with mark := vs.mark, tmp_lits := vs.tmp_lits, min_clr := vs.min_clr,
              arena := vs.arena, work_stk1 := vs.work_stk1 }
  have hvs_eq : vs1 = vs := by cases vs; rfl
  have hz1 : ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (vs.mark[w]?.getD 0#8 ≠ 0#8) &&
      decide ((vs.level[w]?.getD 0#32).toNat = h.cur_level.toNat)).length = 0 := by
    rw [rsn_filter_length_eq_zero_of_false]; intro w _
    by_cases hw0 : vs.mark[w]?.getD 0#8 = 0#8 <;> simp [hw0]
  have hz2 : ((List.range h.cur_vars.toNat).filter fun w =>
      decide (vs.mark[w]?.getD 0#8 = 0#8) && decide (vs.mark[w]?.getD 0#8 ≠ 0#8)).length = 0 := by
    rw [rsn_filter_length_eq_zero_of_false]; intro w _
    by_cases hw0 : vs.mark[w]?.getD 0#8 = 0#8 <;> simp [hw0]
  refine hQ false vs.mark vs.tmp_lits vs.min_clr vs.arena vs.work_stk1 h.tmp_cnt h.tmp_len
    h.min_clr_len h.ant_sz h.res_sz ext m hm6 (M6ExtW2aRel.refl ext) ?_ ?_ ?_ (Nat.le_refl _)
    hok_ars.tmp_len_le (Nat.le_refl _) ?_ (fun _ _ => ⟨rfl, rfl, rfl⟩)
    (fun _ _ _ => rfl) (fun _ _ => rfl) (fun _ _ h0 hnz => absurd h0 hnz)
    (fun _ hj1 hj2 => by omega) (fun _ _ hj1 hj12 hj2 => by omega) ?_ ?_ (fun hf => by cases hf)
    ?_
  · change AnalyzeRsnOk _ vs1; rwa [heq_h, hvs_eq]
  · change DeduceCutCoreInvW _ _ _ _ vs1; rwa [heq_h, hvs_eq]
  · rwa [heq_h]
  · rw [heq_h]
  · rw [hz1, Nat.sub_self]
  · rw [hz2]; simp
  · change (Eq _ ⋆ _ ⋆ ArrSet _ analyzeRsnArrs vs1 ⋆ R) m; rwa [heq_h, hvs_eq]

public theorem bv32_or_highbit_ne (x : BitVec 32) :
    ((x ||| pwBinFlag) &&& pwBinFlag) ≠ 0#32 := by
  intro h0; have := congrArg (·[31]) h0
  revert this; simp [pwBinFlag, show (0x80000000#32)[31] = true from by decide]

public theorem bv32_clear_highbit_or_highbit {x : BitVec 32} (hx : (x &&& pwBinFlag) = 0#32) :
    (x ||| pwBinFlag) &&& pwLitMask = x := by
  have hb31 : (0x80000000#32 : BitVec 32)[31] = true := by decide
  have hb31' : (0x7FFFFFFF#32 : BitVec 32)[31] = false := by decide
  ext i hi
  by_cases h31 : i = 31
  · subst h31
    have hlt := (bv32_lt_highbit_iff x).mpr hx
    have hx31 : x[31] = false := by rw [BitVec.getElem_eq_testBit_toNat, Nat.testBit_lt_two_pow hlt]
    simp [pwBinFlag, pwLitMask, hb31, hb31', hx31]
  · have hm1 : (0x80000000#32 : BitVec 32)[i] = false := by
      rw [BitVec.getElem_eq_testBit_toNat, show (0x80000000#32).toNat = 2 ^ 31 from rfl,
        Nat.testBit_two_pow]
      exact decide_eq_false (Ne.symm h31)
    have hm2 : (0x7FFFFFFF#32 : BitVec 32)[i] = true := by
      rw [BitVec.getElem_eq_testBit_toNat, show (0x7FFFFFFF#32).toNat = 2 ^ 31 - 1 from rfl,
        Nat.testBit_two_pow_sub_one]; exact decide_eq_true (by omega)
    simp [pwBinFlag, pwLitMask, hm1, hm2]

public abbrev RsnGlueLoopInv (h : FullHdr) (vs : ArrVals) (glue ng : BitVec 64)
    (ftrl1 mclr1 : List (BitVec 32)) : Prop :=
  ftrl1.length = h.max_vars.toNat + 1 ∧ mclr1.length = h.max_vars.toNat ∧
  ng.toNat ≤ h.max_vars.toNat ∧ ng.toNat ≤ glue.toNat ∧
  (∀ j < ng.toNat, (mclr1[j]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
    (h.cur_level.toNat = h.max_vars.toNat → 1 ≤ (mclr1[j]?.getD 0#32).toNat) ∧
    (vs.frame_trail[(mclr1[j]?.getD 0#32).toNat]?.getD 0#32 &&& pwBinFlag) = 0#32) ∧
  (∀ j1 j2, j1 < j2 → j2 < ng.toNat →
    (mclr1[j1]?.getD 0#32).toNat ≠ (mclr1[j2]?.getD 0#32).toNat) ∧
  (∀ l ≤ h.cur_level.toNat, (∃ j < ng.toNat, (mclr1[j]?.getD 0#32).toNat = l) →
    ftrl1[l]? = some (vs.frame_trail[l]?.getD 0#32 ||| pwBinFlag)) ∧
  (∀ l ≤ h.cur_level.toNat, (¬ ∃ j < ng.toNat, (mclr1[j]?.getD 0#32).toNat = l) →
    ftrl1[l]? = vs.frame_trail[l]?) ∧ (∀ l, h.cur_level.toNat < l → ftrl1[l]? = vs.frame_trail[l]?)

public theorem rsn_glue_init (h : FullHdr) (vs : ArrVals) (glue : BitVec 64)
    (hftrl : vs.frame_trail.length = h.max_vars.toNat + 1)
    (hmclr : vs.min_clr.length = h.max_vars.toNat) :
    RsnGlueLoopInv h vs glue 0#64 vs.frame_trail vs.min_clr := by
  have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
  refine ⟨hftrl, hmclr, Nat.zero_le _, Nat.zero_le _, fun _ hj => by simp only [h0] at hj; omega,
    fun _ _ _ hj2 => by simp only [h0] at hj2; omega,
    fun _ _ ⟨_, hj, _⟩ => by simp only [h0] at hj; omega, fun _ _ _ => rfl, fun _ _ => rfl⟩

public theorem rsn_glue_step {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {glue ng : BitVec 64} {kl : BitVec 32}
    {ftrl1 mclr1 : List (BitVec 32)}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hinv : RsnGlueLoopInv h vs glue ng ftrl1 mclr1)
    (hng_lt : ng.toNat < glue.toNat)
    (hkl_full : h.cur_level.toNat = h.max_vars.toNat → 1 ≤ kl.toNat)
    (hkl_le : kl.toNat ≤ h.cur_level.toNat)
    (hftrl_clr : (ftrl1[kl.toNat]?.getD 0#32 &&& pwBinFlag) = 0#32) :
    ng.toNat + 1 ≤ h.max_vars.toNat ∧ ng.toNat + 1 < 2 ^ 64 ∧
    kl.toNat < h.max_vars.toNat + 1 ∧ ng.toNat < h.max_vars.toNat ∧
    RsnGlueLoopInv h vs glue (ng + 1#64)
      (ftrl1.set kl.toNat (ftrl1[kl.toNat]?.getD 0#32 ||| pwBinFlag))
      (mclr1.set ng.toNat kl) := by
  rcases hinv with ⟨hfl, hml, hng_cl, hng_gl, hbd, hnodup, hset, hpres, hhi⟩
  have hcl_le_mv : h.cur_level.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hw.cur_level_le (Nat.le_trans hok.trail_end_le hok.cur_vars_le)
  have hmv_lt := hok.max_vars_lt
  have hmiss : ¬ ∃ j < ng.toNat, (mclr1[j]?.getD 0#32).toNat = kl.toNat := by
    rintro ⟨j, hj, hjeq⟩
    have hfl_s := hset kl.toNat hkl_le ⟨j, hj, hjeq⟩
    rw [hfl_s, Option.getD_some] at hftrl_clr
    exact bv32_or_highbit_ne _ hftrl_clr
  have hng_strict : ng.toNat < h.max_vars.toNat := by
    by_cases hfull : h.cur_level.toNat = h.max_vars.toNat
    · have hkl_pos := hkl_full hfull
      have hlt := inj_lt_of_missing (fun j => (mclr1[j]?.getD 0#32).toNat - 1)
        (fun j1 j2 hj1 hj2 heq => by
          by_cases h12 : j1 = j2
          · exact h12
          · have h1 := (hbd j1 hj1).2.1 hfull; have h2 := (hbd j2 hj2).2.1 hfull
            rcases Nat.lt_or_gt_of_ne h12 with hlt | hgt
            · exact absurd (by omega) (hnodup j1 j2 hlt hj2)
            · exact absurd (by omega) (hnodup j2 j1 hgt hj1))
        (fun j hj => by have := (hbd j hj).1; have := (hbd j hj).2.1 hfull; omega)
        (show kl.toNat - 1 < h.cur_level.toNat by omega)
        (fun j hj heq => by have := (hbd j hj).2.1 hfull; exact hmiss ⟨j, hj, by omega⟩)
      omega
    · have hlt := inj_lt_of_missing (fun j => (mclr1[j]?.getD 0#32).toNat)
        (fun j1 j2 hj1 hj2 heq => by
          by_cases h12 : j1 = j2
          · exact h12
          · rcases Nat.lt_or_gt_of_ne h12 with hlt | hgt
            · exact absurd heq (hnodup j1 j2 hlt hj2)
            · exact absurd heq.symm (hnodup j2 j1 hgt hj1))
        (fun j hj => by have := (hbd j hj).1; omega)
        (show kl.toNat < h.cur_level.toNat + 1 by omega)
        (fun j hj heq => hmiss ⟨j, hj, heq⟩)
      omega
  have h64 : ng.toNat + 1 < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have hng1 : (ng + 1#64).toNat = ng.toNat + 1 := bv64_add1_toNat h64
  have hkl_mv : kl.toNat < h.max_vars.toNat + 1 := by omega
  have hng_mv : ng.toNat < h.max_vars.toNat := by omega
  have hf_k_orig : ftrl1[kl.toNat]?.getD 0#32 = vs.frame_trail[kl.toNat]?.getD 0#32 := by
    rw [hpres kl.toNat hkl_le hmiss]
  refine ⟨by omega, h64, hkl_mv, hng_mv,
    by rw [List.length_set]; exact hfl, by rw [List.length_set]; exact hml,
    by omega, by omega, fun j hj => ?_, fun j1 j2 hj12 hj2 => ?_,
    fun l hl hex => ?_, fun l hl hnex => ?_, fun l hl => ?_⟩
  · by_cases hj_n : j = ng.toNat
    · subst hj_n; rw [List.getElem?_set_self (by omega), Option.getD_some]
      refine ⟨hkl_le, hkl_full, ?_⟩
      rwa [← hf_k_orig]
    · rw [List.getElem?_set_ne (Ne.symm hj_n)]; exact hbd j (by omega)
  · by_cases hj2_n : j2 = ng.toNat
    · subst hj2_n; rw [List.getElem?_set_self (by omega), Option.getD_some,
        List.getElem?_set_ne (by omega)]
      intro heq; exact hmiss ⟨j1, by omega, heq⟩
    · rw [List.getElem?_set_ne (Ne.symm hj2_n), List.getElem?_set_ne (by omega)]
      exact hnodup j1 j2 hj12 (by omega)
  · by_cases hl_k : l = kl.toNat
    · subst hl_k; rw [List.getElem?_set_self (by omega), hf_k_orig]
    · rw [List.getElem?_set_ne (Ne.symm hl_k)]
      rcases hex with ⟨j, hj, hjeq⟩
      have hjn : j ≠ ng.toNat := fun hne => by
        subst hne; rw [List.getElem?_set_self (by omega), Option.getD_some] at hjeq
        exact hl_k hjeq.symm
      rw [List.getElem?_set_ne (Ne.symm hjn)] at hjeq
      exact hset l hl ⟨j, by omega, hjeq⟩
  · have hl_nk : l ≠ kl.toNat := fun hlk => hnex ⟨ng.toNat, by omega, by
      rw [List.getElem?_set_self (by omega), Option.getD_some, hlk]⟩
    rw [List.getElem?_set_ne (Ne.symm hl_nk)]
    refine hpres l hl fun ⟨j, hj, hjeq⟩ => hnex ⟨j, by omega, ?_⟩
    rwa [List.getElem?_set_ne (by omega)]
  · rw [List.getElem?_set_ne (by omega)]; exact hhi l hl

public abbrev RsnUnmarkInv (h : FullHdr) (vs : ArrVals) (ng : Nat) (mclr1 : List (BitVec 32))
    (ui : BitVec 64) (ftrl2 : List (BitVec 32)) : Prop :=
  ftrl2.length = h.max_vars.toNat + 1 ∧ ui.toNat ≤ ng ∧
  (∀ l ≤ h.cur_level.toNat,
    (∃ j, ui.toNat ≤ j ∧ j < ng ∧ (mclr1[j]?.getD 0#32).toNat = l) →
    ftrl2[l]? = some (vs.frame_trail[l]?.getD 0#32 ||| pwBinFlag)) ∧ (∀ l ≤ h.cur_level.toNat,
    (¬ ∃ j, ui.toNat ≤ j ∧ j < ng ∧ (mclr1[j]?.getD 0#32).toNat = l) →
    ftrl2[l]? = vs.frame_trail[l]?) ∧ (∀ l, h.cur_level.toNat < l → ftrl2[l]? = vs.frame_trail[l]?)

public theorem rsn_unmark_init {h : FullHdr} {vs : ArrVals} {glue ng : BitVec 64}
    {ftrl1 mclr1 : List (BitVec 32)} (hinv : RsnGlueLoopInv h vs glue ng ftrl1 mclr1) :
    RsnUnmarkInv h vs ng.toNat mclr1 0#64 ftrl1 :=
  ⟨hinv.1, Nat.zero_le _,
    fun l hl ⟨j, _, hj, heq⟩ => hinv.2.2.2.2.2.2.1 l hl ⟨j, hj, heq⟩,
    fun l hl hnex => hinv.2.2.2.2.2.2.2.1 l hl fun ⟨j, hj, heq⟩ => hnex ⟨j, Nat.zero_le _, hj, heq⟩,
    hinv.2.2.2.2.2.2.2.2⟩

public theorem rsn_unmark_step {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {glue ng : BitVec 64}
    {ftrl1 mclr1 ftrl2 : List (BitVec 32)} {ui : BitVec 64}
    (hok : AnalyzeRsnOk h vs) (hw : DeduceCutCoreInvW F0 F_cur cut h vs)
    (hglue : RsnGlueLoopInv h vs glue ng ftrl1 mclr1)
    (hunm : RsnUnmarkInv h vs ng.toNat mclr1 ui ftrl2) (hui_lt : ui.toNat < ng.toNat) :
    let ml := mclr1[ui.toNat]?.getD 0#32
    ui.toNat < h.max_vars.toNat ∧ ml.toNat < h.max_vars.toNat + 1 ∧
    ui.toNat + 1 < 2 ^ 64 ∧
    RsnUnmarkInv h vs ng.toNat mclr1 (ui + 1#64)
      (ftrl2.set ml.toNat (ftrl2[ml.toNat]?.getD 0#32 &&& pwLitMask)) := by
  intro ml
  have hcl_le_mv : h.cur_level.toNat ≤ h.max_vars.toNat :=
    Nat.le_trans hw.cur_level_le (Nat.le_trans hok.trail_end_le hok.cur_vars_le)
  have hmv_lt := hok.max_vars_lt
  have hml_bd := hglue.2.2.2.2.1 ui.toNat hui_lt
  have hml_le : ml.toNat ≤ h.cur_level.toNat := hml_bd.1
  have horig_lo : (vs.frame_trail[ml.toNat]?.getD 0#32 &&& pwBinFlag) = 0#32 := hml_bd.2.2
  have hng_mv : ng.toNat ≤ h.max_vars.toNat := hglue.2.2.1
  have hui64 : ui.toNat + 1 < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have hui1 : (ui + 1#64).toNat = ui.toNat + 1 := bv64_add1_toNat hui64
  have hft2_ml : ftrl2[ml.toNat]? = some (vs.frame_trail[ml.toNat]?.getD 0#32 ||| pwBinFlag) :=
    hunm.2.2.1 ml.toNat hml_le ⟨ui.toNat, Nat.le_refl _, hui_lt, rfl⟩
  have hml_ft : ml.toNat < vs.frame_trail.length := by rw [hok.frame_trail_len]; omega
  have hclr : ftrl2[ml.toNat]?.getD 0#32 &&& pwLitMask = vs.frame_trail[ml.toNat]?.getD 0#32 := by
    rw [hft2_ml, Option.getD_some]; exact bv32_clear_highbit_or_highbit horig_lo
  refine ⟨by omega, by omega, hui64, by rw [List.length_set]; exact hunm.1, by omega,
    fun l hl hex => ?_, fun l hl hnex => ?_, fun l hl => ?_⟩
  · obtain ⟨j, hj1, hj2, hjeq⟩ := hex
    have hne_l : l ≠ ml.toNat := fun heq => by
      subst heq; exact absurd hjeq.symm (hglue.2.2.2.2.2.1 ui.toNat j (by omega) hj2)
    rw [List.getElem?_set_ne (Ne.symm hne_l)]
    exact hunm.2.2.1 l hl ⟨j, by omega, hj2, hjeq⟩
  · by_cases hl_m : l = ml.toNat
    · subst hl_m
      rw [List.getElem?_set_self (by omega), hclr,
        List.getElem?_eq_getElem hml_ft, Option.getD_some]
    · rw [List.getElem?_set_ne (Ne.symm hl_m)]
      refine hunm.2.2.2.1 l hl fun ⟨j, hj1, hj2, hjeq⟩ => hnex ⟨j, ?_, hj2, hjeq⟩
      by_cases hju : j = ui.toNat
      · subst hju; exact absurd hjeq (Ne.symm hl_m)
      · omega
  · rw [List.getElem?_set_ne (by omega)]; exact hunm.2.2.2.2 l hl

public theorem rsn_unmark_done {h : FullHdr} {vs : ArrVals} {ng : BitVec 64}
    {ftrl2 : List (BitVec 32)} {mclr1 : List (BitVec 32)}
    (hunm : RsnUnmarkInv h vs ng.toNat mclr1 ng ftrl2)
    (hftrl : vs.frame_trail.length = h.max_vars.toNat + 1) :
    ftrl2 = vs.frame_trail := by
  apply List.ext_getElem (by rw [hunm.1, hftrl])
  intro l hl1 hl2
  have hopt : ftrl2[l]? = vs.frame_trail[l]? := by
    by_cases hcl : l ≤ h.cur_level.toNat
    · exact hunm.2.2.2.1 l hcl (fun ⟨j, hj1, hj2, _⟩ => by omega)
    · exact hunm.2.2.2.2 l (Nat.lt_of_not_ge hcl)
  have h1 := List.getElem?_eq_getElem hl1
  have h2 := List.getElem?_eq_getElem hl2
  rw [h1, h2] at hopt; exact Option.some.inj hopt

public theorem rsn_arena_upd_glue {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {rsn : BitVec 32} {ng : BitVec 64}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hal : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) (hng : ng.toNat < 2 ^ 19) :
    let hdr := arenaHdr vs.arena rsn.toNat
    let hdr' := (hdr &&& ~~~phGlueMask) ||| ng.setWidth 32
    let ar' := vs.arena.set rsn.toNat hdr'
    ar'.length = h.arena_cap.toNat ∧ DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar' } ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r) := by
  intro hdr hdr' ar'
  have hng32 : (ng.setWidth 32).toNat < 2 ^ 19 := by
    rw [bv64_setWidth32_toNat (by omega)]; exact hng
  have hbits := bv32_setGlue_bits hdr (ng.setWidth 32) hng32
  have hupd := arenaHdr_upd_preserves_cutCore hw (by rw [hal]; exact hal_le)
    rfl rfl rfl rfl rfl rfl rfl href hbits.2 (Or.inl hbits.1)
  exact ⟨by rw [List.length_set, hal], hupd.1, hupd.2.1, fun r hr =>
    let ⟨hs, hl, _, hg⟩ := hupd.2.2 r hr
    ⟨hs, hg hbits.1, hl⟩⟩

public theorem rsn_cutCore_min_clr {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {mclr : List (BitVec 32)}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) :
    DeduceCutCoreInvW F0 F_cur cut h { vs with min_clr := mclr } :=
  ⟨{ hw.toDeduceOtfsCoreInvW with
      arena := { hw.arena with len_ok := hw.arena.len_ok }
      watches := hw.watches },
    hw.cut_le, hw.reason_inv_cut, hw.reason_lit_mem_cut⟩

public theorem rsn_arena_upd_usage {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {h : FullHdr} {vs : ArrVals} {rsn : BitVec 32}
    (hw : DeduceCutCoreInvW F0 F_cur cut h vs) (hal : vs.arena.length = h.arena_cap.toNat)
    (hal_le : h.arena_len.toNat ≤ h.arena_cap.toNat)
    (href : rsn.toNat ∈ arenaClauseRefs h vs.arena) :
    let hdr := arenaHdr vs.arena rsn.toNat
    let hdr' := (hdr &&& 0x07FFFFFF#32) ||| (31#32 <<< 27)
    let ar' := vs.arena.set rsn.toNat hdr'
    ar'.length = h.arena_cap.toNat ∧ DeduceCutCoreInvW F0 F_cur cut h { vs with arena := ar' } ∧
    arenaClauseRefs h ar' = arenaClauseRefs h vs.arena ∧
    (∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize ar' r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits ar' r = arenaClauseLits vs.arena r) := by
  intro hdr hdr' ar'
  have hbits := bv32_setUsage_bits hdr 31#32
  have hupd := arenaHdr_upd_preserves_cutCore hw (by rw [hal]; exact hal_le)
    rfl rfl rfl rfl rfl rfl rfl href hbits.2 (Or.inl hbits.1)
  exact ⟨by rw [List.length_set, hal], hupd.1, hupd.2.1, fun r hr =>
    let ⟨hs, hl, _, hg⟩ := hupd.2.2 r hr
    ⟨hs, hg hbits.1, hl⟩⟩

/-! ## 5. Main Literal-Loop Invariant & Step Lemmas -/

public abbrev rsnAntPred (h : FullHdr) (vs : ArrVals) (l : Nat) : Bool :=
  decide (l / 2 < h.cur_vars.toNat ∧ 0 < (vs.level[l / 2]?.getD 0#32).toNat ∧
    (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)

public theorem rsn_arena_lit_eq {ar1 ar0 : List (BitVec 32)} {cref sz : Nat}
    (hlits : arenaClauseLits ar1 cref = arenaClauseLits ar0 cref)
    (hs1 : arenaClauseSize ar1 cref = sz) (hs0 : arenaClauseSize ar0 cref = sz)
    (hb1 : cref + 3 + sz ≤ ar1.length) (hb0 : cref + 3 + sz ≤ ar0.length) :
    ∀ k < sz, ar1[cref + 3 + k]? = ar0[cref + 3 + k]? := by
  intro k hk
  have hb1' : cref + 3 + arenaClauseSize ar1 cref ≤ ar1.length := by rw [hs1]; exact hb1
  have hb0' : cref + 3 + arenaClauseSize ar0 cref ≤ ar0.length := by rw [hs0]; exact hb0
  have h1 := arenaClauseLits_getElem hb1' (j := k) (by rw [hs1]; exact hk)
  have h0 := arenaClauseLits_getElem hb0' (j := k) (by rw [hs0]; exact hk)
  have heq : (arenaClauseLits ar1 cref)[k]'(by rw [arenaClauseLits_length hb1', hs1]; exact hk) =
      (arenaClauseLits ar0 cref)[k]'(by rw [arenaClauseLits_length hb0', hs0]; exact hk) := by
    simp only [hlits]
  rw [h1, h0] at heq
  have hk1 : cref + 3 + k < ar1.length := by omega
  have hk0 : cref + 3 + k < ar0.length := by omega
  rw [List.getElem?_eq_getElem hk1, List.getElem?_eq_getElem hk0]
  exact congrArg some (BitVec.eq_of_toNat_eq heq)

public theorem anaMarksCov_anaLitHdr_frame {h : FullHdr}
    {mcl tc1 tl1 ant1 res1 tc2 tl2 ant2 res2 : BitVec 64}
    {mrk : List (BitVec 8)} {ws1 : List (BitVec 32)}
    (hcov : AnaMarksCov (anaLitHdr h mcl tc1 tl1 ant1 res1) mrk ws1) :
    AnaMarksCov (anaLitHdr h mcl tc2 tl2 ant2 res2) mrk ws1 :=
  hcov

public structure RsnLitLoopInv (h : FullHdr) (vs : ArrVals) (rsn skip_var : BitVec 32)
    (sz i : Nat) (mrkF : List (BitVec 8)) (tmpF ws1F : List (BitVec 32))
    (mclF tcF tlF : Nat) (antF resF : BitVec 64) : Prop where
  i_le : i ≤ sz
  mrk_len : mrkF.length = h.max_vars.toNat
  tmp_len : tmpF.length = h.max_vars.toNat
  ws1_len : ws1F.length = 2 * h.max_vars.toNat
  mcl_ge : h.min_clr_len.toNat ≤ mclF
  mcl_le : mclF ≤ h.max_vars.toNat
  tl_ge : h.tmp_len.toNat ≤ tlF
  tl_le : tlF ≤ h.cur_vars.toNat
  tc_ge : h.tmp_cnt.toNat ≤ tcF
  mcl_lt64 : mclF < 2 ^ 64
  tc_lt64 : tcF < 2 ^ 64
  tl_lt64 : tlF < 2 ^ 64
  cov : AnaMarksCov (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 tlF) antF resF) mrkF ws1F
  pre : RsnStepPre h vs (arenaClauseLits vs.arena rsn.toNat) skip_var mrkF tmpF tcF tlF resF
  marked_low : ∀ w < h.cur_vars.toNat, vs.mark[w]?.getD 0#8 = 0#8 → mrkF[w]?.getD 0#8 ≠ 0#8 →
    (vs.level[w]?.getD 0#32).toNat < h.cur_level.toNat →
    ∃ j, h.tmp_len.toNat ≤ j ∧ j < tlF ∧ (tmpF[j]?.getD 0#32).toNat / 2 = w
  ant_eq : antF = h.ant_sz + BitVec.ofNat 64 (((arenaClauseLits vs.arena rsn.toNat).take i).countP
    (rsnAntPred h vs))
  done : ∀ k < i, let l := (vs.arena[rsn.toNat + 3 + k]?.getD 0#32).toNat
    l / 2 < h.cur_vars.toNat ∧ (l / 2 ≠ skip_var.toNat →
      (0 < (vs.level[l / 2]?.getD 0#32).toNat → mrkF[l / 2]?.getD 0#8 ≠ 0#8) ∧
      (vs.mark[l / 2]?.getD 0#8 = 0#8 →
        (vs.level[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat ∧
        (0 < (vs.level[l / 2]?.getD 0#32).toNat →
          (vs.level[l / 2]?.getD 0#32).toNat < h.cur_level.toNat →
          ∃ j, h.tmp_len.toNat ≤ j ∧ j < tlF ∧ (tmpF[j]?.getD 0#32).toNat / 2 = l / 2)))

public theorem rsn_lit_loop_init {h : FullHdr} {vs : ArrVals} {rsn skip_var : BitVec 32}
    {sz : Nat} (hok : AnalyzeRsnOk h vs) (hcov : AnaMarksCov h vs.mark vs.work_stk1) :
    RsnLitLoopInv h vs rsn skip_var sz 0 vs.mark vs.tmp_lits vs.work_stk1
      h.min_clr_len.toNat h.tmp_cnt.toNat h.tmp_len.toNat h.ant_sz h.res_sz := by
  have heq_h : anaLitHdr h (BitVec.ofNat 64 h.min_clr_len.toNat)
      (BitVec.ofNat 64 h.tmp_cnt.toNat) (BitVec.ofNat 64 h.tmp_len.toNat)
      h.ant_sz h.res_sz = h := by simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]; cases h; rfl
  refine ⟨Nat.zero_le _, hok.mark_len, hok.tmp_lits_len, hok.work_stk1_len, Nat.le_refl _,
    hok.min_clr_len_le, Nat.le_refl _, hok.tmp_len_le, Nat.le_refl _, h.min_clr_len.isLt,
    h.tmp_cnt.isLt, h.tmp_len.isLt, ?_, ?_, fun _ _ h0 hnz _ => absurd h0 hnz,
    by simp, fun _ hk => by omega⟩
  · rwa [heq_h]
  · refine ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ h0 hnz => absurd h0 hnz,
      fun _ h1 h2 => by omega, fun _ _ h1 h12 h2 => by omega, ?_, ?_⟩
    · rw [Nat.sub_self, rsn_filter_length_eq_zero_of_false]; intro w _
      by_cases hw0 : vs.mark[w]?.getD 0#8 = 0#8 <;> simp [hw0]
    · rw [rsn_filter_length_eq_zero_of_false (fun w _ => by
        by_cases hw0 : vs.mark[w]?.getD 0#8 = 0#8 <;> simp [hw0])]; simp

public theorem rsn_lit_loop_step_zero {h : FullHdr} {vs : ArrVals} {rsn skip_var l_bv : BitVec 32}
    {sz i : Nat} {mrkF : List (BitVec 8)} {tmpF ws1F : List (BitVec 32)}
    {mclF tcF tlF : Nat} {antF resF : BitVec 64}
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi : i < sz) (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = sz)
    (har_len : rsn.toNat + 3 + sz ≤ vs.arena.length)
    (hvlt : l_bv.toNat / 2 < h.cur_vars.toNat)
    (hvl0 : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat = 0) :
    RsnLitLoopInv h vs rsn skip_var sz (i + 1) mrkF tmpF ws1F mclF tcF tlF antF resF := by
  have hl_elem : l_bv = vs.arena[rsn.toNat + 3 + i]'(by omega) := by
    have hge := List.getElem?_eq_getElem (by omega : rsn.toNat + 3 + i < vs.arena.length)
    rw [hge] at hl_src; exact (Option.some.inj hl_src).symm
  have hpred0 : rsnAntPred h vs l_bv.toNat = false := by simp [rsnAntPred, hvl0]
  have hant' : antF = h.ant_sz + BitVec.ofNat 64
      (((arenaClauseLits vs.arena rsn.toNat).take (i + 1)).countP (rsnAntPred h vs)) := by
    refine rsn_ant_take_succ (ant' := antF) (ant2 := antF) ?_ hinv.ant_eq hfl_len hi hl_elem
    rw [hpred0]; simp
  have hdone' := rsn_done_ext (Nat.le_refl tlF) hvlt (by rw [hl_src]; rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl) hinv.done
    (fun _ => ⟨fun hpos => absurd hvl0 (Nat.ne_of_gt hpos),
      fun _ => ⟨by rw [hvl0]; exact Nat.zero_le _, fun hpos => absurd hvl0 (Nat.ne_of_gt hpos)⟩⟩)
  exact ⟨hi, hinv.mrk_len, hinv.tmp_len, hinv.ws1_len, hinv.mcl_ge, hinv.mcl_le, hinv.tl_ge,
    hinv.tl_le, hinv.tc_ge, hinv.mcl_lt64, hinv.tc_lt64, hinv.tl_lt64, hinv.cov, hinv.pre,
    hinv.marked_low, hant', hdone'⟩

public theorem rsn_lit_loop_step_skip_or_marked {h : FullHdr} {vs : ArrVals}
    {rsn skip_var l_bv : BitVec 32} {sz i : Nat} {mrkF : List (BitVec 8)}
    {tmpF ws1F : List (BitVec 32)} {mclF tcF tlF : Nat} {antF resF : BitVec 64}
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi : i < sz) (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = sz)
    (har_len : rsn.toNat + 3 + sz ≤ vs.arena.length)
    (hvlt : l_bv.toNat / 2 < h.cur_vars.toNat)
    (hvl_pos : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat)
    (hvl_le : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat)
    (hskip : l_bv.toNat / 2 = skip_var.toNat ∨ mrkF[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8) :
    RsnLitLoopInv h vs rsn skip_var sz (i + 1) mrkF tmpF ws1F mclF tcF tlF
      (antF + 1#64) resF := by
  have hl_elem : l_bv = vs.arena[rsn.toNat + 3 + i]'(by omega) := by
    have hge := List.getElem?_eq_getElem (by omega : rsn.toNat + 3 + i < vs.arena.length)
    rw [hge] at hl_src; exact (Option.some.inj hl_src).symm
  have hpred1 : rsnAntPred h vs l_bv.toNat = true := by simp [rsnAntPred, hvlt, hvl_pos, hvl_le]
  have hant' := rsn_ant_take_succ (ant' := antF) (ant2 := antF + 1#64)
    (by rw [hpred1]; rfl) hinv.ant_eq hfl_len hi hl_elem
  have hdone' := rsn_done_ext (Nat.le_refl tlF) hvlt (by rw [hl_src]; rfl)
    (fun _ _ _ => rfl) (fun _ _ => rfl) hinv.done fun hne => by
      have hmk : mrkF[l_bv.toNat / 2]?.getD 0#8 ≠ 0#8 := hskip.resolve_left hne
      exact ⟨fun _ => hmk, fun h0 => ⟨hvl_le, fun _ hlt =>
        hinv.marked_low (l_bv.toNat / 2) hvlt h0 hmk hlt⟩⟩
  exact ⟨hi, hinv.mrk_len, hinv.tmp_len, hinv.ws1_len, hinv.mcl_ge, hinv.mcl_le, hinv.tl_ge,
    hinv.tl_le, hinv.tc_ge, hinv.mcl_lt64, hinv.tc_lt64, hinv.tl_lt64,
    anaMarksCov_anaLitHdr_frame hinv.cov, hinv.pre, hinv.marked_low, hant', hdone'⟩

public theorem rsn_lit_loop_step_cur_lvl {h : FullHdr} {vs : ArrVals}
    {rsn skip_var l_bv : BitVec 32} {sz i : Nat} {mrkF : List (BitVec 8)}
    {tmpF ws1F : List (BitVec 32)} {mclF tcF tlF : Nat} {antF resF : BitVec 64}
    (hok : AnalyzeRsnOk h vs)
    (htc_fit : h.tmp_cnt.toNat + h.cur_vars.toNat + 1 < 2 ^ 64)
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi : i < sz) (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hsz_eq : arenaClauseSize vs.arena rsn.toNat = sz)
    (har_len : rsn.toNat + 3 + sz ≤ vs.arena.length)
    (hvlt : l_bv.toNat / 2 < h.cur_vars.toNat) (hne : l_bv.toNat / 2 ≠ skip_var.toNat)
    (hm0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8)
    (hvl_eq : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat)
    (hvl_pos : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat) :
    let v := l_bv.toNat / 2
    mclF < h.cur_vars.toNat ∧ mclF < ws1F.length ∧ v < mrkF.length ∧
    tcF + 1 < 2 ^ 64 ∧ mclF + 1 < 2 ^ 64 ∧
    RsnLitLoopInv h vs rsn skip_var sz (i + 1) (mrkF.set v 1#8) tmpF
      (ws1F.set mclF (BitVec.ofNat 32 v)) (mclF + 1) (tcF + 1) tlF
      (antF + 1#64) (resF + 1#64) := by
  intro v
  let hc := anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
    antF resF
  have hpush := anaMarksCov_push (h := hc) hok.max_vars_lt hok.cur_vars_le hinv.mrk_len
    hinv.ws1_len hinv.cov hvlt hm0 (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hmcl_lt : mclF < h.cur_vars.toNat := by
    have hlt := hpush.1
    rw [anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64, anaLitHdr_cur_vars] at hlt
    exact hlt
  have hmv_lt := hok.max_vars_lt
  have hcv_le := hok.cur_vars_le
  have hmcl_ge := hinv.mcl_ge; have htl_ge := hinv.tl_ge; have htc_ge := hinv.tc_ge
  have htl_lt64 := hinv.tl_lt64; have hmrk_len := hinv.mrk_len; have hws1_len := hinv.ws1_len
  have hmcl64 : mclF + 1 < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have htc_bd : tcF - h.tmp_cnt.toNat ≤ h.cur_vars.toNat := by
    rw [hinv.pre.2.2.2.2.2.1]
    exact Nat.le_trans (List.length_filter_le _ _) (by simp)
  have htc64 : tcF + 1 < 2 ^ 64 := by omega
  have hcov_s : AnaMarksCov (anaLitHdr h (BitVec.ofNat 64 (mclF + 1)) (BitVec.ofNat 64 (tcF + 1))
      (BitVec.ofNat 64 tlF) (antF + 1#64) (resF + 1#64)) (mrkF.set v 1#8)
      (ws1F.set mclF (BitVec.ofNat 32 v)) := by
    have h2 := hpush.2
    rw [anaLitHdr_set_min_clr_len, anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64,
      ← BitVec.ofNat_add] at h2
    exact anaMarksCov_anaLitHdr_frame h2
  have hv_mrk : v < mrkF.length := by rw [hmrk_len]; omega
  have hmk_v : (mrkF.set v 1#8)[v]?.getD 0#8 ≠ 0#8 := by
    rw [List.getElem?_set_self hv_mrk, Option.getD_some]; decide
  have hl_elem : l_bv = vs.arena[rsn.toNat + 3 + i]'(by omega) := by
    have hge := List.getElem?_eq_getElem (by omega : rsn.toNat + 3 + i < vs.arena.length)
    rw [hge] at hl_src; exact (Option.some.inj hl_src).symm
  have hbd_ar : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length := by
    rwa [hsz_eq]
  have hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = sz := by
    rw [arenaClauseLits_length hbd_ar, hsz_eq]
  have hl_mem : l_bv.toNat ∈ arenaClauseLits vs.arena rsn.toNat :=
    (mem_arenaClauseLits_iff hbd_ar).mpr ⟨i, by rwa [hsz_eq], by rw [hl_src]; rfl⟩
  have hpre' : RsnStepPre h vs (arenaClauseLits vs.arena rsn.toNat) skip_var (mrkF.set v 1#8)
      tmpF (tcF + 1) tlF (resF + 1#64) := by
    refine rsn_comb_step htl_ge (Nat.le_refl _) (by omega) htc_ge hl_mem hinv.pre
      (fun w _ hnz => by
        rw [List.getElem?_set_ne (fun heq => by subst heq; exact absurd hm0 hnz)])
      (fun _ _ => rfl)
      (fun w _ hm1 hmnz => ?_) (fun _ hj1 hj2 => by omega) ?_ ?_
    · by_cases hvw : v = w
      · subst hvw; exact ⟨rfl, hne, hvl_pos, Nat.le_of_eq hvl_eq⟩
      · rw [List.getElem?_set_ne hvw] at hmnz; exact absurd hm1 hmnz
    · rw [ite_eq_left ⟨hvlt, hm0, hmk_v⟩]
    · rw [ite_eq_left ⟨hvlt, hm0, hmk_v, hvl_eq⟩]
  have hmlow' : ∀ w < h.cur_vars.toNat, vs.mark[w]?.getD 0#8 = 0#8 →
      (mrkF.set v 1#8)[w]?.getD 0#8 ≠ 0#8 → (vs.level[w]?.getD 0#32).toNat < h.cur_level.toNat →
      ∃ j, h.tmp_len.toNat ≤ j ∧ j < tlF ∧ (tmpF[j]?.getD 0#32).toNat / 2 = w := by
    intro w hw hs0 hmnz hwlt
    by_cases hvw : v = w
    · subst hvw; exact absurd hvl_eq (Nat.ne_of_lt hwlt)
    · rw [List.getElem?_set_ne hvw] at hmnz; exact hinv.marked_low w hw hs0 hmnz hwlt
  have hant' := rsn_ant_take_succ (ant' := antF) (ant2 := antF + 1#64)
    (by rw [ite_eq_left (by simp [rsnAntPred, hvlt, hvl_pos, Nat.le_of_eq hvl_eq])])
    hinv.ant_eq hfl_len hi hl_elem
  have hdone' := rsn_done_ext (Nat.le_refl tlF) hvlt (by rw [hl_src]; rfl)
    (fun w _ hnz => by
      by_cases hvw : v = w
      · subst hvw; exact absurd hm0 hnz
      · rw [List.getElem?_set_ne hvw])
    (fun _ _ => rfl) hinv.done fun _ => ⟨fun _ => hmk_v, fun _ =>
      ⟨Nat.le_of_eq hvl_eq, fun _ hlt => absurd hvl_eq (Nat.ne_of_lt hlt)⟩⟩
  refine ⟨hmcl_lt, by rw [hws1_len]; omega, hv_mrk, htc64, hmcl64, hi,
    by rw [List.length_set]; exact hmrk_len, hinv.tmp_len,
    by rw [List.length_set]; exact hws1_len, by omega, by omega, htl_ge, hinv.tl_le,
    by omega, hmcl64, htc64, htl_lt64, hcov_s, hpre', hmlow', hant', hdone'⟩

public theorem rsn_lit_loop_step_low_lvl {h : FullHdr} {vs : ArrVals}
    {rsn skip_var l_bv : BitVec 32} {sz i : Nat} {mrkF : List (BitVec 8)}
    {tmpF ws1F : List (BitVec 32)} {mclF tcF tlF : Nat} {antF resF : BitVec 64}
    (hok : AnalyzeRsnOk h vs)
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi : i < sz) (hl_src : vs.arena[rsn.toNat + 3 + i]? = some l_bv)
    (hsz_eq : arenaClauseSize vs.arena rsn.toNat = sz)
    (har_len : rsn.toNat + 3 + sz ≤ vs.arena.length)
    (hvlt : l_bv.toNat / 2 < h.cur_vars.toNat) (hne : l_bv.toNat / 2 ≠ skip_var.toNat)
    (hm0 : mrkF[l_bv.toNat / 2]?.getD 0#8 = 0#8)
    (hvl_pos : 0 < (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat)
    (hvl_lt : (vs.level[l_bv.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat)
    (htl_lt : tlF < h.cur_vars.toNat) :
    let v := l_bv.toNat / 2
    mclF < h.cur_vars.toNat ∧ mclF < ws1F.length ∧ v < mrkF.length ∧
    tlF < tmpF.length ∧ mclF + 1 < 2 ^ 64 ∧ tlF + 1 < 2 ^ 64 ∧
    RsnLitLoopInv h vs rsn skip_var sz (i + 1) (mrkF.set v 1#8) (tmpF.set tlF l_bv)
      (ws1F.set mclF (BitVec.ofNat 32 v)) (mclF + 1) tcF (tlF + 1)
      (antF + 1#64) (resF + 1#64) := by
  intro v
  let hc := anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF) (BitVec.ofNat 64 tlF)
    antF resF
  have hpush := anaMarksCov_push (h := hc) hok.max_vars_lt hok.cur_vars_le hinv.mrk_len
    hinv.ws1_len hinv.cov hvlt hm0 (by decide : (1#8 : BitVec 8) ≠ 0#8)
  have hmcl_lt : mclF < h.cur_vars.toNat := by
    have hlt := hpush.1
    rw [anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64, anaLitHdr_cur_vars] at hlt
    exact hlt
  have hmv_lt := hok.max_vars_lt
  have hcv_le := hok.cur_vars_le
  have hmcl_ge := hinv.mcl_ge; have htl_ge := hinv.tl_ge; have htc_ge := hinv.tc_ge
  have htc_lt64 := hinv.tc_lt64; have hmrk_len := hinv.mrk_len; have htmp_len := hinv.tmp_len
  have hws1_len := hinv.ws1_len
  have hmcl64 : mclF + 1 < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have htl64 : tlF + 1 < 2 ^ 64 := by unfold dimacsBound at hmv_lt; omega
  have hcov_s : AnaMarksCov (anaLitHdr h (BitVec.ofNat 64 (mclF + 1)) (BitVec.ofNat 64 tcF)
      (BitVec.ofNat 64 (tlF + 1)) (antF + 1#64) (resF + 1#64)) (mrkF.set v 1#8)
      (ws1F.set mclF (BitVec.ofNat 32 v)) := by
    have h2 := hpush.2
    rw [anaLitHdr_set_min_clr_len, anaLitHdr_min_clr_len, bv64_ofNat_toNat hinv.mcl_lt64,
      ← BitVec.ofNat_add] at h2
    exact anaMarksCov_anaLitHdr_frame h2
  have hv_mrk : v < mrkF.length := by rw [hmrk_len]; omega
  have htl_tmp : tlF < tmpF.length := by rw [htmp_len]; omega
  have hmk_v : (mrkF.set v 1#8)[v]?.getD 0#8 ≠ 0#8 := by
    rw [List.getElem?_set_self hv_mrk, Option.getD_some]; decide
  have hl_elem : l_bv = vs.arena[rsn.toNat + 3 + i]'(by omega) := by
    have hge := List.getElem?_eq_getElem (by omega : rsn.toNat + 3 + i < vs.arena.length)
    rw [hge] at hl_src; exact (Option.some.inj hl_src).symm
  have hbd_ar : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length := by
    rwa [hsz_eq]
  have hfl_len : (arenaClauseLits vs.arena rsn.toNat).length = sz := by
    rw [arenaClauseLits_length hbd_ar, hsz_eq]
  have hl_mem : l_bv.toNat ∈ arenaClauseLits vs.arena rsn.toNat :=
    (mem_arenaClauseLits_iff hbd_ar).mpr ⟨i, by rwa [hsz_eq], by rw [hl_src]; rfl⟩
  have hpre' : RsnStepPre h vs (arenaClauseLits vs.arena rsn.toNat) skip_var (mrkF.set v 1#8)
      (tmpF.set tlF l_bv) tcF (tlF + 1) (resF + 1#64) := by
    refine rsn_comb_step htl_ge (Nat.le_succ _) (Nat.le_refl _) htc_ge hl_mem hinv.pre
      (fun w _ hnz => by
        rw [List.getElem?_set_ne (fun heq => by subst heq; exact absurd hm0 hnz)])
      (fun k hk => List.getElem?_set_ne (by omega))
      (fun w _ hm1 hmnz => ?_) (fun j hj1 hj2 => ?_) ?_ ?_
    · by_cases hvw : v = w
      · subst hvw; exact ⟨rfl, hne, hvl_pos, Nat.le_of_lt hvl_lt⟩
      · rw [List.getElem?_set_ne hvw] at hmnz; exact absurd hm1 hmnz
    · have hjeq : j = tlF := by omega
      subst hjeq; rw [List.getElem?_set_self htl_tmp, Option.getD_some]
      exact ⟨rfl, hvlt, hne, hm0, hvl_pos, hvl_lt, hmk_v⟩
    · rw [ite_eq_left ⟨hvlt, hm0, hmk_v⟩]
    · rw [ite_eq_right (fun hC => absurd hC.2.2.2 (Nat.ne_of_lt hvl_lt)), Nat.add_zero]
  have hmlow' : ∀ w < h.cur_vars.toNat, vs.mark[w]?.getD 0#8 = 0#8 →
      (mrkF.set v 1#8)[w]?.getD 0#8 ≠ 0#8 → (vs.level[w]?.getD 0#32).toNat < h.cur_level.toNat →
      ∃ j, h.tmp_len.toNat ≤ j ∧ j < tlF + 1 ∧
        ((tmpF.set tlF l_bv)[j]?.getD 0#32).toNat / 2 = w := by
    intro w hw hs0 hmnz hwlt
    by_cases hvw : v = w
    · subst hvw; refine ⟨tlF, htl_ge, Nat.lt_succ_self _, ?_⟩
      rw [List.getElem?_set_self htl_tmp, Option.getD_some]
    · rw [List.getElem?_set_ne hvw] at hmnz
      obtain ⟨j, hj1, hj2, hjeq⟩ := hinv.marked_low w hw hs0 hmnz hwlt
      exact ⟨j, hj1, Nat.lt_succ_of_lt hj2, by rw [List.getElem?_set_ne (by omega)]; exact hjeq⟩
  have hpred1 : rsnAntPred h vs l_bv.toNat = true := by
    simp [rsnAntPred, hvlt, hvl_pos, Nat.le_of_lt hvl_lt]
  have hant' := rsn_ant_take_succ (ant' := antF) (ant2 := antF + 1#64)
    (by rw [hpred1]; rfl) hinv.ant_eq hfl_len hi hl_elem
  have hdone' := rsn_done_ext (Nat.le_succ tlF) hvlt (by rw [hl_src]; rfl)
    (fun w _ hnz => by
      by_cases hvw : v = w
      · subst hvw; exact absurd hm0 hnz
      · rw [List.getElem?_set_ne hvw])
    (fun k hk => List.getElem?_set_ne (Nat.ne_of_gt hk)) hinv.done fun _ => ⟨fun _ => hmk_v,
      fun _ => ⟨Nat.le_of_lt hvl_lt, fun _ _ => ⟨tlF, htl_ge, Nat.lt_succ_self _,
        by rw [List.getElem?_set_self htl_tmp, Option.getD_some]⟩⟩⟩
  refine ⟨hmcl_lt, by rw [hws1_len]; omega, hv_mrk, htl_tmp, hmcl64, htl64, hi,
    by rw [List.length_set]; exact hmrk_len, by rw [List.length_set]; exact htmp_len,
    by rw [List.length_set]; exact hws1_len, by omega, by omega, by omega, by omega,
    htc_ge, hmcl64, htc_lt64, htl64, hcov_s, hpre', hmlow', hant', hdone'⟩

public theorem rsn_lit_loop_fail_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext ext1 : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {rsn skip_var : BitVec 32} {sz i : Nat}
    {arena1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)}
    {mclF tcF tlF : Nat} {antF resF : BitVec 64} {mF : Mem 64}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32)
    (hok_ars : AnalyzeRsnOk h vs) (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (hm6_1 : M6Geom hp ext1) (hwb1 : M6ExtW2aRel ext ext1)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h { vs with arena := arena1, min_clr := mclr1 })
    (har1_len : arena1.length = h.arena_cap.toNat) (hmclr1_len : mclr1.length = h.max_vars.toNat)
    (hrefs1 : arenaClauseRefs h arena1 = arenaClauseRefs h vs.arena)
    (hcl1 : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize arena1 r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb arena1 r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits arena1 r = arenaClauseLits vs.arena r)
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hmF : (Eq ((anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
        (BitVec.ofNat 64 tlF) antF resF).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
          (BitVec.ofNat 64 tlF) antF resF) analyzeRsnArrs
          { vs with mark := mrkF, tmp_lits := tmpF, min_clr := mclr1,
                    arena := arena1, work_stk1 := ws1F } ⋆ R) mF)
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    Q (false, ()) mF :=
  rsn_ret_post (i := 0) hne hlarge hok_ars hcov0 hm6_1 hwb1 hw1 har1_len hmclr1_len hrefs1 hcl1
    hinv.mrk_len hinv.tmp_len hinv.ws1_len hinv.mcl_le hinv.tl_ge hinv.tl_le hinv.tc_ge
    hinv.tc_lt64 hinv.mcl_lt64 hinv.tl_lt64 hinv.cov hinv.pre (fun hf => by cases hf) hmF hQ

public theorem rsn_lit_loop_done_post {F0 : CNF Nat} {F_cur : List (List Nat)} {cut : Nat}
    {hp : BitVec 64} {h : FullHdr} {ext ext1 : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {Q : Post [.bool]} {rsn skip_var : BitVec 32} {sz i : Nat}
    {arena1 mclr1 tmpF ws1F : List (BitVec 32)} {mrkF : List (BitVec 8)}
    {mclF tcF tlF : Nat} {antF resF : BitVec 64} {mF : Mem 64}
    (hne : rsn ≠ 0xFFFFFFFF#32) (hlarge : (rsn &&& pwBinFlag) = 0#32)
    (hok_ars : AnalyzeRsnOk h vs) (hcov0 : AnaMarksCov h vs.mark vs.work_stk1)
    (hm6_1 : M6Geom hp ext1) (hwb1 : M6ExtW2aRel ext ext1)
    (hw1 : DeduceCutCoreInvW F0 F_cur cut h { vs with arena := arena1, min_clr := mclr1 })
    (har1_len : arena1.length = h.arena_cap.toNat) (hmclr1_len : mclr1.length = h.max_vars.toNat)
    (hrefs1 : arenaClauseRefs h arena1 = arenaClauseRefs h vs.arena)
    (hcl1 : ∀ r ∈ arenaClauseRefs h vs.arena,
      arenaClauseSize arena1 r = arenaClauseSize vs.arena r ∧
      arenaClauseGarb arena1 r = arenaClauseGarb vs.arena r ∧
      arenaClauseLits arena1 r = arenaClauseLits vs.arena r)
    (hinv : RsnLitLoopInv h vs rsn skip_var sz i mrkF tmpF ws1F mclF tcF tlF antF resF)
    (hi_eq : i = arenaClauseSize vs.arena rsn.toNat)
    (har_len : rsn.toNat + 3 + arenaClauseSize vs.arena rsn.toNat ≤ vs.arena.length)
    (hmF : (Eq ((anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
        (BitVec.ofNat 64 tlF) antF resF).At hp) ⋆ array64 (hp - 2304#64) ext1 ⋆
        ArrSet (anaLitHdr h (BitVec.ofNat 64 mclF) (BitVec.ofNat 64 tcF)
          (BitVec.ofNat 64 tlF) antF resF) analyzeRsnArrs
          { vs with mark := mrkF, tmp_lits := tmpF, min_clr := mclr1,
                    arena := arena1, work_stk1 := ws1F } ⋆ R) mF)
    (hQ : RsnPostQ F0 F_cur cut hp h ext vs R rsn skip_var Q) :
    Q (true, ()) mF :=
  rsn_ret_post hne hlarge hok_ars hcov0 hm6_1 hwb1 hw1 har1_len hmclr1_len hrefs1 hcl1
    hinv.mrk_len hinv.tmp_len hinv.ws1_len hinv.mcl_le hinv.tl_ge hinv.tl_le hinv.tc_ge
    hinv.tc_lt64 hinv.mcl_lt64 hinv.tl_lt64 hinv.cov hinv.pre
    (fun _ => ⟨hi_eq, har_len, hinv.ant_eq, hinv.done⟩) hmF hQ

@[expose] public noncomputable def rsnUnmarkLoopsAst {V : Ty → Type} {L : List Ty → Type} {rs
    : List Ty}
  (pAr pFtrl pMclr glue0 : V i64) (rsn hdr0 : V i32) (ng : V i64)
  (Js : Tup L [[i32, i64]]) : Expr V L rs :=
  Expr.group (sig := [[i64]]) (fun Js_2 => Blocks.cons (fun p_33 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var p_33.fst, Arg.var ng, ()) } fun p_34 =>
    Expr.jnz (Arg.var p_34.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var p_33.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pMclr, Arg.var p.fst, ()) } fun p =>
    Expr.load i32 (Arg.var p.fst) fun ld =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pFtrl, Arg.var p.fst, ()) } fun p =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_35 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_35.fst, Arg.imm 4, ()) } fun p_36 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pFtrl, Arg.var p_36.fst, ()) } fun p_37 =>
    Expr.load i32 (Arg.var p_37.fst) fun ld =>
    Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld, Arg.imm 2147483647, ()) } fun p_38 =>
    Expr.store (Arg.var p_38.fst) (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var p_33.fst, Arg.imm 1, ()) } fun p =>
    Expr.jump Js_2.fst (Arg.var p.fst, ())))
    (Expr.group (sig := [[i32, i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Js.fst (Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                args := (Arg.var ng, Arg.imm 0, ()) } fun p_35 =>
    Expr.jnz (Arg.var p_35.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                 args := (Arg.var ng, Arg.var glue0, ()) } fun p_36 =>
    Expr.jnz (Arg.var p_36.fst)
    (Expr.let_ { sig := [i32], code := OpCode.not i32, args := (Arg.imm 524287, ()) } fun p_37 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var hdr0, Arg.var p_37.fst, ()) } fun p_38 =>
    Expr.let_ { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var ng, ()) } fun p_39 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.var p_38.fst, Arg.var p_39.fst, ()) } fun p_40 =>
    Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var rsn, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p.fst, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pAr, Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var p_40.fst) (Arg.var p.fst)
    (Expr.jump Js.fst (Arg.var p_40.fst, Arg.var ng, ())))
    (Expr.jump Js.fst (Arg.var hdr0, Arg.var glue0, ())))
    (Expr.jump Js.fst (Arg.var hdr0, Arg.var glue0, ())))) Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

@[expose] public noncomputable def rsnLitUnmarkedAst {V : Ty → Type} {L : List Ty → Type}
  (hp pTmp pWs1 pCl pAnt1 pRes pMcl pTc pTl : V i64)
  (cl32 pLit pLvl pVar : V i32) (Js : L [i64, i64, i64, i64]) : Expr V L [.bool] :=
  Expr.group (sig := [[i64]]) (fun _ => Blocks.cons (fun p_63 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pRes, Arg.imm 1, ()) } fun p_64 =>
    Expr.group (sig := [[i64, i64]]) (fun _ => Blocks.cons (fun p =>
    Expr.jump Js (Arg.var p_64.fst, Arg.var p_63.fst,
    Arg.var p.fst, Arg.var p.snd.fst, ())) Blocks.nil) fun Js2 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                args := (Arg.var pLvl, Arg.var cl32, ()) } fun p_65 =>
    Expr.jnz (Arg.var p_65.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var pTc, Arg.imm 1, ()) } fun p =>
    Expr.jump Js2.fst (Arg.var p.fst, Arg.var pTl, ()))
    (Expr.let_ { sig := [i64, i64], code := OpCode.cmp .uge i64 Ty.bool rfl,
                 args := (Arg.var pTl, Arg.var pCl, ()) } fun p_66 =>
    Expr.jnz (Arg.var p_66.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                 args := (Arg.var hp, Arg.imm 1136, ()) } fun p_67 =>
    Expr.store (Arg.var pAnt1) (Arg.var p_67.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 1144, ()) } fun p_68 =>
    Expr.store (Arg.var p_64.fst) (Arg.var p_68.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 272, ()) } fun p_69 =>
    Expr.store (Arg.var p_63.fst) (Arg.var p_69.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 184, ()) } fun p_70 =>
    Expr.store (Arg.var pTc) (Arg.var p_70.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var hp, Arg.imm 192, ()) } fun p =>
    Expr.store (Arg.var pTl) (Arg.var p.fst) (
    Expr.ret (Arg.imm false, ())))))))
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var pTl, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pTmp, Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var pLit) (Arg.var p.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pTl, Arg.imm 1, ()) } fun p =>
    Expr.jump Js2.fst (Arg.var pTc, Arg.var p.fst, ()))))) Blocks.nil) fun Js1 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var pMcl, Arg.var pCl, ()) } fun p =>
    Expr.jnz (Arg.var p.fst)
    (Expr.let_ { sig := [i64, i64], code := OpCode.mul i64,
                 args := (Arg.var pMcl, Arg.imm 4, ()) } fun p =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pWs1, Arg.var p.fst, ()) } fun p =>
    Expr.store (Arg.var pVar) (Arg.var p.fst) (
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pMcl, Arg.imm 1, ()) } fun p =>
    Expr.jump Js1.fst (Arg.var p.fst, ()))) (Expr.jump Js1.fst (Arg.var pMcl, ()))

@[expose] public noncomputable def rsnLitCheckMarkAst {V : Ty → Type} {L : List Ty → Type}
  (hp pMrk pTmp pWs1 pCl pAnt1 pRes pMcl pTc pTl : V i64)
  (cl32 pLit pLvl pVar skip_var : V i32) (Js : L [i64, i64, i64, i64]) : Expr V L [.bool] :=
  Expr.let_ { sig := [i32, i32], code := OpCode.cmp .ne i32 Ty.bool rfl,
              args := (Arg.var pVar, Arg.var skip_var, ()) } fun p_53 =>
    Expr.jnz (Arg.var p_53.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var pVar, ()) } fun p_54 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pMrk, Arg.var p_54.fst, ()) } fun p_55 =>
    Expr.load i8 (Arg.var p_55.fst) fun ld_17 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_56 =>
    Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var ld_17, ()) } fun p_57 =>
    Expr.let_ { sig := [i8], code := OpCode.zext 8 32, args := (Arg.var p_56.fst, ()) } fun p_58 =>
    Expr.let_ { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                args := (Arg.var p_57.fst, Arg.var p_58.fst, ()) } fun p_59 =>
    Expr.jnz (Arg.var p_59.fst)
    (Expr.let_ { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var pVar, ()) } fun p_60 =>
    Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var pMrk, Arg.var p_60.fst, ()) } fun p_61 =>
    Expr.let_ { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 1, ()) } fun p_62 =>
    Expr.store (Arg.var p_62.fst) (Arg.var p_61.fst)
    (rsnLitUnmarkedAst hp pTmp pWs1 pCl pAnt1 pRes pMcl pTc pTl cl32 pLit pLvl pVar Js))
    (Expr.jump Js (Arg.var pRes, Arg.var pMcl, Arg.var pTc, Arg.var pTl, ())))
    (Expr.jump Js (Arg.var pRes, Arg.var pMcl, Arg.var pTc, Arg.var pTl, ()))

end LeanQbe.T.Examples.Kissat.Proofs.Deduce
