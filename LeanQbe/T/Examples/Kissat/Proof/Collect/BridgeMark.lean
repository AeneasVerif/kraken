/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_mark_reason_clauses_impl
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
public import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Collect.Basic
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.WitnessInv1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics

/-!
# Witness & Clause Bridge for `kissat_mark_reason_clauses*` (`Proof.Collect.BridgeMark`)

Pure list/witness preservation lemmas lifting `Spec.Collect.markReasonsEff` to the legacy
`FullWitnessInv` + `fullArenaClauseRefs` / `Size` / `Garb` / `Lits` postconditions in
`Proof.Spec.fullMarkReasonsSpec`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Collect

open Std.Sat
open LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Spec.FullKissatMath

private theorem bv32_lt_highbit_iff' (r : BitVec 32) :
    r.toNat < 0x80000000 ↔ (r &&& 0x80000000#32) = 0#32 := by
  have hlt := r.isLt
  have hmsb : ∀ k : Fin 32, (0x80000000#32 : BitVec 32).getLsbD k.1 = decide (k.1 = 31) := by decide
  have htb : r.getLsbD 31 = decide (0x80000000 ≤ r.toNat) := by
    change r.toNat.testBit 31 = decide (0x80000000 ≤ r.toNat)
    rw [Nat.testBit_eq_decide_div_mod_eq]
    by_cases h : 0x80000000 ≤ r.toNat
    · have : r.toNat / 2 ^ 31 = 1 := by omega
      simp [this, h]
    · have : r.toNat / 2 ^ 31 = 0 := by omega
      simp [this, h]
  constructor
  · intro hr
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    rw [BitVec.getLsbD_and, BitVec.getLsbD_zero, hmsb ⟨i, hi⟩]
    by_cases hi31 : i = 31
    · subst hi31; rw [htb]; simp [show ¬ 0x80000000 ≤ r.toNat by omega]
    · simp [hi31]
  · intro heq
    have h31 := congrArg (fun x : BitVec 32 => x.getLsbD 31) heq
    rw [BitVec.getLsbD_and, hmsb ⟨31, by omega⟩, BitVec.getLsbD_zero, htb] at h31
    simp at h31; omega

private theorem bv32_bit21_clear_pres' (w : BitVec 32) :
    ((w &&& ~~~0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w &&& ~~~0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) := by
  constructor
  · rw [BitVec.and_assoc, show (~~~0x00200000#32 &&& 0x00080000#32) = 0x00080000#32 from by decide]
  · rw [BitVec.and_assoc, show (~~~0x00200000#32 &&& 0x00800000#32) = 0x00800000#32 from by decide]

private theorem bv32_bit21_or_pres' (w : BitVec 32) :
    ((w ||| 0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00200000#32) ≠ 0#32 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [BitVec.and_or_distrib_right, show (0x00200000#32 &&& 0x00080000#32) = 0#32 from by decide,
      BitVec.or_zero]
  · rw [BitVec.and_or_distrib_right, show (0x00200000#32 &&& 0x00800000#32) = 0#32 from by decide,
      BitVec.or_zero]
  · rw [BitVec.and_or_distrib_right,
      show (0x00200000#32 &&& 0x00200000#32) = 0x00200000#32 from by decide]
    intro h0
    have hbit := congrArg (fun x : BitVec 32 => x.getLsbD 21) h0
    simp at hbit

private theorem setHdrKeepGarbShrk_witness {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k : FullCoreState} (hlen : k.LengthsOk c)
    (hw : FullWitnessInv c F0 F_cur k) {cref : Nat} (href : cref ∈ fullArenaClauseRefsCore k)
    {v : BitVec 32}
    (hgarb : (v &&& 0x00080000#32) = (fullArenaHdrCore k cref &&& 0x00080000#32))
    (hshrk : (v &&& 0x00800000#32) = (fullArenaHdrCore k cref &&& 0x00800000#32)) :
    let k' := { k with arena := k.arena.set cref v }
    fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k ∧
    (∀ r ∈ fullArenaClauseRefsCore k,
      fullArenaClauseSizeCore k' r = fullArenaClauseSizeCore k r ∧
      fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r ∧
      fullArenaClauseLitsCore k' r = fullArenaClauseLitsCore k r) ∧
    FullWitnessInv c F0 F_cur k' := by
  intro k'
  have hwf := hw.arena.refs_wf cref href
  have har_len : cref < k.arena.length := by
    have := hlen.arena_len_le; have := hlen.arena_len_arr; omega
  have ha_cref : k'.arena[cref]? = some v := List.getElem?_set_self har_len
  have hne_out : ∀ r ∈ fullArenaClauseRefsCore k, r ≠ cref →
      (r + 3 + fullArenaClauseSizeCore k r ≤ cref ∧ fullArenaNextOff k.arena k.arena_len r ≤ cref) ∨
      (cref + 3 ≤ fullArenaNextOff k.arena k.arena_len cref ∧
        fullArenaNextOff k.arena k.arena_len cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := fullArenaScanRefs_disjoint hr href hlt
                       have := (hw.arena.refs_wf r hr).2.2.1; omega,
        fullArenaScanRefs_disjoint hr href hlt⟩
    · exact Or.inr ⟨by omega, fullArenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ fullArenaClauseRefsCore k,
      fullArenaNextOff k'.arena k.arena_len r = fullArenaNextOff k.arena k.arena_len r := by
    intro r hr; by_cases hrc : r = cref
    · subst r
      have h2eq : k'.arena[cref + 2]? = k.arena[cref + 2]? := List.getElem?_set_ne (by omega)
      have h1 : ¬ (cref + 3 > k.arena_len) := by omega
      have h2 : ¬ (cref + 3 + (k.arena[cref + 2]?.getD 0#32).toNat > k.arena_len) := by
        unfold fullArenaClauseSizeCore at hwf; omega
      unfold fullArenaNextOff
      simp only [h1, ↓reduceIte, h2eq, h2, ha_cref, Option.getD_some,
        hshrk, show fullArenaHdrCore k cref = k.arena[cref]?.getD 0#32 from rfl]
      split
      · exact fullArenaSkipShrk_congr fun i hi _ => List.getElem?_set_ne (by omega)
      · rfl
    · refine fullArenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc)) ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (hw.arena.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
      · intro i _ _
        rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · have := (hw.arena.refs_wf r hr).2.2.1; exact List.getElem?_set_ne (by omega)
  have hrefs : fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k :=
    fullArenaClauseRefsCore_congr rfl hnxt
  have hcl_eq : ∀ r ∈ fullArenaClauseRefsCore k,
      fullArenaClauseSizeCore k' r = fullArenaClauseSizeCore k r ∧
      fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r ∧
      fullArenaClauseLitsCore k' r = fullArenaClauseLitsCore k r := fun r hr => by
    have hrwf := hw.arena.refs_wf r hr
    have hbd : r + 3 + fullArenaClauseSizeCore k r ≤ k.arena.length := by
      have := hlen.arena_len_le; have := hlen.arena_len_arr; omega
    by_cases hrc : r = cref
    · subst r
      have hsz : fullArenaClauseSizeCore k' cref = fullArenaClauseSizeCore k cref := by
        unfold fullArenaClauseSizeCore k'; rw [List.getElem?_set_ne (by omega)]
      refine ⟨hsz, by
          unfold fullArenaClauseGarbCore fullArenaHdrCore
          rw [ha_cref, Option.getD_some, hgarb]; rfl,
        fullArenaClauseLitsCore_eq_of_hold hbd (by simp [k', hbd]) hsz fun j _ =>
          List.getElem?_set_ne (by omega)⟩
    · have hout : r + 3 + fullArenaClauseSizeCore k r ≤ cref ∨ cref + 3 ≤ r := by
        rcases hne_out r hr hrc with ⟨h1, _⟩ | ⟨h3, h2⟩ <;> omega
      have hls := fullArenaClauseLitsCore_set_outside (v := v) hbd hout
      exact ⟨hls.1,
        by unfold fullArenaClauseGarbCore fullArenaHdrCore k'
           rw [List.getElem?_set_ne (Ne.symm hrc)],
        hls.2⟩
  have harena' : FullArenaClausesInv c F_cur k' := by
    refine ⟨hw.arena.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have h := hw.arena.refs_wf r hr
      dsimp only [k'] at hnxt ⊢; rw [hnxt r hr, (hcl_eq r hr).1]; exact h
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (fullArenaHdrCore k r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold fullArenaHdrCore at hsh ⊢; rwa [ha_cref, Option.getD_some, hshrk] at hsh
        · unfold fullArenaHdrCore at hsh ⊢; simpa [k', List.getElem?_set_ne (Ne.symm hrc)] using hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := hw.arena.shrk_term r hr hsh0
      have hget_r : k.arena[r]? = some (fullArenaHdrCore k r) := by
        have : r < k.arena.length := by
          have := hlen.arena_len_le; have := hlen.arena_len_arr; omega
        unfold fullArenaHdrCore; rw [List.getElem?_eq_getElem this, Option.getD_some]
      obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := fullArenaNextOff_hits_sentinel
        (hw.arena.refs_wf r hr).1 (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have ht0_ne : t0 ≠ cref := by
        by_cases hrc : r = cref
        · subst r; omega
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := (hw.arena.refs_wf r hr).2.1; omega
      have hnxt_le := (hw.arena.refs_wf r hr).2.2.2.1
      exact ⟨t0, by rw [(hcl_eq r hr).1]; exact ht0_lo, by dsimp only [k']; omega,
        by dsimp only [k']; rw [List.getElem?_set_ne ht0_ne.symm]; exact ht0_sent⟩
    · intro r hr hng l hl; rw [hrefs] at hr
      rw [(hcl_eq r hr).2.1] at hng; rw [(hcl_eq r hr).2.2] at hl
      exact hw.arena.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      rw [(hcl_eq r hr).2.1] at hng; rw [(hcl_eq r hr).2.2]; exact hw.arena.entails r hr hng
  have hne_off : ∀ r ∈ fullArenaClauseRefsCore k, ∀ d,
    1 ≤ d → d ≤ 4 → r + d ≠ cref := fun r hr d hd1 hd2 => by
    by_cases hrc : r = cref; · omega
    · rcases hne_out r hr hrc with ⟨h1, _⟩ | ⟨h3, h2⟩
      · have := (hw.arena.refs_wf r hr).2.1; omega
      · omega
  have hget_ne : ∀ r ∈ fullArenaClauseRefsCore k, ∀ d,
    1 ≤ d → d ≤ 4 → k'.arena[r + d]? = k.arena[r + d]? :=
    fun r hr d hd1 hd2 => List.getElem?_set_ne (hne_off r hr d hd1 hd2).symm
  refine ⟨hrefs, hcl_eq, { hw with
    arena := harena'
    watches := hw.watches.with_wstk rfl rfl rfl rfl rfl (fun r hr => hrefs ▸ hr)
    bcp_ok :=
      { srch_ok := fun r hr hng => by
          rw [hrefs] at hr; obtain ⟨hs1, hs2⟩ := hw.bcp_ok.srch_ok r hr ((hcl_eq r hr).2.1 ▸ hng)
          refine ⟨by dsimp [k']; rw [hget_ne r hr 1 (by omega) (by omega)]; exact hs1, ?_⟩
          rw [(hcl_eq r hr).1]; dsimp [k']; rw [hget_ne r hr 1 (by omega) (by omega)]; exact hs2
        watch_ok := fun hdm l hl => by
          have h0 := hw.bcp_ok.watch_ok hdm l hl; refine ⟨h0.1, fun pr hmem => ?_⟩
          have hp := h0.2 pr hmem
          refine ⟨hp.1, hrefs ▸ hp.2.1, fun hoom hng => ?_⟩
          rcases hp.2.2 hoom ((hcl_eq _ hp.2.1).2.1 ▸ hng) with h3 | h4
          · left; dsimp [k']; rw [hget_ne _ hp.2.1 3 (by omega) (by omega)]; exact h3
          · right; dsimp [k']; rw [hget_ne _ hp.2.1 4 (by omega) (by omega)]; exact h4 }
    reason_inv := fun idx hidx hne => by
      have hrs := hw.reason_inv idx hidx hne; dsimp only [k'] at hrs ⊢
      by_cases hb : (k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · rw [ite_eq_left hb] at hrs ⊢; exact hrs
      · rw [ite_eq_right hb] at hrs ⊢
        have hc := hcl_eq _ hrs.1
        exact ⟨hrefs ▸ hrs.1, hc.2.1.trans hrs.2.1, fun q hq => hrs.2.2 q (hc.2.2 ▸ hq)⟩
    reason_lit_mem := fun idx hidx hne hlg => by
      have hrs := hw.reason_inv idx hidx hne
      have hb : ¬ (k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := fun h => absurd hlg h
      rw [ite_eq_right hb] at hrs
      exact (hcl_eq _ hrs.1).2.2 ▸ hw.reason_lit_mem idx hidx hne hlg }⟩

private def MarkReasonPrefixOk (set_flag : Bool) (c : FullCfg) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (s : FullState) (k : Nat) (arL : List (BitVec 32)) : Prop :=
  arL.length = c.arena_cap ∧
  let sL : FullState := { s with core := { s.core with arena := arL } }
  FullWitnessInv c F0 F_cur sL.core ∧
  fullArenaClauseRefs sL = fullArenaClauseRefs s ∧
  (∀ r ∈ fullArenaClauseRefs s,
    fullArenaClauseSize sL r = fullArenaClauseSize s r ∧
    fullArenaClauseGarb sL r = fullArenaClauseGarb s r ∧
    fullArenaClauseLits sL r = fullArenaClauseLits s r) ∧
  (set_flag = true → ∀ idx < k,
    let v := (s.core.trl[idx]?.getD 0#32).toNat / 2
    let rsn := s.core.rsns[v]?.getD 0xFFFFFFFF#32
    0 < (s.core.lvl[v]?.getD 0#32).toNat →
    (rsn &&& 0x80000000#32) = 0#32 →
    (fullArenaHdr sL rsn.toNat &&& 0x00200000#32) ≠ 0#32)

private theorem markReasonOne_preserves (set_flag : Bool) (c : FullCfg) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (s : FullState) (i : Nat) (arL : List (BitVec 32))
    (hlen : s.LengthsOk c) (hi_lt : i < s.core.trail_end)
    (hpref : MarkReasonPrefixOk set_flag c F0 F_cur s i arL) :
    MarkReasonPrefixOk set_flag c F0 F_cur s (i + 1)
      (markReasonOne set_flag s.core.cur_vars s.core.arena_len s.core.lvl s.core.rsns arL
        (s.core.trl[i]?.getD 0#32)) := by
  obtain ⟨harL, hwL, hrefsL, hclL, hmkL⟩ := hpref
  let sL : FullState := { s with core := { s.core with arena := arL } }
  have hlenL : sL.core.LengthsOk c :=
    { hlen.core_ok with arena_len_arr := harL }
  have hmax_lt := c.hmaxv; have hcap_lt := c.harena; unfold dimacsBound at hmax_lt hcap_lt
  have hal_le := hlen.core_ok.arena_len_le; have hte_le := hlen.core_ok.trail_end_le
  have htrl_len := hlen.core_ok.trl_len; have hlvl_len := hlen.core_ok.lvl_len
  have hrsns_len := hlen.core_ok.rsns_len; have hcv_le := hlen.core_ok.cur_vars_le
  have hlit_lt : (s.core.trl[i]?.getD 0#32).toNat < 2 * s.core.cur_vars :=
    hwL.trail_lits_lt i hi_lt
  let trl_i := s.core.trl[i]?.getD 0#32
  let vNat := trl_i.toNat / 2
  have hv_shr : (trl_i >>> 1#32).toNat = vNat := Proofs.Collect.lit_ushiftRight_one trl_i
  have hv_lt : vNat < s.core.cur_vars := by
    change (s.core.trl[i]?.getD 0#32).toNat / 2 < s.core.cur_vars; omega
  have hv_rsn : vNat < s.core.rsns.length := by omega
  let r32 := s.core.rsns[vNat]?.getD 0xFFFFFFFF#32
  unfold markReasonOne
  dsimp only
  rw [hv_shr, decide_eq_true hv_lt, Bool.true_and]
  by_cases hlvl : 0 < (s.core.lvl[vNat]?.getD 0#32).toNat
  · rw [decide_eq_true hlvl]; simp only [↓reduceIte]
    by_cases hr_lt : r32.toNat < 0x80000000
    · have hr_ne : r32 ≠ 0xFFFFFFFF#32 := fun h => by
        have := congrArg BitVec.toNat h; simp at this; omega
      have hr_lg : (r32 &&& 0x80000000#32) = 0#32 := (bv32_lt_highbit_iff' r32).mp hr_lt
      have hri := hwL.reason_inv i hi_lt (by simpa [sL, r32, vNat, trl_i] using hr_ne)
      have h1 : sL.core.rsns[(sL.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = r32 := rfl
      rw [h1, ite_eq_right (fun h => h hr_lg)] at hri
      have hmem : r32.toNat ∈ fullArenaClauseRefsCore sL.core := hri.1
      have hwf := hwL.arena.refs_wf _ hmem
      have hr_al : r32.toNat < arL.length := by dsimp [sL] at hwf; omega
      have hr_3 : r32.toNat + 3 ≤ s.core.arena_len := by dsimp [sL] at hwf; omega
      rw [decide_eq_true hr_lt, decide_eq_true hr_3, Bool.true_and]; simp only [↓reduceIte]
      have hhdr_eq : fullArenaHdrCore sL.core r32.toNat = arL[r32.toNat]'hr_al := by
        unfold fullArenaHdrCore; dsimp [sL]; rw [List.getElem?_eq_getElem hr_al, Option.getD_some]
      cases set_flag
      · rw [ite_eq_right (fun h => absurd h Bool.false_ne_true)]
        have hbits := bv32_bit21_clear_pres' (arL[r32.toNat]'hr_al)
        have har_d : (arL[r32.toNat]?.getD 0#32 &&& ~~~0x00200000#32) =
          ((arL[r32.toNat]'hr_al) &&& ~~~0x00200000#32) := by
          rw [List.getElem?_eq_getElem hr_al, Option.getD_some]
        rw [har_d]
        obtain ⟨hrefs', hcl',
          hw'⟩ :=
            setHdrKeepGarbShrk_witness hlenL hwL hmem (v :=
              (arL[r32.toNat]'hr_al) &&& ~~~0x00200000#32)
          (by rw [hhdr_eq]; exact hbits.1) (by rw [hhdr_eq]; exact hbits.2)
        refine ⟨by simp [harL], hw', hrefs'.trans hrefsL, fun r hr => ?_, fun h => by cases h⟩
        have hrL : r ∈ fullArenaClauseRefsCore sL.core := by
          change r ∈ fullArenaClauseRefs sL; rw [hrefsL]; exact hr
        have h1 := hcl' r hrL; have h2 := hclL r hr
        exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
      · simp only [↓reduceIte]
        have hbits := bv32_bit21_or_pres' (arL[r32.toNat]'hr_al)
        have har_d : (arL[r32.toNat]?.getD 0#32 ||| 0x00200000#32) =
          ((arL[r32.toNat]'hr_al) ||| 0x00200000#32) := by
          rw [List.getElem?_eq_getElem hr_al, Option.getD_some]
        rw [har_d]
        obtain ⟨hrefs', hcl',
          hw'⟩ :=
            setHdrKeepGarbShrk_witness hlenL hwL hmem (v :=
              (arL[r32.toNat]'hr_al) ||| 0x00200000#32)
          (by rw [hhdr_eq]; exact hbits.1) (by rw [hhdr_eq]; exact hbits.2.1)
        refine ⟨by simp [harL], hw', hrefs'.trans hrefsL, fun r hr => ?_, fun _ idx hidx => ?_⟩
        · have hrL : r ∈ fullArenaClauseRefsCore sL.core := by
            change r ∈ fullArenaClauseRefs sL; rw [hrefsL]; exact hr
          have h1 := hcl' r hrL; have h2 := hclL r hr
          exact ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.trans h2.2.2⟩
        · dsimp only; intro hlpos hrlg
          by_cases hidx_eq : idx = i
          · subst hidx_eq
            unfold fullArenaHdr fullArenaHdrCore; dsimp only
            change (arL.set r32.toNat (arL[r32.toNat] ||| 0x00200000#32))[r32.toNat]?.getD 0#32 &&&
                0x00200000#32 ≠ 0#32
            rw [List.getElem?_set_self hr_al, Option.getD_some]; exact hbits.2.2
          · have hprev := hmkL rfl idx (by omega) hlpos hrlg
            let rsn_idx := s.core.rsns[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32
            by_cases hre : rsn_idx.toNat = r32.toNat
            · unfold fullArenaHdr fullArenaHdrCore; dsimp only
              rw [show rsn_idx.toNat = r32.toNat from hre, List.getElem?_set_self hr_al,
                Option.getD_some]
              exact hbits.2.2
            · unfold fullArenaHdr fullArenaHdrCore at hprev ⊢; dsimp only at hprev ⊢
              rw [List.getElem?_set_ne (Ne.symm hre)]; exact hprev
    · rw [decide_eq_false hr_lt, Bool.false_and, ite_eq_right (by decide)]
      refine ⟨harL, hwL, hrefsL, hclL, fun hsf idx hidx => ?_⟩
      by_cases hidx_eq : idx = i
      · subst hidx_eq; dsimp only; intro _ hrlg
        exact absurd ((bv32_lt_highbit_iff' r32).mpr hrlg) hr_lt
      · exact hmkL hsf idx (by omega)
  · rw [decide_eq_false hlvl, ite_eq_right (by decide)]
    refine ⟨harL, hwL, hrefsL, hclL, fun hsf idx hidx => ?_⟩
    by_cases hidx_eq : idx = i
    · subst hidx_eq; dsimp only; intro hlpos _
      exact absurd hlpos hlvl
    · exact hmkL hsf idx (by omega)

private theorem markReasonsLoop_preserves (set_flag : Bool) (c : FullCfg) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (s : FullState) (i0 n : Nat) (arL : List (BitVec 32))
    (hlen : s.LengthsOk c) (hn : i0 + n ≤ s.core.trail_end)
    (hpref : MarkReasonPrefixOk set_flag c F0 F_cur s i0 arL) :
    MarkReasonPrefixOk set_flag c F0 F_cur s (i0 + n)
      (markReasonsLoop set_flag s.core.cur_vars s.core.arena_len s.core.trl s.core.lvl s.core.rsns
        n i0 arL) := by
  induction n with
  | zero => simpa [markReasonsLoop] using hpref
  | succ n ih =>
    rw [Proofs.Collect.markReasonsLoop_snoc]
    have h1 := ih (by omega)
    rw [← Nat.add_assoc]
    exact markReasonOne_preserves set_flag c F0 F_cur s (i0 + n) _ hlen (by omega) h1

public theorem markReasonsEff_props (set_flag : Bool) (c : FullCfg) (F0 : CNF Nat)
    (F_cur : List (List Nat)) (s : FullState) (h : FullHdr)
    (hcl_eq : h.cur_level = BitVec.ofNat 64 s.core.cur_level)
    (hcv_eq : h.cur_vars = BitVec.ofNat 64 s.core.cur_vars)
    (hal_eq : h.arena_len = BitVec.ofNat 64 s.core.arena_len)
    (hte_eq : h.trail_end = BitVec.ofNat 64 s.core.trail_end)
    (hlen : s.LengthsOk c) (hw : FullWitnessInv c F0 F_cur s.core) :
    let ar' := markReasonsEff set_flag h s.core.trl s.core.lvl s.core.rsns
      s.core.frame_trail s.core.arena
    let s' : FullState := { s with core := { s.core with arena := ar' } }
    s'.LengthsOk c ∧
    fullArenaClauseRefs s' = fullArenaClauseRefs s ∧
    (∀ r ∈ fullArenaClauseRefs s,
      fullArenaClauseSize s' r = fullArenaClauseSize s r ∧
      fullArenaClauseGarb s' r = fullArenaClauseGarb s r ∧
      fullArenaClauseLits s' r = fullArenaClauseLits s r) ∧
    (set_flag = true → ∀ idx < s.core.trail_end,
      let v := (s.core.trl[idx]?.getD 0#32).toNat / 2
      let rsn := s.core.rsns[v]?.getD 0xFFFFFFFF#32
      0 < (s.core.lvl[v]?.getD 0#32).toNat →
      (rsn &&& 0x80000000#32) = 0#32 →
      (fullArenaHdr s' rsn.toNat &&& 0x00200000#32) ≠ 0#32) ∧
    FullWitnessInv c F0 F_cur s'.core := by
  have hmax_lt := c.hmaxv; have hcap_lt := c.harena; unfold dimacsBound at hmax_lt hcap_lt
  have hcv_le := hlen.core_ok.cur_vars_le; have hal_le := hlen.core_ok.arena_len_le
  have hte_le := hlen.core_ok.trail_end_le
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by have := hw.cur_level_le; omega
  have hcv_lt : s.core.cur_vars < 2 ^ 64 := by omega
  have hal_lt : s.core.arena_len < 2 ^ 64 := by omega
  have hte_lt : s.core.trail_end < 2 ^ 64 := by omega
  have hcv_toNat : h.cur_vars.toNat = s.core.cur_vars := by
    rw [hcv_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcv_lt]
  have hal_toNat : h.arena_len.toNat = s.core.arena_len := by
    rw [hal_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hal_lt]
  have hte_toNat : h.trail_end.toNat = s.core.trail_end := by
    rw [hte_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hte_lt]
  rcases Nat.eq_zero_or_pos s.core.cur_level with hcl0 | hcl_pos
  · have hbeq : (h.cur_level == 0#64) = true := by simp [hcl_eq, hcl0]
    dsimp only [markReasonsEff]
    simp only [hbeq, ↓reduceIte]
    refine ⟨hlen, trivial, fun _ _ => ⟨trivial, trivial, trivial⟩, fun _ idx hidx hl => ?_, hw⟩
    exact absurd hl (Nat.not_lt_of_le (hcl0 ▸ hw.lvl_le idx hidx))
  · have hne0 : h.cur_level ≠ 0#64 := by
      intro h0
      have h0n := congrArg BitVec.toNat h0
      rw [hcl_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hcl_lt,
        show (0#64 : BitVec 64).toNat = 0 from rfl] at h0n
      omega
    have hbeq : (h.cur_level == 0#64) = false := beq_false_of_ne hne0
    dsimp only [markReasonsEff]
    rw [ite_eq_right (by simp [hbeq]), hcv_toNat, hal_toNat, hte_toNat]
    let i0 := (s.core.frame_trail[1]?.getD 0#32).toNat
    have hi0_le : i0 ≤ s.core.trail_end := hw.frame_trail_lt 1 (by omega)
    have hpre_lv0 : ∀ idx < i0,
        0 < (s.core.lvl[(s.core.trl[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat → False :=
      fun idx hidx hl => by
        have := hw.frame_trail_before_lt 1 (by omega) hcl_pos idx hidx; omega
    have hinit : MarkReasonPrefixOk set_flag c F0 F_cur s i0 s.core.arena :=
      ⟨hlen.core_ok.arena_len_arr, hw, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩,
        fun _ idx hidx hl => absurd hl (hpre_lv0 idx hidx)⟩
    have hloop := markReasonsLoop_preserves set_flag c F0 F_cur s i0 (s.core.trail_end - i0)
      s.core.arena hlen (by omega) hinit
    rw [show i0 + (s.core.trail_end - i0) = s.core.trail_end by omega] at hloop
    obtain ⟨har', hw', hrefs', hcl', hmk'⟩ := hloop
    exact ⟨⟨{ hlen.core_ok with arena_len_arr := har' }, hlen.scratch_ok⟩,
      hrefs', hcl', hmk', hw'⟩

end LeanQbe.T.Examples.Kissat.Proof.Collect
