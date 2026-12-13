/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Compact.kissat_compact
public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Compact.CompactWitness
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Compact.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Post-Compaction Witness & Trail Guard Helpers for `kissat_compact`

Pure witness-preservation, arena reason-marking preservation, `PosLevelGuardOk`,
`compactTrailEnd_le_ncv`, `compactReasonPre_of_guard`, and `compactTrailWitness_of_ast0`
separated from `kissat_compact.lean` for clean file modularity.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Compact

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Proofs.Common

public theorem compactHdrBounds_set_oom {h : FullHdr} {oom : BitVec 64}
    (hb : CompactHdrBounds h) : CompactHdrBounds (h.set_oom oom) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
    hb.dense.trail_end_le, hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

public theorem compactHdrBounds_set_inconsistent {h : FullHdr} {inc : BitVec 64}
    (hb : CompactHdrBounds h) : CompactHdrBounds (h.set_inconsistent inc) :=
  ⟨⟨hb.dense.max_vars_lt, hb.dense.arena_cap_lt, hb.dense.wcap_lt,
    hb.dense.cur_vars_le, hb.dense.arena_len_le, hb.dense.wlen_le,
    hb.dense.trail_end_le, hb.dense.propagated_le⟩,
   hb.extend_cap_lt, hb.extend_len_le, hb.delayed_cap_lt⟩

public theorem compactUnmapBinSliceOk_relocate {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk wstk' : List (BitVec 32)} {nlit p p' rem : Nat}
    (hs : ∀ k < rem, wstk'[p' + k]? = wstk[p + k]?)
    (h : CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem) :
    CompactUnmapBinSliceOk ncv inv F_cur wstk' nlit p' rem := by
  induction h generalizing p' with
  | empty => exact .empty
  | @bin p rem w0 hw hm hn hlt hent _ ih =>
    refine .bin ?_ hm hn hlt hent (ih (p' := p' + 1) fun k hk => ?_)
    · simpa only [Nat.add_zero] using (hs 0 (Nat.zero_lt_succ rem)).trans hw
    · simpa only [Nat.add_assoc, Nat.add_comm 1 k] using hs (k + 1) (Nat.succ_lt_succ hk)

public theorem coreWitnessInv_of_work_ext {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    {ws1 ws2 ext : List (BitVec 32)}
    (hcv : h'.cur_vars = h.cur_vars := by rfl)
    (hal : h'.arena_len = h.arena_len := by rfl)
    (hwl : h'.wlen = h.wlen := by rfl)
    (hdm : h'.dense_mode = h.dense_mode := by rfl)
    (hcl : h'.cur_level = h.cur_level := by rfl)
    (hte : h'.trail_end = h.trail_end := by rfl)
    (hinc : h'.inconsistent = h.inconsistent := by rfl) :
    CoreWitnessInv F0 F_cur h' { vs with work_stk1 := ws1, work_stk2 := ws2, extend_stk := ext } :=
  ⟨hcv ▸ hw.ext_sound, fun hi => hw.inconsistent_sound (hinc ▸ hi),
   hcv ▸ hal ▸ hw.arena, hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.watches,
   hcl ▸ hte ▸ hw.cur_level_le, hte ▸ hcv ▸ hw.trail_lits_lt,
   hte ▸ hw.trail_vars_nodup, hcv ▸ hw.vals_domain,
   hcv ▸ hw.vals_neg_iff, hte ▸ hw.trail_vals_true,
   hcv ▸ hte ▸ hw.vals_pos_on_trail, hcv ▸ hcl ▸ hw.vals_lvl_le,
   hte ▸ hw.dec_earliest, hcl ▸ hte ▸ hw.levels_inhabited,
   hcv ▸ hw.vals_level0_sound, hte ▸ hw.trail_pos_inv,
   hcv ▸ hw.vals_level0_rsn_none,
   hcl ▸ hte ▸ hw.frame_trail_lt, hcl ▸ hw.frame_trail_mono,
   hcl ▸ hw.frame_trail_before_lt, hte ▸ hcv ▸ hal ▸ hw.reason_inv,
   hte ▸ hw.reason_lit_mem, hal ▸ hw.srch_ok⟩

public theorem compactUnmapBinSliceOk_no_large {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {wstk : List (BitVec 32)} {nlit : Nat} :
    ∀ {p rem : Nat}, CompactUnmapBinSliceOk ncv inv F_cur wstk nlit p rem →
      ∀ j < rem, (wstk[p + j]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32
  | _, 0, .empty, j, hj => nomatch hj
  | p, _ + 1, .bin hp hmsb _ _ _ _, 0, _ => by
      simp only [Nat.add_zero, hp, Option.getD_some]; exact hmsb
  | p, _ + 1, .bin _ _ _ _ _ htail, j + 1, hj => by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
        compactUnmapBinSliceOk_no_large htail j (Nat.lt_of_succ_lt_succ hj)

public theorem denseWatchLargeOk_of_unmapBins {ncv : Nat} {inv : List (BitVec 32)}
    {F_cur : List (List Nat)} {old_cv : Nat} {h : FullHdr} {vs : ArrVals}
    (hbin : CompactUnmapBinsOk ncv inv F_cur old_cv h.wlen.toNat vs.watch_vec vs.watch_stk)
    (hcv : h.cur_vars.toNat = ncv) : DenseWatchLargeOk h vs :=
  Proofs.Dense.denseWatchLargeOk_of_no_large fun _ l hl =>
    Proofs.Dense.arenaWatchLargePairs_eq_nil_of_bin
      (compactUnmapBinSliceOk_no_large (hbin.slices l (hcv ▸ hl)))

private theorem bv32_bit21_or_pres_compact (w : BitVec 32) :
    ((w ||| 0x00200000#32) &&& 0x00080000#32) = (w &&& 0x00080000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00800000#32) = (w &&& 0x00800000#32) ∧
    ((w ||| 0x00200000#32) &&& 0x00200000#32) ≠ 0#32 := by
  have hdisj : ∀ mask : BitVec 32, (0x00200000#32 &&& mask) = 0#32 →
      ((w ||| 0x00200000#32) &&& mask) = (w &&& mask) := fun mask hm => by
    ext i hi
    have hi0 := congrArg (·[i]) hm
    simp only [BitVec.getElem_and, BitVec.getElem_zero] at hi0
    simp only [BitVec.getElem_and, BitVec.getElem_or]
    rw [Bool.and_or_distrib_right, hi0, Bool.or_false]
  have h21 : ((w ||| 0x00200000#32) &&& 0x00200000#32) ≠ 0#32 := by
    intro h0
    have := congrArg (·[21]) h0
    revert this
    simp [show (0x00200000#32 : BitVec 32)[21] = true from rfl]
  exact ⟨hdisj 0x00080000#32 (by decide), hdisj 0x00800000#32 (by decide), h21⟩

private theorem bv32_lt_highbit_compact (r : BitVec 32) :
    r.toNat < 0x80000000 ↔ (r &&& 0x80000000#32) = 0#32 := by
  constructor
  · intro hlt
    exact (bv32_lit_lo31_msb0 hlt).2.2
  · intro hand
    have h31 := congrArg (·[31]) hand
    simp only [BitVec.getElem_and, BitVec.getElem_zero,
      show (0x80000000#32 : BitVec 32)[31] = true from rfl, Bool.and_true] at h31
    have hr31 : r.toNat.testBit 31 = false := by
      simpa [BitVec.getElem_eq_testBit_toNat] using h31
    have hdiv0 : r.toNat / 2 ^ 31 = 0 := by
      rw [← Nat.shiftRight_eq_div_pow]
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_shiftRight, Nat.zero_testBit]
      cases i with
      | zero => simpa using hr31
      | succ k =>
        exact Nat.testBit_lt_two_pow
          (Nat.lt_of_lt_of_le r.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
    exact (Nat.div_eq_zero_iff_lt (by decide : 0 < 2 ^ 31)).mp hdiv0

private theorem arenaSetHdrBit21_preserves {F_cur : List (List Nat)} {cv alen : Nat}
    {ar : List (BitVec 32)} (halen : alen ≤ ar.length) (ha : ArenaClausesInv F_cur cv alen ar)
    {cref : Nat} (href : cref ∈ arenaClauseRefs ar alen) :
    let ar' := ar.set cref (arenaHdr ar cref ||| 0x00200000#32)
    ar'.length = ar.length ∧
    ArenaPermEq alen ar ar' ∧
    ArenaClausesInv F_cur cv alen ar' ∧
    (ArenaVarsNodup alen ar → ArenaVarsNodup alen ar') ∧
    (∀ ll, LastLearnedWf alen ar ll → LastLearnedWf alen ar' ll) ∧
    (Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar alen) ar →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' alen) ar') ∧
    (arenaHdr ar' cref &&& 0x00200000#32) ≠ 0#32 ∧
    (∀ r ∈ arenaClauseRefs ar alen, r ≠ cref → arenaHdr ar' r = arenaHdr ar r) := by
  intro ar'
  have hcref_wf := ha.refs_wf cref href
  have har_len : cref < ar.length := by omega
  have hget_cref : ar[cref]? = some (arenaHdr ar cref) := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem har_len, Option.getD_some]
  have ha_cref : ar'[cref]? = some (arenaHdr ar cref ||| 0x00200000#32) :=
    List.getElem?_set_self har_len
  have hbits := bv32_bit21_or_pres_compact (arenaHdr ar cref)
  have hne_out : ∀ r ∈ arenaClauseRefs ar alen, r ≠ cref →
      (r + 3 + arenaClauseSize ar r ≤ cref ∧ arenaNextOff ar alen r ≤ cref) ∨
      (cref + 3 ≤ arenaNextOff ar alen cref ∧ arenaNextOff ar alen cref ≤ r) := fun r hr hne => by
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inl ⟨by have := Proofs.Dense.arenaScanRefs_disjoint hr href hlt
                       have := (ha.refs_wf r hr).2.2.1; omega,
        Proofs.Dense.arenaScanRefs_disjoint hr href hlt⟩
    · exact Or.inr ⟨by omega, Proofs.Dense.arenaScanRefs_disjoint href hr hgt⟩
  have hnxt : ∀ r ∈ arenaClauseRefs ar alen, arenaNextOff ar' alen r = arenaNextOff ar alen r := by
    intro r hr; by_cases hrc : r = cref
    · subst r
      have h2eq : ar'[cref + 2]? = ar[cref + 2]? := List.getElem?_set_ne (by omega)
      have h1 : ¬ (cref + 3 > alen) := by omega
      have h2 : ¬ (cref + 3 + (ar[cref + 2]?.getD 0#32).toNat > alen) := by
        unfold arenaClauseSize at hcref_wf; omega
      unfold arenaNextOff
      simp only [h1, ↓reduceIte, h2eq, h2, ha_cref, Option.getD_some, hbits.2.1]
      rw [show arenaHdr ar cref = ar[cref]?.getD 0#32 from rfl]
      split
      · exact Proofs.Dense.arenaSkipShrk_congr fun i hi _ => List.getElem?_set_ne (by omega)
      · rfl
    · refine Proofs.Dense.arenaNextOff_congr_block (List.getElem?_set_ne (Ne.symm hrc)) ?_ ?_
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (ha.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
      · intro i _ _; rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · have := (ha.refs_wf r hr).2.2.1; exact List.getElem?_set_ne (by omega)
  have hrefs : arenaClauseRefs ar' alen = arenaClauseRefs ar alen :=
    Proofs.Dense.arenaClauseRefs_congr hnxt
  have hmeta : ∀ r ∈ arenaClauseRefs ar alen,
      arenaClauseSize ar' r = arenaClauseSize ar r ∧
      arenaClauseGarb ar' r = arenaClauseGarb ar r ∧
      arenaClauseLits ar' r = arenaClauseLits ar r ∧
      ar'[r + 1]? = ar[r + 1]? ∧ ar'[r + 2]? = ar[r + 2]? := fun r hr => by
    have hsz : arenaClauseSize ar' r = arenaClauseSize ar r := by
      unfold arenaClauseSize; dsimp only [ar']
      by_cases hrc : r = cref
      · subst r; rw [List.getElem?_set_ne (by omega)]
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (ha.refs_wf r hr).2.1; rw [List.getElem?_set_ne (by omega)]
        · rw [List.getElem?_set_ne (by omega)]
    have hbd1 : r + 3 + arenaClauseSize ar r ≤ ar.length := by
      have := (ha.refs_wf r hr).2.2.1; have := (ha.refs_wf r hr).2.2.2.1; omega
    have hbd2 : r + 3 + arenaClauseSize ar' r ≤ ar'.length := by
      rw [hsz, List.length_set]; exact hbd1
    have hlits : arenaClauseLits ar' r = arenaClauseLits ar r := by
      refine Proofs.Dense.arenaClauseLits_eq_of_hold hbd1 hbd2 hsz fun j _ => ?_
      dsimp only [ar']
      by_cases hrc : r = cref
      · subst r; exact List.getElem?_set_ne (by omega)
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
    have hgb : arenaClauseGarb ar' r = arenaClauseGarb ar r := by
      unfold arenaClauseGarb arenaHdr; dsimp only [ar']
      by_cases hrc : r = cref
      · subst r; rw [ha_cref, Option.getD_some, hbits.1]; rfl
      · rw [List.getElem?_set_ne (Ne.symm hrc)]
    have h1eq : ar'[r + 1]? = ar[r + 1]? := by
      dsimp only [ar']
      by_cases hrc : r = cref
      · subst r; exact List.getElem?_set_ne (by omega)
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (ha.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
    have h2eq : ar'[r + 2]? = ar[r + 2]? := by
      dsimp only [ar']
      by_cases hrc : r = cref
      · subst r; exact List.getElem?_set_ne (by omega)
      · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
        · have := (ha.refs_wf r hr).2.1; exact List.getElem?_set_ne (by omega)
        · exact List.getElem?_set_ne (by omega)
    exact ⟨hsz, hgb, hlits, h1eq, h2eq⟩
  have hperm : ArenaPermEq alen ar ar' :=
    ⟨hrefs, fun r hr => ⟨(hmeta r hr).1, (hmeta r hr).2.1,
      by rw [(hmeta r hr).2.2.1]⟩⟩
  have ha' : ArenaClausesInv F_cur cv alen ar' := by
    refine ⟨ha.len_ok, ?_, ?_, ?_, ?_⟩
    · intro r hr; rw [hrefs] at hr; have hwf := ha.refs_wf r hr
      rw [hnxt r hr, (hmeta r hr).1]; exact hwf
    · intro r hr hsh; rw [hrefs] at hr
      have hsh0 : (arenaHdr ar r &&& 0x00800000#32) ≠ 0#32 := by
        by_cases hrc : r = cref
        · subst r; unfold arenaHdr at hsh ⊢
          simpa [ha_cref, hget_cref, hbits.2.1] using hsh
        · unfold arenaHdr at hsh ⊢; simpa [ar', List.getElem?_set_ne (Ne.symm hrc)] using hsh
      obtain ⟨t, ht1, ht2, hsent⟩ := ha.shrk_term r hr hsh0
      have hget_r : ar[r]? = some (arenaHdr ar r) := by
        have hr3 := (ha.refs_wf r hr).1
        unfold arenaHdr; rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
      obtain ⟨t0, ht0_lo, _, _, ht0_sent⟩ := Proofs.Dense.arenaNextOff_hits_sentinel
        (ha.refs_wf r hr).1 (by rw [hget_r, Option.getD_some]; exact hsh0) ht1 ht2 hsent
      have ht0_ne : t0 ≠ cref := by
        by_cases hrc : r = cref
        · subst r; have := (ha.refs_wf cref hr).2.1; omega
        · rcases hne_out r hr hrc with ⟨_, _⟩ | ⟨_, _⟩
          · omega
          · have := (ha.refs_wf r hr).2.1; omega
      refine ⟨t0, by rw [(hmeta r hr).1]; exact ht0_lo,
        by have := (ha.refs_wf r hr).2.2.2.1; omega, ?_⟩
      dsimp only [ar']; rw [List.getElem?_set_ne ht0_ne.symm]; exact ht0_sent
    · intro r hr hng l hl; rw [hrefs] at hr
      rw [(hmeta r hr).2.1] at hng; rw [(hmeta r hr).2.2.1] at hl
      exact ha.lits_lt r hr hng l hl
    · intro r hr hng; rw [hrefs] at hr
      rw [(hmeta r hr).2.1] at hng; rw [(hmeta r hr).2.2.1]
      exact ha.entails r hr hng
  refine ⟨List.length_set .., hperm, ha', fun hnd r hr hng => ?_, fun ll hll i hi => ?_,
    fun hsrch r hr hng => ?_, ?_, fun r _ hne => ?_⟩
  · rw [hrefs] at hr; rw [(hmeta r hr).2.1] at hng; rw [(hmeta r hr).2.2.1]
    exact hnd r hr hng
  · rw [hrefs]; exact hll i hi
  · rw [hrefs] at hr
    have hng0 : ((ar[r]?.getD 0#32 &&& 0x00080000#32) != 0#32) = false := by
      have := (hmeta r hr).2.1; unfold arenaClauseGarb arenaHdr at this; rw [← this]; exact hng
    obtain ⟨h2, hlt⟩ := hsrch r hr hng0
    rw [(hmeta r hr).2.2.2.1, (hmeta r hr).2.2.2.2]; exact ⟨h2, hlt⟩
  · unfold arenaHdr; rw [ha_cref, Option.getD_some]; exact hbits.2.2
  · unfold arenaHdr; dsimp only [ar']; rw [List.getElem?_set_ne (Ne.symm hne)]

private theorem watchesInv_of_arenaPermEq {F_cur : List (List Nat)} {cv alen wlen : Nat}
    {ar ar' wvec wstk : List (BitVec 32)} (hperm : ArenaPermEq alen ar ar')
    (hwat : WatchesInv F_cur cv alen wlen ar wvec wstk) :
    WatchesInv F_cur cv alen wlen ar' wvec wstk :=
  ⟨hwat.1, fun l hl =>
    Proofs.Dense.watchSliceOk_mono (CNF.entails_refl _) (Nat.le_refl _)
      (fun _r hr => hperm.1 ▸ hr) (fun _ _ => rfl) (hwat.2 l hl)⟩

private theorem arenaPermEq_trans_compact {alen : Nat} {a b c : List (BitVec 32)}
    (hab : ArenaPermEq alen a b) (hbc : ArenaPermEq alen b c) : ArenaPermEq alen a c :=
  ⟨hbc.1.trans hab.1, fun r hr =>
    let hb := hab.2 r hr
    let hc := hbc.2 r (hab.1 ▸ hr)
    ⟨hc.1.trans hb.1, hc.2.1.trans hb.2.1, hc.2.2.trans hb.2.2⟩⟩

private theorem markReasonsLoop_preserves_compact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) (i0 : Nat) :
    ∀ (n i : Nat) (arL : List (BitVec 32)),
      i + n ≤ h.trail_end.toNat →
      arL.length = vs.arena.length →
      ArenaPermEq h.arena_len.toNat vs.arena arL →
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat arL →
      ArenaVarsNodup h.arena_len.toNat arL →
      LastLearnedWf h.arena_len.toNat arL vs.last_learned →
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs arL h.arena_len.toNat) arL →
      (∀ idx, i0 ≤ idx → idx < i →
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        0 < (vs.level[v]?.getD 0#32).toNat →
        let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
        r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
        (arenaHdr arL r0.toNat &&& 0x00200000#32) ≠ 0#32) →
      let ar' := Spec.Collect.markReasonsLoop true h.cur_vars.toNat h.arena_len.toNat
        vs.trail vs.level vs.reason n i arL
      ar'.length = vs.arena.length ∧
      ArenaPermEq h.arena_len.toNat vs.arena ar' ∧
      ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat ar' ∧
      ArenaVarsNodup h.arena_len.toNat ar' ∧
      LastLearnedWf h.arena_len.toNat ar' vs.last_learned ∧
      Spec.Arena.arenaLargeSrchOk (arenaClauseRefs ar' h.arena_len.toNat) ar' ∧
      (∀ idx, i0 ≤ idx → idx < i + n →
        let v := (vs.trail[idx]?.getD 0#32).toNat / 2
        0 < (vs.level[v]?.getD 0#32).toNat →
        let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
        r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
        (arenaHdr ar' r0.toNat &&& 0x00200000#32) ≠ 0#32)
  | 0, i, arL, _, hlenL, hpermL, haL, hndL, hllL, hsrchL, hmkL =>
      ⟨hlenL, hpermL, haL, hndL, hllL, hsrchL, hmkL⟩
  | n + 1, i, arL, hle, hlenL, hpermL, haL, hndL, hllL, hsrchL, hmkL => by
      dsimp only [Spec.Collect.markReasonsLoop, Spec.Collect.markReasonOne]
      let trl_i := vs.trail[i]?.getD 0#32
      let vNat := trl_i.toNat / 2
      have hv_shr : (trl_i >>> 1#32).toNat = vNat := by
        simp [vNat, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      have hv_lt : vNat < h.cur_vars.toNat := by
        have := hw.trail_lits_lt i (by omega)
        change trl_i.toNat < 2 * h.cur_vars.toNat at this; omega
      rw [hv_shr, decide_eq_true hv_lt, Bool.true_and]
      by_cases hlvl : 0 < (vs.level[vNat]?.getD 0#32).toNat
      · rw [decide_eq_true hlvl]; simp only [↓reduceIte]
        let r32 := vs.reason[vNat]?.getD 0xFFFFFFFF#32
        by_cases hr_lt : r32.toNat < 0x80000000
        · have hr_ne : r32 ≠ 0xFFFFFFFF#32 := fun h0 => by
            have := congrArg BitVec.toNat h0; simp at this; omega
          have hr_lg : (r32 &&& 0x80000000#32) = 0#32 := (bv32_lt_highbit_compact r32).mp hr_lt
          have hri := hw.reason_inv i (by omega) hr_ne
          dsimp only at hri
          have hnotb : ¬ (vs.reason[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
              0x80000000#32) ≠ 0#32 := fun h0 => h0 hr_lg
          simp only [eq_false hnotb, ite_false] at hri
          have hr_in : r32.toNat ∈ arenaClauseRefs arL h.arena_len.toNat := hpermL.1 ▸ hri.1
          have hr_wf := haL.refs_wf r32.toNat hr_in
          have hr_3 : r32.toNat + 3 ≤ h.arena_len.toNat := hr_wf.1
          rw [decide_eq_true hr_lt, decide_eq_true hr_3, Bool.true_and]; simp only [↓reduceIte]
          obtain ⟨hlen1, hperm1, ha1, hnd1, hll1, hsrch1, hmk_self, hmk_oth⟩ :=
            arenaSetHdrBit21_preserves (hlenL ▸ halen) haL hr_in
          have hrec := markReasonsLoop_preserves_compact hw halen hnd hll i0 n (i + 1)
            (arL.set r32.toNat (arenaHdr arL r32.toNat ||| 0x00200000#32)) (by omega)
            (hlen1.trans hlenL) (arenaPermEq_trans_compact hpermL hperm1) ha1 (hnd1 hndL)
            (hll1 vs.last_learned hllL) (hsrch1 hsrchL) fun idx hi0 hidx hp hn hl => by
              by_cases hsame : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                  0xFFFFFFFF#32).toNat = r32.toNat
              · rw [hsame]; exact hmk_self
              · have hne_idx : idx ≠ i := fun h0 => by subst h0; exact absurd rfl hsame
                have hr_idx_in : (vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                    0xFFFFFFFF#32).toNat ∈ arenaClauseRefs arL h.arena_len.toNat := by
                  have := hw.reason_inv idx (by omega) hn
                  dsimp only at this
                  have hnb' : ¬ ((vs.reason[(vs.trail[idx]?.getD 0#32).toNat / 2]?.getD
                      0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) := fun h0 => h0 hl
                  simp only [eq_false hnb', ite_false] at this
                  exact hpermL.1 ▸ this.1
                rw [hmk_oth _ hr_idx_in hsame]
                exact hmkL idx hi0 (by omega) hp hn hl
          dsimp only [r32, arenaHdr] at hrec
          exact ⟨hrec.1, hrec.2.1, hrec.2.2.1, hrec.2.2.2.1, hrec.2.2.2.2.1, hrec.2.2.2.2.2.1,
            fun idx hi0 hidx => hrec.2.2.2.2.2.2 idx hi0 (by omega)⟩
        · rw [decide_eq_false hr_lt, Bool.false_and]; simp only [Bool.false_eq_true, ↓reduceIte]
          have hrec := markReasonsLoop_preserves_compact hw halen hnd hll i0 n (i + 1) arL
            (by omega) hlenL hpermL haL hndL hllL hsrchL fun idx hi0 hidx hp hn hl => by
              have hne_idx : idx ≠ i := fun h0 => by
                subst h0; exact absurd ((bv32_lt_highbit_compact r32).mpr hl) hr_lt
              exact hmkL idx hi0 (by omega) hp hn hl
          simpa [Nat.add_assoc, Nat.add_comm 1 n] using hrec
      · rw [decide_eq_false hlvl]; simp only [Bool.false_eq_true, ↓reduceIte]
        have hrec := markReasonsLoop_preserves_compact hw halen hnd hll i0 n (i + 1) arL
          (by omega) hlenL hpermL haL hndL hllL hsrchL fun idx hi0 hidx hp hn hl => by
            have hne_idx : idx ≠ i := fun h0 => by subst h0; exact absurd hp hlvl
            exact hmkL idx hi0 (by omega) hp hn hl
        simpa [Nat.add_assoc, Nat.add_comm 1 n] using hrec

public theorem markReasonsEff_preserves_compact {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs) (hdm : h.dense_mode = 0#64)
    (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hnd : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned) :
    let ar' := Spec.Collect.markReasonsEff true h vs.trail vs.level vs.reason vs.frame_trail
      vs.arena
    let vs' := { vs with arena := ar' }
    ar'.length = vs.arena.length ∧
    ArenaPermEq h.arena_len.toNat vs.arena ar' ∧
    CoreWitnessInv F0 F_cur h vs' ∧
    ArenaVarsNodup h.arena_len.toNat ar' ∧
    LastLearnedWf h.arena_len.toNat ar' vs.last_learned ∧
    (∀ idx < h.trail_end.toNat,
      let v := (vs.trail[idx]?.getD 0#32).toNat / 2
      0 < (vs.level[v]?.getD 0#32).toNat →
      let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
      r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
      (arenaHdr ar' r0.toNat &&& 0x00200000#32) ≠ 0#32) := by
  intro ar' vs'
  by_cases hcl0 : h.cur_level = 0#64
  · have har_eq : ar' = vs.arena := by
      dsimp only [ar']; unfold Spec.Collect.markReasonsEff; rw [beq_iff_eq.mpr hcl0]; rfl
    have hvs_eq : vs' = vs := by dsimp only [vs']; rw [har_eq]
    refine ⟨by rw [har_eq], har_eq ▸ ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩,
      hvs_eq ▸ hw, har_eq ▸ hnd, har_eq ▸ hll, fun idx hidx hp => ?_⟩
    have hle := hw.lvl_le idx hidx
    rw [hcl0] at hle
    have : (0#64 : BitVec 64).toNat = 0 := rfl
    omega
  · have hcl_pos : 0 < h.cur_level.toNat :=
      Nat.zero_lt_of_ne_zero fun h0 => hcl0 (BitVec.eq_of_toNat_eq h0)
    have hbeq : (h.cur_level == 0#64) = false := beq_false_of_ne hcl0
    have har_eq : ar' = Spec.Collect.markReasonsLoop true h.cur_vars.toNat h.arena_len.toNat
        vs.trail vs.level vs.reason (h.trail_end.toNat - (vs.frame_trail[1]?.getD 0#32).toNat)
        (vs.frame_trail[1]?.getD 0#32).toNat vs.arena := by
      dsimp only [ar']; unfold Spec.Collect.markReasonsEff; rw [hbeq]; rfl
    have hi0_le : (vs.frame_trail[1]?.getD 0#32).toNat ≤ h.trail_end.toNat :=
      hw.frame_trail_lt 1 (by omega)
    have hwat_w : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        vs.arena vs.watch_vec vs.watch_stk := by
      have hw0 := hw.watches; simp only [ModeWatchesInv, hdm, ↓reduceIte] at hw0; exact hw0
    have hperm0 : ArenaPermEq h.arena_len.toNat vs.arena vs.arena :=
      ⟨rfl, fun _ _ => ⟨rfl, rfl, .refl _⟩⟩
    obtain ⟨hlen', hperm', ha', hnd', hll', hsrch', hmk'⟩ :=
      markReasonsLoop_preserves_compact hw halen hnd hll (vs.frame_trail[1]?.getD 0#32).toNat
        (h.trail_end.toNat - (vs.frame_trail[1]?.getD 0#32).toNat)
        (vs.frame_trail[1]?.getD 0#32).toNat vs.arena (by omega) rfl hperm0
        hw.arena hnd hll hw.srch_ok fun idx hi0 hidx => by omega
    rw [← har_eq] at hlen' hperm' ha' hnd' hll' hsrch' hmk'
    rw [Nat.add_sub_cancel' hi0_le] at hmk'
    have hwat' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
        h.dense_mode ar' vs.watch_vec vs.watch_stk := by
      simp only [ModeWatchesInv, hdm, ↓reduceIte]
      exact watchesInv_of_arenaPermEq hperm' hwat_w
    have hw' : CoreWitnessInv F0 F_cur h vs' :=
      coreWitnessInv_rewatch_arena hw ha' hwat' hsrch' hperm' rfl rfl rfl rfl rfl
        rfl rfl rfl rfl rfl rfl
    refine ⟨hlen', hperm', hw', hnd', hll', fun idx hidx hp hn hl => ?_⟩
    by_cases hi0 : (vs.frame_trail[1]?.getD 0#32).toNat ≤ idx
    · exact hmk' idx hi0 hidx hp hn hl
    · have hlt := hw.frame_trail_before_lt 1 (Nat.le_refl 1) (by omega) idx (by omega)
      omega

public structure PosLevelGuardOk (h : FullHdr) (ncv : BitVec 64) (vs : ArrVals) :
    Prop where
  fdec_ok : ∀ L, 1 ≤ L → L ≤ h.cur_level.toNat →
    let dv := (vs.frame_dec[L]?.getD 0#32).toNat / 2
    dv < h.cur_vars.toNat ∧ (vs.work_stk1[dv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat
  trail_ok : ∀ i < h.trail_end.toNat,
    let v := (vs.trail[i]?.getD 0#32).toNat / 2
    v < h.cur_vars.toNat ∧ 0 < (vs.level[v]?.getD 0#32).toNat ∧
    (vs.work_stk1[v]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat ∧
    let r0 := vs.reason[v]?.getD 0xFFFFFFFF#32
    r0 = 0xFFFFFFFF#32 ∨
    ((r0 &&& 0x80000000#32) ≠ 0#32 ∧
      let ov2 := (r0 &&& 0x7FFFFFFF#32).toNat / 2
      ov2 < h.cur_vars.toNat ∧ 0 < (vs.level[ov2]?.getD 0#32).toNat ∧
      (vs.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat) ∨
    ((r0 &&& 0x80000000#32) = 0#32 ∧
      r0.toNat + 3 ≤ h.arena_len.toNat ∧
      let sz := (vs.arena[r0.toNat + 2]?.getD 0#32).toNat
      r0.toNat + 3 + sz ≤ h.arena_len.toNat ∧
      (∀ j < sz,
        let qv := (vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2
        qv < h.cur_vars.toNat ∧
        (0 < (vs.level[qv]?.getD 0#32).toNat →
          (vs.work_stk1[qv]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat)) ∧
      2 ≤ ((List.range sz).filter fun j =>
        0 < (vs.level[(vs.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat).length)

private theorem arenaClauseLits_eq_map_range {ar : List (BitVec 32)} {cref : Nat}
    (hle : cref + 3 + arenaClauseSize ar cref ≤ ar.length) :
    arenaClauseLits ar cref =
      (List.range (arenaClauseSize ar cref)).map fun j => (ar[cref + 3 + j]?.getD 0#32).toNat := by
  unfold arenaClauseLits
  apply List.ext_getElem
  · simp [Nat.min_eq_left (by omega : arenaClauseSize ar cref ≤ ar.length - (cref + 3))]
  · intro i hi1 hi2
    have hi : i < arenaClauseSize ar cref := by simp at hi2; exact hi2
    have hlt : cref + 3 + i < ar.length := by omega
    simp only [List.getElem_map, List.getElem_take, List.getElem_drop, List.getElem_range]
    rw [List.getElem?_eq_getElem hlt, Option.getD_some]

private theorem nodup_subset_length_le :
    ∀ (L M : List Nat), L.Nodup → (∀ x ∈ L, x ∈ M) → L.length ≤ M.length
  | [], _, _, _ => Nat.zero_le _
  | a :: as, M, hnd, hsub => by
      have ha_M : a ∈ M := hsub a List.mem_cons_self
      have hnot : a ∉ as := (List.nodup_cons.mp hnd).1
      have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
      have ih := nodup_subset_length_le as (M.erase a) hnd_as fun x hx =>
        (List.mem_erase_of_ne (fun h0 => by subst h0; exact hnot hx)).mpr (hsub x (.tail _ hx))
      have hlen_er := List.length_erase_of_mem ha_M
      have hpos : 0 < M.length := List.length_pos_of_mem ha_M
      simp only [List.length_cons]; omega

private theorem nodup_lt_length_le {n : Nat} {L : List Nat} (hnd : L.Nodup)
    (hlt : ∀ x ∈ L, x < n) : L.length ≤ n := by
  simpa only [List.length_range] using
    nodup_subset_length_le L (List.range n) hnd fun x hx => List.mem_range.mpr (hlt x hx)

private theorem nat_list_map_nodup {f : Nat → Nat} :
    ∀ (L : List Nat), L.Nodup → (∀ i ∈ L, ∀ j ∈ L, f i = f j → i = j) → (L.map f).Nodup
  | [], _, _ => List.nodup_nil
  | a :: as, hnd, hinj => by
      have hnot : a ∉ as := (List.nodup_cons.mp hnd).1
      have hnd_as : as.Nodup := (List.nodup_cons.mp hnd).2
      refine List.nodup_cons.mpr ⟨fun hmem => ?_, nat_list_map_nodup as hnd_as fun i hi j hj =>
        hinj i (.tail _ hi) j (.tail _ hj)⟩
      rcases List.mem_map.mp hmem with ⟨x, hx, hfx⟩
      have heq := hinj x (.tail _ hx) a List.mem_cons_self hfx
      subst heq; exact hnot hx

public theorem compactTrailEnd_le_ncv {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {ncv : BitVec 64} {vs : ArrVals}
    (hw : CoreWitnessInv F0 F_cur h vs)
    (hbij : CompactBijOk h.cur_vars.toNat ncv.toNat vs.values vs.work_stk1 vs.work_stk2)
    (hg : PosLevelGuardOk h ncv vs) :
    h.trail_end.toNat ≤ ncv.toNat := by
  let f : Nat → Nat := fun i =>
    (vs.work_stk1[(vs.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  let L := (List.range h.trail_end.toNat).map f
  have hnd_L : L.Nodup := by
    refine nat_list_map_nodup (List.range h.trail_end.toNat) List.nodup_range
      fun i hi j hj heq => ?_
    have hi' : i < h.trail_end.toNat := List.mem_range.mp hi
    have hj' : j < h.trail_end.toNat := List.mem_range.mp hj
    have hti := hg.trail_ok i hi'
    have htj := hg.trail_ok j hj'
    let vi := (vs.trail[i]?.getD 0#32).toNat / 2
    let vj := (vs.trail[j]?.getD 0#32).toNat / 2
    have hne_i : vs.work_stk1[vi]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun h0 => by
      have hlt := hti.2.2.1; change (vs.work_stk1[vi]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat at hlt
      rw [h0] at hlt
      have := hbij.ncv_le; have := hbij.old_cv_lt
      have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
      omega
    have hne_j : vs.work_stk1[vj]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := fun h0 => by
      have hlt := htj.2.2.1; change (vs.work_stk1[vj]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat at hlt
      rw [h0] at hlt
      have := hbij.ncv_le; have := hbij.old_cv_lt
      have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
      omega
    rcases hbij.map_ok vi hti.1 with hbad | ⟨nvi, hnvi, _, hmi, hivi⟩
    · exact absurd (by simp [hbad]) hne_i
    rcases hbij.map_ok vj htj.1 with hbad | ⟨nvj, hnvj, _, hmj, hivj⟩
    · exact absurd (by simp [hbad]) hne_j
    have hfeq : nvi = nvj := by
      have h1 : f i = nvi := by
        dsimp only [f, vi]; rw [hmi, Option.getD_some, bv32_ofNat_toNat (by omega)]
      have h2 : f j = nvj := by
        dsimp only [f, vj]; rw [hmj, Option.getD_some, bv32_ofNat_toNat (by omega)]
      omega
    have h32_i : vi < 2 ^ 32 := by have := hbij.old_cv_lt; omega
    have h32_j : vj < 2 ^ 32 := by have := hbij.old_cv_lt; omega
    have hveq : vi = vj := by
      have h1 := hivi; rw [hfeq, hivj] at h1
      have h2 := congrArg (fun o => (o.getD 0#32).toNat) h1
      simp only [Option.getD_some, bv32_ofNat_toNat h32_i, bv32_ofNat_toNat h32_j] at h2
      exact h2.symm
    exact hw.trail_vars_nodup i j hi' hj' hveq
  have hlt_L : ∀ x ∈ L, x < ncv.toNat := by
    intro x hx
    rcases List.mem_map.mp hx with ⟨i, hi, rfl⟩
    exact (hg.trail_ok i (List.mem_range.mp hi)).2.2.1
  have hlen := nodup_lt_length_le hnd_L hlt_L
  simp only [L, List.length_map, List.length_range] at hlen
  exact hlen

public theorem compactReasonPre_of_guard {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h3 : FullHdr} {ncv : BitVec 64} {vs3 : ArrVals} {ar3m : List (BitVec 32)}
    (hw3 : CoreWitnessInv F0 F_cur h3 vs3)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij : CompactBijOk h3.cur_vars.toNat ncv.toNat vs3.values vs3.work_stk1 vs3.work_stk2)
    (hmx_lt : h3.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h3.cur_vars.toNat ≤ h3.max_vars.toNat)
    (halen : h3.arena_len.toNat ≤ vs3.arena.length)
    (hperm : ArenaPermEq h3.arena_len.toNat vs3.arena ar3m)
    (hmk : ∀ idx < h3.trail_end.toNat,
      let v := (vs3.trail[idx]?.getD 0#32).toNat / 2
      0 < (vs3.level[v]?.getD 0#32).toNat →
      let r0 := vs3.reason[v]?.getD 0xFFFFFFFF#32
      r0 ≠ 0xFFFFFFFF#32 → (r0 &&& 0x80000000#32) = 0#32 →
      (arenaHdr ar3m r0.toNat &&& 0x00200000#32) ≠ 0#32)
    (hguard : 0 < h3.cur_level.toNat → PosLevelGuardOk h3 ncv vs3) :
    CompactReasonPre h3.cur_vars.toNat h3.arena_len.toNat ar3m
      vs3.values vs3.level vs3.reason vs3.work_stk1 := by
  intro v hv s hs p r0 hv1 hlvl hr0_ne hr0_lg
  obtain ⟨idx, hidx, htrl⟩ := hw3.vals_pos_on_trail p (by omega) hv1 (by
    change 0 < (vs3.level[p / 2]?.getD 0#32).toNat
    rw [show p / 2 = v from by omega]; exact hlvl)
  have hcl_pos : 0 < h3.cur_level.toNat :=
    Nat.lt_of_lt_of_le (by rw [show p / 2 = v from by omega] at *; exact hlvl)
      (hw3.vals_lvl_le p (by omega) hv1)
  have hg := hguard hcl_pos
  have htok := hg.trail_ok idx hidx
  have hv_eq : (vs3.trail[idx]?.getD 0#32).toNat / 2 = v := by omega
  have hpx_lt : p ^^^ 1 < 2 * h3.cur_vars.toNat := by
    have : (p ^^^ 1) / 2 = p / 2 := Common.nat_xor1_div2 p
    omega
  have hneg1 : vs3.values[p ^^^ 1]?.getD 0#8 = 0xFF#8 :=
    (hw3.vals_neg_iff (p ^^^ 1) hpx_lt).mpr (by rw [Common.nat_xor1_xor1]; exact hv1)
  have hws1_ne : vs3.work_stk1[v]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
    have hlt := htok.2.2.1
    change (vs3.work_stk1[(vs3.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat <
      ncv.toNat at hlt
    rw [hv_eq] at hlt
    have hnc := hbij.ncv_le
    unfold dimacsBound at hmx_lt
    intro h0; have := congrArg BitVec.toNat h0; simp at this; omega
  have hri := hw3m.reason_inv idx hidx (by dsimp only; rw [hv_eq]; exact hr0_ne)
  dsimp only at hri
  have hnb : ¬ ((vs3.reason[(vs3.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
      0x80000000#32) ≠ 0#32) := by rw [hv_eq]; exact fun h0 => h0 hr0_lg
  simp only [eq_false hnb, ite_false] at hri
  rw [hv_eq] at hri
  have hr0_in : r0.toNat ∈ arenaClauseRefs ar3m h3.arena_len.toNat := hri.1
  have hr0_ng : arenaClauseGarb ar3m r0.toNat = false := hri.2.1
  have hp_in : p ∈ arenaClauseLits ar3m r0.toNat := by
    have hmem := hw3m.reason_lit_mem idx hidx (by dsimp only; rw [hv_eq]; exact hr0_ne)
      (by dsimp only; rw [hv_eq]; exact hr0_lg)
    dsimp only at hmem; rw [hv_eq, htrl] at hmem; exact hmem
  have hmk1 : (arenaHdr ar3m r0.toNat &&& 0x00200000#32) ≠ 0#32 := by
    have h0 := hmk idx hidx
    dsimp only at h0; rw [hv_eq] at h0
    exact h0 hlvl hr0_ne hr0_lg
  have hg_ar := htok.2.2.2
  dsimp only at hg_ar
  rw [hv_eq] at hg_ar
  rcases hg_ar with h0 | ⟨hbin, _⟩ | ⟨_, hr0_3, hr0_end, hj_ok, hcnt⟩
  · exact absurd h0 hr0_ne
  · exact absurd hr0_lg hbin
  have hr0_in3 : r0.toNat ∈ arenaClauseRefs vs3.arena h3.arena_len.toNat := hperm.1 ▸ hr0_in
  have hperm_lits := (hperm.2 r0.toNat hr0_in3).2.2
  have hsz_eq :
      arenaClauseSize vs3.arena r0.toNat = (vs3.arena[r0.toNat + 2]?.getD 0#32).toNat := rfl
  have hle_len : r0.toNat + 3 + arenaClauseSize vs3.arena r0.toNat ≤ vs3.arena.length := by
    rw [hsz_eq]; exact Nat.le_trans hr0_end halen
  have hlits3 := arenaClauseLits_eq_map_range hle_len
  have hq_inv : ∀ q ∈ arenaClauseLits ar3m r0.toNat, q ≠ p →
      vs3.values[q]?.getD 0#8 = 0xFF#8 ∧
      ((vs3.level[q / 2]?.getD 0#32).toNat = 0 ∨
        vs3.work_stk1[q / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧ q / 2 < h3.cur_vars.toNat) := by
    intro q hq_mem hq_ne
    have hq_mem3 : q ∈ arenaClauseLits vs3.arena r0.toNat :=
      (List.Perm.mem_iff hperm_lits).mp hq_mem
    rw [hlits3] at hq_mem3
    rcases List.mem_map.mp hq_mem3 with ⟨j, hj, rfl⟩
    have hj_sz : j < (vs3.arena[r0.toNat + 2]?.getD 0#32).toNat := List.mem_range.mp hj
    have hj_b := hj_ok j hj_sz
    have hq_neg :
        vs3.values[(vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat]?.getD 0#8 = 0xFF#8 := by
      rcases hri.2.2 _ hq_mem with hqp | ⟨_, hvf⟩ | ⟨k, hk, htk, _⟩
      · exact absurd (htrl ▸ hqp) hq_ne
      · exact hvf
      · have hk_lt : k < h3.trail_end.toNat := Nat.lt_trans hk hidx
        have htk1 := hw3m.trail_vals_true k hk_lt
        change vs3.values[(vs3.trail[k]?.getD 0#32).toNat]?.getD 0#8 = 1#8 at htk1
        rw [htk] at htk1
        have hq_lt2 : (vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat < 2 * h3.cur_vars.toNat :=
          Nat.lt_of_lt_of_le (Nat.div_lt_iff_lt_mul (by decide) |>.mp hj_b.1)
            (Nat.le_of_eq (Nat.mul_comm _ _))
        exact (hw3.vals_neg_iff _ hq_lt2).mpr (by exact htk1)
    refine ⟨hq_neg, ?_⟩
    by_cases hql :
        (vs3.level[(vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0
    · exact Or.inl hql
    · right
      have hws_lt := hj_b.2 (Nat.zero_lt_of_ne_zero hql)
      have hnc := hbij.ncv_le
      unfold dimacsBound at hmx_lt
      have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
      exact ⟨fun h0 => by
        change (vs3.work_stk1[(vs3.arena[r0.toNat + 3 + j]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat < ncv.toNat at hws_lt
        rw [h0, hff] at hws_lt; omega, hj_b.1⟩
  have hcnt' : 2 ≤ (arenaClauseLits ar3m r0.toNat).countP
      (fun q => decide (0 < (vs3.level[q / 2]?.getD 0#32).toNat)) := by
    have hcp := List.Perm.countP_eq
      (fun q => decide (0 < (vs3.level[q / 2]?.getD 0#32).toNat)) hperm_lits
    rw [hcp, hlits3, List.countP_map, List.countP_eq_length_filter]
    exact hcnt
  exact ⟨hneg1, hws1_ne, hr0_in, hr0_ng, hmk1, hp_in, hq_inv, hcnt'⟩

public theorem two_mul_xor1_c (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  have hd : ((2 * k) ^^^ 1) / 2 = k := by
    rw [Common.nat_xor1_div2 (2 * k)]; omega
  have hm : ((2 * k) ^^^ 1) % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one ((2 * k) ^^^ 1) with h0 | h1
    · exfalso
      have htb : ((2 * k) ^^^ 1).testBit 0 = true := by
        simp [Nat.testBit_zero]
      rw [Nat.testBit_zero] at htb
      simp [h0] at htb
    · exact h1
  omega

public theorem two_mul_add1_xor1_c (k : Nat) : (2 * k + 1) ^^^ 1 = 2 * k := by
  rw [← two_mul_xor1_c k, Common.nat_xor1_xor1]

private theorem compactTrailWitness_dec_earliest {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h7 : FullHdr} {ncv al6 : BitVec 64}
    {vs1 vs2 vs6 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hg : PosLevelGuardOk h1 ncv vs2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hmx_lt : h1.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (h2_trl : vs2.trail = vs1.trail) (h2_lvl : vs2.level = vs1.level)
    (h2_rsn : vs2.reason = vs1.reason)
    (h7_te : h7.trail_end = h1.trail_end)
    (h6_lvl : vs6.level = vs1.level) (h6_vals : vs6.values = vs1.values)
    (h6_rsn : vs6.reason = rsns6)
    (h6_ws1 : vs6.work_stk1 = vs2.work_stk1) (h6_ws2 : vs6.work_stk2 = vs2.work_stk2)
    (hrsn7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      let vp := vs6.values[2 * ov]?.getD 0#8
      let rv := vs6.reason[ov]?.getD 0xFFFFFFFF#32
      vs7.reason[nv]? = some
        (if vp = 0#8 ∨ vs6.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
         else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
           let ot := rv &&& 0x7FFFFFFF#32
           let ov2 := ot.toNat / 2
           if ov2 < h1.cur_vars.toNat ∧
               (vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
             (((vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
               (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
           else 0xFFFFFFFF#32
         else rv))
    (hmap_bij : ∀ ov < h1.cur_vars.toNat,
      (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat →
      let nv := (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat
      nv < ncv.toNat ∧
      vs2.work_stk1[ov]? = some (BitVec.ofNat 32 nv) ∧
      vs2.work_stk2[nv]? = some (BitVec.ofNat 32 ov))
    (htrl_i : ∀ i < h1.trail_end.toNat,
      let tl := (vs1.trail[i]?.getD 0#32).toNat
      let v_old := tl / 2
      let mv := (vs2.work_stk1[v_old]?.getD 0xFFFFFFFF#32).toNat
      v_old < h1.cur_vars.toNat ∧ 0 < (vs1.level[v_old]?.getD 0#32).toNat ∧
      mv < ncv.toNat ∧
      vs2.work_stk2[mv]? = some (BitVec.ofNat 32 v_old) ∧
      (vs7.trail[i]?.getD 0#32).toNat = 2 * mv + tl % 2 ∧
      (vs7.trail[i]?.getD 0#32).toNat / 2 = mv ∧
      compactUnmapLit vs2.work_stk2 (vs7.trail[i]?.getD 0#32).toNat = tl)
    (hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat)
    (hpacked_bin_props : ∀ (ot : BitVec 32) (mv : Nat), mv < ncv.toNat →
      let w := (((BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
        0x80000000#32
      w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
      (w &&& 0x7FFFFFFF#32).toNat = 2 * mv + ot.toNat % 2) :
    ∀ i j, i < h7.trail_end.toNat → j < h7.trail_end.toNat →
      (vs7.level[(vs7.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
        (vs7.level[(vs7.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat →
      (0 < (vs7.level[(vs7.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ∧
        vs7.reason[(vs7.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
          0xFFFFFFFF#32) →
      j ≤ i := by
  intro i j hi hj hlvleq ⟨_, hj_rsn⟩
  rw [h7_te] at hi hj
  let mi := (vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  let mj := (vs2.work_stk1[(vs1.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  obtain ⟨hvj_lt, hlvl_j, hmj_lt, hinv_j, _, hdj, _⟩ := htrl_i j hj
  obtain ⟨hvi_lt, hlvl_i, hmi_lt, hinv_i, _, hdi, _⟩ := htrl_i i hi
  rw [hdi, hlvl_nv mi hmi_lt, hdj, hlvl_nv mj hmj_lt] at hlvleq
  have hlvleq_old : (vs1.level[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat =
      (vs1.level[(vs1.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := by
    rw [hinv_i, Option.getD_some,
        bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)] at hlvleq
    rw [hinv_j, Option.getD_some,
        bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)] at hlvleq
    exact hlvleq
  have hj_pos_old :
      0 < (vs1.level[(vs1.trail[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat := hlvl_j
  have hj_rsn_old :
      vs1.reason[(vs1.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 := by
    let ov := (vs1.trail[j]?.getD 0#32).toNat / 2
    have hrsn_mv := hrsn7 mj hmj_lt
    rw [h6_ws2, h6_vals, h6_lvl, h6_rsn, hinv_j, Option.getD_some,
        bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)] at hrsn_mv
    dsimp only at hrsn_mv
    rw [hdj, hrsn_mv, Option.getD_some] at hj_rsn
    have hvp_ne : vs1.values[2 * ov]?.getD 0#8 ≠ 0#8 := by
      have htv := hw1.trail_vals_true j hj
      rcases Nat.mod_two_eq_zero_or_one (vs1.trail[j]?.getD 0#32).toNat with hm | hm
      · rw [show (vs1.trail[j]?.getD 0#32).toNat = 2 * ov from by omega] at htv
        rw [htv]; decide
      · have hneg := (hw1.vals_neg_iff (2 * ov) (by omega)).mpr (by
          rw [two_mul_xor1_c,
              show 2 * ov + 1 = (vs1.trail[j]?.getD 0#32).toNat from by omega]
          exact htv)
        rw [hneg]; decide
    have hlv_ne : vs1.level[ov]?.getD 0#32 ≠ 0#32 := fun h0 => by
      have := congrArg BitVec.toNat h0
      have hz : (0#32 : BitVec 32).toNat = 0 := rfl
      have hpos : 0 < (vs1.level[ov]?.getD 0#32).toNat := hlvl_j
      rw [this, hz] at hpos; exact Nat.lt_irrefl 0 hpos
    have hcond_false :
        ¬ (vs1.values[2 * ov]?.getD 0#8 = 0#8 ∨ vs1.level[ov]?.getD 0#32 = 0#32) :=
      fun h => h.elim hvp_ne hlv_ne
    rw [ite_eq_right_iff.mpr (fun h => absurd h hcond_false)] at hj_rsn
    by_cases hr1 : vs1.reason[ov]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
    · exact hr1
    · by_cases hbin1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · have hrsn6_eq : rsns6[ov]? = vs1.reason[ov]? :=
          hrp.1 ov hvj_lt (Or.inr (Or.inl hbin1))
        have hbin6 : rsns6[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32 := by
          rw [hrsn6_eq]; exact ⟨hr1, hbin1⟩
        rw [ite_eq_left_iff.mpr (fun hn => absurd hbin6 hn)] at hj_rsn
        have htok_j := (hg.trail_ok j hj).2.2.2
        rw [h2_trl, h2_lvl, h2_rsn] at htok_j
        dsimp only at htok_j
        rcases htok_j with h0 | ⟨_, hov2_lt, _, hws_ov2⟩ | ⟨hzero, _⟩
        · exact absurd h0 hr1
        · have hbin1' : rsns6[ov]?.getD 0xFFFFFFFF#32 =
              vs1.reason[ov]?.getD 0xFFFFFFFF#32 := by
            rw [hrsn6_eq]
          rw [hbin1'] at hj_rsn
          let ot1 := vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32
          let mv2 := (vs2.work_stk1[ot1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat
          obtain ⟨hmv2_lt, hws1_eq2, _⟩ := hmap_bij (ot1.toNat / 2) hov2_lt hws_ov2
          have hne_ff : vs2.work_stk1[ot1.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
            intro h0; rw [hws1_eq2, Option.getD_some] at h0
            have := congrArg BitVec.toNat h0
            have h32 : mv2 < 2 ^ 32 := by
              have := hbij.ncv_le; unfold dimacsBound at hmx_lt; omega
            have hff : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl
            rw [bv32_ofNat_toNat h32, hff] at this
            have := hbij.ncv_le; unfold dimacsBound at hmx_lt; omega
          have hcond2 : ot1.toNat / 2 < h1.cur_vars.toNat ∧
              vs2.work_stk1[ot1.toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
            ⟨hov2_lt, hne_ff⟩
          rw [h6_ws1] at hj_rsn
          change (if _ then _ else _) = 0xFFFFFFFF#32 at hj_rsn
          rw [ite_eq_left_iff.mpr (fun hn => absurd hcond2 hn), hws1_eq2,
              Option.getD_some] at hj_rsn
          exact absurd hj_rsn (hpacked_bin_props ot1 mv2 hmv2_lt).1
        · exact absurd hzero hbin1
      · have hlg1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
          Classical.not_not.mp hbin1
        have htv_j := hw1.trail_vals_true j hj
        rcases Nat.mod_two_eq_zero_or_one (vs1.trail[j]?.getD 0#32).toNat with hsm | hsm
        · have hrp_j := hrp.2 ov hvj_lt 0 (by omega)
            (by
              simpa only [Nat.add_zero,
                show 2 * ov = (vs1.trail[j]?.getD 0#32).toNat from by omega] using htv_j)
            hj_pos_old hr1 hlg1
          rcases hrp_j with ⟨q, _, _, _, hq_lt, hws_q, hrs6_q, _⟩ | ⟨hr1_ne, hlg6, _⟩
          · rw [hrs6_q, Option.getD_some] at hj_rsn
            have hq_nat_lt : q < 0x7FFFFFFF := by
              have := hq_lt; unfold dimacsBound at hmx_lt; omega
            have hq_bv_lt : (BitVec.ofNat 32 q).toNat < 0x7FFFFFFF := by
              rw [bv32_ofNat_toNat (by omega)]; exact hq_nat_lt
            obtain ⟨hbin6, hne6, hand6⟩ := bv32_bin_word_props hq_bv_lt
            rw [bv32_ofNat_toNat (by omega)] at hand6
            have hws_q_lt : (vs2.work_stk1[q / 2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat := by
              rcases hbij.map_ok (q / 2) hq_lt with hbad | ⟨nvq, hnvq, _, hmq, _⟩
              · exact absurd (by rw [hbad]; rfl) hws_q
              · have h32 : nvq < 2 ^ 32 := by
                  have := hbij.ncv_le; unfold dimacsBound at hmx_lt; omega
                rw [hmq, Option.getD_some, bv32_ofNat_toNat h32]; exact hnvq
            let mvq := (vs2.work_stk1[q / 2]?.getD 0xFFFFFFFF#32).toNat
            obtain ⟨hmvq_lt, hws1_q, _⟩ := hmap_bij (q / 2) hq_lt hws_q_lt
            have hcond_q : q / 2 < h1.cur_vars.toNat ∧
                vs2.work_stk1[q / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
              ⟨hq_lt, hws_q⟩
            have hcon1 :
                ((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32 ||| 0x80000000#32) ≠ 0xFFFFFFFF#32) :=
              hne6
            have hcon2 :
                (((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&&
                  0x80000000#32) ≠ 0#32) := hbin6
            rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hcon1, hcon2⟩ hn), hand6, h6_ws1] at hj_rsn
            change (if _ then _ else _) = 0xFFFFFFFF#32 at hj_rsn
            rw [ite_eq_left_iff.mpr (fun hn => absurd hcond_q hn), hws1_q,
                Option.getD_some] at hj_rsn
            exact absurd hj_rsn
              (hpacked_bin_props ((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&&
                0x7FFFFFFF#32) mvq hmvq_lt).1
          · have hnot : ¬ (rsns6[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) :=
              fun h => absurd hlg6 h.2
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hj_rsn
            exact absurd hj_rsn hr1_ne
        · have hrp_j := hrp.2 ov hvj_lt 1 (by omega)
            (by
              simpa only [
                show 2 * ov + 1 = (vs1.trail[j]?.getD 0#32).toNat from by omega] using htv_j)
            hj_pos_old hr1 hlg1
          rcases hrp_j with ⟨q, _, _, _, hq_lt, hws_q, hrs6_q, _⟩ | ⟨hr1_ne, hlg6, _⟩
          · rw [hrs6_q, Option.getD_some] at hj_rsn
            have hq_nat_lt : q < 0x7FFFFFFF := by
              have := hq_lt; unfold dimacsBound at hmx_lt; omega
            have hq_bv_lt : (BitVec.ofNat 32 q).toNat < 0x7FFFFFFF := by
              rw [bv32_ofNat_toNat (by omega)]; exact hq_nat_lt
            obtain ⟨hbin6, hne6, hand6⟩ := bv32_bin_word_props hq_bv_lt
            rw [bv32_ofNat_toNat (by omega)] at hand6
            have hws_q_lt : (vs2.work_stk1[q / 2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat := by
              rcases hbij.map_ok (q / 2) hq_lt with hbad | ⟨nvq, hnvq, _, hmq, _⟩
              · exact absurd (by rw [hbad]; rfl) hws_q
              · have h32 : nvq < 2 ^ 32 := by
                  have := hbij.ncv_le; unfold dimacsBound at hmx_lt; omega
                rw [hmq, Option.getD_some, bv32_ofNat_toNat h32]; exact hnvq
            let mvq := (vs2.work_stk1[q / 2]?.getD 0xFFFFFFFF#32).toNat
            obtain ⟨hmvq_lt, hws1_q, _⟩ := hmap_bij (q / 2) hq_lt hws_q_lt
            have hcond_q : q / 2 < h1.cur_vars.toNat ∧
                vs2.work_stk1[q / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 :=
              ⟨hq_lt, hws_q⟩
            rw [ite_eq_left_iff.mpr (fun hn => absurd ⟨hne6, hbin6⟩ hn), hand6, h6_ws1] at hj_rsn
            change (if _ then _ else _) = 0xFFFFFFFF#32 at hj_rsn
            rw [ite_eq_left_iff.mpr (fun hn => absurd hcond_q hn), hws1_q,
                Option.getD_some] at hj_rsn
            exact absurd hj_rsn
              (hpacked_bin_props ((BitVec.ofNat 32 q &&& 0x7FFFFFFF#32 ||| 0x80000000#32) &&&
                0x7FFFFFFF#32) mvq hmvq_lt).1
          · have hnot : ¬ (rsns6[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
                (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) :=
              fun h => absurd hlg6 h.2
            rw [ite_eq_right_iff.mpr (fun h => absurd h hnot)] at hj_rsn
            exact absurd hj_rsn hr1_ne
  exact hw1.dec_earliest i j hi hj hlvleq_old ⟨hj_pos_old, hj_rsn_old⟩

private theorem compactTrailWitness_bin_reason {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h3 h7 : FullHdr} {ncv al6 : BitVec 64}
    {vs1 vs2 vs3 vs6 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hmx_lt : h1.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (h3_te : h3.trail_end = h1.trail_end)
    (htrl3 : vs3.trail = vs1.trail) (hlvl3 : vs3.level = vs1.level)
    (hrsn3 : vs3.reason = vs1.reason)
    (h7_te : h7.trail_end = h1.trail_end)
    (h6_lvl : vs6.level = vs1.level) (h6_vals : vs6.values = vs1.values)
    (h6_rsn : vs6.reason = rsns6)
    (h6_ws1 : vs6.work_stk1 = vs2.work_stk1) (h6_ws2 : vs6.work_stk2 = vs2.work_stk2)
    (hrsn7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      let vp := vs6.values[2 * ov]?.getD 0#8
      let rv := vs6.reason[ov]?.getD 0xFFFFFFFF#32
      vs7.reason[nv]? = some
        (if vp = 0#8 ∨ vs6.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
         else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
           let ot := rv &&& 0x7FFFFFFF#32
           let ov2 := ot.toNat / 2
           if ov2 < h1.cur_vars.toNat ∧
               (vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
             (((vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
               (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
           else 0xFFFFFFFF#32
         else rv))
    (hmap_bij : ∀ ov < h1.cur_vars.toNat,
      (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat →
      let nv := (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat
      nv < ncv.toNat ∧
      vs2.work_stk1[ov]? = some (BitVec.ofNat 32 nv) ∧
      vs2.work_stk2[nv]? = some (BitVec.ofNat 32 ov))
    (hvals_lit : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 =
        vs1.values[compactUnmapLit vs2.work_stk2 l]?.getD 0#8)
    (htrl_i : ∀ i < h1.trail_end.toNat,
      let tl := (vs1.trail[i]?.getD 0#32).toNat
      let v_old := tl / 2
      let mv := (vs2.work_stk1[v_old]?.getD 0xFFFFFFFF#32).toNat
      v_old < h1.cur_vars.toNat ∧ 0 < (vs1.level[v_old]?.getD 0#32).toNat ∧
      mv < ncv.toNat ∧
      vs2.work_stk2[mv]? = some (BitVec.ofNat 32 v_old) ∧
      (vs7.trail[i]?.getD 0#32).toNat = 2 * mv + tl % 2 ∧
      (vs7.trail[i]?.getD 0#32).toNat / 2 = mv ∧
      compactUnmapLit vs2.work_stk2 (vs7.trail[i]?.getD 0#32).toNat = tl)
    (hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat)
    (hpacked_bin_props : ∀ (ot : BitVec 32) (mv : Nat), mv < ncv.toNat →
      let w := (((BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) |||
        0x80000000#32
      w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
      (w &&& 0x7FFFFFFF#32).toNat = 2 * mv + ot.toNat % 2) :
    ∀ i < h7.trail_end.toNat,
      let p := (vs7.trail[i]?.getD 0#32).toNat
      let rsn := vs7.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) ≠ 0#32 →
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * ncv.toNat ∧
        (cnfOfClauses F_cur).EntailsClause
          (cnfClause [compactUnmapLit vs2.work_stk2 p, compactUnmapLit vs2.work_stk2 ot]) ∧
        (((vs7.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vs7.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < i, (vs7.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vs7.level[ot / 2]?.getD 0#32).toNat ≤ (vs7.level[p / 2]?.getD 0#32).toNat) := by
  intro i hi
  rw [h7_te] at hi
  let mi := (vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  obtain ⟨hvi_lt, hlvl_pos, hmi_lt, hinv_i, ht7_nat, hdi, hcu⟩ := htrl_i i hi
  dsimp only
  intro hrs7_ne hrs7_b
  let ov := (vs1.trail[i]?.getD 0#32).toNat / 2
  have hinv_nat : (vs2.work_stk2[mi]?.getD 0#32).toNat = ov := by
    rw [hinv_i, Option.getD_some, bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
  have hrsn_mv := hrsn7 mi hmi_lt
  rw [h6_ws2, h6_vals, h6_lvl, h6_rsn, hinv_nat] at hrsn_mv
  dsimp only at hrsn_mv
  rw [hdi, hrsn_mv, Option.getD_some] at hrs7_ne hrs7_b ⊢
  have hvp_ne : vs1.values[2 * ov]?.getD 0#8 ≠ 0#8 := by
    have htv := hw1.trail_vals_true i hi
    rcases Nat.mod_two_eq_zero_or_one (vs1.trail[i]?.getD 0#32).toNat with hm | hm
    · rw [show (vs1.trail[i]?.getD 0#32).toNat = 2 * ov from by omega] at htv
      rw [htv]; decide
    · have hneg := (hw1.vals_neg_iff (2 * ov) (by omega)).mpr (by
        rw [two_mul_xor1_c,
            show 2 * ov + 1 = (vs1.trail[i]?.getD 0#32).toNat from by omega]
        exact htv)
      rw [hneg]; decide
  have hlv_ne : vs1.level[ov]?.getD 0#32 ≠ 0#32 := fun h0 => by
    have := congrArg BitVec.toNat h0
    have hz : (0#32 : BitVec 32).toNat = 0 := rfl
    have hpos : 0 < (vs1.level[ov]?.getD 0#32).toNat := hlvl_pos
    rw [this, hz] at hpos; exact Nat.lt_irrefl 0 hpos
  have hcond_false :
      ¬ (vs1.values[2 * ov]?.getD 0#8 = 0#8 ∨ vs1.level[ov]?.getD 0#32 = 0#32) :=
    fun h => h.elim hvp_ne hlv_ne
  simp only [eq_false hcond_false, ite_false] at hrs7_ne hrs7_b ⊢
  by_cases hbin6 : rsns6[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
      (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin6, ite_true] at hrs7_ne hrs7_b ⊢
    let ot6 := rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32
    let ov2 := ot6.toNat / 2
    by_cases hcond2 : ov2 < h1.cur_vars.toNat ∧
        (vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32
    · rw [h6_ws1] at hcond2 hrs7_ne hrs7_b ⊢
      rw [ite_eq_left_iff.mpr (fun hn => absurd hcond2 hn)] at hrs7_ne hrs7_b ⊢
      have hws_lt2 : (vs2.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat := by
        obtain hbad | ⟨nv2, hnv2, _, hm2, _⟩ := hbij.map_ok ov2 hcond2.1
        · exfalso; apply hcond2.2; rw [hbad]; rfl
        · have h32 : nv2 < 2 ^ 32 := by unfold dimacsBound at hmx_lt; omega
          rw [hm2, Option.getD_some, bv32_ofNat_toNat h32]; exact hnv2
      let mv2 := (vs2.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat
      obtain ⟨hmv2_lt, hws1_2, hinv_2⟩ := hmap_bij ov2 hcond2.1 hws_lt2
      rw [hws1_2, Option.getD_some] at hrs7_ne hrs7_b ⊢
      obtain ⟨_, _, hot_eq⟩ := hpacked_bin_props ot6 mv2 hmv2_lt
      have hot_eq' :
          (((((BitVec.ofNat 32 (vs2.work_stk1[ov2]?.getD 0xFFFFFFFF#32).toNat <<< 1#32) |||
            (ot6 &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x7FFFFFFF#32).toNat =
          2 * mv2 + ot6.toNat % 2 := hot_eq
      rw [hot_eq']
      have hlt_ot : 2 * mv2 + ot6.toNat % 2 < 2 * ncv.toNat := by omega
      have hcu_ot : compactUnmapLit vs2.work_stk2 (2 * mv2 + ot6.toNat % 2) = ot6.toNat := by
        unfold compactUnmapLit
        rw [show (2 * mv2 + ot6.toNat % 2) / 2 = mv2 from by omega, hinv_2, Option.getD_some,
            bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
        omega
      refine ⟨hlt_ot, ?_⟩
      by_cases hbin1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · have hr1_ne : vs1.reason[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
          intro h0
          have hrs6_eq : rsns6[ov]? = vs1.reason[ov]? := hrp.1 ov hvi_lt (Or.inl h0)
          rw [hrs6_eq, h0] at hbin6; exact hbin6.1 rfl
        have hrs6_eq : rsns6[ov]? = vs1.reason[ov]? := hrp.1 ov hvi_lt (Or.inr (Or.inl hbin1))
        have hot_old :
            ot6.toNat = (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat := by
          dsimp only [ot6]; rw [hrs6_eq]
        have hri := hw1.reason_inv i hi hr1_ne
        dsimp only at hri
        rw [ite_eq_left_iff.mpr (fun hn => absurd hbin1 hn)] at hri
        obtain ⟨_, hent1, htrail1⟩ := hri
        refine ⟨by rw [hcu, hcu_ot, hot_old]; exact hent1, ?_⟩
        rcases htrail1 with ⟨hl0, hvf⟩ | ⟨k, hk, htk, hlv_k⟩
        · left
          have hlvl_ov2 : (vs1.level[ov2]?.getD 0#32).toNat = 0 := by
            rw [show ov2 = (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2
              from by rw [← hot_old]]
            exact hl0
          have hvf_ov2 : vs1.values[ot6.toNat]?.getD 0#8 = 0xFF#8 := by
            rw [hot_old]; exact hvf
          refine ⟨?_, ?_⟩
          · rw [show (2 * mv2 + ot6.toNat % 2) / 2 = mv2 from by omega, hlvl_nv mv2 hmv2_lt,
                hinv_2, Option.getD_some,
                bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
            exact hlvl_ov2
          · rw [hvals_lit _ hlt_ot, hcu_ot]; exact hvf_ov2
        · right
          refine ⟨k, hk, ?_, ?_⟩
          · obtain ⟨_, _, hmk, _, htk7, _, _⟩ := htrl_i k (by omega)
            have htk_eq : (vs1.trail[k]?.getD 0#32).toNat = ot6.toNat ^^^ 1 := by
              rw [hot_old]; exact htk
            have hdiv_k : (vs1.trail[k]?.getD 0#32).toNat / 2 = ov2 := by
              rw [htk_eq, Common.nat_xor1_div2]
            have hmod_k :
                (vs1.trail[k]?.getD 0#32).toNat % 2 = (2 * mv2 + ot6.toNat % 2 ^^^ 1) % 2 := by
              rw [htk_eq]
              rcases Nat.mod_two_eq_zero_or_one ot6.toNat with hm | hm
              · rw [show ot6.toNat = 2 * ov2 from by omega, two_mul_xor1_c,
                    show 2 * mv2 + (2 * ov2) % 2 = 2 * mv2 from by omega, two_mul_xor1_c]
                simp
              · rw [show ot6.toNat = 2 * ov2 + 1 from by omega, two_mul_add1_xor1_c,
                    show 2 * mv2 + (2 * ov2 + 1) % 2 = 2 * mv2 + 1 from by omega,
                    two_mul_add1_xor1_c]
                simp
            have hot_d := Common.nat_xor1_div2 (2 * mv2 + ot6.toNat % 2)
            rw [htk7, hdiv_k, hws1_2, Option.getD_some, bv32_ofNat_toNat (by omega), hmod_k]
            omega
          · rw [show (2 * mv2 + ot6.toNat % 2) / 2 = mv2 from by omega,
                hlvl_nv mv2 hmv2_lt, hlvl_nv mi hmi_lt, hinv_2, hinv_i, Option.getD_some,
                Option.getD_some, bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega),
                bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
            change (vs1.level[ov2]?.getD 0#32).toNat ≤ (vs1.level[ov]?.getD 0#32).toNat
            rw [show ov2 = (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2
              from by rw [← hot_old]]
            exact hlv_k
      · have hlg1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 :=
          Classical.not_not.mp hbin1
        have hr1_ne : vs1.reason[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
          intro h0
          have hrs6_eq : rsns6[ov]? = vs1.reason[ov]? := hrp.1 ov hvi_lt (Or.inl h0)
          rw [hrs6_eq, h0] at hbin6; exact hbin6.1 rfl
        have htv_i := hw1.trail_vals_true i hi
        let s := (vs1.trail[i]?.getD 0#32).toNat % 2
        have hs_lt : s < 2 := by omega
        have htv_s : vs1.values[2 * ov + s]?.getD 0#8 = 1#8 := by
          rw [show 2 * ov + s = (vs1.trail[i]?.getD 0#32).toNat from by omega]; exact htv_i
        rcases hrp.2 ov hvi_lt s hs_lt htv_s hlvl_pos hr1_ne hlg1 with
          ⟨q, hq_mem, hqp_ne, hq_pos, hq_lt, _, hrs6_q, hent_pq⟩ | ⟨_, hlg6, _⟩
        · have hot_eq_q : ot6.toNat = q := by
            have hq_lt' : q < 0x7FFFFFFF := by unfold dimacsBound at hmx_lt; omega
            dsimp only [ot6]; rw [hrs6_q, Option.getD_some]
            have hbv : (BitVec.ofNat 32 q).toNat < 0x7FFFFFFF := by
              rw [bv32_ofNat_toNat (by omega)]; exact hq_lt'
            have := (bv32_bin_word_props hbv).2.2
            rw [bv32_ofNat_toNat (by omega)] at this; exact this
          refine ⟨by rw [hcu, hcu_ot, hot_eq_q]
                     change (cnfOfClauses F_cur).EntailsClause
                       (cnfClause [(vs1.trail[i]?.getD 0#32).toNat, q])
                     rw [show (vs1.trail[i]?.getD 0#32).toNat = 2 * ov + s from by omega]
                     exact hent_pq, ?_⟩
          have hri := hw3m.reason_inv i (h3_te ▸ hi) (by
            change vs3.reason[(vs3.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
              0xFFFFFFFF#32
            rw [htrl3, hrsn3]; exact hr1_ne)
          have hnb3m :
              ¬ ((vs3.reason[(vs3.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
                0x80000000#32) ≠ 0#32) := by
            rw [htrl3, hrsn3]; exact fun h => h hlg1
          simp only [eq_false hnb3m, ite_false] at hri
          have hq_inv := hri.2.2 q (by
            change q ∈ arenaClauseLits ar3m (vs3.reason[(vs3.trail[i]?.getD 0#32).toNat / 2]?.getD
              0xFFFFFFFF#32).toNat
            rw [htrl3, hrsn3]; exact hq_mem)
          rcases hq_inv with hqp | ⟨hl0, _⟩ | ⟨k, hk, htk, hlv_k⟩
          · exact absurd (by
              rw [htrl3] at hqp
              exact hqp.trans
                (by omega : (vs1.trail[i]?.getD 0#32).toNat = 2 * ov + s)) hqp_ne
          · rw [hlvl3] at hl0
            have : 0 < (vs1.level[q / 2]?.getD 0#32).toNat := hq_pos
            omega
          · right
            rw [htrl3] at htk; rw [hlvl3] at hlv_k
            refine ⟨k, hk, ?_, ?_⟩
            · obtain ⟨_, _, hmk, _, htk7, _, _⟩ := htrl_i k (by omega)
              have hdiv_k : (vs1.trail[k]?.getD 0#32).toNat / 2 = ov2 := by
                rw [htk, Common.nat_xor1_div2, ← hot_eq_q]
              have hmod_k :
                  (vs1.trail[k]?.getD 0#32).toNat % 2 = (2 * mv2 + ot6.toNat % 2 ^^^ 1) % 2 := by
                rw [htk, ← hot_eq_q]
                rcases Nat.mod_two_eq_zero_or_one ot6.toNat with hm | hm
                · rw [show ot6.toNat = 2 * ov2 from by omega, two_mul_xor1_c,
                      show 2 * mv2 + (2 * ov2) % 2 = 2 * mv2 from by omega, two_mul_xor1_c]; simp
                · rw [show ot6.toNat = 2 * ov2 + 1 from by omega, two_mul_add1_xor1_c,
                      show 2 * mv2 + (2 * ov2 + 1) % 2 = 2 * mv2 + 1 from by omega,
                      two_mul_add1_xor1_c]; simp
              have hot_d := Common.nat_xor1_div2 (2 * mv2 + ot6.toNat % 2)
              rw [htk7, hdiv_k, hws1_2, Option.getD_some,
                  bv32_ofNat_toNat (by omega), hmod_k]
              omega
            · rw [show (2 * mv2 + ot6.toNat % 2) / 2 = mv2 from by omega,
                  hlvl_nv mv2 hmv2_lt, hlvl_nv mi hmi_lt, hinv_2, hinv_i, Option.getD_some,
                  Option.getD_some, bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega),
                  bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
              change (vs1.level[ov2]?.getD 0#32).toNat ≤ (vs1.level[ov]?.getD 0#32).toNat
              dsimp only [ov2]; rw [hot_eq_q]; rw [htrl3] at hlv_k; exact hlv_k
        · exact absurd hlg6 hbin6.2
    · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hcond2)] at hrs7_ne
      exact absurd rfl hrs7_ne
  · rw [ite_eq_right_iff.mpr (fun hp => absurd hp hbin6)] at hrs7_b
    have hnotb : (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := by
      by_cases hr_ne : rsns6[ov]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32
      · have hnot : ¬ (rsns6[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
            (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32) :=
          fun h => absurd hr_ne h.1
        rw [ite_eq_right_iff.mpr (fun h => absurd h hnot), hr_ne] at hrs7_ne
        exact absurd rfl hrs7_ne
      · exact Classical.not_not.mp fun h => hbin6 ⟨hr_ne, h⟩
    exact absurd hnotb hrs7_b

private theorem compactTrailWitness_arena_reason {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h3 h7 : FullHdr} {ncv al6 : BitVec 64}
    {vs1 vs2 vs3 vs6 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hmx_lt : h1.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (h3_te : h3.trail_end = h1.trail_end)
    (htrl3 : vs3.trail = vs1.trail) (hlvl3 : vs3.level = vs1.level)
    (hrsn3 : vs3.reason = vs1.reason)
    (h7_te : h7.trail_end = h1.trail_end) (h7_al : h7.arena_len = al6)
    (h6_lvl : vs6.level = vs1.level) (h6_vals : vs6.values = vs1.values)
    (h6_rsn : vs6.reason = rsns6)
    (_h6_ws1 : vs6.work_stk1 = vs2.work_stk1) (h6_ws2 : vs6.work_stk2 = vs2.work_stk2)
    (h7_ar : vs7.arena = ar6)
    (hrsn7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      let vp := vs6.values[2 * ov]?.getD 0#8
      let rv := vs6.reason[ov]?.getD 0xFFFFFFFF#32
      vs7.reason[nv]? = some
        (if vp = 0#8 ∨ vs6.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
         else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
           let ot := rv &&& 0x7FFFFFFF#32
           let ov2 := ot.toNat / 2
           if ov2 < h1.cur_vars.toNat ∧
               (vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
             (((vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
               (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
           else 0xFFFFFFFF#32
         else rv))
    (hinv_bij : ∀ nv < ncv.toNat,
      let ov := (vs2.work_stk2[nv]?.getD 0#32).toNat
      ov < h1.cur_vars.toNat ∧
      vs2.work_stk2[nv]? = some (BitVec.ofNat 32 ov) ∧
      vs2.work_stk1[ov]? = some (BitVec.ofNat 32 nv))
    (htrl_i : ∀ i < h1.trail_end.toNat,
      let tl := (vs1.trail[i]?.getD 0#32).toNat
      let v_old := tl / 2
      let mv := (vs2.work_stk1[v_old]?.getD 0xFFFFFFFF#32).toNat
      v_old < h1.cur_vars.toNat ∧ 0 < (vs1.level[v_old]?.getD 0#32).toNat ∧
      mv < ncv.toNat ∧
      vs2.work_stk2[mv]? = some (BitVec.ofNat 32 v_old) ∧
      (vs7.trail[i]?.getD 0#32).toNat = 2 * mv + tl % 2 ∧
      (vs7.trail[i]?.getD 0#32).toNat / 2 = mv ∧
      compactUnmapLit vs2.work_stk2 (vs7.trail[i]?.getD 0#32).toNat = tl)
    (hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat) :
    ∀ idx < h7.trail_end.toNat,
      let p := (vs7.trail[idx]?.getD 0#32).toNat
      let rsn := vs7.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
        rsn.toNat ∈ arenaClauseRefs vs7.arena h7.arena_len.toNat ∧
        arenaClauseGarb vs7.arena rsn.toNat = false ∧
        p ∈ arenaClauseLits vs7.arena rsn.toNat ∧
        ∀ q ∈ arenaClauseLits vs7.arena rsn.toNat,
          q = p ∨
          ((vs7.level[q / 2]?.getD 0#32).toNat = 0 ∧ vs7.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vs7.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vs7.level[q / 2]?.getD 0#32).toNat ≤ (vs7.level[p / 2]?.getD 0#32).toNat := by
  intro idx hidx
  rw [h7_te] at hidx
  let mi := (vs2.work_stk1[(vs1.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
  obtain ⟨hvi_lt, hlvl_pos, hmi_lt, hinv_i, ht7_nat, hdi, hcu⟩ := htrl_i idx hidx
  dsimp only
  intro hrs7_ne hrs7_lg
  let ov := (vs1.trail[idx]?.getD 0#32).toNat / 2
  let p_old := (vs1.trail[idx]?.getD 0#32).toNat
  have hinv_nat : (vs2.work_stk2[mi]?.getD 0#32).toNat = ov := by
    rw [hinv_i, Option.getD_some, bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
  have hrsn_mv := hrsn7 mi hmi_lt
  rw [h6_ws2, h6_vals, h6_lvl, h6_rsn, hinv_nat] at hrsn_mv
  dsimp only at hrsn_mv
  rw [hdi, hrsn_mv, Option.getD_some] at hrs7_ne hrs7_lg ⊢
  have hvp_ne : vs1.values[2 * ov]?.getD 0#8 ≠ 0#8 := by
    have htv := hw1.trail_vals_true idx hidx
    rcases Nat.mod_two_eq_zero_or_one p_old with hm | hm
    · rw [show (vs1.trail[idx]?.getD 0#32).toNat = 2 * ov from by omega] at htv
      rw [htv]; decide
    · have hneg := (hw1.vals_neg_iff (2 * ov) (by omega)).mpr (by
        rw [two_mul_xor1_c,
            show 2 * ov + 1 = (vs1.trail[idx]?.getD 0#32).toNat from by omega]
        exact htv)
      rw [hneg]; decide
  have hlv_ne : vs1.level[ov]?.getD 0#32 ≠ 0#32 := fun h0 => by
    have := congrArg BitVec.toNat h0
    have hz : (0#32 : BitVec 32).toNat = 0 := rfl
    have hpos : 0 < (vs1.level[ov]?.getD 0#32).toNat := hlvl_pos
    rw [this, hz] at hpos; exact Nat.lt_irrefl 0 hpos
  have hcond_false :
      ¬ (vs1.values[2 * ov]?.getD 0#8 = 0#8 ∨ vs1.level[ov]?.getD 0#32 = 0#32) :=
    fun h => h.elim hvp_ne hlv_ne
  simp only [eq_false hcond_false, ite_false] at hrs7_ne hrs7_lg ⊢
  by_cases hbin6 : rsns6[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 ∧
      (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
  · simp only [eq_true hbin6, ite_true] at hrs7_ne hrs7_lg
    by_cases hc2 :
        (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2 < h1.cur_vars.toNat ∧
        vs6.work_stk1[(rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD
          0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32
    · simp only [eq_true hc2, ite_true] at hrs7_ne hrs7_lg
      have h0 : (((vs6.work_stk1[(rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32).toNat / 2]?.getD
          0xFFFFFFFF#32 <<< 1#32 |||
          (rsns6[ov]?.getD 0xFFFFFFFF#32 &&& 0x7FFFFFFF#32 &&& 1#32)) &&&
          0x7FFFFFFF#32 ||| 0x80000000#32) &&& 0x80000000#32) ≠ 0#32 := by
        intro hx; have := congrArg (·.getLsbD 31) hx; simp at this
      exact absurd hrs7_lg h0
    · simp only [eq_false hc2, ite_false] at hrs7_ne; exact absurd rfl hrs7_ne
  · simp only [eq_false hbin6, ite_false] at hrs7_ne hrs7_lg ⊢
    have hlg1 : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32 := by
      by_cases h1b : (vs1.reason[ov]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠ 0#32
      · have hrs6_eq := hrp.1 ov hvi_lt (Or.inr (Or.inl h1b))
        rw [hrs6_eq] at hrs7_lg; exact absurd hrs7_lg h1b
      · exact Classical.not_not.mp h1b
    have hr1_ne : vs1.reason[ov]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
      intro h0
      have hrs6_eq := hrp.1 ov hvi_lt (Or.inl h0)
      rw [hrs6_eq, h0] at hrs7_ne; exact absurd rfl hrs7_ne
    have htv_i := hw1.trail_vals_true idx hidx
    let s := p_old % 2
    have hs_lt : s < 2 := by omega
    have htv_s : vs1.values[2 * ov + s]?.getD 0#8 = 1#8 := by
      rw [show 2 * ov + s = (vs1.trail[idx]?.getD 0#32).toNat from by omega]; exact htv_i
    rcases hrp.2 ov hvi_lt s hs_lt htv_s hlvl_pos hr1_ne hlg1 with
      ⟨q, _, _, _, hq_lt, _, hrs6_q, _⟩ |
      ⟨_, _, hr1_in, hr1_ng, hql_lt, ⟨np, hnp_in, hnp_eq⟩, hq_src⟩
    · have hq_nat_lt : q < 0x7FFFFFFF := by unfold dimacsBound at hmx_lt; omega
      rw [hrs6_q, Option.getD_some] at hrs7_lg
      have hbv : (BitVec.ofNat 32 q).toNat < 0x7FFFFFFF := by
        rw [bv32_ofNat_toNat (by omega)]; exact hq_nat_lt
      have hbad := (bv32_bin_word_props hbv).1
      exact absurd hrs7_lg hbad
    · rw [h7_al, h7_ar]
      have hp7_lt : (vs7.trail[idx]?.getD 0#32).toNat < 2 * ncv.toNat := by omega
      have hnp_lt : np < 2 * ncv.toNat := hql_lt np hnp_in
      have hnp_eq_p7 : np = (vs7.trail[idx]?.getD 0#32).toNat := by
        apply compactUnmapLit_inj hbij hnp_lt hp7_lt
        rw [hcu, hnp_eq]; omega
      refine ⟨hr1_in, hr1_ng, hnp_eq_p7 ▸ hnp_in, fun q7 hq7_mem => ?_⟩
      have hq7_lt : q7 < 2 * ncv.toNat := hql_lt q7 hq7_mem
      obtain ⟨hq_mem_src, hq_cls⟩ := hq_src q7 hq7_mem
      rcases hq_cls with hq_eq_p | ⟨hq_pos, hq_ne_p⟩
      · left
        apply compactUnmapLit_inj hbij hq7_lt hp7_lt
        rw [hcu, hq_eq_p]; omega
      · have hri := hw3m.reason_inv idx (h3_te ▸ hidx) (by
          change vs3.reason[(vs3.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
            0xFFFFFFFF#32
          rw [htrl3, hrsn3]; exact hr1_ne)
        have hnb3m :
            ¬ ((vs3.reason[(vs3.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&&
              0x80000000#32) ≠ 0#32) := by
          rw [htrl3, hrsn3]; exact fun h => h hlg1
        simp only [eq_false hnb3m, ite_false] at hri
        have hq_inv := hri.2.2 (compactUnmapLit vs2.work_stk2 q7) (by
          change compactUnmapLit vs2.work_stk2 q7 ∈ arenaClauseLits ar3m
            (vs3.reason[(vs3.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
          rw [htrl3, hrsn3]; exact hq_mem_src)
        rcases hq_inv with hqp | ⟨hl0, _⟩ | ⟨k, hk, htk, hlv_k⟩
        · exact absurd (by
            rw [htrl3] at hqp
            exact hqp.trans
              (by omega : (vs1.trail[idx]?.getD 0#32).toNat = 2 * ov + s)) hq_ne_p
        · rw [hlvl3] at hl0; omega
        · right; right
          rw [htrl3] at htk; rw [hlvl3] at hlv_k
          have hinv_q7 := hinv_bij (q7 / 2) (by omega)
          refine ⟨k, hk, ?_, ?_⟩
          · obtain ⟨_, _, hmk, _, htk7, _, _⟩ := htrl_i k (by omega)
            have hdiv_k :
                (vs1.trail[k]?.getD 0#32).toNat / 2 = (vs2.work_stk2[q7 / 2]?.getD 0#32).toNat :=
              by rw [htk, Common.nat_xor1_div2, compactUnmapLit_div2]
            have hmod_k : (vs1.trail[k]?.getD 0#32).toNat % 2 = (q7 ^^^ 1) % 2 := by
              rw [htk]
              rcases Nat.mod_two_eq_zero_or_one q7 with hm | hm
              · have hcm : compactUnmapLit vs2.work_stk2 q7 % 2 = 0 := by
                  rw [compactUnmapLit_mod2, hm]
                rw [show compactUnmapLit vs2.work_stk2 q7 =
                      2 * (compactUnmapLit vs2.work_stk2 q7 / 2) from by omega,
                    two_mul_xor1_c, show q7 = 2 * (q7 / 2) from by omega, two_mul_xor1_c]; simp
              · have hcm : compactUnmapLit vs2.work_stk2 q7 % 2 = 1 := by
                  rw [compactUnmapLit_mod2, hm]
                rw [show compactUnmapLit vs2.work_stk2 q7 =
                      2 * (compactUnmapLit vs2.work_stk2 q7 / 2) + 1 from by omega,
                    two_mul_add1_xor1_c, show q7 = 2 * (q7 / 2) + 1 from by omega,
                    two_mul_add1_xor1_c]; simp
            have hq_d := Common.nat_xor1_div2 q7
            have hq_32 : q7 / 2 < 2 ^ 32 := by
              have := hbij.ncv_le; unfold dimacsBound at hmx_lt; omega
            rw [htk7, hdiv_k, hinv_q7.2.2, Option.getD_some,
                bv32_ofNat_toNat hq_32, hmod_k]
            omega
          · rw [hlvl_nv (q7 / 2) (by omega), hlvl_nv mi hmi_lt, hinv_i, Option.getD_some,
                bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega),
                ← compactUnmapLit_div2 q7]
            rw [htrl3] at hlv_k; exact hlv_k

public theorem compactTrailWitness_of_ast0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h1 h3 h7 : FullHdr} {ncv al6 : BitVec 64}
    {vs1 vs2 vs3 vs6 vs7 : ArrVals} {ar3m ar6 rsns6 : List (BitVec 32)}
    (hw1 : CoreWitnessInv F0 F_cur h1 vs1)
    (hw3m : CoreWitnessInv F0 F_cur h3 { vs3 with arena := ar3m })
    (hbij : CompactBijOk h1.cur_vars.toNat ncv.toNat vs2.values vs2.work_stk1 vs2.work_stk2)
    (hg : PosLevelGuardOk h1 ncv vs2)
    (hrp : CompactReasonPost F_cur h1.cur_vars.toNat ncv.toNat vs2.work_stk2 al6.toNat ar3m ar6
      vs1.values vs1.level vs1.reason rsns6 vs2.work_stk1)
    (hmx_lt : h1.max_vars.toNat < 2 * dimacsBound)
    (hcv_le : h1.cur_vars.toNat ≤ h1.max_vars.toNat)
    (h3_te : h3.trail_end = h1.trail_end)
    (h2_trl : vs2.trail = vs1.trail) (h2_lvl : vs2.level = vs1.level)
    (h2_rsn : vs2.reason = vs1.reason)
    (htrl3 : vs3.trail = vs1.trail) (hlvl3 : vs3.level = vs1.level)
    (hrsn3 : vs3.reason = vs1.reason)
    (h7_te : h7.trail_end = h1.trail_end)
    (h7_cl : h7.cur_level = h1.cur_level) (h7_al : h7.arena_len = al6)
    (h6_lvl : vs6.level = vs1.level) (h6_vals : vs6.values = vs1.values)
    (h6_rsn : vs6.reason = rsns6) (h6_trl : vs6.trail = vs1.trail)
    (h6_ws1 : vs6.work_stk1 = vs2.work_stk1) (h6_ws2 : vs6.work_stk2 = vs2.work_stk2)
    (h6_ftrl : vs6.frame_trail = vs1.frame_trail)
    (h7_ar : vs7.arena = ar6)
    (h7_ftrl : vs7.frame_trail = vs6.frame_trail.set 0 0#32)
    (hlvl7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      vs7.level[nv]? = vs6.level[ov]? ∧
      vs7.values[2 * nv]? = vs6.values[2 * ov]? ∧
      (vs7.values[2 * nv + 1]? = vs6.values[2 * ov + 1]? ∨
        (vs6.level[ov]? = some 0#32 ∧ vs6.values[2 * ov]?.getD 0#8 ≠ 0#8 ∧
          vs7.values[2 * nv + 1]? = some (-vs6.values[2 * ov]?.getD 0#8))))
    (hrsn7 : ∀ nv < ncv.toNat,
      let ov := (vs6.work_stk2[nv]?.getD 0#32).toNat
      let vp := vs6.values[2 * ov]?.getD 0#8
      let rv := vs6.reason[ov]?.getD 0xFFFFFFFF#32
      vs7.reason[nv]? = some
        (if vp = 0#8 ∨ vs6.level[ov]?.getD 0#32 = 0#32 then 0xFFFFFFFF#32
         else if rv ≠ 0xFFFFFFFF#32 ∧ (rv &&& 0x80000000#32) ≠ 0#32 then
           let ot := rv &&& 0x7FFFFFFF#32
           let ov2 := ot.toNat / 2
           if ov2 < h1.cur_vars.toNat ∧
               (vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32) ≠ 0xFFFFFFFF#32 then
             (((vs6.work_stk1[ov2]?.getD 0xFFFFFFFF#32 <<< 1#32) |||
               (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
           else 0xFFFFFFFF#32
         else rv))
    (htrl7 : ∀ i < h1.trail_end.toNat,
      let tl := (vs6.trail[i]?.getD 0#32).toNat
      let mv := (vs6.work_stk1[tl / 2]?.getD 0xFFFFFFFF#32).toNat
      vs7.trail[i]? = some (BitVec.ofNat 32 (2 * mv + tl % 2)) ∧
      ((∀ j, i < j → j < h1.trail_end.toNat →
        (vs6.work_stk1[(vs6.trail[j]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat ≠ mv) →
        (vs7.trail_pos[mv]?.getD 0#32).toNat = i))
    (hlvl_le7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat ≤ h1.cur_level.toNat)
    (hrsn0_7 : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 = 1#8 → (vs7.level[l / 2]?.getD 0#32).toNat = 0 →
      vs7.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32) :
    CompactTrailWitness F_cur ncv.toNat vs2.work_stk2 h7 vs7 := by
  have hncv_le : ncv.toNat ≤ h1.cur_vars.toNat := hbij.ncv_le
  have hdim : ncv.toNat ≤ 2 ^ 30 - 1 := by
    unfold dimacsBound at hmx_lt; omega
  have hmap_bij : ∀ ov < h1.cur_vars.toNat,
      (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat < ncv.toNat →
      let nv := (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat
      nv < ncv.toNat ∧
      vs2.work_stk1[ov]? = some (BitVec.ofNat 32 nv) ∧
      vs2.work_stk2[nv]? = some (BitVec.ofNat 32 ov) := by
    intro ov hov hmv
    obtain hbad | ⟨nv, hnv, _, hm, hi⟩ := hbij.map_ok ov hov
    · simp [hbad] at hmv; omega
    · have hmv_eq : (vs2.work_stk1[ov]?.getD 0xFFFFFFFF#32).toNat = nv := by
        rw [hm, Option.getD_some, bv32_ofNat_toNat (by omega)]
      rw [hmv_eq]
      exact ⟨hnv, hm, hi⟩
  have hinv_bij : ∀ nv < ncv.toNat,
      let ov := (vs2.work_stk2[nv]?.getD 0#32).toNat
      ov < h1.cur_vars.toNat ∧
      vs2.work_stk2[nv]? = some (BitVec.ofNat 32 ov) ∧
      vs2.work_stk1[ov]? = some (BitVec.ofNat 32 nv) := by
    intro nv hnv
    obtain ⟨ov, hov, _, hi, hm⟩ := hbij.inv_ok nv hnv
    have hov_eq : (vs2.work_stk2[nv]?.getD 0#32).toNat = ov := by
      rw [hi, Option.getD_some, bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
    rw [hov_eq]
    exact ⟨hov, hi, hm⟩
  have hvals_lit : ∀ l < 2 * ncv.toNat,
      vs7.values[l]?.getD 0#8 =
        vs1.values[compactUnmapLit vs2.work_stk2 l]?.getD 0#8 := by
    intro l hl
    let nv := l / 2
    have hnv : nv < ncv.toNat := by omega
    obtain ⟨hov_lt, hov_eq, _⟩ := hinv_bij nv hnv
    let ov := (vs2.work_stk2[nv]?.getD 0#32).toNat
    have hl7 := hlvl7 nv hnv
    rw [h6_ws2, h6_lvl, h6_vals] at hl7
    have hcu : compactUnmapLit vs2.work_stk2 l = 2 * ov + l % 2 := by
      unfold compactUnmapLit; simp [nv, ov]
    rw [hcu]
    rcases Nat.mod_two_eq_zero_or_one l with hm | hm
    · rw [show l = 2 * nv from by omega, show (2 * nv) % 2 = 0 from by omega, Nat.add_zero]
      exact congrArg (·.getD 0#8) hl7.2.1
    · rw [show l = 2 * nv + 1 from by omega, show (2 * nv + 1) % 2 = 1 from by omega]
      rcases hl7.2.2 with hsame | ⟨_, hne0, hnegv⟩
      · exact congrArg (·.getD 0#8) hsame
      · rw [hnegv, Option.getD_some]
        rcases hw1.vals_domain (2 * ov) (by omega) with hz | h1v | hff
        · exact absurd hz hne0
        · have hneg1 := (hw1.vals_neg_iff (2 * ov + 1) (by omega)).mpr (by
            rw [two_mul_add1_xor1_c]; exact h1v)
          rw [h1v, hneg1]; decide
        · have hpos1 : vs1.values[2 * ov + 1]?.getD 0#8 = 1#8 := by
            have := (hw1.vals_neg_iff (2 * ov) (by omega)).mp hff
            rw [two_mul_xor1_c] at this; exact this
          rw [hff, hpos1]; decide
  have htrl_i : ∀ i < h1.trail_end.toNat,
      let tl := (vs1.trail[i]?.getD 0#32).toNat
      let v_old := tl / 2
      let mv := (vs2.work_stk1[v_old]?.getD 0xFFFFFFFF#32).toNat
      v_old < h1.cur_vars.toNat ∧ 0 < (vs1.level[v_old]?.getD 0#32).toNat ∧
      mv < ncv.toNat ∧
      vs2.work_stk2[mv]? = some (BitVec.ofNat 32 v_old) ∧
      (vs7.trail[i]?.getD 0#32).toNat = 2 * mv + tl % 2 ∧
      (vs7.trail[i]?.getD 0#32).toNat / 2 = mv ∧
      compactUnmapLit vs2.work_stk2 (vs7.trail[i]?.getD 0#32).toNat = tl := by
    intro i hi
    have htok := hg.trail_ok i hi
    rw [h2_trl, h2_lvl] at htok
    let tl := (vs1.trail[i]?.getD 0#32).toNat
    let v_old := tl / 2
    let mv := (vs2.work_stk1[v_old]?.getD 0xFFFFFFFF#32).toNat
    obtain ⟨hmv, _, hinv_mv⟩ := hmap_bij v_old htok.1 htok.2.2.1
    have ht7 := (htrl7 i hi).1
    rw [h6_trl, h6_ws1] at ht7
    have hlt32 : 2 * mv + tl % 2 < 2 ^ 32 := by omega
    have ht7_nat : (vs7.trail[i]?.getD 0#32).toNat = 2 * mv + tl % 2 := by
      rw [ht7, Option.getD_some, bv32_ofNat_toNat hlt32]
    have ht7_div : (vs7.trail[i]?.getD 0#32).toNat / 2 = mv := by omega
    have hcu : compactUnmapLit vs2.work_stk2 (vs7.trail[i]?.getD 0#32).toNat = tl := by
      unfold compactUnmapLit
      rw [ht7_div, hinv_mv, Option.getD_some,
        bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
      omega
    exact ⟨htok.1, htok.2.1, hmv, hinv_mv, ht7_nat, ht7_div, hcu⟩
  have htr_inj : ∀ i j, i < h1.trail_end.toNat → j < h1.trail_end.toNat →
      (vs7.trail[i]?.getD 0#32).toNat / 2 = (vs7.trail[j]?.getD 0#32).toNat / 2 → i = j := by
    intro i j hi hj heq
    let mi := (vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
    let mj := (vs2.work_stk1[(vs1.trail[j]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
    obtain ⟨hvi, _, hmi_lt, hinv_i, _, hdi, _⟩ := htrl_i i hi
    obtain ⟨hvj, _, hmj_lt, hinv_j, _, hdj, _⟩ := htrl_i j hj
    rw [hdi, hdj] at heq
    have hveq : (vs1.trail[i]?.getD 0#32).toNat / 2 = (vs1.trail[j]?.getD 0#32).toNat / 2 := by
      have heq_m : mi = mj := heq
      have h1_i :
          vs2.work_stk2[mj]? = some (BitVec.ofNat 32 ((vs1.trail[i]?.getD 0#32).toNat / 2)) := by
        simpa only [mi, ← heq_m] using hinv_i
      have h32_i : (vs1.trail[i]?.getD 0#32).toNat / 2 < 2 ^ 32 := by
        unfold dimacsBound at hmx_lt; omega
      have h32_j : (vs1.trail[j]?.getD 0#32).toNat / 2 < 2 ^ 32 := by
        unfold dimacsBound at hmx_lt; omega
      have hnat := congrArg (fun o => (o.getD 0#32).toNat) (h1_i.symm.trans hinv_j)
      simp only [Option.getD_some, bv32_ofNat_toNat h32_i, bv32_ofNat_toNat h32_j] at hnat
      exact hnat
    exact hw1.trail_vars_nodup i j hi hj hveq
  have hlvl_nv : ∀ nv < ncv.toNat,
      (vs7.level[nv]?.getD 0#32).toNat =
      (vs1.level[(vs2.work_stk2[nv]?.getD 0#32).toNat]?.getD 0#32).toNat := by
    intro nv hnv
    have := (hlvl7 nv hnv).1
    rw [h6_ws2, h6_lvl] at this
    exact congrArg (fun o => (o.getD 0#32).toNat) this
  have hpacked_bin_props : ∀ (ot : BitVec 32) (mv : Nat), mv < ncv.toNat →
      let w :=
        (((BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)) &&& 0x7FFFFFFF#32) ||| 0x80000000#32
      w ≠ 0xFFFFFFFF#32 ∧ (w &&& 0x80000000#32) ≠ 0#32 ∧
      (w &&& 0x7FFFFFFF#32).toNat = 2 * mv + ot.toNat % 2 := by
    intro ot mv hmv
    let l := (BitVec.ofNat 32 mv <<< 1#32) ||| (ot &&& 1#32)
    have hl_nat : l.toNat = 2 * mv + ot.toNat % 2 := bv32_lit_pack (by omega) ot
    have hl_lt : l.toNat < 0x7FFFFFFF := by omega
    obtain ⟨h1', h2', h3'⟩ := bv32_bin_word_props hl_lt
    exact ⟨h2', h1', by rw [h3', hl_nat]⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- cur_level_le
    rw [h7_cl, h7_te]; exact hw1.cur_level_le
  · -- trail_lits_lt
    intro i hi
    rw [h7_te] at hi
    obtain ⟨_, _, hmv, _, ht7_nat, _⟩ := htrl_i i hi
    omega
  · -- trail_vars_nodup
    intro i j hi hj heq
    rw [h7_te] at hi hj
    exact htr_inj i j hi hj heq
  · -- trail_vals_true
    intro i hi
    rw [h7_te] at hi
    obtain ⟨_, _, hmv, _, ht7_nat, hdi, hcu⟩ := htrl_i i hi
    have hlt7 : (vs7.trail[i]?.getD 0#32).toNat < 2 * ncv.toNat := by omega
    rw [hvals_lit _ hlt7, hcu]
    exact hw1.trail_vals_true i hi
  · -- vals_pos_on_trail
    intro l hl hv1 hlvl_pos
    rw [hvals_lit l hl] at hv1
    have hnv : l / 2 < ncv.toNat := by omega
    obtain ⟨hov_lt, hov_eq, hm_eq⟩ := hinv_bij (l / 2) hnv
    rw [hlvl_nv (l / 2) hnv] at hlvl_pos
    have hcu_div : compactUnmapLit vs2.work_stk2 l / 2 = (vs2.work_stk2[l / 2]?.getD 0#32).toNat :=
      compactUnmapLit_div2 l
    obtain ⟨i, hi, htrl_eq⟩ := hw1.vals_pos_on_trail (compactUnmapLit vs2.work_stk2 l) (by
      unfold compactUnmapLit; omega) hv1 (by rw [hcu_div]; exact hlvl_pos)
    refine ⟨i, h7_te ▸ hi, ?_⟩
    obtain ⟨_, _, _, _, ht7_nat, _, _⟩ := htrl_i i hi
    have htl_div :
        (vs1.trail[i]?.getD 0#32).toNat / 2 = (vs2.work_stk2[l / 2]?.getD 0#32).toNat := by
      rw [htrl_eq, hcu_div]
    rw [ht7_nat, htl_div, hm_eq, Option.getD_some, bv32_ofNat_toNat (by omega)]
    have hmod : (vs1.trail[i]?.getD 0#32).toNat % 2 = l % 2 := by
      rw [htrl_eq]; exact compactUnmapLit_mod2 l
    omega
  · -- vals_lvl_le
    intro l hl hv1
    rw [h7_cl]; exact hlvl_le7 l hl hv1
  · -- dec_earliest
    exact compactTrailWitness_dec_earliest hw1 hbij hg hrp hmx_lt hcv_le h2_trl h2_lvl h2_rsn
      h7_te h6_lvl h6_vals h6_rsn h6_ws1 h6_ws2 hrsn7 hmap_bij htrl_i hlvl_nv hpacked_bin_props
  · -- levels_inhabited
    intro L h1L hL
    rw [h7_cl] at hL
    obtain ⟨i, hi, hli⟩ := hw1.levels_inhabited L h1L hL
    refine ⟨i, h7_te ▸ hi, ?_⟩
    let mi := (vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
    obtain ⟨_, _, hmi_lt, hinv_i, _, hdi, _⟩ := htrl_i i hi
    rw [hdi, hlvl_nv mi hmi_lt, hinv_i, Option.getD_some,
        bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
    exact hli
  · -- trail_pos_inv
    intro i hi
    rw [h7_te] at hi
    obtain ⟨_, _, hmi_lt, hinv_i, _, hdi, _⟩ := htrl_i i hi
    rw [hdi]
    rw [← h6_trl, ← h6_ws1]
    refine (htrl7 i hi).2 fun j hj_gt hj_lt hne => ?_
    rw [h6_trl, h6_ws1] at hne
    have hcontra : (vs7.trail[j]?.getD 0#32).toNat / 2 = (vs7.trail[i]?.getD 0#32).toNat / 2 := by
      obtain ⟨_, _, _, _, _, hdj, _⟩ := htrl_i j hj_lt
      rw [hdi, hdj]; exact hne
    have hij := htr_inj j i hj_lt hi hcontra
    omega
  · -- vals_level0_rsn_none
    exact hrsn0_7
  · -- frame_trail_lt
    intro L hL
    rw [h7_cl] at hL
    rw [h7_te, h7_ftrl]
    have hlt1 := hw1.frame_trail_lt L hL
    by_cases hL0 : L = 0
    · simp [hL0]
    · rw [ite_eq_right_iff.mpr (fun h => absurd h hL0)]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hL0)] at hlt1
      rw [h6_ftrl, List.getElem?_set_ne (by omega : 0 ≠ L)]; exact hlt1
  · -- frame_trail_mono
    intro L1 L2 h12 h2
    rw [h7_cl] at h2
    rw [h7_ftrl]
    have hm1 := hw1.frame_trail_mono L1 L2 h12 h2
    by_cases hL1 : L1 = 0
    · simp [hL1]
    · have hL2 : L2 ≠ 0 := by omega
      rw [ite_eq_right_iff.mpr (fun h => absurd h hL1),
          ite_eq_right_iff.mpr (fun h => absurd h hL2)]
      rw [ite_eq_right_iff.mpr (fun h => absurd h hL1),
          ite_eq_right_iff.mpr (fun h => absurd h hL2)] at hm1
      rw [h6_ftrl, List.getElem?_set_ne (by omega : 0 ≠ L1),
          List.getElem?_set_ne (by omega : 0 ≠ L2)]; exact hm1
  · -- frame_trail_before_lt
    intro L h1L hL i hi
    rw [h7_cl] at hL
    rw [h7_ftrl, h6_ftrl, List.getElem?_set_ne (by omega : 0 ≠ L)] at hi
    have hlt_i : i < h1.trail_end.toNat := Nat.lt_of_lt_of_le hi (by
      have := hw1.frame_trail_lt L hL; simp [Nat.ne_of_gt h1L] at this; exact this)
    let mi := (vs2.work_stk1[(vs1.trail[i]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat
    obtain ⟨_, _, hmi_lt, hinv_i, _, hdi, _⟩ := htrl_i i hlt_i
    rw [hdi, hlvl_nv mi hmi_lt, hinv_i, Option.getD_some,
        bv32_ofNat_toNat (by unfold dimacsBound at hmx_lt; omega)]
    exact hw1.frame_trail_before_lt L h1L hL i hi
  · -- bin_reason_unmap_entails
    exact compactTrailWitness_bin_reason hw1 hw3m hbij hrp hmx_lt hcv_le h3_te htrl3 hlvl3 hrsn3
      h7_te h6_lvl h6_vals h6_rsn h6_ws1 h6_ws2 hrsn7 hmap_bij hvals_lit htrl_i hlvl_nv
      hpacked_bin_props
  · -- arena_reason_inv
    exact compactTrailWitness_arena_reason hw1 hw3m hbij hrp hmx_lt hcv_le h3_te htrl3 hlvl3 hrsn3
      h7_te h7_al h6_lvl h6_vals h6_rsn h6_ws1 h6_ws2 h7_ar hrsn7 hinv_bij htrl_i hlvl_nv

end LeanQbe.T.Examples.Kissat.Proofs.Compact
