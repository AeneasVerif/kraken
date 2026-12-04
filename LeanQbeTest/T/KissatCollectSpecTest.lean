/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Kissat.Spec.Collect
import LeanQbe.T.Examples.Kissat.Spec.Watch
import LeanQbe.T.Examples.Kissat.Src.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_collect_lit_rank
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_range
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_clauses_range
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_sweep_clause
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_pass2
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_buffered
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_clauses_to_end
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses_impl
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect
import LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses
import LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
import LeanQbe.T.Examples.Kissat.Proof.Collect.ShimMove
import LeanQbe.T.Examples.Kissat.Proof.Collect.ShimMark
import LeanQbe.T.Examples.Kissat.Proof.Collect.ShimC
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Parity & Legacy Entailment Verification for `Collect` (`KissatCollectSpecTest`)

Verifies:
1. `Spec.Collect.specs` (`15` fns) table length and signature parity with `Src.Collect.fns`.
2. `LegacyBridge` / `LegacyBridgeArrSet` entailment (`oldSpec.Le newSpec`) across all `15`
   Collect functions and row-wise `collect_specRowsLe : SpecRowsLe`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.KissatCollectSpecTest

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.Collect
open LeanQbe.T.Examples.Kissat.Proof.Collect.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim

/-! ## 1. Table Length & Signature Parity -/

theorem collect_specs_length :
    Spec.Collect.specs.length = Src.Collect.fns.length := rfl

theorem collect_specs_sigs :
    Spec.Collect.specs.map SpecEntry.sig = Src.Collect.fns.map Fn.sig := rfl

/-! ## 2. Shared Collect Legacy Bridges (`ArrSet`, `FullHdr`, `Watch`, `Arena`) -/

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem keep_nat_eq {n : Nat} (hlt : n < 2 ^ 64) (x : BitVec 64) :
    (if BitVec.ofNat 64 n = x then n else x.toNat) = x.toNat := by
  by_cases h : BitVec.ofNat 64 n = x
  · simp only [h, ↓reduceIte]; rw [← h, ofNat64_toNat_of_lt hlt]
  · simp only [h, ↓reduceIte]

private theorem watchHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchHdrBounds (toFullHdr c s) := by
  have hb := denseHdrBounds_of_legacy hlen
  exact
    { max_vars_lt := hb.max_vars_lt
      wcap_lt := hb.wcap_lt
      cur_vars_le := hb.cur_vars_le
      wlen_le := hb.wlen_le }

private theorem watchArenaBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) : WatchArenaBounds (toFullHdr c s) := by
  have hb := denseHdrBounds_of_legacy hlen
  exact
    { hdr := watchHdrBounds_of_legacy hlen
      arena_cap_lt := hb.arena_cap_lt
      arena_len_le := hb.arena_len_le }

private theorem close_fullMem_arrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hnd : as.Nodup) (hhdr : toFullHdr c s' = h') (hcfg : (toFullHdr c s).CfgEq h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a)
    (hm' : (Eq (h'.At c.hdr) ⋆ ArrSet h' as vs' ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    (FullMem c s' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd, hhdr]
  have h1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have h2 : ArrSet h' (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s') =
      ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ as)) (toArrVals s) := by
    rw [← ArrSet.congr_hdr hcfg]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  rw [h1, h2]
  simpa only [sep_assoc] using hm'

private theorem lengthsOk_of_collectArrSet {c : FullCfg} {s s' : FullState} {h' : FullHdr}
    {as : List ArrayFieldTag} {vs' : ArrVals}
    (hlen : s.LengthsOk c) (hcfg : (toFullHdr c s).CfgEq h')
    (hmin : .min_stk ∉ as)
    (hcur_ge : s.core.cur_vars ≤ s'.core.cur_vars)
    (hcur_le : s'.core.cur_vars ≤ c.max_vars)
    (hal_le : s'.core.arena_len ≤ c.arena_cap)
    (hwl_le : s'.core.wlen ≤ c.wcap)
    (hte_le : s'.core.trail_end ≤ s'.core.cur_vars)
    (hpr_le : s'.core.propagated ≤ s'.core.trail_end)
    (htl_le : s'.core.tmp_len ≤ c.max_vars)
    (hmc_le : s'.core.min_clr_len ≤ c.max_vars)
    (hlens' : ArrLensOk h' as vs')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s) a) :
    s'.LengthsOk c := by
  have hlens_orig := arrLensOk_of_legacy hlen hmin (as := as)
  have harr : ∀ a : ArrayField, (a.get s').length = (a.get s).length := by
    intro a
    have hget : ∀ st : FullState, (a.get st).length = ((toArrVals st) a.toTag).length := by
      intro st; cases a <;> rfl
    rw [hget s', hget s]
    by_cases hm : a.toTag ∈ as
    · rw [hin a.toTag hm, hlens' a.toTag hm, expectedArrLen_congr_hdr hcfg a.toTag,
        ← hlens_orig a.toTag hm]
    · rw [hout a.toTag hm]
  exact lengthsOk_of_arrays hlen harr
    hcur_ge hcur_le hal_le hwl_le hte_le hpr_le htl_le hmc_le

private theorem arenaVarsNodup_of_perm {alen : Nat} {ar ar' : List (BitVec 32)}
    (hperm : Spec.Dense.ArenaPermEq alen ar ar')
    (hnd : Spec.Dense.ArenaVarsNodup alen ar) :
    Spec.Dense.ArenaVarsNodup alen ar' := fun r hr hng => by
  rw [hperm.1] at hr
  have hmeta := hperm.2 r hr
  rw [hmeta.2.1] at hng
  exact (hmeta.2.2.map (· / 2)).nodup_iff.mpr (hnd r hr hng)

private theorem denseWatchSliceOk_to_watch {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : DenseWatchSliceOk F_cur cv al ar wstk lit p rem) :
    WatchSliceOk F_cur cv al ar wstk lit p rem := by
  induction h with
  | empty => exact .empty
  | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  | occ h1 h2 h3 _ h4 h5 _ ih => exact .large h1 h2 h3 h4 h5 ih

private theorem watchSliceLtOk_to_legacy {keep : Nat} {F_cur : List (List Nat)}
    {k : FullCoreState} {lit p rem : Nat}
    (h : Spec.Collect.WatchSliceLtOk keep F_cur k.cur_vars k.arena_len k.arena k.wstk lit p rem)
    (hwok : 0 < keep → Arena.arenaWatchLargePairsOk (arenaClauseRefs k.arena k.arena_len)
      k.arena k.oom k.cur_vars lit (Arena.arenaWatchLargePairs k.wstk p rem)) :
    Proof.Collect.Spec.WatchSliceLtOk keep F_cur k lit p rem := by
  have hrefs := arenaClauseRefs_eq_legacy k
  revert hwok
  induction h with
  | empty => intro _; exact .empty
  | @bin p rem w0 h1 h2 h3 h4 h5 _ ih =>
    intro hwok
    have hwok' : 0 < keep → Arena.arenaWatchLargePairsOk (arenaClauseRefs k.arena k.arena_len)
        k.arena k.oom k.cur_vars lit (Arena.arenaWatchLargePairs k.wstk (p + 1) rem) :=
      fun hk => by
        have hp := hwok hk
        rw [← watchLargePairs_eq_arena] at hp ⊢
        unfold Proof.Spec.watchLargePairs at hp
        simpa only [h1, Option.getD_some, beq_iff_eq, h2, ↓reduceIte] using hp
    exact .bin h1 h2 h3 h4 h5 (ih hwok')
  | @large p rem w0 cref h1 h2 h3 h4 h5 h6 _ ih =>
    intro hwok
    have hstep : Arena.arenaWatchLargePairs k.wstk p (rem + 2) =
        (w0, cref) :: Arena.arenaWatchLargePairs k.wstk (p + 2) rem := by
      simp [Arena.arenaWatchLargePairs, h1, h2, h3]
    have hpair := hwok (by omega)
    rw [hstep] at hpair
    obtain ⟨hnodup, hmem⟩ := hpair
    have hhead := hmem (w0, cref) List.mem_cons_self
    have hwok' : 0 < keep → Arena.arenaWatchLargePairsOk (arenaClauseRefs k.arena k.arena_len)
        k.arena k.oom k.cur_vars lit (Arena.arenaWatchLargePairs k.wstk (p + 2) rem) :=
      fun _ => ⟨(List.nodup_cons.mp hnodup).2, fun pr hp => hmem pr (List.mem_cons_of_mem _ hp)⟩
    refine .large h1 h2 h3 h4 h5 (hrefs ▸ h6) hhead.1 (fun hoom hgarb => ?_) (fun pr hpr => ?_)
      (ih hwok')
    · unfold fullArenaClauseGarbCore fullArenaHdrCore at hgarb
      exact hhead.2.2 hoom hgarb
    · rw [watchLargePairs_eq_arena] at hpr
      intro heq
      exact (List.nodup_cons.mp hnodup).1 (List.mem_map.mpr ⟨pr, hpr, heq⟩)

private theorem watchLargePairs_nil_of_bin {wstk : List (BitVec 32)} :
    ∀ sz p, (∀ i < sz, (wstk[p + i]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32) →
      Proof.Spec.watchLargePairs wstk p sz = []
  | 0, _, _ => rfl
  | sz + 1, p, h => by
    unfold Proof.Spec.watchLargePairs
    have h0 : (wstk[p]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32 := by
      simpa only [Nat.add_zero] using h 0 (Nat.zero_lt_succ sz)
    simpa only [beq_iff_eq, h0, ↓reduceIte] using watchLargePairs_nil_of_bin sz (p + 1)
      fun i hi => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (Nat.succ_lt_succ hi)

private theorem lengthsOk_with_mode {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (dm oom : BitVec 64) :
    ({ s with core := { s.core with oom := oom, dense_mode := dm } } : FullState).LengthsOk c :=
  { hlen with core_ok := by cases hlen.core_ok; constructor <;> assumption }

private theorem denseWatchLargeOk_of_fullBinOnly {c : FullCfg} {F_cur : List (List Nat)}
    {s : FullState} (hlen : s.LengthsOk c) (hbin : FullBinOnlyWatchesInv F_cur s.core) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
  intro _ l hl
  have hcv := (hdr_cur_toNat_eqs c s hlen).1
  have hnil := watchLargePairs_nil_of_bin (fullWatchSizeCore s.core l) (fullWatchOffCore s.core l)
    fun i hi => (hbin.2 l (hcv ▸ hl) i hi).1
  have hnil' : Arena.arenaWatchLargePairs (toArrVals s).watch_stk
      (watchOff (toArrVals s).watch_vec l) (watchSize (toArrVals s).watch_vec l) = [] := by
    rw [← watchLargePairs_eq_arena]; exact hnil
  rw [hnil']
  exact ⟨List.nodup_nil, fun _ h => by cases h⟩

private theorem binOnlyWatchesInv_to_full {F_cur : List (List Nat)} {k : FullCoreState}
    (h : Spec.Collect.BinOnlyWatchesInv F_cur k.cur_vars k.wlen k.wvec k.wstk) :
    FullBinOnlyWatchesInv F_cur k ∧ Proof.Spec.DenseWatchesInv F_cur k ∧
    Proof.Spec.ModeWatchesInv F_cur k := by
  have hlay := watchStackLayout_to_legacy h.layout
  have hbin : ∀ l < 2 * k.cur_vars, ∀ p rem,
      Spec.Collect.BinOnlyWatchSliceOk F_cur k.cur_vars k.wstk l p rem →
      ∀ idx < rem,
        let w := k.wstk[p + idx]?.getD 0#32
        (w &&& 0x80000000#32) ≠ 0#32 ∧ (w &&& 0x7FFFFFFF#32).toNat < 2 * k.cur_vars ∧
        (cnfOfClauses F_cur).EntailsClause (cnfClause [l, (w &&& 0x7FFFFFFF#32).toNat]) := by
    intro l _ p rem hs
    induction hs with
    | empty => intro idx hlt; exact absurd hlt (Nat.not_lt_zero _)
    | @bin p rem w0 hp hf hne hlt hent _ ih =>
      intro idx hi
      cases idx with
      | zero => simpa [hp] using ⟨hf, hlt, hent⟩
      | succ j =>
        rw [show p + (j + 1) = (p + 1) + j by omega]
        exact ih j (Nat.lt_of_succ_lt_succ hi)
  have hfull : FullBinOnlyWatchesInv F_cur k :=
    ⟨hlay, fun l hl i hi => hbin l hl _ _ (h.slices l hl) i hi⟩
  have to_dense : ∀ {l p rem},
      Spec.Collect.BinOnlyWatchSliceOk F_cur k.cur_vars k.wstk l p rem →
      Proof.Spec.DenseWatchSliceOk F_cur k l p rem := by
    intro l p rem hs
    induction hs with
    | empty => exact .empty
    | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  have to_watch : ∀ {l p rem},
      Spec.Collect.BinOnlyWatchSliceOk F_cur k.cur_vars k.wstk l p rem →
      Proof.Spec.WatchSliceOk F_cur k l p rem := by
    intro l p rem hs
    induction hs with
    | empty => exact .empty
    | bin h1 h2 h3 h4 h5 _ ih => exact .bin h1 h2 h3 h4 h5 ih
  have hdw : Proof.Spec.DenseWatchesInv F_cur k :=
    ⟨hlay, fun l hl => to_dense (h.slices l hl)⟩
  have hw : Proof.Spec.WatchesInv F_cur k :=
    ⟨hlay, fun l hl => to_watch (h.slices l hl)⟩
  have hmw : Proof.Spec.ModeWatchesInv F_cur k := by
    unfold Proof.Spec.ModeWatchesInv
    split
    · exact hw
    · exact hdw
  exact ⟨hfull, hdw, hmw⟩

private theorem binOnlyWatchesInv_of_full {F_cur : List (List Nat)} {k : FullCoreState}
    (h : FullBinOnlyWatchesInv F_cur k) :
    Spec.Collect.BinOnlyWatchesInv F_cur k.cur_vars k.wlen k.wvec k.wstk := by
  refine ⟨watchStackLayout_of_legacy h.1, fun l hl => ?_⟩
  let off := fullWatchOffCore k l
  let sz := fullWatchSizeCore k l
  have go : ∀ rem, rem ≤ sz →
      Spec.Collect.BinOnlyWatchSliceOk F_cur k.cur_vars k.wstk l (off + (sz - rem)) rem := by
    intro rem hle
    induction rem with
    | zero => exact .empty
    | succ r ih =>
      have hi : sz - (r + 1) < sz := by omega
      obtain ⟨hf, hlt, hent⟩ := h.2 l hl (sz - (r + 1)) hi
      have hsome : ∃ w0, k.wstk[off + (sz - (r + 1))]? = some w0 := by
        cases hw : k.wstk[off + (sz - (r + 1))]? with
        | none => rw [hw, Option.getD_none] at hf; exact absurd rfl hf
        | some w0 => exact ⟨w0, rfl⟩
      obtain ⟨w0, hw0⟩ := hsome
      have hne : w0 ≠ 0xFFFFFFFF#32 := by
        have hns := h.1.no_sentinel l hl (sz - (r + 1)) hi
        rw [hw0] at hns; exact fun heq => hns (congrArg some heq)
      rw [hw0, Option.getD_some] at hf hlt hent
      have hrest := ih (by omega)
      rw [show off + (sz - r) = off + (sz - (r + 1)) + 1 by omega] at hrest
      exact .bin hw0 hf hne hlt hent hrest
  simpa [off, sz, watchOff, watchSize, fullWatchOffCore, fullWatchSizeCore] using
    go sz (Nat.le_refl _)

private theorem fullWitnessInv_of_watches {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {k k' : FullCoreState}
    (hw : FullWitnessInv c F0 F_cur k)
    (hmw' : Proof.Spec.ModeWatchesInv F_cur k')
    (hbcp' : FullBcpInv k')
    (hcv : k'.cur_vars = k.cur_vars) (hal : k'.arena_len = k.arena_len)
    (har : k'.arena = k.arena) (hinc : k'.inconsistent = k.inconsistent)
    (hcl : k'.cur_level = k.cur_level) (hte : k'.trail_end = k.trail_end)
    (hva : k'.vals = k.vals) (hlv : k'.lvl = k.lvl) (hrs : k'.rsns = k.rsns)
    (htr : k'.trl = k.trl) (htp : k'.trail_pos = k.trail_pos)
    (hft : k'.frame_trail = k.frame_trail) (hfd : k'.frame_dec = k.frame_dec) :
    FullWitnessInv c F0 F_cur k' :=
  { ext_sound := hcv.symm ▸ hw.ext_sound
    inconsistent_sound := hinc.symm ▸ hw.inconsistent_sound
    arena := arenaClausesInv_to_legacy (by
      change Spec.Dense.ArenaClausesInv F_cur k'.cur_vars k'.arena_len k'.arena
      rw [hcv, hal, har]
      exact arenaClausesInv_of_legacy hw.arena)
    watches := hmw'
    cur_level_le := by rw [hcl, hte]; exact hw.cur_level_le
    trail_lits_lt := by rw [hte, hcv, htr]; exact hw.trail_lits_lt
    trail_vars_nodup := by rw [hte, htr]; exact hw.trail_vars_nodup
    vals_domain := by rw [hcv, hva]; exact hw.vals_domain
    vals_true_iff := by rw [hcv, hva, hte, htr]; exact hw.vals_true_iff
    vals_false_iff := by rw [hcv, hva, hte, htr]; exact hw.vals_false_iff
    lvl_le := by rw [hte, hcl, hlv, htr]; exact hw.lvl_le
    dec_earliest := by rw [hte, hlv, hrs, htr]; exact hw.dec_earliest
    levels_inhabited := by rw [hcl, hte, hlv, htr]; exact hw.levels_inhabited
    level0_sound := by rw [hte, hlv, htr]; exact hw.level0_sound
    trail_pos_inv := by rw [hte, htp, htr]; exact hw.trail_pos_inv
    level0_rsn_none := by rw [hte, hlv, hrs, htr]; exact hw.level0_rsn_none
    frame_trail_lt := by rw [hcl, hte, hft]; exact hw.frame_trail_lt
    frame_trail_mono := by rw [hcl, hft]; exact hw.frame_trail_mono
    frame_trail_before_lt := by rw [hcl, hft, hlv, htr]; exact hw.frame_trail_before_lt
    frame_dec_lt := by rw [hcl, hcv, hfd]; exact hw.frame_dec_lt
    reason_inv := fun idx hidx hne => by
      rw [hte] at hidx
      have hne0 :
          k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 := by
        rwa [htr, hrs] at hne
      have hr := hw.reason_inv idx hidx hne0
      dsimp only at hr ⊢
      have href : fullArenaClauseRefsCore k' = fullArenaClauseRefsCore k := by
        rw [← arenaClauseRefs_eq_legacy k', ← arenaClauseRefs_eq_legacy k, har, hal]
      have hgarb : ∀ r, fullArenaClauseGarbCore k' r = fullArenaClauseGarbCore k r := fun r => by
        unfold fullArenaClauseGarbCore fullArenaHdrCore; rw [har]
      have hlits : ∀ r, fullArenaClauseLitsCore k' r = fullArenaClauseLitsCore k r := fun r => by
        change ((k'.arena.drop (r + 3)).take (k'.arena[r + 2]?.getD 0#32).toNat).map BitVec.toNat =
          ((k.arena.drop (r + 3)).take (k.arena[r + 2]?.getD 0#32).toNat).map BitVec.toNat
        rw [har]
      rw [htr, hrs]
      by_cases hbin :
          (k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) ≠
            0#32
      · simp only [eq_true hbin, ↓reduceIte] at hr ⊢
        rwa [hcv, hlv]
      · simp only [eq_false hbin, ↓reduceIte] at hr ⊢
        rw [href, hgarb, hlits, hlv]
        exact hr
    reason_lit_mem := fun idx hidx hne hlg => by
      rw [hte] at hidx
      rw [htr, hrs] at hne hlg ⊢
      have hm := hw.reason_lit_mem idx hidx hne hlg
      change (k.trl[idx]?.getD 0#32).toNat ∈
        ((k'.arena.drop ((k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat +
          3)).take (k'.arena[(k.rsns[(k.trl[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat +
          2]?.getD 0#32).toNat).map BitVec.toNat
      rw [har]; exact hm
    bcp_ok := hbcp' }

private theorem collectFlushArrs_nodup : collectFlushArrs.Nodup := by decide
private theorem collectRewatchArrs_nodup : collectRewatchArrs.Nodup := by decide
private theorem collectSweepClauseArrs_nodup : collectSweepClauseArrs.Nodup := by decide
private theorem sparseCollectArrs_nodup : sparseCollectArrs.Nodup := by decide

private theorem collectReasonsMarked_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (h : FullReasonsMarked s) :
    CollectReasonsMarked (toFullHdr c s) (toArrVals s) := by
  obtain ⟨_, _, _, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  intro idx hidx
  rw [hte] at hidx
  exact h idx hidx

private def pickCollectArr (as : List ArrayFieldTag) (s : FullState) (vs : ArrVals)
    (a : ArrayFieldTag) : List (Val a.elemTy) :=
  if a ∈ as then vs a else (toArrVals s) a

private def patchCollectArrs (as : List ArrayFieldTag) (s : FullState) (vs : ArrVals) :
    FullState :=
  { core :=
      { s.core with
        vals := pickCollectArr as s vs .values
        flags := pickCollectArr as s vs .flags
        lvl := pickCollectArr as s vs .level
        rsns := pickCollectArr as s vs .reason
        trl := pickCollectArr as s vs .trail
        trail_pos := pickCollectArr as s vs .trail_pos
        wvec := pickCollectArr as s vs .watch_vec
        arena := pickCollectArr as s vs .arena
        wstk := pickCollectArr as s vs .watch_stk }
    scratch :=
      { s.scratch with
        phases := pickCollectArr as s vs .phases
        wsort := pickCollectArr as s vs .wsort
        last_learned := pickCollectArr as s vs .last_learned
        scratch_buf := pickCollectArr as s vs .scratch_buf } }

private theorem toArrVals_patchCollectArrs {as : List ArrayFieldTag} {s : FullState}
    {vs : ArrVals} (hsub : ∀ a ∈ as, a ∈ sparseCollectArrs) :
    (∀ a ∈ as, (toArrVals (patchCollectArrs as s vs)) a = vs a) ∧
    (∀ a ∉ as, (toArrVals (patchCollectArrs as s vs)) a = (toArrVals s) a) := by
  constructor
  · intro a ha
    have hs := hsub a ha
    rcases (by simpa [sparseCollectArrs, collectSweepClauseArrs] using hs :
      a = .arena ∨ a = .flags ∨ a = .level ∨ a = .values ∨ a = .reason ∨ a = .trail ∨
      a = .trail_pos ∨ a = .phases ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort ∨
      a = .last_learned ∨ a = .scratch_buf) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ArrVals.get, toArrVals, patchCollectArrs, pickCollectArr, ha] <;> rfl
  · intro a ha
    cases a <;> simp [ArrVals.get, toArrVals, patchCollectArrs, pickCollectArr, ha] <;> rfl

private theorem collectFlushArrs_sub : ∀ a ∈ collectFlushArrs, a ∈ sparseCollectArrs := by
  intro a ha; simp [collectFlushArrs] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl <;> decide

private theorem collectRewatchArrs_sub : ∀ a ∈ collectRewatchArrs, a ∈ sparseCollectArrs := by
  intro a ha; simp [collectRewatchArrs] at ha
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private theorem collectSweepClauseArrs_sub :
    ∀ a ∈ collectSweepClauseArrs, a ∈ sparseCollectArrs := by
  intro a ha; simp [sparseCollectArrs, ha]

/-- Shared post-state reconstructor for `collectFlushArrs` (`flushBinaryWatches*`). -/
private theorem close_collectFlush {c : FullCfg} {s : FullState}
    {wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' nb' : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hlen : s.LengthsOk c)
    (hb' : WatchHdrBounds (collectFlushHdr (toFullHdr c s) wlen' wu' nb'))
    (hlens' : ArrLensOk (collectFlushHdr (toFullHdr c s) wlen' wu' nb') collectFlushArrs
      ((((toArrVals s).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'))
    (hm' : (Eq ((collectFlushHdr (toFullHdr c s) wlen' wu' nb').At c.hdr) ⋆
      ArrSet (collectFlushHdr (toFullHdr c s) wlen' wu' nb') collectFlushArrs
        ((((toArrVals s).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort') ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectFlushArrs)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    let s' : FullState :=
      { s with
        core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat,
                              wusable := wu', num_binary := nb' }
        scratch := { s.scratch with wsort := wsort' } }
    s'.LengthsOk c ∧ (FullMem c s' ⋆ R) m' := by
  let vs' := (((toArrVals s).set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat,
                            wusable := wu', num_binary := nb' }
      scratch := { s.scratch with wsort := wsort' } }
  have hin : ∀ a ∈ collectFlushArrs, (toArrVals s') a = vs' a := fun a ha => by
    rcases (by simpa [collectFlushArrs] using ha :
      a = .values ∨ a = .level ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort) with
      rfl | rfl | rfl | rfl | rfl <;> rfl
  have hout : ∀ a ∉ collectFlushArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = collectFlushHdr (toFullHdr c s) wlen' wu' nb' := by
    let s0 : FullState :=
      { s with core := { s.core with wvec := wvec', wstk := wstk' }
               scratch := { s.scratch with wsort := wsort' } }
    have h1 := toFullHdr_setWord .wlen rfl c s0 wlen'
    have h2 := toFullHdr_setWord .wusable rfl c (HdrWordField.wlen.set s0 wlen') wu'
    have h3 := toFullHdr_setWord .num_binary rfl c
      (HdrWordField.wusable.set (HdrWordField.wlen.set s0 wlen') wu') nb'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    rw [← h1] at h2
    rw [← h2] at h3
    simpa only [FullHdr.setWord, HdrWordField.set, collectFlushHdr, s', s0] using h3.symm
  have hwc : (toFullHdr c s).wcap.toNat = c.wcap := (hdr_cap_toNat_eqs c s).2.2.1
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_collectArrSet hlen rfl (by decide) (Nat.le_refl _)
      hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le (hwc ▸ hb'.wlen_le)
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le hlens' hin hout
  exact ⟨hlen', close_fullMem_arrSet collectFlushArrs_nodup hhdr rfl hin hout hm'⟩

/-- Shared post-state reconstructor for `collectRewatchArrs`. -/
private theorem close_collectRewatch {c : FullCfg} {s : FullState}
    {arena' wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' oom' : BitVec 64}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hlen : s.LengthsOk c)
    (hb' : WatchArenaBounds (collectRewatchHdr (toFullHdr c s) wlen' wu' oom'))
    (hlens' : ArrLensOk (collectRewatchHdr (toFullHdr c s) wlen' wu' oom') collectRewatchArrs
      (((((toArrVals s).set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set
        .wsort wsort'))
    (hm' : (Eq ((collectRewatchHdr (toFullHdr c s) wlen' wu' oom').At c.hdr) ⋆
      ArrSet (collectRewatchHdr (toFullHdr c s) wlen' wu' oom') collectRewatchArrs
        (((((toArrVals s).set .arena arena').set .watch_vec wvec').set .watch_stk wstk').set
          .wsort wsort') ⋆
      (ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectRewatchArrs)) (toArrVals s) ⋆
        c.pad ⋆ R)) m') :
    let s' : FullState :=
      { s with
        core := { s.core with arena := arena', wvec := wvec', wstk := wstk',
                              wlen := wlen'.toNat, wusable := wu', oom := oom' }
        scratch := { s.scratch with wsort := wsort' } }
    s'.LengthsOk c ∧ (FullMem c s' ⋆ R) m' := by
  let vs' := ((((toArrVals s).set .arena arena').set .watch_vec wvec').set
    .watch_stk wstk').set .wsort wsort'
  let s' : FullState :=
    { s with
      core := { s.core with arena := arena', wvec := wvec', wstk := wstk',
                            wlen := wlen'.toNat, wusable := wu', oom := oom' }
      scratch := { s.scratch with wsort := wsort' } }
  have hin : ∀ a ∈ collectRewatchArrs, (toArrVals s') a = vs' a := fun a ha => by
    rcases (by simpa [collectRewatchArrs] using ha :
      a = .arena ∨ a = .values ∨ a = .level ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort) with
      rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have hout : ∀ a ∉ collectRewatchArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    cases a <;> first | rfl | exact absurd (by decide) ha
  have hhdr : toFullHdr c s' = collectRewatchHdr (toFullHdr c s) wlen' wu' oom' := by
    let s0 : FullState :=
      { s with core := { s.core with arena := arena', wvec := wvec', wstk := wstk' }
               scratch := { s.scratch with wsort := wsort' } }
    have h1 := toFullHdr_setWord .wlen rfl c s0 wlen'
    have h2 := toFullHdr_setWord .wusable rfl c (HdrWordField.wlen.set s0 wlen') wu'
    have h3 := toFullHdr_setWord .oom rfl c
      (HdrWordField.wusable.set (HdrWordField.wlen.set s0 wlen') wu') oom'
    rw [show toFullHdr c s0 = toFullHdr c s from rfl] at h1
    rw [← h1] at h2
    rw [← h2] at h3
    simpa only [FullHdr.setWord, HdrWordField.set, collectRewatchHdr, s', s0] using h3.symm
  have hwc : (toFullHdr c s).wcap.toNat = c.wcap := (hdr_cap_toNat_eqs c s).2.2.1
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_collectArrSet hlen rfl (by decide) (Nat.le_refl _)
      hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le (hwc ▸ hb'.hdr.wlen_le)
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le hlens' hin hout
  exact ⟨hlen', close_fullMem_arrSet collectRewatchArrs_nodup hhdr rfl hin hout hm'⟩

/-! ## 3. All `15` `LegacyBridge` Entailment Proofs (`oldSpec.Le newSpec`) -/

/-- `0`: `kissat_collect_lit_rank`. -/
theorem collectLitRank_legacy_le :
    fullLitRankSpec.Le collectLitRankSpec :=
  LeanQbe.T.Examples.Kissat.Proof.Collect.ShimC.collectLitRank_legacy_le

/-- `1`: `kissat_flush_binary_watches_range`. -/
theorem flushBinaryWatchesRange_legacy_le :
    fullSweepBinsRangeSpec.Le flushBinaryWatchesRangeSpec := by
  rintro ⟨hp, keep_before, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hdm, hw, hm, hQ⟩
  obtain ⟨dm0, oom0, hdm_or, hdkp_eq, hw_dm⟩ := hw
  let s_dm : FullState := { s with core := { s.core with oom := oom0, dense_mode := dm0 } }
  have hlen_dm : s_dm.LengthsOk c := lengthsOk_with_mode hlen dm0 oom0
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hmw0 : Spec.Dense.ModeWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
      s.core.dense_mode s.core.arena s.core.wvec s.core.wstk := by
    have hm_dm : Spec.Dense.ModeWatchesInv F_cur s.core.cur_vars s.core.arena_len s.core.wlen
        dm0 s.core.arena s.core.wvec s.core.wstk := modeWatchesInv_of_legacy hw_dm.watches
    unfold Spec.Dense.ModeWatchesInv at hm_dm ⊢
    by_cases h0 : dm0 = 0#64
    · have hk0 : s.core.dense_mode = 0#64 := by
        rcases hdm_or with h | h
        · exact h
        · exact h0 ▸ h.symm
      rw [ite_eq_left hk0]
      rw [ite_eq_left h0] at hm_dm
      exact hm_dm
    · rw [ite_eq_right h0] at hm_dm
      rcases hdm_or with hk0 | hsame
      · rw [ite_eq_left hk0]
        exact ⟨hm_dm.layout, fun l hl => denseWatchSliceOk_to_watch (hm_dm.slices l hl)⟩
      · rwa [← hsame, ite_eq_right h0]
  have hok0 : 0 < keep_before.toNat → ∀ l < 2 * (toFullHdr c s).cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs s.core.arena s.core.arena_len)
        s.core.arena (toFullHdr c s).oom (toFullHdr c s).cur_vars.toNat l
        (Arena.arenaWatchLargePairs (toArrVals s).watch_stk
          (watchOff (toArrVals s).watch_vec l) (watchSize (toArrVals s).watch_vec l)) := by
    intro hkp l hl
    obtain ⟨hdm0, hoom0⟩ := hdkp_eq hkp
    have hbcp0 : FullBcpInv s.core := by
      have h' := hw_dm.bcp_ok
      rw [hdm0, ← hdm hkp, hoom0] at h'
      exact h'
    have hres := denseWatchLargeOk_of_legacy hlen hbcp0 (hdm hkp) l hl
    rwa [hal] at hres
  rw [fullMem_carve_arrSet c s collectFlushArrs collectFlushArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectFlushArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide), hdm,
    by rw [hcv, hwl]; exact hmw0, hok0,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m' _ _ hb' hlens' hlay' hmw' hlt' hok' hm'
  obtain ⟨hlen', hm_close⟩ := close_collectFlush hlen hb' hlens' hm'
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat,
                            wusable := wu', num_binary := nb' }
      scratch := { s.scratch with wsort := wsort' } }
  have hmw_leg : Proof.Spec.ModeWatchesInv F_cur s'.core :=
    modeWatchesInv_to_legacy (by
      change Spec.Dense.ModeWatchesInv F_cur s.core.cur_vars s.core.arena_len wlen'.toNat
        s.core.dense_mode s.core.arena wvec' wstk'
      exact hcv ▸ hmw')
  have hwat' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    intro hdm' l hl
    have hdm_fl : (collectFlushHdr (toFullHdr c s) wlen' wu' nb').dense_mode = 0#64 := hdm'
    have hcv_fl : (collectFlushHdr (toFullHdr c s) wlen' wu' nb').cur_vars =
        (toFullHdr c s').cur_vars := rfl
    have hoom_fl : (collectFlushHdr (toFullHdr c s) wlen' wu' nb').oom =
        (toFullHdr c s').oom := rfl
    have hal_s' : (toFullHdr c s').arena_len.toNat = s.core.arena_len := hal
    have hres := hok' hdm_fl l (hcv_fl ▸ hl)
    dsimp only [toArrVals]
    rwa [hal_s', ← hoom_fl, ← hcv_fl]
  have hbcp' : FullBcpInv s'.core := fullBcpInv_of_dense hlen'
    (show Arena.arenaLargeSrchOk
        (arenaClauseRefs (toArrVals s').arena (toFullHdr c s').arena_len.toNat)
        (toArrVals s').arena from (coreWitnessInv_of_legacy hlen_dm hw_dm).srch_ok)
    hwat'
  have hw' := fullWitnessInv_of_watches hw_dm hmw_leg hbcp'
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hlay_leg := watchStackLayout_to_legacy (k := s'.core) (by
    change Spec.Dense.WatchStackLayout s.core.cur_vars wlen'.toNat wvec' wstk'
    exact hcv ▸ hlay')
  have hlt_leg : ∀ l < 2 * s.core.cur_vars,
      Proof.Collect.Spec.WatchSliceLtOk keep_before.toNat F_cur s'.core l
        (fullWatchOff s' l) (fullWatchSize s' l) := fun l hl =>
    watchSliceLtOk_to_legacy (hcv ▸ hlt' l (hcv.symm ▸ hl)) (fun hkp => by
      have hdm_fl : (collectFlushHdr (toFullHdr c s) wlen' wu' nb').dense_mode = 0#64 := hdm hkp
      have hres := hok' hdm_fl l (hcv.symm ▸ hl)
      have hcv_fl : (collectFlushHdr (toFullHdr c s) wlen' wu' nb').cur_vars.toNat =
          s.core.cur_vars := hcv
      have hoom_fl : (collectFlushHdr (toFullHdr c s) wlen' wu' nb').oom = s.core.oom := rfl
      rw [hcv_fl, hoom_fl] at hres
      exact hres)
  exact hQ wvec' wstk' wlen'.toNat wu' nb' wsort' m' hlen' hlay_leg hlt_leg hw' hm_close

/-- `2`: `kissat_rewatch_clauses_range`. -/
theorem rewatchClausesRange_legacy_le :
    fullRewatchRangeSpec.Le rewatchClausesRangeSpec := by
  rintro ⟨hp, start, dst, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hst_le, hst_mem, hdst_eq, hw, hnd, hdm, hlt_pre,
      ⟨hno_sg, hm, hQ⟩⟩
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  rw [fullMem_carve_arrSet c s collectRewatchArrs collectRewatchArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectRewatchArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchArenaBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    hal ▸ hst_le,
    fun hlt => by dsimp only [toArrVals]; rw [hal, hrefs]; exact hst_mem (hal.symm ▸ hlt),
    hal ▸ hdst_eq, hdm,
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    (coreWitnessInv_of_legacy hlen hw).srch_ok,
    denseWatchLargeOk_of_legacy hlen hw.bcp_ok,
    (fun l hl pr hpr => hlt_pre l (hcv ▸ hl) pr (watchLargePairs_eq_arena _ _ ▸ hpr)),
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw.arena,
    by rw [hcv, hal, hwl]; exact watchesInv_of_legacy (by
      have := hw.watches; unfold Proof.Spec.ModeWatchesInv at this
      simpa [hdm] using this),
    fun r hr => by
      have hr0 : r ∈ fullArenaClauseRefs s := by
        change r ∈ fullArenaClauseRefsCore s.core
        rw [← hrefs, ← hal]; exact hr
      exact ⟨(hno_sg r hr0).2, (hno_sg r hr0).1⟩,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok arena' wvec' wstk' wsort' wlen' wu' oom' m' _ _ hb' hlens' har' hwat' hperm _
    hsrch' hdwl' hf ok_eq hm'
  obtain ⟨hlen', hm_close⟩ := close_collectRewatch hlen hb' hlens' hm'
  let s' : FullState :=
    { s with
      core := { s.core with arena := arena', wvec := wvec', wstk := wstk',
                            wlen := wlen'.toNat, wusable := wu', oom := oom' }
      scratch := { s.scratch with wsort := wsort' } }
  have hperm_leg : FullArenaPermEq s.core s'.core :=
    arenaPermEq_to_legacy rfl (by
      change Spec.Dense.ArenaPermEq s.core.arena_len s.core.arena arena'
      exact hal ▸ hperm)
  have har_leg : FullArenaClausesInv c F_cur s'.core :=
    arenaClausesInv_to_legacy (hcv ▸ hal ▸ har')
  have hwat_leg : Proof.Spec.WatchesInv F_cur s'.core :=
    watchesInv_to_legacy (hcv ▸ hal ▸ hwat')
  have hmw_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    unfold Proof.Spec.ModeWatchesInv
    simpa [s', hdm] using hwat_leg
  have hbcp' : FullBcpInv s'.core := fullBcpInv_of_dense hlen' hsrch' hdwl'
  have hw' := fullWitnessInv_of_arenaPermEq_watches hw har_leg hmw_leg hbcp' hperm_leg
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hnd' : FullArenaVarsNodup s → FullArenaVarsNodup s' := fun hnd =>
    arenaVarsNodup_to_legacy (by
      change Spec.Dense.ArenaVarsNodup s.core.arena_len arena'
      exact arenaVarsNodup_of_perm (hal ▸ hperm) (arenaVarsNodup_of_legacy hnd))
  exact hQ ok arena' wvec' wstk' wlen'.toNat wu' oom' wsort' m' hlen' hw' hnd' hperm_leg.2.1
    hf ok_eq hm_close

/-- `3`: `kissat_rewatch_arena_impl`. -/
theorem rewatchArenaImpl_legacy_le :
    fullRewatchArenaSpec.Le rewatchArenaImplSpec := by
  rintro ⟨hp, dst, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hdm, hdst_eq, hnil_lg, ⟨hno_sg, hm, hQ⟩⟩
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hrefs := arenaClauseRefs_eq_legacy s.core
  rw [fullMem_carve_arrSet c s collectRewatchArrs collectRewatchArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectRewatchArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchArenaBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    hal ▸ hdst_eq, hdm,
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd,
    (coreWitnessInv_of_legacy hlen hw).srch_ok,
    denseWatchLargeOk_of_legacy hlen hw.bcp_ok,
    (fun l hl => watchLargePairs_eq_arena _ _ ▸ hnil_lg l (hcv ▸ hl)),
    by rw [hcv, hal]; exact arenaClausesInv_of_legacy hw.arena,
    by rw [hcv, hal, hwl]; exact watchesInv_of_legacy (by
      have := hw.watches; unfold Proof.Spec.ModeWatchesInv at this
      simpa [hdm] using this),
    fun r hr => by
      have hr0 : r ∈ fullArenaClauseRefs s := by
        change r ∈ fullArenaClauseRefsCore s.core
        rw [← hrefs, ← hal]; exact hr
      exact hno_sg r hr0,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro ok arena' wvec' wstk' wsort' wlen' wu' oom' m' _ _ hb' hlens' har' hwat' hperm _
    hsrch' hdwl' hf ok_eq hm'
  obtain ⟨hlen', hm_close⟩ := close_collectRewatch hlen hb' hlens' hm'
  let s' : FullState :=
    { s with
      core := { s.core with arena := arena', wvec := wvec', wstk := wstk',
                            wlen := wlen'.toNat, wusable := wu', oom := oom' }
      scratch := { s.scratch with wsort := wsort' } }
  have hperm_leg : FullArenaPermEq s.core s'.core :=
    arenaPermEq_to_legacy rfl (by
      change Spec.Dense.ArenaPermEq s.core.arena_len s.core.arena arena'
      exact hal ▸ hperm)
  have har_leg : FullArenaClausesInv c F_cur s'.core :=
    arenaClausesInv_to_legacy (hcv ▸ hal ▸ har')
  have hwat_leg : Proof.Spec.WatchesInv F_cur s'.core :=
    watchesInv_to_legacy (hcv ▸ hal ▸ hwat')
  have hmw_leg : Proof.Spec.ModeWatchesInv F_cur s'.core := by
    unfold Proof.Spec.ModeWatchesInv
    simpa [s', hdm] using hwat_leg
  have hbcp' : FullBcpInv s'.core := fullBcpInv_of_dense hlen' hsrch' hdwl'
  have hw' := fullWitnessInv_of_arenaPermEq_watches hw har_leg hmw_leg hbcp' hperm_leg
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hnd' : FullArenaVarsNodup s → FullArenaVarsNodup s' := fun hnd =>
    arenaVarsNodup_to_legacy (by
      change Spec.Dense.ArenaVarsNodup s.core.arena_len arena'
      exact arenaVarsNodup_of_perm (hal ▸ hperm) (arenaVarsNodup_of_legacy hnd))
  exact hQ ok arena' wvec' wstk' wlen'.toNat wu' oom' wsort' m' hlen' hw' hnd' hperm_leg.2.1
    hf ok_eq hm_close

/-- `4`: `kissat_flush_binary_watches_impl`. -/
theorem flushBinaryWatchesImpl_legacy_le :
    fullSweepBinsSpec.Le flushBinaryWatchesImplSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hm, hQ⟩
  obtain ⟨hcv, hal, hwl, _, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  rw [fullMem_carve_arrSet c s collectFlushArrs collectFlushArrs_nodup] at hm
  refine ⟨toFullHdr c s, F_cur, s.core.arena_len, s.core.arena, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectFlushArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    watchHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide),
    by rw [hcv, hwl]; exact modeWatchesInv_of_legacy hw.watches,
    by simpa only [sep_assoc] using hm, ?_⟩
  intro wvec' wstk' wsort' wlen' wu' nb' m' _ _ hb' hlens' hbin' hm'
  obtain ⟨hlen', hm_close⟩ := close_collectFlush hlen hb' hlens' hm'
  let s' : FullState :=
    { s with
      core := { s.core with wvec := wvec', wstk := wstk', wlen := wlen'.toNat,
                            wusable := wu', num_binary := nb' }
      scratch := { s.scratch with wsort := wsort' } }
  obtain ⟨hfull, hdw, hmw_leg⟩ := binOnlyWatchesInv_to_full (k := s'.core) (by
    change Spec.Collect.BinOnlyWatchesInv F_cur s.core.cur_vars wlen'.toNat wvec' wstk'
    exact hcv ▸ hbin')
  have hbcp' : FullBcpInv s'.core := fullBcpInv_of_dense hlen'
    (show Arena.arenaLargeSrchOk
        (arenaClauseRefs (toArrVals s').arena (toFullHdr c s').arena_len.toNat)
        (toArrVals s').arena from (coreWitnessInv_of_legacy hlen hw).srch_ok)
    (denseWatchLargeOk_of_fullBinOnly hlen' hfull)
  have hw' := fullWitnessInv_of_watches hw hmw_leg hbcp'
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hQ wvec' wstk' wlen'.toNat wu' nb' wsort' m' hlen' hfull hdw hw' hm_close

/-- `5`: `kissat_flush_binary_watches`. -/
theorem flushBinaryWatches_legacy_le :
    fullSweepBinsSpec.Le flushBinaryWatchesSpec :=
  flushBinaryWatchesImpl_legacy_le

/-- `6`: `kissat_sparse_sweep_clause`. -/
theorem sparseSweepClause_legacy_le :
    fullSweepCopySpec.Le sparseSweepClauseSpec := by
  rintro ⟨hp, src, dst, old_sz, at_root, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, R, rfl, hlen, hds, hsz, hfit, hroot, hlits, hroot_pre, hm, hQ⟩
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hdst_le : dst.toNat ≤ s.core.arena_len := by omega
  have hdst64 : dst.toNat < 2 ^ 64 := by
    have := hlen.core_ok.arena_len_le; have := c.harena; unfold dimacsBound at this; omega
  let sDst : FullState := { s with core := { s.core with arena_len := dst.toNat } }
  have hlenDst : sDst.LengthsOk c :=
    lengthsOk_of_arrays hlen (fun _ => rfl) (Nat.le_refl _) hlen.core_ok.cur_vars_le
      (Nat.le_trans hdst_le hlen.core_ok.arena_len_le) hlen.core_ok.wlen_le
      hlen.core_ok.trail_end_le hlen.core_ok.propagated_le hlen.core_ok.tmp_len_le
      hlen.core_ok.min_clr_len_le
  have hhdrDst : toFullHdr c sDst = (toFullHdr c s).set_arena_len (BitVec.ofNat 64 dst.toNat) :=
    rfl
  have hcl_pre : at_root = true → (toFullHdr c s).cur_level = 0#64 := fun ht => by
    have hcl0 : s.core.cur_level = 0 := decide_eq_true_eq.mp (hroot ▸ ht)
    dsimp only [toFullHdr]; rw [hcl0]
  rw [fullMem_carve_arrSet c s collectSweepClauseArrs collectSweepClauseArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ collectSweepClauseArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, arrLensOk_of_legacy hlen (by decide), hds, hsz,
    hal ▸ hfit, hcl_pre, hcv ▸ hlits, fun hat => ?_, by simpa only [sep_assoc] using hm, ?_⟩
  · obtain ⟨hw_dst, hbin0, hent0⟩ := hroot_pre hat
    have hcl0 : s.core.cur_level = 0 := decide_eq_true_eq.mp (hroot ▸ hat)
    have hlev0 := level0WitnessInv_of_legacy hlenDst hw_dst hcl0
    rw [hhdrDst] at hlev0
    exact ⟨hlev0, by rw [hcv, hwl]; exact binOnlyWatchesInv_of_full hbin0, hent0⟩
  · intro r unass' unfl' te' wlen' wu' nb' oom' vs' m' h' hb' hlens' hunw hout hnf htr hm'
    let s0 := patchCollectArrs collectSweepClauseArrs s vs'
    let s' : FullState :=
      { s0 with
        core := { s0.core with unassigned := unass', unflushed := unfl', trail_end := te'.toNat,
                               wlen := wlen'.toNat, wusable := wu', num_binary := nb',
                               oom := oom' } }
    obtain ⟨hin0, hout0⟩ := toArrVals_patchCollectArrs (s := s) collectSweepClauseArrs_sub
    have hin : ∀ a ∈ collectSweepClauseArrs, (toArrVals s') a = vs' a := fun a ha => by
      have h0 := hin0 a ha
      rcases (by simpa [collectSweepClauseArrs] using ha :
        a = .arena ∨ a = .flags ∨ a = .level ∨ a = .values ∨ a = .reason ∨ a = .trail ∨
        a = .trail_pos ∨ a = .phases ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h0
    have hout' : ∀ a ∉ collectSweepClauseArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
      have h0 := hout0 a ha
      cases a <;> exact h0
    have hhdr : toFullHdr c s' = h' := by
      have h1 := toFullHdr_setWord .unassigned rfl c s0 unass'
      have h2 := toFullHdr_setWord .unflushed rfl c (HdrWordField.unassigned.set s0 unass') unfl'
      have h3 := toFullHdr_setWord .trail_end rfl c
        (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te'
      have h4 := toFullHdr_setWord .wlen rfl c
        (HdrWordField.trail_end.set
          (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') wlen'
      have h5 := toFullHdr_setWord .wusable rfl c
        (HdrWordField.wlen.set (HdrWordField.trail_end.set
          (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') wlen') wu'
      have h6 := toFullHdr_setWord .num_binary rfl c
        (HdrWordField.wusable.set (HdrWordField.wlen.set (HdrWordField.trail_end.set
          (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te')
          wlen') wu') nb'
      have h7 := toFullHdr_setWord .oom rfl c
        (HdrWordField.num_binary.set (HdrWordField.wusable.set (HdrWordField.wlen.set
          (HdrWordField.trail_end.set (HdrWordField.unflushed.set
            (HdrWordField.unassigned.set s0 unass') unfl') te') wlen') wu') nb') oom'
      have hs0 : toFullHdr c s0 = toFullHdr c s := rfl
      rw [hs0] at h1; rw [← h1] at h2; rw [← h2] at h3; rw [← h3] at h4
      rw [← h4] at h5; rw [← h5] at h6; rw [← h6] at h7
      simpa only [FullHdr.setWord, HdrWordField.set, h', collectSweepClauseHdr, s', s0] using
        h7.symm
    have hcv_s' : s'.core.cur_vars = s.core.cur_vars := rfl
    have hal_s' : s'.core.arena_len = s.core.arena_len := rfl
    have hte_eq : h'.trail_end.toNat = te'.toNat := rfl
    have hwl_eq : h'.wlen.toNat = wlen'.toNat := rfl
    have hwc_s : (toFullHdr c s).wcap.toNat = c.wcap := (hdr_cap_toNat_eqs c s).2.2.1
    have hlen' : s'.LengthsOk c :=
      lengthsOk_of_collectArrSet hlen rfl (by decide) (Nat.le_refl _)
        hlen.core_ok.cur_vars_le hlen.core_ok.arena_len_le (hwc_s ▸ hb'.wlen_le)
        (by change te'.toNat ≤ s.core.cur_vars; rw [← hte_eq, ← hcv]; exact hb'.trail_end_le)
        (by
          by_cases hat : at_root = true
          · have hte_le := (htr hat).2.2.1; rw [hte] at hte_le
            exact Nat.le_trans hlen.core_ok.propagated_le hte_le
          · have hf := Bool.eq_false_iff.mpr hat
            have hh_eq := (hnf hf).2.1
            have hte_f : te' = (toFullHdr c s).trail_end := by
              have : h'.trail_end = (toFullHdr c s).trail_end := congrArg FullHdr.trail_end hh_eq
              exact this
            change s.core.propagated ≤ te'.toNat
            rw [hte_f, hte]; exact hlen.core_ok.propagated_le)
        hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le hlens' hin hout'
    have hm_close := close_fullMem_arrSet collectSweepClauseArrs_nodup hhdr rfl hin hout' hm'
    have hnf_leg : at_root = false →
        r = old_sz.setWidth 64 ∧ s'.core.vals = s.core.vals ∧ s'.core.flags = s.core.flags ∧
        s'.core.lvl = s.core.lvl ∧ s'.core.rsns = s.core.rsns ∧ s'.core.trl = s.core.trl ∧
        s'.core.trail_pos = s.core.trail_pos ∧ s'.core.trail_end = s.core.trail_end ∧
        s'.core.unassigned = s.core.unassigned ∧ s'.core.unflushed = s.core.unflushed ∧
        s'.core.wvec = s.core.wvec ∧ s'.core.wstk = s.core.wstk ∧
        s'.core.wlen = s.core.wlen ∧ s'.core.wusable = s.core.wusable ∧
        s'.core.num_binary = s.core.num_binary ∧ s'.core.oom = s.core.oom ∧
        s'.scratch.phases = s.scratch.phases ∧ s'.scratch.wsort = s.scratch.wsort ∧
        ∀ j < old_sz.toNat,
          s'.core.arena[dst.toNat + 3 + j]? = s.core.arena[src.toNat + 3 + j]? := by
      intro hf
      obtain ⟨hr, hh, hna, hcp⟩ := hnf hf
      have hte_f : te' = (toFullHdr c s).trail_end := congrArg FullHdr.trail_end hh
      have hwl_f : wlen' = (toFullHdr c s).wlen := congrArg FullHdr.wlen hh
      have hwu_f : wu' = (toFullHdr c s).wusable := congrArg FullHdr.wusable hh
      have hnb_f : nb' = (toFullHdr c s).num_binary := congrArg FullHdr.num_binary hh
      have hun_f : unass' = (toFullHdr c s).unassigned := congrArg FullHdr.unassigned hh
      have huf_f : unfl' = (toFullHdr c s).unflushed := congrArg FullHdr.unflushed hh
      have hom_f : oom' = (toFullHdr c s).oom := congrArg FullHdr.oom hh
      refine ⟨hr, hna .values (by decide), hna .flags (by decide), hna .level (by decide),
        hna .reason (by decide), hna .trail (by decide), hna .trail_pos (by decide),
        by change te'.toNat = s.core.trail_end; rw [hte_f, hte],
        hun_f, huf_f, hna .watch_vec (by decide), hna .watch_stk (by decide),
        by change wlen'.toNat = s.core.wlen; rw [hwl_f, hwl],
        hwu_f, hnb_f, hom_f, hna .phases (by decide), hna .wsort (by decide), hcp⟩
    have htr_leg : at_root = true →
        FullWitnessInv c F0 F_cur { s'.core with arena_len := dst.toNat } ∧
        FullBinOnlyWatchesInv F_cur s'.core ∧ s.core.trail_end ≤ s'.core.trail_end ∧
        (r = 0xFFFFFFFE#64 ∨ r = 0xFFFFFFFD#64 ∨ r = 1#64 ∨ r = 0xFFFFFFFF#64 ∨
          (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat)) ∧
        (r = 0xFFFFFFFE#64 → F0.Unsat) ∧ (r = 0xFFFFFFFD#64 → s'.core.oom = 1#64) ∧
        (r ≠ 0xFFFFFFFD#64 → s'.core.oom = s.core.oom) ∧
        (r = 1#64 → s.core.trail_end < s'.core.trail_end) ∧
        (3 ≤ r.toNat ∧ r.toNat ≤ old_sz.toNat →
          (∀ j < r.toNat,
            (s'.core.arena[dst.toNat + 3 + j]?.getD 0#32).toNat < 2 * s.core.cur_vars) ∧
          List.Sublist (((s'.core.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat)
            (((s.core.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat) ∧
          (cnfOfClauses F_cur).EntailsClause
            (cnfClause
              (((s'.core.arena.drop (dst.toNat + 3)).take r.toNat).map BitVec.toNat))) := by
      intro hat
      obtain ⟨hlev', hbin', hte_le, hrc, h2, hd, hnd, h1, hsub⟩ := htr hat
      obtain ⟨hw_dst, _, _⟩ := hroot_pre hat
      have hcl0 : s.core.cur_level = 0 := decide_eq_true_eq.mp (hroot ▸ hat)
      let s'Dst : FullState := { s' with core := { s'.core with arena_len := dst.toNat } }
      have hlen'Dst : s'Dst.LengthsOk c :=
        lengthsOk_of_arrays hlen' (fun _ => rfl) (Nat.le_refl _) hlen'.core_ok.cur_vars_le
          (Nat.le_trans hdst_le hlen.core_ok.arena_len_le) hlen'.core_ok.wlen_le
          hlen'.core_ok.trail_end_le hlen'.core_ok.propagated_le hlen'.core_ok.tmp_len_le
          hlen'.core_ok.min_clr_len_le
      have hhdr'Dst : toFullHdr c s'Dst = h'.set_arena_len (BitVec.ofNat 64 dst.toNat) := by
        rw [← hhdr]; rfl
      have hft0' : (s'Dst.core.frame_trail[0]?.getD 0#32).toNat ≤ s'Dst.core.trail_end := by
        have hft0 := hw_dst.frame_trail_lt 0 (Nat.zero_le _)
        have hft_eq : s'Dst.core.frame_trail = s.core.frame_trail := hout' .frame_trail (by decide)
        change (s'Dst.core.frame_trail[0]?.getD 0#32).toNat ≤ te'.toNat
        rw [hft_eq]; rw [hte] at hte_le; exact Nat.le_trans hft0 hte_le
      have hcl_s' : (toFullHdr c s'Dst).cur_level.toNat = s'Dst.core.cur_level := by
        have h0 := hdr_cur_level_toNat hlenDst (by rw [hcl0]; exact Nat.zero_le _)
        have h1 : (toFullHdr c s'Dst).cur_level = BitVec.ofNat 64 s'Dst.core.cur_level := rfl
        have h2 : s'Dst.core.cur_level = s.core.cur_level := rfl
        rw [h1, h2, hcl0]; rfl
      have hwv_eq : s'.core.wvec = vs'.watch_vec := hin .watch_vec (by decide)
      have hws_eq : s'.core.wstk = vs'.watch_stk := hin .watch_stk (by decide)
      have har_eq : s'.core.arena = vs'.arena := hin .arena (by decide)
      have hbin_full := (binOnlyWatchesInv_to_full (k := s'.core) (by
        change Spec.Collect.BinOnlyWatchesInv F_cur s'.core.cur_vars s'.core.wlen
          s'.core.wvec s'.core.wstk
        rw [show s'.core.cur_vars = h'.cur_vars.toNat from hcv.symm,
          show s'.core.wlen = h'.wlen.toNat from rfl, hwv_eq, hws_eq]
        exact hbin')).1
      have hbin_dst := (binOnlyWatchesInv_to_full (k := s'Dst.core) (by
        obtain ⟨hcv_d, _, hwl_d, _, _, _, _⟩ := hdr_cur_toNat_eqs c s'Dst hlen'Dst
        have hcv_d' : s'Dst.core.cur_vars = h'.cur_vars.toNat := by
          rw [← hcv_d, hhdr'Dst]; rfl
        have hwl_d' : s'Dst.core.wlen = h'.wlen.toNat := by
          rw [← hwl_d, hhdr'Dst]; rfl
        change Spec.Collect.BinOnlyWatchesInv F_cur s'Dst.core.cur_vars s'Dst.core.wlen
          s'Dst.core.wvec s'Dst.core.wstk
        rw [hcv_d', hwl_d', show s'Dst.core.wvec = vs'.watch_vec from hin .watch_vec (by decide),
          show s'Dst.core.wstk = vs'.watch_stk from hin .watch_stk (by decide)]
        exact hbin')).1
      have hdwl_dst : DenseWatchLargeOk (toFullHdr c s'Dst) (toArrVals s'Dst) :=
        denseWatchLargeOk_of_fullBinOnly hlen'Dst hbin_dst
      have hw'Dst : FullWitnessInv c F0 F_cur s'Dst.core :=
        level0WitnessInv_to_legacy hlen'Dst hcl_s' hft0' (by
          rw [hhdr'Dst]
          exact level0WitnessInv_congr_vals
            (hin .values (by decide)) (hin .level (by decide))
            (hin .reason (by decide)) (hin .trail (by decide))
            (hin .trail_pos (by decide)) (hin .watch_vec (by decide))
            (hin .arena (by decide)) (hin .watch_stk (by decide)) hlev') hdwl_dst
      refine ⟨hw'Dst, hbin_full, hte ▸ hte_le, hrc, h2, hd, hnd, hte ▸ h1, ?_⟩
      intro h3
      have hsub3 := hsub h3
      dsimp only [toArrVals] at hsub3
      refine ⟨fun j hj => by simpa only [har_eq, hcv] using hsub3.1 j hj, by
        simpa only [har_eq] using hsub3.2⟩
    exact hQ r s'.core.arena s'.core.vals s'.core.flags s'.core.lvl s'.core.rsns s'.core.trl
      s'.core.trail_pos te'.toNat unass' unfl' s'.core.wvec s'.core.wstk wlen'.toNat wu' nb'
      oom' s'.scratch.phases s'.scratch.wsort m' hlen' hout hnf_leg htr_leg hm_close

/-- `7`: `kissat_rewatch_arena`. -/
theorem rewatchArena_legacy_le :
    fullRewatchArenaSpec.Le rewatchArenaSpec :=
  rewatchArenaImpl_legacy_le

-- `8`–`10`: move-redundant (`ShimMove`) + `12`/`14`: mark-reasons (`ShimMark`).

/-- `11`: `kissat_sparse_collect_impl`. -/
theorem sparseCollectImpl_legacy_le :
    step13ArenaSweepSpec.Le sparseCollectImplSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hw, hnd, hdm, hrmk, hm, hQ⟩
  obtain ⟨dm0, oom0, hdm_eq, hw_dm⟩ := hw
  let s_dm : FullState := { s with core := { s.core with oom := oom0, dense_mode := dm0 } }
  have hlen_dm : s_dm.LengthsOk c := lengthsOk_with_mode hlen dm0 oom0
  obtain ⟨hcv, hal, hwl, hte, _, _, _⟩ := hdr_cur_toNat_eqs c s hlen
  have hcl_hdr := hdr_cur_level_toNat hlen hw_dm.cur_level_le
  have hrefs := arenaClauseRefs_eq_legacy s.core
  rw [fullMem_carve_arrSet c s sparseCollectArrs sparseCollectArrs_nodup] at hm
  refine ⟨toFullHdr c s, F0, F_cur, toArrVals s,
    ArrSet (toFullHdr c s) (ArrayFieldTag.all.filter (· ∉ sparseCollectArrs)) (toArrVals s) ⋆
      c.pad ⋆ R,
    denseHdrBounds_of_legacy hlen, denseM6CapBounds_of_legacy c s,
    arrLensOk_of_legacy hlen (by decide),
    ⟨dm0, oom0, fun hpos => hdm_eq (hcl_hdr ▸ hpos),
      coreWitnessInv_of_legacy hlen_dm hw_dm⟩,
    (fun hpos => by
      have hdm0 := hdm_eq (hcl_hdr ▸ hpos)
      have hbcp0 : FullBcpInv s.core := by
        have h' := hw_dm.bcp_ok
        rw [hdm0.1, ← hdm, hdm0.2] at h'
        exact h'
      exact denseWatchLargeOk_of_legacy hlen hbcp0),
    by rw [hal]; exact arenaVarsNodup_of_legacy hnd, hdm,
    fun hpos => collectReasonsMarked_of_legacy hlen (hrmk (hcl_hdr ▸ hpos)),
    by simpa only [sep_assoc] using hm, ?_⟩
  intro r unass' unfl' te' alen' wlen' wu' fred' ni' nr' nb' oom' vs' m' h' hb' hlens' hunw
    hr hll' hw' hdwl' hnd' hte_le hoom hpos hr1 hr2 hr3 hm'
  let s0 := patchCollectArrs sparseCollectArrs s vs'
  let s' : FullState :=
    { s0 with
      core := { s0.core with unassigned := unass', unflushed := unfl', trail_end := te'.toNat,
                             arena_len := alen'.toNat, wlen := wlen'.toNat, wusable := wu',
                             arena_garbage := 0#64, first_reducible := fred', num_irred := ni',
                             num_redundant := nr', num_binary := nb', oom := oom' } }
  obtain ⟨hin0, hout0⟩ := toArrVals_patchCollectArrs (s := s) (fun _ h => h)
  have hin : ∀ a ∈ sparseCollectArrs, (toArrVals s') a = vs' a := fun a ha => by
    have h0 := hin0 a ha
    rcases (by simpa [sparseCollectArrs, collectSweepClauseArrs] using ha :
      a = .arena ∨ a = .flags ∨ a = .level ∨ a = .values ∨ a = .reason ∨ a = .trail ∨
      a = .trail_pos ∨ a = .phases ∨ a = .watch_vec ∨ a = .watch_stk ∨ a = .wsort ∨
      a = .last_learned ∨ a = .scratch_buf) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact h0
  have hout : ∀ a ∉ sparseCollectArrs, (toArrVals s') a = (toArrVals s) a := fun a ha => by
    have h0 := hout0 a ha
    cases a <;> exact h0
  have hhdr : toFullHdr c s' = h' := by
    have h1 := toFullHdr_setWord .unassigned rfl c s0 unass'
    have h2 := toFullHdr_setWord .unflushed rfl c (HdrWordField.unassigned.set s0 unass') unfl'
    have h3 := toFullHdr_setWord .trail_end rfl c
      (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te'
    have h4 := toFullHdr_setWord .arena_len rfl c
      (HdrWordField.trail_end.set
        (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') alen'
    have h5 := toFullHdr_setWord .wlen rfl c
      (HdrWordField.arena_len.set (HdrWordField.trail_end.set
        (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') alen')
      wlen'
    have h6 := toFullHdr_setWord .wusable rfl c
      (HdrWordField.wlen.set (HdrWordField.arena_len.set (HdrWordField.trail_end.set
        (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') alen')
        wlen') wu'
    have h7 := toFullHdr_setWord .arena_garbage rfl c
      (HdrWordField.wusable.set (HdrWordField.wlen.set (HdrWordField.arena_len.set
        (HdrWordField.trail_end.set (HdrWordField.unflushed.set
          (HdrWordField.unassigned.set s0 unass') unfl') te') alen') wlen') wu') 0#64
    have h8 := toFullHdr_setWord .first_reducible rfl c
      (HdrWordField.arena_garbage.set (HdrWordField.wusable.set (HdrWordField.wlen.set
        (HdrWordField.arena_len.set (HdrWordField.trail_end.set (HdrWordField.unflushed.set
          (HdrWordField.unassigned.set s0 unass') unfl') te') alen') wlen') wu') 0#64) fred'
    have h9 := toFullHdr_setWord .num_irred rfl c
      (HdrWordField.first_reducible.set (HdrWordField.arena_garbage.set (HdrWordField.wusable.set
        (HdrWordField.wlen.set (HdrWordField.arena_len.set (HdrWordField.trail_end.set
          (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') alen')
          wlen') wu') 0#64) fred') ni'
    have h10 := toFullHdr_setWord .num_redundant rfl c
      (HdrWordField.num_irred.set (HdrWordField.first_reducible.set (HdrWordField.arena_garbage.set
        (HdrWordField.wusable.set (HdrWordField.wlen.set (HdrWordField.arena_len.set
          (HdrWordField.trail_end.set (HdrWordField.unflushed.set
            (HdrWordField.unassigned.set s0 unass') unfl') te') alen') wlen') wu') 0#64) fred')
        ni') nr'
    have h11 := toFullHdr_setWord .num_binary rfl c
      (HdrWordField.num_redundant.set (HdrWordField.num_irred.set (HdrWordField.first_reducible.set
        (HdrWordField.arena_garbage.set (HdrWordField.wusable.set (HdrWordField.wlen.set
          (HdrWordField.arena_len.set (HdrWordField.trail_end.set (HdrWordField.unflushed.set
            (HdrWordField.unassigned.set s0 unass') unfl') te') alen') wlen') wu') 0#64) fred')
        ni') nr') nb'
    have h12 := toFullHdr_setWord .oom rfl c
      (HdrWordField.num_binary.set (HdrWordField.num_redundant.set (HdrWordField.num_irred.set
        (HdrWordField.first_reducible.set (HdrWordField.arena_garbage.set (HdrWordField.wusable.set
          (HdrWordField.wlen.set (HdrWordField.arena_len.set (HdrWordField.trail_end.set
            (HdrWordField.unflushed.set (HdrWordField.unassigned.set s0 unass') unfl') te') alen')
            wlen') wu') 0#64) fred') ni') nr') nb') oom'
    have hs0 : toFullHdr c s0 = toFullHdr c s := rfl
    rw [hs0] at h1; rw [← h1] at h2; rw [← h2] at h3; rw [← h3] at h4
    rw [← h4] at h5; rw [← h5] at h6; rw [← h6] at h7; rw [← h7] at h8
    rw [← h8] at h9; rw [← h9] at h10; rw [← h10] at h11; rw [← h11] at h12
    simpa only [FullHdr.setWord, HdrWordField.set, h', sparseCollectHdr, s', s0] using h12.symm
  have hac_s : (toFullHdr c s).arena_cap.toNat = c.arena_cap := (hdr_cap_toNat_eqs c s).2.1
  have hwc_s : (toFullHdr c s).wcap.toNat = c.wcap := (hdr_cap_toNat_eqs c s).2.2.1
  have hlen' : s'.LengthsOk c :=
    lengthsOk_of_collectArrSet hlen rfl (by decide) (Nat.le_refl _)
      hlen.core_ok.cur_vars_le (hac_s ▸ hb'.arena_len_le) (hwc_s ▸ hb'.wlen_le)
      (by change te'.toNat ≤ s.core.cur_vars; rw [← hcv]; exact hb'.trail_end_le)
      (by rw [hte] at hte_le; exact Nat.le_trans hlen.core_ok.propagated_le hte_le)
      hlen.core_ok.tmp_len_le hlen.core_ok.min_clr_len_le hlens' hin hout
  have hcl_s' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by
    rw [hhdr]; exact hcl_hdr
  have hfd_s' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr]
    have hfd0 := frameDecOk_of_legacy hlen_dm hw_dm
    intro L h1 hle
    exact hfd0 L h1 hle
  have hw'_leg : FullWitnessInv c F0 F_cur s'.core :=
    coreWitnessInv_to_legacy hlen' hcl_s' hfd_s' (by
      rw [hhdr]
      exact coreWitnessInv_congr_vals
        (hin .values (by decide)) (hin .level (by decide))
        (hin .reason (by decide)) (hin .trail (by decide))
        (hin .trail_pos (by decide))
        ((hout .frame_trail (by decide)).trans (hunw .frame_trail (by decide)).symm)
        (hin .watch_vec (by decide)) (hin .arena (by decide))
        (hin .watch_stk (by decide)) hw') (fun hdm' l hl => by
      rw [hhdr] at hdm' hl ⊢
      have har_d : (toArrVals s').arena = vs'.arena := hin .arena (by decide)
      have hwv_d : (toArrVals s').watch_vec = vs'.watch_vec := hin .watch_vec (by decide)
      have hws_d : (toArrVals s').watch_stk = vs'.watch_stk := hin .watch_stk (by decide)
      rw [har_d, hwv_d, hws_d]
      exact hdwl' hdm' l hl)
  have har_eq : s'.core.arena = vs'.arena := hin .arena (by decide)
  have hll_s_eq : s'.scratch.last_learned = vs'.last_learned := hin .last_learned (by decide)
  have hll_leg : FullLastLearnedWf s' :=
    lastLearnedWf_to_legacy (by
      change Spec.Dense.LastLearnedWf alen'.toNat s'.core.arena s'.scratch.last_learned
      rw [har_eq, hll_s_eq]
      exact hll')
  have hnd_leg : FullArenaVarsNodup s' :=
    arenaVarsNodup_to_legacy (by
      change Spec.Dense.ArenaVarsNodup alen'.toNat s'.core.arena
      rw [har_eq]
      exact hnd')
  have hpos_leg : 0 < s.core.cur_level →
      r ≠ 1#64 ∧ r ≠ 2#64 ∧ s'.core.vals = s.core.vals ∧ s'.core.lvl = s.core.lvl ∧
      s'.core.trl = s.core.trl ∧ s'.core.trail_pos = s.core.trail_pos ∧
      te'.toNat = s.core.trail_end := by
    intro hcl_pos
    obtain ⟨hr1ne, hr2ne, hva, hlv, htr, htp, hte', _⟩ := hpos (hcl_hdr ▸ hcl_pos)
    refine ⟨hr1ne, hr2ne, ?_, ?_, ?_, ?_, ?_⟩
    · have := hin .values (by decide); change s'.core.vals = vs'.values at this; rw [this, hva]; rfl
    · have := hin .level (by decide); change s'.core.lvl = vs'.level at this; rw [this, hlv]; rfl
    · have := hin .trail (by decide); change s'.core.trl = vs'.trail at this; rw [this, htr]; rfl
    · have := hin .trail_pos (by decide); change s'.core.trail_pos = vs'.trail_pos at this
      rw [this, htp]; rfl
    · rw [hte', hte]
  have hm_close := close_fullMem_arrSet sparseCollectArrs_nodup hhdr rfl hin hout hm'
  exact hQ r s'.core.vals s'.core.flags s'.core.lvl s'.core.rsns s'.core.trl s'.core.trail_pos
    te'.toNat unass' unfl' s'.core.wvec s'.core.wstk s'.core.arena alen'.toNat wlen'.toNat wu'
    fred' ni' nr' nb' oom' s'.scratch m' hlen' hr rfl rfl rfl hll_leg hw'_leg hnd_leg hoom
    hpos_leg
    (fun h1 => by obtain ⟨hcl0, hlt⟩ := hr1 h1; exact ⟨by rw [← hcl_hdr, hcl0]; rfl, hte ▸ hlt⟩)
    (fun h2 => by obtain ⟨hcl0, hu⟩ := hr2 h2; exact ⟨by rw [← hcl_hdr, hcl0]; rfl, hu⟩)
    hr3 hm_close

/-- `13`: `kissat_sparse_collect`. -/
theorem sparseCollect_legacy_le :
    step13ArenaSweepSpec.Le sparseCollectSpec :=
  sparseCollectImpl_legacy_le

/-! ## 4. Row-Wise `SpecRowsLe` Refinement Table -/

/-- Row-wise refinement across all `15` `Proof.Collect.Spec.specs` vs `Spec.Collect.specs`. -/
theorem collect_specRowsLe : SpecRowsLe Proof.Collect.Spec.specs Spec.Collect.specs :=
  .cons (SpecEntryLe.of_same collectLitRank_legacy_le) <|
  .cons (SpecEntryLe.of_same flushBinaryWatchesRange_legacy_le) <|
  .cons (SpecEntryLe.of_same rewatchClausesRange_legacy_le) <|
  .cons (SpecEntryLe.of_same rewatchArenaImpl_legacy_le) <|
  .cons (SpecEntryLe.of_same flushBinaryWatchesImpl_legacy_le) <|
  .cons (SpecEntryLe.of_same flushBinaryWatches_legacy_le) <|
  .cons (SpecEntryLe.of_same sparseSweepClause_legacy_le) <|
  .cons (SpecEntryLe.of_same rewatchArena_legacy_le) <|
  .cons (SpecEntryLe.refl _) <|
  .cons (SpecEntryLe.refl _) <|
  .cons (SpecEntryLe.refl _) <|
  .cons (SpecEntryLe.of_same sparseCollectImpl_legacy_le) <|
  .cons (SpecEntryLe.refl _) <|
  .cons (SpecEntryLe.of_same sparseCollect_legacy_le) <|
  .cons (SpecEntryLe.refl _) .nil

/-! ## 5. FrameCalc `SegCert` Re-export & Single-Line `#print axioms` (`<= std3`) -/

theorem collect_cert :
    SegCert Proofs.Collect.deps Src.Collect.fns Spec.Collect.specs :=
  Proofs.Collect.cert

#print axioms collect_specs_length
#print axioms collect_specs_sigs
#print axioms collectLitRank_legacy_le
#print axioms flushBinaryWatchesRange_legacy_le
#print axioms rewatchClausesRange_legacy_le
#print axioms rewatchArenaImpl_legacy_le
#print axioms flushBinaryWatchesImpl_legacy_le
#print axioms flushBinaryWatches_legacy_le
#print axioms sparseSweepClause_legacy_le
#print axioms rewatchArena_legacy_le
#print axioms sparseCollectImpl_legacy_le
#print axioms sparseCollect_legacy_le
#print axioms collect_specRowsLe
#print axioms collect_cert

#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_collect_lit_rank_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_range_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_clauses_range_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena_impl_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_impl_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_flush_binary_watches_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_sweep_clause_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_rewatch_arena_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_pass2_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_buffered_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_move_redundant_clauses_to_end_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_impl_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses_impl_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_sparse_collect_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.kissat_mark_reason_clauses_wp
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.specs_sigs
#assert_std3 LeanQbe.T.Examples.Kissat.Proofs.Collect.cert
#assert_std3 LeanQbeTest.T.KissatCollectSpecTest.collect_specRowsLe

end LeanQbeTest.T.KissatCollectSpecTest
