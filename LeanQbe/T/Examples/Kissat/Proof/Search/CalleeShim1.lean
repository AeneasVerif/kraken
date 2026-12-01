/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Search.CalleeShim0
public import LeanQbe.T.Examples.Kissat.Proof.Spec.SatNv1
public import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_preprocess
public import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_simplify
public import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_search
public import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_solve_bytes_seeded
public import LeanQbe.T.Examples.Kissat.Proofs.Search.kissat_solve_bytes
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
import LeanQbe.T.Examples.Kissat.Proof.Spec.MemBridges

/-!
# Legacy Upstream Search Shims & Top-Level Framed Bridges (`Proof.Search.CalleeShim1`)

Provides all `13` `kissat_search` callee adapters (`adapt_search_*`) parameterized over
`{r : Option FullCfg}` and `{Pad : Mem 64 → Prop}`, plus framed bridges
`legacy_{preprocess,simplify,search}_of_framed` and top-level `search_cert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Search

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Compact
open LeanQbe.T.Examples.Kissat.Spec.Learn
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proofs.Search

/-! ## 1. Shared `searchView` Congruence & Scalar-Mutator Adapter -/

private theorem searchView_toFullHdr_congr {c : FullCfg} {s s' : FullState}
    (hcore : s'.core = s.core) (hext : s'.scratch.extend_len = s.scratch.extend_len) :
    searchView (toFullHdr c s') = searchView (toFullHdr c s) := by
  dsimp only [searchView, toFullHdr]
  rw [hcore, hext]

private theorem adapt_m6HdrW2a_search {Γ : Env} {extraArgs : List Ty}
    {name : String} (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has name (m6HdrW2aSpec extraArgs [])) :
    Γ.Has name
      (searchM6ScalarSpecWith extraArgs (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, rest⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, rest) m Q X (m6HdrW2aSpec_of rfl hcfg hext hlen hm_m6 ?_)
  rintro _ ext' s' m' hcore hlen' hpr' hext' _ hm'
  have hinv_leg : FullM6HdrInv c F0 ext' s' :=
    ⟨hcfg, hext', FullSparseInv.with_fuel_scratch hsp_leg hlen' (by rw [hcore]) hpr'.extPres⟩
  obtain ⟨hm6', _, hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext' hlen' hm'
  have hv' : searchView (toFullHdr c s') = searchView h := by
    rw [← hhdr]; exact searchView_toFullHdr_congr hcore hpr'.extPres.2
  refine hQ (toFullHdr c s') ext' (toArrVals s') m' hm6' hv'
    (by dsimp only [toFullHdr]; rw [hcore, hfl_eq])
    (by dsimp only [toFullHdr]; rw [hcore, hoom_eq])
    hl' (searchSparseInv_of_legacy hinv_leg.sparse) hm_sp'

/-! ## 2. All `13` `kissat_search` Callee Adapters (`searchArrs`) -/

/-- Adapt `Lucky.Spec.luckySpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_lucky {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_lucky" Lucky.Spec.luckySpec) :
    Γ.Has "kissat_lucky"
      (searchLuckySpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, _, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Lucky.Spec.luckySpec]
  refine M6HdrContract.intro (w := F0) hcfg hext hlen hsp_leg hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hr, _, _, h20, h02, h10⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext' hlen' hm'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hec_eq := (hdr_cap_toNat_eqs c s').2.2.2.2.2.2.2.2.1
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl' hr h20
    (fun he02 => let ⟨hsp', hcl0'⟩ := h02 he02
      ⟨searchSparseInv_of_legacy hsp', by dsimp only [toFullHdr]; rw [hcl0']⟩)
    (fun he10 => by
      have hel_s' := hdr_extend_len_toNat (h10 he10)
      rw [hel_s', hec_eq]; exact h10 he10)
    hm_sp'

/-- Adapt `m6HdrW2aSpec [] []` (`kissat_classify`) over `SearchMem`. -/
public theorem adapt_search_classify {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_classify" (m6HdrW2aSpec [] [])) :
    Γ.Has "kissat_classify"
      (searchM6ScalarSpecWith [] (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) :=
  adapt_m6HdrW2a_search r Pad hFn

/-- Adapt `m6HdrW2aSpec [i64, i64] []` (`kissat_set_watermark`) over `SearchMem`. -/
public theorem adapt_search_set_watermark {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_set_watermark" (m6HdrW2aSpec [i64, i64] [])) :
    Γ.Has "kissat_set_watermark"
      (searchM6ScalarSpecWith [i64, i64] (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) :=
  adapt_m6HdrW2a_search r Pad hFn

/-- Adapt `PropSearch.Spec.propagateM6Spec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_propagate {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (searchPropagateSrchSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hspW, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, hte_eq, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have ⟨hsp_leg, hw_leg⟩ :=
    searchSparseInvW_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hspW
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  refine ⟨c, F0, F_cur, ext, s, R, rfl, hcfg, hext, hlen, hw_leg, hsp_leg.2.2.1,
    hsp_leg.2.2.2.2, hm_m6, ?_⟩
  intro res ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk'
    wlen' wu' fuel' ctype' cref' c0' c1' oom' sc' m' s'
    hext' _ hlen' hw' hte_ext _ hperm hprobe_pr _ _ _ _ hfuel hr _ h1 _ _ hm'
  have hll' : FullLastLearnedWf s' :=
    fullLastLearnedWf_of_permEq hsp_leg.2.2.2.1.1 hprobe_pr.1.1 hperm
  have hext_ok' : FullExtScratchOk c s' := ⟨hll', hprobe_pr.1.2 ▸ hsp_leg.2.2.2.1.2⟩
  have hnd' : FullArenaVarsNodup s' := fullArenaVarsNodup_of_permEq hsp_leg.2.2.1 hperm
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext' hlen' hm'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hte_s' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
  have hte_bv : s.core.trail_end ≤ s'.core.trail_end := hte_ext.1
  have hte_le : h.trail_end.toNat ≤ (toFullHdr c s').trail_end.toNat := by
    rw [hte_s', ← hte_eq]; exact hte_bv
  have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfuel
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl'
    (searchSparseInvW_of_legacy hlen' hw' hsp_leg.2.1 hnd' hext_ok' hsp_leg.2.2.2.2)
    hfl_le hte_le hr ?_ hm_sp'
  intro he1
  obtain ⟨hflt, ho0, hcf⟩ := h1 he1
  exact ⟨by dsimp only [toFullHdr]; rw [← hfl_eq]; exact hflt,
    by dsimp only [toFullHdr]; exact ho0, learnConflictOkW_of_legacy hlen' hcf⟩

/-- Adapt `Analyze.Spec.analyzeSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_analyze {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_analyze" Analyze.Spec.analyzeSpec) :
    Γ.Has "kissat_analyze"
      (searchAnalyzeSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hl, hspW, _hoom, hcf, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have ⟨hsp_leg, hw_leg⟩ :=
    searchSparseInvW_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hspW
  have hspW_leg : FullSparseInvW c F0 F_cur s :=
    ⟨hlen, hw_leg, hsp_leg.2.1, hsp_leg.2.2.1, hsp_leg.2.2.2.1, hsp_leg.2.2.2.2⟩
  have hcf_leg : FullConflictOkW F_cur s := by
    have har : (toArrVals s).arena = vs.arena := hin .arena (by decide)
    have hvals : (toArrVals s).values = vs.values := hin .values (by decide)
    apply fullConflictOkW_of_learn hlen
    rw [hhdr]
    rcases hcf with ⟨ht, h0, h1, hf0, hf1, he⟩ | ⟨ht, hr, hg, hf⟩
    · exact Or.inl ⟨ht, h0, h1, by rw [hvals]; exact hf0, by rw [hvals]; exact hf1, he⟩
    · exact Or.inr ⟨ht, by rw [har]; exact hr, by rw [har]; exact hg,
        fun l hl => by rw [har] at hl; rw [hvals]; exact hf l hl⟩
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Analyze.Spec.analyzeSpec]
  refine M6HdrContract.intro (w := (F0, F_cur)) hcfg hext hlen
    ⟨hoom_eq ▸ _hoom, hspW_leg, hcf_leg⟩ hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨hr, _, hfl', _, h20, _, h1⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext' hlen' hm'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl' hr hfl_le
    (fun he20 => (h20 he20).1)
    (fun he1 =>
      let ⟨hspW', _⟩ := h1 he1
      searchSparseInv_of_legacy (FullM6HdrInvW.mk_inv hcfg hext' hspW').toInv.sparse)
    hm_sp'

/-- Adapt `Reduce.Spec.reduceSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_reduce {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_reduce" Reduce.Spec.reduceSpec) :
    Γ.Has "kissat_reduce"
      (searchReduceSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, f, ⟨⟩⟩ m Q X ⟨rfl, F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  obtain ⟨F_cur, hw⟩ := hsp_leg.1.witness
  have hinvW : FullM6HdrInvW c F0 F_cur ext s :=
    FullM6HdrInvW.mk_inv hcfg hext
      ⟨hlen, hw, hsp_leg.2.1, hsp_leg.2.2.1, hsp_leg.2.2.2.1, hsp_leg.2.2.2.2⟩
  subst hhp
  refine hFn (c.hdr, false, ()) m Q X ?_
  dsimp only [Reduce.Spec.reduceSpec]
  refine M6HdrCfgContract.intro (w := (F0, F_cur)) hcfg hext hlen hinvW hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ c' ext' s' m' hc hcfg' hext' _ hlen' ⟨hinv', hr, _, hfl', h20, _, _⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot hc hpad_eq
      hcfg' hext' hlen' hm'
  have hcmp' : CompactCfgCompat h (toFullHdr c' s') := by
    rw [← hhdr]; exact compactCfgCompat_of_fullCfgCompat hc
  have hfl_le : (toFullHdr c' s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  refine hQ res (toFullHdr c' s') ext' (toArrVals s') m' hm6' hcmp' hb' hl'
    (searchSparseInv_of_legacy hinv'.sparse) hr hfl_le h20 hm_sp'

/-- Adapt `Restart.Spec.switchModeSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_switch_mode {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_switch_search_mode" Restart.Spec.switchModeSpec) :
    Γ.Has "kissat_switch_search_mode"
      (searchM6ScalarSpecWith [] (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Restart.Spec.switchModeSpec]
  refine M6HdrContract.intro (w := ()) hcfg hext hlen trivial hm_m6 ?_
  rintro ⟨⟩ ext' s' m' hext' _ hlen' ⟨hcore, hpr⟩ hm'
  have hinv_leg : FullM6HdrInv c F0 ext' s' :=
    ⟨hcfg, hext', FullSparseInv.with_fuel_scratch hsp_leg hlen' (by rw [hcore]) hpr⟩
  obtain ⟨hm6', _, hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext' hlen' hm'
  have hv' : searchView (toFullHdr c s') = searchView h := by
    rw [← hhdr]; exact searchView_toFullHdr_congr hcore hpr.2
  refine hQ (toFullHdr c s') ext' (toArrVals s') m' hm6' hv'
    (by dsimp only [toFullHdr]; rw [hcore, hfl_eq])
    (by dsimp only [toFullHdr]; rw [hcore, hoom_eq])
    hl' (searchSparseInv_of_legacy hinv_leg.sparse) hm_sp'

/-- Adapt `Restart.Spec.restartDueSpec` (`kissat_restarting`) over `SearchMem`. -/
public theorem adapt_search_restarting {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_restarting" Restart.Spec.restartDueSpec) :
    Γ.Has "kissat_restarting"
      (searchRestartingSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, hoom_eq, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  have hm_f : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m := by
    unfold FullM6HdrMem at hm_m6
    exact sep_cast hm_m6 (by ac_rfl)
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Restart.Spec.restartDueSpec]
  refine FullContract.intro (w := ()) hlen trivial hm_f ?_
  rintro ⟨res, ⟨⟩⟩ s' m' hlen' ⟨hcore, _, hpr⟩ hm'
  have hinv_leg : FullM6HdrInv c F0 ext s' :=
    ⟨hcfg, hext, FullSparseInv.of_safetySlice hsp_leg hlen' hcore hpr⟩
  have hm_m6' : (FullM6HdrMem c ext s' ⋆ R) m' := by
    unfold FullM6HdrMem; exact sep_cast hm' (by ac_rfl)
  obtain ⟨hm6', _, hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext hlen' hm_m6'
  have hv' : searchView (toFullHdr c s') = searchView h := by
    rw [← hhdr]; exact searchView_toFullHdr_congr hcore hpr.2
  refine hQ res (toFullHdr c s') ext (toArrVals s') m' hm6' hv'
    (by dsimp only [toFullHdr]; rw [hcore, hfl_eq])
    (by dsimp only [toFullHdr]; rw [hcore, hoom_eq])
    hl' (searchSparseInv_of_legacy hinv_leg.sparse) hm_sp'

/-- Adapt `Restart.Spec.restartSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_restart {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_restart" Restart.Spec.restartSpec) :
    Γ.Has "kissat_restart"
      (restartSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  have hm_f : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m := by
    unfold FullM6HdrMem at hm_m6; exact sep_cast hm_m6 (by ac_rfl)
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Restart.Spec.restartSpec]
  refine FullContract.intro hlen hsp_leg.1 hm_f ?_
  rintro ⟨⟩ s' m' _ ⟨hfields, hcore', hle, hpr⟩ hm'
  have hll' : FullLastLearnedWf s' := by
    intro i hi
    have h0 := hsp_leg.2.2.2.1.1 i hi
    dsimp only [fullArenaClauseRefs] at h0 ⊢
    rw [hpr.1, hfields]; exact h0
  have hlm' : FullLitMarksClear c s' := by
    unfold FullLitMarksClear FullMrkZero; rw [hfields]; exact hsp_leg.2.1
  have hnd' : FullArenaVarsNodup s' := by
    unfold FullArenaVarsNodup fullArenaClauseRefs fullArenaClauseGarb fullArenaClauseLits
    rw [hfields]; exact hsp_leg.2.2.1
  have hinv' : FullM6HdrInv c F0 ext s' :=
    ⟨hcfg, hext, ⟨hcore', hlm', hnd', ⟨hll', hpr.2 ▸ hsp_leg.2.2.2.1.2⟩,
      by rw [hfields]; exact hsp_leg.2.2.2.2⟩⟩
  have hm_m6' : (FullM6HdrMem c ext s' ⋆ R) m' := by
    unfold FullM6HdrMem; exact sep_cast hm' (by ac_rfl)
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext hcore'.lengths hm_m6'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  obtain ⟨_, hw'⟩ := hcore'.witness
  have hcl_to' := hdr_cur_level_toNat hcore'.lengths hw'.cur_level_le
  refine hQ (toFullHdr c s') ext (toArrVals s') m' hm6' hce' hb' hl'
    (searchSparseInv_of_legacy hinv'.sparse)
    (by dsimp only [toFullHdr]; rw [hfields, hfl_eq])
    (by rw [hcl_to', ← hcl_eq]; exact hle)
    hm_sp'

/-- Adapt `Reorder.Spec.reorderSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_reorder {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_reorder" Reorder.Spec.reorderSpec) :
    Γ.Has "kissat_reorder"
      (reorderSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  have hm_f : (FullMem c s ⋆ (m6ExtMem (m6ExtAddr c.hdr) ext ⋆ R)) m := by
    unfold FullM6HdrMem at hm_m6; exact sep_cast hm_m6 (by ac_rfl)
  subst hhp
  refine hFn (c.hdr, budget, ()) m Q X ?_
  dsimp only [Reorder.Spec.reorderSpec]
  refine FullContract.intro hlen hsp_leg hm_f ?_
  rintro ⟨res, ⟨⟩⟩ s' m' _ ⟨hsp', _, hcl', hfl'⟩ hm'
  have hm_m6' : (FullM6HdrMem c ext s' ⋆ R) m' := by
    unfold FullM6HdrMem; exact sep_cast hm' (by ac_rfl)
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext hsp'.lengths hm_m6'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  obtain ⟨_, hw'⟩ := hsp'.1.witness
  have hcl_to' := hdr_cur_level_toNat hsp'.lengths hw'.cur_level_le
  refine hQ res (toFullHdr c s') ext (toArrVals s') m' hm6' hce' hb' hl'
    (searchSparseInv_of_legacy hsp')
    (by
      apply BitVec.eq_of_toNat_eq
      rw [hcl_to', hcl', hcl_eq])
    (by dsimp only [toFullHdr]; rw [hfl', hfl_eq])
    hm_sp'

/-- Adapt `Walk.Spec.rephaseSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_rephase {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_rephase" Walk.Spec.rephaseSpec) :
    Γ.Has "kissat_rephase"
      (rephaseSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Walk.Spec.rephaseSpec]
  refine M6HdrContract.intro hcfg hext hlen hsp_leg hm_m6 ?_
  rintro ⟨⟩ ext' s' m' hext' _ _ ⟨hsp', _, _, hcl', hfl', _⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq
      hcfg hext' hsp'.lengths hm'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  obtain ⟨_, hw'⟩ := hsp'.1.witness
  have hcl_to' := hdr_cur_level_toNat hsp'.lengths hw'.cur_level_le
  have hfl_le : (toFullHdr c s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  refine hQ (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl'
    (searchSparseInv_of_legacy hsp')
    (by rw [hcl_to', ← hcl_eq]; exact hcl')
    hfl_le hm_sp'

/-- Adapt `Decide.Spec.decideSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_decide {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_decide" Decide.Spec.decideSpec) :
    Γ.Has "kissat_decide"
      (decideSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, hte_eq, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Decide.Spec.decideSpec]
  refine M6HdrContract.intro hcfg hext hlen hsp_leg.1 hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ ext' s' m' hext' _ hlen' ⟨⟨hmod, hcore', hpr, hr, _, h1⟩, _⟩ hm'
  have hlm' : FullLitMarksClear c s' := by
    unfold FullLitMarksClear FullMrkZero; rw [hmod]; exact hsp_leg.2.1
  have hnd' : FullArenaVarsNodup s' := by
    unfold FullArenaVarsNodup fullArenaClauseRefs fullArenaClauseGarb fullArenaClauseLits
      fullArenaClauseRefsCore fullArenaClauseGarbCore fullArenaHdrCore fullArenaClauseLitsCore
      fullArenaClauseSizeCore
    rw [hmod]; exact hsp_leg.2.2.1
  have hll' : FullLastLearnedWf s' := by
    intro i hi
    have h0 := hsp_leg.2.2.2.1.1 i hi
    dsimp only [fullArenaClauseRefs, fullArenaClauseRefsCore] at h0 ⊢
    rw [hmod, hpr.1]; exact h0
  have hsp' : FullSparseInv c F0 s' :=
    ⟨hcore', hlm', hnd', ⟨hll', hpr.2 ▸ hsp_leg.2.2.2.1.2⟩,
      by rw [hmod]; exact hsp_leg.2.2.2.2⟩
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot (.refl c) hpad_eq hcfg hext' hlen' hm'
  have hce' : h.CfgEq (toFullHdr c s') := by rw [← hhdr]; exact toFullHdr_cfgEq c s s'
  obtain ⟨_, hw'⟩ := hcore'.witness
  have hcl_to' := hdr_cur_level_toNat hlen' hw'.cur_level_le
  have hte_to' := (hdr_cur_toNat_eqs c s' hlen').2.2.2.1
  refine hQ res (toFullHdr c s') ext' (toArrVals s') m' hm6' hce' hb' hl'
    (searchSparseInv_of_legacy hsp')
    (by dsimp only [toFullHdr]; rw [hmod, hfl_eq])
    hr (fun he1 => by
      obtain ⟨hcl_inc, hte_inc⟩ := h1 he1
      exact ⟨by rw [hcl_to', hcl_inc, ← hcl_eq], by rw [hte_to', hte_inc, ← hte_eq]⟩)
    hm_sp'

/-- Adapt `Proof.Search.Spec.simplifySpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_simplify {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_simplify" Proof.Search.Spec.simplifySpec) :
    Γ.Has "kissat_simplify"
      (searchSimplifySpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  subst hhp
  refine hFn (c.hdr, dp, de, ()) m Q X ?_
  dsimp only [Proof.Search.Spec.simplifySpec]
  refine M6HdrCfgContract.intro (w := F0) hcfg hext hlen hsp_leg hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ c' ext' s' m' hc hcfg' hext' _ hlen' ⟨hr, hfl', h20, h1⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot hc hpad_eq hcfg' hext' hlen' hm'
  have hcmp' : CompactCfgCompat h (toFullHdr c' s') := by
    rw [← hhdr]; exact compactCfgCompat_of_fullCfgCompat hc
  have hfl_le : (toFullHdr c' s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  refine hQ res (toFullHdr c' s') ext' (toArrVals s') m' hm6' hcmp' hb' hl' hr hfl_le h20
    (fun he1 => let ⟨hsp', hcl0'⟩ := h1 he1
      ⟨searchSparseInv_of_legacy hsp', by dsimp only [toFullHdr]; rw [hcl0']⟩)
    hm_sp'

/-! ## 3. Top-Level Legacy-Contract Bridges via `extraArrFrame (legacyPadOkFrom (some c))` -/

/-- Lift a `preprocessSpecWith` WP proof for `extraArrFrame (legacyPadOkFrom (some c))`
to legacy `Proof.Search.Spec.preprocessSpec` (`M6HdrCfgContract`). -/
public theorem legacy_preprocess_of_framed {Γ : Env}
    (hImpl : ∀ (c : FullCfg),
      ∀ xs m Q X,
        preprocessSpecWith
          (extraArrFrame (legacyPadOkFrom (some c)) preprocessArrs c.pad) xs m Q X →
        Func.wp Γ Src.Search.kissat_preprocess_body xs m Q X) :
    ∀ xs m Q X, Proof.Search.Spec.preprocessSpec xs m Q X →
      Func.wp Γ Src.Search.kissat_preprocess_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, ⟨hsp, hl0⟩, hm, hQ⟩
  obtain ⟨hm6, hb, hl, hm_sp⟩ :=
    open_m6_split (some c) preprocessArrs preprocessArrs_nodup
      (fun _ heq => by injection heq with heq; subst heq; exact .refl c)
      (.refl c) rfl hcfg hext hlen hm
  refine hImpl c (c.hdr, ()) m Q X
    ⟨F0, toFullHdr c s, ext, toArrVals s, R, hm6, hb, hl,
      searchSparseInv_of_legacy hsp, by dsimp only [toFullHdr]; rw [hl0], hm_sp, ?_⟩
  intro res h' ext' vs' m' hm6' _ hb' hl' hr hfl' h20 h1 h10 hm'
  unfold SearchPrepMem at hm'
  obtain ⟨c', s', hcompat, _, _, hcfg', hext', hlen', hhdr', _, _, _, hcl', hel',
      hfl_eq', _, _, hin', hm_m6'⟩ :=
    reconstruct_m6_split (some c) preprocessArrs preprocessArrs_nodup (Pad := c.pad) (R := R)
      hm6' hb' hl' (sep_cast hm' (by ac_rfl))
  have hcomp_c : FullCfgCompat c c' := hcompat c rfl
  have hec_eq := (hdr_cap_toNat_eqs c' s').2.2.2.2.2.2.2.2.1
  refine hQ (res, ()) c' ext' s' m' hcomp_c hcfg' hext' trivial hlen'
    ⟨hr, by rw [hfl_eq']; exact hfl', h20,
      fun he1 => let ⟨hsp', hcl0'⟩ := h1 he1
        ⟨searchSparseInv_to_legacy (List.Subset.refl _) hhdr' hlen' hcl' hel' hin' hsp',
          by rw [hcl', hcl0']; rfl⟩,
      fun he10 => by rw [hel', ← hec_eq, hhdr']; exact h10 he10⟩
    hm_m6'

/-- Lift a `simplifySpecWith` WP proof for `extraArrFrame (legacyPadOkFrom (some c))`
to legacy `Proof.Search.Spec.simplifySpec` (`M6HdrCfgContract`). -/
public theorem legacy_simplify_of_framed {Γ : Env}
    (hImpl : ∀ (c : FullCfg),
      ∀ xs m Q X,
        simplifySpecWith
          (extraArrFrame (legacyPadOkFrom (some c)) preprocessArrs c.pad) xs m Q X →
        Func.wp Γ Src.Search.kissat_simplify_body xs m Q X) :
    ∀ xs m Q X, Proof.Search.Spec.simplifySpec xs m Q X →
      Func.wp Γ Src.Search.kissat_simplify_body xs m Q X := by
  rintro ⟨hp, dp, de, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, hsp, hm, hQ⟩
  obtain ⟨hm6, hb, hl, hm_sp⟩ :=
    open_m6_split (some c) preprocessArrs preprocessArrs_nodup
      (fun _ heq => by injection heq with heq; subst heq; exact .refl c)
      (.refl c) rfl hcfg hext hlen hm
  refine hImpl c (c.hdr, dp, de, ()) m Q X
    ⟨F0, toFullHdr c s, ext, toArrVals s, R, hm6, hb, hl,
      searchSparseInv_of_legacy hsp, hm_sp, ?_⟩
  intro res h' ext' vs' m' hm6' _ hb' hl' hr hfl' h20 h1 hm'
  unfold SearchPrepMem at hm'
  obtain ⟨c', s', hcompat, _, _, hcfg', hext', hlen', hhdr', _, _, _, hcl', hel',
      hfl_eq', _, _, hin', hm_m6'⟩ :=
    reconstruct_m6_split (some c) preprocessArrs preprocessArrs_nodup (Pad := c.pad) (R := R)
      hm6' hb' hl' (sep_cast hm' (by ac_rfl))
  have hcomp_c : FullCfgCompat c c' := hcompat c rfl
  refine hQ (res, ()) c' ext' s' m' hcomp_c hcfg' hext' trivial hlen'
    ⟨hr, by rw [hfl_eq']; exact hfl', h20,
      fun he1 => let ⟨hsp', hcl0'⟩ := h1 he1
        ⟨searchSparseInv_to_legacy (List.Subset.refl _) hhdr' hlen' hcl' hel' hin' hsp',
          by rw [hcl', hcl0']; rfl⟩⟩
    hm_m6'

/-- Lift a `searchSpecWith` WP proof for `extraArrFrame (legacyPadOkFrom (some c))`
to legacy `Proof.Search.Spec.searchSpec` (`M6HdrCfgContract`). -/
public theorem legacy_search_of_framed {Γ : Env}
    (hImpl : ∀ (c : FullCfg),
      ∀ xs m Q X,
        searchSpecWith
          (extraArrFrame (legacyPadOkFrom (some c)) searchArrs c.pad) xs m Q X →
        Func.wp Γ Src.Search.kissat_search_body xs m Q X) :
    ∀ xs m Q X, Proof.Search.Spec.searchSpec xs m Q X →
      Func.wp Γ Src.Search.kissat_search_body xs m Q X := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, ext, s, F0, R, rfl, hcfg, hext, hlen, ⟨hsp, hl0⟩, hm, hQ⟩
  obtain ⟨hm6, hb, hl, hm_sp⟩ :=
    open_m6_split (some c) searchArrs searchArrs_nodup
      (fun _ heq => by injection heq with heq; subst heq; exact .refl c)
      (.refl c) rfl hcfg hext hlen hm
  refine hImpl c (c.hdr, ()) m Q X
    ⟨F0, toFullHdr c s, ext, toArrVals s, R, hm6, hb, hl,
      searchSparseInv_of_legacy hsp, by dsimp only [toFullHdr]; rw [hl0], hm_sp, ?_⟩
  intro res h' ext' vs' m' hm6' _ hb' hl' hr h20 h10 hm'
  unfold SearchMem at hm'
  obtain ⟨c', s', hcompat, _, _, hcfg', hext', hlen', hhdr', _, _, _, _, hel',
      _, _, _, _, hm_m6'⟩ :=
    reconstruct_m6_split (some c) searchArrs searchArrs_nodup (Pad := c.pad) (R := R)
      hm6' hb' hl' (sep_cast hm' (by ac_rfl))
  have hcomp_c : FullCfgCompat c c' := hcompat c rfl
  have hec_eq := (hdr_cap_toNat_eqs c' s').2.2.2.2.2.2.2.2.1
  refine hQ (res, ()) c' ext' s' m' hcomp_c hcfg' hext' trivial hlen'
    ⟨hr, h20, fun he10 => by rw [hel', ← hec_eq, hhdr']; exact h10 he10⟩
    hm_m6'

/-- Adapt `Proof.Search.Spec.preprocessSpec` over `SearchPrepMem` (`preprocessArrs`). -/
public theorem adapt_preprocess_padded {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_preprocess" Proof.Search.Spec.preprocessSpec) :
    Γ.Has "kissat_preprocess"
      (preprocessSpecWith (extraArrFrame (legacyPadOkFrom r) preprocessArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  unfold SearchPrepMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, hfl_eq, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r preprocessArrs preprocessArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy (List.Subset.refl _) hhdr hlen hcl_eq hel_eq hin hsp
  have hcl_s0 : s.core.cur_level = 0 := by rw [hcl_eq, hcl0]; rfl
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Proof.Search.Spec.preprocessSpec]
  refine M6HdrCfgContract.intro (w := F0) hcfg hext hlen ⟨hsp_leg, hcl_s0⟩ hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ c' ext' s' m' hc hcfg' hext' _ hlen' ⟨hr, hfl', h20, h1, h10⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r preprocessArrs preprocessArrs_nodup hroot hc hpad_eq hcfg' hext' hlen' hm'
  have hcmp' : CompactCfgCompat h (toFullHdr c' s') := by
    rw [← hhdr]; exact compactCfgCompat_of_fullCfgCompat hc
  have hfl_le : (toFullHdr c' s').fuel.toNat ≤ h.fuel.toNat := by
    dsimp only [toFullHdr]; rw [← hfl_eq]; exact hfl'
  have hec_eq := (hdr_cap_toNat_eqs c' s').2.2.2.2.2.2.2.2.1
  refine hQ res (toFullHdr c' s') ext' (toArrVals s') m' hm6' hcmp' hb' hl' hr hfl_le h20
    (fun he1 => let ⟨hsp', hcl0'⟩ := h1 he1
      ⟨searchSparseInv_of_legacy hsp', by dsimp only [toFullHdr]; rw [hcl0']⟩)
    (fun he10 => by
      have hel_s' := hdr_extend_len_toNat (h10 he10)
      rw [hel_s', hec_eq]; exact h10 he10)
    hm_sp'

/-- Adapt `Proof.Search.Spec.searchSpec` over `SearchMem` (`searchArrs`). -/
public theorem adapt_search_padded {Γ : Env}
    (r : Option FullCfg) (Pad : Mem 64 → Prop)
    (hFn : Γ.Has "kissat_search" Proof.Search.Spec.searchSpec) :
    Γ.Has "kissat_search"
      (searchSpecWith (extraArrFrame (legacyPadOkFrom r) searchArrs Pad)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hcl0, hm, hQ⟩
  unfold SearchMem at hm
  obtain ⟨c, s, hroot, hhp, hpad_eq, hcfg, hext, hlen, hhdr, _, _, _, hcl_eq,
      hel_eq, _, _, _, hin, hm_m6⟩ :=
    reconstruct_m6_split r searchArrs searchArrs_nodup (Pad := Pad) (R := R)
      hm6 hb hl (sep_cast hm (by ac_rfl))
  have hsp_leg :=
    searchSparseInv_to_legacy preprocessArrs_subset_searchArrs hhdr hlen hcl_eq hel_eq hin hsp
  have hcl_s0 : s.core.cur_level = 0 := by rw [hcl_eq, hcl0]; rfl
  subst hhp
  refine hFn (c.hdr, ()) m Q X ?_
  dsimp only [Proof.Search.Spec.searchSpec]
  refine M6HdrCfgContract.intro (w := F0) hcfg hext hlen ⟨hsp_leg, hcl_s0⟩ hm_m6 ?_
  rintro ⟨res, ⟨⟩⟩ c' ext' s' m' hc hcfg' hext' _ hlen' ⟨hr, h20, h10⟩ hm'
  obtain ⟨hm6', hb', hl', hm_sp'⟩ :=
    open_m6_split r searchArrs searchArrs_nodup hroot hc hpad_eq hcfg' hext' hlen' hm'
  have hcmp' : CompactCfgCompat h (toFullHdr c' s') := by
    rw [← hhdr]; exact compactCfgCompat_of_fullCfgCompat hc
  have hec_eq := (hdr_cap_toNat_eqs c' s').2.2.2.2.2.2.2.2.1
  refine hQ res (toFullHdr c' s') ext' (toArrVals s') m' hm6' hcmp' hb' hl' hr h20
    (fun he10 => by
      have hel_s' := hdr_extend_len_toNat (h10 he10)
      rw [hel_s', hec_eq]; exact h10 he10)
    hm_sp'

/-! ## 4. Top-Level `Src.Search` Segment Certificate & UNSAT Non-Vacuity Helpers -/

private theorem preprocessSpec_xfree : Proof.Search.Spec.preprocessSpec.XFree := by
  unfold Proof.Search.Spec.preprocessSpec; exact M6HdrCfgContract.toSpec_xfree _

private theorem simplifySpec_xfree : Proof.Search.Spec.simplifySpec.XFree := by
  unfold Proof.Search.Spec.simplifySpec; exact M6HdrCfgContract.toSpec_xfree _

private theorem searchSpec_xfree : Proof.Search.Spec.searchSpec.XFree := by
  unfold Proof.Search.Spec.searchSpec; exact M6HdrCfgContract.toSpec_xfree _

private theorem solveBytesSeededSpec_xfree : Proof.Search.Spec.solveBytesSeededSpec.XFree := by
  unfold Proof.Search.Spec.solveBytesSeededSpec; exact FnContract.toSpec_xfree _

/-- Top-level `SegCert` for `Src.Search.fns` assembled from `Proofs.Search.*` and shims. -/
public theorem search_cert : SegCert searchDeps Src.Search.fns Proof.Search.Spec.specs := by
  intro Γ hdeps hSat
  have hPrep : Γ.Has "kissat_preprocess" Proof.Search.Spec.preprocessSpec :=
    Lib.SpecTable.has_at hSat 0 rfl preprocessSpec_xfree
  have hSimp : Γ.Has "kissat_simplify" Proof.Search.Spec.simplifySpec :=
    Lib.SpecTable.has_at hSat 1 rfl simplifySpec_xfree
  have hSearch : Γ.Has "kissat_search" Proof.Search.Spec.searchSpec :=
    Lib.SpecTable.has_at hSat 2 rfl searchSpec_xfree
  have hSeeded : Γ.Has "kissat_solve_bytes_seeded" Proof.Search.Spec.solveBytesSeededSpec :=
    Lib.SpecTable.has_at hSat 3 rfl solveBytesSeededSpec_xfree
  exact
    ⟨ SpecEntry.Impl.of (legacy_preprocess_of_framed fun c =>
        kissat_preprocess_wp_framed Γ
          (extraArrFrame (legacyPadOkFrom (some c)) preprocessArrs c.pad)
          (extraArrFrame_ok (legacyPadOkFrom_ok (some c)) preprocessArrs c.pad)
          (adapt_prep_lucky (some c) c.pad (deps_has_lucky_late hdeps))
          (adapt_prep_propagate (some c) c.pad (deps_has_propagate hdeps))
          (adapt_prep_sparse_collect (some c) c.pad (deps_has_arena_sweep hdeps))
          (adapt_prep_compact (some c) c.pad (deps_has_compact hdeps))
          (adapt_prep_scale_delta (some c) c.pad (deps_has_scale_delta hdeps))
          (adapt_prep_probe (some c) c.pad (deps_has_probe hdeps))
          (adapt_prep_compact_needed (some c) c.pad (deps_has_compact_needed hdeps)))
    , SpecEntry.Impl.of (legacy_simplify_of_framed fun c =>
        kissat_simplify_wp_framed Γ
          (extraArrFrame (legacyPadOkFrom (some c)) preprocessArrs c.pad)
          (adapt_prep_backtrack (some c) c.pad (deps_has_backtrack hdeps))
          (adapt_prep_probe (some c) c.pad (deps_has_probe hdeps))
          (adapt_prep_eliminate (some c) c.pad (deps_has_eliminate hdeps))
          (adapt_prep_compact_needed (some c) c.pad (deps_has_compact_needed hdeps))
          (adapt_prep_compact (some c) c.pad (deps_has_compact hdeps)))
    , SpecEntry.Impl.of (legacy_search_of_framed fun c =>
        kissat_search_wp_framed Γ
          (extraArrFrame (legacyPadOkFrom (some c)) searchArrs c.pad)
          (extraArrFrame_ok (legacyPadOkFrom_ok (some c)) searchArrs c.pad)
          (adapt_search_lucky (some c) c.pad (deps_has_lucky_late hdeps))
          (adapt_search_classify (some c) c.pad (deps_has_update_classify hdeps))
          (adapt_search_set_watermark (some c) c.pad (deps_has_set_watermark hdeps))
          (adapt_search_propagate (some c) c.pad (deps_has_propagate hdeps))
          (adapt_search_analyze (some c) c.pad (deps_has_analyze hdeps))
          (adapt_search_reduce (some c) c.pad (deps_has_reduce hdeps))
          (adapt_search_switch_mode (some c) c.pad (deps_has_switch_mode hdeps))
          (adapt_search_restarting (some c) c.pad (deps_has_restart_due hdeps))
          (adapt_search_restart (some c) c.pad (deps_has_restart hdeps))
          (adapt_search_reorder (some c) c.pad (deps_has_reorder hdeps))
          (adapt_search_rephase (some c) c.pad (deps_has_rephase hdeps))
          (adapt_search_simplify (some c) c.pad hSimp)
          (adapt_search_decide (some c) c.pad (deps_has_decide hdeps)))
    , SpecEntry.Impl.of (fun a m Q X hs =>
        kissat_solve_bytes_seeded_wp_framed Γ legacyPadOk (legacyPadOkFrom_ok none)
          (adapt_init_workspace (deps_has_mem_init hdeps))
          (fun Pad => adapt_parse_dimacs_body none Pad (deps_has_parse_body hdeps))
          (fun Pad => adapt_preprocess_padded none Pad hPrep)
          (fun Pad => adapt_search_padded none Pad hSearch)
          (deps_has_extend hdeps)
          (adapt_check_model (deps_has_check_model hdeps))
          a m Q X (solveBytesSeeded_legacy_le a m Q X hs))
    , SpecEntry.Impl.of (fun a m Q X hs =>
        kissat_solve_bytes_wp Γ (hSeeded.of_le solveBytesSeeded_new_le_legacy)
          a m Q X (solveBytes_legacy_le a m Q X hs))
    , trivial
    ⟩

/-- Concrete UNSAT non-vacuity helper for `Proof.Search.Cert.cert_unsat_nv`. -/
public theorem search_cert_unsat_nv {Γ : Env} (hSat : Γ.Sat Proof.Search.Spec.specs) :
    Func.wp Γ Src.Search.kissat_solve_bytes_body
      (Proof.Spec.nvM6CnfPtr, BitVec.ofNat 64 Proof.Spec.nvM6UnsatBytes.length,
        Proof.Spec.nvM6UnsatWorkPtr, BitVec.ofNat 64 Proof.Spec.nvM6WorkLen, 16#64, ())
      Proof.Spec.nvM6UnsatInitMem
      (fun rs m' =>
        match rs with
        | (r, ()) =>
          r = 20#64 ∧ Proof.Spec.nvM6UnsatCnf.Unsat ∧
            (bytes Proof.Spec.nvM6CnfPtr Proof.Spec.nvM6UnsatBytes ⋆
              region Proof.Spec.nvM6UnsatWorkPtr Proof.Spec.nvM6WorkLen) m')
      (fun _ _ _ _ => False) := by
  have hSeeded : Γ.Has "kissat_solve_bytes_seeded" Proof.Search.Spec.solveBytesSeededSpec :=
    Lib.SpecTable.has_at hSat 3 rfl solveBytesSeededSpec_xfree
  have hImpl := kissat_solve_bytes_wp Γ (hSeeded.of_le solveBytesSeeded_new_le_legacy)
  exact Proof.Spec.fullM6_unsat_nv Γ Src.Search.kissat_solve_bytes_body
    (fun a m Q X hs => hImpl a m Q X (solveBytes_legacy_le a m Q X hs))

end LeanQbe.T.Examples.Kissat.Proof.Search