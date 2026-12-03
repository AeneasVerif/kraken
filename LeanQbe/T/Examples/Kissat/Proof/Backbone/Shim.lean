/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Backbone.Inv
public import LeanQbe.T.Examples.Kissat.Proof.Backbone.ShimBase
public import LeanQbe.T.Examples.Kissat.Spec.Backbone
public import LeanQbe.T.Examples.Kissat.Src.Backbone
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Spec.Float64.Base
import LeanQbe.T.Examples.Kissat.Spec.Backbone.Base
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_schedule_backbone_candidates
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_keep_backbone_candidates
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_backtrack
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_propagate
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_analyze
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_backbone_round
import LeanQbe.T.Examples.Kissat.Spec.Backbone.kissat_binary_clauses_backbone
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.FramedDeps
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.RoundHelpers
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_schedule_backbone_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_keep_backbone_candidates
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_backtrack
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_propagate
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_analyze
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_backbone_round
import LeanQbe.T.Examples.Kissat.Proofs.Backbone.kissat_binary_clauses_backbone
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Backtrack.Spec
import LeanQbe.T.Examples.Kissat.Proof.Clause.Spec
import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
import LeanQbe.T.Examples.Kissat.Proof.PropSearch.Spec
import LeanQbe.T.Examples.Kissat.Proof.Watch.Spec
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Spec Shims for `Kissat.Proof.Backbone` (`Proof.Backbone.Shim`)

Adapts legacy `FullMem` / `FullM6HdrMem` contracts in `Proof.Backbone.Spec` and
upstream dependency specs in `Proof.Backbone.Spec.deps` to the canonical FrameCalc
proofs in `Proofs.Backbone` (`ShimBase` holds Rows `1–5` and shared invariant bridges):
1. `bbRoundFrame`, `bbRoundCtx`, round-callee adapters, and `round_legacy_shim` (Row `6`).
2. `bbTopFrame`, `BbLegacyHFr`, `BbLegacyExtRel`, top-callee adapters, and
   `top_legacy_shim` (Row `7`).
3. `backbone_cert : SegCert Proof.Backbone.Spec.deps Src.Backbone.fns Proof.Backbone.Spec.specs`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Backbone.Shim

open Std Std.Sat Std.ExtHashMap Kraken.Bedrock2.Test
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.ProofUtil
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Proofs.Dense (denseWatchLargeOk_congr)
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Backbone
open LeanQbe.T.Examples.Kissat.Src.Backbone
open LeanQbe.T.Examples.Kissat.Proofs.Backbone
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
open LeanQbe.T.Examples.Kissat.Proof.Backbone
open LeanQbe.T.Examples.Kissat.Proof.Backbone.Spec

/-! ## 3. Shared Array-Length, Witness & Trail Helpers -/

private theorem mrk_eq_of_zero {n : Nat} {m1 m2 : List (BitVec 8)}
    (hl1 : m1.length = n) (hl2 : m2.length = n)
    (hz1 : ∀ v < n, m1[v]?.getD 0#8 = 0#8) (hz2 : ∀ v < n, m2[v]?.getD 0#8 = 0#8) :
    m1 = m2 := by
  refine List.ext_getElem (hl1.trans hl2.symm) fun i hi1 hi2 => ?_
  have hlt : i < n := hl1 ▸ hi1
  have h1 := hz1 i hlt; have h2 := hz2 i hlt
  simp only [List.getElem?_eq_getElem hi1, List.getElem?_eq_getElem hi2,
    Option.getD_some] at h1 h2
  exact h1.trans h2.symm

private theorem bbRoundArrs_sub_bbTopArrs : bbRoundArrs ⊆ bbTopArrs := by decide

private theorem cwi_congr_of_hin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 vs2 : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs1)
    (hv : vs2.values = vs1.values) (hl : vs2.level = vs1.level)
    (hr : vs2.reason = vs1.reason) (ht : vs2.trail = vs1.trail)
    (htp : vs2.trail_pos = vs1.trail_pos) (hft : vs2.frame_trail = vs1.frame_trail)
    (hwv : vs2.watch_vec = vs1.watch_vec) (hws : vs2.watch_stk = vs1.watch_stk)
    (har : vs2.arena = vs1.arena) : CoreWitnessInv F0 F_cur h vs2 :=
  { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound
    arena := har ▸ hw.arena, watches := har ▸ hwv ▸ hws ▸ hw.watches
    cur_level_le := hw.cur_level_le, trail_lits_lt := fun i hi => ht ▸ hw.trail_lits_lt i hi
    trail_vars_nodup := fun i j hi hj => ht ▸ hw.trail_vars_nodup i j hi hj
    vals_domain := fun l hl_lt => hv ▸ hw.vals_domain l hl_lt
    vals_true_iff := fun l hl_lt => hv ▸ ht ▸ hw.vals_true_iff l hl_lt
    vals_false_iff := fun l hl_lt => hv ▸ ht ▸ hw.vals_false_iff l hl_lt
    lvl_le := fun i hi => hl ▸ ht ▸ hw.lvl_le i hi
    dec_earliest := fun i j hi hj h1 h2 => by
      rw [hl, hr, ht] at *; exact hw.dec_earliest i j hi hj h1 h2
    levels_inhabited := fun L hL1 hL2 => hl ▸ ht ▸ hw.levels_inhabited L hL1 hL2
    level0_sound := fun i hi hlv => by rw [hl, ht] at *; exact hw.level0_sound i hi hlv
    trail_pos_inv := fun i hi => htp ▸ ht ▸ hw.trail_pos_inv i hi
    level0_rsn_none := fun idx hidx hlv => by
      rw [hr, hl, ht] at *; exact hw.level0_rsn_none idx hidx hlv
    frame_trail_lt := fun L hL => hft ▸ hw.frame_trail_lt L hL
    frame_trail_mono := fun L1 L2 h12 h2 => hft ▸ hw.frame_trail_mono L1 L2 h12 h2
    frame_trail_before_lt := fun i L hi hL => by
      rw [hl, ht, hft] at *; exact hw.frame_trail_before_lt i L hi hL
    reason_inv := fun idx hidx hne => by
      rw [hr, hl, ht, har] at *; exact hw.reason_inv idx hidx hne
    reason_lit_mem := fun idx hidx hne => by
      rw [hr, ht, har] at *; exact hw.reason_lit_mem idx hidx hne
    srch_ok := har ▸ hw.srch_ok }

private theorem bbWatchSlice_of_dense {F_cur : List (List Nat)} {cur_vars alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : Dense.WatchSliceOk F_cur cur_vars alen ar wstk lit p rem) :
    BbWatchSliceOk F_cur cur_vars wstk lit p rem := by
  induction hs with
  | empty => exact .empty
  | bin hw hbf hne hlt hent _ ih => exact .bin hw hbf hne hlt hent ih
  | large hw _ hbf _ _ _ ih => exact .large hw hbf ih

private theorem unsat_of_conflict_level0 {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hw : FullWitnessInv c F0 F_cur s.core) (hl0 : s.core.cur_level = 0)
    (hcf : FullConflictOkW F_cur s) : F0.Unsat := by
  apply hw.ext_sound.2
  apply unsat_of_entails_nil
  rw [CNF.entails_clause_def]
  intro α hα
  exfalso
  have htr : ∀ l < 2 * s.core.cur_vars, s.core.vals[l]?.getD 0#8 = 255#8 →
      ¬ (cnfClause [l]).Sat α := by
    intro l hl hff
    obtain ⟨j, hj, heq⟩ := (hw.vals_false_iff l hl).mp hff
    have hlv := hw.lvl_le j hj; rw [hl0] at hlv
    have hsat := CNF.entails_clause_def.mp (hw.level0_sound j hj (Nat.le_zero.mp hlv)) α hα
    rw [heq] at hsat
    change (cnfClause [litNeg l]).Sat α at hsat
    exact (sat_cnfClause_litNeg_iff α l).mp hsat
  rcases hcf with ⟨_, hc0, hc1, hv0, hv1, hent⟩ | ⟨_, href, hng, hlits⟩
  · obtain ⟨l, hm, hs⟩ := (clause_sat_cnfClause_iff α _).mp (CNF.entails_clause_def.mp hent α hα)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · exact htr _ hc0 hv0 ((sat_cnfClause_singleton α _).mpr hs)
    · exact htr _ hc1 hv1 ((sat_cnfClause_singleton α _).mpr hs)
  · obtain ⟨l, hm, hs⟩ := (clause_sat_cnfClause_iff α _).mp
      (CNF.entails_clause_def.mp (hw.arena.entails _ href hng) α hα)
    exact htr l (hw.arena.lits_lt _ href hng l hm) (hlits l hm)
      ((sat_cnfClause_singleton α l).mpr hs)

/-! ## 4. Round Context, Callee Adapters & Row 6 (`kissat_backbone_round`) -/

private abbrev bbRoundExPred (s0 : FullState) : FullState → FullHdr → Prop :=
  fun s_ex _ => s_ex = s0

private def bbRoundFrame (c : FullCfg) (s0 : FullState) : BackboneExtraFrame :=
  denseExtraFrame c bbRoundArrs (bbRoundExPred s0)

private def bbRoundCtx (c : FullCfg) (F_cur : List (List Nat)) (s0 : FullState) : BbRoundCtx :=
  fun F' h' vs' => F' = F_cur ∧ h' = toFullHdr c s0 ∧ vs' = toArrVals s0

private theorem bbRoundFrame_congr (c : FullCfg) (s0 : FullState) :
    ∀ {hp h1 h2}, BbHdrFrame h1 h2 → bbRoundFrame c s0 hp h1 = bbRoundFrame c s0 hp h2 := by
  intro hp h1 h2 hfr; funext m; apply propext
  constructor <;> rintro ⟨s_ex, rfl, hcs, hlen, htl, hmc, hel, rfl, hm⟩
  · exact ⟨s_ex, rfl, hcs.trans hfr.cfg, hlen, by rw [hfr.tmp_len]; exact htl,
      by rw [hfr.min_clr_len]; exact hmc, by rw [hfr.extend_len]; exact hel, rfl,
      by rwa [← ArrSet.congr_hdr hfr.cfg]⟩
  · exact ⟨s_ex, rfl, hcs.trans hfr.cfg.symm, hlen, by rw [← hfr.tmp_len]; exact htl,
      by rw [← hfr.min_clr_len]; exact hmc, by rw [← hfr.extend_len]; exact hel, rfl,
      by rwa [ArrSet.congr_hdr hfr.cfg]⟩

private abbrev bbRoundSt (s0 : FullState) (h : FullHdr) (vs : ArrVals) : FullState :=
  { core := { s0.core with
      trail_end := h.trail_end.toNat, cur_level := h.cur_level.toNat,
      confl_lit0 := h.confl_lit0, confl_lit1 := h.confl_lit1,
      vals := vs.values, lvl := vs.level, rsns := vs.reason, trl := vs.trail,
      flags := vs.flags, mrk := vs.mark, wvec := vs.watch_vec, wstk := vs.watch_stk }
    scratch := { s0.scratch with
      ant_sz := h.ant_sz, res_sz := h.res_sz,
      work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 } }

private abbrev bbRoundS0Cur (s0 : FullState) (vs : ArrVals) : FullState :=
  { s0 with core := { s0.core with flags := vs.flags } }

private theorem bbRound_rel_dims {c : FullCfg} {F_cur : List (List Nat)} {s0 : FullState}
    {h : FullHdr} {vs : ArrVals} (hln : s0.LengthsOk c)
    (hent : BbRoundEntryRel (bbRoundCtx c F_cur s0) F_cur (toFullHdr c s0) h (toArrVals s0) vs) :
    h.cur_vars.toNat = s0.core.cur_vars ∧ h.max_vars.toNat = c.max_vars := by
  have hcur0 := hdr_cur_toNat_eqs c s0 hln; have hcap0 := hdr_cap_toNat_eqs c s0
  rcases hent.rel with ⟨_, _, _, _, _, _, hh_eq⟩
  exact ⟨hh_eq ▸ hcur0.1, hh_eq ▸ hcap0.1⟩

private theorem bbRound_arrVals_eq {s0 : FullState} {h : FullHdr} {vs : ArrVals} :
    (∀ a ∈ bbRoundArrs, (toArrVals (bbRoundSt s0 h vs)).get a = vs.get a) ∧
    (∀ a ∈ denseExtraTags bbRoundArrs,
      (toArrVals (bbRoundSt s0 h vs)).get a = (toArrVals s0).get a) := by
  refine ⟨fun a ha => ?_, fun a ha => ?_⟩
  · cases a <;> first | rfl | exact absurd ha (by decide)
  · cases a <;> first | rfl | exact absurd ha (by decide)

private theorem toFullHdr_bbRound_eq {c : FullCfg} {s0 : FullState} {h : FullHdr} {vs : ArrVals}
    {t l a c0 c1 r : BitVec 64}
    (hh_eq : h = ((((((toFullHdr c s0).set_trail_end t).set_cur_level l).set_ant_sz
      a).set_confl_lit0 c0).set_confl_lit1 c1).set_res_sz r) :
    toFullHdr c (bbRoundSt s0 h vs) = h := by
  subst hh_eq
  dsimp only [bbRoundSt, toFullHdr, FullHdr.set_trail_end, FullHdr.set_cur_level,
    FullHdr.set_ant_sz, FullHdr.set_confl_lit0, FullHdr.set_confl_lit1, FullHdr.set_res_sz]
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]

private theorem bbRound_trail_from_canon {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 st : FullState} {saved0 max_lvl : Nat}
    (hl0 : s0.core.cur_level = 0) (hlen : st.LengthsOk c)
    (hcore : st.core = { s0.core with
      trail_end := st.core.trail_end, cur_level := st.core.cur_level,
      confl_lit0 := st.core.confl_lit0, confl_lit1 := st.core.confl_lit1,
      vals := st.core.vals, lvl := st.core.lvl, rsns := st.core.rsns, trl := st.core.trl })
    (hscr : st.scratch = { s0.scratch with
      ant_sz := st.scratch.ant_sz, res_sz := st.scratch.res_sz,
      work_stk1 := st.scratch.work_stk1, work_stk2 := st.scratch.work_stk2 })
    (hsav : saved0 = s0.core.trail_end)
    (hbt : Spec.Backbone.BbTrailInv F_cur s0.core.cur_vars saved0 max_lvl
      s0.core.vals s0.core.lvl s0.core.rsns s0.core.trl
      st.core.trail_end st.core.cur_level st.core.vals st.core.lvl st.core.rsns st.core.trl) :
    Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl :=
  ⟨hlen, hl0, hcore, hscr, hsav, hbt.saved0_le, hbt.cur_le_max, hbt.trl_prefix,
    hbt.vals_prefix, hbt.vals_hi, hbt.lvl_prefix, hbt.trl_lits_lt, hbt.trl_vars_nodup,
    hbt.trl_vals_ok, hbt.vals_dom, hbt.vals_true_trl, hbt.vals_false_trl, hbt.lvl_le_max,
    hbt.l0_entails⟩

private theorem bbRound_trail_to_canon {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 st : FullState} {saved0 max_lvl : Nat}
    (hfw0 : FullWitnessInv c F0 F_cur s0.core)
    (hbt : Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl) :
    Spec.Backbone.BbTrailInv F_cur s0.core.cur_vars saved0 max_lvl
      s0.core.vals s0.core.lvl s0.core.rsns s0.core.trl
      st.core.trail_end st.core.cur_level st.core.vals st.core.lvl st.core.rsns st.core.trl :=
  { saved0_le := hbt.saved0_le, cur_le_max := hbt.cur_le_max,
    lvl0_zero := fun i hi => by
      have hlv := hfw0.lvl_le i (hbt.saved0_eq ▸ hi); rw [hbt.s0_l0] at hlv; omega
    vals0_nz := fun l hl hne => by
      rcases hfw0.vals_domain l hl with h0 | h1 | hff
      · exact absurd h0 hne
      · obtain ⟨i, hi, heq⟩ := (hfw0.vals_true_iff l hl).mp h1
        exact ⟨i, hbt.saved0_eq ▸ hi, .inl heq⟩
      · obtain ⟨i, hi, heq⟩ := (hfw0.vals_false_iff l hl).mp hff
        exact ⟨i, hbt.saved0_eq ▸ hi, .inr heq⟩
    trl_prefix := hbt.trl_prefix, vals_prefix := hbt.vals_prefix, vals_hi := hbt.vals_hi,
    lvl_prefix := hbt.lvl_prefix, trl_lits_lt := hbt.trl_lits_lt,
    trl_vars_nodup := hbt.trl_vars_nodup, trl_vals_ok := hbt.trl_vals_ok,
    vals_dom := hbt.vals_dom, vals_true_trl := hbt.vals_true_trl,
    vals_false_trl := hbt.vals_false_trl, lvl_le_max := hbt.lvl_le_max,
    l0_entails := hbt.l0_entails }

private theorem bbRound_probeSeg_from_canon {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 st : FullState} {saved0 max_lvl saved target_lvl : Nat}
    (hbt : Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl)
    (hseg : Spec.Backbone.BackboneProbeSeg F_cur s0.core.cur_vars st.core.trail_end
      st.core.lvl st.core.rsns st.core.trl saved target_lvl) :
    Proof.Backbone.BackboneProbeSeg F_cur st saved target_lvl := by
  have hcv : st.core.cur_vars = s0.core.cur_vars := by rw [hbt.same_core]
  refine ⟨hseg.1, hseg.2.1, fun i hi1 hi2 => ?_⟩
  obtain ⟨hlv, hrest⟩ := hseg.2.2 i hi1 hi2
  refine ⟨hlv, fun hlt => ?_⟩
  obtain ⟨hbf, hlt2, hent, m, hm1, hm2, hmeq⟩ := hrest hlt
  exact ⟨hbf, hcv ▸ hlt2, hent, m, hm1, hm2, hmeq⟩

private theorem bbRound_probeSeg_to_canon {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 st : FullState} {saved0 max_lvl saved target_lvl : Nat}
    (hbt : Proof.Backbone.BbTrailInv c F0 F_cur s0 st saved0 max_lvl)
    (hseg : Proof.Backbone.BackboneProbeSeg F_cur st saved target_lvl) :
    Spec.Backbone.BackboneProbeSeg F_cur s0.core.cur_vars st.core.trail_end
      st.core.lvl st.core.rsns st.core.trl saved target_lvl := by
  have hcv : st.core.cur_vars = s0.core.cur_vars := by rw [hbt.same_core]
  refine ⟨hseg.1, hseg.2.1, fun i hi1 hi2 => ?_⟩
  obtain ⟨hlv, hrest⟩ := hseg.2.2 i hi1 hi2
  refine ⟨hlv, fun hlt => ?_⟩
  obtain ⟨hbf, hlt2, hent, m, hm1, hm2, hmeq⟩ := hrest hlt
  exact ⟨hbf, hcv ▸ hlt2, hent, m, hm1, hm2, hmeq⟩

private theorem bbRound_unpack {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 : FullState} {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop}
    {m : Mem 64} (hsp0 : FullSparseInvW c F0 F_cur s0) (hl0 : s0.core.cur_level = 0)
    (hte_le : h.trail_end.toNat ≤ s0.core.cur_vars)
    (hte_ge : s0.core.trail_end ≤ h.trail_end.toNat) (hlen : ArrLensOk h bbRoundArrs vs)
    (hent : BbRoundEntryRel (bbRoundCtx c F_cur s0) F_cur (toFullHdr c s0) h (toArrVals s0) vs)
    (hm : (Eq (h.At hp) ⋆ ArrSet h bbRoundArrs vs ⋆ bbRoundFrame c s0 hp h ⋆ R) m) :
    let st := bbRoundSt s0 h vs
    let s0_cur := bbRoundS0Cur s0 vs
    hp = c.hdr ∧ toFullHdr c st = h ∧ st.LengthsOk c ∧
    FullSparseInvW c F0 F_cur s0_cur ∧ s0_cur.core.cur_level = 0 ∧
    st.core = { s0_cur.core with
      trail_end := st.core.trail_end, cur_level := st.core.cur_level,
      confl_lit0 := st.core.confl_lit0, confl_lit1 := st.core.confl_lit1,
      vals := st.core.vals, lvl := st.core.lvl, rsns := st.core.rsns, trl := st.core.trl } ∧
    st.scratch = { s0_cur.scratch with
      ant_sz := st.scratch.ant_sz, res_sz := st.scratch.res_sz,
      work_stk1 := st.scratch.work_stk1, work_stk2 := st.scratch.work_stk2 } ∧
    (FullMem c st ⋆ R) m := by
  intro st s0_cur
  rcases hent.rel with ⟨t, l, a, c0, c1, r, hh_eq⟩
  have hcap0 := hdr_cap_toNat_eqs c s0
  have hmv_h : h.max_vars.toNat = c.max_vars := by rw [hh_eq]; exact hcap0.1
  have hwc_h : h.wcap.toNat = c.wcap := by rw [hh_eq]; exact hcap0.2.2.1
  have hhdr_st : toFullHdr c st = h := toFullHdr_bbRound_eq hh_eq
  have hv_len : vs.values.length = 2 * c.max_vars := by
    have h1 := hlen .values (by decide); change vs.values.length = 2 * h.max_vars.toNat at h1
    rwa [hmv_h] at h1
  have hfl_len : vs.flags.length = c.max_vars := by
    have h1 := hlen .flags (by decide); change vs.flags.length = h.max_vars.toNat at h1
    rwa [hmv_h] at h1
  have hmrk_len : vs.mark.length = c.max_vars := by
    have h1 := hlen .mark (by decide); change vs.mark.length = h.max_vars.toNat at h1
    rwa [hmv_h] at h1
  have hlvl_len : vs.level.length = c.max_vars := by
    have h1 := hlen .level (by decide); change vs.level.length = h.max_vars.toNat at h1
    rwa [hmv_h] at h1
  have hrsn_len : vs.reason.length = c.max_vars := by
    have h1 := hlen .reason (by decide); change vs.reason.length = h.max_vars.toNat at h1
    rwa [hmv_h] at h1
  have htrl_len : vs.trail.length = c.max_vars := by
    have h1 := hlen .trail (by decide); change vs.trail.length = h.max_vars.toNat at h1
    rwa [hmv_h] at h1
  have hwv_len : vs.watch_vec.length = 4 * c.max_vars := by
    have h1 := hlen .watch_vec (by decide)
    change vs.watch_vec.length = 4 * h.max_vars.toNat at h1; rwa [hmv_h] at h1
  have hws_len : vs.watch_stk.length = c.wcap := by
    have h1 := hlen .watch_stk (by decide); change vs.watch_stk.length = h.wcap.toNat at h1
    rwa [hwc_h] at h1
  have hws1_len : vs.work_stk1.length = 2 * c.max_vars := by
    have h1 := hlen .work_stk1 (by decide)
    change vs.work_stk1.length = 2 * h.max_vars.toNat at h1; rwa [hmv_h] at h1
  have hws2_len : vs.work_stk2.length = 2 * c.max_vars := by
    have h1 := hlen .work_stk2 (by decide)
    change vs.work_stk2.length = 2 * h.max_vars.toNat at h1; rwa [hmv_h] at h1
  have hcl0 := hsp0.1.core_ok; have hscl0 := hsp0.1.scratch_ok
  have hlen_st : st.LengthsOk c :=
    ⟨{ hcl0 with
       vals_len := hv_len, flags_len := hfl_len, mrk_len := hmrk_len,
       lvl_len := hlvl_len, rsns_len := hrsn_len, trl_len := htrl_len,
       wvec_len := hwv_len, wstk_len_arr := hws_len, trail_end_le := hte_le,
       propagated_le := Nat.le_trans hcl0.propagated_le hte_ge },
     { hscl0 with work_stk1_len := hws1_len, work_stk2_len := hws2_len }⟩
  have hmrk_eq : vs.mark = s0.core.mrk :=
    mrk_eq_of_zero hmrk_len hcl0.mrk_len
      (fun v hv => hent.mrk_zero v (hmv_h ▸ hv)) hsp0.2.2.1.1
  have hwvec_eq : vs.watch_vec = s0.core.wvec := hent.wvec_eq
  have hwstk_eq : vs.watch_stk = s0.core.wstk := hent.wstk_eq
  have hsp_cur : FullSparseInvW c F0 F_cur s0_cur := bb_sparseW_with_flags hsp0 hfl_len
  have hcore_eq : st.core = { s0_cur.core with
      trail_end := st.core.trail_end, cur_level := st.core.cur_level,
      confl_lit0 := st.core.confl_lit0, confl_lit1 := st.core.confl_lit1,
      vals := st.core.vals, lvl := st.core.lvl, rsns := st.core.rsns, trl := st.core.trl } := by
    dsimp only [st, s0_cur]; rw [hmrk_eq, hwvec_eq, hwstk_eq]
  rw [sep_iff] at hm; rcases hm with ⟨m123, m6, hsp1, hd1, hm123, hR⟩
  rw [sep_iff] at hm123; rcases hm123 with ⟨m12, m5, hsp2, hd2, hm12, hm5⟩
  rcases hm5 with ⟨s_ex, hp_eq, hcs, _, _, _, _, hs_ex, hm_ex⟩
  subst hp_eq; subst s_ex
  have hcarve := bbRound_arrVals_eq (s0 := s0) (h := h) (vs := vs)
  have ha1 : ArrSet h bbRoundArrs (toArrVals st) = ArrSet h bbRoundArrs vs :=
    ArrSet.congr_vals hcarve.1
  have ha2 : ArrSet h (denseExtraTags bbRoundArrs) (toArrVals st) =
      ArrSet h (denseExtraTags bbRoundArrs) (toArrVals s0) :=
    ArrSet.congr_vals hcarve.2
  have hm12' : (Eq (h.At c.hdr) ⋆ ArrSet h bbRoundArrs (toArrVals st)) m12 :=
    sep_mono_r (fun _ h2 => by rw [ha1]; exact h2) hm12
  have hm5' : (ArrSet h (denseExtraTags bbRoundArrs) (toArrVals st) ⋆ c.pad) m5 :=
    sep_mono (fun _ h5a => by rw [ha2]; exact h5a) hm_ex
  have hm_st : (FullMem c st ⋆ R) m := by
    rw [fullMem_carve_arrSet c st bbRoundArrs bbRoundArrs_nodup, hhdr_st]
    have hm_mid : ((Eq (h.At c.hdr) ⋆ ArrSet h bbRoundArrs (toArrVals st)) ⋆
        (ArrSet h (denseExtraTags bbRoundArrs) (toArrVals st) ⋆ c.pad) ⋆ R) m := by
      rw [sep_iff]; refine ⟨m123, m6, hsp1, hd1, ?_, hR⟩
      rw [sep_iff]; exact ⟨m12, m5, hsp2, hd2, hm12', hm5'⟩
    simpa only [denseExtraTags, sep_assoc] using hm_mid
  exact ⟨rfl, hhdr_st, hlen_st, hsp_cur, hl0, hcore_eq, rfl, hm_st⟩

private theorem bbRound_close_mem {c : FullCfg} {s0 st' : FullState} {hp : BitVec 64}
    {h h' : FullHdr} {vs' : ArrVals} {R : Mem 64 → Prop} {m' : Mem 64}
    (hp_eq : hp = c.hdr) (hs0_len : s0.LengthsOk c) (hext0 : s0.scratch.extend_len ≤ c.extend_cap)
    (hhdr : ∃ (t l a c0 c1 r : BitVec 64), h = ((((((toFullHdr c s0).set_trail_end
      t).set_cur_level l).set_ant_sz a).set_confl_lit0 c0).set_confl_lit1 c1).set_res_sz r)
    (hhdr' : toFullHdr c st' = h') (hcfg : (toFullHdr c s0).CfgEq h')
    (htl : h'.tmp_len = h.tmp_len) (hmc : h'.min_clr_len = h.min_clr_len)
    (hel : h'.extend_len = h.extend_len)
    (hin : ∀ a ∈ bbRoundArrs, (toArrVals st').get a = vs'.get a)
    (hrest : ∀ a ∈ denseExtraTags bbRoundArrs, (toArrVals st').get a = (toArrVals s0).get a)
    (hm' : (FullMem c st' ⋆ R) m') :
    (Eq (h'.At hp) ⋆ ArrSet h' bbRoundArrs vs' ⋆ bbRoundFrame c s0 hp h' ⋆ R) m' := by
  subst hp_eq
  rcases hhdr with ⟨t, l, a, c0, c1, r, hh_eq⟩
  have hcur0 := hdr_cur_toNat_eqs c s0 hs0_len
  have htl' : h'.tmp_len.toNat ≤ c.max_vars := by
    rw [htl, hh_eq]
    dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level, FullHdr.set_ant_sz,
      FullHdr.set_confl_lit0, FullHdr.set_confl_lit1, FullHdr.set_res_sz]
    rw [hcur0.2.2.2.2.2.1]; exact hs0_len.core_ok.tmp_len_le
  have hmc' : h'.min_clr_len.toNat ≤ c.max_vars := by
    rw [hmc, hh_eq]
    dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level, FullHdr.set_ant_sz,
      FullHdr.set_confl_lit0, FullHdr.set_confl_lit1, FullHdr.set_res_sz]
    rw [hcur0.2.2.2.2.2.2]; exact hs0_len.core_ok.min_clr_len_le
  have hel' : h'.extend_len.toNat ≤ c.extend_cap := by
    rw [hel, hh_eq]
    dsimp only [FullHdr.set_trail_end, FullHdr.set_cur_level, FullHdr.set_ant_sz,
      FullHdr.set_confl_lit0, FullHdr.set_confl_lit1, FullHdr.set_res_sz]
    rw [hdr_extend_len_toNat hext0]; exact hext0
  rw [fullMem_carve_arrSet c st' bbRoundArrs bbRoundArrs_nodup, hhdr'] at hm'
  have ha1 : ArrSet h' bbRoundArrs (toArrVals st') = ArrSet h' bbRoundArrs vs' :=
    ArrSet.congr_vals hin
  have ha2 : ArrSet h' (denseExtraTags bbRoundArrs) (toArrVals st') =
      ArrSet h' (denseExtraTags bbRoundArrs) (toArrVals s0) :=
    ArrSet.congr_vals hrest
  have hm1 : ((Eq (h'.At c.hdr) ⋆ ArrSet h' bbRoundArrs vs') ⋆
      (ArrSet h' (denseExtraTags bbRoundArrs) (toArrVals s0) ⋆ c.pad) ⋆ R) m' := by
    rw [ha1] at hm'
    have hm2 : ((Eq (h'.At c.hdr) ⋆ ArrSet h' bbRoundArrs vs') ⋆
        (ArrSet h' (denseExtraTags bbRoundArrs) (toArrVals st') ⋆ c.pad) ⋆ R) m' := by
      simpa only [denseExtraTags, sep_assoc] using hm'
    rwa [ha2] at hm2
  exact sep_mono_mid (fun _ h2 => ⟨s0, rfl, hcfg, hs0_len, htl', hmc', hel', rfl, h2⟩) hm1

private theorem adapt_bbRound_Prop {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hsp0 : FullSparseInvW c F0 F_cur s0) (hl0 : s0.core.cur_level = 0)
    (hProp : Γ.Has "kissat_backbone_propagate" fullBackbonePropM6Spec) :
    Γ.Has "kissat_backbone_propagate"
      (bbPropRoundSpecWith (bbRoundFrame c s0) (bbRoundCtx c F_cur s0)) := by
  intro ⟨hp, prop_start, stop_early, ⟨⟩⟩ m Q X
    ⟨F_cur', h0, h, vs0, vs, saved0, max_lvl, vals0, lvl0, rsns0, trl0, R,
      hpre, hlen, hent, hsav_eq, hv0_eq, hl0_eq, hr0_eq, ht0_eq, hm, hQ⟩
  rcases hent.ctx with ⟨hFc, hh0, hvs0⟩
  subst F_cur' h0 vs0 hsav_eq hv0_eq hl0_eq hr0_eq ht0_eq
  have hcur0 := hdr_cur_toNat_eqs c s0 hsp0.1
  obtain ⟨hcv_h, hmv_h⟩ := bbRound_rel_dims hsp0.1 hent
  have hte_le : h.trail_end.toNat ≤ s0.core.cur_vars :=
    hcv_h ▸ Proofs.Backbone.BbTrailInv.te_le_cur_vars hpre.trail_inv
  have hte_ge : s0.core.trail_end ≤ h.trail_end.toNat := by
    have h1 := hpre.saved0_le; have h2 := hpre.prop_le; rw [hcur0.2.2.2.1] at h1; omega
  obtain ⟨hp_eq, hhdr_st, hlen_st, hsp_cur, hl0_cur, hcore_eq, hscr_eq, hm_st⟩ :=
    bbRound_unpack hsp0 hl0 hte_le hte_ge hlen hent hm
  let st := bbRoundSt s0 h vs; let s0_cur := bbRoundS0Cur s0 vs
  have hbt_leg := bbRound_trail_from_canon (F0 := F0) hl0_cur hlen_st hcore_eq hscr_eq rfl
    (by dsimp only [st, bbRoundSt]
        simpa only [toArrVals, hcv_h, hcur0.2.2.2.1] using hpre.trail_inv)
  have hps_le : prop_start.toNat ≤ st.core.trail_end := hpre.prop_le
  have hsav_le : s0.core.trail_end ≤ prop_start.toNat := by
    rw [← hcur0.2.2.2.1]; exact hpre.saved0_le
  have hlvl_mode : (st.core.cur_level = 0 ∧ ∀ i, prop_start.toNat ≤ i → i < st.core.trail_end →
      (st.core.lvl[(st.core.trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0) ∨
      (0 < st.core.cur_level ∧ st.core.cur_level ≤ c.max_vars) := by
    rcases hpre.lvl_mode with h0m | hposm
    · exact .inl h0m
    · exact .inr ⟨hposm.1, hmv_h ▸ hposm.2⟩
  refine hProp (hp, prop_start, stop_early, ()) m Q X
    ⟨c, F0, F_cur, s0_cur, st, s0.core.trail_end, max_lvl, R, hp_eq, hsp_cur, hbt_leg,
      hsav_le, hps_le, hlvl_mode, hm_st, fun ok vals' lvl' rsns' trl' te' c0' c1' asz' m'
        hbt' hte_mono' htrl_p' hlvl_p' hseg_p' hconfl' hm' => ?_⟩
  let st' : FullState :=
    { core := { st.core with
        trail_end := te', confl_lit0 := c0', confl_lit1 := c1',
        vals := vals', lvl := lvl', rsns := rsns', trl := trl' }
      scratch := { st.scratch with ant_sz := asz' } }
  let te_bv := BitVec.ofNat 64 te'
  let h' := (((h.set_trail_end te_bv).set_confl_lit0 c0').set_confl_lit1 c1').set_ant_sz asz'
  let vs' : ArrVals := { vs with values := vals', level := lvl', reason := rsns', trail := trl' }
  have hte_lt64 : te' < 2 ^ 64 := by
    have h1 : te' ≤ st'.core.cur_vars := hbt'.len_ok.core_ok.trail_end_le
    have h2 : st'.core.cur_vars ≤ c.max_vars := hbt'.len_ok.core_ok.cur_vars_le
    have hmx := c.hmaxv; unfold dimacsBound at hmx; omega
  have hte_bv_nat : te_bv.toNat = te' := by
    dsimp only [te_bv]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hte_lt64]
  have hhdr' : toFullHdr c st' = h' := by
    dsimp only [st', h']; rw [← hhdr_st]
    rcases hent.rel with ⟨t, l, a, c0, c1, r, _⟩
    dsimp only [st, bbRoundSt, toFullHdr, FullHdr.set_trail_end, FullHdr.set_ant_sz,
      FullHdr.set_confl_lit0, FullHdr.set_confl_lit1]
  have hcfg' : (toFullHdr c s0).CfgEq h' := by
    rcases hent.rel with ⟨t, l, a, c0, c1, r, hh_eq⟩; dsimp only [h']; rw [hh_eq]; rfl
  have hpost : BbPropPost F_cur h h' vs vs' prop_start.toNat (toFullHdr c s0).trail_end.toNat
      max_lvl (toArrVals s0).values (toArrVals s0).level (toArrVals s0).reason
      (toArrVals s0).trail ok := by
    have hte_h' : h'.trail_end.toNat = te' := by
      dsimp only [h', FullHdr.set_trail_end, FullHdr.set_confl_lit0, FullHdr.set_confl_lit1,
        FullHdr.set_ant_sz]; exact hte_bv_nat
    have hm_cl' := hbt'.len_ok.core_ok
    have hmv_h' : h'.max_vars = h.max_vars := rfl
    have hcv_h' : h'.cur_vars = h.cur_vars := rfl
    have hwc_h' : h'.wcap = h.wcap := rfl
    have hwl_h' : h'.wlen = h.wlen := rfl
    have hhdr_ok' : BbPropHdrOk h' vs' :=
      { max_vars_lt := hmv_h' ▸ hpre.hdr_ok.max_vars_lt
        wcap_lt := hwc_h' ▸ hpre.hdr_ok.wcap_lt
        cur_vars_le := hcv_h' ▸ hmv_h' ▸ hpre.hdr_ok.cur_vars_le
        trail_end_le := by
          rw [hte_h', hmv_h', hmv_h]; exact Nat.le_trans hm_cl'.trail_end_le hm_cl'.cur_vars_le
        wlen_le := hwl_h' ▸ hwc_h' ▸ hpre.hdr_ok.wlen_le
        arrs_ok := fun a ha => by
          cases a with
          | values =>
            change vals'.length = 2 * h'.max_vars.toNat; rw [hmv_h', hmv_h, hm_cl'.vals_len]
          | flags => change vs.flags.length = h'.max_vars.toNat; exact hlen .flags (by decide)
          | level => change lvl'.length = h'.max_vars.toNat; rw [hmv_h', hmv_h, hm_cl'.lvl_len]
          | reason => change rsns'.length = h'.max_vars.toNat; rw [hmv_h', hmv_h, hm_cl'.rsns_len]
          | trail => change trl'.length = h'.max_vars.toNat; rw [hmv_h', hmv_h, hm_cl'.trl_len]
          | trail_pos | watch_vec | arena | watch_stk => exact hpre.hdr_ok.arrs_ok _ ha
          | _ => exact absurd ha (by decide) }
    refine
      { hdr_eq := ⟨te_bv, c0', c1', asz', rfl⟩
        arrs_eq := ⟨vals', lvl', rsns', trl', rfl⟩
        hdr_ok := hhdr_ok'
        trail_inv := by
          have htr := bbRound_trail_to_canon hsp_cur.2.1 hbt'; dsimp only [st'] at htr
          rwa [hcv_h, hcur0.2.2.2.1, hte_h']
        te_mono := hte_h' ▸ hte_mono'
        trl_prefix := htrl_p'
        lvl_rsn_prefix := hlvl_p'
        probe_seg_pres := fun sav hs1 hs2 hcl hseg => by
          have hs1' : s0.core.trail_end ≤ sav := by rw [← hcur0.2.2.2.1]; exact hs1
          have hseg_leg := bbRound_probeSeg_from_canon hbt_leg (hcv_h ▸ hseg)
          have hres := hseg_p' sav hs1' hs2 hcl hseg_leg
          have hres_c := bbRound_probeSeg_to_canon hbt' hres
          dsimp only [st'] at hres_c; rwa [hcv_h, hte_h']
        on_confl := fun hok => by
          obtain ⟨hc0, hc1, hv0, hv1, hent_c, idx0, hi1, hi2, heq⟩ := hconfl' hok
          refine ⟨by rwa [hcv_h], by rwa [hcv_h], hv0, hv1, hent_c, idx0, hi1,
            by rwa [hte_h'], heq⟩ }
  refine hQ ok h' vs' m' hpost ?_
  refine bbRound_close_mem hp_eq hsp0.1 hsp0.2.2.2.2.1.2 hent.rel hhdr' hcfg' rfl rfl rfl ?_ ?_ hm'
  · intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  · intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)

private theorem adapt_bbRound_Analyze {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hsp0 : FullSparseInvW c F0 F_cur s0) (hl0 : s0.core.cur_level = 0)
    (hAnalyze : Γ.Has "kissat_backbone_analyze" fullBackboneAnalyzeM6Spec) :
    Γ.Has "kissat_backbone_analyze"
      (bbAnalyzeRoundSpecWith (bbRoundFrame c s0) (bbRoundCtx c F_cur s0)
        (fun h0 h_a => h_a.res_sz = h0.trail_end)) := by
  intro ⟨hp, c0, c1, saved, ⟨⟩⟩ m Q X
    ⟨F_cur', h0, h, vs0, vs, max_lvl, R, hpre, hlen, hent, habnd, hbt, hm, hQ⟩
  rcases hent.ctx with ⟨hFc, hh0, hvs0⟩; subst F_cur' h0 vs0
  have hcur0 := hdr_cur_toNat_eqs c s0 hsp0.1
  obtain ⟨hcv_h, hmv_h⟩ := bbRound_rel_dims hsp0.1 hent
  have hte_le : h.trail_end.toNat ≤ s0.core.cur_vars :=
    hcur0.1 ▸ Proofs.Backbone.BbTrailInv.te_le_cur_vars hbt
  have hte_ge : s0.core.trail_end ≤ h.trail_end.toNat := by
    have h1 := hbt.saved0_le; rw [hcur0.2.2.2.1] at h1; exact h1
  obtain ⟨hp_eq, hhdr_st, hlen_st, hsp_cur, hl0_cur, hcore_eq, hscr_eq, hm_st⟩ :=
    bbRound_unpack hsp0 hl0 hte_le hte_ge hlen hent hm
  let st := bbRoundSt s0 h vs; let s0_cur := bbRoundS0Cur s0 vs
  have hbt_leg := bbRound_trail_from_canon (F0 := F0) hl0_cur hlen_st hcore_eq hscr_eq rfl
    (by dsimp only [st, bbRoundSt]; simpa only [toArrVals, hcur0.1, hcur0.2.2.2.1] using hbt)
  have hc0_ff : st.core.vals[c0.toNat]?.getD 0#8 = 255#8 := by
    obtain ⟨idx0, _, hi2, heq⟩ := hpre.idx0_ex
    have hv := (hbt_leg.trl_vals_ok idx0 hi2).2
    have hxor : (st.core.trl[idx0]?.getD 0#32).toNat ^^^ 1 = c0.toNat := by
      change (vs.trail[idx0]?.getD 0#32).toNat ^^^ 1 = c0.toNat
      rw [heq]; exact nat_xor1_xor1 _
    rwa [hxor] at hv
  have hc1_ff : st.core.vals[c1.toNat]?.getD 0#8 = 255#8 := by
    obtain ⟨idx1, hi1, heq⟩ := hpre.idx1_ex
    have hv := (hbt_leg.trl_vals_ok idx1 hi1).2
    have hxor : (st.core.trl[idx1]?.getD 0#32).toNat ^^^ 1 = c1.toNat := by
      change (vs.trail[idx1]?.getD 0#32).toNat ^^^ 1 = c1.toNat
      rw [heq]; exact nat_xor1_xor1 _
    rwa [hxor] at hv
  have hres_eq : st.scratch.res_sz = BitVec.ofNat 64 s0.core.trail_end := habnd
  have hsav_le : s0.core.trail_end ≤ saved.toNat := by
    have h1 := hpre.saved0_le
    change h.res_sz.toNat ≤ saved.toNat at h1
    have hr1 : h.res_sz = BitVec.ofNat 64 s0.core.trail_end := hres_eq
    rw [hr1] at h1
    have hs0_lt : s0.core.trail_end < 2 ^ 64 := by
      have := hsp0.1.core_ok.trail_end_le; have := hsp0.1.core_ok.cur_vars_le
      have hmx := c.hmaxv; unfold dimacsBound at hmx; omega
    rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hs0_lt] at h1
  have hseg_leg := bbRound_probeSeg_from_canon hbt_leg (hcv_h ▸ hpre.probe_seg)
  refine hAnalyze (hp, c0, c1, saved, ()) m Q X
    ⟨c, F0, F_cur, s0_cur, st, s0.core.trail_end, max_lvl, R, hp_eq, hsp_cur, hbt_leg,
      hpre.cur_level_pos, hres_eq, hsav_le, hpre.rsn_sav, hseg_leg, hcv_h ▸ hpre.c0_lt,
      hcv_h ▸ hpre.c1_lt, hc0_ff, hc1_ff, hpre.ent_c, hpre.idx0_ex, hm_st,
      fun uip mrk' m' hml hmz huip hm' => ?_⟩
  let st' : FullState := { core := { st.core with mrk := mrk' }, scratch := st.scratch }
  let vs' : ArrVals := { vs with mark := mrk' }
  have hhdr' : toFullHdr c st' = h := by dsimp only [st']; rw [← hhdr_st]; rfl
  have hcfg' : (toFullHdr c s0).CfgEq h := by
    rcases hent.rel with ⟨t, l, a, c0_, c1_, r_, hh_eq⟩; rw [hh_eq]; rfl
  have hpost : BbAnalyzePost F_cur h uip mrk' :=
    ⟨hmv_h ▸ hml, fun v hv => hmz v (hmv_h ▸ hv), fun hne => by
      obtain ⟨h1, h2⟩ := huip hne; exact ⟨hcv_h ▸ h1, h2⟩⟩
  refine hQ uip mrk' m' hpost ?_
  refine bbRound_close_mem hp_eq hsp0.1 hsp0.2.2.2.2.1.2 hent.rel hhdr' hcfg' rfl rfl rfl ?_ ?_ hm'
  · intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  · intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)

private theorem adapt_bbRound_Unwind {Γ : Env} {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s0 : FullState}
    (hsp0 : FullSparseInvW c F0 F_cur s0) (hl0 : s0.core.cur_level = 0)
    (hUnwind : Γ.Has "kissat_backbone_backtrack" fullBackboneUnwindM6Spec) :
    Γ.Has "kissat_backbone_backtrack"
      (bbUnwindRoundSpecWith (bbRoundFrame c s0) (bbRoundCtx c F_cur s0)
        (fun h tl => tl.toNat ≤ h.max_vars.toNat)) := by
  intro ⟨hp, saved, target_lvl, ⟨⟩⟩ m Q X
    ⟨F_cur', h0, h, vs0, vs, max_lvl, R, hpre, hlen, hent, hbt, hs0_le, htl_le, hubnd, hlow,
      hm, hQ⟩
  rcases hent.ctx with ⟨hFc, hh0, hvs0⟩; subst F_cur' h0 vs0
  have hcur0 := hdr_cur_toNat_eqs c s0 hsp0.1
  obtain ⟨hcv_h, hmv_h⟩ := bbRound_rel_dims hsp0.1 hent
  have hte_le : h.trail_end.toNat ≤ s0.core.cur_vars :=
    hcur0.1 ▸ Proofs.Backbone.BbTrailInv.te_le_cur_vars hbt
  have hte_ge : s0.core.trail_end ≤ h.trail_end.toNat := by
    have h1 : (toFullHdr c s0).trail_end.toNat ≤ saved.toNat := hs0_le
    rw [hcur0.2.2.2.1] at h1; exact Nat.le_trans h1 hpre.saved_le
  obtain ⟨hp_eq, hhdr_st, hlen_st, hsp_cur, hl0_cur, hcore_eq, hscr_eq, hm_st⟩ :=
    bbRound_unpack hsp0 hl0 hte_le hte_ge hlen hent hm
  let st := bbRoundSt s0 h vs; let s0_cur := bbRoundS0Cur s0 vs
  have hbt_leg := bbRound_trail_from_canon (F0 := F0) hl0_cur hlen_st hcore_eq hscr_eq rfl
    (by dsimp only [st, bbRoundSt]; simpa only [toArrVals, hcur0.1, hcur0.2.2.2.1] using hbt)
  have htl_c : target_lvl.toNat ≤ c.max_vars := hmv_h ▸ hubnd
  refine hUnwind (hp, saved, target_lvl, ()) m Q X
    ⟨c, F0, F_cur, s0_cur, st, s0.core.trail_end, max_lvl, R, hp_eq, hsp_cur, hbt_leg,
      hcur0.2.2.2.1 ▸ hs0_le, hpre.saved_le, htl_c, hlow, hm_st, fun vals' m' hbt' hm' => ?_⟩
  let st' : FullState :=
    { core := { st.core with
        trail_end := saved.toNat, cur_level := target_lvl.toNat, vals := vals' }
      scratch := st.scratch }
  let h' := (h.set_trail_end saved).set_cur_level target_lvl
  let vs' : ArrVals := { vs with values := vals' }
  have hhdr' : toFullHdr c st' = h' := by
    dsimp only [st', h']; rw [← hhdr_st]
    rcases hent.rel with ⟨t, l, a, c0, c1, r, _⟩
    dsimp only [st, bbRoundSt, toFullHdr, FullHdr.set_trail_end, FullHdr.set_cur_level]
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hcfg' : (toFullHdr c s0).CfgEq h' := by
    rcases hent.rel with ⟨t, l, a, c0, c1, r, hh_eq⟩; dsimp only [h']; rw [hh_eq]; rfl
  have hsav_te : saved.toNat ≤ h.trail_end.toNat := hpre.saved_le
  have hvals_eq : BbUnwindValsEq saved.toNat h.trail_end.toNat vs.trail vs.values vals' := by
    refine ⟨hbt'.len_ok.core_ok.vals_len.trans hlen_st.core_ok.vals_len.symm,
      fun i hi1 hi2 => ?_, fun l hl => ?_⟩
    · have hul_lt : (vs.trail[i]?.getD 0#32).toNat < 2 * s0.core.cur_vars :=
        hbt_leg.trl_lits_lt i hi2
      have hul1_lt : ((vs.trail[i]?.getD 0#32).toNat ^^^ 1) < 2 * s0.core.cur_vars :=
        Spec.litNeg_lt_two_mul hul_lt
      constructor
      · rcases hbt'.vals_dom _ hul_lt with hz | h1 | hff
        · exact hz
        · exfalso; obtain ⟨j, hj, heq⟩ := hbt'.vals_true_trl _ hul_lt h1
          have hj_sav : j < saved.toNat := hj
          have hj2 : j < st.core.trail_end := Nat.lt_of_lt_of_le hj_sav hsav_te
          have hji := hbt_leg.trl_vars_nodup j i hj2 hi2 (congrArg (· / 2) heq); omega
        · exfalso; obtain ⟨j, hj, heq⟩ := hbt'.vals_false_trl _ hul_lt hff
          have hj_sav : j < saved.toNat := hj
          have hj2 : j < st.core.trail_end := Nat.lt_of_lt_of_le hj_sav hsav_te
          have hdiv := (litVar_eq_iff _ _).mpr (.inr heq)
          have hji := hbt_leg.trl_vars_nodup j i hj2 hi2 hdiv; omega
      · rcases hbt'.vals_dom _ hul1_lt with hz | h1 | hff
        · exact hz
        · exfalso; obtain ⟨j, hj, heq⟩ := hbt'.vals_true_trl _ hul1_lt h1
          have hj_sav : j < saved.toNat := hj
          have hj2 : j < st.core.trail_end := Nat.lt_of_lt_of_le hj_sav hsav_te
          have hdiv := (litVar_eq_iff _ _).mpr (.inr heq)
          have hji := hbt_leg.trl_vars_nodup j i hj2 hi2 hdiv; omega
        · exfalso; obtain ⟨j, hj, heq⟩ := hbt'.vals_false_trl _ hul1_lt hff
          have hj_sav : j < saved.toNat := hj
          have hj2 : j < st.core.trail_end := Nat.lt_of_lt_of_le hj_sav hsav_te
          have heq' : (st'.core.trl[j]?.getD 0#32).toNat =
              ((vs.trail[i]?.getD 0#32).toNat ^^^ 1) ^^^ 1 := heq
          have hdiv : (st.core.trl[j]?.getD 0#32).toNat / 2 =
              (st.core.trl[i]?.getD 0#32).toNat / 2 :=
            (litVar_eq_iff _ _).mpr (.inl (heq'.trans (litNeg_litNeg _)))
          have hji := hbt_leg.trl_vars_nodup j i hj2 hi2 hdiv; omega
    · by_cases hge : 2 * s0.core.cur_vars ≤ l
      · exact (hbt'.vals_hi l hge).trans (hbt_leg.vals_hi l hge).symm
      · have hl_lt : l < 2 * s0.core.cur_vars := by omega
        have hlt1 : l < vals'.length := by
          rw [hbt'.len_ok.core_ok.vals_len]; have := hsp0.1.core_ok.cur_vars_le; omega
        have hlt2 : l < vs.values.length := by
          rw [hlen_st.core_ok.vals_len]; have := hsp0.1.core_ok.cur_vars_le; omega
        have hgd : vals'[l]?.getD 0#8 = vs.values[l]?.getD 0#8 := by
          rcases hbt_leg.vals_dom l hl_lt with hz | h1 | hff
          · rw [hz]; rcases hbt'.vals_dom l hl_lt with hz' | h1' | hff'
            · exact hz'
            · exfalso; obtain ⟨j, hj, heq⟩ := hbt'.vals_true_trl l hl_lt h1'
              have hv := (hbt_leg.trl_vals_ok j (Nat.lt_of_lt_of_le hj hsav_te)).1
              rw [show st.core.trl[j]? = st'.core.trl[j]? from rfl, heq, hz] at hv; cases hv
            · exfalso; obtain ⟨j, hj, heq⟩ := hbt'.vals_false_trl l hl_lt hff'
              have hv := (hbt_leg.trl_vals_ok j (Nat.lt_of_lt_of_le hj hsav_te)).2
              rw [show st.core.trl[j]? = st'.core.trl[j]? from rfl, heq,
                nat_xor1_xor1, hz] at hv; cases hv
          · rw [h1]; obtain ⟨j, hj, heq⟩ := hbt_leg.vals_true_trl l hl_lt h1
            have hj_sav : j < saved.toNat :=
              Nat.lt_of_not_ge fun hnot => absurd heq.symm (hl j hnot hj).1
            exact (hbt'.trl_vals_ok j hj_sav).1 |> fun hv => by
              rwa [show st'.core.trl[j]? = st.core.trl[j]? from rfl, heq] at hv
          · rw [hff]; obtain ⟨j, hj, heq⟩ := hbt_leg.vals_false_trl l hl_lt hff
            have hj_sav : j < saved.toNat :=
              Nat.lt_of_not_ge fun hnot => (hl j hnot hj).2 (by
                change (vs.trail[j]?.getD 0#32).toNat = l ^^^ 1 at heq
                rw [heq]; exact (litNeg_litNeg l).symm)
            exact (hbt'.trl_vals_ok j hj_sav).2 |> fun hv => by
              rwa [show st'.core.trl[j]? = st.core.trl[j]? from rfl, heq, nat_xor1_xor1] at hv
        rw [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2]
        simp only [List.getElem?_eq_getElem hlt1, List.getElem?_eq_getElem hlt2,
          Option.getD_some] at hgd
        exact congrArg some hgd
  refine hQ vals' m' hvals_eq ?_
  refine bbRound_close_mem hp_eq hsp0.1 hsp0.2.2.2.2.1.2 hent.rel hhdr' hcfg' rfl rfl rfl ?_ ?_ hm'
  · intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)
  · intro a ha; cases a <;> first | rfl | exact absurd ha (by decide)

private theorem round_legacy_shim (Γ : Env)
    (hBt : Γ.Has "kissat_backbone_backtrack" fullBackboneUnwindM6Spec)
    (hProp : Γ.Has "kissat_backbone_propagate" fullBackbonePropM6Spec)
    (hAnalyze : Γ.Has "kissat_backbone_analyze" fullBackboneAnalyzeM6Spec) :
    ∀ a m Q X, fullBackboneRoundM6Spec a m Q X →
      Func.wp Γ kissat_backbone_round_body a m Q X := by
  intro ⟨hp, cand_n, stop_early, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s0, R, hh0, hsp0, hl0, hcn_le, hcn_lt, hm, hQ⟩
  subst hh0
  have hcur0 := hdr_cur_toNat_eqs c s0 hsp0.1; have hcap0 := hdr_cap_toNat_eqs c s0
  have hcw0 := coreWitnessInv_of_legacy hsp0.1 hsp0.2.1
  have hcl0_bv : (toFullHdr c s0).cur_level = 0#64 := by dsimp only [toFullHdr]; simp [hl0]
  have hw_ok0 : BbWatchesOk F_cur (toFullHdr c s0).cur_vars.toNat (toFullHdr c s0).wlen.toNat
      (toArrVals s0).watch_vec (toArrVals s0).watch_stk := by
    have hmw := hcw0.watches
    have hdm0_bv : (toFullHdr c s0).dense_mode = 0#64 := by
      dsimp only [toFullHdr]; exact hsp0.2.2.2.2.2
    rw [Dense.ModeWatchesInv, hdm0_bv] at hmw
    simp only [↓reduceIte] at hmw
    refine ⟨hmw.layout.bounds, ?_, fun l hl => bbWatchSlice_of_dense (hmw.slices l hl)⟩
    rw [hcur0.2.2.1]
    change s0.core.wlen ≤ s0.core.wstk.length
    rw [hsp0.1.core_ok.wstk_len_arr]; exact hsp0.1.core_ok.wlen_le
  have hpre : BbRoundPre F_cur (toFullHdr c s0) (toArrVals s0) cand_n.toNat :=
    { hdr_ok :=
        { max_vars_lt := by rw [hcap0.1]; exact c.hmaxv
          wcap_lt := by rw [hcap0.2.2.1]; exact c.hwcap
          cur_vars_le := by rw [hcur0.1, hcap0.1]; exact hsp0.1.core_ok.cur_vars_le
          trail_end_le := by rw [hcur0.2.2.2.1, hcur0.1]; exact hsp0.1.core_ok.trail_end_le
          wlen_le := by rw [hcur0.2.2.1, hcap0.2.2.1]; exact hsp0.1.core_ok.wlen_le
          arrs_ok := fun a ha => arrLensOk_of_legacy hsp0.1 (by decide) a ha }
      cur_level_zero := hcl0_bv
      trail_ok := Proofs.Backbone.CoreWitnessInv.to_bbRoundTrailOk hcw0 hcl0_bv
      watches_ok := hw_ok0
      mrk_zero := fun v hv => hsp0.2.2.1.1 v (hcap0.1 ▸ hv)
      cand_le := hcur0.1 ▸ hcn_le
      cands_lt := fun i hi => hcur0.1 ▸ hcn_lt i hi }
  have hm_open := open_dense bbRoundArrs_nodup (P_ex := bbRoundExPred s0) hsp0.1
    hsp0.2.2.2.2.1.2 rfl hm
  refine kissat_backbone_round_wp_framed Γ (bbRoundFrame c s0) (RCtx := bbRoundCtx c F_cur s0)
    (fun hfr => bbRoundFrame_congr c s0 hfr)
    (adapt_bbRound_Prop hsp0 hl0 hProp) (adapt_bbRound_Analyze hsp0 hl0 hAnalyze)
    (adapt_bbRound_Unwind hsp0 hl0 hBt) (fun heq => heq) (fun hle => hle)
    (c.hdr, cand_n, stop_early, ()) m Q X
    ⟨F_cur, toFullHdr c s0, toArrVals s0, R, hpre, ⟨rfl, rfl, rfl⟩, hm_open,
      fun keep' h' vs' m' hpost hm' => ?_⟩
  rcases hpost.hdr_rel with ⟨asz', c0', c1', rsz', hh'_eq⟩
  have hdb' : DenseHdrBounds h' := by
    have hdb0 := denseHdrBounds_of_legacy hsp0.1
    exact ⟨hh'_eq ▸ hdb0.max_vars_lt, hh'_eq ▸ hdb0.arena_cap_lt, hh'_eq ▸ hdb0.wcap_lt,
      hh'_eq ▸ hdb0.cur_vars_le, hh'_eq ▸ hdb0.arena_len_le, hh'_eq ▸ hdb0.wlen_le,
      hh'_eq ▸ hdb0.trail_end_le, hh'_eq ▸ hdb0.propagated_le⟩
  obtain ⟨s_ex, s', _, _, hs_ex, hhdr', hlen', hext', hin, hout, hcv', hal', hwl', hte', _, _, _,
      hcl', _, hfuel', hdm', hinc', hoom', _, _, _, hm_rec⟩ :=
    reconstruct_dense bbRoundArrs_nodup (by decide) hdb' hpost.hdr_ok.arrs_ok hm'
  subst s_ex
  have hcv_eq : h'.cur_vars = (toFullHdr c s0).cur_vars := by rw [hh'_eq]; rfl
  have hte_eq : h'.trail_end = (toFullHdr c s0).trail_end := by rw [hh'_eq]; rfl
  have hcl'_bv : h'.cur_level = 0#64 := by rw [hh'_eq]; exact hcl0_bv
  have hinc_eq : h'.inconsistent = (toFullHdr c s0).inconsistent := by rw [hh'_eq]; rfl
  have hal_eq : h'.arena_len = (toFullHdr c s0).arena_len := by rw [hh'_eq]; rfl
  have hwl_eq : h'.wlen = (toFullHdr c s0).wlen := by rw [hh'_eq]; rfl
  have hdm_eq : h'.dense_mode = (toFullHdr c s0).dense_mode := by rw [hh'_eq]; rfl
  have hoom_eq : h'.oom = (toFullHdr c s0).oom := by rw [hh'_eq]; rfl
  have hfuel_eq' : s'.core.fuel = s0.core.fuel := by
    rw [hfuel', hh'_eq]; dsimp only [toFullHdr]; rfl
  have hcl'_0 : s'.core.cur_level = 0 := by rw [hcl', hcl'_bv]; rfl
  have hcw' : CoreWitnessInv F0 F_cur h' (toArrVals s') := by
    have htr' : Spec.Backbone.BbTrailInv F_cur (toFullHdr c s0).cur_vars.toNat
        (toFullHdr c s0).trail_end.toNat 0 (toArrVals s0).values (toArrVals s0).level
        (toArrVals s0).reason (toArrVals s0).trail h'.trail_end.toNat h'.cur_level.toNat
        (toArrVals s').values (toArrVals s').level (toArrVals s').reason (toArrVals s').trail := by
      have hv1 : (toArrVals s').values = vs'.values := hin .values (by decide)
      have hl1 : (toArrVals s').level = vs'.level := hin .level (by decide)
      have hr1 : (toArrVals s').reason = vs'.reason := hin .reason (by decide)
      have ht1 : (toArrVals s').trail = vs'.trail := hin .trail (by decide)
      rw [hv1, hl1, hr1, ht1]; exact hpost.trail_inv
    refine CoreWitnessInv.of_bbRound hcw0 hcl0_bv hcv_eq hte_eq hcl'_bv hinc_eq hal_eq hwl_eq
      hdm_eq (hout .arena (by decide)) ?_ ?_ (hout .trail_pos (by decide))
      (hout .frame_trail (by decide)) htr'
    · have h1 := hin .watch_vec (by decide)
      change (toArrVals s').watch_vec = vs'.watch_vec at h1; rw [h1]; exact hpost.watch_vec_eq
    · have h1 := hin .watch_stk (by decide)
      change (toArrVals s').watch_stk = vs'.watch_stk at h1; rw [h1]; exact hpost.watch_stk_eq
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    rw [hhdr']; intro L hL1 hL2; rw [hcl'_bv] at hL2; simp only [BitVec.toNat_zero] at hL2; omega
  have hwat' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') := by
    have hw0 := denseWatchLargeOk_of_legacy hsp0.1 hsp0.2.1.bcp_ok
    rw [hhdr']
    exact denseWatchLargeOk_congr hw0 hdm_eq hcv_eq hal_eq hoom_eq
      (hout .arena (by decide))
      ((hin .watch_vec (by decide)).trans hpost.watch_vec_eq)
      ((hin .watch_stk (by decide)).trans hpost.watch_stk_eq)
  have hfw' : FullWitnessInv c F0 F_cur s'.core :=
    coreWitnessInv_to_legacy hlen' (by rw [hhdr', hcl'_0, hcl'_bv]; rfl) hfd'
      (hhdr'.symm ▸ hcw') hwat'
  have hsp' : FullSparseInvW c F0 F_cur s' := by
    refine ⟨hlen', hfw', ⟨fun v hv => ?_, fun l hl => ?_⟩, ?_, ⟨fun i hi => ?_, hext'⟩, ?_⟩
    · have h1 := hin .mark (by decide); change s'.core.mrk = vs'.mark at h1
      rw [h1]; exact hpost.mrk_zero v (hcap0.1 ▸ hv)
    · have h1 := hout .lit_mark (by decide); change s'.core.lit_mark = s0.core.lit_mark at h1
      rw [h1]; exact hsp0.2.2.1.2 l hl
    · have har := hout .arena (by decide); change s'.core.arena = s0.core.arena at har
      have hal : s'.core.arena_len = s0.core.arena_len := by
        rw [hal', hal_eq, hcur0.2.1]
      intro r hr hng
      unfold fullArenaClauseRefs fullArenaClauseRefsCore at hr
      unfold fullArenaClauseGarb fullArenaClauseGarbCore fullArenaHdrCore at hng
      unfold fullArenaClauseLits fullArenaClauseLitsCore fullArenaClauseSizeCore
      rw [har, hal] at hr; rw [har] at hng ⊢; exact hsp0.2.2.2.1 r hr hng
    · have har := hout .arena (by decide); change s'.core.arena = s0.core.arena at har
      have hll := hout .last_learned (by decide)
      change s'.scratch.last_learned = s0.scratch.last_learned at hll
      have hal : s'.core.arena_len = s0.core.arena_len := by
        rw [hal', hal_eq, hcur0.2.1]
      dsimp only; unfold FullLastLearnedWf at *; rw [hll]
      have hll0 := hsp0.2.2.2.2.1.1 i hi
      unfold fullArenaClauseRefs fullArenaClauseRefsCore at hll0 ⊢; rw [har, hal]; exact hll0
    · rw [hdm', hdm_eq]; dsimp only [toFullHdr]; exact hsp0.2.2.2.2.2
  have hcv_s' : s'.core.cur_vars = s0.core.cur_vars := by rw [hcv', hcv_eq, hcur0.1]
  have hws1' : s'.scratch.work_stk1 = vs'.work_stk1 := hin .work_stk1 (by decide)
  have hws2' : s'.scratch.work_stk2 = vs'.work_stk2 := hin .work_stk2 (by decide)
  have hrsz' : s'.scratch.res_sz = h'.res_sz := by rw [← hhdr']; rfl
  refine hQ keep' s' m' hsp' hcl'_0 hcv_s' hfuel_eq' ?_ ?_ ?_ ?_ hm_rec
  · rw [← hcur0.1]; exact hpost.keep_le
  · intro i hi; rw [hws1', ← hcur0.1]; exact hpost.keep_lt i hi
  · rw [hrsz', ← hcur0.1]; exact hpost.ucnt_le
  · intro i hi
    rw [hrsz'] at hi
    rw [hws2', ← hcur0.1]; exact hpost.ucnt_ok i hi

/-! ## 5. Top Context, Callee Adapters & Row 7 (`kissat_binary_clauses_backbone`) -/

private abbrev bbTopExPred (c : FullCfg) : FullState → FullHdr → Prop :=
  fun s_ex h => (∀ l < 2 * c.max_vars, s_ex.core.lit_mark[l]?.getD 0#8 = 0#8) ∧
    FrameDecOk h s_ex.core.frame_dec

private def bbTopFrame (c : FullCfg) : BackboneExtraFrame :=
  denseExtraFrame c bbTopArrs (bbTopExPred c)

private theorem bbTopFrame_congr (c : FullCfg) :
    ∀ {hp h1 h2}, BbHdrFrame h1 h2 → h1.cur_level = h2.cur_level →
      bbTopFrame c hp h1 = bbTopFrame c hp h2 := by
  intro hp h1 h2 hfr hcl; funext m; apply propext
  have hfd : ∀ fd, FrameDecOk h1 fd ↔ FrameDecOk h2 fd := fun fd => by
    constructor <;> intro h L hL1 hL2
    · rw [hfr.cur_vars]; exact h L hL1 (hcl.symm ▸ hL2)
    · rw [← hfr.cur_vars]; exact h L hL1 (hcl ▸ hL2)
  constructor <;> rintro ⟨s_ex, rfl, hcs, hlen, htl, hmc, hel, ⟨hlm, hfd1⟩, hm⟩
  · exact ⟨s_ex, rfl, hcs.trans hfr.cfg, hlen, by rw [hfr.tmp_len]; exact htl,
      by rw [hfr.min_clr_len]; exact hmc, by rw [hfr.extend_len]; exact hel,
      ⟨hlm, (hfd s_ex.core.frame_dec).mp hfd1⟩, by rwa [← ArrSet.congr_hdr hfr.cfg]⟩
  · exact ⟨s_ex, rfl, hcs.trans hfr.cfg.symm, hlen, by rw [← hfr.tmp_len]; exact htl,
      by rw [← hfr.min_clr_len]; exact hmc, by rw [← hfr.extend_len]; exact hel,
      ⟨hlm, (hfd s_ex.core.frame_dec).mpr hfd1⟩, by rwa [ArrSet.congr_hdr hfr.cfg]⟩

private def BbLegacyHFr (h h' : FullHdr) : Prop :=
  h.CfgEq h' ∧ h'.cur_vars = h.cur_vars

private theorem bbLegacyHFr_ops : BbHdrFrameOps BbLegacyHFr where
  refl _ := ⟨FullHdr.CfgEq.refl _, rfl⟩
  trans h12 h23 := ⟨h12.1.trans h23.1, h23.2.trans h12.2⟩
  cfg h := h.1
  cur_vars h := h.2
  of_bb h := ⟨h.cfg, h.cur_vars⟩
  set_delayed_len h := ⟨h.1, h.2⟩

private def BbLegacyExtRel (ext ext' : List (BitVec 64)) : Prop :=
  M6HdrExtInitOk ext → M6HdrExtInitOk ext' ∧ Spec.M6ExtW2bPres ext ext'

private theorem bbLegacyExtRel_ops : BbExtRelOps BbLegacyExtRel where
  refl _ h := ⟨h, M6ExtW2bPres.refl _⟩
  trans h12 h23 h :=
    let ⟨hi2, hp12⟩ := h12 h
    let ⟨hi3, hp23⟩ := h23 hi2
    ⟨hi3, hp12.trans hp23⟩

private theorem cwi_congr_topArrs {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs1 vs2 : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs1)
    (hin : ∀ a ∈ bbTopArrs, vs2.get a = vs1.get a) : CoreWitnessInv F0 F_cur h vs2 :=
  cwi_congr_of_hin hw
    (hin .values (by decide)) (hin .level (by decide)) (hin .reason (by decide))
    (hin .trail (by decide)) (hin .trail_pos (by decide)) (hin .frame_trail (by decide))
    (hin .watch_vec (by decide)) (hin .watch_stk (by decide)) (hin .arena (by decide))

private theorem bbTop_reconstruct_witness {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {s_ex s : FullState}
    (hsex : bbTopExPred c s_ex h) (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hin : ∀ a ∈ bbTopArrs, (toArrVals s).get a = vs.get a)
    (hout : ∀ a ∉ bbTopArrs, (toArrVals s).get a = (toArrVals s_ex).get a)
    (hcw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hand : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hdm : h.dense_mode = 0#64) (hcl : s.core.cur_level = h.cur_level.toNat)
    (hal : s.core.arena_len = h.arena_len.toNat) :
    FullWitnessInv c F0 F_cur s.core ∧ FullArenaVarsNodup s ∧ FullLastLearnedWf s ∧
    s.core.dense_mode = 0#64 ∧ (∀ l < 2 * c.max_vars, s.core.lit_mark[l]?.getD 0#8 = 0#8) := by
  have hcw_s := cwi_congr_topArrs hcw hin
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    have h1 : s.core.frame_dec = s_ex.core.frame_dec := hout .frame_dec (by decide)
    rw [hhdr, h1]; exact hsex.2
  have hfw_s := coreWitnessInv_to_legacy hlen (by rw [hhdr, hcl]) hfd_s (hhdr.symm ▸ hcw_s) hwat_s
  refine ⟨hfw_s, ?_, ?_, ?_, ?_⟩
  · have har : s.core.arena = vs.arena := hin .arena (by decide)
    exact arenaVarsNodup_to_legacy (by rw [hal, har]; exact hand)
  · have har : s.core.arena = vs.arena := hin .arena (by decide)
    have hll_s : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
    exact lastLearnedWf_to_legacy (by rw [hal, har, hll_s]; exact hll)
  · rw [← hdm, ← hhdr]; rfl
  · intro l hl
    have h1 : s.core.lit_mark = s_ex.core.lit_mark := hout .lit_mark (by decide)
    rw [h1]; exact hsex.1 l hl

private theorem bbTop_reconstruct_fullSparse {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {s_ex s : FullState}
    (hsex : bbTopExPred c s_ex h) (hhdr : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hext : s.scratch.extend_len ≤ c.extend_cap)
    (hin : ∀ a ∈ bbTopArrs, (toArrVals s).get a = vs.get a)
    (hout : ∀ a ∉ bbTopArrs, (toArrVals s).get a = (toArrVals s_ex).get a)
    (hcw : CoreWitnessInv F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs)
    (hand : ArenaVarsNodup h.arena_len.toNat vs.arena)
    (hll : LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned)
    (hmz : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8)
    (hdm : h.dense_mode = 0#64) (hcl : s.core.cur_level = h.cur_level.toNat)
    (hal : s.core.arena_len = h.arena_len.toNat) : FullSparseInvW c F0 F_cur s := by
  have hcap := hdr_cap_toNat_eqs c s
  obtain ⟨hfw, hand_s, hll_s, hdm_s, hlm_s⟩ :=
    bbTop_reconstruct_witness hsex hhdr hlen hin hout hcw hwat hand hll hdm hcl hal
  refine ⟨hlen, hfw, ⟨fun v hv => ?_, hlm_s⟩, hand_s, ⟨hll_s, hext⟩, hdm_s⟩
  have h1 : s.core.mrk = vs.mark := hin .mark (by decide)
  rw [h1]; exact hmz v (hhdr ▸ hcap.1 ▸ hv)

private theorem bbTop_bbHdrFrame_of_states {c : FullCfg} {s s' : FullState}
    (hcv : s'.core.cur_vars = s.core.cur_vars)
    (htl : s'.core.tmp_len = s.core.tmp_len)
    (hmc : s'.core.min_clr_len = s.core.min_clr_len)
    (hel : s'.scratch.extend_len = s.scratch.extend_len)
    (hdc : s'.core.d_cur = s.core.d_cur)
    (hdv : s'.core.d_val = s.core.d_val) :
    BbHdrFrame (toFullHdr c s) (toFullHdr c s') :=
  { cfg := by dsimp only [FullHdr.CfgEq, FullHdr.cfg, toFullHdr]; rw [hdc, hdv]
    cur_vars := by dsimp only [toFullHdr]; rw [hcv]
    tmp_len := by dsimp only [toFullHdr]; rw [htl]
    min_clr_len := by dsimp only [toFullHdr]; rw [hmc]
    extend_len := by dsimp only [toFullHdr]; rw [hel]
    d_cur := by dsimp only [toFullHdr, toKissatDimacs]; rw [hdc]
    d_val := by dsimp only [toFullHdr, toKissatDimacs]; rw [hdv] }

private theorem adapt_bbTop_Backtrack {Γ : Env} {c : FullCfg}
    (hBt : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack" (bbTopBacktrackSpecWith (bbTopFrame c)) := by
  intro ⟨hp, target_lvl, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hdb, hal, hcw, hwat, htl0, hcl_ne, hdm, hand, hll, hm, hQ⟩
  subst htl0
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_dense bbTopArrs_nodup (by decide) hdb hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  obtain ⟨hfw, _, _, _, hlm_s⟩ :=
    bbTop_reconstruct_witness hsex hhdr hlen hin hout hcw hwat hand hll hdm hcl
      (by rw [← hhdr]; exact hcur.2.1.symm)
  have hcl_lt64 : s.core.cur_level < 2 ^ 64 := by rw [hcl]; exact h.cur_level.isLt
  have hmax_pos : 0 < c.max_vars := by
    have h1 : 0 < s.core.cur_level := by
      have hne : h.cur_level.toNat ≠ 0 := fun hz => hcl_ne (BitVec.eq_of_toNat_eq hz)
      omega
    have h2 := hfw.cur_level_le; have h3 := hlen.core_ok.trail_end_le
    have h4 := hlen.core_ok.cur_vars_le; omega
  refine hBt (c.hdr, 0#64, ()) m Q X
    ⟨c, s, R, rfl, hlen, hcl_lt64, fun _ => hmax_pos, hfw.trail_lits_lt, hm_rec,
      fun vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m'
        hlen' hte' hprop' hcl' hpr' hsc' htrl' hbw hfw_t hfo_t hm' => ?_⟩
  let s' : FullState :=
    { s with
      core := { s.core with vals := vals', lvl := lvl', rsns := rsns', trl := trl',
                            trail_pos := tp', trail_end := te', propagated := prop',
                            cur_level := cl', unassigned := unass' }
      scratch := sc' }
  rcases hsc' with ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', rfl⟩
  let h' := toFullHdr c s'; let vs_ed := toArrVals s'
  let vs' : ArrVals :=
    { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
  have hcl0' : cl' = 0 := by rw [hcl']; exact Nat.min_zero _
  have hcl_bv' : h'.cur_level = 0#64 := by dsimp only [h', toFullHdr, s']; simp [hcl0']
  have hfr' : BbHdrFrame h h' := by
    rw [← hhdr]; exact bbTop_bbHdrFrame_of_states rfl rfl rfl rfl rfl rfl
  have hdb' := denseHdrBounds_of_legacy hlen'
  have hal_ed : ArrLensOk h' enterDenseArrs vs_ed := arrLensOk_of_legacy hlen' (by decide)
  have hfw'_core := hfw_t F0 F_cur hfw (Nat.zero_le _)
  have hcw' := coreWitnessInv_of_legacy hlen' hfw'_core
  have hwat' := denseWatchLargeOk_of_legacy hlen' hfw'_core.bcp_ok
  have hopen := open_dense bbTopArrs_nodup (P_ex := bbTopExPred c) hlen' hext
    ⟨hlm_s, fun L hL1 hL2 => by
      rw [hcl_bv'] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  have hcongr : ArrSet h' bbTopArrs (toArrVals s') = ArrSet h' bbTopArrs vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    cases a with
    | mark => exact hin .mark (by decide)
    | work_stk1 => exact hin .work_stk1 (by decide)
    | work_stk2 => exact hin .work_stk2 (by decide)
    | _ => rfl
  rw [hcongr] at hopen
  refine hQ h' vs_ed m' hfr' hdb' hal_ed hcw' hwat' hcl_bv' (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl)
    ?_ ?_ hopen
  · change s.core.arena = vs.arena; exact hin .arena (by decide)
  · change s.scratch.last_learned = vs.last_learned; exact hin .last_learned (by decide)

private theorem adapt_bbTop_SearchProp {Γ : Env} {c : FullCfg}
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate" (bbTopSearchPropSpecWith (bbTopFrame c) BbLegacyExtRel) := by
  intro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, ext, vs, R, hm6g, hdb, hmc, hal, hcw, hwat, hand, hll, hcl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_denseM6 bbTopArrs_nodup (by decide) hdb hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  obtain ⟨hfw, hand_s, _, hdm_s, hlm_s⟩ :=
    bbTop_reconstruct_witness hsex hhdr hlen hin hout hcw hwat hand hll hdm hcl
      (by rw [← hhdr]; exact hcur.2.1.symm)
  have hm6cfg : FullM6HdrCfgOk c := by
    change Src.fullM6ExtBytes ≤ c.hdr.toNat; exact hm6g.cfg
  have hm6ext : M6HdrExtOk ext := by
    change ext.length = Src.fullM6ExtWords; exact hm6g.len
  refine hProp (c.hdr, ()) m Q X
    ⟨c, F0, F_cur, ext, s, R, rfl, hm6cfg, hm6ext, hlen, hfw, hand_s, hdm_s, hm_rec,
      fun r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk'
        wlen' wu' fuel' ctype' cref' c0' c1' oom' sc' m'
        hext'_ok hext'_rel hlen' hfw' hte_ext hrsn_p haperm hpr' hred_eq hdl_eq hprob_eq hdel_eq
        hfuel_le hr_cases hr0 hr1 hr2 _ hm' => ?_⟩
  let s' : FullState :=
    { s with
      core := { s.core with
        vals := vals', flags := flags', lvl := lvl', rsns := rsns', trl := trl', trail_pos := tp',
        trail_end := te', propagated := prop', unassigned := unass', unflushed := unfl',
        wvec := wvec', arena := arena', wstk := wstk', wlen := wlen', wusable := wu',
        fuel := fuel', confl_type := ctype', confl_ref := cref', confl_lit0 := c0',
        confl_lit1 := c1', oom := oom' }
      scratch := sc' }
  let h' := toFullHdr c s'; let vs_ed := toArrVals s'
  let vs' : ArrVals :=
    { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
  have hext'_p : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpr'.1.2]; exact hext
  have hcl_s' : s'.core.cur_level = 0 := by rw [hcl, hcl0]; rfl
  have hcl_bv' : h'.cur_level = 0#64 := by dsimp only [h', toFullHdr]; rw [hcl_s']
  have hdm_bv' : h'.dense_mode = 0#64 := by dsimp only [h', toFullHdr, s']; exact hdm_s
  have hfr' : BbHdrFrame h h' := by
    rw [← hhdr]; exact bbTop_bbHdrFrame_of_states rfl rfl rfl hpr'.1.2 rfl rfl
  have hdb' := denseHdrBounds_of_legacy hlen'
  have hal_ed : ArrLensOk h' enterDenseArrs vs_ed := arrLensOk_of_legacy hlen' (by decide)
  have hcw' := coreWitnessInv_of_legacy hlen' hfw'
  have hwat' := denseWatchLargeOk_of_legacy hlen' hfw'.bcp_ok
  have hcur' := hdr_cur_toNat_eqs c s' hlen'
  have hand_s' : FullArenaVarsNodup s' := fun r hr hng => by
    have hr0 : r ∈ fullArenaClauseRefs s := by
      unfold fullArenaClauseRefs at hr ⊢; rwa [haperm.2.1] at hr
    obtain ⟨_, hgb, hpm⟩ := haperm.2.2 r hr0
    have hng0 : fullArenaClauseGarb s r = false := by
      unfold fullArenaClauseGarb at hng ⊢; exact hgb ▸ hng
    unfold fullArenaClauseLits
    exact (hpm.map (· / 2)).nodup_iff.mpr (hand_s r hr0 hng0)
  have hand' : ArenaVarsNodup h'.arena_len.toNat vs_ed.arena := by
    rw [hcur'.2.1]; exact arenaVarsNodup_of_legacy hand_s'
  have hll' : LastLearnedWf h'.arena_len.toNat vs_ed.arena vs_ed.last_learned := by
    intro i hi; dsimp only
    have hll_eq : vs_ed.last_learned = vs.last_learned :=
      hpr'.1.1.trans (hin .last_learned (by decide))
    rw [hll_eq]
    rcases hll i hi with hff | hmem
    · exact .inl hff
    · refine .inr ?_
      change (vs.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈
        arenaClauseRefs s'.core.arena h'.arena_len.toNat
      rw [hcur'.2.1, arenaClauseRefs_eq_legacy]
      change (vs.last_learned[i]?.getD 0xFFFFFFFF#32).toNat ∈ fullArenaClauseRefsCore s'.core
      rw [haperm.2.1, ← arenaClauseRefs_eq_legacy]
      have har_s : s.core.arena = vs.arena := hin .arena (by decide)
      have hal_s : s.core.arena_len = h.arena_len.toNat := by rw [← hhdr]; exact hcur.2.1.symm
      rw [hal_s, har_s]; exact hmem
  have hopen := open_denseM6 bbTopArrs_nodup (P_ex := bbTopExPred c) hlen' hext'_p
    ⟨hlm_s, fun L hL1 hL2 => by
      rw [hcl_bv'] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  have hcongr : ArrSet h' bbTopArrs (toArrVals s') = ArrSet h' bbTopArrs vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    cases a with
    | mark => exact hin .mark (by decide)
    | work_stk1 => exact hpr'.2.1.trans (hin .work_stk1 (by decide))
    | work_stk2 => exact hpr'.2.2.1.trans (hin .work_stk2 (by decide))
    | _ => rfl
  rw [hcongr] at hopen
  have hunsat : r = 1#64 → F0.Unsat := fun hr =>
    unsat_of_conflict_level0 hfw' hcl_s' (hr1 hr).2.2
  have hm6g' : M6Geom c.hdr ext' := ⟨hm6g.cfg, hext'_ok⟩
  exact hQ r h' ext' vs_ed m' hm6g' hext'_rel hfr' hdb' hal_ed hcw' hwat' hand' hll' hcl_bv'
    hdm_bv' (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; dsimp only [h', toFullHdr, s']; exact hfuel_le)
    hr_cases hunsat hopen

private theorem adapt_bbTop_PrioritizeBin {Γ : Env} {c : FullCfg}
    (hPrio : Γ.Has "kissat_prioritize_binaries" Watch.Spec.fullPrioritizeBinariesM6Spec) :
    Γ.Has "kissat_prioritize_binaries" (bbTopPrioritizeBinSpecWith (bbTopFrame c)) := by
  intro ⟨hp, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hdb, hal, hcw, hwat, hand, hll, hmz, hcl0, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_dense bbTopArrs_nodup (by decide) hdb hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hsp := bbTop_reconstruct_fullSparse hsex hhdr hlen hext hin hout hcw hwat hand hll hmz
    hdm hcl (by rw [← hhdr]; exact hcur.2.1.symm)
  refine hPrio (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hsp, hm_rec,
    fun ok wstk' scr' m' hsp' hm' => ?_⟩
  let s' : FullState :=
    { core := { s.core with wstk := wstk' }, scratch := { s.scratch with scratch_buf := scr' } }
  let vs' : ArrVals := { vs with watch_stk := wstk', scratch_buf := scr' }
  have hhdr' : toFullHdr c s' = h := by rw [← hhdr]; rfl
  have hal_ed : ArrLensOk h enterDenseArrs vs' := fun a ha => by
    have ha_top := arrLensOk_of_legacy hsp'.1 (by decide) (as := bbTopArrs) a
      (by simp only [bbTopArrs, List.mem_append]; exact .inl ha)
    rw [hhdr'] at ha_top
    cases a with
    | watch_stk | scratch_buf => exact ha_top
    | _ => exact hal _ (by simp only [bbTopArrs, List.mem_append]; exact .inl ha)
  have hcw' := coreWitnessInv_of_legacy hsp'.1 hsp'.2.1; rw [hhdr'] at hcw'
  have hcw'_vs : CoreWitnessInv F0 F_cur h vs' := cwi_congr_of_hin hcw'
    (hin .values (by decide)).symm (hin .level (by decide)).symm
    (hin .reason (by decide)).symm (hin .trail (by decide)).symm
    (hin .trail_pos (by decide)).symm (hin .frame_trail (by decide)).symm
    (hin .watch_vec (by decide)).symm rfl (hin .arena (by decide)).symm
  have hwat'_vs : DenseWatchLargeOk h vs' := by
    have h1 := denseWatchLargeOk_of_legacy hsp'.1 hsp'.2.1.bcp_ok; rw [hhdr'] at h1
    exact denseWatchLargeOk_congr h1 rfl rfl rfl rfl (hin .arena (by decide)).symm
      (hin .watch_vec (by decide)).symm rfl
  have hopen := open_dense bbTopArrs_nodup (P_ex := bbTopExPred c) hsp'.1 hsp'.2.2.2.2.1.2
    ⟨hsp'.2.2.1.2, fun L hL1 hL2 => by
      rw [hhdr', hcl0] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  rw [hhdr'] at hopen
  have hcongr : ArrSet h bbTopArrs (toArrVals s') = ArrSet h bbTopArrs vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    cases a with
    | watch_stk | scratch_buf => rfl
    | _ => exact hin _ ha
  rw [hcongr] at hopen
  exact hQ ok wstk' scr' m' hal_ed hcw'_vs hwat'_vs hopen

private theorem adapt_bbTop_AssignUnit {Γ : Env} {c : FullCfg}
    (hAssign : Γ.Has "kissat_assign_unit" fullAddUnitSpec) :
    Γ.Has "kissat_assign_unit" (bbTopAssignUnitSpecWith (bbTopFrame c)) := by
  intro ⟨hp, lit, ⟨⟩⟩ m Q X
    ⟨h, F0, F_cur, vs, R, hdb, hal, hcw, hwat, hand, hll, hcl0, hdm, hlit, hent, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_dense bbTopArrs_nodup (by decide) hdb hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  obtain ⟨hfw, _, _, hdm_s, hlm_s⟩ :=
    bbTop_reconstruct_witness hsex hhdr hlen hin hout hcw hwat hand hll hdm hcl
      (by rw [← hhdr]; exact hcur.2.1.symm)
  refine hAssign (c.hdr, lit, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen,
    ⟨s.core.oom, fun _ => rfl, hfw⟩, fun _ => hent, hm_rec,
    fun ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc' phases'
      ta' ba' pt' pb' hp' ps' hl' qsi' qss' m' hlen' _ hfw_pres hcl0' hon_t hon_f hm' => ?_⟩
  let s' : FullState :=
    { core := { s.core with
        unassigned := unass', unflushed := unfl', trail_end := te', propagated := prop',
        cur_level := cl', inconsistent := inc', vals := vals', flags := flags', lvl := lvl',
        rsns := rsns', trl := trl', trail_pos := tp' }
      scratch := { s.scratch with
        heap_len := hl', q_search_idx := qsi', q_search_stamp := qss', target_assigned := ta',
        best_assigned := ba', phases := phases', phases_target := pt', phases_best := pb',
        heap := hp', pos := ps' } }
  let h' := toFullHdr c s'; let vs_ed := toArrVals s'
  let vs' : ArrVals :=
    { vs_ed with mark := vs.mark, work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2 }
  have hcl_bv' : h'.cur_level = 0#64 := by dsimp only [h', toFullHdr, s']; simp [hcl0']
  have hdm_bv' : h'.dense_mode = 0#64 := by dsimp only [h', toFullHdr, s']; exact hdm_s
  have hfr' : BbHdrFrame h h' := by
    rw [← hhdr]; exact bbTop_bbHdrFrame_of_states rfl rfl rfl rfl rfl rfl
  have hdb' := denseHdrBounds_of_legacy hlen'
  have hal_ed : ArrLensOk h' enterDenseArrs vs_ed := arrLensOk_of_legacy hlen' (by decide)
  have hfw' := hfw_pres hfw
  have hcw' := coreWitnessInv_of_legacy hlen' hfw'
  have hwat' := denseWatchLargeOk_of_legacy hlen' hfw'.bcp_ok
  have hopen := open_dense bbTopArrs_nodup (P_ex := bbTopExPred c) hlen' hext
    ⟨hlm_s, fun L hL1 hL2 => by
      rw [hcl_bv'] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  have hcongr : ArrSet h' bbTopArrs (toArrVals s') = ArrSet h' bbTopArrs vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    cases a with
    | mark => exact hin .mark (by decide)
    | work_stk1 => exact hin .work_stk1 (by decide)
    | work_stk2 => exact hin .work_stk2 (by decide)
    | _ => rfl
  rw [hcongr] at hopen
  refine hQ ok h' vs_ed m' hfr' hdb' hal_ed hcw' hwat' hcl_bv' hdm_bv' (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) ?_ ?_
    (fun hok => (hon_t (by rw [hcv]; exact hlit) hok).1) hopen
  · change s.core.arena = vs.arena; exact hin .arena (by decide)
  · change s.scratch.last_learned = vs.last_learned; exact hin .last_learned (by decide)

private theorem adapt_bbTop_Sched {Γ : Env} {c : FullCfg}
    (hSched : Γ.Has "kissat_schedule_backbone_candidates" fullBackboneSchedM6Spec) :
    Γ.Has "kissat_schedule_backbone_candidates"
      (bbTopSchedSpecWith (bbTopFrame c) (fun _ _ => True)) := by
  intro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hok, hal, hwit, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_dense bbTopArrs_nodup (by decide) hwit.bounds hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hsp := bbTop_reconstruct_fullSparse hsex hhdr hlen hext hin hout hwit.witness hwit.watch_ok
    hwit.arena_nodup hwit.last_learned_wf hwit.mrk_zero hwit.dense_zero hcl
    (by rw [← hhdr]; exact hcur.2.1.symm)
  refine hSched (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hsp, hm_rec,
    fun cand_n fl' ws1' m' hsp' hcn_le hcn_lt hm' => ?_⟩
  let s' : FullState :=
    { core := { s.core with flags := fl' }, scratch := { s.scratch with work_stk1 := ws1' } }
  let vs' : ArrVals := { vs with flags := fl', work_stk1 := ws1' }
  have hhdr' : toFullHdr c s' = h := by rw [← hhdr]; rfl
  have hopen := open_dense bbTopArrs_nodup (P_ex := bbTopExPred c) hsp'.1 hsp'.2.2.2.2.1.2
    ⟨hsp'.2.2.1.2, fun L hL1 hL2 => by
      rw [hhdr', hwit.cur_level_zero] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  rw [hhdr'] at hopen
  have hcongr : ArrSet h bbTopArrs (toArrVals s') = ArrSet h bbTopArrs vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    cases a with
    | flags | work_stk1 => rfl
    | _ => exact hin _ ha
  rw [hcongr] at hopen
  have hfl_len : fl'.length = vs.flags.length := by
    have h1 := hin .flags (by decide); change s.core.flags = vs.flags at h1
    rw [← h1, hsp'.1.core_ok.flags_len, hsp.1.core_ok.flags_len]
  have hws1_len : ws1'.length = vs.work_stk1.length := by
    have h1 := hin .work_stk1 (by decide); change s.scratch.work_stk1 = vs.work_stk1 at h1
    rw [← h1, hsp'.1.scratch_ok.work_stk1_len, hsp.1.scratch_ok.work_stk1_len]
  exact hQ cand_n fl' ws1' m' hfl_len trivial hws1_len
    (hcv ▸ hcn_le) (fun i hi => hcv ▸ hcn_lt i hi) hopen

private theorem adapt_bbTop_Keep {Γ : Env} {c : FullCfg}
    (hKeep : Γ.Has "kissat_keep_backbone_candidates" fullBackboneKeepM6Spec) :
    Γ.Has "kissat_keep_backbone_candidates"
      (bbTopKeepSpecWith (bbTopFrame c)
        (fun h vs cn => cn.toNat ≤ 2 * h.cur_vars.toNat ∧
          ∀ i < cn.toNat,
            (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat)) := by
  intro ⟨hp, cand_n, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hok, hkbnd, hal, hwit, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_dense bbTopArrs_nodup (by decide) hwit.bounds hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hsp := bbTop_reconstruct_fullSparse hsex hhdr hlen hext hin hout hwit.witness hwit.watch_ok
    hwit.arena_nodup hwit.last_learned_wf hwit.mrk_zero hwit.dense_zero hcl
    (by rw [← hhdr]; exact hcur.2.1.symm)
  have hws1_eq : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  have hfl_len : s.core.flags.length = vs.flags.length := by
    have h1 := hin .flags (by decide); change s.core.flags = vs.flags at h1; rw [h1]
  refine hKeep (c.hdr, cand_n, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hsp,
    by rw [hcv]; exact hkbnd.1,
    fun i hi => by rw [hcv, hws1_eq]; exact hkbnd.2 i hi,
    hm_rec, fun fl' m' hsp' hm' => ?_⟩
  let s' : FullState := { core := { s.core with flags := fl' }, scratch := s.scratch }
  let vs' : ArrVals := { vs with flags := fl' }
  have hhdr' : toFullHdr c s' = h := by rw [← hhdr]; rfl
  have hopen := open_dense bbTopArrs_nodup (P_ex := bbTopExPred c) hsp'.1 hsp'.2.2.2.2.1.2
    ⟨hsp'.2.2.1.2, fun L hL1 hL2 => by
      rw [hhdr', hwit.cur_level_zero] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  rw [hhdr'] at hopen
  have hcongr : ArrSet h bbTopArrs (toArrVals s') = ArrSet h bbTopArrs vs' := by
    refine ArrSet.congr_vals fun a ha => ?_
    cases a with
    | flags => rfl
    | _ => exact hin _ ha
  rw [hcongr] at hopen
  exact hQ fl' m' (by rw [hsp'.1.core_ok.flags_len, ← hsp.1.core_ok.flags_len]; exact hfl_len)
    hopen

private theorem adapt_bbTop_Round {Γ : Env} {c : FullCfg}
    (hRound : Γ.Has "kissat_backbone_round" fullBackboneRoundM6Spec) :
    Γ.Has "kissat_backbone_round" (bbTopRoundSpecWith (bbTopFrame c) BbLegacyHFr) := by
  intro ⟨hp, cand_n, stop_early, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hpre, hdb, hal, hcw, hwat, hand, hll, hdm, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, hcv, _, _, hte, _, _, _,
      hcl, _, _, _, _, _, _, _, _, hm_rec⟩ :=
    reconstruct_dense bbTopArrs_nodup (by decide) hdb hal hm
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hmz : ∀ v < h.max_vars.toNat, vs.mark[v]?.getD 0#8 = 0#8 := hpre.mrk_zero
  have hsp := bbTop_reconstruct_fullSparse hsex hhdr hlen hext hin hout hcw hwat hand hll hmz
    hdm hcl (by rw [← hhdr]; exact hcur.2.1.symm)
  have hcl_s : s.core.cur_level = 0 := by rw [hcl, hpre.cur_level_zero]; rfl
  have hws1_eq : s.scratch.work_stk1 = vs.work_stk1 := hin .work_stk1 (by decide)
  refine hRound (c.hdr, cand_n, stop_early, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hsp, hcl_s,
    hcv ▸ hpre.cand_le, fun i hi => hcv ▸ hws1_eq ▸ hpre.cands_lt i hi, hm_rec,
    fun keep' s' m' hsp' hcl'_0 hcv' hfuel' hkp_le hkp_lt huc_le huc_ok hm' => ?_⟩
  let h' := toFullHdr c s'; let vs' := toArrVals s'
  have hcur' := hdr_cur_toNat_eqs c s' hsp'.1; have hcap' := hdr_cap_toNat_eqs c s'
  have hcl_bv' : h'.cur_level = 0#64 := by dsimp only [h', toFullHdr]; simp [hcl'_0]
  have hdm_bv' : h'.dense_mode = 0#64 := by dsimp only [h', toFullHdr]; exact hsp'.2.2.2.2.2
  have hfr' : BbLegacyHFr h h' :=
    ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; dsimp only [h', toFullHdr]; rw [hcv']⟩
  have hpost : BbTopRoundPost F0 F_cur BbLegacyHFr h h' vs vs' keep'.toNat :=
    { hdr_fr := hfr', bounds := denseHdrBounds_of_legacy hsp'.1
      arrs_ok := arrLensOk_of_legacy hsp'.1 (by decide)
      witness := coreWitnessInv_of_legacy hsp'.1 hsp'.2.1
      watch_ok := denseWatchLargeOk_of_legacy hsp'.1 hsp'.2.1.bcp_ok
      mrk_zero := fun v hv => hsp'.2.2.1.1 v (hcap'.1 ▸ hv)
      arena_nodup := by rw [hcur'.2.1]; exact arenaVarsNodup_of_legacy hsp'.2.2.2.1
      last_learned_wf := by rw [hcur'.2.1]; exact lastLearnedWf_of_legacy hsp'.2.2.2.2.1.1
      cur_level_zero := hcl_bv', dense_zero := hdm_bv'
      fuel_eq := by rw [← hhdr]; dsimp only [h', toFullHdr]; rw [hfuel']
      keep_le := by rw [hcur'.1, hcv']; exact hkp_le
      keep_lt := fun i hi => by rw [hcur'.1, hcv']; exact hkp_lt i hi
      ucnt_le := by rw [hcur'.1, hcv']; exact huc_le
      ucnt_ok := fun i hi => by rw [hcur'.1, hcv']; exact huc_ok i hi }
  have hopen := open_dense bbTopArrs_nodup (P_ex := bbTopExPred c) hsp'.1 hsp'.2.2.2.2.1.2
    ⟨hsp'.2.2.1.2, fun L hL1 hL2 => by
      rw [hcl_bv'] at hL2; simp only [BitVec.toNat_zero] at hL2; omega⟩ hm'
  exact hQ keep' h' vs' m' hpost hopen

private theorem adapt_bbTop_Wm4Get {Γ : Env} {c : FullCfg}
    (hWm4Get : Γ.Has "kissat_get_watermark4" Float64.Spec.m6Wm4GetSpec) :
    Γ.Has "kissat_get_watermark4" (bbTopWm4GetSpecWith (bbTopFrame c)) := by
  intro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6g, hdb, hal, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hm_rec⟩ :=
    reconstruct_denseM6 bbTopArrs_nodup (by decide) hdb hal hm
  have hm6cfg : FullM6HdrCfgOk c := by
    change Src.fullM6ExtBytes ≤ c.hdr.toNat; exact hm6g.cfg
  have hm6ext : M6HdrExtOk ext := by
    change ext.length = Src.fullM6ExtWords; exact hm6g.len
  refine hWm4Get (c.hdr, ()) m Q X ⟨c, ext, s, R, rfl, hm6cfg, hm6ext, hlen, hm_rec,
    fun wm4 hm' => ?_⟩
  have hsex_s : bbTopExPred c s h := by
    refine ⟨fun l hl => ?_, ?_⟩
    · have h1 : s.core.lit_mark = s_ex.core.lit_mark := hout .lit_mark (by decide)
      rw [h1]; exact hsex.1 l hl
    · have h1 : s.core.frame_dec = s_ex.core.frame_dec := hout .frame_dec (by decide)
      rw [h1]; exact hsex.2
  have hopen := open_denseM6 bbTopArrs_nodup (P_ex := bbTopExPred c) hlen hext
    (hhdr ▸ hsex_s) hm'
  rw [hhdr] at hopen
  rw [ArrSet.congr_vals (fun a ha => hin a ha)] at hopen
  exact hQ wm4 m hopen

private theorem adapt_bbTop_Wm4Set {Γ : Env} {c : FullCfg}
    (hWm4Set : Γ.Has "kissat_set_watermark4" (m6HdrW2aSpec [i64] [])) :
    Γ.Has "kissat_set_watermark4" (bbTopWm4SetSpecWith (bbTopFrame c) BbLegacyExtRel) := by
  intro ⟨hp, val, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, hm6g, hdb, hal, hm, hQ⟩
  obtain ⟨s_ex, s, rfl, _, hsex, hhdr, hlen, hext, hin, hout, _, _, _, _, _, _, _, _, _, _, _, _,
      _, _, _, _, hm_rec⟩ :=
    reconstruct_denseM6 bbTopArrs_nodup (by decide) hdb hal hm
  have hm6cfg : FullM6HdrCfgOk c := by
    change Src.fullM6ExtBytes ≤ c.hdr.toNat; exact hm6g.cfg
  have hm6ext : M6HdrExtOk ext := by
    change ext.length = Src.fullM6ExtWords; exact hm6g.len
  refine hWm4Set (c.hdr, val, ()) m Q X (m6HdrW2aSpec_of rfl hm6cfg hm6ext hlen hm_rec
    fun _ ext' s' m' hs_core hlen' hpr' hext'_ok hext'_rel hm' => ?_)
  let h' := toFullHdr c s'; let vs_ed := toArrVals s'
  let vs' : ArrVals :=
    { vs with
      phases := vs_ed.phases, phases_target := vs_ed.phases_target,
      phases_best := vs_ed.phases_best, heap := vs_ed.heap, pos := vs_ed.pos,
      q_stamp := vs_ed.q_stamp, wsort := vs_ed.wsort, score := vs_ed.score }
  have hext'_p : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpr'.1.1.2]; exact hext
  have hlm' : ∀ l < 2 * c.max_vars, s'.core.lit_mark[l]?.getD 0#8 = 0#8 := fun l hl => by
    rw [hs_core]
    have h1 : s.core.lit_mark = s_ex.core.lit_mark := hout .lit_mark (by decide)
    rw [h1]; exact hsex.1 l hl
  have hfr' : BbHdrFrame h h' := by
    rw [← hhdr]
    exact bbTop_bbHdrFrame_of_states (congrArg FullCoreState.cur_vars hs_core)
      (congrArg FullCoreState.tmp_len hs_core) (congrArg FullCoreState.min_clr_len hs_core)
      hpr'.1.1.2 (congrArg FullCoreState.d_cur hs_core) (congrArg FullCoreState.d_val hs_core)
  have hcl_eq' : h'.cur_level = h.cur_level := by
    rw [← hhdr]; dsimp only [h', toFullHdr]; rw [hs_core]
  have hfd' : FrameDecOk h' s'.core.frame_dec := by
    rw [hs_core]
    have h1 : s.core.frame_dec = s_ex.core.frame_dec := hout .frame_dec (by decide)
    rw [h1]; intro L hL1 hL2; rw [hfr'.cur_vars]
    exact hsex.2 L hL1 (hcl_eq' ▸ hL2)
  have hdb' := denseHdrBounds_of_legacy hlen'
  have hal'_s := arrLensOk_of_legacy hlen' (by decide) (as := bbTopArrs)
  have hcongr_arr : ∀ a ∈ bbTopArrs, (toArrVals s').get a = vs'.get a := fun a ha => by
    cases a <;> first
      | rfl
      | exact absurd ha (by decide)
      | (dsimp only [ArrVals.get, toArrVals, vs']; rw [hs_core]; exact hin _ ha)
      | (dsimp only [ArrVals.get, toArrVals, vs']; rw [hpr'.1.1.1]; exact hin _ ha)
      | (dsimp only [ArrVals.get, toArrVals, vs']; rw [hpr'.1.2.1]; exact hin _ ha)
      | (dsimp only [ArrVals.get, toArrVals, vs']; rw [hpr'.1.2.2.1]; exact hin _ ha)
      | (dsimp only [ArrVals.get, toArrVals, vs']; rw [hpr'.2.1]; exact hin _ ha)
      | (dsimp only [ArrVals.get, toArrVals, vs']; rw [hpr'.1.2.2.2.2.1]; exact hin _ ha)
  have hal' : ArrLensOk h' bbTopArrs vs' := fun a ha => by
    rw [← hcongr_arr a ha]; exact hal'_s a ha
  have hopen := open_denseM6 bbTopArrs_nodup (P_ex := bbTopExPred c) hlen' hext'_p ⟨hlm', hfd'⟩ hm'
  rw [ArrSet.congr_vals hcongr_arr] at hopen
  have heq_hdr : h'.cur_level = h.cur_level ∧ h'.trail_end = h.trail_end ∧
      h'.propagated = h.propagated ∧ h'.arena_len = h.arena_len ∧ h'.wlen = h.wlen ∧
      h'.dense_mode = h.dense_mode ∧ h'.inconsistent = h.inconsistent ∧ h'.fuel = h.fuel ∧
      h'.probing = h.probing ∧ h'.oom = h.oom := by
    rw [← hhdr]; dsimp only [h', toFullHdr]; rw [hs_core]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  exact hQ h' ext' vs_ed m' ⟨hm6g.cfg, hext'_ok⟩ hext'_rel hfr' hdb' hal' heq_hdr.1 heq_hdr.2.1
    heq_hdr.2.2.1 heq_hdr.2.2.2.1 heq_hdr.2.2.2.2.1 heq_hdr.2.2.2.2.2.1 heq_hdr.2.2.2.2.2.2.1
    heq_hdr.2.2.2.2.2.2.2.1 heq_hdr.2.2.2.2.2.2.2.2.1 heq_hdr.2.2.2.2.2.2.2.2.2 hopen

private theorem top_legacy_shim (Γ : Env) (hDeps : Γ.Sat Proof.Backbone.Spec.deps)
    (hSched : Γ.Has "kissat_schedule_backbone_candidates" fullBackboneSchedM6Spec)
    (hKeep : Γ.Has "kissat_keep_backbone_candidates" fullBackboneKeepM6Spec)
    (hRound : Γ.Has "kissat_backbone_round" fullBackboneRoundM6Spec) :
    ∀ a m Q X, fullBackboneM6Spec a m Q X →
      Func.wp Γ kissat_binary_clauses_backbone_body a m Q X := by
  intro ⟨hp, tick_lim, ⟨⟩⟩ m Q X ⟨c, F0, ext, s0, R, hh0, hcfg, hext_ok, hsp0, hm, hQ⟩
  subst hh0
  rcases hsp0 with ⟨⟨hlen0, F_cur0, hfw0⟩, ⟨hmrk0, hlm0⟩, hand0, ⟨hll0, hext_len0⟩, hdm0⟩
  have hcur0 := hdr_cur_toNat_eqs c s0 hlen0; have hcap0 := hdr_cap_toNat_eqs c s0
  have hcw0 := coreWitnessInv_of_legacy hlen0 hfw0
  have hfd0 := frameDecOk_of_legacy hlen0 hfw0
  have hdb0 := denseHdrBounds_of_legacy hlen0
  have hal0 := arrLensOk_of_legacy hlen0 (by decide) (as := bbTopArrs)
  have hm_open := open_denseM6 bbTopArrs_nodup (P_ex := bbTopExPred c) hlen0 hext_len0
    ⟨hlm0, hfd0⟩ hm
  have hm6g0 : M6Geom c.hdr ext := ⟨hcfg, hext_ok⟩
  have hm6c0 : DenseM6CapBounds (toFullHdr c s0) := denseM6CapBounds_of_legacy c s0
  have hok0 : BbTopOk c.hdr (toFullHdr c s0) F0 ext (toArrVals s0) :=
    { m6_geom := hm6g0, bounds := hdb0, m6_caps := hm6c0,
      arrs_ok := hal0, witness := ⟨F_cur0, hcw0⟩,
      watch_ok := denseWatchLargeOk_of_legacy hlen0 hfw0.bcp_ok,
      mrk_zero := fun v hv => hmrk0 v (hcap0.1 ▸ hv),
      arena_nodup := by rw [hcur0.2.1]; exact arenaVarsNodup_of_legacy hand0,
      last_learned_wf := by rw [hcur0.2.1]; exact lastLearnedWf_of_legacy hll0,
      dense_zero := by dsimp only [toFullHdr]; exact hdm0 }
  simp only [Proof.Backbone.Spec.deps, Env.Sat.append_iff] at hDeps
  rcases hDeps with ⟨⟨⟨⟨hBk, hCl⟩, hF64⟩, hPs⟩, hWa⟩
  have hBt := Backtrack.Spec.has_kissat_backtrack hBk
  have hProp := PropSearch.Spec.has_kissat_search_propagate hPs
  have hPrio := Watch.Spec.has_kissat_prioritize_binaries hWa
  have hAssign := Clause.Spec.has_kissat_assign_unit hCl
  have hWm4Get : Γ.Has "kissat_get_watermark4" Float64.Spec.m6Wm4GetSpec :=
    hF64.has (e := ⟨"kissat_get_watermark4", [i64], [i64], Float64.Spec.m6Wm4GetSpec, true⟩)
      (by simp [Float64.Spec.specs]) Float64.Spec.m6Wm4GetSpec_xfree
  have hWm4Set : Γ.Has "kissat_set_watermark4" (m6HdrW2aSpec [i64] []) :=
    hF64.has (e := ⟨"kissat_set_watermark4", [i64, i64], [], m6HdrW2aSpec [i64] [], true⟩)
      (by simp [Float64.Spec.specs]) Float64.Spec.m6Wm4SetSpec_xfree
  refine kissat_binary_clauses_backbone_wp_framed Γ (bbTopFrame c)
    (fun hfr hcl => bbTopFrame_congr c hfr hcl) BbLegacyHFr bbLegacyHFr_ops
    BbLegacyExtRel bbLegacyExtRel_ops
    (adapt_bbTop_Backtrack hBt) (adapt_bbTop_SearchProp hProp)
    (adapt_bbTop_PrioritizeBin hPrio) (adapt_bbTop_AssignUnit hAssign)
    (adapt_bbTop_Sched hSched) (adapt_bbTop_Keep hKeep) (adapt_bbTop_Round hRound)
    (adapt_bbTop_Wm4Get hWm4Get) (adapt_bbTop_Wm4Set hWm4Set) (fun hcn hlt => ⟨hcn, hlt⟩)
    (c.hdr, tick_lim, ()) m Q X
    ⟨toFullHdr c s0, F0, ext, toArrVals s0, R, hok0, hm_open,
      fun r h' ext' vs' m' hpost hm' => ?_⟩
  obtain ⟨s_ex, s', _, _, hsex', hhdr', hlen', hext', hin', hout', _, _, _, _, _, _, _, hcl', _,
      _, _, _, _, _, _, hprob', hm_rec⟩ :=
    reconstruct_denseM6 bbTopArrs_nodup (by decide) hpost.top_ok.bounds hpost.top_ok.arrs_ok hm'
  obtain ⟨F_cur', hcw'⟩ := hpost.top_ok.witness
  have hcur' := hdr_cur_toNat_eqs c s' hlen'
  have hsp' := bbTop_reconstruct_fullSparse hsex' hhdr' hlen' hext' hin' hout' hcw'
    hpost.top_ok.watch_ok hpost.top_ok.arena_nodup hpost.top_ok.last_learned_wf
    hpost.top_ok.mrk_zero hpost.top_ok.dense_zero hcl' (by rw [← hhdr']; exact hcur'.2.1.symm)
  have hsp_fin : FullSparseInv c F0 s' :=
    ⟨⟨hsp'.1, F_cur', hsp'.2.1⟩, hsp'.2.2.1, hsp'.2.2.2.1, hsp'.2.2.2.2.1, hsp'.2.2.2.2.2⟩
  have hcl'_0 : s'.core.cur_level = 0 := by rw [hcl', hpost.cur_level_zero]; rfl
  have hprob_eq : s'.core.probing = s0.core.probing := by
    rw [hprob', hpost.probing_eq]; rfl
  refine hQ r ext' s' m' ⟨hpost.top_ok.m6_geom.len, hpost.ext_rel⟩ hsp_fin (fun _ => hcl'_0)
    hprob_eq ⟨hcl'_0, hprob_eq⟩ ?_ hpost.res_cases hpost.unsat_on_20 hm_rec
  have hf' : h'.fuel.toNat ≤ (toFullHdr c s0).fuel.toNat := hpost.fuel_le
  simpa only [← hhdr', toFullHdr] using hf'

public theorem backbone_cert :
    SegCert Proof.Backbone.Spec.deps Src.Backbone.fns Proof.Backbone.Spec.specs := by
  intro Γ hDeps hSat
  exact
    ⟨ SpecEntry.Impl.of fun a m Q X h =>
        kissat_schedule_backbone_candidates_wp Γ a m Q X (sched_legacy_le a m Q X h)
    , SpecEntry.Impl.of fun a m Q X h =>
        kissat_keep_backbone_candidates_wp Γ a m Q X (keep_legacy_le a m Q X h)
    , SpecEntry.Impl.of fun a m Q X h =>
        kissat_backbone_backtrack_wp Γ a m Q X (unwind_legacy_le a m Q X h)
    , SpecEntry.Impl.of fun a m Q X h =>
        kissat_backbone_propagate_wp Γ a m Q X (prop_legacy_le a m Q X h)
    , SpecEntry.Impl.of fun a m Q X h =>
        kissat_backbone_analyze_wp Γ a m Q X (analyze_legacy_le a m Q X h)
    , SpecEntry.Impl.of (round_legacy_shim Γ
        (Proof.Backbone.Spec.has_kissat_backbone_backtrack hSat)
        (Proof.Backbone.Spec.has_kissat_backbone_propagate hSat)
        (Proof.Backbone.Spec.has_kissat_backbone_analyze hSat))
    , SpecEntry.Impl.of (top_legacy_shim Γ hDeps
        (Proof.Backbone.Spec.has_kissat_schedule_backbone_candidates hSat)
        (Proof.Backbone.Spec.has_kissat_keep_backbone_candidates hSat)
        (Proof.Backbone.Spec.has_kissat_backbone_round hSat))
    , trivial ⟩

end LeanQbe.T.Examples.Kissat.Proof.Backbone.Shim
