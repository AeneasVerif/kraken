/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Substitute.Spec
public import LeanQbe.T.Examples.Kissat.Src.Substitute
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.TarjanInv
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_tarjan_pop_scc
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_determine_representatives
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_eliminate_vars
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_binaries
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute_clauses
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.kissat_substitute
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts1
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shims for `Kissat.Proof.Substitute` (`Proof.Substitute.Shim`)

Bridges all `6` canonical `Proofs.Substitute` FrameCalc WP proofs onto `Proof.Substitute.Spec`:
1. `kissat_tarjan_pop_scc` via direct `tarjanPopArrs` carving.
2. `kissat_determine_representatives` via `tarjanExtra` (`denseExtraFrame` + `TarjanHdrEq`).
3. `kissat_substitute_eliminate_vars` via `elimExtra` (`denseExtraFrame`).
4. `kissat_substitute_binaries` and `kissat_substitute_clauses` via `rewriteExtra`.
5. `kissat_substitute` via `substExtra` (`denseExtraFrame`) and abstract `SubstShimHFr` /
   `SubstShimExtRel`.

Zero section-wide public blocks, zero `*_wp` public names, zero direct witness-record constructions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Substitute.Shim

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense.Shim
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Substitute

/-! ## 1. Common Header, Array & Invariant Bridge Helpers -/

private theorem substHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (hext : s.scratch.extend_len ≤ c.extend_cap) :
    SubstHdrBounds (toFullHdr c s) :=
  have hcap := hdr_cap_toNat_eqs c s
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hexl := hdr_extend_len_toNat hext
  { dense := denseHdrBounds_of_legacy hlen
    caps := denseM6CapBounds_of_legacy c s
    tmp_len_le := by rw [hcur.2.2.2.2.2.1, hcap.1]; exact hlen.core_ok.tmp_len_le
    min_clr_len_le := by rw [hcur.2.2.2.2.2.2, hcap.1]; exact hlen.core_ok.min_clr_len_le
    extend_cap_lt := by rw [hcap.2.2.2.2.2.2.1]; exact c.hext
    extend_len_le := by rw [hexl, hcap.2.2.2.2.2.2.1]; exact hext }

private theorem coreWitness_of_arrEq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {as : List ArrayFieldTag} {c : FullCfg} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hsub : (densePropArrs ++ [.frame_trail]) ⊆ as) (hh : toFullHdr c s = h)
    (harr : ∀ a ∈ as, (toArrVals s) a = vs a) (hcw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  subst hh
  exact Proof.Dense.Shim.coreWitnessInv_congr_vals
    (harr .values (hsub (by decide))) (harr .level (hsub (by decide)))
    (harr .reason (hsub (by decide))) (harr .trail (hsub (by decide)))
    (harr .trail_pos (hsub (by decide))) (harr .frame_trail (hsub (by decide)))
    (harr .watch_vec (hsub (by decide))) (harr .arena (hsub (by decide)))
    (harr .watch_stk (hsub (by decide))) hcw

private theorem litMarkZero_of_legacy {c : FullCfg} {s : FullState}
    (hlm : FullLitMarksClear c s) : LitMarkZero (toFullHdr c s) (toArrVals s).lit_mark := by
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars := (hdr_cap_toNat_eqs c s).1
  exact fun l hl => hlm.2 l (hmv ▸ hl)

private theorem litMarkZero_to_legacy {c : FullCfg} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h) (hlm_eq : s.core.lit_mark = vs.lit_mark)
    (hmrk : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8) (hz : LitMarkZero h vs.lit_mark) :
    FullLitMarksClear c s := by
  subst hh
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars := (hdr_cap_toNat_eqs c s).1
  exact ⟨hmrk, fun l hl => by rw [hlm_eq]; exact hz l (hmv ▸ hl)⟩

private theorem reprEquiv_of_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hr : FullReprEquiv F_cur s) :
    ReprEquiv F_cur (toFullHdr c s).cur_vars.toNat (toArrVals s).repr := by
  rw [(hdr_cur_toNat_eqs c s hlen).1]; exact hr

private theorem reprEquiv_to_legacy {c : FullCfg} {F_cur : List (List Nat)} {s : FullState}
    {h : FullHdr} {vs : ArrVals} (hh : toFullHdr c s = h) (hlen : s.LengthsOk c)
    (hr_eq : s.core.repr = vs.repr) (hr : ReprEquiv F_cur h.cur_vars.toNat vs.repr) :
    FullReprEquiv F_cur s := by
  subst hh
  have hcv := (hdr_cur_toNat_eqs c s hlen).1
  intro l hl; rw [hr_eq]; simpa only [hcv] using hr l (hcv.symm ▸ hl)

private theorem substSparseInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hsp : FullSparseInvW c F0 F_cur s) :
    SubstSparseInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  obtain ⟨hlen, hw, hlm, hand, hext, hdm⟩ := hsp
  have hcur := hdr_cur_toNat_eqs c s hlen
  exact
    { witness := coreWitnessInv_of_legacy hlen hw
      lit_mark_zero := litMarkZero_of_legacy hlm
      arena_nodup := by rw [hcur.2.1]; exact arenaVarsNodup_of_legacy hand
      last_learned := by rw [hcur.2.1]; exact lastLearnedWf_of_legacy hext.1
      dense_zero := by simp [toFullHdr, hdm] }

private theorem coreWitnessInv_set_oom {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {oom0 : BitVec 64} (hcw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur (h.set_oom oom0) vs :=
  { ext_sound := hcw.ext_sound, inconsistent_sound := hcw.inconsistent_sound
    arena := hcw.arena, watches := hcw.watches, cur_level_le := hcw.cur_level_le
    trail_lits_lt := hcw.trail_lits_lt, trail_vars_nodup := hcw.trail_vars_nodup
    vals_domain := hcw.vals_domain, vals_true_iff := hcw.vals_true_iff
    vals_false_iff := hcw.vals_false_iff, lvl_le := hcw.lvl_le
    dec_earliest := hcw.dec_earliest, levels_inhabited := hcw.levels_inhabited
    level0_sound := hcw.level0_sound, trail_pos_inv := hcw.trail_pos_inv
    level0_rsn_none := hcw.level0_rsn_none, frame_trail_lt := hcw.frame_trail_lt
    frame_trail_mono := hcw.frame_trail_mono
    frame_trail_before_lt := hcw.frame_trail_before_lt
    reason_inv := hcw.reason_inv, reason_lit_mem := hcw.reason_lit_mem
    srch_ok := hcw.srch_ok }

private theorem coreWitnessInv_to_legacy_oom {c : FullCfg} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {s : FullState}
    (hlen : s.LengthsOk c) (hcl_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level)
    (hfd : FrameDecOk (toFullHdr c s) s.core.frame_dec)
    (hcw : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s))
    (hwat : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s)) :
    ∃ oom0, (s.core.oom ≠ 0#64 → oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with oom := oom0 } := by
  by_cases hoom : s.core.oom = 0#64
  · refine ⟨1#64, fun hnz => absurd hoom hnz, ?_⟩
    let s1 : FullState := { s with core := { s.core with oom := 1#64 } }
    have hlen1 : s1.LengthsOk c :=
      { core_ok := { hlen.core_ok with cur_vars_ge := hlen.core_ok.cur_vars_ge }
        scratch_ok := hlen.scratch_ok }
    exact coreWitnessInv_to_legacy hlen1 (by simpa [s1, toFullHdr] using hcl_eq)
      (fun L h1 hle => hfd L h1 (by simpa [s1, toFullHdr] using hle))
      (coreWitnessInv_set_oom (oom0 := 1#64) hcw)
      (denseWatchLargeOk_congr hwat rfl rfl rfl rfl rfl rfl rfl)
  · refine ⟨s.core.oom, fun _ => rfl, ?_⟩
    exact coreWitnessInv_to_legacy hlen hcl_eq hfd hcw
      (denseWatchLargeOk_of_oom_nz_set_oom hwat (by simpa [toFullHdr] using hoom))

private theorem substSparseInvW_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h) (hlen : s.LengthsOk c) (hcl_eq : h.cur_level.toNat = s.core.cur_level)
    (hext : s.scratch.extend_len ≤ c.extend_cap)
    (harr : ∀ a ∈ substArrs, (toArrVals s) a = vs a)
    (hmrk : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8)
    (hfd : FrameDecOk h s.core.frame_dec) (hsp : SubstSparseInvW F0 F_cur h vs)
    (hwat : DenseWatchLargeOk h vs) :
    FullSparseInvW c F0 F_cur s := by
  have hcw := coreWitness_of_arrEq (fun a ha => denseUnit_sub_subst (by
    cases a <;> first | decide | exact absurd ha (by decide))) hh harr hsp.witness
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hh]
    exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl (harr .arena (by decide))
      (harr .watch_vec (by decide)) (harr .watch_stk (by decide))
  have hfw := coreWitnessInv_to_legacy hlen (hh ▸ hcl_eq) (hh ▸ hfd) hcw hwat_s
  have hcur := hdr_cur_toNat_eqs c s hlen
  have har : s.core.arena = vs.arena := harr .arena (by decide)
  have hll_eq : s.scratch.last_learned = vs.last_learned := harr .last_learned (by decide)
  have hand : FullArenaVarsNodup s :=
    arenaVarsNodup_to_legacy (by rw [← hcur.2.1, har, hh]; exact hsp.arena_nodup)
  have hll : FullLastLearnedWf s :=
    lastLearnedWf_to_legacy (by rw [← hcur.2.1, har, hll_eq, hh]; exact hsp.last_learned)
  have hdm : s.core.dense_mode = 0#64 := by have := hsp.dense_zero; rw [← hh] at this; exact this
  exact ⟨hlen, hfw, litMarkZero_to_legacy hh (harr .lit_mark (by decide)) hmrk hsp.lit_mark_zero,
    hand, ⟨hll, hext⟩, hdm⟩

private theorem substRewriteInvW_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hsp : FullSparseInvW c F0 F_cur s) (hcl0 : s.core.cur_level = 0) :
    SubstRewriteInvW F0 F_cur (toFullHdr c s) (toArrVals s) := by
  have hspW := substSparseInvW_of_legacy hsp
  exact ⟨⟨hspW.witness, by simp [toFullHdr, hcl0], hspW.arena_nodup, hspW.dense_zero⟩,
    hspW.lit_mark_zero⟩

private theorem substCoreInvW_to_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s0 s : FullState} {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h) (hlen : s.LengthsOk c) (hcl_eq : h.cur_level.toNat = s.core.cur_level)
    (hext : s.scratch.extend_len ≤ c.extend_cap)
    (harr : ∀ a ∈ substElimArrs, (toArrVals s) a = vs a)
    (hclear : FullLitMarksClear c s)
    (hll0 : ∀ i < 8, let cr := s.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s0)
    (hrefs : fullArenaClauseRefs s = fullArenaClauseRefs s0)
    (hcore : SubstCoreInvW F0 F_cur h vs) (hwat : DenseWatchLargeOk h vs) :
    FullSparseInvW c F0 F_cur s ∧ s.core.cur_level = 0 := by
  have hcw := coreWitness_of_arrEq (fun a ha => denseUnit_sub_substElim (by
    cases a <;> first | decide | exact absurd ha (by decide))) hh harr hcore.witness
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hh]
    exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl (harr .arena (by decide))
      (harr .watch_vec (by decide)) (harr .watch_stk (by decide))
  have hfw := coreWitnessInv_to_legacy hlen (hh ▸ hcl_eq)
    (frameDecOk_of_level0 (hh ▸ hcore.cur_level_zero)) hcw hwat_s
  have hcur := hdr_cur_toNat_eqs c s hlen
  have har : s.core.arena = vs.arena := harr .arena (by decide)
  have hand : FullArenaVarsNodup s :=
    arenaVarsNodup_to_legacy (by rw [← hcur.2.1, har, hh]; exact hcore.arena_nodup)
  have hll : FullLastLearnedWf s := fun i hi => by rw [hrefs]; exact hll0 i hi
  have hdm : s.core.dense_mode = 0#64 := by
    have := hcore.dense_zero; rw [← hh] at this; exact this
  have hcl0 : s.core.cur_level = 0 := by rw [← hcl_eq, hcore.cur_level_zero]; rfl
  exact ⟨⟨hlen, hfw, hclear, hand, ⟨hll, hext⟩, hdm⟩, hcl0⟩

private theorem fullMem_of_substMem_exact {c : FullCfg} {as : List ArrayFieldTag}
    (hnd : as.Nodup) {s0 s' : FullState} {h' : FullHdr} {vs' : ArrVals} {R : Mem 64 → Prop}
    {m' : Mem 64} (hh' : toFullHdr c s' = h')
    (hin : ∀ a ∈ as, (toArrVals s') a = vs' a)
    (hout : ∀ a ∉ as, (toArrVals s') a = (toArrVals s0) a)
    (hm' : (SubstMem c.hdr h' as vs' ⋆
      ArrSet (toFullHdr c s0) (denseExtraTags as) (toArrVals s0) ⋆ c.pad ⋆ R) m') :
    (FullMem c s' ⋆ R) m' := by
  rw [fullMem_carve_arrSet c s' as hnd, hh']
  have ha1 : ArrSet h' as (toArrVals s') = ArrSet h' as vs' := ArrSet.congr_vals hin
  have ha2 : ArrSet h' (denseExtraTags as) (toArrVals s') =
      ArrSet (toFullHdr c s0) (denseExtraTags as) (toArrVals s0) := by
    rw [ArrSet.congr_hdr (show (toFullHdr c s0).CfgEq h' by rw [← hh']; rfl)]
    exact ArrSet.congr_vals fun a ha => hout a (by
      simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
  change ((Eq (h'.At c.hdr) ⋆ ArrSet h' as (toArrVals s') ⋆
    ArrSet h' (denseExtraTags as) (toArrVals s') ⋆ c.pad) ⋆ R) m'
  rw [ha1, ha2]
  unfold SubstMem at hm'
  simpa only [sep_assoc] using hm'

private theorem toFullHdr_tarjan_pop_eq (c : FullCfg) (s : FullState)
    (repr' trc' units' : List (BitVec 32)) (k0 : Nat) (inc' res_sz' : BitVec 64) :
    toFullHdr c
      { s with
        core := { s.core with repr := repr', tmp_cnt := k0, inconsistent := inc' }
        scratch := { s.scratch with tarjan_reach := trc', shrink_stk := units',
                                    res_sz := res_sz' } }
      = (((toFullHdr c s).set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz res_sz').set_inconsistent
          inc' := rfl

private theorem toFullHdr_tarjan_scc_eq (c : FullCfg) (s : FullState)
    (repr' tmk' trc' ws1' ws2' wsort' sstk' : List (BitVec 32)) (tc' inc' rsz' : BitVec 64) :
    toFullHdr c
      { s with
        core := { s.core with repr := repr', tmp_cnt := tc'.toNat, inconsistent := inc' }
        scratch := { s.scratch with tarjan_mark := tmk', tarjan_reach := trc', work_stk1 := ws1',
                                    work_stk2 := ws2', wsort := wsort', shrink_stk := sstk',
                                    res_sz := rsz' } }
      = (((toFullHdr c s).set_tmp_cnt tc').set_inconsistent inc').set_res_sz rsz' := by
  have hbv : BitVec.ofNat 64 tc'.toNat = tc' := by simp [BitVec.ofNat_toNat]
  simp only [toFullHdr, FullHdr.set_tmp_cnt, FullHdr.set_inconsistent, FullHdr.set_res_sz, hbv]

private theorem tarjanHdrEq_trans {h0 h1 h2 : FullHdr}
    (h01 : TarjanHdrEq h0 h1) (h12 : TarjanHdrEq h1 h2) : TarjanHdrEq h0 h2 := by
  unfold TarjanHdrEq at h01 h12 ⊢
  rw [h12, h01]; cases h0; rfl

private theorem tarjanHdrEq_symm {h1 h2 : FullHdr} (h12 : TarjanHdrEq h1 h2) :
    TarjanHdrEq h2 h1 := by
  unfold TarjanHdrEq at h12 ⊢
  rw [h12]; cases h1; rfl

/-! ## 2. Row 0 Bridge: `kissat_tarjan_pop_scc` -/

private theorem kissat_tarjan_pop_scc_impl (Γ : Env) :
    Spec.fullTarjanPopSccSpec.Le (Func.wp Γ Src.Substitute.kissat_tarjan_pop_scc_body) := by
  rintro ⟨hp, root_lit, lit, mark_root, ⟨⟩⟩ m Q X
    ⟨c, F0, F_cur, s, k0, R, rfl, hlen, hw, hinc0, hrt, hlt, htc, hrsz, hk0, hwk0, hlast,
     hscc_lt, hscc_eq, hpr, hus, hmr, hm, hQ⟩
  have hcap := hdr_cap_toNat_eqs c s
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcv_le := hlen.core_ok.cur_vars_le
  have htc_bv : (toFullHdr c s).tmp_cnt.toNat = s.core.tmp_cnt :=
    ofNat64_toNat_of_lt (by omega)
  have hm_carve : (SubstMem c.hdr (toFullHdr c s) tarjanPopArrs (toArrVals s) ⋆
      (ArrSet (toFullHdr c s) (denseExtraTags tarjanPopArrs) (toArrVals s) ⋆ c.pad ⋆ R)) m := by
    rw [fullMem_carve_arrSet c s tarjanPopArrs tarjanPopArrs_nodup] at hm
    unfold SubstMem denseExtraTags; simpa only [sep_assoc] using hm
  refine kissat_tarjan_pop_scc_wp Γ (c.hdr, root_lit, lit, mark_root, ()) m Q X
    ⟨F_cur, toFullHdr c s, toArrVals s, k0,
     ArrSet (toFullHdr c s) (denseExtraTags tarjanPopArrs) (toArrVals s) ⋆ c.pad ⋆ R,
     by rw [hcap.1]; exact c.hmaxv, by rw [hcur.1, hcap.1]; exact hcv_le,
     arrLensOk_of_legacy hlen (by decide), hinc0, by rw [hcur.1]; exact hrt,
     by rw [hcur.1]; exact hlt, by rw [htc_bv, hcur.1]; exact htc, by rw [hcap.1]; exact hrsz,
     by rw [htc_bv]; exact hk0, hwk0, fun j h1 h2 => hlast j h1 (htc_bv ▸ h2),
     fun j hj => by rw [hcur.1]; exact hscc_lt j (htc_bv ▸ hj),
     fun j h1 h2 => hscc_eq j h1 (htc_bv ▸ h2), by rw [hcur.1]; exact hpr,
     by rw [hcur.1]; exact hus, by rw [hcur.1, htc_bv]; exact hmr, hm_carve, ?_⟩
  intro failed' inc' res_sz' repr' trc' units' m' h' vs' hrp' htr' hun' hrsz' hpr' hus' hincd
    hincu heff hm'
  let s' : FullState :=
    { s with
      core := { s.core with repr := repr', tmp_cnt := k0, inconsistent := inc' }
      scratch := { s.scratch with tarjan_reach := trc', shrink_stk := units', res_sz := res_sz' } }
  have hh' : toFullHdr c s' = h' :=
    toFullHdr_tarjan_pop_eq c s repr' trc' units' k0 inc' res_sz'
  have hlen' : s'.LengthsOk c :=
    ⟨{ hlen.core_ok with repr_len := hrp'.trans (by rw [hcap.1]) },
     { hlen.scratch_ok with
       tarjan_reach_len := htr'.trans (by rw [hcap.1])
       shrink_stk_len := hun'.trans hcap.1 }⟩
  have hcw0 := coreWitnessInv_of_legacy hlen hw
  have hcw' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') :=
    coreWitnessInv_congr_hdr (h₁ := (toFullHdr c s).set_inconsistent inc') (h₂ := toFullHdr c s')
      rfl rfl rfl rfl rfl rfl rfl
      (Proof.Dense.Shim.coreWitnessInv_congr_vals (vs₁ := toArrVals s) (vs₂ := toArrVals s')
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (coreWitnessInv_set_inconsistent hcw0 hincu))
  have hcl' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by
    change (toFullHdr c s).cur_level.toNat = s.core.cur_level
    exact hdr_cur_level_toNat hlen hw.cur_level_le
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec := by
    change FrameDecOk (toFullHdr c s) s.core.frame_dec
    exact frameDecOk_of_legacy hlen hw
  have hwat' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') :=
    denseWatchLargeOk_congr (denseWatchLargeOk_of_legacy hlen hw.bcp_ok) rfl rfl rfl rfl rfl rfl rfl
  have hw' := coreWitnessInv_to_legacy hlen' hcl' hfd' hcw' hwat'
  have hm_out : (FullMem c s' ⋆ R) m' :=
    fullMem_of_substMem_exact (s0 := s) (vs' := vs') tarjanPopArrs_nodup hh'
      (fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide))
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha)
      (by framecalc using hm')
  exact hQ failed' s' m' rfl rfl hlen' hw' (by rw [← hcap.1]; exact hrsz')
    (by change PartialReprInv F_cur s.core.cur_vars repr'; rw [← hcur.1]; exact hpr')
    (by change UnitsSoundInv F_cur s.core.cur_vars units' res_sz'.toNat; rw [← hcur.1]; exact hus')
    hincd hincu
    (fun h0 => by
      have he := heff h0
      simp only [hcur.1, htc_bv] at he
      exact he) hm_out

/-! ## 3. Row 1 Bridge: `kissat_determine_representatives` -/

private def tarjanPEx (c : FullCfg) (s0 s_ex : FullState) (h : FullHdr) : Prop :=
  s_ex = s0 ∧ TarjanHdrEq (toFullHdr c s0) h

private abbrev tarjanExtra (c : FullCfg) (s0 : FullState) : SubstExtraFrame :=
  denseExtraFrame c tarjanSccArrs (tarjanPEx c s0)

private theorem tarjanExtra_ok (c : FullCfg) (s0 : FullState) :
    TarjanExtraFrameOk (tarjanExtra c s0) := fun _ _ _ heq =>
  denseExtraFrame_congr (tarjanHdrEq_denseFrame heq) fun _ =>
    ⟨fun ⟨hs, ht⟩ => ⟨hs, tarjanHdrEq_trans ht heq⟩,
     fun ⟨hs, ht⟩ => ⟨hs, tarjanHdrEq_trans ht (tarjanHdrEq_symm heq)⟩⟩

private abbrev tarjanPw (F_cur0 : List (List Nat)) (s0 : FullState)
    (F_cur : List (List Nat)) (wv ws : List (BitVec 32)) : Prop :=
  F_cur = F_cur0 ∧ wv = s0.core.wvec ∧ ws = s0.core.wstk

private theorem adapt_tarjanPopScc {Γ : Env} (c : FullCfg) (F0 : CNF Nat)
    (F_cur0 : List (List Nat)) (s0 : FullState)
    (hsp0 : FullSparseInvW c F0 F_cur0 s0) (hcl0 : s0.core.cur_level = 0)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" Spec.fullTarjanPopSccSpec) :
    Γ.Has "kissat_tarjan_pop_scc"
      (tarjanPopSccSpecWith (tarjanExtra c s0) (tarjanPw F_cur0 s0)) := by
  rintro ⟨hp, root_lit, lit, mark_root, ⟨⟩⟩ m Q X
    ⟨F_cur, h, vs, k0, R, hb, hlen, ⟨rfl, hwv_eq, hws_eq⟩, hinc0, hrt, hlt, htc, hrsz, hk0, hwk0,
     hlast, hscc_lt, hscc_eq, hpr, hus, hmr, hm, hQ⟩
  rw [sep_assoc] at hm
  rw [sep_iff] at hm; rcases hm with ⟨m1, m23, hu1, hd1, hm1, hm23⟩
  rw [sep_iff] at hm23; rcases hm23 with ⟨m2, m3, hu2, hd2, hm2, hm3⟩
  rcases hm2 with ⟨s_ex, rfl, _, _, _, _, _, ⟨hs_ex, hteq⟩, hm_ex⟩
  rw [hs_ex] at hm_ex
  have hcap0 := hdr_cap_toNat_eqs c s0
  have hcur0 := hdr_cur_toNat_eqs c s0 hsp0.1
  let s : FullState :=
    { s0 with
      core := { s0.core with flags := vs.flags, wvec := vs.watch_vec, repr := vs.repr,
                             wstk := vs.watch_stk, tmp_cnt := h.tmp_cnt.toNat,
                             inconsistent := h.inconsistent }
      scratch := { s0.scratch with shrink_stk := vs.shrink_stk, wsort := vs.wsort,
                                   work_stk1 := vs.work_stk1, work_stk2 := vs.work_stk2,
                                   tarjan_mark := vs.tarjan_mark, tarjan_reach := vs.tarjan_reach,
                                   res_sz := h.res_sz } }
  have hfr0 : DenseHdrFrame (toFullHdr c s0) h := tarjanHdrEq_denseFrame hteq
  have hmv_eq : h.max_vars.toNat = c.max_vars := by
    have h1 : h.max_vars = (toFullHdr c s0).max_vars := congrArg FullHdrCfg.max_vars hfr0.cfg
    rw [h1]; exact hcap0.1
  have hwc_eq : h.wcap.toNat = c.wcap := by
    have h1 : h.wcap = (toFullHdr c s0).wcap := congrArg FullHdrCfg.wcap hfr0.cfg
    rw [h1]; exact hcap0.2.2.1
  have hcv_eq : h.cur_vars.toNat = s0.core.cur_vars := by
    rw [hfr0.cur_vars]; exact hcur0.1
  have hh_s : toFullHdr c s = h := by
    have hbv : BitVec.ofNat 64 h.tmp_cnt.toNat = h.tmp_cnt := by simp [BitVec.ofNat_toNat]
    have h1 : toFullHdr c s =
        (((toFullHdr c s0).set_tmp_cnt h.tmp_cnt).set_inconsistent h.inconsistent).set_res_sz
          h.res_sz := by
      simp only [s, toFullHdr, FullHdr.set_tmp_cnt, FullHdr.set_inconsistent, FullHdr.set_res_sz,
        hbv]
    exact h1.trans hteq.symm
  have hlen_s : s.LengthsOk c :=
    ⟨{ hsp0.1.core_ok with
       flags_len := (hlen .flags (by decide)).trans hmv_eq
       wvec_len := (hlen .watch_vec (by decide)).trans (by simp [expectedArrLen, hmv_eq])
       repr_len := (hlen .repr (by decide)).trans (by simp [expectedArrLen, hmv_eq])
       wstk_len_arr := (hlen .watch_stk (by decide)).trans hwc_eq },
     { hsp0.1.scratch_ok with
       shrink_stk_len := (hlen .shrink_stk (by decide)).trans hmv_eq
       wsort_len := (hlen .wsort (by decide)).trans (by simp [expectedArrLen, hmv_eq])
       work_stk1_len := (hlen .work_stk1 (by decide)).trans (by simp [expectedArrLen, hmv_eq])
       work_stk2_len := (hlen .work_stk2 (by decide)).trans (by simp [expectedArrLen, hmv_eq])
       tarjan_mark_len := (hlen .tarjan_mark (by decide)).trans (by simp [expectedArrLen, hmv_eq])
       tarjan_reach_len := (hlen .tarjan_reach (by decide)).trans
         (by simp [expectedArrLen, hmv_eq]) }⟩
  have hcw_s : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) :=
    coreWitnessInv_congr_hdr (h₁ := (toFullHdr c s0).set_inconsistent h.inconsistent)
      (h₂ := toFullHdr c s) rfl rfl rfl rfl rfl rfl rfl
      (Proof.Dense.Shim.coreWitnessInv_congr_vals (vs₁ := toArrVals s0) (vs₂ := toArrVals s)
        rfl rfl rfl rfl rfl rfl hwv_eq rfl hws_eq
        (coreWitnessInv_set_inconsistent (coreWitnessInv_of_legacy hsp0.1 hsp0.2.1)
          (fun hne => absurd hinc0 hne)))
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) :=
    denseWatchLargeOk_congr (denseWatchLargeOk_of_legacy hsp0.1 hsp0.2.1.bcp_ok)
      rfl rfl rfl rfl rfl hwv_eq hws_eq
  have hw_s := coreWitnessInv_to_legacy hlen_s (by simp [s, toFullHdr, hcl0])
    (frameDecOk_of_level0 (by simp [s, toFullHdr, hcl0])) hcw_s hwat_s
  have hm_full : (FullMem c s ⋆ R) m := by
    refine fullMem_of_substMem_exact (s0 := s0) (vs' := vs) tarjanSccArrs_nodup hh_s
      (fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide))
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    have h123 : (SubstMem c.hdr h tarjanSccArrs vs ⋆
        ((ArrSet h (denseExtraTags tarjanSccArrs) (toArrVals s0) ⋆ c.pad) ⋆ R)) m :=
      sep_iff.mpr ⟨m1, m23, hu1, hd1, hm1, sep_iff.mpr ⟨m2, m3, hu2, hd2, hm_ex, hm3⟩⟩
    rw [← ArrSet.congr_hdr hfr0.cfg] at h123
    simpa only [sep_assoc] using h123
  refine hPop (c.hdr, root_lit, lit, mark_root, ()) m Q X
    ⟨c, F0, F_cur, s, k0, R, rfl, hlen_s, hw_s, hinc0, by rwa [← hcv_eq], by rwa [← hcv_eq],
     by rwa [← hcv_eq], by rwa [← hmv_eq], hk0, hwk0, hlast,
     fun j hj => by rw [← hcv_eq]; exact hscc_lt j hj, hscc_eq,
     by change PartialReprInv F_cur s0.core.cur_vars vs.repr; rw [← hcv_eq]; exact hpr,
     by change UnitsSoundInv F_cur s0.core.cur_vars vs.shrink_stk h.res_sz.toNat;
        rw [← hcv_eq]; exact hus,
     by rw [← hcv_eq]; exact hmr, hm_full, ?_⟩
  intro failed' s' m' hag htc' hlen' _ hrsz' hpr' hus' hincd hincu heff hm'
  have hs'_eq :
      s' =
        { s with
          core := { s.core with repr := s'.core.repr, tmp_cnt := k0,
                                inconsistent := s'.core.inconsistent }
          scratch := { s.scratch with tarjan_reach := s'.scratch.tarjan_reach,
                                      shrink_stk := s'.scratch.shrink_stk,
                                      res_sz := s'.scratch.res_sz } } := by
    have hmask : ∀ a b : FullState, fullPopSccMask a = fullPopSccMask b →
        b.core.tmp_cnt = k0 →
        b = { a with
              core := { a.core with repr := b.core.repr, tmp_cnt := k0,
                                    inconsistent := b.core.inconsistent }
              scratch := { a.scratch with tarjan_reach := b.scratch.tarjan_reach,
                                          shrink_stk := b.scratch.shrink_stk,
                                          res_sz := b.scratch.res_sz } } := by
      rintro ⟨⟨⟩, ⟨⟩⟩ ⟨⟨⟩, ⟨⟩⟩ h1 h2
      simp only [fullPopSccMask] at h1
      cases h1; dsimp only at h2; subst h2; rfl
    exact hmask s s' hag.symm htc'
  let h' := ((h.set_tmp_cnt (BitVec.ofNat 64 k0)).set_res_sz s'.scratch.res_sz).set_inconsistent
    s'.core.inconsistent
  let vs' := { vs with repr := s'.core.repr, tarjan_reach := s'.scratch.tarjan_reach,
                       shrink_stk := s'.scratch.shrink_stk }
  have hh' : toFullHdr c s' = h' := by
    rw [hs'_eq, toFullHdr_tarjan_pop_eq, hh_s]
  have hteq' : TarjanHdrEq (toFullHdr c s0) h' :=
    tarjanHdrEq_set_inconsistent (tarjanHdrEq_set_res_sz (tarjanHdrEq_set_tmp_cnt hteq _) _) _
  have hm_open : (SubstMem c.hdr h' tarjanSccArrs vs' ⋆ tarjanExtra c s0 c.hdr h' ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s' tarjanSccArrs tarjanSccArrs_nodup, hh'] at hm'
    have hin' : ∀ a ∈ tarjanSccArrs, (toArrVals s') a = vs' a := fun a ha => by
      rw [hs'_eq]; cases a <;> first | rfl | exact absurd ha (by decide)
    have hout' : ∀ a ∉ tarjanSccArrs, (toArrVals s') a = (toArrVals s0) a := fun a ha => by
      rw [hs'_eq]; cases a <;> first | rfl | exact absurd (by decide) ha
    have ha1 : ArrSet h' tarjanSccArrs (toArrVals s') = ArrSet h' tarjanSccArrs vs' :=
      ArrSet.congr_vals hin'
    have ha2 : ArrSet h' (denseExtraTags tarjanSccArrs) (toArrVals s') =
        ArrSet h' (denseExtraTags tarjanSccArrs) (toArrVals s0) :=
      ArrSet.congr_vals fun a ha => hout' a (by
        simp only [denseExtraTags, List.mem_filter, decide_eq_true_eq] at ha; exact ha.2)
    have hfr' := tarjanHdrEq_denseFrame hteq'
    have hm1 : ((Eq (h'.At c.hdr) ⋆ ArrSet h' tarjanSccArrs vs') ⋆
        (ArrSet h' (denseExtraTags tarjanSccArrs) (toArrVals s0) ⋆ c.pad) ⋆ R) m' := by
      have hm0 : ((Eq (h'.At c.hdr) ⋆ ArrSet h' tarjanSccArrs (toArrVals s')) ⋆
          (ArrSet h' (denseExtraTags tarjanSccArrs) (toArrVals s') ⋆ c.pad) ⋆ R) m' := by
        simpa only [denseExtraTags, sep_assoc] using hm'
      rwa [ha1, ha2] at hm0
    unfold SubstMem tarjanExtra denseExtraFrame
    exact sep_mono_mid (fun _ h2 =>
      ⟨s0, rfl, hfr'.cfg, hsp0.1,
       by rw [hfr'.tmp_len, hcur0.2.2.2.2.2.1]; exact hsp0.1.core_ok.tmp_len_le,
       by rw [hfr'.min_clr_len, hcur0.2.2.2.2.2.2]; exact hsp0.1.core_ok.min_clr_len_le,
       by rw [hfr'.extend_len, hdr_extend_len_toNat hsp0.2.2.2.2.1.2]; exact hsp0.2.2.2.2.1.2,
       ⟨rfl, hteq'⟩, h2⟩) hm1
  have hcv_s' : s'.core.cur_vars = s0.core.cur_vars := by rw [hs'_eq]
  exact hQ failed' s'.core.inconsistent s'.scratch.res_sz s'.core.repr s'.scratch.tarjan_reach
    s'.scratch.shrink_stk m' (hlen'.core_ok.repr_len.trans (by rw [hmv_eq]))
    (hlen'.scratch_ok.tarjan_reach_len.trans (by rw [hmv_eq]))
    (hlen'.scratch_ok.shrink_stk_len.trans hmv_eq.symm)
    (by rw [hmv_eq]; exact hrsz') (by rw [hcv_eq, ← hcv_s']; exact hpr')
    (by rw [hcv_eq, ← hcv_s']; exact hus')
    hincd hincu
    (fun h0 => by
      have he := heff h0
      rw [← hcv_eq] at he
      exact he) hm_open

private theorem kissat_determine_representatives_impl (Γ : Env)
    (hPop : Γ.Has "kissat_tarjan_pop_scc" Spec.fullTarjanPopSccSpec) :
    Spec.fullTarjanSccSpec.Le
      (Func.wp Γ Src.Substitute.kissat_determine_representatives_body) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hsp, hcl0, hm, hQ⟩
  have hcap := hdr_cap_toNat_eqs c s
  have hcur := hdr_cur_toNat_eqs c s hsp.1
  have hcw := coreWitnessInv_of_legacy hsp.1 hsp.2.1
  have hwat : WatchesInv F_cur (toFullHdr c s).cur_vars.toNat (toFullHdr c s).arena_len.toNat
      (toFullHdr c s).wlen.toNat (toArrVals s).arena (toArrVals s).watch_vec
      (toArrVals s).watch_stk := by
    have hw := hcw.watches
    unfold Spec.Dense.ModeWatchesInv at hw
    rw [show (toFullHdr c s).dense_mode = 0#64 from hsp.2.2.2.2.2] at hw
    simpa only [↓reduceIte] using hw
  have hm_open : (SubstMem c.hdr (toFullHdr c s) tarjanSccArrs (toArrVals s) ⋆
      tarjanExtra c s c.hdr (toFullHdr c s) ⋆ R) m := by
    have h0 := open_dense (P_ex := tarjanPEx c s) tarjanSccArrs_nodup hsp.1 hsp.2.2.2.2.1.2
      ⟨rfl, tarjanHdrEq_refl _⟩ hm
    unfold SubstMem tarjanExtra; simpa only [sep_assoc] using h0
  refine kissat_determine_representatives_wp_framed Γ (tarjanExtra c s) (tarjanPw F_cur s)
    (tarjanExtra_ok c s) (adapt_tarjanPopScc c F0 F_cur s hsp hcl0 hPop) (c.hdr, ()) m Q X
    ⟨F_cur, toFullHdr c s, (toArrVals s).arena, toArrVals s, R,
     denseHdrBounds_of_legacy hsp.1, arrLensOk_of_legacy hsp.1 (by decide), ⟨rfl, rfl, rfl⟩,
     hwat, hcw.inconsistent_sound, hm_open, ?_⟩
  intro r tc' inc' rsz' repr' tmk' trc' ws1' ws2' wsort' sstk' m' h' vs' hl' _ hr_le hincu hus
    hrep _ hm'
  let s' : FullState :=
    { s with
      core := { s.core with repr := repr', tmp_cnt := tc'.toNat, inconsistent := inc' }
      scratch := { s.scratch with tarjan_mark := tmk', tarjan_reach := trc', work_stk1 := ws1',
                                  work_stk2 := ws2', wsort := wsort', shrink_stk := sstk',
                                  res_sz := rsz' } }
  have hh' : toFullHdr c s' = h' :=
    toFullHdr_tarjan_scc_eq c s repr' tmk' trc' ws1' ws2' wsort' sstk' tc' inc' rsz'
  have hmv' : h'.max_vars.toNat = c.max_vars := hcap.1
  have hlen' : s'.LengthsOk c :=
    ⟨{ hsp.1.core_ok with
       repr_len := (hl' .repr (by decide)).trans (by simp [expectedArrLen, hmv']) },
     { hsp.1.scratch_ok with
       tarjan_mark_len := (hl' .tarjan_mark (by decide)).trans (by simp [expectedArrLen, hmv'])
       tarjan_reach_len := (hl' .tarjan_reach (by decide)).trans (by simp [expectedArrLen, hmv'])
       work_stk1_len := (hl' .work_stk1 (by decide)).trans (by simp [expectedArrLen, hmv'])
       work_stk2_len := (hl' .work_stk2 (by decide)).trans (by simp [expectedArrLen, hmv'])
       wsort_len := (hl' .wsort (by decide)).trans (by simp [expectedArrLen, hmv'])
       shrink_stk_len := (hl' .shrink_stk (by decide)).trans hmv' }⟩
  have hcw' : CoreWitnessInv F0 F_cur (toFullHdr c s') (toArrVals s') :=
    coreWitnessInv_congr_hdr (h₁ := (toFullHdr c s).set_inconsistent inc') (h₂ := toFullHdr c s')
      rfl rfl rfl rfl rfl rfl rfl
      (Proof.Dense.Shim.coreWitnessInv_congr_vals (vs₁ := toArrVals s) (vs₂ := toArrVals s')
        rfl rfl rfl rfl rfl rfl rfl rfl rfl (coreWitnessInv_set_inconsistent hcw hincu))
  have hwat' : DenseWatchLargeOk (toFullHdr c s') (toArrVals s') :=
    denseWatchLargeOk_congr (denseWatchLargeOk_of_legacy hsp.1 hsp.2.1.bcp_ok)
      rfl rfl rfl rfl rfl rfl rfl
  have hw' := coreWitnessInv_to_legacy hlen' (by simp [s', toFullHdr, hcl0])
    (frameDecOk_of_level0 (by simp [s', toFullHdr, hcl0])) hcw' hwat'
  have hsp' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw', hsp.2.2.1, hsp.2.2.2.1, hsp.2.2.2.2.1, hsp.2.2.2.2.2⟩
  rw [sep_assoc] at hm'
  rw [sep_iff] at hm'; rcases hm' with ⟨m1, m23, hu1, hd1, hm1, hm23⟩
  rw [sep_iff] at hm23; rcases hm23 with ⟨m2, m3, hu2, hd2, hm2, hm3⟩
  rcases hm2 with ⟨s_ex, _, _, _, _, _, _, ⟨hs_ex, hteq'⟩, hm_ex⟩
  rw [hs_ex] at hm_ex
  have hm_out : (FullMem c s' ⋆ R) m' := by
    refine fullMem_of_substMem_exact (s0 := s) (vs' := vs') tarjanSccArrs_nodup hh'
      (fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide))
      (fun a ha => by cases a <;> first | rfl | exact absurd (by decide) ha) ?_
    have h123 : (SubstMem c.hdr h' tarjanSccArrs vs' ⋆
        ((ArrSet h' (denseExtraTags tarjanSccArrs) (toArrVals s) ⋆ c.pad) ⋆ R)) m' :=
      sep_iff.mpr ⟨m1, m23, hu1, hd1, hm1, sep_iff.mpr ⟨m2, m3, hu2, hd2, hm_ex, hm3⟩⟩
    rw [← ArrSet.congr_hdr (tarjanHdrEq_denseFrame hteq').cfg] at h123
    simpa only [sep_assoc] using h123
  exact hQ r repr' tc'.toNat inc' tmk' trc' ws1' ws2' wsort' sstk' rsz' m' hsp'
    (by rw [← hcap.1]; exact hr_le) (by rw [← hcur.1]; exact hus)
    (fun h0 => by
      have hr := hrep h0
      intro l hl; simpa only [s', hcur.1] using hr l (hcur.1.symm ▸ hl)) hm_out

/-! ## 4. Shared Callee Adapters for Rows 2, 3, 4 & 5 -/

private def ElimPEx (c : FullCfg) (s0 s_ex : FullState) (_ : FullHdr) : Prop :=
  FullM6HdrCfgOk c ∧ FullLitMarksClear c s_ex ∧
  ∀ i < 8, let cr := s_ex.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
    cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s0

private abbrev elimExtra (c : FullCfg) (s0 : FullState) : SubstExtraFrame :=
  denseExtraFrame c substElimArrs (ElimPEx c s0)

private theorem elimExtra_ok (c : FullCfg) (s0 : FullState) :
    SubstExtraFrameOk (elimExtra c s0) :=
  fun _ _ _ hfr => denseExtraFrame_congr hfr fun _ => Iff.rfl

private def RewritePEx (c : FullCfg) (s0 s_ex : FullState) (_ : FullHdr) : Prop :=
  (∀ v < c.max_vars, s_ex.core.mrk[v]?.getD 0#8 = 0#8) ∧
  ∀ i < 8, let cr := s_ex.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
    cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s0

private abbrev rewriteExtra (c : FullCfg) (as : List ArrayFieldTag) (s0 : FullState) :
    SubstExtraFrame :=
  denseExtraFrame c as (RewritePEx c s0)

private theorem rewriteExtra_ok (c : FullCfg) (as : List ArrayFieldTag) (s0 : FullState) :
    SubstExtraFrameOk (rewriteExtra c as s0) :=
  fun _ _ _ hfr => denseExtraFrame_congr hfr fun _ => Iff.rfl

private def SubstPEx (c : FullCfg) (s_ex : FullState) (h : FullHdr) : Prop :=
  FullM6HdrCfgOk c ∧ (∀ v < c.max_vars, s_ex.core.mrk[v]?.getD 0#8 = 0#8) ∧
  FrameDecOk h s_ex.core.frame_dec

private abbrev substExtra (c : FullCfg) : SubstExtraFrame :=
  denseExtraFrame c substArrs (SubstPEx c)

private theorem adapt_arenaNext {Γ : Env} (c : FullCfg) (as : List ArrayFieldTag)
    (hnd : as.Nodup) (hmin : .min_stk ∉ as) (har : .arena ∈ as)
    (P_ex : FullState → FullHdr → Prop)
    (hAn : Γ.Has "kissat_arena_next" fullArenaNextSpec) :
    Γ.Has "kissat_arena_next" (arenaNextSpecWith as (denseExtraFrame c as P_ex)) := by
  rintro ⟨hp, cref, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  unfold SubstMem at hm
  obtain ⟨_, s, rfl, _, _, _, hlen_s, _, hin, _, _, hal_s, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, hm_f⟩ := reconstruct_dense hnd hmin hb hlen (by simpa only [sep_assoc] using hm)
  refine hAn (c.hdr, cref, ()) m Q X ⟨c, s, R, rfl, hlen_s, hm_f, ?_⟩
  have har_s : s.core.arena = vs.arena := hin .arena har
  rw [← arenaNextOff_eq_legacy, har_s, hal_s]; exact hQ

private theorem adapt_assignUnit {Γ : Env} (c : FullCfg) (as : List ArrayFieldTag)
    (hnd : as.Nodup) (hmin : .min_stk ∉ as) (hsub : denseUnitArrs ⊆ as)
    (P_ex : FullState → FullHdr → Prop)
    (hP_pres : ∀ s_ex s s' : FullState,
      (∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a) →
      s'.core.mrk = s.core.mrk → s'.core.lit_mark = s.core.lit_mark →
      s'.scratch.last_learned = s.scratch.last_learned →
      P_ex s_ex (toFullHdr c s) → P_ex s' (toFullHdr c s'))
    (hAu : Γ.Has "kissat_assign_unit" fullAddUnitSpec) :
    Γ.Has "kissat_assign_unit" (assignUnitSpecWith as (denseExtraFrame c as P_ex)) := by
  rintro ⟨hp, lit, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hwat_so, hl0, hdm, hent, hm, hQ⟩
  unfold SubstMem at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, hcv_s, _, _, _, _, _, _, hcl_s, _,
    hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense hnd hmin hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hcw_s := coreWitness_of_arrEq (fun x hx => hsub (by
    cases x <;> first | decide | exact absurd hx (by decide))) hhdr hin hw
  have hwat_so_s : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) := by
    rw [← hhdr] at hwat_so
    exact denseWatchLargeOk_congr hwat_so rfl rfl rfl rfl (hin .arena (hsub (by decide)))
      (hin .watch_vec (hsub (by decide))) (hin .watch_stk (hsub (by decide)))
  have hcl_s_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl_s]
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    rw [hhdr]; exact frameDecOk_of_level0 hl0
  obtain ⟨oom0, hoom0_eq, hw0_leg⟩ :=
    coreWitnessInv_to_legacy_oom hlen_s hcl_s_eq hfd_s hcw_s hwat_so_s
  have hoom0_full : (s.core.oom ≠ 0#64 ∨ s.core.cur_level ≠ 0 → oom0 = s.core.oom) ∧
      FullWitnessInv c F0 F_cur { s.core with oom := oom0 } :=
    ⟨fun hor => hoom0_eq (hor.elim id fun hc => by
      have : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
      exact absurd this hc), hw0_leg⟩
  refine hAu (c.hdr, lit, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s, ⟨oom0, hoom0_full⟩,
    fun hlt => hent (by rw [← hcv_s]; exact hlt), hm_f, ?_⟩
  intro ok vals' flags' lvl' rsns' trl' tp' te' prop' cl' unass' unfl' inc'
    phases' ta' ba' pt' pb' hp' ps' hl' qsi' qss' m' s'_let hlen' ⟨oom0', _, hw0'⟩ hfw_fn
    hcl0' hfail _ hm'
  let s' : FullState :=
    { s with
      core := { s.core with vals := vals', flags := flags', lvl := lvl', rsns := rsns',
                            trl := trl', trail_pos := tp', trail_end := te', propagated := prop',
                            cur_level := cl', unassigned := unass', unflushed := unfl',
                            inconsistent := inc' }
      scratch := { s.scratch with phases := phases', target_assigned := ta',
                                  best_assigned := ba', phases_target := pt', phases_best := pb',
                                  heap := hp', pos := ps', heap_len := hl', q_search_idx := qsi',
                                  q_search_stamp := qss' } }
  have hfr : DenseHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hP' : P_ex s' (toFullHdr c s') := hP_pres s_ex s s' hout rfl rfl rfl (hhdr ▸ hP)
  have hm_open : (SubstMem c.hdr (toFullHdr c s') as (toArrVals s') ⋆
      denseExtraFrame c as P_ex c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem
    simpa only [sep_assoc] using open_dense hnd hlen' hel_le hP' hm'
  have hlen0' : ({ s' with core := { s'.core with oom := oom0' } } : FullState).LengthsOk c :=
    { core_ok := { hlen'.core_ok with cur_vars_ge := hlen'.core_ok.cur_vars_ge }
      scratch_ok := hlen'.scratch_ok }
  have hwat_so_fn : DenseWatchLargeOk (h.set_oom 1#64) vs →
      DenseWatchLargeOk ((toFullHdr c s').set_oom 1#64) (toArrVals s') := fun _ =>
    denseWatchLargeOk_congr
      (denseWatchLargeOk_set_oom (denseWatchLargeOk_of_legacy hlen0' hw0'.bcp_ok))
      rfl rfl rfl rfl rfl rfl rfl
  have hwat_fn : DenseWatchLargeOk h vs → DenseWatchLargeOk (toFullHdr c s') (toArrVals s') :=
    fun hwat => by
      have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
        rw [hhdr]
        exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl (hin .arena (hsub (by decide)))
          (hin .watch_vec (hsub (by decide))) (hin .watch_stk (hsub (by decide)))
      exact denseWatchLargeOk_of_legacy hlen'
        (hfw_fn (coreWitnessInv_to_legacy hlen_s hcl_s_eq hfd_s hcw_s hwat_s)).bcp_ok
  exact hQ ok (toFullHdr c s') (toArrVals s') m' hfr
    (substHdrBounds_of_legacy hlen' hel_le) (arrLensOk_of_legacy hlen' hmin)
    (coreWitnessInv_set_oom (oom0 := s.core.oom) (coreWitnessInv_of_legacy hlen0' hw0'))
    hwat_fn hwat_so_fn
    (by simp [toFullHdr, s', hcl0']) (hdm_s.trans hdm)
    hfl_s (by rw [← hhdr]; rfl) (hin .arena (hsub (by decide)))
    (fun a ha hnot => by
      cases a <;> first | exact absurd (by decide) hnot | exact hin _ ha)
    (fun hlt hf => hfail (by rw [hcv_s]; exact hlt) hf) hm_open

private theorem adapt_addBin {Γ : Env} (c : FullCfg) (as : List ArrayFieldTag)
    (hnd : as.Nodup) (hmin : .min_stk ∉ as) (hsub : addBinArrs ⊆ as)
    (P_ex : FullState → FullHdr → Prop)
    (hP_pres : ∀ s_ex s s' : FullState,
      (∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a) →
      s'.core.mrk = s.core.mrk → s'.core.lit_mark = s.core.lit_mark →
      s'.scratch.last_learned = s.scratch.last_learned →
      P_ex s_ex (toFullHdr c s) → P_ex s' (toFullHdr c s'))
    (hAb : Γ.Has "kissat_new_binary_clause" fullAddBinSpec) :
    Γ.Has "kissat_new_binary_clause" (addBinSpecWith as (denseExtraFrame c as P_ex)) := by
  rintro ⟨hp, a, b, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hw, hwat_so, hl0, hdm, hent, hm, hQ⟩
  unfold SubstMem at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, hcv_s, _, _, _, _, _, _, hcl_s, _,
    hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense hnd hmin hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hcw_s := coreWitness_of_arrEq (fun x hx => hsub (by
    cases x <;> first | decide | exact absurd hx (by decide))) hhdr hin hw
  have hwat_so_s : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) := by
    rw [← hhdr] at hwat_so
    exact denseWatchLargeOk_congr hwat_so rfl rfl rfl rfl (hin .arena (hsub (by decide)))
      (hin .watch_vec (hsub (by decide))) (hin .watch_stk (hsub (by decide)))
  have hcl_s_eq : (toFullHdr c s).cur_level.toNat = s.core.cur_level := by rw [hhdr, hcl_s]
  have hfd_s : FrameDecOk (toFullHdr c s) s.core.frame_dec := by
    rw [hhdr]; exact frameDecOk_of_level0 hl0
  have hoom0 := coreWitnessInv_to_legacy_oom hlen_s hcl_s_eq hfd_s hcw_s hwat_so_s
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  refine hAb (c.hdr, a, b, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s, hoom0, hcl0_s,
    fun ha hb' => hent (by rw [← hcv_s]; exact ha) (by rw [← hcv_s]; exact hb'), hm_f, ?_⟩
  intro r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' wlen' wu' nb' oom' inc'
    phases' wsort' m' s'_let hlen' ⟨oom0', _, hw0'⟩ hfw_fn hr h20 h2 hm'
  let s' : FullState :=
    { s with
      core := { s.core with vals := vals', flags := flags', lvl := lvl', rsns := rsns',
                            trl := trl', trail_pos := tp', trail_end := te', unassigned := unass',
                            unflushed := unfl', wvec := wvec', wstk := wstk', wlen := wlen',
                            wusable := wu', num_binary := nb', oom := oom', inconsistent := inc' }
      scratch := { s.scratch with phases := phases', wsort := wsort' } }
  have hfr : DenseHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hP' : P_ex s' (toFullHdr c s') := hP_pres s_ex s s' hout rfl rfl rfl (hhdr ▸ hP)
  have hm_open : (SubstMem c.hdr (toFullHdr c s') as (toArrVals s') ⋆
      denseExtraFrame c as P_ex c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem
    simpa only [sep_assoc] using open_dense hnd hlen' hel_le hP' hm'
  have hlen0' : ({ s' with core := { s'.core with oom := oom0' } } : FullState).LengthsOk c :=
    { core_ok := { hlen'.core_ok with cur_vars_ge := hlen'.core_ok.cur_vars_ge }
      scratch_ok := hlen'.scratch_ok }
  have hwat_so_fn : DenseWatchLargeOk (h.set_oom 1#64) vs →
      DenseWatchLargeOk ((toFullHdr c s').set_oom 1#64) (toArrVals s') := fun _ =>
    denseWatchLargeOk_congr
      (denseWatchLargeOk_set_oom (denseWatchLargeOk_of_legacy hlen0' hw0'.bcp_ok))
      rfl rfl rfl rfl rfl rfl rfl
  have hwat_fn : DenseWatchLargeOk h vs → DenseWatchLargeOk (toFullHdr c s') (toArrVals s') :=
    fun hwat => by
      have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
        rw [hhdr]
        exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl (hin .arena (hsub (by decide)))
          (hin .watch_vec (hsub (by decide))) (hin .watch_stk (hsub (by decide)))
      exact denseWatchLargeOk_of_legacy hlen'
        (hfw_fn (coreWitnessInv_to_legacy hlen_s hcl_s_eq hfd_s hcw_s hwat_s)).bcp_ok
  exact hQ r (toFullHdr c s') (toArrVals s') m' hfr
    (substHdrBounds_of_legacy hlen' hel_le) (arrLensOk_of_legacy hlen' hmin)
    (coreWitnessInv_set_oom (oom0 := oom') (coreWitnessInv_of_legacy hlen0' hw0'))
    hwat_fn hwat_so_fn
    (by simp [toFullHdr, s', hcl0_s]) (hdm_s.trans hdm)
    hfl_s (by rw [← hhdr]; rfl) (hin .arena (hsub (by decide)))
    (fun t ht hnot => by
      cases t <;> first | exact absurd (by decide) hnot | exact hin _ ht)
    hr h20 h2 hm_open

private theorem adapt_weakenBinary {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hWb : Γ.Has "kissat_weaken_binary" fullExtendPush2Spec) :
    Γ.Has "kissat_weaken_binary" (weakenBinarySpecWith (elimExtra c s0)) := by
  rintro ⟨hp, blk, other, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hm, hQ⟩
  unfold SubstMem elimExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substElimArrs_nodup (by decide) hb.dense hlen
      (by simpa only [sep_assoc] using hm)
  refine hWb (c.hdr, blk, other, ()) m Q X ⟨c, s, R, ⟨rfl, hel_le⟩, hlen_s, hm_f, ?_⟩
  intro ⟨ok, ⟨⟩⟩ s' m' hcore hlen' ⟨hll', hel', _⟩ hm'
  have hc_eq : s'.core = s.core := hcore
  have hfr : SubstHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; exact ⟨rfl, by simp [toFullHdr, hc_eq], by simp [toFullHdr, hc_eq],
      by simp [toFullHdr, hc_eq], by simp [toFullHdr, hc_eq], by simp [toFullHdr, hc_eq]⟩
  have hmrk : s'.core.mrk = s_ex.core.mrk := (congrArg FullCoreState.mrk hc_eq).trans
    (hout .mark (by decide))
  have hlm : s'.core.lit_mark = s_ex.core.lit_mark := (congrArg FullCoreState.lit_mark hc_eq).trans
    (hout .lit_mark (by decide))
  have hll_s : s.scratch.last_learned = s_ex.scratch.last_learned :=
    hout .last_learned (by decide)
  have hP' : ElimPEx c s0 s' (toFullHdr c s') :=
    ⟨hP.1, ⟨fun v hv => by rw [hmrk]; exact hP.2.1.1 v hv,
      fun l hl => by rw [hlm]; exact hP.2.1.2 l hl⟩,
     fun i hi => by rw [hll', hll_s]; exact hP.2.2 i hi⟩
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substElimArrs (toArrVals s') ⋆
      elimExtra c s0 c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem elimExtra
    simpa only [sep_assoc] using open_dense substElimArrs_nodup hlen' hel' hP' hm'
  exact hQ ok (toFullHdr c s') (toArrVals s') m' hfr
    (substHdrBounds_of_legacy hlen' hel') (arrLensOk_of_legacy hlen' (by decide))
    (by rw [← hhdr]; simp [toFullHdr, hc_eq]) (by rw [← hhdr]; simp [toFullHdr, hc_eq])
    (by rw [← hhdr]; simp [toFullHdr, hc_eq]) (by rw [← hhdr]; simp [toFullHdr, hc_eq])
    (by rw [← hhdr]; simp [toFullHdr, hc_eq]) (by rw [← hhdr]; simp [toFullHdr, hc_eq])
    (by rw [← hhdr]; simp [toFullHdr, hc_eq]) (by rw [← hhdr]; simp [toFullHdr, hc_eq])
    ((congrArg FullCoreState.vals hc_eq).trans (hin .values (by decide)))
    ((congrArg FullCoreState.lvl hc_eq).trans (hin .level (by decide)))
    ((congrArg FullCoreState.rsns hc_eq).trans (hin .reason (by decide)))
    ((congrArg FullCoreState.trl hc_eq).trans (hin .trail (by decide)))
    ((congrArg FullCoreState.trail_pos hc_eq).trans (hin .trail_pos (by decide)))
    ((congrArg FullCoreState.frame_trail hc_eq).trans (hin .frame_trail (by decide)))
    ((congrArg FullCoreState.wvec hc_eq).trans (hin .watch_vec (by decide)))
    ((congrArg FullCoreState.arena hc_eq).trans (hin .arena (by decide)))
    ((congrArg FullCoreState.wstk hc_eq).trans (hin .watch_stk (by decide)))
    ((congrArg FullCoreState.repr hc_eq).trans (hin .repr (by decide))) hm_open

private theorem adapt_deactivateVar {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hDeact : Γ.Has "kissat_deactivate_variable" Internal.Spec.fullSetInactiveSpec) :
    Γ.Has "kissat_deactivate_variable" (deactivateVarSpecWith (elimExtra c s0)) := by
  rintro ⟨hp, v, flag, ⟨⟩⟩ m Q X ⟨h, vs, R, hb, hlen, hv_lt, hm, hQ⟩
  unfold SubstMem elimExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, hcv_s, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substElimArrs_nodup (by decide) hb.dense hlen
      (by simpa only [sep_assoc] using hm)
  refine hDeact (c.hdr, v, flag, ()) m Q X ⟨c, s, R, rfl, hlen_s, hm_f, ?_⟩
  simp only [show ¬ s.core.cur_vars ≤ v.toNat by omega, ↓reduceIte]
  intro flags' unass' sc' m' hlen' hpres' hm'
  let s' : FullState :=
    { core := { s.core with flags := flags', unassigned := unass' }, scratch := sc' }
  have hfr : SubstHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpres'.1.2]; exact hel_le
  have hmrk : s'.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hlm : s'.core.lit_mark = s_ex.core.lit_mark := hout .lit_mark (by decide)
  have hll_s : s.scratch.last_learned = s_ex.scratch.last_learned :=
    hout .last_learned (by decide)
  have hP' : ElimPEx c s0 s' (toFullHdr c s') :=
    ⟨hP.1, ⟨fun x hx => by rw [hmrk]; exact hP.2.1.1 x hx,
      fun l hl => by rw [hlm]; exact hP.2.1.2 l hl⟩,
     fun i hi => by rw [hpres'.1.1, hll_s]; exact hP.2.2 i hi⟩
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substElimArrs (toArrVals s') ⋆
      elimExtra c s0 c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem elimExtra
    simpa only [sep_assoc] using open_dense substElimArrs_nodup hlen' hel' hP' hm'
  exact hQ (toFullHdr c s') (toArrVals s') m' hfr
    (substHdrBounds_of_legacy hlen' hel') (arrLensOk_of_legacy hlen' (by decide))
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl)
    (by rw [← hhdr]; rfl) (by rw [← hhdr]; rfl)
    (hin .values (by decide)) (hin .level (by decide)) (hin .reason (by decide))
    (hin .trail (by decide)) (hin .trail_pos (by decide)) (hin .frame_trail (by decide))
    (hin .watch_vec (by decide)) (hin .arena (by decide)) (hin .watch_stk (by decide))
    (hin .repr (by decide)) hm_open

private def SubstShimExtRel (_ _ : List (BitVec 64)) : Prop := True

private theorem adapt_propSearch {Γ : Env} (c : FullCfg) (as : List ArrayFieldTag)
    (hnd : as.Nodup) (hmin : .min_stk ∉ as) (hsub : denseUnitArrs ⊆ as)
    (P_ex : FullState → FullHdr → Prop)
    (hP_pres : ∀ s_ex s s' : FullState,
      (∀ a ∉ as, (toArrVals s) a = (toArrVals s_ex) a) →
      s'.core.mrk = s.core.mrk → s'.core.lit_mark = s.core.lit_mark →
      s'.scratch.last_learned = s.scratch.last_learned → s'.core.cur_level = 0 →
      P_ex s_ex (toFullHdr c s) → P_ex s' (toFullHdr c s'))
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Γ.Has "kissat_search_propagate"
      (propSearchSpecWith as (denseExtraFrame c as P_ex) SubstShimExtRel) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hw, hwat, hnd_ar, hl0, hdm, hm,
    hQ⟩
  unfold SubstM6Mem at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, _, hal_s, _, _, _, _, _, hcl_s, _,
    hfl_s, hdm_s, _, _, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 hnd hmin hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hcw_s := coreWitness_of_arrEq (fun x hx => hsub (by
    cases x <;> first | decide | exact absurd hx (by decide))) hhdr hin hw
  have hwat_s : DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
    rw [hhdr]
    exact denseWatchLargeOk_congr hwat rfl rfl rfl rfl (hin .arena (hsub (by decide)))
      (hin .watch_vec (hsub (by decide))) (hin .watch_stk (hsub (by decide)))
  have hcur_s := hdr_cur_toNat_eqs c s hlen_s
  have har_s : s.core.arena = vs.arena := hin .arena (hsub (by decide))
  have hnd_s : FullArenaVarsNodup s := arenaVarsNodup_to_legacy
    (by rw [← hcur_s.2.1, har_s, hhdr]; exact hnd_ar)
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  have hw_leg := coreWitnessInv_to_legacy hlen_s (by rw [hhdr, hcl_s])
    (by rw [hhdr]; exact frameDecOk_of_level0 hl0) hcw_s hwat_s
  refine hProp (c.hdr, ()) m Q X ⟨c, F0, F_cur, ext, s, R, rfl, hm6.cfg, hm6.len, hlen_s,
    hw_leg, hnd_s, hdm_s.trans hdm, hm_f, ?_⟩
  intro r ext' vals' flags' lvl' rsns' trl' tp' te' prop' unass' unfl' wvec' arena' wstk' wlen'
    wu' fuel' ctype' cref' c0' c1' oom' sc' m' s' hext' _ hlen' hw' _ _ hperm' hpres' _ hdl'
    _ _ hfl' hr _ hr1 _ _ hm'
  have hel_eq : sc'.extend_len = s.scratch.extend_len := hpres'.1.2
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hel_eq]; exact hel_le
  have hfr : DenseHdrFrame h (toFullHdr c s') := by
    rw [← hhdr]
    exact ⟨rfl, rfl, rfl, rfl, by simp [toFullHdr, s', hel_eq],
      by simp [toFullHdr, s', hdl'], rfl, rfl⟩
  have hP' : P_ex s' (toFullHdr c s') :=
    hP_pres s_ex s s' hout rfl rfl hpres'.1.1 hcl0_s (hhdr ▸ hP)
  have hm_open : (SubstM6Mem c.hdr (toFullHdr c s') ext' as (toArrVals s') ⋆
      denseExtraFrame c as P_ex c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstM6Mem
    simpa only [sep_assoc] using open_denseM6 hnd hlen' hel' hP' hm'
  have har_s : s.core.arena = vs.arena := hin .arena (hsub (by decide))
  have hperm_c : ArenaPermEq h.arena_len.toNat vs.arena (toArrVals s').arena := by
    rw [← hal_s, ← har_s]; exact arenaPermEq_of_legacy hperm'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m' ⟨hm6.cfg, hext'⟩ trivial hfr
    (substHdrBounds_of_legacy hlen' hel') (arrLensOk_of_legacy hlen' hmin)
    (coreWitnessInv_of_legacy hlen' hw') (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by simp [toFullHdr, s', hcl0_s]) (hdm_s.trans hdm)
    (by rw [← hhdr]; rfl) hperm_c (fun hr_in => hin .repr hr_in)
    (fun hlm_in => hin .lit_mark hlm_in)
    (fun hll_in => hpres'.1.1.trans (hin .last_learned hll_in))
    (by change fuel'.toNat ≤ _; rw [← hfl_s]; exact hfl') hr
    (fun h1 => level0_unsat_of_conflict_okW hw' hcl0_s (hr1 h1).2.2) hm_open

/-! ## 5. Rows 2, 3 & 4 Bridges: `eliminate_vars`, `binaries` & `clauses` -/

private theorem kissat_substitute_eliminate_vars_impl (Γ : Env)
    (hAu : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec)
    (hWb : Γ.Has "kissat_weaken_binary" fullExtendPush2Spec)
    (hDeact : Γ.Has "kissat_deactivate_variable" Internal.Spec.fullSetInactiveSpec) :
    Spec.fullSubstElimVarsM6Spec.Le
      (Func.wp Γ Src.Substitute.kissat_substitute_eliminate_vars_body) := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, ext, s, R, rfl, hm6_inv, hcl0,
    hrepr, huc_le, hus, hm, hQ⟩
  have hcok := hm6_inv.cfgOk; have hext_ok := hm6_inv.extOk; have hsp := hm6_inv.sparseW
  have hcap := hdr_cap_toNat_eqs c s
  have hcur := hdr_cur_toNat_eqs c s hsp.1
  have hP0 : ElimPEx c s s (toFullHdr c s) := ⟨hcok, hsp.2.2.1, hsp.2.2.2.2.1.1⟩
  have hm_open : (SubstM6Mem c.hdr (toFullHdr c s) ext substElimArrs (toArrVals s) ⋆
      elimExtra c s c.hdr (toFullHdr c s) ⋆ R) m := by
    unfold SubstM6Mem elimExtra
    simpa only [sep_assoc] using open_denseM6 substElimArrs_nodup hsp.1 hsp.2.2.2.2.1.2 hP0 hm
  have hP_pres : ∀ s_ex s1 s2 : FullState,
      (∀ a ∉ substElimArrs, (toArrVals s1) a = (toArrVals s_ex) a) →
      s2.core.mrk = s1.core.mrk → s2.core.lit_mark = s1.core.lit_mark →
      s2.scratch.last_learned = s1.scratch.last_learned →
      ElimPEx c s s_ex (toFullHdr c s1) → ElimPEx c s s2 (toFullHdr c s2) := by
    intro s_ex s1 s2 hout hm1 hlm1 hll1 hP
    have hmrk : s2.core.mrk = s_ex.core.mrk := hm1.trans (hout .mark (by decide))
    have hlm : s2.core.lit_mark = s_ex.core.lit_mark := hlm1.trans (hout .lit_mark (by decide))
    have hll : s2.scratch.last_learned = s_ex.scratch.last_learned :=
      hll1.trans (hout .last_learned (by decide))
    exact ⟨hP.1, ⟨fun v hv => by rw [hmrk]; exact hP.2.1.1 v hv,
      fun l hl => by rw [hlm]; exact hP.2.1.2 l hl⟩, fun i hi => by rw [hll]; exact hP.2.2 i hi⟩
  refine kissat_substitute_eliminate_vars_wp_framed Γ (elimExtra c s) SubstShimExtRel
    (fun _ => trivial) (elimExtra_ok c s)
    (adapt_assignUnit c substElimArrs substElimArrs_nodup (by decide) denseUnit_sub_substElim
      (ElimPEx c s) hP_pres hAu)
    (adapt_propSearch c substElimArrs substElimArrs_nodup (by decide) denseUnit_sub_substElim
      (ElimPEx c s) (fun s_ex s1 s2 hout hm1 hlm1 hll1 _ hP => hP_pres s_ex s1 s2 hout hm1 hlm1
        hll1 hP) hProp)
    (adapt_weakenBinary c s hWb) (adapt_deactivateVar c s hDeact) (c.hdr, ucnt, ()) m Q X
    ⟨F0, F_cur, toFullHdr c s, ext, toArrVals s, R, ⟨hcok, hext_ok⟩,
     substHdrBounds_of_legacy hsp.1 hsp.2.2.2.2.1.2, arrLensOk_of_legacy hsp.1 (by decide),
     (substRewriteInvW_of_legacy hsp hcl0).core,
     denseWatchLargeOk_of_legacy hsp.1 hsp.2.1.bcp_ok, reprEquiv_of_legacy hsp.1 hrepr,
     by rw [hcap.1]; exact huc_le, by rw [hcur.1]; exact hus, hm_open, ?_⟩
  intro ok h' ext' vs' m' hm6' _ hfr' hb' hlen' hcore' hwat' hfl' _ hrefs' hrepr' hfail hm'
  unfold SubstM6Mem elimExtra at hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_le', hin', hout', hcv_s', hal_s', _, _, _, _, _,
    hcl_s', _, hfl_s', _, _, _, _, _, _, hm_out⟩ :=
    reconstruct_denseM6 substElimArrs_nodup (by decide) hb'.dense hlen'
      (by simpa only [sep_assoc] using hm')
  have hmrk_eq : s'.core.mrk = s_ex.core.mrk := hout' .mark (by decide)
  have hlm_eq : s'.core.lit_mark = s_ex.core.lit_mark := hout' .lit_mark (by decide)
  have har_eq : s'.core.arena = vs'.arena := hin' .arena (by decide)
  have hll_eq : s'.scratch.last_learned = s_ex.scratch.last_learned :=
    hout' .last_learned (by decide)
  have hclear' : FullLitMarksClear c s' :=
    ⟨fun v hv => by rw [hmrk_eq]; exact hP'.2.1.1 v hv,
     fun l hl => by rw [hlm_eq]; exact hP'.2.1.2 l hl⟩
  have hrefs_s' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har_eq, hal_s', hrefs', hcur.2.1]
    rfl
  have hll0' : ∀ i < 8, let cr := s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s := fun i hi => by
    rw [hll_eq]; exact hP'.2.2 i hi
  obtain ⟨hsp', hcl0'⟩ :=
    substCoreInvW_to_legacy hhdr' hlen_s' hcl_s'.symm hel_le' hin' hclear' hll0' hrefs_s'
      hcore' hwat'
  exact hQ ok ext' s' m' (FullM6HdrInvW.mk_inv hm6'.cfg hm6'.len hsp') hcl0'
    (by rw [hcv_s', hfr'.cur_vars, hcur.1]) (by rw [hfl_s']; exact hfl')
    (reprEquiv_to_legacy hhdr' hlen_s' (hin' .repr (by decide)) hrepr') hfail hm_out

private theorem kissat_substitute_binaries_impl (Γ : Env)
    (hAu : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hAb : Γ.Has "kissat_new_binary_clause" fullAddBinSpec) :
    Spec.fullSubstRewriteBinsSpec.Le
      (Func.wp Γ Src.Substitute.kissat_substitute_binaries_body) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hclr, hand, hext, hdm, ⟨oom0, _, hw0⟩,
    hcl0, hrepr, hm, hQ⟩
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hP0 : RewritePEx c s s (toFullHdr c s) := ⟨hclr.1, hext.1⟩
  have hm_open : (SubstMem c.hdr (toFullHdr c s) substBinsArrs (toArrVals s) ⋆
      rewriteExtra c substBinsArrs s c.hdr (toFullHdr c s) ⋆ R) m := by
    unfold SubstMem rewriteExtra
    simpa only [sep_assoc] using open_dense substBinsArrs_nodup hlen hext.2 hP0 hm
  have hP_pres : ∀ s_ex s1 s2 : FullState,
      (∀ a ∉ substBinsArrs, (toArrVals s1) a = (toArrVals s_ex) a) →
      s2.core.mrk = s1.core.mrk → s2.core.lit_mark = s1.core.lit_mark →
      s2.scratch.last_learned = s1.scratch.last_learned →
      RewritePEx c s s_ex (toFullHdr c s1) → RewritePEx c s s2 (toFullHdr c s2) := by
    intro s_ex s1 s2 hout hm1 _ hll1 hP
    have hmrk : s2.core.mrk = s_ex.core.mrk := hm1.trans (hout .mark (by decide))
    have hll : s2.scratch.last_learned = s_ex.scratch.last_learned :=
      hll1.trans (hout .last_learned (by decide))
    exact ⟨fun v hv => by rw [hmrk]; exact hP.1 v hv, fun i hi => by rw [hll]; exact hP.2 i hi⟩
  have hlen0 : ({ s with core := { s.core with oom := oom0 } } : FullState).LengthsOk c :=
    { core_ok := { hlen.core_ok with cur_vars_ge := hlen.core_ok.cur_vars_ge }
      scratch_ok := hlen.scratch_ok }
  have hcw0 : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) :=
    coreWitnessInv_set_oom (oom0 := s.core.oom) (coreWitnessInv_of_legacy hlen0 hw0)
  have hwat0 : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) :=
    denseWatchLargeOk_congr
      (denseWatchLargeOk_set_oom (denseWatchLargeOk_of_legacy hlen0 hw0.bcp_ok))
      rfl rfl rfl rfl rfl rfl rfl
  have hrw0 : SubstRewriteInvW F0 F_cur (toFullHdr c s) (toArrVals s) :=
    ⟨⟨hcw0, by simp [toFullHdr, hcl0], by rw [hcur.2.1]; exact arenaVarsNodup_of_legacy hand,
      by simp [toFullHdr, hdm]⟩, litMarkZero_of_legacy hclr⟩
  refine kissat_substitute_binaries_wp_framed (rewriteExtra c substBinsArrs s)
    (rewriteExtra_ok c substBinsArrs s) Γ
    (adapt_assignUnit c substBinsArrs substBinsArrs_nodup (by decide) denseUnit_sub_substBins
      (RewritePEx c s) hP_pres hAu)
    (adapt_addBin c substBinsArrs substBinsArrs_nodup (by decide) addBin_sub_substBins
      (RewritePEx c s) hP_pres hAb)
    (c.hdr, ()) m Q X
    ⟨F0, F_cur, toFullHdr c s, toArrVals s, R,
     substHdrBounds_of_legacy hlen hext.2, arrLensOk_of_legacy hlen (by decide),
     hrw0, hwat0, reprEquiv_of_legacy hlen hrepr, hm_open, ?_⟩
  intro ok h' vs' m' hfr' hb' hlen' hrw' hwat' hfl' hal' har' hrepr' hfail hm'
  unfold SubstMem rewriteExtra at hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_le', hin', hout', hcv_s', hal_s', _, _, _, _, _,
    hcl_s', _, hfl_s', _, _, _, _, _, _, hm_out⟩ :=
    reconstruct_dense substBinsArrs_nodup (by decide) hb'.dense hlen'
      (by simpa only [sep_assoc] using hm')
  have har_eq : s'.core.arena = vs'.arena := hin' .arena (by decide)
  have hmrk_eq : s'.core.mrk = s_ex.core.mrk := hout' .mark (by decide)
  have hll_eq : s'.scratch.last_learned = s_ex.scratch.last_learned :=
    hout' .last_learned (by decide)
  have hrefs_s' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har_eq, hal_s', hal', har',
      hcur.2.1]
    rfl
  have hmrk' : ∀ v < c.max_vars, s'.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP'.1 v hv
  have hll0' : ∀ i < 8, let cr := s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s := fun i hi => by
    rw [hll_eq]; exact hP'.2 i hi
  have hcw_s' := coreWitness_of_arrEq (fun a ha => denseUnit_sub_substBins (by
    cases a <;> first | decide | exact absurd ha (by decide))) hhdr' hin' hrw'.core.witness
  have hwat_so' : DenseWatchLargeOk ((toFullHdr c s').set_oom 1#64) (toArrVals s') := by
    rw [← hhdr'] at hwat'
    exact denseWatchLargeOk_congr hwat' rfl rfl rfl rfl har_eq (hin' .watch_vec (by decide))
      (hin' .watch_stk (by decide))
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr', hcl_s']
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec :=
    frameDecOk_of_level0 (hhdr' ▸ hrw'.core.cur_level_zero)
  have hoom_out := coreWitnessInv_to_legacy_oom hlen_s' hcl_hdr' hfd' hcw_s' hwat_so'
  have hcur_s' := hdr_cur_toNat_eqs c s' hlen_s'
  have hand' : FullArenaVarsNodup s' := arenaVarsNodup_to_legacy
    (by rw [← hcur_s'.2.1, har_eq, hhdr']; exact hrw'.core.arena_nodup)
  have hdm' : s'.core.dense_mode = 0#64 := by
    have := hrw'.core.dense_zero; rw [← hhdr'] at this; exact this
  have hcl0' : s'.core.cur_level = 0 := by rw [hcl_s', hrw'.core.cur_level_zero]; rfl
  exact hQ ok s' m' hlen_s'
    (litMarkZero_to_legacy hhdr' (hin' .lit_mark (by decide)) hmrk' hrw'.lit_mark_zero)
    hand' ⟨fun i hi => by rw [hrefs_s']; exact hll0' i hi, hel_le'⟩ hdm' hoom_out hcl0'
    (by rw [hcv_s', hfr'.cur_vars, hcur.1]) (hfl_s'.trans hfl')
    (reprEquiv_to_legacy hhdr' hlen_s' (hin' .repr (by decide)) hrepr') hfail hm_out

private theorem kissat_substitute_clauses_impl (Γ : Env)
    (hAn : Γ.Has "kissat_arena_next" fullArenaNextSpec)
    (hAu : Γ.Has "kissat_assign_unit" fullAddUnitSpec)
    (hAb : Γ.Has "kissat_new_binary_clause" fullAddBinSpec) :
    Spec.fullSubstRewriteArSpec.Le
      (Func.wp Γ Src.Substitute.kissat_substitute_clauses_body) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, F_cur, s, R, rfl, hlen, hclr, hand, hext, hdm, ⟨oom0, _, hw0⟩,
    hcl0, hrepr, hm, hQ⟩
  have hcur := hdr_cur_toNat_eqs c s hlen
  have hP0 : RewritePEx c s s (toFullHdr c s) := ⟨hclr.1, hext.1⟩
  have hm_open : (SubstMem c.hdr (toFullHdr c s) substClausesArrs (toArrVals s) ⋆
      rewriteExtra c substClausesArrs s c.hdr (toFullHdr c s) ⋆ R) m := by
    unfold SubstMem rewriteExtra
    simpa only [sep_assoc] using open_dense substClausesArrs_nodup hlen hext.2 hP0 hm
  have hP_pres : ∀ s_ex s1 s2 : FullState,
      (∀ a ∉ substClausesArrs, (toArrVals s1) a = (toArrVals s_ex) a) →
      s2.core.mrk = s1.core.mrk → s2.core.lit_mark = s1.core.lit_mark →
      s2.scratch.last_learned = s1.scratch.last_learned →
      RewritePEx c s s_ex (toFullHdr c s1) → RewritePEx c s s2 (toFullHdr c s2) := by
    intro s_ex s1 s2 hout hm1 _ hll1 hP
    have hmrk : s2.core.mrk = s_ex.core.mrk := hm1.trans (hout .mark (by decide))
    have hll : s2.scratch.last_learned = s_ex.scratch.last_learned :=
      hll1.trans (hout .last_learned (by decide))
    exact ⟨fun v hv => by rw [hmrk]; exact hP.1 v hv, fun i hi => by rw [hll]; exact hP.2 i hi⟩
  have hlen0 : ({ s with core := { s.core with oom := oom0 } } : FullState).LengthsOk c :=
    { core_ok := { hlen.core_ok with cur_vars_ge := hlen.core_ok.cur_vars_ge }
      scratch_ok := hlen.scratch_ok }
  have hcw0 : CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) :=
    coreWitnessInv_set_oom (oom0 := s.core.oom) (coreWitnessInv_of_legacy hlen0 hw0)
  have hwat0 : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) :=
    denseWatchLargeOk_congr
      (denseWatchLargeOk_set_oom (denseWatchLargeOk_of_legacy hlen0 hw0.bcp_ok))
      rfl rfl rfl rfl rfl rfl rfl
  have hrw0 : SubstRewriteInvW F0 F_cur (toFullHdr c s) (toArrVals s) :=
    ⟨⟨hcw0, by simp [toFullHdr, hcl0], by rw [hcur.2.1]; exact arenaVarsNodup_of_legacy hand,
      by simp [toFullHdr, hdm]⟩, litMarkZero_of_legacy hclr⟩
  refine kissat_substitute_clauses_wp_framed (rewriteExtra c substClausesArrs s)
    (rewriteExtra_ok c substClausesArrs s) Γ
    (adapt_arenaNext c substClausesArrs substClausesArrs_nodup (by decide) (by decide)
      (RewritePEx c s) hAn)
    (adapt_assignUnit c substClausesArrs substClausesArrs_nodup (by decide)
      denseUnit_sub_substClauses (RewritePEx c s) hP_pres hAu)
    (adapt_addBin c substClausesArrs substClausesArrs_nodup (by decide)
      addBin_sub_substClauses (RewritePEx c s) hP_pres hAb)
    (c.hdr, ()) m Q X
    ⟨F0, F_cur, toFullHdr c s, toArrVals s, R,
     substHdrBounds_of_legacy hlen hext.2, arrLensOk_of_legacy hlen (by decide),
     hrw0, hwat0, reprEquiv_of_legacy hlen hrepr, hm_open, ?_⟩
  intro ok h' vs' m' hfr' hb' hlen' hrw' hwat' hfl' _ hrefs' hfail hm'
  unfold SubstMem rewriteExtra at hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_le', hin', hout', hcv_s', hal_s', _, _, _, _, _,
    hcl_s', _, hfl_s', _, _, _, _, _, _, hm_out⟩ :=
    reconstruct_dense substClausesArrs_nodup (by decide) hb'.dense hlen'
      (by simpa only [sep_assoc] using hm')
  have har_eq : s'.core.arena = vs'.arena := hin' .arena (by decide)
  have hmrk_eq : s'.core.mrk = s_ex.core.mrk := hout' .mark (by decide)
  have hll_eq : s'.scratch.last_learned = s_ex.scratch.last_learned :=
    hout' .last_learned (by decide)
  have hrefs_s' : fullArenaClauseRefs s' = fullArenaClauseRefs s := by
    change fullArenaClauseRefsCore s'.core = fullArenaClauseRefsCore s.core
    rw [← arenaClauseRefs_eq_legacy, ← arenaClauseRefs_eq_legacy, har_eq, hal_s', hrefs', hcur.2.1]
    rfl
  have hmrk' : ∀ v < c.max_vars, s'.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP'.1 v hv
  have hll0' : ∀ i < 8, let cr := s'.scratch.last_learned[i]?.getD 0xFFFFFFFF#32
      cr = 0xFFFFFFFF#32 ∨ cr.toNat ∈ fullArenaClauseRefs s := fun i hi => by
    rw [hll_eq]; exact hP'.2 i hi
  have hcw_s' := coreWitness_of_arrEq (fun a ha => denseUnit_sub_substClauses (by
    cases a <;> first | decide | exact absurd ha (by decide))) hhdr' hin' hrw'.core.witness
  have hwat_so' : DenseWatchLargeOk ((toFullHdr c s').set_oom 1#64) (toArrVals s') := by
    rw [← hhdr'] at hwat'
    exact denseWatchLargeOk_congr hwat' rfl rfl rfl rfl har_eq (hin' .watch_vec (by decide))
      (hin' .watch_stk (by decide))
  have hcl_hdr' : (toFullHdr c s').cur_level.toNat = s'.core.cur_level := by rw [hhdr', hcl_s']
  have hfd' : FrameDecOk (toFullHdr c s') s'.core.frame_dec :=
    frameDecOk_of_level0 (hhdr' ▸ hrw'.core.cur_level_zero)
  have hoom_out := coreWitnessInv_to_legacy_oom hlen_s' hcl_hdr' hfd' hcw_s' hwat_so'
  have hcur_s' := hdr_cur_toNat_eqs c s' hlen_s'
  have hand' : FullArenaVarsNodup s' := arenaVarsNodup_to_legacy
    (by rw [← hcur_s'.2.1, har_eq, hhdr']; exact hrw'.core.arena_nodup)
  have hdm' : s'.core.dense_mode = 0#64 := by
    have := hrw'.core.dense_zero; rw [← hhdr'] at this; exact this
  have hcl0' : s'.core.cur_level = 0 := by rw [hcl_s', hrw'.core.cur_level_zero]; rfl
  exact hQ ok s' m' hlen_s'
    (litMarkZero_to_legacy hhdr' (hin' .lit_mark (by decide)) hmrk' hrw'.lit_mark_zero)
    hand' ⟨fun i hi => by rw [hrefs_s']; exact hll0' i hi, hel_le'⟩ hdm' hoom_out hcl0'
    (by rw [hcv_s', hfr'.cur_vars, hcur.1]) (hfl_s'.trans hfl') hel_le' hfail hm_out

/-! ## 6. Row 5 Callee Adapters & Bridge: `kissat_substitute` -/

private def SubstShimHFr (h h' : FullHdr) : Prop :=
  h.CfgEq h' ∧ h'.cur_vars = h.cur_vars

private theorem substShimHFr_ops : SubstHFrOps SubstShimHFr :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun h1 h2 => ⟨h1.1.trans h2.1, h2.2.trans h1.2⟩,
   fun h => h.1, fun h => ⟨h.cfg, h.cur_vars⟩⟩

private theorem substShimExtRel_ops : SubstExtRelOps SubstShimExtRel :=
  ⟨fun _ => trivial, fun _ _ => trivial⟩

private theorem substPEx_of_legacy {c : FullCfg} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {s : FullState} (hcok : FullM6HdrCfgOk c) (hsp : FullSparseInvW c F0 F_cur s) :
    SubstPEx c s (toFullHdr c s) :=
  ⟨hcok, hsp.2.2.1.1, frameDecOk_of_legacy hsp.1 hsp.2.1⟩

private theorem adapt_backtrack_subst {Γ : Env} (c : FullCfg)
    (hBt : Γ.Has "kissat_backtrack" fullBacktrackSpec) :
    Γ.Has "kissat_backtrack" (backtrackSpecWith (substExtra c) SubstShimHFr) := by
  rintro ⟨hp, target_lvl, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat, ht0, hcl_ne, hm, hQ⟩
  unfold SubstMem substExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, _, _, _, _, _, _, _, hcl_s, _,
    hfl_s, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substArrs_nodup (by decide) hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hmrk_eq : s.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hmrk_s : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP.2.1 v hv
  have hfd_s : FrameDecOk h s.core.frame_dec := by
    have hfd_eq : s.core.frame_dec = s_ex.core.frame_dec := hout .frame_dec (by decide)
    rw [hfd_eq]; exact hP.2.2
  have hsp_leg := substSparseInvW_to_legacy hhdr hlen_s hcl_s.symm hel_le hin hmrk_s hfd_s hsp hwat
  have hmx := c.hmaxv; unfold dimacsBound at hmx
  have hcl_lt : s.core.cur_level < 2 ^ 64 := by
    have := hsp_leg.2.1.cur_level_le; have := hlen_s.core_ok.trail_end_le
    have := hlen_s.core_ok.cur_vars_le; omega
  refine hBt (c.hdr, target_lvl, ()) m Q X ⟨c, s, R, rfl, hlen_s, hcl_lt,
    fun _ => by subst ht0; have := hsp_leg.2.1.cur_level_le; have := hlen_s.core_ok.trail_end_le
                have := hlen_s.core_ok.cur_vars_le; omega,
    hsp_leg.2.1.trail_lits_lt, hm_f, ?_⟩
  intro vals' lvl' rsns' trl' tp' te' prop' cl' unass' sc' m' s' hlen' _ _ hcl_min hpres hsc _ _
    hw_bt _ hm'
  subst ht0
  have hcl0' : cl' = 0 := by simpa using hcl_min
  have hw' := hw_bt F0 F_cur hsp_leg.2.1 (Nat.zero_le _)
  obtain ⟨ta', ba', pt', pb', hp', ps', hl', qsi', qss', hsc_eq⟩ := hsc
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := by rw [hpres.1.2]; exact hel_le
  have hsp' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw', hsp_leg.2.2.1, hsp_leg.2.2.2.1,
     ⟨fun i hi => by
        change _ = 0xFFFFFFFF#32 ∨ _ ∈ fullArenaClauseRefsCore s'.core
        have : s'.scratch.last_learned = s.scratch.last_learned := by simp [s', hsc_eq]
        rw [this]; exact hsp_leg.2.2.2.2.1.1 i hi, hel'⟩, hsp_leg.2.2.2.2.2⟩
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substArrs (toArrVals s') ⋆
      substExtra c c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem substExtra
    simpa only [sep_assoc] using open_dense substArrs_nodup hlen' hel'
      (substPEx_of_legacy hP.1 hsp') hm'
  exact hQ (toFullHdr c s') (toArrVals s') m' ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; rfl⟩
    (substHdrBounds_of_legacy hlen' hel') (arrLensOk_of_legacy hlen' (by decide))
    (substSparseInvW_of_legacy hsp') (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by simp [toFullHdr, s', hcl0']) hfl_s hm_open

private theorem adapt_tarjanSccCall {Γ : Env} (c : FullCfg)
    (hTarjan : Γ.Has "kissat_determine_representatives" Spec.fullTarjanSccSpec) :
    Γ.Has "kissat_determine_representatives"
      (tarjanSccCallSpecWith (substExtra c) SubstShimHFr) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat, hl0, hm, hQ⟩
  unfold SubstMem substExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, _, _, _, _, _, _, _, hcl_s, _,
    hfl_s, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substArrs_nodup (by decide) hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hmrk_eq : s.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hmrk_s : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP.2.1 v hv
  have hsp_leg := substSparseInvW_to_legacy hhdr hlen_s hcl_s.symm hel_le hin hmrk_s
    (frameDecOk_of_level0 hl0) hsp hwat
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  refine hTarjan (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hsp_leg, hcl0_s, hm_f, ?_⟩
  intro r repr' tc' inc' tmk' trc' ws1' ws2' wsort' sstk' rsz' m' s' hsp' hr_le hus hrep hm'
  have hcur' := hdr_cur_toNat_eqs c s' hsp'.1
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substArrs (toArrVals s') ⋆
      substExtra c c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem substExtra
    simpa only [sep_assoc] using open_dense substArrs_nodup hsp'.1 hsp'.2.2.2.2.1.2
      (substPEx_of_legacy hP.1 hsp') hm'
  exact hQ r (toFullHdr c s') (toArrVals s') m' ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; rfl⟩
    (substHdrBounds_of_legacy hsp'.1 hsp'.2.2.2.2.1.2) (arrLensOk_of_legacy hsp'.1 (by decide))
    (substSparseInvW_of_legacy hsp') (denseWatchLargeOk_of_legacy hsp'.1 hsp'.2.1.bcp_ok)
    (by simp [toFullHdr, s', hcl0_s]) hfl_s
    (by rw [← hhdr]; change r.toNat ≤ (toFullHdr c s).max_vars.toNat
        rw [(hdr_cap_toNat_eqs c s).1]; exact hr_le)
    (by rw [hcur'.1]; exact hus)
    (fun h0 => reprEquiv_of_legacy hsp'.1 (hrep h0)) hm_open

private theorem adapt_elimVarsCall {Γ : Env} (c : FullCfg)
    (hElim : Γ.Has "kissat_substitute_eliminate_vars" Spec.fullSubstElimVarsM6Spec) :
    Γ.Has "kissat_substitute_eliminate_vars"
      (substElimVarsCallSpecWith (substExtra c) SubstShimHFr SubstShimExtRel) := by
  rintro ⟨hp, ucnt, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, R, hm6, hb, hlen, hsp, hwat, hl0, hrep, huc_le, hus, hm, hQ⟩
  unfold SubstM6Mem substExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, hcv_s, _, _, _, _, _, _, hcl_s, _,
    hfl_s, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_denseM6 substArrs_nodup (by decide) hb.dense hlen
      (by simpa only [sep_assoc] using hm)
  have hcap := hdr_cap_toNat_eqs c s
  have hmrk_eq : s.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hmrk_s : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP.2.1 v hv
  have hsp_leg := substSparseInvW_to_legacy hhdr hlen_s hcl_s.symm hel_le hin hmrk_s
    (frameDecOk_of_level0 hl0) hsp hwat
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  have hsh_s : s.scratch.shrink_stk = vs.shrink_stk := hin .shrink_stk (by decide)
  refine hElim (c.hdr, ucnt, ()) m Q X ⟨c, F0, F_cur, ext, s, R, rfl,
    FullM6HdrInvW.mk_inv hm6.cfg hm6.len hsp_leg, hcl0_s,
    reprEquiv_to_legacy hhdr hlen_s (hin .repr (by decide)) hrep,
    by rw [← hcap.1, hhdr]; exact huc_le,
    fun k hk => by rw [hsh_s, hcv_s]; exact hus k hk, hm_f, ?_⟩
  intro ok ext' s' m' hm6_inv' hcl0' hcv' hfl' hrep' hfail hm'
  have hcok' := hm6_inv'.cfgOk; have hext' := hm6_inv'.extOk; have hsp' := hm6_inv'.sparseW
  have hcur' := hdr_cur_toNat_eqs c s' hsp'.1
  have hm_open : (SubstM6Mem c.hdr (toFullHdr c s') ext' substArrs (toArrVals s') ⋆
      substExtra c c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstM6Mem substExtra
    simpa only [sep_assoc] using open_denseM6 substArrs_nodup hsp'.1 hsp'.2.2.2.2.1.2
      (substPEx_of_legacy hcok' hsp') hm'
  exact hQ ok (toFullHdr c s') ext' (toArrVals s') m' ⟨hcok', hext'⟩ trivial
    ⟨by rw [← hhdr]; rfl, by apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hcv', hcv_s]⟩
    (substHdrBounds_of_legacy hsp'.1 hsp'.2.2.2.2.1.2) (arrLensOk_of_legacy hsp'.1 (by decide))
    (substSparseInvW_of_legacy hsp') (denseWatchLargeOk_of_legacy hsp'.1 hsp'.2.1.bcp_ok)
    (by simp [toFullHdr, hcl0'])
    (by change s'.core.fuel.toNat ≤ _; rw [← hfl_s]; exact hfl')
    (reprEquiv_of_legacy hsp'.1 hrep') hfail hm_open

private theorem adapt_binsCall {Γ : Env} (c : FullCfg)
    (hBins : Γ.Has "kissat_substitute_binaries" Spec.fullSubstRewriteBinsSpec) :
    Γ.Has "kissat_substitute_binaries" (substBinsCallSpecWith (substExtra c) SubstShimHFr) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat_so, hl0, hrep, hm, hQ⟩
  unfold SubstMem substExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, hcv_s, hal_s, _, _, _, _, _,
    hcl_s, _, hfl_s, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substArrs_nodup (by decide) hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hmrk_eq : s.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hmrk_s : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP.2.1 v hv
  have hcw_s := coreWitness_of_arrEq (fun a ha => denseUnit_sub_subst (by
    cases a <;> first | decide | exact absurd ha (by decide))) hhdr hin hsp.witness
  have hwat_so_s : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) := by
    rw [← hhdr] at hwat_so
    exact denseWatchLargeOk_congr hwat_so rfl rfl rfl rfl (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hoom_s := coreWitnessInv_to_legacy_oom hlen_s (hhdr ▸ hcl_s.symm)
    (frameDecOk_of_level0 (hhdr ▸ hl0)) hcw_s hwat_so_s
  have hcur_s := hdr_cur_toNat_eqs c s hlen_s
  have har_s : s.core.arena = vs.arena := hin .arena (by decide)
  have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
  have hand_s : FullArenaVarsNodup s := arenaVarsNodup_to_legacy
    (by rw [← hcur_s.2.1, har_s, hhdr]; exact hsp.arena_nodup)
  have hll_s : FullLastLearnedWf s := lastLearnedWf_to_legacy
    (by rw [← hcur_s.2.1, har_s, hll_eq, hhdr]; exact hsp.last_learned)
  have hdm_s : s.core.dense_mode = 0#64 := by
    have := hsp.dense_zero; rw [← hhdr] at this; exact this
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  refine hBins (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s,
    litMarkZero_to_legacy hhdr (hin .lit_mark (by decide)) hmrk_s hsp.lit_mark_zero,
    hand_s, ⟨hll_s, hel_le⟩, hdm_s, hoom_s, hcl0_s,
    reprEquiv_to_legacy hhdr hlen_s (hin .repr (by decide)) hrep, hm_f, ?_⟩
  intro ok s' m' hlen' hclr' hand' hext' hdm' ⟨oom0', _, hw0'⟩ hcl0' hcv' hfl' hrep' hfail hm'
  have hcur' := hdr_cur_toNat_eqs c s' hlen'
  have hlen0' : ({ s' with core := { s'.core with oom := oom0' } } : FullState).LengthsOk c :=
    { core_ok := { hlen'.core_ok with cur_vars_ge := hlen'.core_ok.cur_vars_ge }
      scratch_ok := hlen'.scratch_ok }
  have hspW' : SubstSparseInvW F0 F_cur (toFullHdr c s') (toArrVals s') :=
    { witness := coreWitnessInv_set_oom (oom0 := s'.core.oom) (coreWitnessInv_of_legacy hlen0' hw0')
      lit_mark_zero := litMarkZero_of_legacy hclr'
      arena_nodup := by rw [hcur'.2.1]; exact arenaVarsNodup_of_legacy hand'
      last_learned := by rw [hcur'.2.1]; exact lastLearnedWf_of_legacy hext'.1
      dense_zero := by simp [toFullHdr, hdm'] }
  have hwat_so' : DenseWatchLargeOk ((toFullHdr c s').set_oom 1#64) (toArrVals s') :=
    denseWatchLargeOk_congr
      (denseWatchLargeOk_set_oom (denseWatchLargeOk_of_legacy hlen0' hw0'.bcp_ok))
      rfl rfl rfl rfl rfl rfl rfl
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substArrs (toArrVals s') ⋆
      substExtra c c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem substExtra
    simpa only [sep_assoc] using open_dense substArrs_nodup hlen' hext'.2
      ⟨hP.1, hclr'.1, frameDecOk_of_level0 (by simp [toFullHdr, hcl0'])⟩ hm'
  exact hQ ok (toFullHdr c s') (toArrVals s') m'
    ⟨by rw [← hhdr]; rfl, by apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hcv', hcv_s]⟩
    (substHdrBounds_of_legacy hlen' hext'.2) (arrLensOk_of_legacy hlen' (by decide))
    hspW' hwat_so' (by simp [toFullHdr, hcl0']) (hfl'.trans hfl_s)
    (reprEquiv_of_legacy hlen' hrep') hfail hm_open

private theorem adapt_clausesCall {Γ : Env} (c : FullCfg)
    (hClauses : Γ.Has "kissat_substitute_clauses" Spec.fullSubstRewriteArSpec) :
    Γ.Has "kissat_substitute_clauses" (substClausesCallSpecWith (substExtra c) SubstShimHFr) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat_so, hl0, hrep, hm, hQ⟩
  unfold SubstMem substExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, hcv_s, _, _, _, _, _, _, hcl_s, _,
    hfl_s, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substArrs_nodup (by decide) hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hmrk_eq : s.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hmrk_s : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP.2.1 v hv
  have hcw_s := coreWitness_of_arrEq (fun a ha => denseUnit_sub_subst (by
    cases a <;> first | decide | exact absurd ha (by decide))) hhdr hin hsp.witness
  have hwat_so_s : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) := by
    rw [← hhdr] at hwat_so
    exact denseWatchLargeOk_congr hwat_so rfl rfl rfl rfl (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  have hoom_s := coreWitnessInv_to_legacy_oom hlen_s (hhdr ▸ hcl_s.symm)
    (frameDecOk_of_level0 (hhdr ▸ hl0)) hcw_s hwat_so_s
  have hcur_s := hdr_cur_toNat_eqs c s hlen_s
  have har_s : s.core.arena = vs.arena := hin .arena (by decide)
  have hll_eq : s.scratch.last_learned = vs.last_learned := hin .last_learned (by decide)
  have hand_s : FullArenaVarsNodup s := arenaVarsNodup_to_legacy
    (by rw [← hcur_s.2.1, har_s, hhdr]; exact hsp.arena_nodup)
  have hll_s : FullLastLearnedWf s := lastLearnedWf_to_legacy
    (by rw [← hcur_s.2.1, har_s, hll_eq, hhdr]; exact hsp.last_learned)
  have hdm_s : s.core.dense_mode = 0#64 := by
    have := hsp.dense_zero; rw [← hhdr] at this; exact this
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  refine hClauses (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s,
    litMarkZero_to_legacy hhdr (hin .lit_mark (by decide)) hmrk_s hsp.lit_mark_zero,
    hand_s, ⟨hll_s, hel_le⟩, hdm_s, hoom_s, hcl0_s,
    reprEquiv_to_legacy hhdr hlen_s (hin .repr (by decide)) hrep, hm_f, ?_⟩
  intro ok s' m' hlen' hclr' hand' hext' hdm' ⟨oom0', _, hw0'⟩ hcl0' hcv' hfl' _hel' hfail hm'
  have hcur' := hdr_cur_toNat_eqs c s' hlen'
  have hlen0' : ({ s' with core := { s'.core with oom := oom0' } } : FullState).LengthsOk c :=
    { core_ok := { hlen'.core_ok with cur_vars_ge := hlen'.core_ok.cur_vars_ge }
      scratch_ok := hlen'.scratch_ok }
  have hspW' : SubstSparseInvW F0 F_cur (toFullHdr c s') (toArrVals s') :=
    { witness := coreWitnessInv_set_oom (oom0 := s'.core.oom) (coreWitnessInv_of_legacy hlen0' hw0')
      lit_mark_zero := litMarkZero_of_legacy hclr'
      arena_nodup := by rw [hcur'.2.1]; exact arenaVarsNodup_of_legacy hand'
      last_learned := by rw [hcur'.2.1]; exact lastLearnedWf_of_legacy hext'.1
      dense_zero := by simp [toFullHdr, hdm'] }
  have hwat_so' : DenseWatchLargeOk ((toFullHdr c s').set_oom 1#64) (toArrVals s') :=
    denseWatchLargeOk_congr
      (denseWatchLargeOk_set_oom (denseWatchLargeOk_of_legacy hlen0' hw0'.bcp_ok))
      rfl rfl rfl rfl rfl rfl rfl
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substArrs (toArrVals s') ⋆
      substExtra c c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem substExtra
    simpa only [sep_assoc] using open_dense substArrs_nodup hlen' hext'.2
      ⟨hP.1, hclr'.1, frameDecOk_of_level0 (by simp [toFullHdr, hcl0'])⟩ hm'
  exact hQ ok (toFullHdr c s') (toArrVals s') m'
    ⟨by rw [← hhdr]; rfl, by apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hcv', hcv_s]⟩
    (substHdrBounds_of_legacy hlen' hext'.2) (arrLensOk_of_legacy hlen' (by decide))
    hspW' hwat_so' (by simp [toFullHdr, hcl0']) (hfl'.trans hfl_s) hfail hm_open

private theorem adapt_sparseCollect_subst {Γ : Env} (c : FullCfg)
    (hSweep : Γ.Has "kissat_sparse_collect" fullArenaSweepSpec) :
    Γ.Has "kissat_sparse_collect" (sparseCollectSpecWith (substExtra c) SubstShimHFr) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, F_cur, h, vs, R, hb, hlen, hsp, hwat_so, hl0, hm, hQ⟩
  unfold SubstMem substExtra at hm
  obtain ⟨s_ex, s, rfl, _, hP, hhdr, hlen_s, hel_le, hin, hout, _, _, _, _, _, _, _, hcl_s, _,
    hfl_s, _, _, _, _, _, _, hm_f⟩ :=
    reconstruct_dense substArrs_nodup (by decide) hb.dense hlen (by simpa only [sep_assoc] using hm)
  have hmrk_eq : s.core.mrk = s_ex.core.mrk := hout .mark (by decide)
  have hmrk_s : ∀ v < c.max_vars, s.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP.2.1 v hv
  have hcw_s := coreWitness_of_arrEq (fun a ha => denseUnit_sub_subst (by
    cases a <;> first | decide | exact absurd ha (by decide))) hhdr hin hsp.witness
  have hwat_so_s : DenseWatchLargeOk ((toFullHdr c s).set_oom 1#64) (toArrVals s) := by
    rw [← hhdr] at hwat_so
    exact denseWatchLargeOk_congr hwat_so rfl rfl rfl rfl (hin .arena (by decide))
      (hin .watch_vec (by decide)) (hin .watch_stk (by decide))
  obtain ⟨oom0, hoom0_eq, hw_leg0⟩ := coreWitnessInv_to_legacy_oom hlen_s (hhdr ▸ hcl_s.symm)
    (frameDecOk_of_level0 (hhdr ▸ hl0)) hcw_s hwat_so_s
  have hcur_s := hdr_cur_toNat_eqs c s hlen_s
  have har_s : s.core.arena = vs.arena := hin .arena (by decide)
  have hand_s : FullArenaVarsNodup s := arenaVarsNodup_to_legacy
    (by rw [← hcur_s.2.1, har_s, hhdr]; exact hsp.arena_nodup)
  have hdm_s : s.core.dense_mode = 0#64 := by
    have := hsp.dense_zero; rw [← hhdr] at this; exact this
  have hcl0_s : s.core.cur_level = 0 := by rw [hcl_s, hl0]; rfl
  have hclr_s : FullLitMarksClear c s :=
    litMarkZero_to_legacy hhdr (hin .lit_mark (by decide)) hmrk_s hsp.lit_mark_zero
  refine hSweep (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, R, rfl, hlen_s,
    ⟨0#64, oom0, fun hpos => by omega, by simpa only [← hdm_s] using hw_leg0⟩,
    hand_s, hdm_s, fun hpos => by omega, hm_f, ?_⟩
  intro r vals' flags' lvl' rsns' trl' tp' te' unass' unfl' wvec' wstk' arena' alen' wlen' wu'
    fred' ni' nr' nb' oom' sc' m' s' hlen' hr hext' _ hll' hw' hnd' _ _ _ hr2 _ hm'
  have hel' : s'.scratch.extend_len ≤ c.extend_cap := hext'.symm ▸ hel_le
  have hsp' : FullSparseInvW c F0 F_cur s' :=
    ⟨hlen', hw', hclr_s, hnd', ⟨hll', hel'⟩, hdm_s⟩
  have hm_open : (SubstMem c.hdr (toFullHdr c s') substArrs (toArrVals s') ⋆
      substExtra c c.hdr (toFullHdr c s') ⋆ R) m' := by
    unfold SubstMem substExtra
    simpa only [sep_assoc] using open_dense substArrs_nodup hlen' hel'
      (substPEx_of_legacy hP.1 hsp') hm'
  exact hQ r (toFullHdr c s') (toArrVals s') m' ⟨by rw [← hhdr]; rfl, by rw [← hhdr]; rfl⟩
    (substHdrBounds_of_legacy hlen' hel') (arrLensOk_of_legacy hlen' (by decide))
    (substSparseInvW_of_legacy hsp') (denseWatchLargeOk_of_legacy hlen' hw'.bcp_ok)
    (by simp [toFullHdr, s', hcl0_s]) hfl_s hr
    (fun h2 => (hr2 h2).2) hm_open

private theorem kissat_substitute_impl (Γ : Env)
    (hBacktrack : Γ.Has "kissat_backtrack" fullBacktrackSpec)
    (hTarjan : Γ.Has "kissat_determine_representatives" Spec.fullTarjanSccSpec)
    (hElimVars : Γ.Has "kissat_substitute_eliminate_vars" Spec.fullSubstElimVarsM6Spec)
    (hRewriteBins : Γ.Has "kissat_substitute_binaries" Spec.fullSubstRewriteBinsSpec)
    (hRewriteAr : Γ.Has "kissat_substitute_clauses" Spec.fullSubstRewriteArSpec)
    (hSweep : Γ.Has "kissat_sparse_collect" fullArenaSweepSpec)
    (hProp : Γ.Has "kissat_search_propagate" PropSearch.Spec.propagateM6Spec) :
    Spec.fullSubstituteM6Spec.Le (Func.wp Γ Src.Substitute.kissat_substitute_body) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨c, F0, ext, s, R, rfl, ⟨hcok, hext_ok, hsp⟩, hm, hQ⟩
  obtain ⟨F_cur, hspW⟩ := hsp.exists_witness
  have hm_open : (SubstM6Mem c.hdr (toFullHdr c s) ext substArrs (toArrVals s) ⋆
      substExtra c c.hdr (toFullHdr c s) ⋆ R) m := by
    unfold SubstM6Mem substExtra
    simpa only [sep_assoc] using open_denseM6 substArrs_nodup hspW.1 hspW.2.2.2.2.1.2
      (substPEx_of_legacy hcok hspW) hm
  have hP_pres : ∀ s_ex s1 s2 : FullState,
      (∀ a ∉ substArrs, (toArrVals s1) a = (toArrVals s_ex) a) →
      s2.core.mrk = s1.core.mrk → s2.core.lit_mark = s1.core.lit_mark →
      s2.scratch.last_learned = s1.scratch.last_learned → s2.core.cur_level = 0 →
      SubstPEx c s_ex (toFullHdr c s1) → SubstPEx c s2 (toFullHdr c s2) := by
    intro s_ex s1 s2 hout hm1 _ _ hcl0' hP
    have hmrk : s2.core.mrk = s_ex.core.mrk := hm1.trans (hout .mark (by decide))
    exact ⟨hP.1, fun v hv => by rw [hmrk]; exact hP.2.1 v hv,
      frameDecOk_of_level0 (by simp [toFullHdr, hcl0'])⟩
  refine kissat_substitute_wp_framed (substExtra c) Γ SubstShimHFr substShimHFr_ops
    SubstShimExtRel substShimExtRel_ops
    (adapt_backtrack_subst c hBacktrack) (adapt_tarjanSccCall c hTarjan)
    (adapt_elimVarsCall c hElimVars) (adapt_binsCall c hRewriteBins)
    (adapt_clausesCall c hRewriteAr) (adapt_sparseCollect_subst c hSweep)
    (adapt_propSearch c substArrs substArrs_nodup (by decide) denseUnit_sub_subst
      (SubstPEx c) hP_pres hProp)
    (c.hdr, ()) m Q X
    ⟨F0, toFullHdr c s, ext, toArrVals s, R, ⟨hcok, hext_ok⟩,
     substHdrBounds_of_legacy hspW.1 hspW.2.2.2.2.1.2, arrLensOk_of_legacy hspW.1 (by decide),
     ⟨F_cur, substSparseInvW_of_legacy hspW⟩, denseWatchLargeOk_of_legacy hspW.1 hspW.2.1.bcp_ok,
     hm_open, ?_⟩
  intro r h' ext' vs' m' hm6' _ _ hb' hlen' ⟨F_cur', hspW'⟩ hr1_wat hl0' hfl' hr h20 hm'
  unfold SubstM6Mem substExtra at hm'
  obtain ⟨s_ex, s', _, _, hP', hhdr', hlen_s', hel_le', hin', hout', _, _, _, _, _, _, _,
    hcl_s', _, hfl_s', _, _, _, _, _, _, hm_out⟩ :=
    reconstruct_denseM6 substArrs_nodup (by decide) hb'.dense hlen'
      (by simpa only [sep_assoc] using hm')
  have hmrk_eq : s'.core.mrk = s_ex.core.mrk := hout' .mark (by decide)
  have hmrk' : ∀ v < c.max_vars, s'.core.mrk[v]?.getD 0#8 = 0#8 := fun v hv => by
    rw [hmrk_eq]; exact hP'.2.1 v hv
  have hcl0' : s'.core.cur_level = 0 := by rw [hcl_s', hl0']; rfl
  exact hQ r ext' s' m'
    (fun hr1 => ⟨hm6'.cfg, hm6'.len, (substSparseInvW_to_legacy hhdr' hlen_s' hcl_s'.symm hel_le'
      hin' hmrk' (frameDecOk_of_level0 hl0') hspW' (hr1_wat hr1)).toSparse⟩)
    hm6'.cfg hm6'.len hlen_s' hel_le' hcl0' (by rw [hfl_s']; exact hfl') hr h20 hm_out

/-! ## 7. Assembled Segment Certificate (`Proof.Substitute.Cert`) -/

/-- Canonical `SegCert` for `Src.Substitute.fns` against `Proof.Substitute.Spec.specs`. -/
public theorem substitute_cert : SegCert Spec.deps Src.Substitute.fns Spec.specs := by
  intro Γ hDeps hOwn
  simp only [TableImpl, Src.Substitute.fns, Src.Substitute.substitute_fns, Spec.specs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_tarjan_pop_scc_impl Γ⟩
  · exact ⟨⟨rfl, rfl, rfl⟩,
      kissat_determine_representatives_impl Γ (Spec.has_kissat_tarjan_pop_scc hOwn)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_eliminate_vars_impl Γ
      (Spec.deps_has_kissat_assign_unit hDeps)
      (Spec.deps_has_kissat_search_propagate hDeps)
      (Spec.deps_has_kissat_weaken_binary hDeps)
      (Spec.deps_has_kissat_deactivate_variable hDeps)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_binaries_impl Γ
      (Spec.deps_has_kissat_assign_unit hDeps)
      (Spec.deps_has_kissat_new_binary_clause hDeps)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_clauses_impl Γ
      (Spec.deps_has_kissat_arena_next hDeps)
      (Spec.deps_has_kissat_assign_unit hDeps)
      (Spec.deps_has_kissat_new_binary_clause hDeps)⟩
  · exact ⟨⟨rfl, rfl, rfl⟩, kissat_substitute_impl Γ
      (Spec.deps_has_kissat_backtrack hDeps)
      (Spec.has_kissat_determine_representatives hOwn)
      (Spec.has_kissat_substitute_eliminate_vars hOwn)
      (Spec.has_kissat_substitute_binaries hOwn)
      (Spec.has_kissat_substitute_clauses hOwn)
      (Spec.deps_has_kissat_sparse_collect hDeps)
      (Spec.deps_has_kissat_search_propagate hDeps)⟩

end LeanQbe.T.Examples.Kissat.Proof.Substitute.Shim
