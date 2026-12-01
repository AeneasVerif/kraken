/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Probe.Spec
public import LeanQbe.T.Examples.Kissat.Src.Probe
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Probe.Calls
import LeanQbe.T.Examples.Kissat.Proofs.Probe.kissat_probe_delta_ticks
import LeanQbe.T.Examples.Kissat.Proofs.Probe.kissat_probe
import LeanQbe.T.Examples.Kissat.Proof.Dense.ShimBase
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeM6
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts3
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts4
import LeanQbe.T.Examples.Kissat.Proof.Spec.Tactics
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy Bridge Shims for `Kissat.Proof.Probe` (`Proof.Probe.Shim`)

Bridges canonical `Proofs.Probe` FrameCalc proofs onto `Proof.Probe.Spec`:
- `kissat_probe_delta_ticks` via `dtExtra` (`FullArrs`) + `kissat_probe_delta_ticks_wp_framed`
- `kissat_probe` via `probeExtra` (`Proof.Dense.Shim.denseExtraFrame`) + `kissat_probe_wp_framed`
  and statement-stable `Proof.Dense.Shim` / `Proof.Spec` witness lemmas (`0` direct
  `FullWitnessInv` constructions/destructions; `0` `*_wp` public names).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proof.Probe.Shim

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Probe
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge
open LeanQbe.T.Examples.Kissat.Proof.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Probe

/-! ## 1. Common Spatial & Invariant Bridges -/

private def probeExtra (c : FullCfg) : ProbeExtraFrame :=
  Proof.Dense.Shim.denseExtraFrame c probeArrs (fun _ _ => FullM6HdrCfgOk c)

private theorem probeExtra_ok (c : FullCfg) : ProbeExtraFrameOk (probeExtra c) :=
  fun _ _ _ hfr => Proof.Dense.Shim.denseExtraFrame_congr hfr (fun _ => Iff.rfl)

private theorem probeArrs_nodup : probeArrs.Nodup := by decide

private theorem min_stk_not_mem_probeArrs : ArrayFieldTag.min_stk ∉ probeArrs := by decide

private theorem probeHdrBounds_of_legacy {c : FullCfg} {s : FullState}
    (hlen : FullState.LengthsOk c s) (hext : s.scratch.extend_len ≤ c.extend_cap) :
    ProbeHdrBounds (toFullHdr c s) :=
  have hcap := Proof.Dense.Shim.hdr_cap_toNat_eqs c s
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hexl := Proof.Dense.Shim.hdr_extend_len_toNat (c := c) (s := s) hext
  { dense := Proof.Dense.Shim.denseHdrBounds_of_legacy hlen
    caps := Proof.Dense.Shim.denseM6CapBounds_of_legacy c s
    tmp_len_le := by rw [hcur.2.2.2.2.2.1, hcap.1]; exact hlen.core_ok.tmp_len_le
    min_clr_len_le := by rw [hcur.2.2.2.2.2.2, hcap.1]; exact hlen.core_ok.min_clr_len_le
    extend_cap_lt := by rw [hcap.2.2.2.2.2.2.1]; exact c.hext
    red_cap_lt := by rw [hcap.2.2.2.2.2.1]; exact c.hred
    extend_len_le := by rw [hexl, hcap.2.2.2.2.2.2.1]; exact hext }

private theorem coreWitness_of_arrEq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {c : FullCfg} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h)
    (harr : ∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a)
    (hcw : CoreWitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur (toFullHdr c s) (toArrVals s) := by
  subst hh
  exact coreWitnessInv_congr_vals
    (harr .values (by decide)) (harr .level (by decide)) (harr .reason (by decide))
    (harr .trail (by decide)) (harr .trail_pos (by decide)) (harr .frame_trail (by decide))
    (harr .watch_vec (by decide)) (harr .arena (by decide)) (harr .watch_stk (by decide)) hcw

private theorem denseWatch_of_arrEq {c : FullCfg} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h)
    (harr : ∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a)
    (hwat : DenseWatchLargeOk h vs) :
    DenseWatchLargeOk (toFullHdr c s) (toArrVals s) := by
  subst hh
  exact Proofs.Dense.denseWatchLargeOk_congr hwat rfl rfl rfl rfl
    (harr .arena (by decide)) (harr .watch_vec (by decide)) (harr .watch_stk (by decide))

private theorem probeMarksZero_of_legacy {c : FullCfg} {s : FullState}
    (hlm : FullLitMarksClear c s) :
    ProbeMarksZero (toFullHdr c s) (toArrVals s).mark (toArrVals s).lit_mark := by
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars :=
    (Proof.Dense.Shim.hdr_cap_toNat_eqs c s).1
  exact ⟨fun v hv => hlm.1 v (hmv ▸ hv), fun l hl => hlm.2 l (hmv ▸ hl)⟩

private theorem probeMarksZero_to_legacy {c : FullCfg} {s : FullState} {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h) (harr : ∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a)
    (hmz : ProbeMarksZero h vs.mark vs.lit_mark) :
    FullLitMarksClear c s := by
  subst hh
  have hmv : (toFullHdr c s).max_vars.toNat = c.max_vars :=
    (Proof.Dense.Shim.hdr_cap_toNat_eqs c s).1
  refine ⟨fun v hv => ?_, fun l hl => ?_⟩
  · have hmrk : s.core.mrk = vs.mark := harr .mark (by decide)
    rw [hmrk]; exact hmz.1 v (hmv ▸ hv)
  · have hlmk : s.core.lit_mark = vs.lit_mark := harr .lit_mark (by decide)
    rw [hlmk]; exact hmz.2 l (hmv ▸ hl)

private theorem probeSparseInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    (hsp : FullSparseInv c F0 s) (hcl0 : s.core.cur_level = 0) :
    ProbeSparseInv F0 (toFullHdr c s) (toArrVals s) := by
  rcases hsp with ⟨hcore, hlm, hand, hext, hdm⟩
  rcases hcore with ⟨hlen, ⟨F_cur, hw⟩⟩
  have hcw := Proof.Dense.Shim.coreWitnessInv_of_legacy hlen hw
  have hwat := Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen hw.bcp_ok
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcl : (toFullHdr c s).cur_level = 0#64 := by
    have hte : s.core.cur_level ≤ s.core.trail_end := by omega
    have hl0 := Proof.Dense.Shim.hdr_cur_level_toNat hlen hte
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  exact ⟨F_cur,
    { witness := hcw
      watch_ok := hwat
      cur_level_zero := hcl
      marks_clear := probeMarksZero_of_legacy hlm
      arena_nodup := by
        rw [hcur.2.1]; exact Proof.Dense.Shim.arenaVarsNodup_of_legacy hand
      last_learned := by
        rw [hcur.2.1]; exact Proof.Dense.Shim.lastLearnedWf_of_legacy hext.1
      dense_zero := by simp [toFullHdr, hdm] }⟩

private theorem probeDenseInv_of_legacy {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    (hdn : FullDenseInv c F0 s) :
    ProbeDenseInv F0 (toFullHdr c s) (toArrVals s) := by
  rcases hdn with ⟨hcore, hlm, hand, hext, hcl0, hdm⟩
  rcases hcore with ⟨hlen, ⟨F_cur, hw⟩⟩
  have hcw := Proof.Dense.Shim.coreWitnessInv_of_legacy hlen hw
  have hwat := Proof.Dense.Shim.denseWatchLargeOk_of_legacy hlen hw.bcp_ok
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcl : (toFullHdr c s).cur_level = 0#64 := by
    have hte : s.core.cur_level ≤ s.core.trail_end := by omega
    have hl0 := Proof.Dense.Shim.hdr_cur_level_toNat hlen hte
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    omega
  exact ⟨F_cur,
    { witness := hcw
      watch_ok := hwat
      cur_level_zero := hcl
      marks_clear := probeMarksZero_of_legacy hlm
      arena_nodup := by
        rw [hcur.2.1]; exact Proof.Dense.Shim.arenaVarsNodup_of_legacy hand
      last_learned := by
        rw [hcur.2.1]; exact Proof.Dense.Shim.lastLearnedWf_of_legacy hext.1
      dense_nz := by simp [toFullHdr, hdm] }⟩

private theorem probeSparseInv_to_legacy {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h) (hlen : FullState.LengthsOk c s)
    (hcl_eq : h.cur_level.toNat = s.core.cur_level)
    (hext : s.scratch.extend_len ≤ c.extend_cap)
    (harr : ∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a)
    (hsp : ProbeSparseInv F0 h vs) :
    FullSparseInv c F0 s ∧ s.core.cur_level = 0 := by
  rcases hsp with ⟨F_cur, hspW⟩
  have hcw := coreWitness_of_arrEq hh harr hspW.witness
  have hwat := denseWatch_of_arrEq hh harr hspW.watch_ok
  have hfd : Proof.Dense.Shim.FrameDecOk (toFullHdr c s) s.core.frame_dec :=
    Proof.Dense.Shim.frameDecOk_of_level0 (hh ▸ hspW.cur_level_zero)
  have hcl0 : s.core.cur_level = 0 := by
    rw [← hcl_eq, hspW.cur_level_zero]; rfl
  have hcl_toNat : (toFullHdr c s).cur_level.toNat = s.core.cur_level := hh ▸ hcl_eq
  have hfw := Proof.Dense.Shim.coreWitnessInv_to_legacy hlen hcl_toNat hfd hcw hwat
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hand : FullArenaVarsNodup s := by
    apply Proof.Dense.Shim.arenaVarsNodup_to_legacy
    have har : s.core.arena = vs.arena := harr .arena (by decide)
    rw [← hcur.2.1, har, hh]; exact hspW.arena_nodup
  have hll : FullLastLearnedWf s := by
    apply Proof.Dense.Shim.lastLearnedWf_to_legacy
    have har : s.core.arena = vs.arena := harr .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := harr .last_learned (by decide)
    rw [← hcur.2.1, har, hll_eq, hh]; exact hspW.last_learned
  have hdm : s.core.dense_mode = 0#64 := by
    have := hspW.dense_zero; rw [← hh] at this; exact this
  exact ⟨⟨⟨hlen, ⟨F_cur, hfw⟩⟩, probeMarksZero_to_legacy hh harr hspW.marks_clear,
    hand, ⟨hll, hext⟩, hdm⟩, hcl0⟩

private theorem probeDenseInv_to_legacy {c : FullCfg} {F0 : CNF Nat} {s : FullState}
    {h : FullHdr} {vs : ArrVals}
    (hh : toFullHdr c s = h) (hlen : FullState.LengthsOk c s)
    (hcl_eq : h.cur_level.toNat = s.core.cur_level)
    (hext : s.scratch.extend_len ≤ c.extend_cap)
    (harr : ∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a)
    (hdn : ProbeDenseInv F0 h vs) :
    FullDenseInv c F0 s := by
  rcases hdn with ⟨F_cur, hdW⟩
  have hcw := coreWitness_of_arrEq hh harr hdW.witness
  have hwat := denseWatch_of_arrEq hh harr hdW.watch_ok
  have hfd : Proof.Dense.Shim.FrameDecOk (toFullHdr c s) s.core.frame_dec :=
    Proof.Dense.Shim.frameDecOk_of_level0 (hh ▸ hdW.cur_level_zero)
  have hcl0 : s.core.cur_level = 0 := by
    rw [← hcl_eq, hdW.cur_level_zero]; rfl
  have hcl_toNat : (toFullHdr c s).cur_level.toNat = s.core.cur_level := hh ▸ hcl_eq
  have hfw := Proof.Dense.Shim.coreWitnessInv_to_legacy hlen hcl_toNat hfd hcw hwat
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hand : FullArenaVarsNodup s := by
    apply Proof.Dense.Shim.arenaVarsNodup_to_legacy
    have har : s.core.arena = vs.arena := harr .arena (by decide)
    rw [← hcur.2.1, har, hh]; exact hdW.arena_nodup
  have hll : FullLastLearnedWf s := by
    apply Proof.Dense.Shim.lastLearnedWf_to_legacy
    have har : s.core.arena = vs.arena := harr .arena (by decide)
    have hll_eq : s.scratch.last_learned = vs.last_learned := harr .last_learned (by decide)
    rw [← hcur.2.1, har, hll_eq, hh]; exact hdW.last_learned
  have hdm : s.core.dense_mode ≠ 0#64 := by
    have := hdW.dense_nz; rw [← hh] at this; exact this
  exact ⟨⟨hlen, ⟨F_cur, hfw⟩⟩, probeMarksZero_to_legacy hh harr hdW.marks_clear,
    hand, ⟨hll, hext⟩, hcl0, hdm⟩

private theorem m6HdrCfgEq_refl (h : FullHdr) : h.CfgEq h := FullHdr.CfgEq.refl h

private theorem toFullHdr_cfgEq {c : FullCfg} (s s' : FullState) :
    (toFullHdr c s).CfgEq (toFullHdr c s') := rfl

private theorem probeView_of_coreScratch {c : FullCfg} {s s' : FullState}
    (hc : s'.core = s.core) (hp : M6HdrScratchPres s s') :
    probeView (toFullHdr c s') = probeView (toFullHdr c s) := by
  rcases hp with ⟨⟨⟨_, hext⟩, _⟩, _⟩
  simp only [probeView, toFullHdr, hc, hext]

private theorem probeCoreArrsEq_of_pres {s s' : FullState} {vs : ArrVals}
    (hc : s'.core = s.core) (hp : M6HdrScratchPres s s')
    (harr : ∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a) :
    ProbeCoreArrsEq vs (toArrVals s') := by
  rcases hp with ⟨⟨⟨hll, _⟩, _⟩, hdel, _⟩
  dsimp only [ProbeCoreArrsEq, toArrVals]
  rw [hc, hll, hdel]
  exact ⟨harr .values (by decide), harr .lit_mark (by decide), harr .mark (by decide),
    harr .flags (by decide), harr .level (by decide), harr .reason (by decide),
    harr .trail (by decide), harr .trail_pos (by decide), harr .tmp_lits (by decide),
    harr .min_clr (by decide), harr .frame_trail (by decide), harr .frame_dec (by decide),
    harr .watch_vec (by decide), harr .repr (by decide), harr .arena (by decide),
    harr .watch_stk (by decide), harr .last_learned (by decide), harr .delayed (by decide)⟩

private theorem reconstruct_probeMem {c : FullCfg} {hp : BitVec 64} {h : FullHdr}
    {ext : List (BitVec 64)} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hb : DenseHdrBounds h) (hl : ArrLensOk h probeArrs vs)
    (hm : (ProbeMem hp h ext vs ⋆ probeExtra c hp h ⋆ R) m) :
    ∃ s : FullState,
      hp = c.hdr ∧ FullM6HdrCfgOk c ∧ toFullHdr c s = h ∧
      FullState.LengthsOk c s ∧ s.scratch.extend_len ≤ c.extend_cap ∧
      (∀ a ∈ probeArrs, (toArrVals s).get a = vs.get a) ∧
      h.cur_level.toNat = s.core.cur_level ∧
      s.core.fuel = h.fuel ∧
      (FullM6HdrMem c ext s ⋆ R) m := by
  unfold ProbeMem probeExtra at hm
  obtain ⟨_, s, rfl, _, hcok, rfl, hlen, hext_len, harr, _,
    _, _, _, _, _, _, _, hcl_eq, _, hfu, _, _, _, _, _, _, hm_m6⟩ :=
    Proof.Dense.Shim.reconstruct_denseM6 probeArrs_nodup min_stk_not_mem_probeArrs
      hb hl (by simpa only [sep_assoc] using hm)
  exact ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq.symm, hfu, hm_m6⟩

private theorem open_probeMem {c : FullCfg} {ext : List (BitVec 64)} {s : FullState}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hcok : FullM6HdrCfgOk c) (hlen : FullState.LengthsOk c s)
    (hext : s.scratch.extend_len ≤ c.extend_cap)
    (hm : (FullM6HdrMem c ext s ⋆ R) m) :
    (ProbeMem c.hdr (toFullHdr c s) ext (toArrVals s) ⋆
      probeExtra c c.hdr (toFullHdr c s) ⋆ R) m := by
  have hm_open := Proof.Dense.Shim.open_denseM6 (P_ex := fun _ _ => FullM6HdrCfgOk c)
    probeArrs_nodup hlen hext hcok hm
  unfold ProbeMem probeExtra
  simpa only [sep_assoc] using hm_open

private theorem scratchPres_trans {s0 s1 s2 : FullState}
    (h01 : M6HdrScratchPres s0 s1) (h12 : M6HdrScratchPres s1 s2) :
    M6HdrScratchPres s0 s2 := by
  rcases h01 with ⟨⟨⟨hl01, he01⟩, hw1_01, hw2_01, htm01, hsb01, has01, hrs01, hss01⟩,
    hd01, hdl01⟩
  rcases h12 with ⟨⟨⟨hl12, he12⟩, hw1_12, hw2_12, htm12, hsb12, has12, hrs12, hss12⟩,
    hd12, hdl12⟩
  exact ⟨⟨⟨hl12.trans hl01, he12.trans he01⟩,
    hw1_12.trans hw1_01, hw2_12.trans hw2_01, htm12.trans htm01, hsb12.trans hsb01,
    has12.trans has01, hrs12.trans hrs01, hss12.trans hss01⟩,
    hd12.trans hd01, hdl12.trans hdl01⟩

private theorem scratchPres_refl (s : FullState) : M6HdrScratchPres s s :=
  ⟨⟨⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩

/-! ## 2. Row 0 Bridge: `kissat_probe_delta_ticks` (`dtExtra`) -/

private def dtExtra (c : FullCfg) (s0 : FullState) : ProbeExtraFrame :=
  fun hp h m =>
    ∃ s', (hp = c.hdr ∧ h = toFullHdr c s' ∧ s'.core = s0.core ∧
      FullState.LengthsOk c s' ∧ M6HdrScratchPres s0 s') ∧ FullArrs c s' m

private theorem dtExtra_to_m6Mem {c : FullCfg} {s0 : FullState} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ dtExtra c s0 hp h ⋆ R) m) :
    ∃ s1, hp = c.hdr ∧ h = toFullHdr c s1 ∧ s1.core = s0.core ∧
      FullState.LengthsOk c s1 ∧ M6HdrScratchPres s0 s1 ∧ (FullM6HdrMem c ext s1 ⋆ R) m := by
  unfold dtExtra at hm
  rw [sep_comm (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext) _, sep_assoc, sep_ex_l] at hm
  obtain ⟨s1, hm1⟩ := hm
  rw [sep_pure_l] at hm1
  obtain ⟨⟨rfl, rfl, hc1, hlen1, hpres1⟩, hm2⟩ := hm1
  refine ⟨s1, rfl, rfl, hc1, hlen1, hpres1, ?_⟩
  rw [fullM6HdrMem_hdr_ext c ext s1 R]
  rw [← sep_assoc, sep_comm (FullArrs c s1), sep_assoc] at hm2
  exact hm2

private theorem m6Mem_to_dtExtra {c : FullCfg} {s0 s' : FullState} {ext' : List (BitVec 64)}
    {R : Mem 64 → Prop} {m' : Mem 64}
    (hc' : s'.core = s0.core) (hlen' : FullState.LengthsOk c s')
    (hpres' : M6HdrScratchPres s0 s')
    (hm' : (FullM6HdrMem c ext' s' ⋆ R) m') :
    (Eq ((toFullHdr c s').At c.hdr) ⋆ array64 (c.hdr - 2304#64) ext' ⋆
      dtExtra c s0 c.hdr (toFullHdr c s') ⋆ R) m' := by
  rw [fullM6HdrMem_hdr_ext c ext' s' R, ← sep_assoc] at hm'
  exact sep_mono (fun _ => sep_mono_r (fun _ hx => ⟨s', ⟨rfl, rfl, hc', hlen', hpres'⟩, hx⟩)) hm'

private theorem dtGetWm_bridge {Γ : Env} (c : FullCfg) (s0 : FullState)
    (hWm : Γ.Has "kissat_get_watermark" (m6HdrW2aSpec [i64] [i64])) :
    Γ.Has "kissat_get_watermark"
      (dtGetWmSpec (dtExtra c s0) (fun _ _ => True) Proof.Dense.Shim.M6ExtW2aRelLegacy) := by
  rintro ⟨hp, kind, ⟨⟩⟩ m Q X ⟨h, ext, R, _, hm6, hm, hQ⟩
  obtain ⟨s1, rfl, rfl, hc1, hlen1, hpres1, hm_m6⟩ := dtExtra_to_m6Mem hm
  refine hWm (c.hdr, kind, ()) m Q X ?_
  refine m6HdrW2aSpec_of rfl (fullM6HdrCfgOk_of_m6Geom hm6) (m6HdrExtOk_of_m6Geom hm6)
    hlen1 hm_m6 ?_
  intro ⟨r, ⟨⟩⟩ ext' s2 m' hc2 hlen2 hpres2 hext2 hw2a2 hm2
  have hm6' : M6Geom c.hdr ext' := ⟨hm6.cfg, hext2⟩
  have hc2' : s2.core = s0.core := hc2.trans hc1
  have hpres2' := scratchPres_trans hpres1 hpres2
  exact hQ r (toFullHdr c s2) ext' m' hm6' trivial hw2a2
    (m6Mem_to_dtExtra hc2' hlen2 hpres2' hm2)

private theorem kissat_probe_delta_ticks_impl {Γ : Env}
    (hWm : Γ.Has "kissat_get_watermark" (m6HdrW2aSpec [i64] [i64])) :
    Proof.Probe.Spec.fullProbeDticksM6HdrSpec.Le
      (Func.wp Γ Src.Probe.kissat_probe_delta_ticks_body) := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X hs
  obtain ⟨c, ext, s0, R, harg, hcfg, hext, hlen, hm, hpost⟩ := m6HdrW2aSpec_elim hs
  change hp = c.hdr at harg
  subst harg
  apply kissat_probe_delta_ticks_wp_framed Γ (dtExtra c s0) (fun _ _ => True) (fun _ => trivial)
    Proof.Dense.Shim.M6ExtW2aRelLegacy Proof.Dense.Shim.m6ExtW2aRelLegacy_refl
    (dtGetWm_bridge c s0 hWm) (c.hdr, initial, ()) m Q X
  refine ⟨toFullHdr c s0, ext, R, ⟨hcfg, hext⟩,
    m6Mem_to_dtExtra rfl hlen (scratchPres_refl s0) hm, ?_⟩
  intro r h' ext' m' hm6' _ hw2a' hm'
  obtain ⟨s', _, hh', hc', hlen', hpres', hm'_m6⟩ := dtExtra_to_m6Mem hm'
  exact hpost (r, ()) ext' s' m' hc' hlen' hpres' hm6'.len hw2a' hm'_m6

/-! ## 3. Framed Callee Bridges (`ProbeFramedDeps Γ (probeExtra c)`) -/

private theorem m6W2a_to_probeHPres {Γ : Env} {fn : String} {args rs : List Ty} (c : FullCfg)
    (hCall : Γ.Has fn (Proof.Spec.m6HdrW2aSpec args rs)) :
    Γ.Has fn (probeHPresSpec args rs (probeExtra c)) := by
  rintro ⟨hp, rest⟩ m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, _, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  refine hCall (c.hdr, rest) m Q X ?_
  refine m6HdrW2aSpec_of rfl hcok (m6HdrExtOk_of_m6Geom hm6) hlen hm_m6 ?_
  intro r ext' s' m' hc' hlen' hpres' hext' _ hm'
  have hext_len' : s'.scratch.extend_len ≤ c.extend_cap := by
    rw [hpres'.1.1.2]; exact hext_len
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (probeView_of_coreScratch hc' hpres') (toFullHdr_cfgEq s s')
    (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (congrArg FullCoreState.fuel hc') (congrArg FullCoreState.probing hc')
    (probeCoreArrsEq_of_pres hc' hpres' harr) (open_probeMem hcok hlen' hext_len' hm')

private theorem m6W2a_to_probeWm {Γ : Env} {fn : String} {extraArgs rs : List Ty} (c : FullCfg)
    (hCall : Γ.Has fn (Proof.Spec.m6HdrW2aSpec (i64 :: extraArgs) rs)) :
    Γ.Has fn (probeWmCallSpec extraArgs rs (probeExtra c)) := by
  rintro ⟨hp, kind, rest⟩ m Q X ⟨h, ext, vs, R, _, hm6, hb, hl, hm, hQ⟩
  exact m6W2a_to_probeHPres c hCall (hp, kind, rest) m Q X ⟨h, ext, vs, R, hm6, hb, hl, hm, hQ⟩

private theorem m6Classify_bridge {Γ : Env} (c : FullCfg)
    (hCls : Γ.Has "kissat_classify" Proof.Internal.Spec.fullUpdateClassifyFidSpec) :
    Γ.Has "kissat_classify" (classifySpecWith (probeExtra c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, _, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  refine hCls (c.hdr, ()) m Q X ?_
  refine m6HdrW2aSpec_of rfl hcok (m6HdrExtOk_of_m6Geom hm6) hlen hm_m6 ?_
  intro _ ext' s' m' hc' hlen' hpres' hext' _ hm'
  have hext_len' : s'.scratch.extend_len ≤ c.extend_cap := by
    rw [hpres'.1.1.2]; exact hext_len
  have hsp' := probeSparseInv_of_core (probeView_of_coreScratch hc' hpres')
    (probeCoreArrsEq_of_pres hc' hpres' harr) hsp
  exact hQ (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (congrArg FullCoreState.fuel hc') hsp' (open_probeMem hcok hlen' hext_len' hm')

private theorem scaleDelta_bridge {Γ : Env} (c : FullCfg)
    (hSc : Γ.Has "kissat_scale_delta_probe" Proof.Limits.Spec.schedScaleDeltaSpec) :
    Γ.Has "kissat_scale_delta_probe" (scaleDeltaProbeSpecWith (probeExtra c)) := by
  rintro ⟨hp, delta, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hb, hl, hm, hQ⟩
  obtain ⟨s, rfl, _, rfl, hlen, _, _, _, _, hm_m6⟩ := reconstruct_probeMem hb.dense hl hm
  have hm_full := Proof.Dense.Shim.fullM6_focus_fullMem hm_m6
  exact hSc (c.hdr, delta, ()) m Q X ⟨c, s, array64 (c.hdr - 2304#64) ext ⋆ R,
    rfl, hlen, hm_full, hQ⟩

private theorem hasFactorCands_bridge {Γ : Env} (c : FullCfg)
    (hHf : Γ.Has "kissat_has_factor_candidates" Proof.Factor.Spec.step13HasFactorCandsSpec) :
    Γ.Has "kissat_has_factor_candidates" (hasFactorCandidatesSpecWith (probeExtra c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, ext, vs, R, _, hb, hl, hm, hQ⟩
  obtain ⟨s, rfl, _, rfl, hlen, _, _, _, _, hm_m6⟩ := reconstruct_probeMem hb.dense hl hm
  have hm_full := Proof.Dense.Shim.fullM6_focus_fullMem hm_m6
  exact hHf (c.hdr, ()) m Q X ⟨c, s, array64 (c.hdr - 2304#64) ext ⋆ R,
    rfl, hlen, hm_full, hQ⟩

private theorem enterDense_bridge {Γ : Env} (c : FullCfg)
    (hEn : Γ.Has "kissat_enter_dense_mode" Proof.Dense.Spec.fullEnterDenseM6Spec) :
    Γ.Has "kissat_enter_dense_mode" (probeEnterDenseCallSpec [] (probeExtra c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  obtain ⟨hsp_leg, _⟩ := probeSparseInv_to_legacy rfl hlen hcl_eq hext_len harr hsp
  refine hEn (c.hdr, ()) m Q X ⟨c, F0, ext, s, R, rfl, hcok, m6HdrExtOk_of_m6Geom hm6,
    hlen, hsp_leg.1, hsp_leg.2.1, hsp_leg.2.2.1, hsp_leg.2.2.2.1,
    (fun hc => absurd hsp_leg.2.2.2.2 hc), hm_m6, ?_⟩
  intro ok ext' s' m' hcok' hext' _ hlen' _ _ hext_ok' hcv' hfl' hdn' hsp' hm'
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
  have hcv_hdr : (toFullHdr c s').cur_vars = (toFullHdr c s).cur_vars := by
    apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hcur.1, hcv']
  exact hQ ok (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_ok'.2)
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    hcv_hdr hfl' (fun hok => probeDenseInv_of_legacy (hdn' hok))
    (fun hok => probeSparseInv_of_legacy (hsp' hok).1 (hsp' hok).2)
    (open_probeMem hcok' hlen' hext_ok'.2 hm')

private theorem enterDenseEx_bridge {Γ : Env} (c : FullCfg)
    (hEn : Γ.Has "kissat_enter_dense_mode_extended" Proof.Dense.Spec.fullEnterDenseExM6Spec) :
    Γ.Has "kissat_enter_dense_mode_extended" (probeEnterDenseCallSpec [.bool] (probeExtra c)) := by
  rintro ⟨hp, conn, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  obtain ⟨hsp_leg, _⟩ := probeSparseInv_to_legacy rfl hlen hcl_eq hext_len harr hsp
  refine hEn (c.hdr, conn, ()) m Q X ⟨c, F0, ext, s, R, rfl, hcok, m6HdrExtOk_of_m6Geom hm6,
    hlen, hsp_leg.1, hsp_leg.2.1, hsp_leg.2.2.1, hsp_leg.2.2.2.1,
    (fun hc => absurd hsp_leg.2.2.2.2 hc), hm_m6, ?_⟩
  intro ok ext' s' m' hcok' hext' _ hlen' _ _ hext_ok' hcv' hfl' hdn' hsp' hm'
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
  have hcv_hdr : (toFullHdr c s').cur_vars = (toFullHdr c s).cur_vars := by
    apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hcur.1, hcv']
  exact hQ ok (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_ok'.2)
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    hcv_hdr hfl' (fun hok => probeDenseInv_of_legacy (hdn' hok).1)
    (fun hok => probeSparseInv_of_legacy (hsp' hok).1 (hsp' hok).2)
    (open_probeMem hcok' hlen' hext_ok'.2 hm')

private theorem fwdRoundtrip_bridge {Γ : Env} (c : FullCfg)
    (hFwd : Γ.Has "kissat_forward_dense_roundtrip"
      Proof.Forward.Spec.fullDenseBinRoundtripFidSpec) :
    Γ.Has "kissat_forward_dense_roundtrip" (probeFwdRoundtripSpecWith (probeExtra c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  have hdn_leg := probeDenseInv_to_legacy rfl hlen hcl_eq hext_len harr hdn
  rcases hdn_leg with ⟨⟨_, ⟨F_cur, hfw⟩⟩, hlm, hand, hext_ok, hcl0, hdm⟩
  have hm_full := Proof.Dense.Shim.fullM6_focus_fullMem hm_m6
  refine hFwd (c.hdr, ()) m Q X ⟨c, F0, F_cur, s, array64 (c.hdr - 2304#64) ext ⋆ R,
    rfl, hlen, hfw, hlm, hand, hext_ok, hm_full, ?_⟩
  intro s' m' hlen' hfw' hlm' hand' hext_ok' _ hcv' hcl' hdm' _ _ _ _ _ hfu' _ _ _ _ _ _ _
    hpr' _ _ _ _ _ hm'
  have hm_m6' := Proof.Dense.Shim.fullM6_unfocus_fullMem hm'
  have hdn_leg' : FullDenseInv c F0 s' :=
    ⟨⟨hlen', ⟨F_cur, hfw'⟩⟩, hlm', hand', hext_ok', hcl'.trans hcl0, by rw [hdm']; exact hdm⟩
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
  have hcv_hdr : (toFullHdr c s').cur_vars = (toFullHdr c s).cur_vars := by
    apply BitVec.eq_of_toNat_eq; rw [hcur'.1, hcur.1, hcv']
  exact hQ (toFullHdr c s') (toArrVals s') m' (toFullHdr_cfgEq s s')
    (probeHdrBounds_of_legacy hlen' hext_ok'.2)
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (probeDenseInv_of_legacy hdn_leg') hcv_hdr hfu' hpr'
    (open_probeMem hcok hlen' hext_ok'.2 hm_m6')

private theorem resumeSparse_bridge {Γ : Env} (c : FullCfg)
    (hRes : Γ.Has "kissat_resume_sparse_nosort" Proof.Dense.Spec.fullRebuildWatchesM6Spec) :
    Γ.Has "kissat_resume_sparse_nosort" (probeResumeSparseSpecWith (probeExtra c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  have hdn_leg := probeDenseInv_to_legacy rfl hlen hcl_eq hext_len harr hdn
  refine hRes (c.hdr, ()) m Q X ⟨c, F0, ext, s, R, rfl, hcok, m6HdrExtOk_of_m6Geom hm6,
    hdn_leg, hm_m6, ?_⟩
  intro r ext' s' m' ⟨hcok', hext', hsp'⟩ hcl0' hfl' hr h20 hm'
  have hlen' := hsp'.1.lengths
  have hext_len' := hsp'.2.2.2.1.2
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (probeSparseInv_of_legacy hsp' hcl0') hfl' hr h20
    (open_probeMem hcok' hlen' hext_len' hm')

private theorem transRed_bridge {Γ : Env} (c : FullCfg)
    (hTr : Γ.Has "kissat_transitive_reduction" Proof.Transitive.Spec.fullTransitiveM6Spec) :
    Γ.Has "kissat_transitive_reduction" (probeTransRedSpecWith (probeExtra c)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  obtain ⟨hsp_leg, _⟩ := probeSparseInv_to_legacy rfl hlen hcl_eq hext_len harr hsp
  refine hTr (c.hdr, tl, ()) m Q X ⟨c, F0, ext, s, R, rfl, hcok, m6HdrExtOk_of_m6Geom hm6,
    hsp_leg, hm_m6, ?_⟩
  intro r ext' s' m' ⟨hext', _⟩ hsp' _ _ ⟨hcl0', hpr'⟩ hfl' hr h20 hm'
  have hlen' := hsp'.1.lengths
  have hext_len' := hsp'.2.2.2.1.2
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (probeSparseInv_of_legacy hsp' hcl0') hfl' hpr' hr h20
    (open_probeMem hcok hlen' hext_len' hm')

private theorem subst_bridge {Γ : Env} (c : FullCfg)
    (hSub : Γ.Has "kissat_substitute" Proof.Substitute.Spec.fullSubstituteM6Spec) :
    Γ.Has "kissat_substitute" (probeSparseM6CallSpec [] (probeExtra c) false) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  obtain ⟨hsp_leg, _⟩ := probeSparseInv_to_legacy rfl hlen hcl_eq hext_len harr hsp
  refine hSub (c.hdr, ()) m Q X ⟨c, F0, ext, s, R, rfl, ⟨hcok, m6HdrExtOk_of_m6Geom hm6, hsp_leg⟩,
    hm_m6, ?_⟩
  intro r ext' s' m' hinv' hcok' hext' hlen' hext_len' hcl0' hfl' hr h20 hm'
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    hfl' hr h20 (fun hr1 => probeSparseInv_of_legacy (hinv' hr1).2.2 hcl0')
    (open_probeMem hcok' hlen' hext_len' hm')

private theorem backbone_bridge {Γ : Env} (c : FullCfg)
    (hBb : Γ.Has "kissat_binary_clauses_backbone" Proof.Backbone.Spec.fullBackboneM6Spec) :
    Γ.Has "kissat_binary_clauses_backbone" (probeSparseM6CallSpec [i64] (probeExtra c)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  obtain ⟨hsp_leg, _⟩ := probeSparseInv_to_legacy rfl hlen hcl_eq hext_len harr hsp
  refine hBb (c.hdr, tl, ()) m Q X ⟨c, F0, ext, s, R, rfl, hcok, m6HdrExtOk_of_m6Geom hm6,
    hsp_leg, hm_m6, ?_⟩
  intro r ext' s' m' ⟨hext', _⟩ hsp' _ _ ⟨hcl0', _⟩ hfl' hr h20 hm'
  have hlen' := hsp'.1.lengths
  have hext_len' := hsp'.2.2.2.1.2
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    hfl' hr h20 (probeSparseInv_of_legacy hsp' hcl0')
    (open_probeMem hcok hlen' hext_len' hm')

private theorem vivify_bridge {Γ : Env} (c : FullCfg)
    (hViv : Γ.Has "kissat_vivify" Proof.Vivify.Spec.vivifyM6HdrSpec) :
    Γ.Has "kissat_vivify" (probeSparseM6CallSpec [] (probeExtra c)) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hsp, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  obtain ⟨hsp_leg, _⟩ := probeSparseInv_to_legacy rfl hlen hcl_eq hext_len harr hsp
  refine hViv (c.hdr, ()) m Q X ⟨c, F0, ext, s, R, rfl, hcok, m6HdrExtOk_of_m6Geom hm6,
    hsp_leg, hm_m6, ?_⟩
  intro r ext' s' m' ⟨hext', _⟩ hsp' ⟨hcl0', _⟩ hfl' hr h20 hm'
  have hlen' := hsp'.1.lengths
  have hext_len' := hsp'.2.2.2.1.2
  exact hQ r (toFullHdr c s') ext' (toArrVals s') m'
    ⟨hm6.cfg, hext'⟩ (toFullHdr_cfgEq s s') (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    hfl' hr h20 (probeSparseInv_of_legacy hsp' hcl0')
    (open_probeMem hcok hlen' hext_len' hm')

private theorem cong_bridge {Γ : Env} (c : FullCfg)
    (hCg : Γ.Has "kissat_congruence" Proof.Congruence.Spec.fullCongruenceDenseSpec) :
    Γ.Has "kissat_congruence" (probeDenseCallSpec [i64] true (probeExtra c)) := by
  rintro ⟨hp, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  have hdn_leg := probeDenseInv_to_legacy rfl hlen hcl_eq hext_len harr hdn
  have hm_full := Proof.Dense.Shim.fullM6_focus_fullMem hm_m6
  refine hCg (c.hdr, tl, ()) m Q X ⟨c, F0, s, array64 (c.hdr - 2304#64) ext ⋆ R,
    rfl, hdn_leg, hm_full, ?_⟩
  intro r s' m' hdn' hcv' hfu' hr h20 hm'
  have hlen' := hdn'.1.lengths
  have hext_len' := hdn'.2.2.2.1.2
  have hm_m6' := Proof.Dense.Shim.fullM6_unfocus_fullMem hm'
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
  have hcv_le : (toFullHdr c s).cur_vars.toNat ≤ (toFullHdr c s').cur_vars.toNat := by
    rw [hcur.1, hcur'.1, hcv']; exact Nat.le_refl _
  exact hQ r (toFullHdr c s') (toArrVals s') m' (toFullHdr_cfgEq s s')
    (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (probeDenseInv_of_legacy hdn') hcv_le
    (by dsimp only [toFullHdr]; rw [hfu']; exact Nat.le_refl _) hr h20
    (open_probeMem hcok hlen' hext_len' hm_m6')

private theorem sweep_bridge {Γ : Env} (c : FullCfg)
    (hSw : Γ.Has "kissat_sweep" Proof.Sweep.Spec.fullSweepDenseM6Spec) :
    Γ.Has "kissat_sweep" (probeDenseCallSpec [i64, i64] true (probeExtra c)) := by
  rintro ⟨hp, b, tl, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  have hdn_leg := probeDenseInv_to_legacy rfl hlen hcl_eq hext_len harr hdn
  have hm_full := Proof.Dense.Shim.fullM6_focus_fullMem hm_m6
  refine hSw (c.hdr, b, tl, ()) m Q X ⟨c, F0, s, array64 (c.hdr - 2304#64) ext ⋆ R,
    rfl, hdn_leg, hm_full, ?_⟩
  intro r s' m' hdn' hcv' hfl' hr h20 hm'
  have hlen' := hdn'.1.lengths
  have hext_len' := hdn'.2.2.2.1.2
  have hm_m6' := Proof.Dense.Shim.fullM6_unfocus_fullMem hm'
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
  have hcv_le : (toFullHdr c s).cur_vars.toNat ≤ (toFullHdr c s').cur_vars.toNat := by
    rw [hcur.1, hcur'.1, hcv']; exact Nat.le_refl _
  exact hQ r (toFullHdr c s') (toArrVals s') m' (toFullHdr_cfgEq s s')
    (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (probeDenseInv_of_legacy hdn') hcv_le hfl' hr h20
    (open_probeMem hcok hlen' hext_len' hm_m6')

private theorem factor_bridge {Γ : Env} (c : FullCfg)
    (hFac : Γ.Has "kissat_factor" Proof.Factor.Spec.fullFactorHeapSpec) :
    Γ.Has "kissat_factor" (probeDenseCallSpec [i64] false (probeExtra c)) := by
  rintro ⟨hp, b, ⟨⟩⟩ m Q X ⟨F0, h, ext, vs, R, hm6, hb, hl, hdn, hm, hQ⟩
  obtain ⟨s, rfl, hcok, rfl, hlen, hext_len, harr, hcl_eq, _, hm_m6⟩ :=
    reconstruct_probeMem hb.dense hl hm
  have hdn_leg := probeDenseInv_to_legacy rfl hlen hcl_eq hext_len harr hdn
  have hm_full := Proof.Dense.Shim.fullM6_focus_fullMem hm_m6
  refine hFac (c.hdr, b, ()) m Q X ⟨c, F0, s, array64 (c.hdr - 2304#64) ext ⋆ R,
    rfl, hdn_leg, hm_full, ?_⟩
  intro r s' m' hdn' hcv' hfu' hr hm'
  have hlen' := hdn'.1.lengths
  have hext_len' := hdn'.2.2.2.1.2
  have hm_m6' := Proof.Dense.Shim.fullM6_unfocus_fullMem hm'
  have hcur := Proof.Dense.Shim.hdr_cur_toNat_eqs c s hlen
  have hcur' := Proof.Dense.Shim.hdr_cur_toNat_eqs c s' hlen'
  have hcv_le : (toFullHdr c s).cur_vars.toNat ≤ (toFullHdr c s').cur_vars.toNat := by
    rw [hcur.1, hcur'.1]; exact hcv'
  exact hQ r (toFullHdr c s') (toArrVals s') m' (toFullHdr_cfgEq s s')
    (probeHdrBounds_of_legacy hlen' hext_len')
    (Proof.Dense.Shim.arrLensOk_of_legacy hlen' min_stk_not_mem_probeArrs)
    (probeDenseInv_of_legacy hdn') hcv_le
    (by dsimp only [toFullHdr]; rw [hfu']; exact Nat.le_refl _) hr
    (fun hc => absurd (hr ▸ hc) (by decide))
    (open_probeMem hcok hlen' hext_len' hm_m6')

private theorem mkProbeShimDeps {Γ : Env} (c : FullCfg)
    (hDeps : Γ.Sat Proof.Probe.Spec.deps) (hOwn : Γ.Sat Proof.Probe.Spec.specs) :
    ProbeFramedDeps Γ (probeExtra c) :=
  have hTiers : Γ.Sat Proof.Tiers.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hDense : Γ.Sat Proof.Dense.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hInt : Γ.Sat Proof.Internal.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hCong : Γ.Sat Proof.Congruence.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hFwd : Γ.Sat Proof.Forward.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hSub : Γ.Sat Proof.Substitute.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hBb : Γ.Sat Proof.Backbone.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hSw : Γ.Sat Proof.Sweep.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hFac : Γ.Sat Proof.Factor.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hViv : Γ.Sat Proof.Vivify.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hTr : Γ.Sat Proof.Transitive.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hF64 : Γ.Sat Proof.Float64.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  have hLim : Γ.Sat Proof.Limits.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  { probeDt := m6W2a_to_probeHPres c <| Proof.Probe.Spec.has_kissat_probe_delta_ticks hOwn
  , delaying := m6W2a_to_probeHPres c <| Proof.Tiers.Spec.has_kissat_delaying hTiers
  , reduceDelay := m6W2a_to_probeHPres c <| Proof.Tiers.Spec.has_kissat_reduce_delay hTiers
  , bumpDelay := m6W2a_to_probeHPres c <| Proof.Tiers.Spec.has_kissat_bump_delay hTiers
  , getWm := m6W2a_to_probeWm c <| Proof.Tiers.Spec.has_kissat_get_watermark hTiers
  , setWm := m6W2a_to_probeWm c <| Proof.Tiers.Spec.has_kissat_set_watermark hTiers
  , enterDense := enterDense_bridge c <| Proof.Dense.Spec.has_kissat_enter_dense_mode hDense
  , enterDenseEx := enterDenseEx_bridge c <|
      Proof.Dense.Spec.has_kissat_enter_dense_mode_extended hDense
  , fwdRoundtrip := fwdRoundtrip_bridge c <|
      Proof.Forward.Spec.has_kissat_forward_dense_roundtrip hFwd
  , resumeSparse := resumeSparse_bridge c <|
      Proof.Dense.Spec.has_kissat_resume_sparse_nosort hDense
  , transRed := transRed_bridge c <| Proof.Transitive.Spec.has_kissat_transitive_reduction hTr
  , nlogpown := hF64.has
      (e := ⟨"kissat_nlogpown", [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
      (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure2Spec_xfree
  , f64Mul := hF64.has
      (e := ⟨"f64u_mul", [i64, i64], [i64], Proof.Float64.Spec.f64uPure2Spec, true⟩)
      (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure2Spec_xfree
  , f64ToU64 := hF64.has
      (e := ⟨"f64u_to_u64", [i64], [i64], Proof.Float64.Spec.f64uPure1Spec, true⟩)
      (by simp [Proof.Float64.Spec.specs]) Proof.Float64.Spec.f64uPure1Spec_xfree
  , scaleDeltaProbe := scaleDelta_bridge c <| hLim.has
      (e := ⟨"kissat_scale_delta_probe", [i64, i64], [i64],
        Proof.Limits.Spec.schedScaleDeltaSpec, true⟩)
      (by simp [Proof.Limits.Spec.specs]) Proof.Limits.Spec.schedScaleDeltaSpec_xfree
  , classify := m6Classify_bridge c <| Proof.Internal.Spec.has_kissat_classify hInt
  , congruence := cong_bridge c <| Proof.Congruence.Spec.has_kissat_congruence hCong
  , substitute := subst_bridge c <| Proof.Substitute.Spec.has_kissat_substitute hSub
  , backbone := backbone_bridge c <| Proof.Backbone.Spec.has_kissat_binary_clauses_backbone hBb
  , vivify := vivify_bridge c <| Proof.Vivify.Spec.has_kissat_vivify hViv
  , sweep := sweep_bridge c <| Proof.Sweep.Spec.has_kissat_sweep hSw
  , hasFactorCands := hasFactorCands_bridge c <|
      Proof.Factor.Spec.has_kissat_has_factor_candidates hFac
  , factor := factor_bridge c <| Proof.Factor.Spec.has_kissat_factor hFac }

/-! ## 4. Row 1 Bridge (`kissat_probe`) & Public Segment Certificate -/

private theorem kissat_probe_impl {Γ : Env}
    (hDeps : Γ.Sat Proof.Probe.Spec.deps) (hOwn : Γ.Sat Proof.Probe.Spec.specs) :
    Proof.Probe.Spec.fullProbeM6Spec.Le (Func.wp Γ Src.Probe.kissat_probe_body) := by
  rintro ⟨hp, initial, ⟨⟩⟩ m Q X ⟨c, F0, ext, s, R, hhp, hinv, hcl0, hm, hpost⟩
  subst hhp
  rcases hinv with ⟨hcok, hext, hsp⟩
  have hlen := hsp.1.lengths
  have hext_len := hsp.2.2.2.1.2
  have hm6 : M6Geom c.hdr ext := ⟨hcok, hext⟩
  have hm_in := open_probeMem hcok hlen hext_len hm
  apply kissat_probe_wp_framed Γ (probeExtra c) (probeExtra_ok c) (mkProbeShimDeps c hDeps hOwn)
    (c.hdr, initial, ()) m Q X
  refine ⟨F0, toFullHdr c s, ext, toArrVals s, R, hm6,
    probeHdrBounds_of_legacy hlen hext_len,
    Proof.Dense.Shim.arrLensOk_of_legacy hlen min_stk_not_mem_probeArrs,
    probeSparseInv_of_legacy hsp hcl0, hm_in, ?_⟩
  intro r h' ext' vs' m' hm6' _ hb' hl' hfl' hr h20 hsp' hm'
  obtain ⟨s', _, hcok', rfl, hlen', hext_len', harr', hcl_eq', hfu', hm_m6'⟩ :=
    reconstruct_probeMem hb'.dense hl' hm'
  have hfl_leg : s'.core.fuel.toNat ≤ s.core.fuel.toNat := by
    rw [hfu']; exact hfl'
  refine hpost r ext' s' m' hlen' (m6HdrExtOk_of_m6Geom hm6') hfl_leg hr h20 ?_ hm_m6'
  intro hr1
  obtain ⟨hsp'_leg, hcl0'⟩ :=
    probeSparseInv_to_legacy rfl hlen' hcl_eq' hext_len' harr' (hsp' hr1)
  exact ⟨⟨hcok', m6HdrExtOk_of_m6Geom hm6', hsp'_leg⟩, hcl0'⟩

public theorem probe_cert :
    SegCert Proof.Probe.Spec.deps Src.Probe.fns Proof.Probe.Spec.specs := by
  intro Γ hDeps hOwn
  have hTiers : Γ.Sat Proof.Tiers.Spec.specs :=
    fun e he => hDeps e (by simp [Proof.Probe.Spec.deps, he])
  unfold Src.Probe.fns Proof.Probe.Spec.specs
  refine ⟨?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of
      (kissat_probe_delta_ticks_impl (Proof.Tiers.Spec.has_kissat_get_watermark hTiers))
  · exact SpecEntry.Impl.of (kissat_probe_impl hDeps hOwn)

end LeanQbe.T.Examples.Kissat.Proof.Probe.Shim
