/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Forward.Deps
import LeanQbe.T.Logic.FrameCalc

/-!
# Shared Invariant & Callee-Bridge Helpers for `kissat_forward_subsume_during_elimination`
(`Proofs.Forward.SubsumeHelpers`)

Zero `Src.*` imports, zero `Proof.*` imports, zero `public section`.
Provides `SubsumeInv` and one-shot `ArrSet` carve/uncarve wrappers for all `8` callees
of `kissat_forward_subsume_during_elimination`, plus flag, header-bit, and cursor update lemmas.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Forward

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Forward
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. Subset Lists & `ArrSet` Carve Helpers -/

public def subReconnectArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .watch_vec, .watch_stk, .wsort]

public def subCollectArrs : List ArrayFieldTag :=
  [.values, .flags, .arena, .red_refs, .scratch_buf]

public def subFlushArrs : List ArrayFieldTag :=
  [.watch_vec, .watch_stk, .wsort]

public def subConnectArrs : List ArrayFieldTag :=
  [.flags, .arena, .watch_vec, .watch_stk, .wsort]

@[expose] public def subFlagsArrs : List ArrayFieldTag := [.flags]
@[expose] public def subArenaArrs : List ArrayFieldTag := [.arena]
@[expose] public def subRrArArrs : List ArrayFieldTag := [.red_refs, .arena]
@[expose] public def subFlRrArArrs : List ArrayFieldTag := [.flags, .red_refs, .arena]
@[expose] public def subFlArArrs : List ArrayFieldTag := [.flags, .arena]

public theorem subReconnectArrs_sub : subReconnectArrs ⊆ forwardSubArrs := by decide
public theorem subReconnectArrs_nodup : subReconnectArrs.Nodup := by decide
public theorem subCollectArrs_sub : subCollectArrs ⊆ forwardSubArrs := by decide
public theorem subCollectArrs_nodup : subCollectArrs.Nodup := by decide
public theorem subFlushArrs_sub : subFlushArrs ⊆ forwardSubArrs := by decide
public theorem subFlushArrs_nodup : subFlushArrs.Nodup := by decide
public theorem subConnectArrs_sub : subConnectArrs ⊆ forwardSubArrs := by decide
public theorem subConnectArrs_nodup : subConnectArrs.Nodup := by decide
public theorem subFlagsArrs_sub : subFlagsArrs ⊆ forwardSubArrs := by decide
public theorem subFlagsArrs_nodup : subFlagsArrs.Nodup := by decide
public theorem subArenaArrs_sub : subArenaArrs ⊆ forwardSubArrs := by decide
public theorem subArenaArrs_nodup : subArenaArrs.Nodup := by decide
public theorem subRrArArrs_sub : subRrArArrs ⊆ forwardSubArrs := by decide
public theorem subRrArArrs_nodup : subRrArArrs.Nodup := by decide
public theorem subFlRrArArrs_sub : subFlRrArArrs ⊆ forwardSubArrs := by decide
public theorem subFlRrArArrs_nodup : subFlRrArArrs.Nodup := by decide
public theorem subFlArArrs_sub : subFlArArrs ⊆ forwardSubArrs := by decide
public theorem subFlArArrs_nodup : subFlArArrs.Nodup := by decide
public theorem subDenseUnit_sub : denseUnitArrs ⊆ forwardSubArrs := by decide
public theorem subDenseUnit_nodup : denseUnitArrs.Nodup := by decide

public theorem sub_sep_carve {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ (P1 ⋆ P2) ⋆ P3 ⋆ P4) m ↔ (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) m := by
  have heq : (P0 ⋆ (P1 ⋆ P2) ⋆ P3 ⋆ P4) = (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) := by ac_rfl
  rw [heq]

public theorem sub_sep_arr1 {P0 P1 P2 P3 P4 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ emp) ⋆ P2) ⋆ P3 ⋆ P4) m ↔ (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) m := by
  have heq : (P0 ⋆ ((P1 ⋆ emp) ⋆ P2) ⋆ P3 ⋆ P4) = (P0 ⋆ P1 ⋆ P3 ⋆ (P2 ⋆ P4)) := by
    simp only [sep_emp]; ac_rfl
  rw [heq]

public theorem sub_sep_arr2 {P0 P1 P2 P3 P4 P5 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ (P2 ⋆ emp)) ⋆ P3) ⋆ P4 ⋆ P5) m ↔ (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5)) m := by
  have heq : (P0 ⋆ ((P1 ⋆ (P2 ⋆ emp)) ⋆ P3) ⋆ P4 ⋆ P5) = (P0 ⋆ P1 ⋆ P2 ⋆ P4 ⋆ (P3 ⋆ P5)) := by
    simp only [sep_emp]; ac_rfl
  rw [heq]

public theorem sub_sep_arr3 {P0 P1 P2 P3 P4 P5 P6 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ emp))) ⋆ P4) ⋆ P5 ⋆ P6) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ (P4 ⋆ P6)) m := by
  have heq : (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ emp))) ⋆ P4) ⋆ P5 ⋆ P6) =
      (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P5 ⋆ (P4 ⋆ P6)) := by
    simp only [sep_emp]; ac_rfl
  rw [heq]

public theorem sub_sep_arr5 {P0 P1 P2 P3 P4 P5 P6 P7 P8 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ emp))))) ⋆ P6) ⋆ P7 ⋆ P8) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P7 ⋆ (P6 ⋆ P8)) m := by
  have heq : (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ emp))))) ⋆ P6) ⋆ P7 ⋆ P8) =
      (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P7 ⋆ (P6 ⋆ P8)) := by
    simp only [sep_emp]; ac_rfl
  rw [heq]

public theorem sub_sep_arr6 {P0 P1 P2 P3 P4 P5 P6 P7 P8 P9 : Mem 64 → Prop} {m : Mem 64} :
    (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ (P6 ⋆ emp)))))) ⋆ P7) ⋆ P8 ⋆ P9) m ↔
    (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8 ⋆ (P7 ⋆ P9)) m := by
  have heq : (P0 ⋆ ((P1 ⋆ (P2 ⋆ (P3 ⋆ (P4 ⋆ (P5 ⋆ (P6 ⋆ emp)))))) ⋆ P7) ⋆ P8 ⋆ P9) =
      (P0 ⋆ P1 ⋆ P2 ⋆ P3 ⋆ P4 ⋆ P5 ⋆ P6 ⋆ P8 ⋆ (P7 ⋆ P9)) := by
    simp only [sep_emp]; ac_rfl
  rw [heq]

/-! ## 2. Unified State Invariant (`SubsumeInv`) -/

/-- Unified invariant threaded through `kissat_forward_subsume_during_elimination`. -/
public structure SubsumeInv (F : FwdExtraFrame) (F0 : CNF Nat) (F_cur : List (List Nat))
    (hp : BitVec 64) (h0 : FullHdr) (vs0 : ArrVals) (R : Mem 64 → Prop)
    (h : FullHdr) (vs : ArrVals) (m : Mem 64) : Prop where
  frame : ForwardDenseFrame h0 h
  bounds : DenseHdrBounds h
  cap : ForwardCapBounds h
  lens : ArrLensOk h forwardSubArrs vs
  wit : CoreWitnessInv F0 F_cur h vs
  lm : LitMarksClear h.max_vars.toNat vs.lit_mark
  nodup : ArenaVarsNodup h.arena_len.toNat vs.arena
  refs : arenaClauseRefs vs.arena h.arena_len.toNat = arenaClauseRefs vs0.arena h0.arena_len.toNat
  gu23 : vs.glue_used[23]? = vs0.glue_used[23]?
  mem : (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m

public theorem SubsumeInv.dense_nz {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64) :
    h.dense_mode ≠ 0#64 := by
  rw [hs.frame.dense_mode]; exact hdm0

public theorem SubsumeInv.denseWatches {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
  have hdm := hs.dense_nz hdm0
  have hmw := hs.wit.watches
  simp only [ModeWatchesInv, hdm, ↓reduceIte] at hmw
  exact hmw

public theorem SubsumeInv.unsat_of_inc {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hinc : h.inconsistent ≠ 0#64) :
    F0.Unsat :=
  hs.wit.ext_sound.2 (hs.wit.inconsistent_sound hinc)

private theorem expectedArrLen_of_cfg {h h' : FullHdr} (hcfg : h.CfgEq h') (a : ArrayFieldTag) :
    expectedArrLen h' a = expectedArrLen h a := by
  have hmv : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have hac : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  have hrc : h'.red_cap = h.red_cap := congrArg FullHdrCfg.red_cap hcfg
  have hsc : h'.scratch_cap = h.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
  have hdc : h'.delayed_cap = h.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
  have hec : h'.extend_cap = h.extend_cap := congrArg FullHdrCfg.extend_cap hcfg
  have hmd : h'.min_depth = h.min_depth := congrArg FullHdrCfg.min_depth hcfg
  cases a <;> simp only [expectedArrLen, hmv, hac, hwc, hrc, hsc, hdc, hec, hmd]

private theorem sub_lens_upd {h h' : FullHdr} {vs vs' : ArrVals}
    (hcfg : h.CfgEq h') (hlen : ArrLensOk h forwardSubArrs vs)
    (hupd : ∀ a ∈ forwardSubArrs, (vs'.get a).length = (vs.get a).length) :
    ArrLensOk h' forwardSubArrs vs' := by
  intro a ha
  rw [expectedArrLen_of_cfg hcfg a, hupd a ha]; exact hlen a ha

private theorem sub_arr_lens_from_sub {h h' : FullHdr} {sub : List ArrayFieldTag}
    {vs vs' : ArrVals} (hcfg : h.CfgEq h')
    (hlen : ArrLensOk h forwardSubArrs vs) (hlen_sub : ArrLensOk h' sub vs')
    (hout : ∀ a ∈ forwardSubArrs, a ∉ sub → vs' a = vs a) :
    ArrLensOk h' forwardSubArrs vs' := by
  intro a ha
  by_cases hm : a ∈ sub
  · exact hlen_sub a hm
  · have heq := hout a ha hm
    have h0a := hlen a ha
    rw [expectedArrLen_of_cfg hcfg a, ← h0a]
    cases a <;> simpa [ArrVals.get] using congrArg List.length heq

/-! ## 3. Pure State-Update Bridges (`flags`, `ant_sz`, `propagated`, `PH_SUBSUME`) -/

public theorem sub_set_flags {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    {fl' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hfl' : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆ F hp h ⋆
      (ArrSet h (forwardSubArrs.filter (· ∉ subFlagsArrs)) vs ⋆ R)) m') :
    let vs' := { vs with flags := fl' }
    SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' := by
  intro vs'
  have hlen' : ArrLensOk h forwardSubArrs vs' := sub_lens_upd rfl hs.lens fun a _ => by
    cases a with
    | flags =>
      have hf := hs.lens .flags (by decide)
      simp only [ArrVals.get, expectedArrLen] at hf
      exact hfl'.trans hf.symm
    | _ => rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs') subFlagsArrs
      subFlagsArrs_sub forwardSubArrs_nodup subFlagsArrs_nodup]
    have hrest : ArrSet h (forwardSubArrs.filter (· ∉ subFlagsArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subFlagsArrs)) vs :=
      ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subFlagsArrs := by
          simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subFlagsArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact sub_sep_arr1.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hlen',
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23, hmem'⟩

public theorem sub_set_ant_sz {F : FwdExtraFrame} (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64} (a : BitVec 64)
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hm' : (Eq ((h.set_ant_sz a).At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m') :
    SubsumeInv F F0 F_cur hp h0 vs0 R (h.set_ant_sz a) vs m' := by
  have hFeq : F hp h = F hp (h.set_ant_sz a) :=
    hF hp h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmem' : (Eq ((h.set_ant_sz a).At hp) ⋆ ArrSet (h.set_ant_sz a) forwardSubArrs vs ⋆
      F hp (h.set_ant_sz a) ⋆ R) m' := by
    rw [← ArrSet.congr_hdr (h' := h.set_ant_sz a) rfl, ← hFeq]; exact hm'
  exact ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
    denseHdrBounds_set_ant_sz hs.bounds a, ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hs.lens,
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23, hmem'⟩

public theorem sub_set_propagated {F : FwdExtraFrame} (hF : FwdFrameOk F)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h0 h : FullHdr}
    {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64} (sp : BitVec 64)
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hsp_le : sp.toNat ≤ h.trail_end.toNat)
    (hm' : (Eq ((h.set_propagated sp).At hp) ⋆ ArrSet h forwardSubArrs vs ⋆ F hp h ⋆ R) m') :
    SubsumeInv F F0 F_cur hp h0 vs0 R (h.set_propagated sp) vs m' := by
  have hFeq : F hp h = F hp (h.set_propagated sp) :=
    hF hp h _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hmem' : (Eq ((h.set_propagated sp).At hp) ⋆ ArrSet (h.set_propagated sp) forwardSubArrs vs ⋆
      F hp (h.set_propagated sp) ⋆ R) m' := by
    rw [← ArrSet.congr_hdr (h' := h.set_propagated sp) rfl, ← hFeq]; exact hm'
  exact ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
    { hs.bounds with propagated_le := hsp_le }, ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hs.lens,
    coreWitnessInv_congr hs.wit rfl rfl rfl rfl rfl rfl hs.wit.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl,
    hs.lm, hs.nodup, hs.refs, hs.gu23, hmem'⟩

public theorem sub_clear_subsume_bit {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m m' : Mem 64}
    {p : Nat} {fl' : List (BitVec 32)}
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (href : p ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hfl' : fl'.length = h.max_vars.toNat)
    (hm' : (Eq (h.At hp) ⋆ array (t := i32) h.flags fl' ⋆
      array (t := i32) h.arena (vs.arena.set p (arenaHdr vs.arena p &&& ~~~0x01000000#32)) ⋆
      F hp h ⋆ (ArrSet h (forwardSubArrs.filter (· ∉ subFlArArrs)) vs ⋆ R)) m') :
    let ar' := vs.arena.set p (arenaHdr vs.arena p &&& ~~~0x01000000#32)
    let vs' := { vs with flags := fl', arena := ar' }
    SubsumeInv F F0 F_cur hp h0 vs0 R h vs' m' := by
  intro ar' vs'
  have har_len : vs.arena.length = h.arena_cap.toNat := hs.lens .arena (by decide)
  have hbits := fwd_bit24_clear_pres (arenaHdr vs.arena p)
  obtain ⟨ha', hrefs', hper'⟩ := arenaClausesInv_update_hdr_pres
    (by rw [har_len]; exact hs.bounds.arena_len_le) hs.wit.arena href hbits.1 hbits.2
  have hnd' : ArenaVarsNodup h.arena_len.toNat ar' := fun r hr hng => by
    rw [hrefs'] at hr
    have hp := hper' r hr
    rw [hp.1] at hng; rw [hp.2.2]; exact hs.nodup r hr hng
  have hwat' : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode ar' vs.watch_vec vs.watch_stk :=
    modeWatchesInv_congr_refs hrefs' hs.wit.watches
  have hgb_eq : ((ar'[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) =
      ((vs.arena[p]?.getD 0#32 &&& 0x00080000#32) != 0#32) := by
    have hwf := hs.wit.arena.refs_wf p href
    have hlt : p < vs.arena.length := by have := hs.bounds.arena_len_le; rw [har_len]; omega
    dsimp only [ar']
    rw [List.getElem?_set_self hlt, Option.getD_some, hbits.1]
    unfold arenaHdr; rfl
  have hsrch' := arenaLargeSrchOk_set_hdr_pres hs.wit.arena href hs.wit.srch_ok hrefs'
    (fun _ hne => List.getElem?_set_ne hne.symm) hgb_eq
  have hw' : CoreWitnessInv F0 F_cur h vs' :=
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl ha' hwat'
      hsrch'
  have hlen' : ArrLensOk h forwardSubArrs vs' := sub_lens_upd rfl hs.lens fun a _ => by
    cases a with
    | flags =>
      have hf := hs.lens .flags (by decide)
      simp only [ArrVals.get, expectedArrLen] at hf
      exact hfl'.trans hf.symm
    | arena => exact List.length_set
    | _ => rfl
  have hmem' : (Eq (h.At hp) ⋆ ArrSet h forwardSubArrs vs' ⋆ F hp h ⋆ R) m' := by
    rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs') subFlArArrs
      subFlArArrs_sub forwardSubArrs_nodup subFlArArrs_nodup]
    have hrest : ArrSet h (forwardSubArrs.filter (· ∉ subFlArArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subFlArArrs)) vs :=
      ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subFlArArrs := by
          simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subFlArArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact sub_sep_arr2.mpr hm'
  exact ⟨hs.frame, hs.bounds, hs.cap, hlen', hw', hs.lm, hnd', hrefs'.trans hs.refs,
    hs.gu23, hmem'⟩

/-! ## 4. One-Shot Callee Bridges (`SubsumeInv` → `SubsumeInv`) -/

public theorem sub_call_reconnect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hRec : Γ.Has "kissat_forward_reconnect_irredundant" (forwardReconnectIrredundantSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      h'.inconsistent = h.inconsistent → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_forward_reconnect_irredundant"
      (Arg.var hp, PUnit.unit) k) m := by
  have hdm := hs.dense_nz hdm0
  have hrok : ReconnectIrredOk h vs.values vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.lens .values (by decide),
     hs.lens .flags (by decide), hs.lens .arena (by decide), hs.lens .watch_vec (by decide),
     hs.lens .watch_stk (by decide), hs.lens .wsort (by decide), hdm⟩
  have hcarve := ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subReconnectArrs
    subReconnectArrs_sub forwardSubArrs_nodup subReconnectArrs_nodup
  have hm := hs.mem
  rw [hcarve] at hm; simp only [subReconnectArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hRec _ m _ X ?_)
  dsimp only [forwardReconnectIrredundantSpecWith, vals, Arg.val]
  refine ⟨h, F_cur, vs.values, vs.flags, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (forwardSubArrs.filter (· ∉ subReconnectArrs)) vs ⋆ R,
    hrok, hs.wit.arena, hs.denseWatches hdm0, hs.nodup, hs.wit.srch_ok, sub_sep_arr6.mp hm, ?_⟩
  intro oom' wl' wu' ag' ni' nr' fl' ar' wvec' wstk' wsort' m' hrok' ha' hdw' hnd' hrefs' hsrch' hm'
  let h' := (((((h.set_oom oom').set_wlen wl').set_wusable wu').set_arena_garbage ag').set_num_irred
    ni').set_num_redundant nr'
  let vs' :=
    { vs with flags := fl', arena := ar', watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hfrStep : ForwardDenseFrame h h' :=
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl, hs.frame.cur_level_zero⟩
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hdm' : h'.dense_mode ≠ 0#64 := hdm
    simp only [ModeWatchesInv, hdm', ↓reduceIte]; exact hdw'
  have hlen' : ArrLensOk h' forwardSubArrs vs' := sub_lens_upd rfl hs.lens fun a _ => by
    cases a with
    | flags =>
      rw [show (vs'.get .flags).length = fl'.length from rfl, hrok'.fl_len]
      exact (hs.lens .flags (by decide)).symm
    | arena =>
      rw [show (vs'.get .arena).length = ar'.length from rfl, hrok'.ar_len]
      exact (hs.lens .arena (by decide)).symm
    | watch_vec =>
      rw [show (vs'.get .watch_vec).length = wvec'.length from rfl, hrok'.wvec_len]
      exact (hs.lens .watch_vec (by decide)).symm
    | watch_stk =>
      rw [show (vs'.get .watch_stk).length = wstk'.length from rfl, hrok'.wstk_len]
      exact (hs.lens .watch_stk (by decide)).symm
    | wsort =>
      rw [show (vs'.get .wsort).length = wsort'.length from rfl, hrok'.wsort_len]
      exact (hs.lens .wsort (by decide)).symm
    | _ => rfl
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs') subReconnectArrs
      subReconnectArrs_sub forwardSubArrs_nodup subReconnectArrs_nodup]
    have hrest : ArrSet h' (forwardSubArrs.filter (· ∉ subReconnectArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subReconnectArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subReconnectArrs := by
          simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subReconnectArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact sub_sep_arr6.mpr hm'
  exact hK h' vs' m' ⟨hs.frame.trans hfrStep, { hs.bounds with wlen_le := hrok'.wlen_le },
    ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
    coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
      hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl ha' hmw'
      hsrch',
    hs.lm, hnd', hrefs'.trans hs.refs, hs.gu23, hmem'⟩ rfl

public theorem sub_call_dedup {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hDedup : Γ.Has "kissat_remove_duplicated_binaries" (removeDuplicatedBinariesSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (ok = false → F0.Unsat) → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_remove_duplicated_binaries"
      (Arg.var hp, PUnit.unit) k) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) dedupBinsArrs
    dedupBinsArrs_subset_forwardSubArrs forwardSubArrs_nodup dedupBinsArrs_nodup] at hm
  refine wp_call_of_spec _ _ (hDedup _ m _ X ?_)
  dsimp only [removeDuplicatedBinariesSpecWith, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, ArrSet h (forwardSubArrs.filter (· ∉ dedupBinsArrs)) vs ⋆ R,
    hs.bounds, fun a ha => hs.lens a (dedupBinsArrs_subset_forwardSubArrs ha), hs.wit, hs.lm,
    hs.frame.cur_level_zero, hs.dense_nz hdm0, sub_sep_carve.mp hm, ?_⟩
  intro ok h' vs' m' hfr' _ har' hb' hlen' hw' hlm' huns hm'
  let vs'' : ArrVals :=
    { vs' with
      arena := vs.arena, tmp_lits := vs.tmp_lits, wsort := vs.wsort,
      glue_used := vs.glue_used, red_refs := vs.red_refs, scratch_buf := vs.scratch_buf }
  have hfr_sub : ∀ a ∈ dedupBinsArrs, vs'' a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hfr_out : ∀ a ∈ forwardSubArrs, a ∉ dedupBinsArrs → vs'' a = vs a := fun a ha hnot => by
    cases a <;> first | rfl | exact absurd ha (by decide) | exact absurd (by decide) hnot
  have hlen'' : ArrLensOk h' forwardSubArrs vs'' :=
    sub_arr_lens_from_sub hfr'.hdr.cfg hs.lens
      (fun a ha => by
        have h1 := hlen' a ha
        have h2 := hfr_sub a ha
        cases a <;> (try exact absurd ha (by decide)) <;>
          simpa [ArrVals.get] using (congrArg List.length h2).trans h1)
      hfr_out
  have hmem'' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs'' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs'') dedupBinsArrs
      dedupBinsArrs_subset_forwardSubArrs forwardSubArrs_nodup dedupBinsArrs_nodup]
    have h1 : ArrSet h' dedupBinsArrs vs'' = ArrSet h' dedupBinsArrs vs' :=
      ArrSet.congr_vals fun a ha => hfr_sub a ha
    have h2 : ArrSet h' (forwardSubArrs.filter (· ∉ dedupBinsArrs)) vs'' =
        ArrSet h (forwardSubArrs.filter (· ∉ dedupBinsArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') hfr'.hdr.cfg]
      exact ArrSet.congr_vals fun a ha => by
        have hmf := List.mem_filter.mp ha
        exact hfr_out a hmf.1 (by simpa using hmf.2)
    rw [h1, h2]; exact sub_sep_carve.mpr hm'
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      rfl rfl rfl rfl rfl rfl har'.symm rfl rfl
  have hnd'' : ArenaVarsNodup h'.arena_len.toNat vs''.arena := by
    change ArenaVarsNodup h'.arena_len.toNat vs.arena
    rw [hfr'.arena_len]; exact hs.nodup
  have hrefs'' : arenaClauseRefs vs''.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    change arenaClauseRefs vs.arena h'.arena_len.toNat = _
    rw [hfr'.arena_len]; exact hs.refs
  exact hK ok h' vs'' m' ⟨hs.frame.trans hfr', hb', forwardCapBounds_of_cfg hfr'.hdr.cfg hs.cap,
    hlen'', hw'', hlm', hnd'', hrefs'', hs.gu23, hmem''⟩ huns

public theorem sub_call_flush_units {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [.bool] → Expr Val Cont rs}
    (hFlush : Γ.Has "kissat_dense_flush_units" (denseFlushUnitsSpecWithFwd F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      (ok = false → F0.Unsat) → wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_dense_flush_units"
      (Arg.var hp, PUnit.unit) k) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) denseUnitArrs
    subDenseUnit_sub forwardSubArrs_nodup subDenseUnit_nodup] at hm
  refine wp_call_of_spec _ _ (hFlush _ m _ X ?_)
  dsimp only [denseFlushUnitsSpecWithFwd, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, ArrSet h (forwardSubArrs.filter (· ∉ denseUnitArrs)) vs ⋆ R,
    hs.bounds, fun a ha => hs.lens a (subDenseUnit_sub ha), hs.wit, hs.nodup,
    hs.frame.cur_level_zero, hs.dense_nz hdm0, sub_sep_carve.mp hm, ?_⟩
  intro ok h' vs' m' hdp' hb' hlen' hw' hnd' hl0' huns hm'
  have hfr' : ForwardDenseFrame h h' := ForwardDenseFrame.of_denseFlushFrame hdp' hl0'
  let vs'' : ArrVals :=
    { vs' with
      lit_mark := vs.lit_mark, tmp_lits := vs.tmp_lits, wsort := vs.wsort,
      glue_used := vs.glue_used, red_refs := vs.red_refs, scratch_buf := vs.scratch_buf }
  have hfr_sub : ∀ a ∈ denseUnitArrs, vs'' a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hfr_out : ∀ a ∈ forwardSubArrs, a ∉ denseUnitArrs → vs'' a = vs a := fun a ha hnot => by
    cases a <;> first | rfl | exact absurd ha (by decide) | exact absurd (by decide) hnot
  have hlen'' : ArrLensOk h' forwardSubArrs vs'' :=
    sub_arr_lens_from_sub hfr'.hdr.cfg hs.lens
      (fun a ha => by
        have h1 := hlen' a ha
        have h2 := hfr_sub a ha
        cases a <;> (try exact absurd ha (by decide)) <;>
          simpa [ArrVals.get] using (congrArg List.length h2).trans h1)
      hfr_out
  have hmem'' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs'' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs'') denseUnitArrs
      subDenseUnit_sub forwardSubArrs_nodup subDenseUnit_nodup]
    have h1 : ArrSet h' denseUnitArrs vs'' = ArrSet h' denseUnitArrs vs' :=
      ArrSet.congr_vals fun a ha => hfr_sub a ha
    have h2 : ArrSet h' (forwardSubArrs.filter (· ∉ denseUnitArrs)) vs'' =
        ArrSet h (forwardSubArrs.filter (· ∉ denseUnitArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') hfr'.hdr.cfg]
      exact ArrSet.congr_vals fun a ha => by
        have hmf := List.mem_filter.mp ha
        exact hfr_out a hmf.1 (by simpa using hmf.2)
    rw [h1, h2]; exact sub_sep_carve.mpr hm'
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  have hmv' : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr'.hdr.cfg
  have hrefs'' : arenaClauseRefs vs''.arena h'.arena_len.toNat =
      arenaClauseRefs vs0.arena h0.arena_len.toNat := by
    change arenaClauseRefs vs'.arena h'.arena_len.toNat = _
    rw [hdp'.arena_refs]; exact hs.refs
  exact hK ok h' vs'' m' ⟨hs.frame.trans hfr', hb', forwardCapBounds_of_cfg hfr'.hdr.cfg hs.cap,
    hlen'', hw'', by rw [hmv']; exact hs.lm, hnd', hrefs'', hs.gu23, hmem''⟩ huns

public theorem sub_call_collect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [i64] → Expr Val Cont rs}
    (hCol : Γ.Has "kissat_forward_collect_and_sort" (forwardCollectAndSortSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : ∀ (ncand : BitVec 64) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      ncand.toNat ≤ h'.red_cap.toNat / 2 →
      (∀ i < ncand.toNat,
        (vs'.red_refs[i]?.getD 0#32).toNat ∈ arenaClauseRefs vs'.arena h'.arena_len.toNat) →
      wp Γ Q X (k (ncand, ())) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_forward_collect_and_sort"
      (Arg.var hp, PUnit.unit) k) m := by
  have hcok : CollectSortOk h vs.values vs.flags vs.arena vs.red_refs vs.scratch_buf :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.cap.red_cap_lt, hs.cap.scratch_cap_lt,
     hs.bounds.cur_vars_le, hs.bounds.arena_len_le, hs.lens .values (by decide),
     hs.lens .flags (by decide), hs.lens .arena (by decide), hs.lens .red_refs (by decide),
     hs.lens .scratch_buf (by decide)⟩
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subCollectArrs
    subCollectArrs_sub forwardSubArrs_nodup subCollectArrs_nodup] at hm
  simp only [subCollectArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hCol _ m _ X ?_)
  dsimp only [forwardCollectAndSortSpecWith, vals, Arg.val]
  refine ⟨h, F_cur, vs.values, vs.flags, vs.arena, vs.red_refs, vs.scratch_buf,
    ArrSet h (forwardSubArrs.filter (· ∉ subCollectArrs)) vs ⋆ R,
    hcok, hs.wit.arena, hs.nodup, hs.wit.srch_ok, sub_sep_arr5.mp hm, ?_⟩
  intro ncand ag' ni' nr' fl' ar' rr' scr' m' hcok' ha' hnd' hrefs' hsrch' hnc hrr hm'
  let h' := ((h.set_arena_garbage ag').set_num_irred ni').set_num_redundant nr'
  let vs' := { vs with flags := fl', arena := ar', red_refs := rr', scratch_buf := scr' }
  have hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk :=
    modeWatchesInv_congr_refs hrefs' hs.wit.watches
  have hlen' : ArrLensOk h' forwardSubArrs vs' := sub_lens_upd rfl hs.lens fun a _ => by
    cases a with
    | flags =>
      rw [show (vs'.get .flags).length = fl'.length from rfl, hcok'.fl_len]
      exact (hs.lens .flags (by decide)).symm
    | arena =>
      rw [show (vs'.get .arena).length = ar'.length from rfl, hcok'.ar_len]
      exact (hs.lens .arena (by decide)).symm
    | red_refs =>
      rw [show (vs'.get .red_refs).length = rr'.length from rfl, hcok'.rr_len]
      exact (hs.lens .red_refs (by decide)).symm
    | scratch_buf =>
      rw [show (vs'.get .scratch_buf).length = scr'.length from rfl, hcok'.scr_len]
      exact (hs.lens .scratch_buf (by decide)).symm
    | _ => rfl
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs') subCollectArrs
      subCollectArrs_sub forwardSubArrs_nodup subCollectArrs_nodup]
    have hrest : ArrSet h' (forwardSubArrs.filter (· ∉ subCollectArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subCollectArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subCollectArrs := by simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subCollectArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact sub_sep_arr5.mpr hm'
  exact hK ncand h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
     { denseHdrBounds_set_arena_garbage hs.bounds ag' with max_vars_lt := hs.bounds.max_vars_lt },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl ha' hwat'
       hsrch',
     hs.lm, hnd', hrefs'.trans hs.refs, hs.gu23, hmem'⟩ hnc hrr

public theorem sub_call_flush_large {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {h0 h : FullHdr} {vs0 vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hFl : Γ.Has "kissat_forward_flush_large" (forwardFlushLargeSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.red_refs = vs.red_refs → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64]) "kissat_forward_flush_large"
      (Arg.var hp, PUnit.unit) k) m := by
  have hfok : FlushLargeOk h vs.watch_vec vs.watch_stk vs.wsort :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le, hs.bounds.wlen_le,
     hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide), hs.lens .wsort (by decide)⟩
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subFlushArrs
    subFlushArrs_sub forwardSubArrs_nodup subFlushArrs_nodup] at hm
  simp only [subFlushArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hFl _ m _ X ?_)
  dsimp only [forwardFlushLargeSpecWith, vals, Arg.val]
  refine ⟨h, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (forwardSubArrs.filter (· ∉ subFlushArrs)) vs ⋆ R,
    hfok, (hs.denseWatches hdm0).layout, sub_sep_arr3.mp hm, ?_⟩
  intro wlen' wu' wvec' wstk' wsort' m' hfok' _ _ hmode' hm'
  let h' := (h.set_wlen wlen').set_wusable wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hlen' : ArrLensOk h' forwardSubArrs vs' := sub_lens_upd rfl hs.lens fun a _ => by
    cases a with
    | watch_vec =>
      rw [show (vs'.get .watch_vec).length = wvec'.length from rfl, hfok'.wvec_len]
      exact (hs.lens .watch_vec (by decide)).symm
    | watch_stk =>
      rw [show (vs'.get .watch_stk).length = wstk'.length from rfl, hfok'.wstk_len]
      exact (hs.lens .watch_stk (by decide)).symm
    | wsort =>
      rw [show (vs'.get .wsort).length = wsort'.length from rfl, hfok'.wsort_len]
      exact (hs.lens .wsort (by decide)).symm
    | _ => rfl
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs') subFlushArrs
      subFlushArrs_sub forwardSubArrs_nodup subFlushArrs_nodup]
    have hrest : ArrSet h' (forwardSubArrs.filter (· ∉ subFlushArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subFlushArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subFlushArrs := by simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subFlushArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact sub_sep_arr3.mpr hm'
  exact hK h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
     { hs.bounds with wlen_le := hfok'.wlen_le },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl hs.wit.arena
       (hmode' F_cur h.arena_len.toNat vs.arena hs.wit.watches) hs.wit.srch_ok,
     hs.lm, hs.nodup, hs.refs, hs.gu23, hmem'⟩ rfl

public theorem sub_call_check_clause {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {cr : BitVec 32} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [.bool] → Expr Val Cont rs}
    (hChk : Γ.Has "kissat_forward_check_clause" (forwardCheckClauseSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hK : ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.red_refs = vs.red_refs → (ok = false → F0.Unsat) →
      wp Γ Q X (k (ok, ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_forward_check_clause"
      (Arg.var hp, Arg.var cr, PUnit.unit) k) m := by
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) checkClauseArrs
    checkClauseArrs_subset_forwardSubArrs forwardSubArrs_nodup checkClauseArrs_nodup] at hm
  refine wp_call_of_spec _ _ (hChk _ m _ X ?_)
  dsimp only [forwardCheckClauseSpecWith, vals, Arg.val]
  refine ⟨h, F0, F_cur, vs, ArrSet h (forwardSubArrs.filter (· ∉ checkClauseArrs)) vs ⋆ R,
    hs.bounds, fun a ha => hs.lens a (checkClauseArrs_subset_forwardSubArrs ha), hs.wit, hs.lm,
    hs.nodup, hs.frame.cur_level_zero, hs.dense_nz hdm0, href, sub_sep_carve.mp hm, ?_⟩
  intro ok h' vs' m' hfr' hb' hlen' hw' hlm' hnd' hrefs' huns hgu23' hm'
  let vs'' : ArrVals := { vs' with red_refs := vs.red_refs, scratch_buf := vs.scratch_buf }
  have hfr_sub : ∀ a ∈ checkClauseArrs, vs'' a = vs' a := fun a ha => by
    cases a <;> first | rfl | exact absurd ha (by decide)
  have hfr_out : ∀ a ∈ forwardSubArrs, a ∉ checkClauseArrs → vs'' a = vs a := fun a ha hnot => by
    cases a <;> first | rfl | exact absurd ha (by decide) | exact absurd (by decide) hnot
  have hlen'' : ArrLensOk h' forwardSubArrs vs'' :=
    sub_arr_lens_from_sub hfr'.hdr.cfg hs.lens
      (fun a ha => by
        have h1 := hlen' a ha
        have h2 := hfr_sub a ha
        cases a <;> (try exact absurd ha (by decide)) <;>
          simpa [ArrVals.get] using (congrArg List.length h2).trans h1)
      hfr_out
  have hmem'' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs'' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs'') checkClauseArrs
      checkClauseArrs_subset_forwardSubArrs forwardSubArrs_nodup checkClauseArrs_nodup]
    have h1 : ArrSet h' checkClauseArrs vs'' = ArrSet h' checkClauseArrs vs' :=
      ArrSet.congr_vals fun a ha => hfr_sub a ha
    have h2 : ArrSet h' (forwardSubArrs.filter (· ∉ checkClauseArrs)) vs'' =
        ArrSet h (forwardSubArrs.filter (· ∉ checkClauseArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') hfr'.hdr.cfg]
      exact ArrSet.congr_vals fun a ha => by
        have hmf := List.mem_filter.mp ha
        exact hfr_out a hmf.1 (by simpa using hmf.2)
    rw [h1, h2]; exact sub_sep_carve.mpr hm'
  have hw'' : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr hw' rfl rfl rfl rfl rfl rfl hw'.inconsistent_sound
      rfl rfl rfl rfl rfl rfl rfl rfl rfl
  exact hK ok h' vs'' m' ⟨hs.frame.trans hfr', hb', forwardCapBounds_of_cfg hfr'.hdr.cfg hs.cap,
    hlen'', hw'', hlm', hnd', hrefs'.trans hs.refs,
    by change vs'.glue_used[23]? = vs0.glue_used[23]?; rw [hgu23']; exact hs.gu23,
    hmem''⟩ rfl huns

public theorem sub_call_connect {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {cr : BitVec 32} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [] → Expr Val Cont rs}
    (hConn : Γ.Has "kissat_forward_connect_subsumer" (forwardConnectSubsumerSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m) (hdm0 : h0.dense_mode ≠ 0#64)
    (href : cr.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hK : ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
      SubsumeInv F F0 F_cur hp h0 vs0 R h' vs' m' →
      vs'.red_refs = vs.red_refs → wp Γ Q X (k ()) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_forward_connect_subsumer"
      (Arg.var hp, Arg.var cr, PUnit.unit) k) m := by
  have hcok : ConnectSubsumerOk h vs.flags vs.arena vs.watch_vec vs.watch_stk vs.wsort :=
    ⟨hs.bounds.max_vars_lt, hs.bounds.arena_cap_lt, hs.bounds.wcap_lt, hs.bounds.cur_vars_le,
     hs.bounds.arena_len_le, hs.bounds.wlen_le, hs.lens .flags (by decide),
     hs.lens .arena (by decide), hs.lens .watch_vec (by decide), hs.lens .watch_stk (by decide),
     hs.lens .wsort (by decide), hs.dense_nz hdm0⟩
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subConnectArrs
    subConnectArrs_sub forwardSubArrs_nodup subConnectArrs_nodup] at hm
  simp only [subConnectArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hConn _ m _ X ?_)
  dsimp only [forwardConnectSubsumerSpecWith, vals, Arg.val]
  refine ⟨h, F_cur, vs.flags, vs.arena, vs.watch_vec, vs.watch_stk, vs.wsort,
    ArrSet h (forwardSubArrs.filter (· ∉ subConnectArrs)) vs ⋆ R,
    hcok, hs.wit.arena, hs.denseWatches hdm0, href, sub_sep_arr5.mp hm, ?_⟩
  intro oom' wl' wu' wvec' wstk' wsort' m' hcok' hdw' hm'
  let h' := ((h.set_oom oom').set_wlen wl').set_wusable wu'
  let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hdm' : h'.dense_mode ≠ 0#64 := hs.dense_nz hdm0
    simp only [ModeWatchesInv, hdm', ↓reduceIte]; exact hdw'
  have hlen' : ArrLensOk h' forwardSubArrs vs' := sub_lens_upd rfl hs.lens fun a _ => by
    cases a with
    | watch_vec =>
      rw [show (vs'.get .watch_vec).length = wvec'.length from rfl, hcok'.wvec_len]
      exact (hs.lens .watch_vec (by decide)).symm
    | watch_stk =>
      rw [show (vs'.get .watch_stk).length = wstk'.length from rfl, hcok'.wstk_len]
      exact (hs.lens .watch_stk (by decide)).symm
    | wsort =>
      rw [show (vs'.get .wsort).length = wsort'.length from rfl, hcok'.wsort_len]
      exact (hs.lens .wsort (by decide)).symm
    | _ => rfl
  have hmem' : (Eq (h'.At hp) ⋆ ArrSet h' forwardSubArrs vs' ⋆ F hp h' ⋆ R) m' := by
    rw [ArrSet.carve (h := h') (as := forwardSubArrs) (vs := vs') subConnectArrs
      subConnectArrs_sub forwardSubArrs_nodup subConnectArrs_nodup]
    have hrest : ArrSet h' (forwardSubArrs.filter (· ∉ subConnectArrs)) vs' =
        ArrSet h (forwardSubArrs.filter (· ∉ subConnectArrs)) vs := by
      rw [← ArrSet.congr_hdr (h := h) (h' := h') rfl]
      exact ArrSet.congr_vals fun a ha => by
        have hnot : a ∉ subConnectArrs := by simpa [List.mem_filter] using (List.mem_filter.mp ha).2
        cases a <;> first | rfl | exact absurd (by decide) hnot
    rw [hrest]; simp only [subConnectArrs, ArrSet.cons, ArrSet.nil, arrAtom]
    exact sub_sep_arr5.mpr hm'
  exact hK h' vs' m'
    ⟨hs.frame.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl,
      hs.frame.cur_level_zero⟩,
     { hs.bounds with wlen_le := hcok'.wlen_le },
     ⟨hs.cap.red_cap_lt, hs.cap.scratch_cap_lt⟩, hlen',
     coreWitnessInv_update_arena_watches_lvl0 hs.wit hs.frame.cur_level_zero rfl
       hs.frame.cur_level_zero rfl hs.wit.inconsistent_sound rfl rfl rfl rfl rfl rfl hs.wit.arena
       hmw' hs.wit.srch_ok,
     hs.lm, hs.nodup, hs.refs, hs.gu23, hmem'⟩ rfl

public theorem sub_call_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {F : FwdExtraFrame} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp : BitVec 64} {cr : BitVec 32} {h0 h : FullHdr} {vs0 vs : ArrVals}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hNext : Γ.Has "kissat_arena_next" (arenaNextSpecWith F))
    (hs : SubsumeInv F F0 F_cur hp h0 vs0 R h vs m)
    (hK : wp Γ Q X (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cr.toNat), ())) m) :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cr, PUnit.unit) k) m := by
  have haok : ArenaOk h vs.arena :=
    ⟨hs.bounds.arena_len_le, hs.lens .arena (by decide), by
      have := hs.bounds.arena_cap_lt; unfold dimacsBound at this; omega⟩
  have hm := hs.mem
  rw [ArrSet.carve (h := h) (as := forwardSubArrs) (vs := vs) subArenaArrs
    subArenaArrs_sub forwardSubArrs_nodup subArenaArrs_nodup] at hm
  simp only [subArenaArrs, ArrSet.cons, ArrSet.nil, arrAtom] at hm
  refine wp_call_of_spec _ _ (hNext _ m _ X ?_)
  dsimp only [arenaNextSpecWith, vals, Arg.val]
  exact ⟨h, vs.arena, ArrSet h (forwardSubArrs.filter (· ∉ subArenaArrs)) vs ⋆ R,
    haok, sub_sep_arr1.mp hm, hK⟩

end LeanQbe.T.Examples.Kissat.Proofs.Forward
