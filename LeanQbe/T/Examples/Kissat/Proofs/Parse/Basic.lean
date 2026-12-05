/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Parse.Base
public import LeanQbe.T.Examples.Kissat.Proofs.Parse.TumbleHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Array
import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Framing, `ArrSet`, `FullHdr.d`, and `ParseSparseInvW` Helpers (`Proofs.Parse.Basic`)

Provides:
1. Footprint subset/nodup lemmas and `ArrSet` carve/merge helpers for `activateArrs`,
   `tumbleFinishArrs`, `parseClauseArrs`, and `parseArrs`.
2. `FullHdr` ↔ `KissatDimacs` separation splits (`fullHdr_eq_dimacs_sep`, `fullHdr_set_d_sep`)
   and pure `BitVec`/`List` helpers.
3. `CoreWitnessInv` / `ParseHdrBounds` / `ParseSparseInvW` congruence and transition lemmas for
   `d`, `glue_used`, `activate_literal`, `tumble_init`, `tumble_fresh_var`, `tumble_finish`,
   `cons_clause`, `arenaPermEq`, and `defrag_vectors`.

`set_option framecalc.check true`, zero `Proof.*` imports, zero `FullMem`, zero `public section`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Parse

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Parse
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-! ## 1. `ArrayFieldTag` Subsets, `mergeArrVals` & Spatial Carve/Merge -/

public theorem activateArrs_nodup : activateArrs.Nodup := by decide
public theorem tumbleFinishArrs_nodup : tumbleFinishArrs.Nodup := by decide
public theorem parseClauseArrs_nodup : parseClauseArrs.Nodup := by decide
public theorem parseArrs_nodup : parseArrs.Nodup := by decide

public theorem activateArrs_sub_parseClause : activateArrs ⊆ parseClauseArrs := by decide
public theorem tumbleFinishArrs_sub_parse : tumbleFinishArrs ⊆ parseArrs := by decide
public theorem parseClauseArrs_sub_parse : parseClauseArrs ⊆ parseArrs := by decide

/-- Merge updated array values for subset `sub` onto existing `ArrVals`. -/
@[expose] public def mergeArrVals (sub : List ArrayFieldTag) (vs' vs : ArrVals) : ArrVals :=
  ArrVals.ofFn fun a => if a ∈ sub then vs' a else vs a

public theorem mergeArrVals_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∈ sub) : mergeArrVals sub vs' vs a = vs' a := by
  unfold mergeArrVals; rw [ArrVals.get_ofFn]; simp [ha]

public theorem mergeArrVals_not_mem {sub : List ArrayFieldTag} {vs' vs : ArrVals}
    {a : ArrayFieldTag} (ha : a ∉ sub) : mergeArrVals sub vs' vs a = vs a := by
  unfold mergeArrVals; rw [ArrVals.get_ofFn]; simp [ha]

public theorem arrLensOk_merge_sub {as sub : List ArrayFieldTag} {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals}
    (hl_sub : ArrLensOk h' sub vs') (hl_all : ArrLensOk h as vs) :
    ArrLensOk h' as (mergeArrVals sub vs' vs) := fun a ha => by
  by_cases hs : a ∈ sub
  · rw [mergeArrVals_mem hs]; exact hl_sub a hs
  · rw [mergeArrVals_not_mem hs, expectedArrLen_congr_hdr hc a]; exact hl_all a ha

public theorem parseClauseMem_carve_sub (sub : List ArrayFieldTag)
    (hsub : sub ⊆ parseClauseArrs) (hnd : sub.Nodup) (hp : BitVec 64) (h : FullHdr)
    (vs : ArrVals) (Rest : Mem 64 → Prop) (m : Mem 64)
    (hm : (ParseClauseMem hp h vs ⋆ Rest) m) :
    (Eq (h.At hp) ⋆ ArrSet h sub vs ⋆
      (ArrSet h (parseClauseArrs.filter (· ∉ sub)) vs ⋆ Rest)) m := by
  unfold ParseClauseMem at hm
  rw [ArrSet.carve sub hsub parseClauseArrs_nodup hnd] at hm
  framecalc using hm

public theorem parseClauseMem_merge_sub (sub : List ArrayFieldTag)
    (hsub : sub ⊆ parseClauseArrs) (hnd : sub.Nodup) (hp : BitVec 64) {h h' : FullHdr}
    (hc : h.CfgEq h') {vs vs' : ArrVals} {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (parseClauseArrs.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (ParseClauseMem hp h' (mergeArrVals sub vs' vs) ⋆ Rest) m' := by
  let vs'' := mergeArrVals sub vs' vs
  have h1 : ArrSet h' sub vs' = ArrSet h' sub vs'' :=
    ArrSet.congr_vals fun _ ha => (mergeArrVals_mem ha).symm
  have h2 : ArrSet h (parseClauseArrs.filter (· ∉ sub)) vs =
      ArrSet h' (parseClauseArrs.filter (· ∉ sub)) vs'' := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun _ ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (mergeArrVals_not_mem ha.2).symm
  unfold ParseClauseMem
  rw [← ArrSet.merge sub hsub parseClauseArrs_nodup hnd, ← h1, ← h2]
  framecalc using hm'

public theorem parseM6Mem_carve_sub (sub : List ArrayFieldTag)
    (hsub : sub ⊆ parseArrs) (hnd : sub.Nodup) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) (Rest : Mem 64 → Prop) (m : Mem 64)
    (hm : (ParseM6Mem hp h ext vs ⋆ Rest) m) :
    (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h sub vs ⋆
      (ArrSet h (parseArrs.filter (· ∉ sub)) vs ⋆ Rest)) m := by
  unfold ParseM6Mem at hm
  rw [ArrSet.carve sub hsub parseArrs_nodup hnd] at hm
  framecalc using hm

public theorem parseM6Mem_merge_sub (sub : List ArrayFieldTag)
    (hsub : sub ⊆ parseArrs) (hnd : sub.Nodup) (hp : BitVec 64) {h h' : FullHdr}
    (hc : h.CfgEq h') {ext' : List (BitVec 64)} {vs vs' : ArrVals}
    {Rest : Mem 64 → Prop} {m' : Mem 64}
    (hm' : (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' sub vs' ⋆
      (ArrSet h (parseArrs.filter (· ∉ sub)) vs ⋆ Rest)) m') :
    (ParseM6Mem hp h' ext' (mergeArrVals sub vs' vs) ⋆ Rest) m' := by
  let vs'' := mergeArrVals sub vs' vs
  have h1 : ArrSet h' sub vs' = ArrSet h' sub vs'' :=
    ArrSet.congr_vals fun _ ha => (mergeArrVals_mem ha).symm
  have h2 : ArrSet h (parseArrs.filter (· ∉ sub)) vs =
      ArrSet h' (parseArrs.filter (· ∉ sub)) vs'' := by
    rw [ArrSet.congr_hdr hc]
    exact ArrSet.congr_vals fun _ ha => by
      simp only [List.mem_filter, decide_eq_true_eq] at ha
      exact (mergeArrVals_not_mem ha.2).symm
  unfold ParseM6Mem
  rw [← ArrSet.merge sub hsub parseArrs_nodup hnd, ← h1, ← h2]
  framecalc using hm'

/-! ## 2. `FullHdr.At` ↔ `KissatDimacs.At` Splitting & Pure Helpers -/

public theorem fullHdr_eq_dimacs_sep (h : FullHdr) (hp : BitVec 64) :
    Eq (h.At hp) = (Eq (h.d.At hp) ⋆ bytes (hp + 32#64) (h.toBytes.drop 32)) := by
  have hlen : h.toBytes.length = 1152 := FullHdr.toBytes_length h
  have htake : h.toBytes.take 32 = h.d.toBytes := FullHdr.slice_d h
  have hsep := Mem.At_append_sep (h.toBytes.take 32) (h.toBytes.drop 32) hp (by simp [hlen])
  rw [List.take_append_drop, htake, KissatDimacs.toBytes_length] at hsep
  exact hsep

public theorem fullHdr_set_d_sep (h : FullHdr) (d' : KissatDimacs) (hp : BitVec 64) :
    (Eq (d'.At hp) ⋆ bytes (hp + 32#64) (h.toBytes.drop 32)) = Eq ((h.set_d d').At hp) := by
  have hsep := fullHdr_eq_dimacs_sep (h.set_d d') hp
  have hd : (h.set_d d').d = d' := rfl
  have hdrop : (h.set_d d').toBytes.drop 32 = h.toBytes.drop 32 := by
    have hset := FullHdr.set_d_toBytes h d'
    have hdlen : d'.toBytes.length = 32 := KissatDimacs.toBytes_length d'
    rw [← hset, List.drop_append_of_le_length (le_of_eq hdlen),
      List.drop_of_length_le (le_of_eq hdlen), List.nil_append]
  rw [hd, hdrop] at hsep
  exact hsep.symm

public theorem bv32_ofNat_toNat {n : Nat} (hn : n < 2 ^ 32) :
    (BitVec.ofNat 32 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_ofNat_toNat {n : Nat} (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]

public theorem bv64_setWidth32_toNat {x : BitVec 64} (hx : x.toNat < 2 ^ 32) :
    (x.setWidth 32).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hx]

public theorem bv32_setWidth64_toNat (x : BitVec 32) :
    (x.setWidth 64).toNat = x.toNat := by
  rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans x.isLt (by decide))]

public theorem cnf_unsat_of_entails {f1 f2 : CNF Nat}
    (hent : f1.Entails f2) (hu : f2.Unsat) : f1.Unsat := by
  rw [CNF.entails_def] at hent
  rw [CNF.unsat_iff_not_sat] at hu ⊢
  intro α hsat
  exact hu α (hent α hsat)

/-! ## 3. `CoreWitnessInv` / `ParseHdrBounds` / `ParseSparseInvW` Congruence & Transitions -/

public theorem denseHdrBounds_congr_hdr {h h' : FullHdr} (hb : DenseHdrBounds h)
    (hcfg : h.CfgEq h') (hcv : h'.cur_vars = h.cur_vars)
    (hal : h'.arena_len = h.arena_len) (hwl : h'.wlen = h.wlen)
    (hte : h'.trail_end = h.trail_end) (hpr : h'.propagated = h.propagated) :
    DenseHdrBounds h' :=
  have hmax : h'.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hcfg
  have harc : h'.arena_cap = h.arena_cap := congrArg FullHdrCfg.arena_cap hcfg
  have hwc : h'.wcap = h.wcap := congrArg FullHdrCfg.wcap hcfg
  { max_vars_lt := hmax ▸ hb.max_vars_lt
    arena_cap_lt := harc ▸ hb.arena_cap_lt
    wcap_lt := hwc ▸ hb.wcap_lt
    cur_vars_le := hcv ▸ hmax ▸ hb.cur_vars_le
    arena_len_le := hal ▸ harc ▸ hb.arena_len_le
    wlen_le := hwl ▸ hwc ▸ hb.wlen_le
    trail_end_le := hte ▸ hcv ▸ hb.trail_end_le
    propagated_le := hpr ▸ hte ▸ hb.propagated_le }

public theorem coreWitnessInv_congr_vals {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs₁ vs₂ : ArrVals}
    (hva : vs₂.values = vs₁.values) (hlv : vs₂.level = vs₁.level)
    (hrs : vs₂.reason = vs₁.reason) (htr : vs₂.trail = vs₁.trail)
    (htp : vs₂.trail_pos = vs₁.trail_pos) (hft : vs₂.frame_trail = vs₁.frame_trail)
    (hwv : vs₂.watch_vec = vs₁.watch_vec) (har : vs₂.arena = vs₁.arena)
    (hws : vs₂.watch_stk = vs₁.watch_stk)
    (hw : CoreWitnessInv F0 F_cur h vs₁) : CoreWitnessInv F0 F_cur h vs₂ :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := har.symm ▸ hw.arena
    watches := har.symm ▸ hwv.symm ▸ hws.symm ▸ hw.watches
    cur_level_le := hw.cur_level_le
    trail_lits_lt := htr.symm ▸ hw.trail_lits_lt
    trail_vars_nodup := htr.symm ▸ hw.trail_vars_nodup
    vals_domain := hva.symm ▸ hw.vals_domain
    vals_neg_iff := hva.symm ▸ hw.vals_neg_iff
    trail_vals_true := hva.symm ▸ htr.symm ▸ hw.trail_vals_true
    vals_pos_on_trail := hva.symm ▸ hlv.symm ▸ htr.symm ▸ hw.vals_pos_on_trail
    vals_lvl_le := hva.symm ▸ hlv.symm ▸ hw.vals_lvl_le
    dec_earliest := hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.dec_earliest
    levels_inhabited := hlv.symm ▸ htr.symm ▸ hw.levels_inhabited
    vals_level0_sound := hva.symm ▸ hlv.symm ▸ hw.vals_level0_sound
    trail_pos_inv := htp.symm ▸ htr.symm ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hva.symm ▸ hlv.symm ▸ hrs.symm ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hft.symm ▸ hw.frame_trail_lt
    frame_trail_mono := hft.symm ▸ hw.frame_trail_mono
    frame_trail_before_lt := hlv.symm ▸ htr.symm ▸ hft.symm ▸ hw.frame_trail_before_lt
    reason_inv := har.symm ▸ hva.symm ▸ hlv.symm ▸ hrs.symm ▸ htr.symm ▸ hw.reason_inv
    reason_lit_mem := har.symm ▸ hrs.symm ▸ htr.symm ▸ hw.reason_lit_mem
    srch_ok := har.symm ▸ hw.srch_ok }

public theorem coreWitnessInv_congr_hdr {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : CoreWitnessInv F0 F_cur h vs)
    (hcv : h'.cur_vars = h.cur_vars) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end)
    (hcl : h'.cur_level = h.cur_level) (hdm : h'.dense_mode = h.dense_mode)
    (hin : h'.inconsistent = h.inconsistent) :
    CoreWitnessInv F0 F_cur h' vs :=
  { ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := hin ▸ hw.inconsistent_sound
    arena := hcv ▸ hal ▸ hw.arena
    watches := hcv ▸ hal ▸ hwl ▸ hdm ▸ hw.watches
    cur_level_le := hcl ▸ hte ▸ hw.cur_level_le
    trail_lits_lt := hte ▸ hcv ▸ hw.trail_lits_lt
    trail_vars_nodup := hte ▸ hw.trail_vars_nodup
    vals_domain := hcv ▸ hw.vals_domain
    vals_neg_iff := hcv ▸ hw.vals_neg_iff
    trail_vals_true := hte ▸ hw.trail_vals_true
    vals_pos_on_trail := hcv ▸ hte ▸ hw.vals_pos_on_trail
    vals_lvl_le := hcv ▸ hcl ▸ hw.vals_lvl_le
    dec_earliest := hte ▸ hw.dec_earliest
    levels_inhabited := hcl ▸ hte ▸ hw.levels_inhabited
    vals_level0_sound := hcv ▸ hw.vals_level0_sound
    trail_pos_inv := hte ▸ hw.trail_pos_inv
    vals_level0_rsn_none := hcv ▸ hw.vals_level0_rsn_none
    frame_trail_lt := hcl ▸ hte ▸ hw.frame_trail_lt
    frame_trail_mono := hcl ▸ hw.frame_trail_mono
    frame_trail_before_lt := hcl ▸ hw.frame_trail_before_lt
    reason_inv := hte ▸ hcv ▸ hal ▸ hw.reason_inv
    reason_lit_mem := hte ▸ hw.reason_lit_mem
    srch_ok := hal ▸ hw.srch_ok }

public theorem parseHdrBounds_max_vars_lt32 {h : FullHdr} (hb : ParseHdrBounds h) :
    h.max_vars.toNat < 2 ^ 32 :=
  denseHdrBounds_max_vars_lt32 hb.dense

public theorem parseHdrBounds_set_d_cur_val {h : FullHdr} (hb : ParseHdrBounds h)
    (cur' val' : BitVec 64) :
    ParseHdrBounds (h.set_d { h.d with cur := cur', val := val' }) :=
  let h' := h.set_d { h.d with cur := cur', val := val' }
  { dense := denseHdrBounds_congr_hdr hb.dense rfl rfl rfl rfl rfl rfl
    mv_lt := by dsimp [h', FullHdr.set_d]; exact hb.mv_lt
    mv_le_max := by dsimp [h', FullHdr.set_d]; exact hb.mv_le_max
    nc_lt := by dsimp [h', FullHdr.set_d]; exact hb.nc_lt
    delayed_cap_lt := hb.delayed_cap_lt
    extend_cap_lt := hb.extend_cap_lt
    extend_len_le := hb.extend_len_le
    tmp_len_le := hb.tmp_len_le }

public theorem parseHdrBounds_set_extend_len {h : FullHdr} (hb : ParseHdrBounds h)
    {elen' : BitVec 64} (he : elen'.toNat ≤ h.extend_cap.toNat) :
    ParseHdrBounds (h.set_extend_len elen') :=
  { hb with
    dense := denseHdrBounds_congr_hdr hb.dense rfl rfl rfl rfl rfl rfl
    extend_len_le := he }

public theorem parseHdrBounds_with_activate {h : FullHdr} (hb : ParseHdrBounds h)
    (unass ql qf qcs qsi qss hl : BitVec 64) :
    ParseHdrBounds (activateHdr h unass ql qf qcs qsi qss hl) :=
  { hb with dense := denseHdrBounds_congr_hdr hb.dense rfl rfl rfl rfl rfl rfl }

public theorem parseSparseInvW_with_d_cur_val {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs)
    (cur' val' : BitVec 64) :
    ParseSparseInvW F0 F_cur (h.set_d { h.d with cur := cur', val := val' }) vs :=
  { hsp with
    witness := coreWitnessInv_congr_hdr hsp.witness rfl rfl rfl rfl rfl rfl rfl
    watch_ok := denseWatchLargeOk_congr hsp.watch_ok rfl rfl rfl rfl rfl rfl rfl }

public theorem parseSparseInvW_with_gu {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs)
    (gu' : List (BitVec 32)) :
    ParseSparseInvW F0 F_cur h { vs with glue_used := gu' } :=
  { witness := coreWitnessInv_congr_vals
      (vs₁ := vs) (vs₂ := { vs with glue_used := gu' })
      rfl rfl rfl rfl rfl rfl rfl rfl rfl hsp.witness
    watch_ok := hsp.watch_ok
    cur_level_zero := hsp.cur_level_zero
    marks_clear := hsp.marks_clear
    arena_nodup := hsp.arena_nodup
    last_learned := hsp.last_learned
    extend_len_le := hsp.extend_len_le
    dense_zero := hsp.dense_zero }

public theorem parseSparseInvW_with_activate {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs vs' : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs)
    (unass ql qf qcs qsi qss hl : BitVec 64) :
    ParseSparseInvW F0 F_cur (activateHdr h unass ql qf qcs qsi qss hl)
      (mergeArrVals activateArrs vs' vs) :=
  let h' := activateHdr h unass ql qf qcs qsi qss hl
  let vs'' := mergeArrVals activateArrs vs' vs
  have hcw : CoreWitnessInv F0 F_cur h' vs'' :=
    coreWitnessInv_congr_hdr
      (coreWitnessInv_congr_vals (vs₁ := vs) (vs₂ := vs'')
        (mergeArrVals_not_mem (a := .values) (by decide))
        (mergeArrVals_not_mem (a := .level) (by decide))
        (mergeArrVals_not_mem (a := .reason) (by decide))
        (mergeArrVals_not_mem (a := .trail) (by decide))
        (mergeArrVals_not_mem (a := .trail_pos) (by decide))
        (mergeArrVals_not_mem (a := .frame_trail) (by decide))
        (mergeArrVals_not_mem (a := .watch_vec) (by decide))
        (mergeArrVals_not_mem (a := .arena) (by decide))
        (mergeArrVals_not_mem (a := .watch_stk) (by decide)) hsp.witness)
      rfl rfl rfl rfl rfl rfl rfl
  { witness := hcw
    watch_ok := denseWatchLargeOk_congr hsp.watch_ok rfl rfl rfl rfl
      (mergeArrVals_not_mem (a := .arena) (by decide))
      (mergeArrVals_not_mem (a := .watch_vec) (by decide))
      (mergeArrVals_not_mem (a := .watch_stk) (by decide))
    cur_level_zero := hsp.cur_level_zero
    marks_clear :=
      ⟨fun v hv => by
        change (vs'' .mark)[v]?.getD 0#8 = 0#8
        rw [mergeArrVals_not_mem (a := .mark) (by decide)]; exact hsp.marks_clear.1 v hv,
       fun l hl => by
        change (vs'' .lit_mark)[l]?.getD 0#8 = 0#8
        rw [mergeArrVals_not_mem (a := .lit_mark) (by decide)]; exact hsp.marks_clear.2 l hl⟩
    arena_nodup := by
      change ArenaVarsNodup h.arena_len.toNat (vs'' .arena)
      rw [mergeArrVals_not_mem (a := .arena) (by decide)]; exact hsp.arena_nodup
    last_learned := by
      change LastLearnedWf h.arena_len.toNat (vs'' .arena) (vs'' .last_learned)
      rw [mergeArrVals_not_mem (a := .arena) (by decide),
        mergeArrVals_not_mem (a := .last_learned) (by decide)]
      exact hsp.last_learned
    extend_len_le := hsp.extend_len_le
    dense_zero := hsp.dense_zero }

public theorem parseSparseInvW_with_tumble_finish {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hsp : ParseSparseInvW F0 F_cur h vs)
    {fd' ext' : List (BitVec 32)} {elen' : BitVec 64}
    (helen : elen'.toNat ≤ h.extend_cap.toNat) :
    ParseSparseInvW F0 F_cur (h.set_extend_len elen')
      { vs with frame_dec := fd', extend_stk := ext' } :=
  { witness := coreWitnessInv_congr_hdr
      (coreWitnessInv_congr_vals
        (vs₁ := vs) (vs₂ := { vs with frame_dec := fd', extend_stk := ext' })
        rfl rfl rfl rfl rfl rfl rfl rfl rfl hsp.witness)
      rfl rfl rfl rfl rfl rfl rfl
    watch_ok := denseWatchLargeOk_congr hsp.watch_ok rfl rfl rfl rfl rfl rfl rfl
    cur_level_zero := hsp.cur_level_zero
    marks_clear := hsp.marks_clear
    arena_nodup := hsp.arena_nodup
    last_learned := hsp.last_learned
    extend_len_le := helen
    dense_zero := hsp.dense_zero }

public theorem parseLevel0ToCore {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : Level0WitnessInv F0 F_cur h vs) :
    CoreWitnessInv F0 F_cur h vs := by
  have hcl0 : h.cur_level.toNat = 0 := by rw [hw.cur_level_zero]; rfl
  refine
    { ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hw.arena
      watches := hw.watches
      cur_level_le := by omega
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_pos_on_trail := fun l hl h1 _ => by have := hw.vals_lvl_zero l hl h1; omega
      vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1]; omega
      dec_earliest := fun _ j _ hj _ _ => by have := hw.lvl_zero j hj; omega
      levels_inhabited := fun _ _ hle => by omega
      vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
      frame_trail_lt := fun L hL => by
        have hLz : L = 0 := by omega
        subst hLz; simp
      frame_trail_mono := fun L1 L2 _ hL2 => by
        have h1 : L1 = 0 := by omega
        have h2 : L2 = 0 := by omega
        subst h1 h2; exact Nat.le_refl _
      frame_trail_before_lt := fun _ h1 hL => by omega
      reason_inv := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      reason_lit_mem := fun idx hidx hne => absurd (hw.level0_rsn_none idx hidx) hne
      srch_ok := hw.srch_ok }

/-- Empty-database `ParseSparseInvW` after tumble initialization (`cur_vars = 0`, `arena_len = 0`,
`trail_end = 0`, `cur_level = 0`, `dense_mode = 0`, `inconsistent = 0`). -/
public theorem parseSparseInvW_tumble_init {F0 : CNF Nat} {h : FullHdr} {vs : ArrVals}
    {fd' : List (BitVec 32)} (hsp : ParseSparseInvW F0 [] h vs)
    (hal : h.arena_len = 0#64) (hte : h.trail_end = 0#64) (hin : h.inconsistent = 0#64) :
    let h' := (h.set_extend_len 0#64).set_cur_vars 0#64
    let vs' := { vs with frame_dec := fd' }
    ParseSparseInvW (shiftDownCnf CNF.empty) [] h' vs' := by
  intro h' vs'
  have hrefs : arenaClauseRefs vs.arena 0 = [] := by simp [arenaClauseRefs, arenaScanRefs]
  have hal_eq : h'.arena_len = h.arena_len := rfl
  have hte_eq : h'.trail_end = h.trail_end := rfl
  have hin_eq : h'.inconsistent = h.inconsistent := rfl
  have hal0 : h'.arena_len.toNat = 0 := by rw [hal_eq, hal]; rfl
  have hte0 : h'.trail_end.toNat = 0 := by rw [hte_eq, hte]; rfl
  have hcv0 : h'.cur_vars.toNat = 0 := rfl
  have hcl0 : h'.cur_level = 0#64 := hsp.cur_level_zero
  have hdm0 : h'.dense_mode = 0#64 := hsp.dense_zero
  have hcur_eq : h'.cur_vars = 0#64 := rfl
  have hw0 : Level0WitnessInv (shiftDownCnf CNF.empty) [] h' vs' :=
    { cur_level_zero := hcl0
      ext_sound :=
        ⟨(fun _ hc => by cases hc),
         (fun huns => by
          exfalso; exact (CNF.unsat_iff_not_sat.mp huns) (fun _ => true)
            (by simp [cnfOfClauses, CNF.Sat]; exact CNF.eval_empty _))⟩
      inconsistent_sound := fun hne => absurd (hin_eq.symm ▸ hin) hne
      arena :=
        { len_ok := Or.inl hal0
          refs_wf := fun r hr => by rw [hal0, hrefs] at hr; exact nomatch hr
          shrk_term := fun r hr => by rw [hal0, hrefs] at hr; exact nomatch hr
          lits_lt := fun r hr => by rw [hal0, hrefs] at hr; exact nomatch hr
          entails := fun r hr => by rw [hal0, hrefs] at hr; exact nomatch hr }
      watches := by
        simp only [ModeWatchesInv, hdm0, ↓reduceIte]
        exact
          { layout :=
              { bounds := fun l hl => by rw [hcv0] at hl; omega
                pos_off := fun l hl => by rw [hcv0] at hl; omega
                disjoint := fun l1 _ hl1 => by rw [hcv0] at hl1; omega
                no_sentinel := fun l hl => by rw [hcv0] at hl; omega }
            slices := fun l hl => by rw [hcv0] at hl; omega }
      trail_lits_lt := fun i hi => by rw [hte0] at hi; omega
      trail_vars_nodup := fun i _ hi => by rw [hte0] at hi; omega
      vals_domain := fun l hl => by rw [hcv0] at hl; omega
      vals_neg_iff := fun l hl => by rw [hcv0] at hl; omega
      trail_vals_true := fun i hi => by rw [hte0] at hi; omega
      vals_lvl_zero := fun l hl => by rw [hcv0] at hl; omega
      vals_level0_sound := fun l hl => by rw [hcv0] at hl; omega
      trail_pos_inv := fun i hi => by rw [hte0] at hi; omega
      vals_level0_rsn_none := fun l hl => by rw [hcv0] at hl; omega
      srch_ok := fun r hr => by rw [hal0, hrefs] at hr; exact nomatch hr }
  exact
    { witness := parseLevel0ToCore hw0
      watch_ok := fun _ l hl => by rw [hcv0] at hl; omega
      cur_level_zero := hcl0
      marks_clear := hsp.marks_clear
      arena_nodup := by
        unfold ArenaVarsNodup
        dsimp [vs']; rw [hal0, hrefs]; intro r hr; exact nomatch hr
      last_learned := by
        dsimp [vs']; rw [hal0]; intro i hi
        have := hsp.last_learned i hi; rw [hal] at this
        simpa [hrefs] using this
      extend_len_le := by
        have hel : h'.extend_len = 0#64 := rfl
        rw [hel]; simp
      dense_zero := hdm0 }

private theorem nat_two_mul_xor_one (k : Nat) : (2 * k) ^^^ 1 = 2 * k + 1 := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind [Nat.testBit_succ]

private theorem nat_two_mul_add_one_xor_one (k : Nat) : (2 * k + 1) ^^^ 1 = 2 * k := by
  apply Nat.eq_of_testBit_eq; intro i; cases i <;> grind [Nat.testBit_succ]

/-- Fresh tumble variable activation in `kissat_parse_clause`: increments `extend_len` &
`cur_vars` from `nxt` to `nxt + 1`, sets `frame_dec[ev] := nxt`, and zeros `values[2*nxt..+1]`
and `watch_vec[4*nxt..+3]`. -/
public theorem parseSparseInvW_tumble_fresh_var {accCnf : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hb : ParseHdrBounds h) (hl : ArrLensOk h parseClauseArrs vs)
    (htum : h.d.mv.toNat < h.extend_cap.toNat)
    (hcv : h.cur_vars.toNat = h.extend_len.toNat)
    (hnxt : h.extend_len.toNat < h.d.mv.toNat)
    (hcov : TumbleCovers true vs.frame_dec (shiftDownCnf accCnf))
    {ev : Nat} (hun : vs.frame_dec[ev]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hsp : ParseSparseInvW
      (CNF.relabel (tumblePi true vs.frame_dec) (shiftDownCnf accCnf)) F_cur h vs) :
    let nxt := h.extend_len.toNat
    let fd' := vs.frame_dec.set ev (BitVec.ofNat 32 nxt)
    let vals' := (vs.values.set (2 * nxt) 0#8).set (2 * nxt + 1) 0#8
    let wvec' := (((vs.watch_vec.set (4 * nxt) 0#32).set (4 * nxt + 1) 0#32).set
      (4 * nxt + 2) 0#32).set (4 * nxt + 3) 0#32
    let h' := (h.set_extend_len (BitVec.ofNat 64 (nxt + 1))).set_cur_vars
      (BitVec.ofNat 64 (nxt + 1))
    let vs' := { vs with frame_dec := fd', values := vals', watch_vec := wvec' }
    ParseHdrBounds h' ∧ ArrLensOk h' parseClauseArrs vs' ∧
    ParseSparseInvW (CNF.relabel (tumblePi true fd') (shiftDownCnf accCnf)) F_cur h' vs' := by
  intro nxt fd' vals' wvec' h' vs'
  have hmv32 : h.d.mv.toNat < dimacsBound := hb.mv_lt
  have hmv_max : h.d.mv.toNat ≤ h.max_vars.toNat := hb.mv_le_max
  have hn1_le_max : nxt + 1 ≤ h.max_vars.toNat := by omega
  have hn1_toNat : (BitVec.ofNat 64 (nxt + 1)).toNat = nxt + 1 := by grind [dimacsBound]
  have hcv'_eq : h'.cur_vars = BitVec.ofNat 64 (nxt + 1) := rfl
  have hel'_eq : h'.extend_len = BitVec.ofNat 64 (nxt + 1) := rfl
  have hmax_eq : h'.max_vars = h.max_vars := rfl
  have harc_eq : h'.arena_cap = h.arena_cap := rfl
  have hwc_eq : h'.wcap = h.wcap := rfl
  have hte_eq : h'.trail_end = h.trail_end := rfl
  have hpr_eq : h'.propagated = h.propagated := rfl
  have hal_eq : h'.arena_len = h.arena_len := rfl
  have hwl_eq : h'.wlen = h.wlen := rfl
  have hecap_eq : h'.extend_cap = h.extend_cap := rfl
  have hcv_nat : h'.cur_vars.toNat = nxt + 1 := by rw [hcv'_eq, hn1_toNat]
  have hel_nat : h'.extend_len.toNat = nxt + 1 := by rw [hel'_eq, hn1_toNat]
  have hn1_le_ecap : nxt + 1 ≤ h.extend_cap.toNat := by omega
  have hval_len : vs.values.length = 2 * h.max_vars.toNat := hl .values (by decide)
  have hwv_len : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
  have hb' : ParseHdrBounds h' :=
    { dense :=
        { max_vars_lt := by rw [hmax_eq]; exact hb.dense.max_vars_lt
          arena_cap_lt := by rw [harc_eq]; exact hb.dense.arena_cap_lt
          wcap_lt := by rw [hwc_eq]; exact hb.dense.wcap_lt
          cur_vars_le := by rw [hmax_eq, hcv_nat]; exact hn1_le_max
          arena_len_le := by rw [hal_eq, harc_eq]; exact hb.dense.arena_len_le
          wlen_le := by rw [hwl_eq, hwc_eq]; exact hb.dense.wlen_le
          trail_end_le := by
            rw [hte_eq, hcv_nat]; have := hb.dense.trail_end_le; omega
          propagated_le := by rw [hpr_eq, hte_eq]; exact hb.dense.propagated_le }
      mv_lt := by change h.d.mv.toNat < dimacsBound; exact hb.mv_lt
      mv_le_max := by rw [hmax_eq]; change h.d.mv.toNat ≤ h.max_vars.toNat; exact hb.mv_le_max
      nc_lt := by change h.d.nc.toNat < dimacsBound; exact hb.nc_lt
      delayed_cap_lt := by change h.delayed_cap.toNat < dimacsBound; exact hb.delayed_cap_lt
      extend_cap_lt := by rw [hecap_eq]; exact hb.extend_cap_lt
      extend_len_le := by rw [hecap_eq, hel_nat]; exact hn1_le_ecap
      tmp_len_le := by
        rw [hmax_eq]; change h.tmp_len.toNat ≤ h.max_vars.toNat; exact hb.tmp_len_le }
  have hlen' : ArrLensOk h' parseClauseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (rfl : h.CfgEq h') a]
    have ha0 := hl a ha
    cases a <;> first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, vs', fd', vals', wvec'] at *
         simp only [List.length_set]; exact ha0)
  have hrelabel : CNF.relabel (tumblePi true fd') (shiftDownCnf accCnf) =
      CNF.relabel (tumblePi true vs.frame_dec) (shiftDownCnf accCnf) :=
    cnf_relabel_tumble_set hcov hun
  have hw_old := hsp.witness.toLevel0 hsp.cur_level_zero
  have hvals_get_lt : ∀ l < 2 * nxt, vals'[l]?.getD 0#8 = vs.values[l]?.getD 0#8 :=
    fun l hl => by
      dsimp only [vals']
      rw [List.getElem?_set_ne (by omega), List.getElem?_set_ne (by omega)]
  have hvals_get_0 : vals'[2 * nxt]?.getD 0#8 = 0#8 := by
    grind [List.getElem?_set_ne, List.getElem?_set_self, List.length_set]
  have hvals_get_1 : vals'[2 * nxt + 1]?.getD 0#8 = 0#8 := by
    grind [List.getElem?_set_self, List.length_set]
  have hwv_get_lt : ∀ i < 4 * nxt, wvec'[i]? = vs.watch_vec[i]? := fun i hi => by
    grind [List.getElem?_set_ne]
  have hwv_new0 : watchOff wvec' (2 * nxt) = 0 ∧ watchSize wvec' (2 * nxt) = 0 := by
    grind [watchOff, watchSize, List.getElem?_set_ne, List.getElem?_set_self, List.length_set]
  have hwv_new1 : watchOff wvec' (2 * nxt + 1) = 0 ∧ watchSize wvec' (2 * nxt + 1) = 0 := by
    grind [watchOff, watchSize, List.getElem?_set_ne, List.getElem?_set_self, List.length_set]
  have hdm0 : h'.dense_mode = 0#64 := hsp.dense_zero
  have hwat_old : WatchesInv F_cur nxt h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw_old.watches
    simp only [ModeWatchesInv, hsp.dense_zero, ↓reduceIte, hcv] at hm
    exact hm
  have hlay' : WatchStackLayout h'.cur_vars.toNat h'.wlen.toNat wvec' vs.watch_stk := by
    rw [hcv_nat]
    have hoff : ∀ l < 2 * nxt,
        watchOff wvec' l = watchOff vs.watch_vec l ∧
        watchSize wvec' l = watchSize vs.watch_vec l := fun l hl => by
      simp only [watchOff, watchSize, hwv_get_lt (2 * l) (by omega),
        hwv_get_lt (2 * l + 1) (by omega), true_and]
    refine
      { bounds := fun l hl => by
          rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
          · rw [(hoff l hlt).1, (hoff l hlt).2]; exact hwat_old.layout.bounds l hlt
          · rw [hwv_new0.1, hwv_new0.2]; omega
          · rw [hwv_new1.1, hwv_new1.2]; omega
        pos_off := fun l hl hsz => by
          rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
          · rw [(hoff l hlt).1]; rw [(hoff l hlt).2] at hsz
            exact hwat_old.layout.pos_off l hlt hsz
          · rw [hwv_new0.2] at hsz; omega
          · rw [hwv_new1.2] at hsz; omega
        disjoint := fun l1 l2 hl1 hl2 hne hs1 hs2 => by
          have hl1_lt : l1 < 2 * nxt := by
            rcases (by omega : l1 < 2 * nxt ∨ l1 = 2 * nxt ∨ l1 = 2 * nxt + 1) with
              hlt | rfl | rfl
            · exact hlt
            · rw [hwv_new0.2] at hs1; omega
            · rw [hwv_new1.2] at hs1; omega
          have hl2_lt : l2 < 2 * nxt := by
            rcases (by omega : l2 < 2 * nxt ∨ l2 = 2 * nxt ∨ l2 = 2 * nxt + 1) with
              hlt | rfl | rfl
            · exact hlt
            · rw [hwv_new0.2] at hs2; omega
            · rw [hwv_new1.2] at hs2; omega
          rw [(hoff l1 hl1_lt).1, (hoff l1 hl1_lt).2,
            (hoff l2 hl2_lt).1, (hoff l2 hl2_lt).2]
          rw [(hoff l1 hl1_lt).2] at hs1; rw [(hoff l2 hl2_lt).2] at hs2
          exact hwat_old.layout.disjoint l1 l2 hl1_lt hl2_lt hne hs1 hs2
        no_sentinel := fun l hl idx hidx => by
          rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
          · rw [(hoff l hlt).1]; rw [(hoff l hlt).2] at hidx
            exact hwat_old.layout.no_sentinel l hlt idx hidx
          · rw [hwv_new0.2] at hidx; omega
          · rw [hwv_new1.2] at hidx; omega }
  have hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    simp only [ModeWatchesInv, hdm0, ↓reduceIte]
    refine ⟨hlay', fun l hl => ?_⟩
    rw [hcv_nat] at hl
    rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
    · have h0 : watchOff wvec' l = watchOff vs.watch_vec l := by
        simp [watchOff, hwv_get_lt (2 * l) (by omega)]
      have h1 : watchSize wvec' l = watchSize vs.watch_vec l := by
        simp [watchSize, hwv_get_lt (2 * l + 1) (by omega)]
      rw [h0, h1]
      exact watchSliceOk_mono (CNF.entails_refl _) (by omega)
        (fun r hr => hr) (fun j hj => rfl) (hwat_old.slices l hlt)
    · rw [hwv_new0.1, hwv_new0.2]; exact .empty
    · rw [hwv_new1.1, hwv_new1.2]; exact .empty
  have hl0' : Level0WitnessInv
      (CNF.relabel (tumblePi true fd') (shiftDownCnf accCnf)) F_cur h' vs' :=
    { cur_level_zero := hsp.cur_level_zero
      ext_sound := by
        rw [hrelabel, hcv_nat]
        exact ⟨fun c hc l hl => by
          have hbd := hw_old.ext_sound.1 c hc l hl
          change litVar l < nxt + 1; omega,
          hw_old.ext_sound.2⟩
      inconsistent_sound := hw_old.inconsistent_sound
      arena :=
        { len_ok := hw_old.arena.len_ok
          refs_wf := hw_old.arena.refs_wf
          shrk_term := hw_old.arena.shrk_term
          lits_lt := fun r hr hng l hl => by
            have := hw_old.arena.lits_lt r hr hng l hl; omega
          entails := hw_old.arena.entails }
      watches := hwat'
      trail_lits_lt := fun i hi => by
        rw [hte_eq] at hi
        have := hw_old.trail_lits_lt i hi
        change (vs'.trail[i]?.getD 0#32).toNat < 2 * h'.cur_vars.toNat
        rw [hcv_nat]; dsimp [vs']; omega
      trail_vars_nodup := fun i j hi hj heq =>
        hw_old.trail_vars_nodup i j (hte_eq ▸ hi) (hte_eq ▸ hj) heq
      vals_domain := fun l hl => by
        rw [hcv_nat] at hl
        rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
        · rw [hvals_get_lt l hlt]; exact hw_old.vals_domain l (by omega)
        · rw [hvals_get_0]; exact Or.inl rfl
        · rw [hvals_get_1]; exact Or.inl rfl
      vals_neg_iff := fun l hl => by
        rw [hcv_nat] at hl
        rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
        · have hxlt := xor1_lt_two_mul hlt
          rw [hvals_get_lt l hlt, hvals_get_lt (l ^^^ 1) hxlt]
          exact hw_old.vals_neg_iff l (by omega)
        · have hx : (2 * nxt) ^^^ 1 = 2 * nxt + 1 := nat_two_mul_xor_one nxt
          rw [hvals_get_0, hx, hvals_get_1]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
        · have hx : (2 * nxt + 1) ^^^ 1 = 2 * nxt := nat_two_mul_add_one_xor_one nxt
          rw [hvals_get_1, hx, hvals_get_0]
          exact ⟨(fun h => by cases h), (fun h => by cases h)⟩
      trail_vals_true := fun i hi => by
        rw [hte_eq] at hi
        have hlt := hw_old.trail_lits_lt i hi
        rw [hcv] at hlt
        change vs'.values[(vs.trail[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
        rw [hvals_get_lt _ hlt]
        exact hw_old.trail_vals_true i hi
      vals_lvl_zero := fun l hl hv => by
        rw [hcv_nat] at hl
        rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
        · rw [hvals_get_lt l hlt] at hv; exact hw_old.vals_lvl_zero l (by omega) hv
        · rw [hvals_get_0] at hv; cases hv
        · rw [hvals_get_1] at hv; cases hv
      vals_level0_sound := fun l hl hv => by
        rw [hcv_nat] at hl
        rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
        · rw [hvals_get_lt l hlt] at hv; exact hw_old.vals_level0_sound l (by omega) hv
        · rw [hvals_get_0] at hv; cases hv
        · rw [hvals_get_1] at hv; cases hv
      trail_pos_inv := fun i hi => hw_old.trail_pos_inv i (hte_eq ▸ hi)
      vals_level0_rsn_none := fun l hl hv => by
        rw [hcv_nat] at hl
        rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
        · rw [hvals_get_lt l hlt] at hv; exact hw_old.vals_level0_rsn_none l (by omega) hv
        · rw [hvals_get_0] at hv; cases hv
        · rw [hvals_get_1] at hv; cases hv
      srch_ok := hw_old.srch_ok }
  exact ⟨hb', hlen',
    { witness := parseLevel0ToCore hl0'
      watch_ok := fun _ l hl => by
        rw [hcv_nat] at hl
        rcases (by omega : l < 2 * nxt ∨ l = 2 * nxt ∨ l = 2 * nxt + 1) with hlt | rfl | rfl
        · have h0 : watchOff wvec' l = watchOff vs.watch_vec l := by
            simp [watchOff, hwv_get_lt (2 * l) (by omega)]
          have h1 : watchSize wvec' l = watchSize vs.watch_vec l := by
            simp [watchSize, hwv_get_lt (2 * l + 1) (by omega)]
          dsimp only [vs']
          rw [h0, h1, hcv_nat, hal_eq]
          have ho := hsp.watch_ok hsp.dense_zero l (by rw [hcv]; exact hlt)
          exact ⟨ho.1, fun pr hpr =>
            let h2 := ho.2 pr hpr
            ⟨by omega, h2.2⟩⟩
        · rw [hwv_new0.1, hwv_new0.2]; simp [arenaWatchLargePairs, arenaWatchLargePairsOk]
        · rw [hwv_new1.1, hwv_new1.2]; simp [arenaWatchLargePairs, arenaWatchLargePairsOk]
      cur_level_zero := hsp.cur_level_zero
      marks_clear := ⟨fun v hv => hsp.marks_clear.1 v (hmax_eq ▸ hv),
        fun l hl => hsp.marks_clear.2 l (hmax_eq ▸ hl)⟩
      arena_nodup := by rw [hal_eq]; exact hsp.arena_nodup
      last_learned := by rw [hal_eq]; exact hsp.last_learned
      extend_len_le := by rw [hecap_eq, hel_nat]; exact hn1_le_ecap
      dense_zero := hdm0 }⟩

/-- Relabeling `accCnf.add cl` entails `accCnf` (for adding clauses monotonically). -/
public theorem cnf_relabel_add_entails (pi : Nat → Nat) (accCnf : CNF Nat) (cl : CNF.Clause Nat) :
    (CNF.relabel pi (shiftDownCnf (accCnf.add cl))).Entails
      (CNF.relabel pi (shiftDownCnf accCnf)) := by
  rw [CNF.entails_def]
  intro α hsat
  rw [shiftDownCnf_add, CNF.relabel_add, CNF.sat_add] at hsat
  exact hsat.2

/-- Weakening `F0` in `ParseSparseInvW` along `F0'.Entails F0`. -/
public theorem parseSparseInvW_weaken_F0 {F0 F0' : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hent : F0'.Entails F0)
    (hsp : ParseSparseInvW F0 F_cur h vs) :
    ParseSparseInvW F0' F_cur h vs :=
  { hsp with
    witness :=
      { hsp.witness with
        ext_sound := ⟨hsp.witness.ext_sound.1, fun hu =>
          cnf_unsat_of_entails hent (hsp.witness.ext_sound.2 hu)⟩ } }

/-- Extending `F_cur` by an entailed clause preserves `ParseSparseInvW`. -/
public theorem parseSparseInvW_cons_clause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {cl : List Nat}
    (hsp : ParseSparseInvW F0 F_cur h vs)
    (hcl_bd : ∀ l ∈ cl, l < 2 * h.cur_vars.toNat)
    (hcl_ent : F0.EntailsClause (cnfClause cl))
    (hf_ent : F0.Entails (cnfOfClauses F_cur)) :
    ParseSparseInvW F0 (cl :: F_cur) h vs ∧
    F0.Entails (cnfOfClauses (cl :: F_cur)) := by
  have hcons : (cnfOfClauses (cl :: F_cur)).Entails (cnfOfClauses F_cur) := by
    rw [CNF.entails_def]
    intro α hsat
    rw [cnf_sat_cnfOfClauses_iff] at hsat ⊢
    intro c hc; exact hsat c (List.mem_cons_of_mem _ hc)
  have hf_ent' : F0.Entails (cnfOfClauses (cl :: F_cur)) := by
    rw [CNF.entails_def] at hf_ent ⊢
    rw [CNF.entails_clause_def] at hcl_ent
    intro α hsat
    rw [cnf_sat_cnfOfClauses_iff]
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · exact hcl_ent α hsat
    · have hf := hf_ent α hsat
      rw [cnf_sat_cnfOfClauses_iff] at hf
      exact hf c hmem
  have hw := hsp.witness.toLevel0 hsp.cur_level_zero
  have hw' : Level0WitnessInv F0 (cl :: F_cur) h vs :=
    { cur_level_zero := hw.cur_level_zero
      ext_sound :=
        ⟨fun c hc l hl => by
          rcases List.mem_cons.mp hc with rfl | hmem
          · have := hcl_bd l hl; unfold litVar; omega
          · exact hw.ext_sound.1 c hmem l hl,
         fun hu => cnf_unsat_of_entails hf_ent' hu⟩
      inconsistent_sound := fun hne => cnf_unsat_of_entails hcons (hw.inconsistent_sound hne)
      arena :=
        { len_ok := hw.arena.len_ok
          refs_wf := hw.arena.refs_wf
          shrk_term := hw.arena.shrk_term
          lits_lt := hw.arena.lits_lt
          entails := fun r hr hng => CNF.entails_clause_trans hcons (hw.arena.entails r hr hng) }
      watches := modeWatchesInv_mono hcons hw.watches
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := fun l hl hv =>
        CNF.entails_clause_trans hcons (hw.vals_level0_sound l hl hv)
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := hw.srch_ok }
  exact ⟨{ hsp with witness := parseLevel0ToCore hw' }, hf_ent'⟩

/-- `ArenaPermEq` preserves `ArenaVarsNodup` and `LastLearnedWf`. -/
public theorem arenaPermEq_preserves_nodup_ll {alen : Nat}
    {ar ar' ll : List (BitVec 32)} (hp : ArenaPermEq alen ar ar') :
    (ArenaVarsNodup alen ar → ArenaVarsNodup alen ar') ∧
    (LastLearnedWf alen ar ll → LastLearnedWf alen ar' ll) := by
  refine ⟨fun hnd r hr hng => ?_, fun hll i hi => ?_⟩
  · rw [hp.1] at hr
    have hpg := hp.2 r hr
    have hperm : ((arenaClauseLits ar' r).map (· / 2)).Perm ((arenaClauseLits ar r).map (· / 2)) :=
      hpg.2.2.map _
    exact (hnd r hr (hpg.2.1 ▸ hng)).perm hperm.symm
  · rcases hll i hi with hff | hr
    · exact Or.inl hff
    · exact Or.inr (hp.1 ▸ hr)

/-- `kissat_defrag_vectors` preserves `WatchesInv` and `ParseSparseInvW` at `dense_mode = 0`. -/
public theorem parseSparseInvW_defrag {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hb : ParseHdrBounds h) (hl : ArrLensOk h parseArrs vs)
    (hsp : ParseSparseInvW F0 F_cur h vs)
    {wlen' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    (hwl : wlen'.toNat ≤ h.wcap.toNat)
    (hwvl : wvec'.length = 4 * h.max_vars.toNat)
    (hwsl : wstk'.length = h.wcap.toNat)
    (hwrl : wsort'.length = 2 * h.max_vars.toNat)
    (hlay' : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hslice : ∀ l < 2 * h.cur_vars.toNat,
      watchSize wvec' l = watchSize vs.watch_vec l ∧
      ∀ k < watchSize vs.watch_vec l,
        wstk'[watchOff wvec' l + k]? = vs.watch_stk[watchOff vs.watch_vec l + k]?) :
    let h' := (h.set_wlen wlen').set_wusable 0#64
    let vs' := { vs with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    ParseHdrBounds h' ∧ ArrLensOk h' parseArrs vs' ∧ ParseSparseInvW F0 F_cur h' vs' := by
  intro h' vs'
  have hwlen_eq : h'.wlen = wlen' := rfl
  have hmax_eq : h'.max_vars = h.max_vars := rfl
  have hwc_eq : h'.wcap = h.wcap := rfl
  have harc_eq : h'.arena_cap = h.arena_cap := rfl
  have hcv_eq : h'.cur_vars = h.cur_vars := rfl
  have hal_eq : h'.arena_len = h.arena_len := rfl
  have hte_eq : h'.trail_end = h.trail_end := rfl
  have hpr_eq : h'.propagated = h.propagated := rfl
  have hb' : ParseHdrBounds h' :=
    { dense :=
        { max_vars_lt := by rw [hmax_eq]; exact hb.dense.max_vars_lt
          arena_cap_lt := by rw [harc_eq]; exact hb.dense.arena_cap_lt
          wcap_lt := by rw [hwc_eq]; exact hb.dense.wcap_lt
          cur_vars_le := by rw [hcv_eq, hmax_eq]; exact hb.dense.cur_vars_le
          arena_len_le := by rw [hal_eq, harc_eq]; exact hb.dense.arena_len_le
          wlen_le := by rw [hwlen_eq, hwc_eq]; exact hwl
          trail_end_le := by rw [hte_eq, hcv_eq]; exact hb.dense.trail_end_le
          propagated_le := by rw [hpr_eq, hte_eq]; exact hb.dense.propagated_le }
      mv_lt := by change h.d.mv.toNat < dimacsBound; exact hb.mv_lt
      mv_le_max := by rw [hmax_eq]; change h.d.mv.toNat ≤ h.max_vars.toNat; exact hb.mv_le_max
      nc_lt := by change h.d.nc.toNat < dimacsBound; exact hb.nc_lt
      delayed_cap_lt := by change h.delayed_cap.toNat < dimacsBound; exact hb.delayed_cap_lt
      extend_cap_lt := by change h.extend_cap.toNat < dimacsBound; exact hb.extend_cap_lt
      extend_len_le := by change h.extend_len.toNat ≤ h.extend_cap.toNat; exact hb.extend_len_le
      tmp_len_le := by
        rw [hmax_eq]; change h.tmp_len.toNat ≤ h.max_vars.toNat; exact hb.tmp_len_le }
  have hl' : ArrLensOk h' parseArrs vs' := fun a ha => by
    rw [expectedArrLen_congr_hdr (rfl : h.CfgEq h') a]
    have ha0 := hl a ha
    have hwvl0 : vs.watch_vec.length = 4 * h.max_vars.toNat := hl .watch_vec (by decide)
    have hwsl0 : vs.watch_stk.length = h.wcap.toNat := hl .watch_stk (by decide)
    have hwrl0 : vs.wsort.length = 2 * h.max_vars.toNat := hl .wsort (by decide)
    cases a <;> first
      | exact ha0
      | (dsimp only [ArrVals.get, ArrayFieldTag.elemTy, Val, vs'] at *
         simp only [hwvl, hwsl, hwrl, ← hwvl0, ← hwsl0, ← hwrl0]; exact ha0)
  have hw_old := hsp.witness.toLevel0 hsp.cur_level_zero
  have hwat_old : WatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk := by
    have hm := hw_old.watches
    simp only [ModeWatchesInv, hsp.dense_zero, ↓reduceIte] at hm
    exact hm
  have hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    simp only [ModeWatchesInv, show h'.dense_mode = 0#64 from hsp.dense_zero, ↓reduceIte]
    refine ⟨hlay', fun l hl => ?_⟩
    obtain ⟨hsz, hk⟩ := hslice l hl
    rw [hsz]
    exact watchSliceOk_relocate hk (hwat_old.slices l hl)
  have hw0' : Level0WitnessInv F0 F_cur h' vs' :=
    { cur_level_zero := hsp.cur_level_zero
      ext_sound := hw_old.ext_sound
      inconsistent_sound := hw_old.inconsistent_sound
      arena := hw_old.arena
      watches := hwat'
      trail_lits_lt := hw_old.trail_lits_lt
      trail_vars_nodup := hw_old.trail_vars_nodup
      vals_domain := hw_old.vals_domain
      vals_neg_iff := hw_old.vals_neg_iff
      trail_vals_true := hw_old.trail_vals_true
      vals_lvl_zero := hw_old.vals_lvl_zero
      vals_level0_sound := hw_old.vals_level0_sound
      trail_pos_inv := hw_old.trail_pos_inv
      vals_level0_rsn_none := hw_old.vals_level0_rsn_none
      srch_ok := hw_old.srch_ok }
  exact ⟨hb', hl',
    { witness := parseLevel0ToCore hw0'
      watch_ok := fun _ l hl => by
        obtain ⟨hsz, hk⟩ := hslice l hl
        have hcon : arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l) =
            arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l)
              (watchSize vs.watch_vec l) := by
          rw [hsz]
          exact arenaWatchLargePairs_congr fun k hlt => hk k hlt
        change arenaWatchLargePairsOk (arenaClauseRefs vs.arena h'.arena_len.toNat) vs.arena
          h'.oom h'.cur_vars.toNat l
          (arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l))
        rw [hcon]
        exact hsp.watch_ok hsp.dense_zero l hl
      cur_level_zero := hsp.cur_level_zero
      marks_clear := hsp.marks_clear
      arena_nodup := hsp.arena_nodup
      last_learned := hsp.last_learned
      extend_len_le := hsp.extend_len_le
      dense_zero := hsp.dense_zero }⟩

end LeanQbe.T.Examples.Kissat.Proofs.Parse
