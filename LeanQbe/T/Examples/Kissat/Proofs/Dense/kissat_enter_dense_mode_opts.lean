/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Dense.Deps
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_large_watches_dedup
public import LeanQbe.T.Examples.Kissat.Spec.Dense.kissat_enter_dense_mode_opts
public import LeanQbe.T.Examples.Kissat.Src.Dense
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Witness
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# WP Soundness Proof for `kissat_enter_dense_mode_opts`
(`Proofs.Dense.kissat_enter_dense_mode_opts`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true

namespace LeanQbe.T.Examples.Kissat.Proofs.Dense

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC hiding bv32_setWidth64_toNat
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Src.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Common

private abbrev EdScanRest : List ArrayFieldTag :=
  [.flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk, .phases, .q_prev,
   .q_next, .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best, .wsort,
   .last_learned, .delayed, .scratch_buf, .lit_mark, .glue_used]

private abbrev EdArenaRest : List ArrayFieldTag :=
  [.values, .flags, .level, .reason, .trail, .trail_pos, .watch_vec, .watch_stk, .phases,
   .q_prev, .q_next, .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best,
   .wsort, .last_learned, .delayed, .scratch_buf, .lit_mark, .glue_used]

/-- Framed `enterDenseArrs` + `M6HdrExt` specification for `kissat_enter_dense_mode_opts`. -/
@[expose] public def enterDenseOptsSpecWith
    (HFr : FullHdr → FullHdr → Prop)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64, .bool, .bool] [.bool] :=
  fun (hp, _connect_large, _flush_bins, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (ext : List (BitVec 64)) (vs : ArrVals) (R : Mem 64 → Prop),
      M6Geom hp ext ∧ DenseHdrBounds h ∧ DenseM6CapBounds h ∧
      ArrLensOk h enterDenseArrs vs ∧
      (∃ F_cur, CoreWitnessInv F0 F_cur h vs) ∧
      (h.oom = 0#64 → DenseWatchLargeOk h vs) ∧
      ArenaVarsNodup h.arena_len.toNat vs.arena ∧
      LastLearnedWf h.arena_len.toNat vs.arena vs.last_learned ∧
      FirstReducibleOk h.arena_len.toNat h.first_reducible vs.arena ∧
      (h.dense_mode ≠ 0#64 → h.oom = 0#64) ∧
      (Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
        M6Geom hp ext' → ExtRel ext ext' →
        HFr h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        ArenaVarsNodup h'.arena_len.toNat vs'.arena →
        LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
        FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
        h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
        (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
        (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
        (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆
          ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q (ok, ()) m'

private theorem enterDenseOptsSpec_le_framed :
    enterDenseModeOptsSpec.Le
      (enterDenseOptsSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame) := by
  rintro ⟨hp, cl, fb, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

public theorem enterDenseOptsSpecWith_le_spec :
    (enterDenseOptsSpecWith DenseHdrFrame M6ExtW2aRel denseEmpFrame).Le
      enterDenseModeOptsSpec := by
  rintro ⟨hp, cl, fb, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm, hm, hQ⟩
  exact ⟨h, F0, ext, vs, R, hm6g, hb, hm6c, hlen, hw, hwat, hnd, hll, hfrok, hdm,
    by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm,
    fun ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm hm' =>
      hQ ok h' ext' vs' m' hm6g' hm6r' hfr hb' hlen' hnd' hll' hfrok' hfl' hl0' hw' htt hff hwat'
        hgu hlm (by simpa only [denseEmpFrame, sep_emp, sep_assoc] using hm')⟩

/-- Framed `enterDenseArrs` contract for `kissat_flush_large_watches_dedup(h)`. -/
private def flushDedupSpecWith (F : BitVec 64 → FullHdr → Mem 64 → Prop) : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (F0 : CNF Nat) (F_cur : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DenseHdrBounds h ∧ ArrLensOk h enterDenseArrs vs ∧
      CoreWitnessInv F0 F_cur h vs ∧ h.cur_level = 0#64 ∧ h.dense_mode = 0#64 ∧
      (Eq (h.At hp) ⋆ ArrSet h enterDenseArrs vs ⋆ F hp h ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DenseHdrFrame h h' → DenseHdrBounds h' → ArrLensOk h' enterDenseArrs vs' →
        CoreWitnessInv F0 F_cur h' vs' →
        DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
          vs'.arena vs'.watch_vec vs'.watch_stk →
        h'.cur_level = 0#64 → h'.dense_mode = 0#64 → h'.fuel = h.fuel →
        h'.arena_len = h.arena_len → h'.first_reducible = h.first_reducible →
        vs'.arena = vs.arena →
        vs'.last_learned = vs.last_learned →
        vs'.glue_used[23]? = vs.glue_used[23]? →
        ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
          ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
        (Eq (h'.At hp) ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R) m' →
        Q () m'

private theorem ed_binOnlySlice_to_dense {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p s : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p s) :
    DenseWatchSliceOk F_cur cv alen ar wstk lit p s := by
  induction hs with
  | empty => exact DenseWatchSliceOk.empty
  | bin h0 hflg hne hlt hent _ ih => exact DenseWatchSliceOk.bin h0 hflg hne hlt hent ih

private theorem ed_binOnlySlice_to_watch {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p s : Nat}
    (hs : BinOnlyWatchSliceOk F_cur cv wstk lit p s) :
    WatchSliceOk F_cur cv alen ar wstk lit p s := by
  induction hs with
  | empty => exact WatchSliceOk.empty
  | bin h0 hflg hne hlt hent _ ih => exact WatchSliceOk.bin h0 hflg hne hlt hent ih

private theorem ed_flushDedupSpecWith_of_spec :
    (flushDedupSpecWith denseEmpFrame).Le flushLargeWatchesDedupSpec := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, F0, F_cur, vs, R, hb, hlen, hw, hcl0, hdm, hm, hQ⟩
  have hsub : collectFlushLargeDedupArrs ⊆ enterDenseArrs := by decide
  have hnd : collectFlushLargeDedupArrs.Nodup := by decide
  have hcarve := ArrSet.carve (h := h) (as := enterDenseArrs) (vs := vs)
    collectFlushLargeDedupArrs hsub enterDenseArrs_nodup hnd
  have hfilt : enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs) =
      [.values, .level, .reason, .trail, .trail_pos, .arena, .phases, .q_prev, .q_next,
       .q_stamp, .heap, .pos, .score, .frame_trail, .phases_target, .phases_best,
       .last_learned, .delayed, .scratch_buf, .glue_used] := by decide
  rw [hcarve, hfilt] at hm
  simp only [denseEmpFrame, sep_emp, sep_assoc] at hm
  have hwhb : WatchHdrBounds h :=
    { max_vars_lt := hb.max_vars_lt, wcap_lt := hb.wcap_lt,
      cur_vars_le := hb.cur_vars_le, wlen_le := hb.wlen_le }
  refine ⟨h, F_cur, h.arena_len.toNat, vs.arena, vs,
    ArrSet h (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs ⋆ R,
    hwhb, arrLensOk_mono hsub hlen, hw.watches, by rw [hfilt]; framecalc, ?_⟩
  intro fl' lm' wvec' wstk' wsort' wlen' wu' nb' m' h' vs' hwhb' hlen' hbin' _ hlm0 hlmge hm'
  have hcfg : h.CfgEq h' := rfl
  have hrest :
      ArrSet h' (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs' =
      ArrSet h (enterDenseArrs.filter (· ∉ collectFlushLargeDedupArrs)) vs := by
    rw [ArrSet.congr_hdr hcfg.symm]
    exact ArrSet.congr_vals fun a ha => by
      have hn : a ∉ collectFlushLargeDedupArrs := by
        simpa [List.mem_filter] using (List.mem_filter.mp ha).2
      cases a <;> first | rfl | exact absurd (by decide) hn
  have hlen'' : ArrLensOk h' enterDenseArrs vs' := fun a ha => by
    by_cases hs : a ∈ collectFlushLargeDedupArrs
    · exact hlen' a hs
    · have he : vs' a = vs a := by
        cases a <;> first | rfl | exact absurd (by decide) hs
      rw [he, expectedArrLen_congr_hdr hcfg]; exact hlen a ha
  have hb' : DenseHdrBounds h' :=
    { max_vars_lt := hb.max_vars_lt, arena_cap_lt := hb.arena_cap_lt, wcap_lt := hb.wcap_lt,
      cur_vars_le := hb.cur_vars_le, arena_len_le := hb.arena_len_le, wlen_le := hwhb'.wlen_le,
      trail_end_le := hb.trail_end_le, propagated_le := hb.propagated_le }
  have hdw' : DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk :=
    ⟨hbin'.layout, fun l hl => ed_binOnlySlice_to_dense (hbin'.slices l hl)⟩
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    unfold ModeWatchesInv; simp only [h', collectFlushHdr, FullHdr.set_num_binary,
      FullHdr.set_wusable, FullHdr.set_wlen, hdm, ↓reduceIte]
    exact ⟨hbin'.layout, fun l hl => ed_binOnlySlice_to_watch (hbin'.slices l hl)⟩
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    { ext_sound := hw.ext_sound, inconsistent_sound := hw.inconsistent_sound, arena := hw.arena,
      watches := hmw', cur_level_le := hw.cur_level_le, trail_lits_lt := hw.trail_lits_lt,
      trail_vars_nodup := hw.trail_vars_nodup, vals_domain := hw.vals_domain,
      vals_neg_iff := hw.vals_neg_iff, trail_vals_true := hw.trail_vals_true,
      vals_pos_on_trail := hw.vals_pos_on_trail, vals_lvl_le := hw.vals_lvl_le,
      dec_earliest := hw.dec_earliest, levels_inhabited := hw.levels_inhabited,
      vals_level0_sound := hw.vals_level0_sound, trail_pos_inv := hw.trail_pos_inv,
      vals_level0_rsn_none := hw.vals_level0_rsn_none, frame_trail_lt := hw.frame_trail_lt,
      frame_trail_mono := hw.frame_trail_mono, frame_trail_before_lt := hw.frame_trail_before_lt,
      reason_inv := hw.reason_inv, reason_lit_mem := hw.reason_lit_mem, srch_ok := hw.srch_ok }
  have hlm_pres : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8 := by
    intro hl0 l hl
    change lm'[l]?.getD 0#8 = 0#8
    by_cases hcv : l < 2 * h.cur_vars.toNat
    · exact hlm0 l hcv
    · rw [hlmge l (by omega)]; exact hl0 l hl
  refine hQ h' vs' m' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ hb' hlen'' hw' hdw'
    hcl0 hdm rfl rfl rfl rfl rfl rfl hlm_pres ?_
  rw [ArrSet.carve (h := h') (as := enterDenseArrs) (vs := vs')
    collectFlushLargeDedupArrs hsub enterDenseArrs_nodup hnd, hrest]
  simp only [denseEmpFrame, sep_emp, sep_assoc]
  rw [hfilt] at hm'
  framecalc using hm'

private theorem ed_idx_add3_zext_mul4 (p : BitVec 64) (i : BitVec 32)
    (hp : p.toNat + 3 + i.toNat < 2 ^ 61) :
    ((p + 3#64 + i.setWidth 64) * 4#64).toNat / 4 = p.toNat + 3 + i.toNat := by
  have hi := bv32_setWidth64_toNat i
  rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, hi,
    show (3#64 : BitVec 64).toNat = 3 from rfl, show (4#64 : BitVec 64).toNat = 4 from rfl,
    Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem ed_m6cap_of_cfg {h1 h2 : FullHdr}
    (hm6 : DenseM6CapBounds h1) (hcfg : h1.CfgEq h2) : DenseM6CapBounds h2 :=
  ⟨by have hd : h2.delayed_cap = h1.delayed_cap := congrArg FullHdrCfg.delayed_cap hcfg
      rw [hd]; exact hm6.delayed_cap_lt,
   by have hs : h2.scratch_cap = h1.scratch_cap := congrArg FullHdrCfg.scratch_cap hcfg
      rw [hs]; exact hm6.scratch_cap_lt⟩

private theorem ed_denseWatches_of_push {F_cur : List (List Nat)} {h : FullHdr}
    {ar wvec wstk wvec' wstk' wsort' : List (BitVec 32)} {wlen' : BitVec 64}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hdw : DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat ar wvec wstk)
    (hpost : PushWatchPost h wvec wstk lit w0 cref 2#32 ok wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hw0_ge3 : 3 ≤ w0.toNat)
    (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs ar h.arena_len.toNat) :
    DenseWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat wlen'.toNat ar wvec' wstk' := by
  obtain ⟨_, _, _, _, hlay', hoth, honT, honF⟩ := hpost
  refine ⟨hlay', fun l hl => ?_⟩
  by_cases hll : l = lit.toNat
  · subst hll
    cases ok with
    | false =>
      obtain ⟨hsz, hpre⟩ := honF rfl hl
      rw [hsz]; exact denseWatchSliceOk_relocate hpre (hdw.slices lit.toNat hl)
    | true =>
      obtain ⟨_, _, hsz, hpre, hw0', hw1'⟩ := honT rfl
      rw [hsz]
      exact denseWatchSliceOk_append_occ hpre (hdw.slices lit.toNat hl) hw0' (hw1' rfl)
        hw0_flag hw0_ge3 hcref_lt hcref_mem
  · obtain ⟨hsz, hpre⟩ := hoth l hl hll
    rw [hsz]; exact denseWatchSliceOk_relocate hpre (hdw.slices l hl)

private theorem ed_push_upd {HFr : FullHdr → FullHdr → Prop} {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h hL : FullHdr}
    {vsL : ArrVals} {wlen' wu' : BitVec 64} {wvec' wstk' wsort' : List (BitVec 32)}
    {lit w0 cref : BitVec 32} {ok : Bool}
    (hHFr : HdrFrameOps HFr) (hfrL : HFr h hL) (hbL : DenseHdrBounds hL)
    (hm6cL : DenseM6CapBounds hL) (hlenL : ArrLensOk hL enterDenseArrs vsL)
    (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk)
    (hdmL : hL.dense_mode = 0#64)
    (hpost : PushWatchPost hL vsL.watch_vec vsL.watch_stk lit w0 cref 2#32 ok
      wlen' wvec' wstk' wsort')
    (hw0_flag : (w0 &&& 0x80000000#32) = 0#32) (hw0_ge3 : 3 ≤ w0.toNat)
    (hcref_lt : cref.toNat < 0x80000000)
    (hcref_mem : cref.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat) :
    let h' := (hL.set_wlen wlen').set_wusable wu'
    let vs' := { vsL with watch_vec := wvec', watch_stk := wstk', wsort := wsort' }
    HFr h h' ∧ DenseHdrBounds h' ∧ DenseM6CapBounds h' ∧
    ArrLensOk h' enterDenseArrs vs' ∧ CoreWitnessInv F0 F_cur h' vs' ∧
    DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk := by
  intro h' vs'
  have hdw' := ed_denseWatches_of_push hdwL hpost hw0_flag hw0_ge3 hcref_lt hcref_mem
  have hmw' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    change ModeWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat wlen'.toNat hL.dense_mode
      vsL.arena wvec' wstk'
    unfold ModeWatchesInv; simp only [hdmL, ↓reduceIte]
    exact denseWatchesInv_toWatchesInv hdw'
  refine ⟨hHFr.trans hfrL (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
    { hbL with wlen_le := hpost.1 }, { hm6cL with }, ?_, { hwL with watches := hmw' }, hdw'⟩
  intro a ha
  cases a with
  | watch_vec => exact hpost.2.1
  | watch_stk => exact hpost.2.2.1
  | wsort => exact hpost.2.2.2.1
  | _ => exact hlenL _ ha

private theorem ed_mark_garb_upd {HFr : FullHdr → FullHdr → Prop}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64} {h hL : FullHdr}
    {extL : List (BitVec 64)} {vsL : ArrVals} {fl' : List (BitVec 32)} {R : Mem 64 → Prop}
    {p ag' ni' : BitVec 64} {m' : Mem 64}
    (hHFr : HdrFrameOps HFr)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.cur_level = h.cur_level →
      h'.trail_end = h.trail_end → h'.propagated = h.propagated → F hp h = F hp h')
    (hfrL : HFr h hL) (hbL : DenseHdrBounds hL) (hm6cL : DenseM6CapBounds hL)
    (hlenL : ArrLensOk hL enterDenseArrs vsL) (hwL : CoreWitnessInv F0 F_cur hL vsL)
    (hdwL : DenseWatchesInv F_cur hL.cur_vars.toNat hL.arena_len.toNat hL.wlen.toNat
      vsL.arena vsL.watch_vec vsL.watch_stk)
    (hndL : ArenaVarsNodup hL.arena_len.toNat vsL.arena)
    (hllL : LastLearnedWf hL.arena_len.toNat vsL.arena vsL.last_learned)
    (hfrokL : FirstReducibleOk hL.arena_len.toNat hL.first_reducible vsL.arena)
    (hl0L : hL.cur_level = 0#64)
    (hp_mem : p.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hp_lt : p.toNat < vsL.arena.length)
    (hfl'_len : fl'.length = vsL.flags.length)
    (hm' : (Eq (((hL.set_arena_garbage ag').set_num_irred ni').At hp) ⋆
      array64 (hp - 2304#64) extL ⋆ array (t := i8) hL.values vsL.values ⋆
      array (t := i32) hL.arena (vsL.arena.set p.toNat (vsL.arena[p.toNat]'hp_lt |||
        0x00080000#32)) ⋆ array (t := i32) hL.flags fl' ⋆
      ArrSet hL EdScanRest.tail vsL ⋆ F hp hL ⋆ R) m') :
    let h' := (hL.set_arena_garbage ag').set_num_irred ni'
    let ar' := vsL.arena.set p.toNat (arenaHdr vsL.arena p.toNat ||| 0x00080000#32)
    let vs' := { vsL with arena := ar', flags := fl' }
    HFr h h' ∧ DenseHdrBounds h' ∧ DenseM6CapBounds h' ∧
    ArrLensOk h' enterDenseArrs vs' ∧ CoreWitnessInv F0 F_cur h' vs' ∧
    DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena ∧
    arenaClauseRefs vs'.arena hL.arena_len.toNat =
      arenaClauseRefs vsL.arena hL.arena_len.toNat ∧
    (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) extL ⋆ ArrSet h' enterDenseArrs vs' ⋆
      F hp h' ⋆ R) m' := by
  intro h' ar' vs'
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
  have hfl_len : vsL.flags.length = hL.max_vars.toNat := hlenL .flags (by decide)
  have halen : hL.arena_len.toNat ≤ vsL.arena.length := by have := hbL.arena_len_le; omega
  obtain ⟨hrefs, hw', hnd', hll', hfrok'⟩ :=
    coreWitnessInv_markGarb_level0 halen hwL hl0L hp_mem ag' ni'
  have hw'' : CoreWitnessInv F0 F_cur h' vs' :=
    { hw' with }
  have hhdr : arenaHdr vsL.arena p.toNat = vsL.arena[p.toNat]'hp_lt := by
    unfold arenaHdr; rw [List.getElem?_eq_getElem hp_lt, Option.getD_some]
  have hdw' : DenseWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk :=
    ⟨hdwL.layout, fun l hl =>
      denseWatchSliceOk_mono (by rw [CNF.entails_def]; exact fun _ p => p) (Nat.le_refl _)
        (fun r hr => hrefs.symm ▸ hr) (fun _ _ => rfl) (hdwL.slices l hl)⟩
  refine ⟨hHFr.trans hfrL (hHFr.of_dense ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩),
    { hbL with }, { hm6cL with }, ?_, hw'', hdw',
    hnd' hndL, hll' hllL, hfrok' hfrokL, hrefs, ?_⟩
  · intro a ha
    cases a with
    | arena =>
      change (vsL.arena.set _ _).length = hL.arena_cap.toNat
      rw [List.length_set]; exact har_len
    | flags =>
      change fl'.length = hL.max_vars.toNat
      rw [hfl'_len]; exact hfl_len
    | _ => exact hlenL _ ha
  · have hrest : ArrSet hL EdScanRest.tail vs' = ArrSet hL EdScanRest.tail vsL :=
      ArrSet.congr_vals fun a ha => by cases a <;> first | rfl | exact absurd ha (by decide)
    have hfl_eq : ArrSet hL EdScanRest vs' =
        (array (t := i32) hL.flags fl' ⋆ ArrSet hL EdScanRest.tail vsL) := by
      change (array (t := i32) hL.flags fl' ⋆ ArrSet hL EdScanRest.tail vs') = _
      rw [hrest]
    rw [← ArrSet.congr_hdr (h := hL) (h' := h') rfl, arrSet_carve_enterDense_scan, hfl_eq,
      ← hF hp hL h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl]
    change (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) extL ⋆
      (array (t := i8) hL.values vsL.values ⋆ array (t := i32) hL.arena ar' ⋆
        (array (t := i32) hL.flags fl' ⋆ ArrSet hL EdScanRest.tail vsL)) ⋆ F hp hL ⋆ R) m'
    rw [show ar' = vsL.arena.set p.toNat (vsL.arena[p.toNat]'hp_lt ||| 0x00080000#32) from by
      dsimp only [ar']; rw [hhdr]]
    simpa only [sep_assoc] using hm'

private abbrev EdDenseReady (HFr : FullHdr → FullHdr → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h : FullHdr)
    (vs : ArrVals) (ext : List (BitVec 64)) (R : Mem 64 → Prop)
    (hD : FullHdr) (vsD : ArrVals) (mD : Mem 64) : Prop :=
  HFr h hD ∧ DenseHdrBounds hD ∧ DenseM6CapBounds hD ∧
  ArrLensOk hD enterDenseArrs vsD ∧ CoreWitnessInv F0 F_cur hD vsD ∧
  DenseWatchesInv F_cur hD.cur_vars.toNat hD.arena_len.toNat hD.wlen.toNat
    vsD.arena vsD.watch_vec vsD.watch_stk ∧
  ArenaVarsNodup hD.arena_len.toNat vsD.arena ∧
  LastLearnedWf hD.arena_len.toNat vsD.arena vsD.last_learned ∧
  FirstReducibleOk hD.arena_len.toNat hD.first_reducible vsD.arena ∧
  hD.fuel.toNat ≤ h.fuel.toNat ∧ hD.cur_level = 0#64 ∧ hD.dense_mode = 0#64 ∧
  vsD.glue_used[23]? = vs.glue_used[23]? ∧
  ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
    ∀ l < 2 * hD.max_vars.toNat, vsD.lit_mark[l]?.getD 0#8 = 0#8) ∧
  (Eq (hD.At hp) ⋆ array64 (hp - 2304#64) ext ⋆ ArrSet hD enterDenseArrs vsD ⋆ F hp hD ⋆ R) mD

private abbrev EdClausePost (HFr : FullHdr → FullHdr → Prop)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (F0 : CNF Nat) (F_cur : List (List Nat)) (hp : BitVec 64) (h h4 : FullHdr)
    (vs : ArrVals) (ext : List (BitVec 64)) (R : Mem 64 → Prop) (arL : List (BitVec 32))
    (mN : Mem 64) : Prop :=
  ∃ hN vsN, EdDenseReady HFr F F0 F_cur hp h vs ext R hN vsN mN ∧
    hN.arena_len = h4.arena_len ∧ hN.arena_cap = h4.arena_cap ∧
    hN.cur_vars = h4.cur_vars ∧ hN.max_vars = h4.max_vars ∧
    hN.values = h4.values ∧ hN.arena = h4.arena ∧
    arenaClauseRefs vsN.arena h4.arena_len.toNat = arenaClauseRefs arL h4.arena_len.toNat

private noncomputable abbrev edSatScanAst (arenaPtr valuesPtr nlits p : BitVec 64) (sz : BitVec 32)
    (J : Cont [Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_1 : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_1.fst, Arg.var sz, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 3, ()) } fun p_a =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_1.fst, ()) } fun p_3 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_a.fst, Arg.var p_3.fst, ()) } fun p_b =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_b.fst, Arg.imm 4, ()) } fun p_c =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_c.fst, ()) } fun p_d =>
            Expr.load i32 (Arg.var p_d.fst) fun ld =>
              Expr.group
                (fun (_ : Tup Cont [[]]) =>
                  Blocks.cons
                    (fun (_ : Tup Val []) =>
                      Expr.let_
                        { sig := [i32, i32], code := OpCode.add i32,
                          args := (Arg.var p_1.fst, Arg.imm 1, ()) } fun p_e =>
                      Expr.jump Js.fst (Arg.var p_e.fst, ()))
                    Blocks.nil)
                fun (Js_2 : Tup Cont [[]]) =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var ld, ()) } fun p_e =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                    args := (Arg.var p_e.fst, Arg.var nlits, ()) } fun p_f =>
                Expr.jnz (Arg.var p_f.fst)
                  (Expr.let_
                    { sig := [i32], code := OpCode.zext 32 64,
                      args := (Arg.var ld, ()) } fun p_g =>
                  Expr.let_
                    { sig := [i64, i64], code := OpCode.add i64,
                      args := (Arg.var valuesPtr, Arg.var p_g.fst, ()) } fun p_h =>
                  Expr.load i8 (Arg.var p_h.fst) fun ld_1 =>
                  Expr.let_
                    { sig := [i32], code := OpCode.trunc 32 8, args := (Arg.imm 0, ()) } fun p_i =>
                  Expr.let_
                    { sig := [i8], code := OpCode.sext 8 32,
                      args := (Arg.var ld_1, ()) } fun p_4 =>
                  Expr.let_
                    { sig := [i8], code := OpCode.sext 8 32,
                      args := (Arg.var p_i.fst, ()) } fun p_j =>
                  Expr.let_
                    { sig := [i32, i32], code := OpCode.cmp .sgt i32 Ty.bool rfl,
                      args := (Arg.var p_4.fst, Arg.var p_j.fst, ()) } fun p_k =>
                  Expr.jnz (Arg.var p_k.fst)
                    (Expr.jump (J, ()).fst (Arg.imm true, Arg.var p_1.fst, ()))
                    (Expr.jump Js_2.fst ()))
                  (Expr.jump Js_2.fst ()))
            (Expr.jump (J, ()).fst (Arg.imm false, Arg.var p_1.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem ed_sat_scan_wp (Γ : Env) (Q : Post [Ty.bool]) (X : XPost)
    (arenaPtr valuesPtr nlits p : BitVec 64) (sz : BitVec 32) (J : Cont [Ty.bool, i32])
    (cv : Nat) (ar : List (BitVec 32)) (vals : List (BitVec 8))
    (R_scan : Mem 64 → Prop) (ml : Mem 64)
    (hnlits : nlits.toNat = 2 * cv) (hvals_le : 2 * cv ≤ vals.length)
    (har_bd : ar.length < 2 ^ 61) (hbd_p : p.toNat + 3 + sz.toNat ≤ ar.length)
    (hm_scan : (array (t := i8) valuesPtr vals ⋆ array (t := i32) arenaPtr ar ⋆ R_scan) ml)
    (hSatDone : ∀ xs mS, mS = ml → J xs mS) :
    wp Γ Q X (edSatScanAst arenaPtr valuesPtr nlits p sz J) ml := by
  unfold edSatScanAst
  refine wp_loop_inv (ts := [i32]) (fun (kk, ()) m1 => m1 = ml ∧ kk.toNat ≤ sz.toNat)
    (fun (kk, ()) _ => sz.toNat - kk.toNat) ?_ ?_
  · intro _ hIn
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, by change 0 ≤ sz.toNat; omega⟩
  · rintro _ ⟨kk, ⟨⟩⟩ m1 ⟨rfl, hkk_le⟩ hIn
    rw [Blocks.get_here]
    by_cases hkk_lt : kk.toNat < sz.toNat
    · have hidx_k := ed_idx_add3_zext_mul4 p kk (by omega)
      have hnk : (kk + 1).toNat = kk.toNat + 1 := by have := sz.isLt; bv_omega
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_join_group (ts := []) (fun _ m2 => m2 = m1) ?_ ?_
          · rintro _ ⟨⟩ m2 rfl
            rw [Blocks.get_here]
            sym =>
              fsteps_nogrp
              · ftactic => change sz.toNat - (kk + 1).toNat < sz.toNat - kk.toNat; omega
              · ftactic => exact ⟨rfl, by rw [hnk]; omega⟩
          · intro _ hInc
            sym =>
              fsteps_nogrp
              · ftactic => rfl
              · ftactic => rfl
              · ftactic => rfl
    · sym =>
        fsteps_nogrp
        ftactic => rfl

private noncomputable abbrev edPushLoopAst (hp arenaPtr p : BitVec 64) (sz : BitVec 32) (J
    : Cont [i32]) :
    Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_1 : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_1.fst, Arg.var sz, ()) } fun p_2 =>
          Expr.jnz (Arg.var p_2.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 3, ()) } fun p_3 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_1.fst, ()) } fun p_4 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_3.fst, Arg.var p_4.fst, ()) } fun p_5 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_5.fst, Arg.imm 4, ()) } fun p_6 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_6.fst, ()) } fun p_7 =>
            Expr.load i32 (Arg.var p_7.fst) fun ld =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var sz, Arg.imm 2147483647, ()) } fun p_8 =>
            Expr.let_
              { sig := [i64], code := OpCode.trunc 64 32, args := (Arg.var p, ()) } fun p_9 =>
            Expr.call (as := [i64, i32, i32, i32, i32]) (bs := [Ty.bool]) "kissat_push_watch"
              (Arg.var hp, Arg.var ld, Arg.var p_8.fst, Arg.var p_9.fst, Arg.imm 2, ()) fun p_r =>
            Expr.jnz (Arg.var p_r.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.add i32,
                  args := (Arg.var p_1.fst, Arg.imm 1, ()) } fun p_10 =>
              Expr.jump Js.fst (Arg.var p_10.fst, ()))
              (Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var hp, Arg.imm 760, ()) } fun p_10 =>
              Expr.store (t := i64) (Arg.imm 1) (Arg.var p_10.fst)
                (Expr.call (as := [i64]) (bs := [i64]) "kissat_sparse_collect" (Arg.var hp, ())
                  fun _ => Expr.ret (Arg.imm false, ()))))
            (Expr.jump (J, ()).fst (Arg.var p_1.fst, ())))
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private theorem ed_push_loop_wp (Γ : Env)
    {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hHFr : HdrFrameOps HFr)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.cur_level = h.cur_level →
      h'.trail_end = h.trail_end → h'.propagated = h.propagated → F hp h = F hp h')
    (hCollect : Γ.Has "kissat_sparse_collect" (sparseCollectCoreSpecWith HFr F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith enterDenseArrs F))
    (Q : Post [Ty.bool]) (X : XPost) (hp p : BitVec 64) (sz : BitVec 32) (J : Cont [i32])
    (h h4 hL : FullHdr) (F0 : CNF Nat) (F_cur3 : List (List Nat))
    (ext ext3 : List (BitVec 64)) (vs vsL : ArrVals) (R : Mem 64 → Prop) (mS : Mem 64)
    (hm6g3 : M6Geom hp ext3) (hm6r3 : ExtRel ext ext3)
    (hreadyL : EdDenseReady HFr F F0 F_cur3 hp h vs ext3 R hL vsL mS)
    (halL : hL.arena_len = h4.arena_len) (hacL : hL.arena_cap = h4.arena_cap)
    (hcvL : hL.cur_vars = h4.cur_vars) (hmvL : hL.max_vars = h4.max_vars)
    (hvpL : hL.values = h4.values) (hapL : hL.arena = h4.arena)
    (hp_mem : p.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat)
    (hsz3 : 3 ≤ sz.toNat) (hbd_p : p.toNat + 3 + sz.toNat ≤ vsL.arena.length)
    (hJ : ∀ xs mN, EdClausePost HFr F F0 F_cur3 hp h h4 vs ext3 R vsL.arena mN → J xs mN)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext ext' → HFr h h' → DenseHdrBounds h' →
      ArrLensOk h' enterDenseArrs vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
      (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
        ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R)
        m' → Q (ok, ()) m') :
    wp Γ Q X (edPushLoopAst hp h4.arena p sz J) mS := by
  have hbL := hreadyL.2.1
  have hac_lt := hbL.arena_cap_lt; unfold dimacsBound at hac_lt
  have har_len : vsL.arena.length = hL.arena_cap.toNat := hreadyL.2.2.2.1 .arena (by decide)
  let PSt := BitVec 32 × FullHdr × ArrVals
  let PInv : PSt → Mem 64 → Prop := fun (kk, hP, vsP) mP =>
    kk.toNat ≤ sz.toNat ∧ EdDenseReady HFr F F0 F_cur3 hp h vs ext3 R hP vsP mP ∧
    hP.arena_len = h4.arena_len ∧ hP.arena_cap = h4.arena_cap ∧
    hP.cur_vars = h4.cur_vars ∧ hP.max_vars = h4.max_vars ∧
    hP.values = h4.values ∧ hP.arena = h4.arena ∧ vsP.arena = vsL.arena
  unfold edPushLoopAst
  refine wp_while_state1 (α := PSt) (fun st => st.1) (fun st => sz.toNat - st.1.toNat) PInv ?_ ?_
  · intro _ hPLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        exact hPLoop (0#32, hL, vsL) mS
          ⟨by change 0 ≤ sz.toNat; omega, hreadyL, halL, hacL, hcvL, hmvL, hvpL, hapL, rfl⟩
  · rintro _ ⟨kk, hP, vsP⟩ mP
      ⟨hkk_le,
        ⟨hfrP, hbP, hm6cP, hlenP, hwP, hdwP, hndP, hllP, hfrokP, hflP, hl0P, hdmP, hguP, hlmP,
          hmP⟩,
        halP, hacP, hcvP, hmvP, hvpP, hapP, harP⟩ hPLoop
    rw [Blocks.get_here]
    by_cases hkk_lt : kk.toNat < sz.toNat
    · have hidx_k := ed_idx_add3_zext_mul4 p kk (by omega)
      have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
      have hp32_ne : p.setWidth 32 ≠ 0xFFFFFFFF#32 := by
        intro he
        have : (p.setWidth 32).toNat = 0xFFFFFFFF := by rw [he]; rfl
        rw [hp32] at this; omega
      have hnk : (kk + 1).toNat = kk.toNat + 1 := by have := sz.isLt; bv_omega
      have hmP_a : (Eq (hP.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
          array (t := i32) h4.arena vsP.arena ⋆ ArrSet hP EdArenaRest vsP ⋆ F hp hP ⋆ R) mP := by
        rw [arrSet_carve_enterDense_arena, hapP] at hmP
        simpa only [sep_assoc] using hmP
      clear hmP
      sym =>
        fsteps_nogrp
        ftactic =>
          refine wp_call_of_spec _ _ (hPush _ mP _ X ?_)
          dsimp only [pushWatchSpecWith, vals, Arg.val]
          refine ⟨hP, vsP, array64 (hp - 2304#64) ext3 ⋆ R,
            hbP.max_vars_lt, hbP.arena_cap_lt, hbP.wcap_lt,
            hbP.cur_vars_le, hbP.arena_len_le, hbP.wlen_le, hlenP, hdwP.layout,
            (fun h1 => by cases h1), (fun _ => ⟨(bv32_mask_7fffffff_basic _).2, hp32_ne⟩),
            (by rw [arrSet_carve_enterDense_arena, hapP]; framecalc), ?_⟩
          intro okP wlenP wuP wvecP wstkP wsortP mP1 hpostP hmP1
          let hP1 := (hP.set_wlen wlenP).set_wusable wuP
          let vsP1 := { vsP with watch_vec := wvecP, watch_stk := wstkP, wsort := wsortP }
          have hsz_lt31 : sz.toNat < 0x80000000 := by omega
          obtain ⟨hw0f, _, hw0ge3⟩ := bv32_mask_7fffffff_props hsz3 hsz_lt31
          obtain ⟨hfrP1, hbP1, hm6cP1, hlenP1, hwP1, hdwP1⟩ :=
            ed_push_upd (wu' := wuP) hHFr hfrP hbP hm6cP hlenP hwP hdwP hdmP hpostP
              hw0f hw0ge3 (by rw [hp32]; omega)
              (by rw [hp32, halP, harP, ← halL]; exact hp_mem)
          sym =>
            fsteps_nogrp
            · ftactic =>
                exact hPLoop (kk + 1, hP1, vsP1) mP1
                  (by change sz.toNat - (kk + 1).toNat < sz.toNat - kk.toNat; omega)
                  ⟨by rw [hnk]; omega,
                    ⟨hfrP1, hbP1, hm6cP1, hlenP1, hwP1, hdwP1, hndP, hllP, hfrokP, hflP, hl0P,
                      hdmP, hguP, hlmP, by dsimp only [hP1, vsP1]; framecalc⟩,
                    halP, hacP, hcvP, hmvP, hvpP, hapP, harP⟩
            · ftactic =>
                let hP2 := hP1.set_oom 1#64
                refine wp_call_of_spec _ _ (hCollect _ _ _ X ?_)
                dsimp only [sparseCollectCoreSpecWith, vals, Arg.val]
                refine ⟨hP2, F0, F_cur3, vsP1, array64 (hp - 2304#64) ext3 ⋆ R,
                  { hbP1 with }, { hm6cP1 with },
                  (fun a ha => by
                    rw [expectedArrLen_congr_hdr (h := hP1) (h' := hP2) rfl]; exact hlenP1 a ha),
                  { hwP1 with }, Or.inr hdwP1, hndP, hllP, hl0P, hdmP,
                  (by rw [← ArrSet.congr_hdr (h := hP1) (h' := hP2) rfl,
                        ← hF hp hP1 hP2 ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl]
                      dsimp only [hP1, vsP1]; framecalc), ?_⟩
                intro _ hC vsC mC hfrC hbC hlenC hwC hwatC hndC hllC hfrokC hl0C hdmC hflC _ _
                  hguC hlmC hmC
                have hmv_C : hC.max_vars = hP.max_vars :=
                  congrArg FullHdrCfg.max_vars (hHFr.cfg hfrC)
                exact hQ false hC ext3 vsC mC hm6g3 hm6r3
                  (hHFr.trans (hHFr.trans hfrP1 (hHFr.of_dense (h1 := hP1) (h2 := hP2)
                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) hfrC)
                  hbC hlenC hndC hllC hfrokC (by rw [hflC]; exact hflP) hl0C ⟨F_cur3, hwC⟩
                  (fun hf => by cases hf) (fun _ => hdmC) (fun _ _ => hwatC)
                  (hguC.trans hguP)
                  (fun hl0 l hl => by rw [hlmC]; exact hlmP hl0 l (hmv_C ▸ hl)) (by framecalc)
    · sym =>
        fsteps_nogrp
        ftactic =>
          exact ⟨hP, vsP, ⟨hfrP, hbP, hm6cP, hlenP, hwP, hdwP, hndP, hllP, hfrokP, hflP, hl0P,
            hdmP, hguP, hlmP, hmP⟩, halP, hacP, hcvP, hmvP, hvpP, hapP, by rw [harP]⟩

private theorem ed_arena_next_pre {HFr : FullHdr → FullHdr → Prop}
    {F : BitVec 64 → FullHdr → Mem 64 → Prop}
    {F0 : CNF Nat} {F_cur3 : List (List Nat)} {hp p : BitVec 64} {h h4 hN : FullHdr}
    {ext3 : List (BitVec 64)} {vs vsN : ArrVals} {arL : List (BitVec 32)}
    {R : Mem 64 → Prop} {mN : Mem 64} {Q : Post [i32]} {X : XPost}
    (hreadyN : EdDenseReady HFr F F0 F_cur3 hp h vs ext3 R hN vsN mN)
    (halN : hN.arena_len = h4.arena_len)
    (hrefN : arenaClauseRefs vsN.arena h4.arena_len.toNat =
      arenaClauseRefs arL h4.arena_len.toNat)
    (hp_mem : p.toNat ∈ arenaClauseRefs arL h4.arena_len.toNat)
    (hK : ∀ (np32 : BitVec 32),
      (np32.setWidth 64).toNat = arenaNextOff vsN.arena hN.arena_len.toNat p.toNat →
      h4.arena_len.toNat - (np32.setWidth 64).toNat < h4.arena_len.toNat - p.toNat →
      ((np32.setWidth 64).toNat = h4.arena_len.toNat ∨
        (np32.setWidth 64).toNat ∈ arenaClauseRefs vsN.arena h4.arena_len.toNat) →
      Q (np32, ()) mN) :
    arenaNextSpec (hp, p.setWidth 32, ()) mN Q X := by
  obtain ⟨_, hbN, _, hlenN, hwN, _, _, _, _, _, _, _, _, _, hmN⟩ := hreadyN
  have hp_memN : p.toNat ∈ arenaClauseRefs vsN.arena hN.arena_len.toNat := by
    rw [halN, hrefN]; exact hp_mem
  have hpwfN := hwN.arena.refs_wf p.toNat hp_memN
  have harN_len : vsN.arena.length = hN.arena_cap.toNat := hlenN .arena (by decide)
  have hcap := hbN.arena_cap_lt; have halen := hbN.arena_len_le; unfold dimacsBound at hcap
  have hp32 : (p.setWidth 32).toNat = p.toNat := bv64_setWidth32_toNat (by omega)
  refine ⟨hN, vsN.arena, array64 (hp - 2304#64) ext3 ⋆ ArrSet hN EdArenaRest vsN ⋆ F hp hN ⋆ R,
    ⟨halen, harN_len, by omega⟩, by rw [arrSet_carve_enterDense_arena] at hmN; framecalc, ?_⟩
  have hne : arenaNextOff vsN.arena hN.arena_len.toNat (p.setWidth 32).toNat =
      arenaNextOff vsN.arena hN.arena_len.toNat p.toNat := by rw [hp32]
  rw [hne]
  let np32 := BitVec.ofNat 32 (arenaNextOff vsN.arena hN.arena_len.toNat p.toNat)
  have hnp_n : (np32.setWidth 64).toNat = arenaNextOff vsN.arena hN.arena_len.toNat p.toNat := by
    dsimp only [np32]; rw [bv32_setWidth64_toNat, bv32_ofNat_toNat (by omega)]
  have hnp_mem := arenaClauseRefs_next_mem hwN.arena hp_memN
  exact hK np32 hnp_n (by rw [hnp_n, ← halN]; omega) (by rw [hnp_n, ← halN]; exact hnp_mem)

private noncomputable abbrev edMarkElimAst (hp arenaPtr valuesPtr p : Val i64) (sz : Val i32)
    (k : Expr Val Cont [Ty.bool]) : Expr Val Cont [Ty.bool] :=
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 800, ()) }
    fun p_fl =>
  Expr.load i64 (Arg.var p_fl.fst) fun fl_s =>
  Expr.let_
    { sig := [i64, i64], code := OpCode.add i64, args := (Arg.var hp, Arg.imm 776, ()) }
    fun p_cv =>
  Expr.load i64 (Arg.var p_cv.fst) fun cv_s =>
  Expr.group
    (fun (Js : Tup Cont [[i32]]) =>
      Blocks.cons
        (fun (p_mk : Tup Val [i32]) =>
          Expr.let_
            { sig := [i32, i32], code := OpCode.cmp .ult i32 Ty.bool rfl,
              args := (Arg.var p_mk.fst, Arg.var sz, ()) } fun p_c =>
          Expr.jnz (Arg.var p_c.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p, Arg.imm 3, ()) } fun p_3 =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_mk.fst, ()) }
              fun p_mk64 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_3.fst, Arg.var p_mk64.fst, ()) } fun p_idx =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_idx.fst, Arg.imm 4, ()) } fun p_off =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_off.fst, ()) } fun p_ptr =>
            Expr.load i32 (Arg.var p_ptr.fst) fun ld_l =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.lshr i32,
                args := (Arg.var ld_l, Arg.imm 1, ()) } fun p_mv =>
            Expr.group
              (fun (_ : Tup Cont [[]]) =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i32, i32], code := OpCode.add i32,
                        args := (Arg.var p_mk.fst, Arg.imm 1, ()) } fun p_n =>
                    Expr.jump Js.fst (Arg.var p_n.fst, ()))
                  Blocks.nil)
              fun (Jn : Tup Cont [[]]) =>
            Expr.let_
              { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_mv.fst, ()) }
              fun p_mv64 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
                args := (Arg.var p_mv64.fst, Arg.var cv_s, ()) } fun p_lt =>
            Expr.jnz (Arg.var p_lt.fst)
              (Expr.let_
                { sig := [i32], code := OpCode.zext 32 64, args := (Arg.var p_mv.fst, ()) }
                fun p_mv64b =>
              Expr.let_
                { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 1, ()) }
                fun p_sh1 =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.shl i64,
                  args := (Arg.var p_mv64b.fst, Arg.var p_sh1.fst, ()) } fun p_vidx =>
              Expr.let_
                { sig := [i64, i64], code := OpCode.add i64,
                  args := (Arg.var valuesPtr, Arg.var p_vidx.fst, ()) } fun p_vptr =>
              Expr.load i8 (Arg.var p_vptr.fst) fun ld_v =>
              Expr.let_
                { sig := [i32], code := OpCode.trunc 32 8,
                  args := (Arg.imm 0, ()) } fun p_z8 =>
              Expr.let_
                { sig := [i8], code := OpCode.sext 8 32,
                  args := (Arg.var ld_v, ()) } fun p_v32 =>
              Expr.let_
                { sig := [i8], code := OpCode.sext 8 32,
                  args := (Arg.var p_z8.fst, ()) } fun p_z32 =>
              Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                  args := (Arg.var p_v32.fst, Arg.var p_z32.fst, ()) } fun p_vz =>
              Expr.jnz (Arg.var p_vz.fst)
                (Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_mv.fst, ()) } fun p_f1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_f1.fst, Arg.imm 4, ()) } fun p_fo1 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var fl_s, Arg.var p_fo1.fst, ()) } fun p_fp1 =>
                Expr.let_
                  { sig := [i32], code := OpCode.zext 32 64,
                    args := (Arg.var p_mv.fst, ()) } fun p_f2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.mul i64,
                    args := (Arg.var p_f2.fst, Arg.imm 4, ()) } fun p_fo2 =>
                Expr.let_
                  { sig := [i64, i64], code := OpCode.add i64,
                    args := (Arg.var fl_s, Arg.var p_fo2.fst, ()) } fun p_fp2 =>
                Expr.load i32 (Arg.var p_fp2.fst) fun ld_f =>
                Expr.let_
                  { sig := [i32, i32], code := OpCode.or i32,
                    args := (Arg.var ld_f, Arg.imm 16, ()) } fun p_fn =>
                Expr.store (Arg.var p_fn.fst) (Arg.var p_fp1.fst)
                  (Expr.jump Jn.fst ()))
                (Expr.jump Jn.fst ()))
              (Expr.jump Jn.fst ()))
            k)
        Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

private noncomputable abbrev edConnectLoopAst (hp valuesPtr arenaPtr nlits : BitVec 64) (Jconn
    : Cont []) :
    Expr Val Cont [Ty.bool] :=
  Expr.group
    (fun (Js_1 : Tup Cont [[i64]]) =>
      Blocks.cons
        (fun (p_14 : Tup Val [i64]) =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.add i64,
              args := (Arg.var hp, Arg.imm 48, ()) } fun p_15 =>
          Expr.load i64 (Arg.var p_15.fst) fun ld_3 =>
          Expr.let_
            { sig := [i64, i64], code := OpCode.cmp .ult i64 Ty.bool rfl,
              args := (Arg.var p_14.fst, Arg.var ld_3, ()) } fun p_16 =>
          Expr.jnz (Arg.var p_16.fst)
            (Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_14.fst, Arg.imm 4, ()) } fun p_17 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_17.fst, ()) } fun p_18 =>
            Expr.load i32 (Arg.var p_18.fst) fun ld_4 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_14.fst, Arg.imm 2, ()) } fun p_19 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.mul i64,
                args := (Arg.var p_19.fst, Arg.imm 4, ()) } fun p_20 =>
            Expr.let_
              { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var arenaPtr, Arg.var p_20.fst, ()) } fun p_21 =>
            Expr.load i32 (Arg.var p_21.fst) fun ld_5 =>
            Expr.group
              (fun (_ : Tup Cont [[]]) =>
                Blocks.cons
                  (fun (_ : Tup Val []) =>
                    Expr.let_
                      { sig := [i64], code := OpCode.trunc 64 32,
                        args := (Arg.var p_14.fst, ()) } fun p_23 =>
                    Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
                      (Arg.var hp, Arg.var p_23.fst, ()) fun p =>
                    Expr.let_
                      { sig := [i32], code := OpCode.zext 32 64,
                        args := (Arg.var p.fst, ()) } fun p =>
                    Expr.jump Js_1.fst (Arg.var p.fst, ()))
                  Blocks.nil)
              fun (Js : Tup Cont [[]]) =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.or i32,
                args := (Arg.imm 524288, Arg.imm 4194304, ()) } fun p_22 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.and i32,
                args := (Arg.var ld_4, Arg.var p_22.fst, ()) } fun p_23 =>
            Expr.let_
              { sig := [i32, i32], code := OpCode.cmp .eq i32 Ty.bool rfl,
                args := (Arg.var p_23.fst, Arg.imm 0, ()) } fun p_24 =>
            Expr.jnz (Arg.var p_24.fst)
              (Expr.let_
                { sig := [i32, i32], code := OpCode.cmp .uge i32 Ty.bool rfl,
                  args := (Arg.var ld_5, Arg.imm 3, ()) } fun p_25 =>
              Expr.jnz (Arg.var p_25.fst)
                (Expr.group
                  (fun (_ : Tup Cont [[Ty.bool, i32]]) =>
                    Blocks.cons
                      (fun (p_26 : Tup Val [Ty.bool, i32]) =>
                        Expr.group
                          (fun (_ : Tup Cont [[i32]]) =>
                            Blocks.cons (fun (_ : Tup Val [i32]) => Expr.jump Js.fst ())
                              Blocks.nil)
                          fun (Js_3 : Tup Cont [[i32]]) =>
                        Expr.jnz (Arg.var p_26.fst)
                          (edMarkElimAst hp arenaPtr valuesPtr p_14.fst ld_5
                            (Expr.let_
                              { sig := [i64, i64], code := OpCode.mul i64,
                                args := (Arg.var p_14.fst, Arg.imm 4, ()) } fun p_27 =>
                            Expr.let_
                              { sig := [i64, i64], code := OpCode.add i64,
                                args := (Arg.var arenaPtr, Arg.var p_27.fst, ()) } fun p_28 =>
                            Expr.let_
                              { sig := [i32, i32], code := OpCode.or i32,
                                args := (Arg.var ld_4, Arg.imm 524288, ()) } fun p_29 =>
                            Expr.store (Arg.var p_29.fst) (Arg.var p_28.fst)
                              (Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var hp, Arg.imm 472, ()) } fun p_30 =>
                              Expr.load i64 (Arg.var p_30.fst) fun ld =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var ld, Arg.imm 3, ()) } fun p_31 =>
                              Expr.let_
                                { sig := [i32], code := OpCode.zext 32 64,
                                  args := (Arg.var ld_5, ()) } fun p_32 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var p_31.fst, Arg.var p_32.fst, ()) } fun p_33 =>
                              Expr.let_
                                { sig := [i64, i64], code := OpCode.add i64,
                                  args := (Arg.var hp, Arg.imm 472, ()) } fun p_34 =>
                              Expr.store (Arg.var p_33.fst) (Arg.var p_34.fst)
                                (Expr.group
                                  (fun (_ : Tup Cont [[]]) =>
                                    Blocks.cons
                                      (fun (_ : Tup Val []) =>
                                        Expr.jump Js_3.fst (Arg.var p_26.snd.fst, ()))
                                      Blocks.nil)
                                  fun (Js_4 : Tup Cont [[]]) =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.add i64,
                                    args := (Arg.var hp, Arg.imm 488, ()) } fun p_35 =>
                                Expr.load i64 (Arg.var p_35.fst) fun ld =>
                                Expr.let_
                                  { sig := [i64, i64], code := OpCode.cmp .ugt i64 Ty.bool rfl,
                                    args := (Arg.var ld, Arg.imm 0, ()) } fun p_36 =>
                                Expr.jnz (Arg.var p_36.fst)
                                  (Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var hp, Arg.imm 488, ()) } fun p_37 =>
                                  Expr.load i64 (Arg.var p_37.fst) fun ld =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.sub i64,
                                      args := (Arg.var ld, Arg.imm 1, ()) } fun p_38 =>
                                  Expr.let_
                                    { sig := [i64, i64], code := OpCode.add i64,
                                      args := (Arg.var hp, Arg.imm 488, ()) } fun p =>
                                  Expr.store (Arg.var p_38.fst) (Arg.var p.fst)
                                    (Expr.jump Js_4.fst ()))
                                  (Expr.jump Js_4.fst ())))))
                          (edPushLoopAst hp arenaPtr p_14.fst ld_5 Js_3.fst))
                      Blocks.nil)
                  fun (Js_2 : Tup Cont [[Ty.bool, i32]]) =>
                  edSatScanAst arenaPtr valuesPtr nlits p_14.fst ld_5 Js_2.fst)
                (Expr.jump Js.fst ()))
              (Expr.jump Js.fst ()))
            (Expr.jump Jconn ()))
        Blocks.nil)
    fun (Js_1 : Tup Cont [[i64]]) => Expr.jump Js_1.fst (Arg.imm 0, ())

private def EdMeTail (hp : BitVec 64) (hL : FullHdr) (ext3 : List (BitVec 64)) (vsL : ArrVals)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (hL.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆ ArrSet hL EdScanRest.tail vsL ⋆ F hp hL ⋆ R

private theorem ed_connect_loop_wp (Γ : Env)
    {HFr : FullHdr → FullHdr → Prop}
    {ExtRel : List (BitVec 64) → List (BitVec 64) → Prop}
    (hHFr : HdrFrameOps HFr)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.cur_level = h.cur_level →
      h'.trail_end = h.trail_end → h'.propagated = h.propagated → F hp h = F hp h')
    (hCollect : Γ.Has "kissat_sparse_collect" (sparseCollectCoreSpecWith HFr F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith enterDenseArrs F))
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (Q : Post [Ty.bool]) (X : XPost) (hp : BitVec 64) (Jconn : Cont [])
    (h h4 : FullHdr) (F0 : CNF Nat) (F_cur3 : List (List Nat))
    (ext ext3 : List (BitVec 64)) (vs vs4 : ArrVals) (R : Mem 64 → Prop) (m4 : Mem 64)
    (hm6g3 : M6Geom hp ext3) (hm6r3 : ExtRel ext ext3)
    (hready4 : EdDenseReady HFr F F0 F_cur3 hp h vs ext3 R h4 vs4 m4)
    (hJconn : ∀ (mF : Mem 64), (∃ hF' vsF, EdDenseReady HFr F F0 F_cur3 hp h vs ext3 R hF' vsF mF) →
      Jconn () mF)
    (hQ : ∀ (ok : Bool) (h' : FullHdr) (ext' : List (BitVec 64)) (vs' : ArrVals) (m' : Mem 64),
      M6Geom hp ext' → ExtRel ext ext' → HFr h h' → DenseHdrBounds h' →
      ArrLensOk h' enterDenseArrs vs' → ArenaVarsNodup h'.arena_len.toNat vs'.arena →
      LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned →
      FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena →
      h'.fuel.toNat ≤ h.fuel.toNat → h'.cur_level = 0#64 →
      (∃ F_cur', CoreWitnessInv F0 F_cur' h' vs') →
      (ok = true → h'.dense_mode ≠ 0#64) → (ok = false → h'.dense_mode = 0#64) →
      (ok = false → h'.oom = 0#64 → DenseWatchLargeOk h' vs') →
      vs'.glue_used[23]? = vs.glue_used[23]? →
      ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
        ∀ l < 2 * h'.max_vars.toNat, vs'.lit_mark[l]?.getD 0#8 = 0#8) →
      (Eq (h'.At hp) ⋆ array64 (hp - 2304#64) ext' ⋆ ArrSet h' enterDenseArrs vs' ⋆ F hp h' ⋆ R)
        m' → Q (ok, ()) m') :
    wp Γ Q X (edConnectLoopAst hp h4.values h4.arena (h4.cur_vars <<< 1#64) Jconn) m4 := by
  let DenseReady := EdDenseReady HFr F F0 F_cur3 hp h vs ext3 R
  let St := BitVec 64 × FullHdr × ArrVals
  let Inv : St → Mem 64 → Prop := fun (p, hL, vsL) ml =>
    DenseReady hL vsL ml ∧ hL.arena_len = h4.arena_len ∧
    hL.arena_cap = h4.arena_cap ∧ hL.cur_vars = h4.cur_vars ∧
    hL.max_vars = h4.max_vars ∧ hL.values = h4.values ∧
    hL.arena = h4.arena ∧
    (p.toNat = h4.arena_len.toNat ∨ p.toNat ∈ arenaClauseRefs vsL.arena h4.arena_len.toNat)
  unfold edConnectLoopAst
  refine wp_while_state1 (α := St) (fun (st : St) => st.1)
    (fun (st : St) => h4.arena_len.toNat - st.1.toNat) Inv ?_ ?_
  · intro _ hLoop
    sym =>
      fsteps_nogrp
      ftactic =>
        have hmem0 : (0 : BitVec 64).toNat = h4.arena_len.toNat ∨
            (0 : BitVec 64).toNat ∈ arenaClauseRefs vs4.arena h4.arena_len.toNat := by
          by_cases hz : h4.arena_len.toNat = 0
          · exact Or.inl (by simp [hz])
          · exact Or.inr (arenaClauseRefs_zero_mem hready4.2.2.2.2.1.arena (by omega))
        exact hLoop (0#64, h4, vs4) m4 ⟨hready4, rfl, rfl, rfl, rfl, rfl, rfl, hmem0⟩
  · rintro _ ⟨p, hL, vsL⟩ ml
      ⟨⟨hfrL, hbL, hm6cL, hlenL, hwL, hdwL, hndL, hllL, hfrokL, hflL, hl0L, hdmL, hguL, hlmL,
          hmL⟩,
        halL, hacL, hcvL, hmvL, hvpL, hapL, hpL⟩ hLoop
    have hmv_lt := hbL.max_vars_lt
    have hac_lt := hbL.arena_cap_lt
    have hcv_le := hbL.cur_vars_le
    have hal_le := hbL.arena_len_le
    unfold dimacsBound at hmv_lt hac_lt
    have har_len : vsL.arena.length = hL.arena_cap.toNat := hlenL .arena (by decide)
    have hvals_len : vsL.values.length = 2 * hL.max_vars.toNat := hlenL .values (by decide)
    have hnlits : (h4.cur_vars <<< 1#64).toNat = 2 * h4.cur_vars.toNat :=
      bv64_shl1_toNat (by rw [← hcvL]; omega)
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hp_lt : p.toNat < hL.arena_len.toNat := by assumption
          have hp_mem : p.toNat ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat := by
            rw [halL] at hp_lt ⊢
            exact hpL.resolve_left (by omega)
          have hpwf := hwL.arena.refs_wf p.toNat hp_mem
          have hidxp := ed_idx_add_mul4 p 0 (by omega)
          have hidxp0 : (p * 4#64).toNat / 4 = p.toNat := by
            simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero, Nat.add_zero] using hidxp
          have hidxp2 := ed_idx_add_mul4 p 2 (by omega)
          have hp_ar : p.toNat < vsL.arena.length := by omega
          have hp2_ar : p.toNat + 2 < vsL.arena.length := by omega
          have hmL_s : (Eq (hL.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
              array (t := i8) h4.values vsL.values ⋆ array (t := i32) h4.arena vsL.arena ⋆
              ArrSet hL EdScanRest vsL ⋆ F hp hL ⋆ R) ml := by
            rw [arrSet_carve_enterDense_scan, hvpL, hapL] at hmL
            simpa only [sep_assoc] using hmL
          clear hmL
          sym =>
            fsteps_nogrp
            ftactic =>
              let PostC := EdClausePost HFr F F0 F_cur3 hp h h4 vs ext3 R vsL.arena
              refine wp_join_group (ts := []) (fun _ => PostC) ?_ ?_
              · rintro _ ⟨⟩ mN ⟨hN, vsN, hreadyN, halN, hacN, hcvN, hmvN, hvpN, hapN, hrefN⟩
                rw [Blocks.get_here]
                sym =>
                  fsteps_nogrp
                  ftactic =>
                    refine wp_call_of_spec _ _ (hNext _ mN _ X ?_)
                    refine ed_arena_next_pre hreadyN halN hrefN (by rw [← halL]; exact hp_mem) ?_
                    intro np32 _ hlt hmem
                    sym =>
                      fsteps_nogrp
                      ftactic =>
                        exact hLoop (np32.setWidth 64, hN, vsN) mN hlt
                          ⟨hreadyN, halN, hacN, hcvN, hmvN, hvpN, hapN, hmem⟩
              · intro _ hAfterClause
                have hreadyL : DenseReady hL vsL ml :=
                  ⟨hfrL, hbL, hm6cL, hlenL, hwL, hdwL, hndL, hllL, hfrokL, hflL, hl0L, hdmL,
                    hguL, hlmL,
                    by rw [arrSet_carve_enterDense_scan, hvpL, hapL]
                       simpa only [sep_assoc] using hmL_s⟩
                have hskipC : PostC ml :=
                  ⟨hL, vsL, hreadyL, halL, hacL, hcvL, hmvL, hvpL, hapL, rfl⟩
                sym =>
                  fsteps_nogrp
                  · ftactic =>
                      have hbits : (vsL.arena[p.toNat]'hp_ar &&& 0x00480000#32) = 0#32 := by
                        have h0 : (vsL.arena[(p * 4#64).toNat / 4]'(by
                            rw [hidxp0]; exact hp_ar) &&& 0x00480000#32) = 0#32 := by assumption
                        simpa only [hidxp0] using h0
                      let sz := vsL.arena[((p + 2#64) * 4#64).toNat / 4]'(by
                        rw [hidxp2]; exact hp2_ar)
                      have hsz_eq : sz.toNat = arenaClauseSize vsL.arena p.toNat := by
                        dsimp only [sz]; unfold arenaClauseSize
                        rw [List.getElem?_eq_getElem hp2_ar, Option.getD_some]
                        simp only [hidxp2]
                      have hsz3 : 3 ≤ sz.toNat := by rw [hsz_eq]; exact hpwf.2.1
                      refine wp_join_group (ts := [.bool, i32]) (fun _ mS => mS = ml) ?_ ?_
                      · rintro _ ⟨sat, _, ⟨⟩⟩ mS rfl
                        rw [Blocks.get_here]
                        refine wp_join_group (ts := [i32]) (fun _ => PostC)
                          (fun _ _ mN hN => by rw [Blocks.get_here]; exact hAfterClause () mN hN)
                          fun Jp hAfterP => ?_
                        sym =>
                          fsteps_nogrp
                          · ftactic =>
                              have hflL_len : vsL.flags.length = hL.max_vars.toNat :=
                                hlenL .flags (by decide)
                              have hmL_fl : (Eq (hL.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                  array (t := i8) h4.values vsL.values ⋆
                                  array (t := i32) h4.arena vsL.arena ⋆
                                  array (t := i32) hL.flags vsL.flags ⋆
                                  ArrSet hL EdScanRest.tail vsL ⋆ F hp hL ⋆ R) mS := by
                                change (Eq (hL.At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                  array (t := i8) h4.values vsL.values ⋆
                                  array (t := i32) h4.arena vsL.arena ⋆
                                  (array (t := i32) hL.flags vsL.flags ⋆
                                    ArrSet hL EdScanRest.tail vsL) ⋆ F hp hL ⋆ R) mS at hmL_s
                                simpa only [sep_assoc] using hmL_s
                              let MInv : BitVec 32 × List (BitVec 32) → Mem 64 → Prop :=
                                fun st mM =>
                                st.1.toNat ≤ sz.toNat ∧ st.2.length = vsL.flags.length ∧
                                (array (t := i8) h4.values vsL.values ⋆
                                  array (t := i32) h4.arena vsL.arena ⋆
                                  array (t := i32) hL.flags st.2 ⋆
                                  EdMeTail hp hL ext3 vsL F R) mM
                              refine wp_while_state1 (t := i32)
                                (α := BitVec 32 × List (BitVec 32)) (fun st => st.1)
                                (fun st => sz.toNat - st.1.toNat) MInv ?_ ?_
                              · intro _ hMLoop
                                sym =>
                                  fsteps_nogrp
                                  ftactic =>
                                    exact hMLoop (0#32, vsL.flags) mS
                                      ⟨Nat.zero_le _, rfl,
                                        by unfold EdMeTail; exact by framecalc using hmL_fl⟩
                              · rintro _ ⟨mk, flM⟩ mM ⟨hmk_le, hflM_len, hmM⟩ hMLoop
                                clear hmL_fl hmL_s
                                rw [Blocks.get_here]; dsimp only
                                sym =>
                                  fsteps_nogrp
                                  · ftactic =>
                                      have hmk_lt : mk.toNat < sz.toNat := by assumption
                                      have hidx_mk := ed_idx_add3_zext_mul4 p mk (by omega)
                                      have hmk_ar : p.toNat + 3 + mk.toNat < vsL.arena.length := by
                                        omega
                                      have hmk1_lt : (mk + 1#32).toNat = mk.toNat + 1 := by
                                        rw [BitVec.toNat_add,
                                          show (1#32 : BitVec 32).toNat = 1 from rfl,
                                          Nat.mod_eq_of_lt (by omega)]
                                      refine wp_join_group (ts := []) (fun _ mJ =>
                                        ∃ flJ, flJ.length = vsL.flags.length ∧
                                          (array (t := i8) h4.values vsL.values ⋆
                                            array (t := i32) h4.arena vsL.arena ⋆
                                            array (t := i32) hL.flags flJ ⋆
                                            EdMeTail hp hL ext3 vsL F R) mJ) ?_ ?_
                                      · rintro _ ⟨⟩ mJ ⟨flJ, hflJ_len, hmJ⟩
                                        clear hmM
                                        rw [Blocks.get_here]
                                        sym =>
                                          fsteps_nogrp
                                          ftactic =>
                                            exact hMLoop (mk + 1#32, flJ) mJ
                                              (by change sz.toNat - (mk + 1#32).toNat <
                                                    sz.toNat - mk.toNat
                                                  rw [hmk1_lt]; omega)
                                              ⟨by rw [hmk1_lt]; omega, hflJ_len, hmJ⟩
                                      · intro _ hMJ
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine ⟨_, ?_, by framecalc⟩
                                              exact Eq.trans (by assumption) hflM_len
                                          · ftactic => exact ⟨flM, hflM_len, hmM⟩
                                          · ftactic => exact ⟨flM, hflM_len, hmM⟩
                                  · ftactic =>
                                      clear hmM
                                      unfold EdMeTail at *
                                      sym =>
                                        fsteps_nogrp
                                        ftactic => {
                                      refine wp_join_group (ts := []) (fun _ mG => ∃ ni',
                                        (Eq (((hL.set_arena_garbage
                                          (hL.arena_garbage + 3#64 + sz.setWidth 64)).set_num_irred
                                          ni').At hp) ⋆ array64 (hp - 2304#64) ext3 ⋆
                                          array (t := i8) hL.values vsL.values ⋆
                                          array (t := i32) hL.arena
                                            (vsL.arena.set p.toNat (vsL.arena[p.toNat]'hp_ar |||
                                              0x00080000#32)) ⋆ array (t := i32) hL.flags flM ⋆
                                          ArrSet hL EdScanRest.tail vsL ⋆ F hp hL ⋆ R) mG) ?_ ?_
                                      · rintro _ ⟨⟩ mG ⟨ni', hmG⟩
                                        rw [Blocks.get_here]
                                        obtain ⟨hfr', hb', hm6c', hlen', hw', hdw', hnd', hll',
                                          hfrok', hrefs', hm'⟩ :=
                                          ed_mark_garb_upd hHFr hF hfrL hbL hm6cL hlenL hwL hdwL
                                            hndL hllL hfrokL hl0L hp_mem hp_ar hflM_len hmG
                                        exact hAfterP _ mG ⟨_, _, ⟨hfr', hb', hm6c', hlen', hw',
                                          hdw', hnd', hll', hfrok', hflL, hl0L, hdmL, hguL, hlmL,
                                          hm'⟩,
                                          halL, hacL, hcvL, hmvL, hvpL, hapL,
                                          by rw [← halL]; exact hrefs'⟩
                                      · intro _ hNi
                                        have har_eq :
                                            vsL.arena.set p.toNat
                                              (vsL.arena[p.toNat]'hp_ar ||| 0x00080000#32) =
                                            vsL.arena.set ((p * 4#64).toNat / 4)
                                              (vsL.arena[(p * 4#64).toNat / 4]'(by
                                                rw [hidxp0]; exact hp_ar) ||| 0x00080000#32) := by
                                          simp only [hidxp0]
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                              refine ⟨hL.num_irred - 1#64, ?_⟩
                                              rw [hvpL, hapL, har_eq]; framecalc
                                          · ftactic =>
                                              refine ⟨hL.num_irred, ?_⟩
                                              have heq :
                                                  (hL.set_arena_garbage (hL.arena_garbage + 3#64 +
                                                    sz.setWidth 64)).set_num_irred hL.num_irred =
                                                  hL.set_arena_garbage (hL.arena_garbage + 3#64 +
                                                    sz.setWidth 64) := by cases hL; rfl
                                              rw [heq, hvpL, hapL, har_eq]; framecalc }
                          · ftactic =>
                              exact ed_push_loop_wp Γ hHFr F hF hCollect hPush Q X hp p sz Jp
                                h h4 hL F0 F_cur3 ext ext3 vs vsL R mS hm6g3 hm6r3 hreadyL
                                halL hacL hcvL hmvL hvpL hapL hp_mem hsz3 (by omega) hAfterP hQ
                      · intro Js hSatDone
                        exact ed_sat_scan_wp Γ Q X h4.arena h4.values (h4.cur_vars <<< 1#64) p sz
                          Js h4.cur_vars.toNat vsL.arena vsL.values _ ml hnlits
                          (by rw [← hcvL]; omega) (by omega) (by omega) (by framecalc) hSatDone
      · ftactic =>
          exact ⟨hL, vsL, hfrL, hbL, hm6cL, hlenL, hwL, hdwL, hndL, hllL, hfrokL, hflL, hl0L,
            hdmL, hguL, hlmL, hmL⟩
where
  ed_idx_add_mul4 (p : BitVec 64) (k : Nat) (hp : p.toNat + k < 2 ^ 61) :
      ((p + BitVec.ofNat 64 k) * 4#64).toNat / 4 = p.toNat + k := by
    rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_ofNat,
      show (4#64 : BitVec 64).toNat = 4 from rfl,
      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

/-- Framed WP soundness proof for `kissat_enter_dense_mode_opts`. -/
private theorem kissat_enter_dense_mode_opts_wp_framed (Γ : Env)
    (HFr : FullHdr → FullHdr → Prop) (hHFr : HdrFrameOps HFr)
    (ExtRel : List (BitVec 64) → List (BitVec 64) → Prop)
    (hExtRefl : ∀ e, ExtRel e e)
    (_hExtTrans : ∀ {e1 e2 e3}, ExtRel e1 e2 → ExtRel e2 e3 → ExtRel e1 e3)
    (F : BitVec 64 → FullHdr → Mem 64 → Prop)
    (hF : ∀ hp h h', DenseHdrFrame h h' → h'.cur_level = h.cur_level →
      h'.trail_end = h.trail_end → h'.propagated = h.propagated → F hp h = F hp h')
    (hBt : Γ.Has "kissat_backtrack" (backtrackSpecWith F))
    (hFlush : Γ.Has "kissat_flush_trail" (flushTrailSpecWith HFr ExtRel F))
    (hCollect : Γ.Has "kissat_sparse_collect" (sparseCollectCoreSpecWith HFr F))
    (hFlushBin : Γ.Has "kissat_flush_binary_watches" (flushBinaryWatchesSpecWith F))
    (hFlushDedup : Γ.Has "kissat_flush_large_watches_dedup" (flushDedupSpecWith F))
    (hPush : Γ.Has "kissat_push_watch" (pushWatchSpecWith enterDenseArrs F))
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, enterDenseOptsSpecWith HFr ExtRel F a m Q X →
      Func.wp Γ kissat_enter_dense_mode_opts_body a m Q X := by
  rintro ⟨hp, connect_large, flush_bins, ⟨⟩⟩ m Q X
    ⟨h, F0, ext, vs, R, hm6g0, hb0, hm6c0, hlen0, ⟨F_cur0, hw0⟩, hwat0, hnd0, hll0, hfrok0,
      hoom0, hm0, hQ⟩
  let PreOk (hS : FullHdr) (extS : List (BitVec 64)) (vsS : ArrVals) (mS : Mem 64) : Prop :=
    M6Geom hp extS ∧ ExtRel ext extS ∧ HFr h hS ∧ DenseHdrBounds hS ∧
    DenseM6CapBounds hS ∧ ArrLensOk hS enterDenseArrs vsS ∧
    (∃ F_curS, CoreWitnessInv F0 F_curS hS vsS) ∧ (hS.oom = 0#64 → DenseWatchLargeOk hS vsS) ∧
    ArenaVarsNodup hS.arena_len.toNat vsS.arena ∧
    LastLearnedWf hS.arena_len.toNat vsS.arena vsS.last_learned ∧
    FirstReducibleOk hS.arena_len.toNat hS.first_reducible vsS.arena ∧
    hS.fuel.toNat ≤ h.fuel.toNat ∧ hS.cur_level = 0#64 ∧
    vsS.glue_used[23]? = vs.glue_used[23]? ∧
    ((∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
      ∀ l < 2 * hS.max_vars.toNat, vsS.lit_mark[l]?.getD 0#8 = 0#8) ∧
    (Eq (hS.At hp) ⋆ array64 (hp - 2304#64) extS ⋆ ArrSet hS enterDenseArrs vsS ⋆ F hp hS ⋆ R) mS
  unfold Func.wp kissat_enter_dense_mode_opts_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_join_group (ts := []) (fun _ m1 =>
        ∃ h1 vs1, PreOk h1 ext vs1 m1 ∧ (h1.dense_mode ≠ 0#64 → h1.oom = 0#64)) ?_ ?_
      · rintro _ ⟨⟩ m1 ⟨h1, vs1, ⟨hm6g1, hm6r1, hfr1, hb1, hm6c1, hlen1, hw1, hwat1, hnd1, hll1,
          hfrok1, hfl1, hl01, hgu1, hlm1, hm1⟩, hoom1⟩
        rw [Blocks.get_here]
        sym =>
          fsteps_nogrp
          · ftactic =>
              have hoom_ne : h1.oom ≠ 0#64 := by assumption
              have hdm_z : h1.dense_mode = 0#64 := by
                by_cases hdm : h1.dense_mode = 0#64
                · exact hdm
                · exact absurd (hoom1 hdm) hoom_ne
              exact hQ false h1 ext vs1 m1 hm6g1 hm6r1 hfr1 hb1 hlen1 hnd1 hll1 hfrok1 hfl1 hl01
                hw1 (fun hf => by cases hf) (fun _ => hdm_z)
                (fun _ hoom1' => absurd hoom1' hoom_ne) hgu1 hlm1 hm1
          · ftactic =>
              exact hQ true h1 ext vs1 m1 hm6g1 hm6r1 hfr1 hb1 hlen1 hnd1 hll1 hfrok1 hfl1 hl01
                hw1 (fun _ => by assumption) (fun hf => by cases hf) (fun hf => by cases hf)
                hgu1 hlm1 hm1
          · ftactic =>
              have hdm1 : h1.dense_mode = 0#64 := by assumption
              refine wp_call_of_spec _ _ (hFlush _ m1 _ X ?_)
              dsimp only [flushTrailSpecWith, vals, Arg.val]
              refine ⟨h1, F0, ext, vs1, R, hm6g1, hb1, hm6c1, hlen1, hw1, hwat1 (by assumption),
                hnd1, hll1, hfrok1, hl01, hdm1, hm1, ?_⟩
              intro fr1 h2 ext2 vs2 m2 hm6g2 hm6r2 hfr2 hb2 hlen2 hw2 hwat2 hnd2 hll2 hfrok2
                hl02 hdm2 hfl2 hgu2 hlm2 hm2
              have hfr02 := hHFr.trans hfr1 hfr2
              have hm6c2 := ed_m6cap_of_cfg hm6c1 (hHFr.cfg hfr2)
              have hfl02 : h2.fuel.toNat ≤ h.fuel.toNat := Nat.le_trans hfl2 hfl1
              have hgu02 : vs2.glue_used[23]? = vs.glue_used[23]? := hgu2.trans hgu1
              have hmv02 : h2.max_vars = h1.max_vars := congrArg FullHdrCfg.max_vars (hHFr.cfg hfr2)
              have hlm02 : (∀ l < 2 * h.max_vars.toNat, vs.lit_mark[l]?.getD 0#8 = 0#8) →
                  ∀ l < 2 * h2.max_vars.toNat, vs2.lit_mark[l]?.getD 0#8 = 0#8 :=
                fun hl0 l hl => by rw [hlm2]; exact hlm1 hl0 l (hmv02 ▸ hl)
              sym =>
                fsteps_nogrp
                · ftactic =>
                    exact hQ false h2 ext2 vs2 m2 hm6g2 hm6r2 hfr02 hb2 hlen2 hnd2 hll2 hfrok2
                      hfl02 hl02 hw2 (fun hf => by cases hf) (fun _ => hdm2) (fun _ _ => hwat2)
                      hgu02 hlm02 hm2
                · ftactic =>
                    obtain ⟨F_cur2, hw2'⟩ := hw2
                    let DenseReady := EdDenseReady HFr F F0 F_cur2 hp h vs ext2 R
                    refine wp_join_group (ts := []) (fun _ m3 =>
                      ∃ h3 vs3, DenseReady h3 vs3 m3) ?_ ?_
                    · rintro _ ⟨⟩ m3 ⟨h3, vs3, hready3⟩
                      rw [Blocks.get_here]
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          refine wp_join_group (ts := [])
                            (fun _ mF => ∃ hF' vsF, DenseReady hF' vsF mF) ?_ ?_
                          · rintro _ ⟨⟩ mF ⟨hF', vsF, hfrF, hbF, _, hlenF, hwF, hdwF, hndF,
                              hllF, hfrokF, hflF, hl0F, _, hguF, hlmF, hmF⟩
                            rw [Blocks.get_here]
                            sym =>
                              fsteps_nogrp
                              ftactic =>
                                let hD := hF'.set_dense_mode 1#64
                                have hmwD : ModeWatchesInv F_cur2 hD.cur_vars.toNat
                                    hD.arena_len.toNat hD.wlen.toNat hD.dense_mode
                                    vsF.arena vsF.watch_vec vsF.watch_stk := by
                                  unfold ModeWatchesInv; simp only [hD, FullHdr.set_dense_mode]
                                  exact hdwF
                                refine hQ true hD ext2 vsF _ hm6g2 hm6r2
                                  (hHFr.trans hfrF (hHFr.of_dense
                                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩)) { hbF with }
                                  (fun a ha => by
                                    rw [expectedArrLen_congr_hdr (h := hF') (h' := hD) rfl]
                                    exact hlenF a ha)
                                  hndF hllF hfrokF hflF hl0F ⟨F_cur2, { hwF with watches := hmwD }⟩
                                  (fun _ => by change (1#64 : BitVec 64) ≠ 0#64; decide)
                                  (fun hf => by cases hf) (fun hf => by cases hf) hguF hlmF ?_
                                rw [← ArrSet.congr_hdr (h := hF') (h' := hD) rfl,
                                  ← hF hp hF' hD
                                    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl rfl]
                                framecalc
                          · intro Jconn hConnDone
                            sym =>
                              fsteps_nogrp
                              · ftactic =>
                                  have hm3 := hready3.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      exact ed_connect_loop_wp Γ hHFr F hF hCollect hPush hNext
                                        Q X hp Jconn h h3 F0 F_cur2 ext ext2 vs vs3 R m3 hm6g2
                                        hm6r2 hready3 (fun mF hF' => hConnDone () mF hF') hQ
                              · ftactic => exact ⟨h3, vs3, hready3⟩
                    · intro Jfl hAfterFl
                      sym =>
                        fsteps_nogrp
                        · ftactic =>
                            refine wp_call_of_spec _ _ (hFlushBin _ m2 _ X ?_)
                            dsimp only [flushBinaryWatchesSpecWith, vals, Arg.val]
                            refine ⟨h2, F0, F_cur2, vs2, array64 (hp - 2304#64) ext2 ⋆ R,
                              hb2, hlen2, hw2', hwat2, hl02, hdm2, by framecalc, ?_⟩
                            intro h3 vs3 m3 hfr3 hb3 hlen3 hw3 hdw3 hl03 hdm3 hfl3 hal3 hfred3
                              har3 hll3' hgu3 hlm3 hm3
                            have hfr03 := hHFr.trans hfr02 (hHFr.of_dense hfr3)
                            have hm6c3 := ed_m6cap_of_cfg hm6c2 hfr3.cfg
                            have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
                              rw [hal3, har3]; exact hnd2
                            have hll3 : LastLearnedWf h3.arena_len.toNat vs3.arena
                                vs3.last_learned := by rw [hal3, har3, hll3']; exact hll2
                            have hfrok3 : FirstReducibleOk h3.arena_len.toNat h3.first_reducible
                                vs3.arena := by rw [hal3, hfred3, har3]; exact hfrok2
                            have hfl03 : h3.fuel.toNat ≤ h.fuel.toNat := by rw [hfl3]; exact hfl02
                            have hmv03 : h3.max_vars = h2.max_vars :=
                              congrArg FullHdrCfg.max_vars hfr3.cfg
                            exact hAfterFl () m3 ⟨h3, vs3, hfr03, hb3, hm6c3, hlen3, hw3, hdw3,
                              hnd3, hll3, hfrok3, hfl03, hl03, hdm3, hgu3.trans hgu02,
                              (fun hl0 l hl => by rw [hlm3]; exact hlm02 hl0 l (hmv03 ▸ hl)),
                              by framecalc⟩
                        · ftactic =>
                            refine wp_call_of_spec _ _ (hFlushDedup _ m2 _ X ?_)
                            dsimp only [flushDedupSpecWith, vals, Arg.val]
                            refine ⟨h2, F0, F_cur2, vs2, array64 (hp - 2304#64) ext2 ⋆ R,
                              hb2, hlen2, hw2', hl02, hdm2, by framecalc, ?_⟩
                            intro h3 vs3 m3 hfr3 hb3 hlen3 hw3 hdw3 hl03 hdm3 hfl3 hal3 hfred3
                              har3 hll3' hgu3 hlm3 hm3
                            have hfr03 := hHFr.trans hfr02 (hHFr.of_dense hfr3)
                            have hm6c3 := ed_m6cap_of_cfg hm6c2 hfr3.cfg
                            have hnd3 : ArenaVarsNodup h3.arena_len.toNat vs3.arena := by
                              rw [hal3, har3]; exact hnd2
                            have hll3 : LastLearnedWf h3.arena_len.toNat vs3.arena
                                vs3.last_learned := by rw [hal3, har3, hll3']; exact hll2
                            have hfrok3 : FirstReducibleOk h3.arena_len.toNat h3.first_reducible
                                vs3.arena := by rw [hal3, hfred3, har3]; exact hfrok2
                            have hfl03 : h3.fuel.toNat ≤ h.fuel.toNat := by rw [hfl3]; exact hfl02
                            exact hAfterFl () m3 ⟨h3, vs3, hfr03, hb3, hm6c3, hlen3, hw3, hdw3,
                              hnd3, hll3, hfrok3, hfl03, hl03, hdm3, hgu3.trans hgu02,
                              (fun hl0 => hlm3 (hlm02 hl0)), by framecalc⟩
      · intro _ hAfterBt
        sym =>
          fsteps_nogrp
          · ftactic =>
              refine wp_call_of_spec _ _ (hBt _ m _ X ?_)
              dsimp only [backtrackSpecWith, vals, Arg.val]
              refine ⟨h, F0, F_cur0, vs, array64 (hp - 2304#64) ext ⋆ R, hb0, hlen0, hw0,
                hwat0, rfl, by assumption, by framecalc, ?_⟩
              intro h1 vs1 m1 hfr1 hb1 hlen1 hw1 hwat1 hl01 hdm1 hoom1 hfl1 hal1 hfred1 har1 hll1
                hgu1 hlm1 hm1
              have hmv01 : h1.max_vars = h.max_vars := congrArg FullHdrCfg.max_vars hfr1.cfg
              exact hAfterBt () m1 ⟨h1, vs1, ⟨hm6g0, hExtRefl ext, hHFr.of_dense hfr1, hb1,
                ed_m6cap_of_cfg hm6c0 hfr1.cfg, hlen1, ⟨F_cur0, hw1⟩, hwat1,
                by rw [hal1, har1]; exact hnd0, by rw [hal1, har1, hll1]; exact hll0,
                by rw [hal1, hfred1, har1]; exact hfrok0,
                by rw [hfl1]; exact Nat.le_refl _, hl01, hgu1,
                (fun hl0 l hl => by rw [hlm1]; exact hl0 l (hmv01 ▸ hl)),
                by framecalc⟩,
                by rw [hdm1, hoom1]; exact hoom0⟩
          · ftactic =>
              exact ⟨h, vs, ⟨hm6g0, hExtRefl ext, hHFr.refl h, hb0, hm6c0, hlen0,
                ⟨F_cur0, hw0⟩, hwat0, hnd0, hll0, hfrok0, Nat.le_refl _, by assumption, rfl, id,
                hm0⟩,
                hoom0⟩

/-- Unframed small-footprint WP soundness proof for `kissat_enter_dense_mode_opts`. -/
public theorem kissat_enter_dense_mode_opts_wp (Γ : Env)
    (hBt : Γ.Has "kissat_backtrack" backtrackSpec)
    (hFlush : Γ.Has "kissat_flush_trail" flushTrailSpec)
    (hCollect : Γ.Has "kissat_sparse_collect" sparseCollectSpec)
    (hFlushBin : Γ.Has "kissat_flush_binary_watches" flushBinaryWatchesSpec)
    (hFlushDedup : Γ.Has "kissat_flush_large_watches_dedup" flushLargeWatchesDedupSpec)
    (hPush : Γ.Has "kissat_push_watch" pushWatchSpec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec) :
    ∀ a m Q X, enterDenseModeOptsSpec a m Q X →
      Func.wp Γ kissat_enter_dense_mode_opts_body a m Q X :=
  fun a m Q X hs =>
    kissat_enter_dense_mode_opts_wp_framed Γ DenseHdrFrame denseHdrFrame_ops
      M6ExtW2aRel m6ExtW2aRel_refl
      (fun h1 h2 => m6ExtW2aRel_trans h1 h2) denseEmpFrame
      (fun hp h h' hf _ _ _ => denseEmpFrame_cfgEq hp h h' hf.cfg)
      hBt hFlush
      (fun a' m' Q' X' hs' =>
        hCollect a' m' Q' X' (sparseCollectCoreSpecWith_of_spec a' m' Q' X' hs'))
      hFlushBin
      (fun a' m' Q' X' hs' =>
        hFlushDedup a' m' Q' X' (ed_flushDedupSpecWith_of_spec a' m' Q' X' hs'))
      (fun a' m' Q' X' hs' =>
        hPush a' m' Q' X'
          (pushWatchSpecWith_of_spec enterDenseArrs_nodup (by decide) a' m' Q' X' hs'))
      hNext a m Q X (enterDenseOptsSpec_le_framed a m Q X hs)

end LeanQbe.T.Examples.Kissat.Proofs.Dense
