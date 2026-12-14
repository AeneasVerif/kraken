/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Collect.Base
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_sparse_collect_impl
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_flush_binary_watches_range
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_move_redundant_clauses_to_end
public import LeanQbe.T.Examples.Kissat.Spec.Collect.kissat_rewatch_clauses_range
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SweepClauseHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectFlushHelpers
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectPhases
public import LeanQbe.T.Examples.Kissat.Proofs.Collect.SparseCollectSweepStep
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Keep-Step, Post-Sweep Exit, & Callee-Bridge Helpers (`Proofs.Collect.SparseCollectHelpers`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Collect

open Classical Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch LeanQbe.T.Examples.Kissat.Spec.Collect
open LeanQbe.T.Examples.Kissat.Proofs.Dense LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Lib

public theorem sweepHdrRel_of_flush {h0 hL : FullHdr} {vs0 vsL : ArrVals}
    {wlen' wu' nb' : BitVec 64} (hL_eq : hL = collectFlushHdr h0 wlen' wu' nb')
    (hvs : ∀ a, a ∉ ([.watch_vec, .watch_stk, .wsort] : List ArrayFieldTag) → vsL a = vs0 a) :
    SweepHdrRel h0 hL vs0 vsL := by
  subst hL_eq
  have hval_eq : vsL.values = vs0.values := hvs .values (by decide)
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩,
    Nat.le_refl _, fun _ => hvs .frame_trail (by decide), hvs .last_learned (by decide),
    fun a ha => hvs a (fun hm => by
      simp at hm; rcases hm with rfl | rfl | rfl <;> exact ha (by decide)),
    fun _ => Nat.le_refl _, fun _ _ _ _ => by rw [hval_eq], rfl⟩

public theorem sweep_end_witness {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {start dst : Nat}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hrel : SweepHdrRel h0 hL vs0 vsL) (hpre_cl : hPre.cur_level = h0.cur_level)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (_hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_ft : vsPre.frame_trail = vs0.frame_trail) (hpre_inc : hPre.inconsistent = h0.inconsistent)
    (hdk : 0 < start → hL.dense_mode = 0#64)
    (hcmp : CompactRangeOk F_cur h0.cur_vars.toNat start dst vsL.arena)
    (hcmp_st : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlay : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hlt : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hst_dst : start ≤ dst) (hst_al : start ≤ h0.arena_len.toNat) (hdst_lt : dst < 2 ^ 64)
    (hroot : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL)
    (hpos : 0 < hL.cur_level.toNat → hL.cur_level = h0.cur_level ∧
      vsL.values = vsPre.values ∧ vsL.level = vsPre.level ∧ vsL.trail = vsPre.trail ∧
      vsL.trail_pos = vsPre.trail_pos ∧ hL.trail_end = hPre.trail_end ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat hPre.arena_len.toNat dst
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values) :
    CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst)) vsL := by
  by_cases hcl0 : hL.cur_level = 0#64
  · exact hroot hcl0
  · have hp : 0 < hL.cur_level.toNat :=
      Nat.pos_of_ne_zero fun hz => hcl0 (BitVec.eq_of_toNat_eq hz)
    obtain ⟨hclL, hv, hl, ht, htp, hte, hrm⟩ := hpos hp
    have ha' : ArenaClausesInv F_cur hL.cur_vars.toNat dst vsL.arena :=
      hrel.cf.cur_vars.symm ▸ hcmp.arena
    have hkeep : ∀ r ∈ arenaClauseRefs vsL.arena hL.arena_len.toNat, r < start →
        r ∈ arenaClauseRefs vsL.arena dst := fun r hr hrlt =>
      (arenaClauseRefs_mono_prefix hst_dst hcmp_st.arena r
        (compactRange_refs_lt hcmp_st (by rw [hrel.cf.arena_len]; exact hst_al) r hr hrlt)).1
    exact SweepReasonMapInv.toCoreWitnessInvLt hwPre ha' hcmp.srch_ok hdk hlay hlt hkeep
      hv hl ht htp hte (hclL.trans hpre_cl.symm) (hrel.cf.cur_vars.trans hpre_cv.symm)
      ((hrel.ft_pos hp).trans hpre_ft.symm) (hrel.cf.inconsistent.trans hpre_inc.symm)
      (hpre_cv.symm ▸ hrm) hdst_lt

public theorem flush_post_ok {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {st : Nat} {arPre : List (BitVec 32)}
    {fl' wvec' wstk' wsort' : List (BitVec 32)} {wlen' wu' nb' : BitVec 64} {m' : Mem 64}
    (hb : DenseHdrBounds h) (_hlen : ArrLensOk h sparseCollectArrs vs) (hdm0 : h.dense_mode = 0#64)
    (hst_le : st ≤ h.arena_len.toNat)
    (hst_mem : st < h.arena_len.toNat → st ∈ arenaClauseRefs arPre h.arena_len.toNat)
    (hcmpP : CompactRangeOk F_cur h.cur_vars.toNat st st arPre)
    (hrmP : SweepReasonMapInv F_cur h.cur_vars.toNat h.trail_end.toNat st st
      vs.trail vs.reason arPre vs.reason arPre vs.level vs.values)
    (hwP : CoreWitnessInv F0 F_cur h (vs.set .arena arPre))
    (hbF : WatchHdrBounds (collectFlushHdr h wlen' wu' nb'))
    (hlenF : ArrLensOk (collectFlushHdr h wlen' wu' nb') sparseCollectArrs
      (((((vs.set .arena arPre).set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set
        .wsort wsort'))
    (hlayF : WatchStackLayout h.cur_vars.toNat wlen'.toNat wvec' wstk')
    (hltF : ∀ l < 2 * h.cur_vars.toNat,
      WatchSliceLtOk (BitVec.ofNat 64 st).toNat F_cur h.cur_vars.toNat h.arena_len.toNat
        arPre wstk' l (watchOff wvec' l) (watchSize wvec' l))
    (hwokF : 0 < st →
      ∀ l < 2 * h.cur_vars.toNat,
        Arena.arenaWatchLargePairsOk (arenaClauseRefs arPre h.arena_len.toNat) arPre
          h.oom h.cur_vars.toNat l
          (Arena.arenaWatchLargePairs wstk' (watchOff wvec' l) (watchSize wvec' l)))
    (hmF : (Eq ((collectFlushHdr h wlen' wu' nb').At hp) ⋆
      ArrSet (collectFlushHdr h wlen' wu' nb') sparseCollectArrs
        (((((vs.set .arena arPre).set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set
          .wsort wsort') ⋆
      R) m') :
    SweepLoopInv hp F0 F_cur h h vs (vs.set .arena arPre) R st
      (BitVec.ofNat 64 st) (BitVec.ofNat 64 st) 0xFFFFFFFF#64 false false false m' := by
  let hF := collectFlushHdr h wlen' wu' nb'
  let vsPre := vs.set .arena arPre
  let vsF := (((vsPre.set .flags fl').set .watch_vec wvec').set .watch_stk wstk').set .wsort wsort'
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hst_lt_264 : st < 2 ^ 64 := by have := hb.arena_cap_lt; have := hb.arena_len_le; omega
  have hst_tn : (BitVec.ofNat 64 st).toNat = st := Nat.mod_eq_of_lt hst_lt_264
  have hrel0 : SweepHdrRel h hF vs vsF :=
    { cf := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      cl_le := Nat.le_refl _, ft_pos := fun _ => rfl, ll := rfl
      unw := fun a ha => by
        dsimp only [vsF, vsPre]; cases a <;> first | rfl | exact absurd (by decide) ha
      te_le := fun _ => Nat.le_refl _, vals_mono0 := fun _ _ _ _ => rfl, oom_eq := rfl }
  have hvsF_ar : vsF.arena = arPre := rfl; have hvsF_wv : vsF.watch_vec = wvec' := rfl
  have hvsF_ws : vsF.watch_stk = wstk' := rfl; have hvsF_rsn : vsF.reason = vs.reason := rfl
  have hF_cv : hF.cur_vars = h.cur_vars := rfl; have hF_al : hF.arena_len = h.arena_len := rfl
  have hF_wl : hF.wlen = wlen' := rfl
  have hltF' : ∀ l < 2 * hF.cur_vars.toNat,
      WatchSliceLtOk st F_cur hF.cur_vars.toNat hF.arena_len.toNat vsF.arena vsF.watch_stk l
        (watchOff vsF.watch_vec l) (watchSize vsF.watch_vec l) := fun l hl => by
    rw [hF_cv, hF_al, hvsF_ar, hvsF_wv, hvsF_ws, ← hst_tn]; exact hltF l (by rwa [← hF_cv])
  have hlayF' : WatchStackLayout hF.cur_vars.toNat hF.wlen.toNat vsF.watch_vec vsF.watch_stk := by
    rwa [hF_cv, hF_wl, hvsF_wv, hvsF_ws]
  have hdmF : hF.dense_mode = 0#64 := by cases h; exact hdm0
  have hwokF' : ∀ l < 2 * h.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsF.arena st) vsF.arena h.oom
        h.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsF.watch_stk (watchOff vsF.watch_vec l)
          (watchSize vsF.watch_vec l)) := by
    by_cases hst0 : st = 0
    · subst hst0
      exact sc_watchLargePairsOk_nil_of_lt0 (fun l hl => by
        rw [← hF_cv]; exact hltF' l (by rwa [hF_cv]))
    · have hst_pos : 0 < st := Nat.pos_of_ne_zero hst0
      rw [hvsF_ar, hvsF_wv, hvsF_ws]
      exact sc_watchLargePairsOk_mono (hwokF hst_pos) fun l hl pr hpr =>
        ⟨compactRange_refs_lt hcmpP hst_le pr.2.toNat ((hwokF hst_pos l hl).2 pr hpr).2.1
          (hst_tn ▸ sc_wlp_lt_of_watchSliceLtOk (hltF l hl) pr hpr),
          fun ho => ⟨rfl, ho, fun _ => ⟨rfl, rfl⟩⟩⟩
  refine ⟨by rw [hst_tn]; exact Nat.le_refl _, by rw [hst_tn]; exact Nat.le_refl _,
    by rw [hst_tn]; exact hst_le,
    fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ?_,
    hF, vsF, 0, denseHdrBounds_with_wlen hb hbF, hlenF, hrel0,
    by rw [hst_tn, hvsF_ar]; exact hcmpP, by rw [hvsF_ar]; exact hcmpP,
    hlayF', hltF', hwokF', fun hlt => absurd hlt (by rw [hst_tn]; exact Nat.lt_irrefl _),
    fun _ _ _ => rfl, .none 0xFFFFFFFF#64 rfl, fun h => absurd h (by decide),
    fun hcl0 => ?_, fun h => absurd h (by decide), fun _ => ?_, hmF⟩
  · rw [hst_tn]
    exact if heq : st = h.arena_len.toNat then Or.inl heq else Or.inr (hst_mem (by omega))
  · refine ⟨?_, fun h => absurd h (by decide)⟩
    have hwat : ModeWatchesInv F_cur hF.cur_vars.toNat st hF.wlen.toNat hF.dense_mode
        vsF.arena vsF.watch_vec vsF.watch_stk :=
      modeWatchesInv_of_watchSliceLtOk (keep := st) (fun _ => hdmF) hltF' hlayF'
        (fun r hr hrlt =>
          (arenaClauseRefs_mono_prefix (Nat.le_refl st) hcmpP.arena r
            (compactRange_refs_lt hcmpP (by rw [hF_al]; exact hst_le) r hr hrlt)).1)
    rw [hst_tn]
    exact coreWitnessInv_zero_upd hwP hcl0 rfl rfl rfl rfl hst_lt_264 rfl rfl rfl rfl rfl
      (fun _ _ h => h) hcmpP.arena hcmpP.srch_ok (by rwa [hvsF_ar])
  · rw [hst_tn]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by rw [hvsF_ar, hvsF_rsn]; exact hrmP⟩

public theorem moveRedRsnUnique_of_core {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hM : FullHdr} {vsM : ArrVals} {dst : BitVec 64} {fr dstN : Nat}
    (hw : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM) (hdst_lt : dstN < 0x80000000) :
    MoveRedRsnUnique vsM.arena vsM.values vsM.reason hM.cur_vars.toNat fr dstN := by
  intro r _ hr v1 v2 hv1 hv2 ha1 ha2 hr1 hr2
  have htr_of : ∀ {v : Nat}, v < hM.cur_vars.toNat →
      (vsM.values[2 * v]?.getD 0#8 = 1#8 ∨ vsM.values[2 * v + 1]?.getD 0#8 = 1#8) →
      (vsM.reason[v]?.getD 0xFFFFFFFF#32).toNat = r →
      ∃ i < hM.trail_end.toNat, (vsM.trail[i]?.getD 0#32).toNat / 2 = v := by
    intro v hv ha hrv
    have htr_l : ∃ l, (l = 2 * v ∨ l = 2 * v + 1) ∧ vsM.values[l]?.getD 0#8 = 1#8 := by
      rcases ha with h0 | h1
      · exact ⟨2 * v, Or.inl rfl, h0⟩
      · exact ⟨2 * v + 1, Or.inr rfl, h1⟩
    rcases htr_l with ⟨l, hl, hv_t⟩
    have hl_lt : l < 2 * (hM.set_arena_len dst).cur_vars.toNat := by
      change l < 2 * hM.cur_vars.toNat; rcases hl with rfl | rfl <;> omega
    have hdiv : l / 2 = v := by rcases hl with rfl | rfl <;> omega
    have hlv_pos : 0 < (vsM.level[l / 2]?.getD 0#32).toNat :=
      Classical.byContradiction fun h0 => by
        have hz : (vsM.level[l / 2]?.getD 0#32).toNat = 0 := by omega
        have hff := hw.vals_level0_rsn_none l hl_lt hv_t hz
        change vsM.reason[l / 2]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 at hff
        rw [hdiv] at hff; rw [hff] at hrv
        have hff_tn : (0xFFFFFFFF#32 : BitVec 32).toNat = 4294967295 := rfl; omega
    obtain ⟨i, hi, hti⟩ := hw.vals_pos_on_trail l hl_lt hv_t hlv_pos
    exact ⟨i, hi, by rw [hti, hdiv]⟩
  obtain ⟨i1, hi1, hvi1⟩ := htr_of hv1 ha1 hr1
  obtain ⟨i2, hi2, hvi2⟩ := htr_of hv2 ha2 hr2
  have hb_r : BitVec.ofNat 32 r = vsM.reason[v1]?.getD 0xFFFFFFFF#32 :=
    BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_toNat (by omega), hr1])
  have hb_r2 : BitVec.ofNat 32 r = vsM.reason[v2]?.getD 0xFFFFFFFF#32 :=
    BitVec.eq_of_toNat_eq (by rw [bv32_ofNat_toNat (by omega), hr2])
  have heq := coreWitnessInv_reason_unique hw hi1 hi2 (src := r) (by omega)
    (by rw [hvi1, ← hb_r]) (by rw [hvi2, ← hb_r2])
  rw [← hvi1, ← hvi2, heq]

private theorem arenaSkipShrk_eq_of_ge {ar₁ ar₂ : List (BitVec 32)} {alen lo q fuel : Nat}
    (hlo : lo ≤ q) (heq : ∀ i, lo ≤ i → i < alen → ar₁[i]? = ar₂[i]?) :
    arenaSkipShrk ar₁ alen q fuel = arenaSkipShrk ar₂ alen q fuel := by
  induction fuel generalizing q with
  | zero => rfl
  | succ _ ih =>
    unfold arenaSkipShrk
    split
    · rename_i hlt; rw [heq q hlo hlt]; split
      · exact ih (by omega)
      · rfl
    · rfl

public theorem sweep_skip_step {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL : FullHdr} {vs0 vsPre vsL : ArrVals} {R : Mem 64 → Prop} {start rwL : Nat}
    {src dst first_red nsrc : BitVec 64} {has_iar new_unit : Bool} {mL : Mem 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_lt : src.toNat < h0.arena_len.toNat) (hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hbL : DenseHdrBounds hL) (hlenL : ArrLensOk hL sparseCollectArrs vsL)
    (hrelL : SweepHdrRel h0 hL vs0 vsL)
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hlayL : WatchStackLayout hL.cur_vars.toNat hL.wlen.toNat vsL.watch_vec vsL.watch_stk)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_in : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htail : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfr : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hroot : hL.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hL.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsL ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hL.cur_level = 0#64)
    (hpos : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hmL : (Eq (hL.At hp) ⋆ ArrSet hL sparseCollectArrs vsL ⋆ R) mL)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsL.arena hL.arena_len.toNat src.toNat)
    (hskip : arenaClauseGarb vsPre.arena src.toNat = true ∨
      arenaClauseSize vsPre.arena src.toNat < 3 ∨
      h0.arena_len.toNat < src.toNat + 3 + arenaClauseSize vsPre.arena src.toNat) :
    SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst first_red has_iar false
      new_unit mL := by
  have hnx_eq : arenaNextOff vsL.arena hL.arena_len.toNat src.toNat =
      arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat := by
    rw [hrelL.cf.arena_len]
    have h0' := htail src.toNat (Nat.le_refl _) hsrc_lt
    have h2' := htail (src.toNat + 2) (by omega) (by omega)
    unfold arenaNextOff
    split
    · rfl
    · simp only [h0', h2']
      split
      · rfl
      · split
        · exact arenaSkipShrk_eq_of_ge (by omega) htail
        · rfl
  have hnb := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
    (cref := src.toNat) hsrc3
  have hnsrc_nat : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat :=
    hnsrc_eq.trans hnx_eq
  refine ⟨hst_dst, by omega, by omega, hhas_iar, fun h => absurd h (by decide), fun _ => ?_,
    hL, vsL, rwL, hbL, hlenL, hrelL, hcmpD, hcmpS, hlayL, hltL, hwokL, hst_in,
    fun i _ hi2 => htail i (by omega) hi2, hfr, fun h => absurd h (by decide), hroot, hnu_root,
    fun hp0 => ?_, hmL⟩
  · have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
    rw [hpre_al, ← hnsrc_nat] at hor; exact hor
  · obtain ⟨hnu, hcl, hv, hl, ht, htp, hte, hu, hrm⟩ := hpos hp0
    refine ⟨hnu, hcl, hv, hl, ht, htp, hte, hu, ?_⟩
    exact hpre_cv ▸ SweepReasonMapInv.skip hwPre (hpre_al ▸ hsrc_mem)
      (by rw [hpre_al]; exact hnsrc_nat) (by rw [hpre_al]; exact hskip) (hpre_cv ▸ hrm)

private theorem ne_of_not_mem_sparse {a : ArrayFieldTag} (b : ArrayFieldTag)
    (ha : a ∉ sparseCollectArrs) (hb : b ∈ sparseCollectArrs := by decide) : a ≠ b :=
  fun h => ha (h ▸ hb)

public theorem sweep_keep_step {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hC : FullHdr} {vs0 vsPre vsL vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwL : Nat} {src dst first_red nsrc first_red' : BitVec 64}
    {has_iar has_iar' new_unit : Bool} {arR rsnsR : List (BitVec 32)} {hdr0 : BitVec 32}
    {st : Nat} {mR : Mem 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc3 : src.toNat + 3 ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hhas_iar_old : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hdm0 : h0.dense_mode = 0#64)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrelC : SweepHdrRel h0 hC vs0 vsC)
    (hlayC : WatchStackLayout hC.cur_vars.toNat hC.wlen.toNat vsC.watch_vec vsC.watch_stk)
    (hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (hcmpD : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hC.cur_level.toNat first_red)
    (hrootC : hC.cur_level = 0#64 →
      CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC ∧
      (new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hC.trail_end.toNat) ∧
        ∃ l < 2 * hC.cur_vars.toNat, vsC.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)))
    (hnu_root : new_unit = true → hC.cur_level = 0#64)
    (hposL : 0 < hC.cur_level.toNat → new_unit = false ∧ hC.cur_level = h0.cur_level ∧
      vsC.values = vs0.values ∧ vsC.level = vs0.level ∧ vsC.trail = vs0.trail ∧
      vsC.trail_pos = vs0.trail_pos ∧ hC.trail_end = h0.trail_end ∧ hC.unflushed = h0.unflushed ∧
      vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsC.reason vsL.arena vsPre.level vsPre.values)
    (hC_rsn : 0 < hC.cur_level.toNat → vsC.reason = vsL.reason)
    (hC_ws : vsC.watch_vec = vsL.watch_vec ∧ vsC.watch_stk = vsL.watch_stk)
    (hL_vals : 0 < hC.cur_level.toNat → vsL.values = vs0.values)
    (hnew3 : 3 ≤ st) (hfit : dst.toNat + 3 + st ≤ h0.arena_cap.toNat)
    (hdst_nxt_src : dst.toNat + 3 + st ≤ nsrc.toNat)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (harC_len : vsC.arena.length = h0.arena_cap.toNat)
    (harR_len : arR.length = h0.arena_cap.toNat) (hrsR_len : rsnsR.length = h0.max_vars.toNat)
    (hpreR : ∀ i < dst.toNat, arR[i]? = vsC.arena[i]?)
    (hpreC : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]?)
    (hbodyR : ∀ j, dst.toNat + 3 + st ≤ j → arR[j]? = vsC.arena[j]?)
    (htailC : ∀ j, nsrc.toNat ≤ j → j < h0.arena_len.toNat → vsC.arena[j]? = vsL.arena[j]?)
    (hcmpR : CompactRangeOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st) arR)
    (hdst_inR : dst.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st))
    (hrefs_app : arenaClauseRefs arR (dst.toNat + 3 + st) =
      arenaClauseRefs vsL.arena dst.toNat ++ [dst.toNat] ∧
      (∀ r ∈ arenaClauseRefs vsL.arena dst.toNat,
        arenaClauseGarb arR r = arenaClauseGarb vsL.arena r ∧
        arenaClauseLits arR r = arenaClauseLits vsL.arena r) ∧
      arenaClauseGarb arR dst.toNat = false ∧
      (0 < hC.cur_level.toNat →
        List.Sublist (arenaClauseLits arR dst.toNat) (arenaClauseLits vsPre.arena src.toNat) ∧
        ∀ l ∈ arenaClauseLits vsPre.arena src.toNat,
          l ∈ arenaClauseLits arR dst.toNat ∨
          (l < 2 * h0.cur_vars.toNat ∧ (vsPre.level[l / 2]?.getD 0#32).toNat = 0 ∧
            vsPre.values[l]?.getD 0#8 = 0xFF#8)))
    (hflR : (arR[dst.toNat]?.getD 0#32 &&& 0x00880000#32) = 0#32)
    (hredR : (arR[dst.toNat]?.getD 0#32 &&& 0x00400000#32) = (hdr0 &&& 0x00400000#32))
    (hszR : (arR[dst.toNat + 2]?.getD 0#32).toNat = st)
    (hfr_upd : first_red' = if (hdr0 &&& 0x00400000#32) ≠ 0#32 then
      (if first_red = 0xFFFFFFFF#64 then dst else first_red) else first_red)
    (hiar_upd : has_iar' = if (hdr0 &&& 0x00400000#32) ≠ 0#32 then has_iar else
      (if first_red ≠ 0xFFFFFFFF#64 then true else has_iar))
    (hrsns_lt_dst : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 ≠
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        vsC.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32)
    (hrsns_ff : 0 < hC.cur_level.toNat → ∀ v < h0.cur_vars.toNat,
      vsC.reason[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32 →
      rsnsR[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32)
    (hrsns_src : 0 < hC.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 src.toNat →
      rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32 =
        BitVec.ofNat 32 dst.toNat)
    (hrsns_r0 : hC.cur_level = 0#64 → rsnsR = vsC.reason)
    (hmkR : 0 < hC.cur_level.toNat →
      (first_red ≠ 0xFFFFFFFF#64 ∨ (hdr0 &&& 0x00400000#32) ≠ 0#32) →
      ∀ idx < hPre.trail_end.toNat,
        (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = dst.toNat →
        (arR[dst.toNat]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
        ∃ j < (arR[dst.toNat + 2]?.getD 0#32).toNat,
          let lit := (arR[dst.toNat + 3 + j]?.getD 0#32).toNat
          lit / 2 = (vsPre.trail[idx]?.getD 0#32).toNat / 2 ∧ vsC.values[lit]?.getD 0#8 = 1#8)
    (hmR : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs ((vsC.set .arena arR).set .reason rsnsR) ⋆
      R) mR) :
    let dst' := BitVec.ofNat 64 (dst.toNat + 3 + st)
    SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst' first_red' has_iar' false
      new_unit mR := by
  let vsR := (vsC.set .arena arR).set .reason rsnsR
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst'_lt_264 : dst.toNat + 3 + st < 2 ^ 64 := by have := hbC.arena_cap_lt; omega
  have hdst'_tn : (BitVec.ofNat 64 (dst.toNat + 3 + st)).toNat = dst.toNat + 3 + st :=
    Nat.mod_eq_of_lt hdst'_lt_264
  have hnb := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
    (cref := src.toNat) hsrc3
  have hrelC_ac : hC.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelC.cf.cfg
  have hrelC_mv : hC.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrelC.cf.cfg
  have hal_le0 : h0.arena_len.toNat ≤ h0.arena_cap.toNat := by
    rw [← hrelC.cf.arena_len, ← hrelC_ac]; exact hbC.arena_len_le
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by rw [← hrelC_ac]; exact hbC.arena_cap_lt
  have hlenR : ArrLensOk hC sparseCollectArrs vsR :=
    arrLensOk_set
      (arrLensOk_set hlenC .arena arR
        (by change _ = hC.arena_cap.toNat; rw [hrelC_ac]; exact harR_len))
      .reason rsnsR (by change _ = hC.max_vars.toNat; rw [hrelC_mv]; exact hrsR_len)
  have hrelR : SweepHdrRel h0 hC vs0 vsR :=
    { hrelC with
      ft_pos := fun hp => by change vsR.frame_trail = vs0.frame_trail; exact hrelC.ft_pos hp
      ll := by change vsR.last_learned = vs0.last_learned; exact hrelC.ll
      unw := fun a ha => by
        dsimp only [vsR]; cases a <;> first | exact hrelC.unw _ ha | exact absurd (by decide) ha }
  have hcmpS_C : CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena :=
    (compactRange_of_prefix_agree hcmpS (by rw [harL_len]; omega)
      (by rw [harC_len]; omega) (fun i hi => hpreC i (by omega))).1
  have ⟨hcmpS_R, hcongrS_R⟩ := compactRange_of_prefix_agree hcmpS
    (by rw [harL_len]; omega) (by rw [harR_len]; omega)
    (fun i hi => (hpreR i (by omega)).trans (hpreC i (by omega)))
  have hltR : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsR.arena vsR.watch_stk l
        (watchOff vsR.watch_vec l) (watchSize vsR.watch_vec l) := fun l hl => by
    have hst_alC : start ≤ hC.arena_len.toNat := by rw [hrelC.cf.arena_len]; omega
    exact watchSliceLtOk_relocate (fun r hr hlt => by
      have h1 := compactRange_refs_lt hcmpS_C hst_alC r hr hlt
      have h2 : r ∈ arenaClauseRefs arR start := by
        rw [hcongrS_R.1, ← (compactRange_of_prefix_agree hcmpS
          (by rw [harL_len]; omega) (by rw [harC_len]; omega)
          (fun i hi => hpreC i (by omega))).2.1]; exact h1
      exact (arenaClauseRefs_mono_prefix hst_alC hcmpS_R.arena r h2).1)
      (fun _ _ => rfl) (hltC l hl)
  have hwokR : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsR.arena start) vsR.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsR.watch_stk (watchOff vsR.watch_vec l)
          (watchSize vsR.watch_vec l)) := by
    have hvsR_ar : vsR.arena = arR := rfl
    have hvsR_wv : vsR.watch_vec = vsL.watch_vec := hC_ws.1
    have hvsR_ws : vsR.watch_stk = vsL.watch_stk := hC_ws.2
    rw [hvsR_ar, hvsR_wv, hvsR_ws]
    exact sc_watchLargePairsOk_of_prefix hcmpS (Nat.le_refl _)
      (by rw [harL_len]; omega) (by rw [harR_len]; omega)
      (fun i hi => (hpreR i (by omega)).trans (hpreC i (by omega))) hwokL
  have hst_inR : start < dst.toNat + 3 + st →
      start ∈ arenaClauseRefs arR (dst.toNat + 3 + st) := fun _ => by
    by_cases hsd : start = dst.toNat
    · rw [hsd]; exact hdst_inR
    · rw [hrefs_app.1, List.mem_append]; exact Or.inl (hst_inL (by omega))
  have htailR : ∀ i, nsrc.toNat ≤ i → i < h0.arena_len.toNat → vsR.arena[i]? = vsPre.arena[i]? :=
    fun i hi1 hi2 => by
      change arR[i]? = vsPre.arena[i]?
      rw [hbodyR i (by omega), htailC i hi1 hi2, htailL i (by omega) hi2]
  have ⟨hcmpD_R, _⟩ := compactRange_of_prefix_agree hcmpD
    (by rw [harL_len]; omega) (by rw [harR_len]; omega)
    (fun i hi => (hpreR i hi).trans (hpreC i hi))
  have hmv_dst : ∀ {fr0 rw0 : Nat}, MoveRangeChain vsL.arena fr0 dst.toNat rw0 →
      MoveRangeChain arR fr0 (dst.toNat + 3 + st)
        (rw0 + if (hdr0 &&& 0x00400000#32) ≠ 0#32 then 3 + st else 0) := by
    intro fr0 rw0 hmv
    have hcon := moveRangeChain_congr hmv fun i _ hi2 => (hpreR i hi2).trans (hpreC i hi2)
    have hst_R := moveRangeChain_snoc (p' := dst.toNat + 3 + st) hcon (by omega) hflR
      (by rw [hszR]; exact hnew3) (by rw [hszR])
    simpa only [hszR, hredR] using hst_R
  let rwR := if (hdr0 &&& 0x00400000#32) ≠ 0#32 then
    (if first_red = 0xFFFFFFFF#64 then 3 + st else rwL + (3 + st)) else rwL
  have hv_rc : vsR.values = vsC.values := rfl
  have hvsR_ar : vsR.arena = arR := rfl
  have hpre_rl : ∀ i < dst.toNat, arR[i]? = vsL.arena[i]? := fun i hi =>
    (hpreR i hi).trans (hpreC i hi)
  have hrm_old_case : ∀ (fr0 rw0 : Nat) (hmv0 : MoveRangeChain vsL.arena fr0 dst.toNat rw0)
      (hrm0 : 0 < hC.cur_level.toNat → ReasonMarkRange hPre.trail_end.toNat vsPre.trail
        vsL.arena vsL.reason vsL.values fr0 dst.toNat)
      (hp0 : 0 < hC.cur_level.toNat) (r : Nat) (hr : RefInChain arR fr0 (dst.toNat + 3 + st) r)
      (idx : Nat) (hidx : idx < hPre.trail_end.toNat)
      (heq : (rsnsR[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD 0xFFFFFFFF#32).toNat = r),
      r < dst.toNat → (arR[r]?.getD 0#32 &&& 0x00200000#32) ≠ 0#32 ∧
      ∃ j < (arR[r + 2]?.getD 0#32).toNat,
        let lit := (arR[r + 3 + j]?.getD 0#32).toNat
        lit / 2 = (vsPre.trail[idx]?.getD 0#32).toNat / 2 ∧ vsR.values[lit]?.getD 0#8 = 1#8 := by
    intro fr0 rw0 hmv0 hrm0 hp0 r hr idx hidx heq hr_lt
    rcases refInChain_split (moveRangeChain_congr hmv0 fun i _ hi2 => hpre_rl i hi2) hr with
      hr1 | hr2
    · have hr1_L := refInChain_congr hr1 fun i _ hi2 => (hpre_rl i hi2).symm
      have _ := (refInChain_bounds hr1_L).2
      have hnot_src : vsPre.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32 ≠ BitVec.ofNat 32 src.toNat := by
        intro hs; have h1 := hrsns_src hp0 idx hidx hs
        rw [h1, bv32_ofNat_toNat (by omega)] at heq; omega
      have hrs_c := hrsns_lt_dst hp0 idx hidx hnot_src
      have heq_L : (vsL.reason[(vsPre.trail[idx]?.getD 0#32).toNat / 2]?.getD
          0xFFFFFFFF#32).toNat = r := by rw [← hC_rsn hp0, ← hrs_c, heq]
      obtain ⟨hmk_hdr, j, hj, hlit_v, hval_1⟩ := hrm0 hp0 r hr1_L idx hidx heq_L
      refine ⟨by rwa [hpre_rl r (by omega)], j, by rwa [hpre_rl (r + 2) (by omega)], ?_⟩
      rw [hpre_rl (r + 3 + j) (by omega)]
      exact ⟨hlit_v, by rw [hv_rc, (hposL hp0).2.2.1, ← hL_vals hp0]; exact hval_1⟩
    · exfalso; cases hr2 with | head => omega | tail _ _ _ _ hr' =>
        have := refInChain_bounds hr'; rw [hszR] at *; omega
  have hfr_extend : ∀ {rw' : Nat}
      (hfr : start ≤ first_red.toNat ∧ first_red.toNat < dst.toNat ∧
        CompactRangeOk F_cur h0.cur_vars.toNat start first_red.toNat vsL.arena ∧
        0 < rwL ∧ MoveRangeChain vsL.arena first_red.toNat dst.toNat rwL ∧
        first_red.toNat ∈ arenaClauseRefs vsL.arena dst.toNat ∧
        (0 < hC.cur_level.toNat → ReasonMarkRange hPre.trail_end.toNat vsPre.trail vsL.arena
          vsL.reason vsL.values first_red.toNat dst.toNat))
      (hrw'_pos : 0 < rw') (hm0 : MoveRangeChain arR first_red.toNat (dst.toNat + 3 + st) rw')
      (hcond : first_red ≠ 0xFFFFFFFF#64 ∨ (hdr0 &&& 0x00400000#32) ≠ 0#32),
      SweepFirstRedOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st) rw'
        hPre.trail_end.toNat vsPre.trail vsR.reason vsR.arena vsR.values hC.cur_level.toNat
        first_red := by
    intro rw' hfr hrw'_pos hm0 hcond
    have ⟨hcmp_fr, _⟩ := compactRange_of_prefix_agree hfr.2.2.1
      (by rw [harL_len]; omega) (by rw [harR_len]; omega) (fun i hi => hpre_rl i (by omega))
    have hfr_in' : first_red.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st) := by
      rw [hrefs_app.1, List.mem_append]; exact Or.inl hfr.2.2.2.2.2.1
    refine .some first_red ⟨hfr.1, by omega, hcmp_fr, hrw'_pos, hm0, hfr_in',
      fun hp0 r hr idx hidx heq => ?_⟩
    by_cases hr_lt : r < dst.toNat
    · exact hrm_old_case first_red.toNat rwL hfr.2.2.2.2.1 hfr.2.2.2.2.2.2 hp0 r hr idx hidx
        heq hr_lt
    · have hr_eq : r = dst.toNat := by
        rcases refInChain_split (moveRangeChain_congr hfr.2.2.2.2.1 fun i _ hi2 => hpre_rl i hi2)
            hr with hr1 | hr2
        · exfalso; have := refInChain_bounds hr1; omega
        · cases hr2 with | head => rfl | tail _ _ _ _ hr' =>
            exfalso; have hbd := refInChain_bounds hr'; rw [hszR] at hbd; omega
      rw [hr_eq] at heq
      obtain ⟨h1, j, hj, hl, hv⟩ := hmkR hp0 hcond idx hidx heq
      rw [hvsR_ar, hr_eq]; exact ⟨h1, j, hj, hl, by rwa [hv_rc]⟩
  have hfrR : SweepFirstRedOk F_cur h0.cur_vars.toNat start (dst.toNat + 3 + st) rwR
      hPre.trail_end.toNat vsPre.trail vsR.reason vsR.arena vsR.values hC.cur_level.toNat
      first_red' := by
    by_cases hred : (hdr0 &&& 0x00400000#32) ≠ 0#32
    · rw [show rwR = if first_red = 0xFFFFFFFF#64 then 3 + st else rwL + (3 + st) from
          ite_eq_left hred, hfr_upd, ite_eq_left hred]
      by_cases hnil : first_red = 0xFFFFFFFF#64
      · rw [ite_eq_left hnil, ite_eq_left hnil]
        refine .some dst ⟨hst_dst, by omega, hcmpD_R, by omega, ?_, ?_,
          fun hp0 r hr idx hidx heq => ?_⟩
        · have hm0 := hmv_dst (fr0 := dst.toNat) (rw0 := 0) .empty
          rwa [ite_eq_left hred, Nat.zero_add] at hm0
        · change dst.toNat ∈ arenaClauseRefs arR (dst.toNat + 3 + st)
          rw [hrefs_app.1, List.mem_append, List.mem_singleton]; exact Or.inr rfl
        · have hr_eq : r = dst.toNat := by
            cases hr with | head => rfl | tail _ _ _ _ hr' =>
              exfalso; have hbd := refInChain_bounds hr'; rw [hvsR_ar, hszR] at hbd; omega
          rw [hr_eq] at heq
          obtain ⟨h1, j, hj, hl, hv⟩ := hmkR hp0 (Or.inr hred) idx hidx heq
          rw [hvsR_ar, hr_eq]; exact ⟨h1, j, hj, hl, by rwa [hv_rc]⟩
      · rw [ite_eq_right hnil, ite_eq_right hnil]
        cases hfrL with | none heq => exact absurd heq hnil | some hfr =>
          have hm0 := hmv_dst hfr.2.2.2.2.1; rw [ite_eq_left hred] at hm0
          exact hfr_extend hfr (by omega) hm0 (Or.inr hred)
    · rw [show rwR = rwL from ite_eq_right hred, hfr_upd, ite_eq_right hred]
      cases hfrL with | none heq => exact .none _ heq | some hfr =>
        have hnil : first_red ≠ 0xFFFFFFFF#64 := fun he => by
          have he1 := congrArg BitVec.toNat he; have _ := hfr.2.1
          have hff : (0xFFFFFFFF#64).toNat = 4294967295 := rfl; rw [hff] at he1; omega
        have hm0 := hmv_dst hfr.2.2.2.2.1; rw [ite_eq_right hred, Nat.add_zero] at hm0
        exact hfr_extend hfr hfr.2.2.2.1 hm0 (Or.inl hnil)
  refine ⟨by rw [hdst'_tn]; omega, by rw [hdst'_tn]; exact hdst_nxt_src,
    by rw [hnsrc_eq]; exact hnb.2, fun h => ?_, fun h => absurd h (by decide), fun _ => ?_,
    hC, vsR, rwR, hbC, hlenR, hrelR, by rw [hdst'_tn]; exact hcmpR, hcmpS_R, hlayC, hltR,
    hwokR, by rw [hdst'_tn]; exact hst_inR, htailR, by rw [hdst'_tn]; exact hfrR,
    fun h => absurd h (by decide), fun hcl0 => ?_, hnu_root, fun hp0 => ?_, hmR⟩
  · by_cases hred : (hdr0 &&& 0x00400000#32) ≠ 0#32
    · rw [hfr_upd, ite_eq_left hred]
      by_cases hnil : first_red = 0xFFFFFFFF#64
      · rw [ite_eq_left hnil]; intro heq; have := congrArg BitVec.toNat heq
        have hff : (0xFFFFFFFF#64).toNat = 4294967295 := rfl; rw [hff] at this; omega
      · rw [ite_eq_right hnil]; exact hnil
    · rw [hiar_upd, ite_eq_right hred] at h
      by_cases hnil : first_red = 0xFFFFFFFF#64
      · simp [hnil] at h; exact absurd hnil (hhas_iar_old h)
      · rw [hfr_upd, ite_eq_right hred]; exact hnil
  · have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
    rw [hpre_al, ← hnsrc_eq] at hor; exact hor
  · obtain ⟨hwC0, hnu0⟩ := hrootC hcl0
    refine ⟨?_, hnu0⟩
    rw [hdst'_tn]
    have haR : ArenaClausesInv F_cur hC.cur_vars.toNat (dst.toNat + 3 + st) vsR.arena := by
      rw [hrelC.cf.cur_vars]; exact hcmpR.arena
    have hwatR : ModeWatchesInv F_cur hC.cur_vars.toNat (dst.toNat + 3 + st) hC.wlen.toNat
        hC.dense_mode vsR.arena vsR.watch_vec vsR.watch_stk := by
      unfold ModeWatchesInv
      rw [ite_eq_left (hrelC.cf.dense_mode.trans hdm0)]
      refine ⟨hlayC, fun l hl => watchSliceLtOk_to_watch (watchSliceLtOk_relocate
        (fun r hr hlt => ?_) (fun _ _ => rfl) (hltR l hl))⟩
      have h1 := compactRange_refs_lt hcmpS_R (by rw [hrelC.cf.arena_len]; omega) r hr hlt
      exact (arenaClauseRefs_mono_prefix (by omega) hcmpS_R.arena r h1).1
    exact coreWitnessInv_zero_upd hwC0 hcl0 rfl rfl rfl rfl hdst'_lt_264 rfl rfl rfl rfl rfl
      (fun v _ hff => by
        change rsnsR[v]?.getD 0xFFFFFFFF#32 = 0xFFFFFFFF#32; rw [hrsns_r0 hcl0]; exact hff)
      haR hcmpR.srch_ok hwatR
  · obtain ⟨hnu, hcl_e, hv, hl, ht, htp, hte, hu, _, _, hrmL⟩ := hposL hp0
    refine ⟨hnu, hcl_e, by change vsR.values = vs0.values; rw [hv_rc]; exact hv,
      by change vsR.level = vs0.level; exact hl,
      by change vsR.trail = vs0.trail; exact ht,
      by change vsR.trail_pos = vs0.trail_pos; exact htp, hte, hu, ?_⟩
    rw [hdst'_tn, ← hpre_cv, hnsrc_eq, ← hpre_al]
    exact SweepReasonMapInv.keep_step hwPre (hpre_al ▸ hsrc_mem) rfl hdst_src (by omega)
      (by rw [hpre_cv]; exact hrmL) (fun l hl => by
        rcases (hrefs_app.2.2.2 hp0).2 l hl with h1 | h1
        · exact Or.inl h1
        · exact Or.inr ⟨by rw [hpre_cv]; exact h1.1, h1.2⟩)
      ⟨hrefs_app.1, hrefs_app.2.1, hrefs_app.2.2.1, (hrefs_app.2.2.2 hp0).1⟩
      (fun idx hidx hne => hrsns_lt_dst hp0 idx hidx hne)
      (fun v hv0 hff => hrsns_ff hp0 v (by rw [← hpre_cv]; exact hv0) hff)
      (fun idx hidx heq => hrsns_src hp0 idx hidx heq)

@[expose] public noncomputable def sparseCollectOutHdr (hM : FullHdr)
    (dst garb' fred' ni nr wlen' wu' oom' : BitVec 64) : FullHdr :=
  (((((((hM.set_arena_len dst).set_arena_garbage garb').set_first_reducible
    fred').set_num_irred ni).set_num_redundant nr).set_wlen wlen').set_wusable wu').set_oom oom'

public theorem sparseCollectOutHdr_eqs (hM : FullHdr)
    (dst garb' fred' ni nr wlen' wu' oom' : BitVec 64) :
    let h' := sparseCollectOutHdr hM dst garb' fred' ni nr wlen' wu' oom'
    hM.CfgEq h' ∧ h'.cur_vars = hM.cur_vars ∧ h'.arena_len = dst ∧
    h'.arena_garbage = garb' ∧ h'.first_reducible = fred' ∧ h'.num_irred = ni ∧
    h'.num_redundant = nr ∧ h'.trail_end = hM.trail_end ∧ h'.propagated = hM.propagated ∧
    h'.cur_level = hM.cur_level ∧ h'.unflushed = hM.unflushed ∧
    h'.dense_mode = hM.dense_mode ∧ h'.inconsistent = hM.inconsistent ∧
    h'.wlen = wlen' ∧ h'.wusable = wu' ∧ h'.oom = oom' :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem sparseCollectHdrFrame_of_sweep {h0 hM : FullHdr}
    (hcf : CollectSweepHdrFrame h0 hM)
    {dst garb' fred' ni nr wlen' wu' oom' : BitVec 64} :
    SparseCollectHdrFrame h0 (sparseCollectOutHdr hM dst garb' fred' ni nr wlen' wu' oom') :=
  ⟨hcf.cfg, hcf.cur_vars, hcf.dense_mode, hcf.inconsistent, hcf.fuel, hcf.tmp_len, hcf.probing,
    hcf.min_clr_len, hcf.extend_len, hcf.delayed_len, hcf.d_cur, hcf.d_val⟩

private theorem coreWitnessInv_sparse_upd {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hM h' : FullHdr} {vsBase vs' : ArrVals} {dst : BitVec 64}
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsBase)
    (hcv : h'.cur_vars = hM.cur_vars) (hal : h'.arena_len = dst) (hte : h'.trail_end = hM.trail_end)
    (hcl : h'.cur_level = hM.cur_level) (hinc : h'.inconsistent = hM.inconsistent)
    (hv : vs'.values = vsBase.values) (hlv : vs'.level = vsBase.level)
    (htr : vs'.trail = vsBase.trail) (htp : vs'.trail_pos = vsBase.trail_pos)
    (hft : vs'.frame_trail = vsBase.frame_trail)
    (ha' : ArenaClausesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena)
    (hsrch' : arenaLargeSrchOk (arenaClauseRefs vs'.arena dst.toNat) vs'.arena)
    (hwat' : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat h'.dense_mode
      vs'.arena vs'.watch_vec vs'.watch_stk)
    (hrs' : vs'.reason = vsBase.reason)
    (hrinv : ∀ idx < hM.trail_end.toNat,
      let p := (vsBase.trail[idx]?.getD 0#32).toNat
      let rsn := vsBase.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 →
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * hM.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
        (((vsBase.level[ot / 2]?.getD 0#32).toNat = 0 ∧ vsBase.values[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vsBase.trail[k]?.getD 0#32).toNat = ot ^^^ 1 ∧
            (vsBase.level[ot / 2]?.getD 0#32).toNat ≤ (vsBase.level[p / 2]?.getD 0#32).toNat)
      else
        rsn.toNat ∈ arenaClauseRefs vs'.arena dst.toNat ∧
        arenaClauseGarb vs'.arena rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits vs'.arena rsn.toNat,
          q = p ∨
          ((vsBase.level[q / 2]?.getD 0#32).toNat = 0 ∧ vsBase.values[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ k < idx, (vsBase.trail[k]?.getD 0#32).toNat = q ^^^ 1 ∧
            (vsBase.level[q / 2]?.getD 0#32).toNat ≤ (vsBase.level[p / 2]?.getD 0#32).toNat)
    (hrmem : ∀ idx < hM.trail_end.toNat,
      let p := (vsBase.trail[idx]?.getD 0#32).toNat
      let rsn := vsBase.reason[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 → (rsn &&& 0x80000000#32) = 0#32 →
      p ∈ arenaClauseLits vs'.arena rsn.toNat) : CoreWitnessInv F0 F_cur h' vs' :=
  have hcv0 : h'.cur_vars = (hM.set_arena_len dst).cur_vars := by cases hM; exact hcv
  have hte0 : h'.trail_end = (hM.set_arena_len dst).trail_end := by cases hM; exact hte
  have hcl0 : h'.cur_level = (hM.set_arena_len dst).cur_level := by cases hM; exact hcl
  have hinc0 : h'.inconsistent = (hM.set_arena_len dst).inconsistent := by cases hM; exact hinc
  { ext_sound := by rw [hcv0]; exact hwEnd.ext_sound
    inconsistent_sound := fun hi => hwEnd.inconsistent_sound (hinc0 ▸ hi)
    arena := ha', srch_ok := hal ▸ hsrch', watches := hwat'
    cur_level_le := by rw [hcl0, hte0]; exact hwEnd.cur_level_le
    trail_lits_lt := fun i hi => by rw [htr, hcv0]; exact hwEnd.trail_lits_lt i (hte0 ▸ hi)
    trail_vars_nodup := fun i j hi hj => by
      rw [htr]; exact hwEnd.trail_vars_nodup i j (hte0 ▸ hi) (hte0 ▸ hj)
    vals_domain := fun l hl => by rw [hv]; exact hwEnd.vals_domain l (hcv0 ▸ hl)
    vals_neg_iff := fun l hl => by rw [hv]; exact hwEnd.vals_neg_iff l (hcv0 ▸ hl)
    trail_vals_true := fun i hi => by rw [hv, htr]; exact hwEnd.trail_vals_true i (hte0 ▸ hi)
    vals_pos_on_trail := fun l hl hv1 hp0 => by
      obtain ⟨i, hi, hti⟩ := hwEnd.vals_pos_on_trail l (hcv0 ▸ hl) (hv ▸ hv1) (hlv ▸ hp0)
      exact ⟨i, hte0.symm ▸ hi, htr.symm ▸ hti⟩
    vals_lvl_le := fun l hl hv1 => by
      rw [hlv, hcl0]; exact hwEnd.vals_lvl_le l (hcv0 ▸ hl) (hv ▸ hv1)
    dec_earliest := fun i j hi hj hlv_eq hd => by
      rw [hlv, htr] at hlv_eq hd; rw [hrs'] at hd
      exact hwEnd.dec_earliest i j (hte0 ▸ hi) (hte0 ▸ hj) hlv_eq hd
    levels_inhabited := fun L h1 h2 => by
      rw [hte0, hlv, htr]; exact hwEnd.levels_inhabited L h1 (hcl0 ▸ h2)
    vals_level0_sound := fun l hl hv1 hz =>
      hwEnd.vals_level0_sound l (hcv0 ▸ hl) (hv ▸ hv1) (hlv ▸ hz)
    trail_pos_inv := fun i hi => by rw [htp, htr]; exact hwEnd.trail_pos_inv i (hte0 ▸ hi)
    vals_level0_rsn_none := fun l hl hv1 hz => by
      rw [hrs']; exact hwEnd.vals_level0_rsn_none l (hcv0 ▸ hl) (hv ▸ hv1) (hlv ▸ hz)
    frame_trail_lt := fun L hL => by rw [hft, hte0]; exact hwEnd.frame_trail_lt L (hcl0 ▸ hL)
    frame_trail_mono := fun L1 L2 h1 h2 => by
      rw [hft]; exact hwEnd.frame_trail_mono L1 L2 h1 (hcl0 ▸ h2)
    frame_trail_before_lt := fun L h1 h2 i hi => by
      rw [hlv, htr]; exact hwEnd.frame_trail_before_lt L h1 (hcl0 ▸ h2) i (hft ▸ hi)
    reason_inv := fun idx hidx hne => by
      rw [htr, hrs'] at hne; rw [htr, hv, hcv, hlv, hrs', hal]
      exact hrinv idx (hte ▸ hidx) hne
    reason_lit_mem := fun idx hidx hne hlg => by
      rw [htr, hrs'] at hne hlg ⊢; exact hrmem idx (hte ▸ hidx) hne hlg }

public theorem post_unsat_oom_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hM : FullHdr} {vs0 vsM : ArrVals} {llL : List (BitVec 32)}
    {dst fred' ni nr r : BitVec 64} {pre_garb : Nat} {use_first_red : Bool}
    (hbM : DenseHdrBounds hM) (hlenM : ArrLensOk hM sparseCollectArrs vsM)
    (hrelM : SweepHdrRel h0 (hM.set_oom h0.oom) vs0 vsM)
    (hdst_cap : dst.toNat ≤ hM.arena_cap.toNat)
    (hpg_le : pre_garb ≤ dst.toNat) (hpg_0 : use_first_red = false → h0.cur_level = 0#64 →
        pre_garb = 0)
    (hll_len : llL.length = 16) (hll_all : ∀ j < 16, llL[j]? = some 0xFFFFFFFF#32)
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) vsM)
    (hwokM : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l)))
    (hndM : ArenaVarsNodup dst.toNat vsM.arena)
    (hposM : 0 < hM.cur_level.toNat → hM.cur_level = h0.cur_level ∧ vsM.values = vs0.values ∧
      vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧ vsM.trail_pos = vs0.trail_pos ∧
      hM.trail_end = h0.trail_end ∧ hM.unflushed = h0.unflushed)
    (hr_cases : r = 2#64 ∨ r = 3#64)
    (hr2 : r = 2#64 → hM.cur_level = 0#64 ∧ F0.Unsat) (hr3 : r = 3#64 → hM.oom ≠ 0#64)
    (hfr_ok : FirstReducibleOk dst.toNat fred' vsM.arena) :
    let h' := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fred' ni nr hM.wlen
      hM.wusable hM.oom
    let vs' := vsM.set .last_learned llL
    SparseCollectHdrFrame h0 h' ∧
    DenseHdrBounds h' ∧ ArrLensOk h' sparseCollectArrs vs' ∧
    (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) ∧
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) ∧
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ DenseWatchLargeOk h' vs' ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    h'.arena_garbage.toNat ≤ h'.arena_len.toNat ∧
    (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) ∧
    h'.cur_level.toNat ≤ h0.cur_level.toNat ∧
    (r = 0#64 ∨ r = 1#64 → h'.oom = 0#64) ∧
    (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
      vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
      vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
      h'.unflushed = h0.unflushed) ∧
    (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) ∧
    (r = 1#64 → h'.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) ∧
    (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) ∧
    (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 = 1#8 ∧
      (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) ∧
    (r = 2#64 → F0.Unsat) ∧ (r = 3#64 → h'.oom ≠ 0#64) := by
  let h' := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fred' ni nr hM.wlen
    hM.wusable hM.oom
  let vs' := vsM.set .last_learned llL
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hpg_lt64 : pre_garb < 2 ^ 64 := by have := hbM.arena_cap_lt; omega
  have hpg_tn : (BitVec.ofNat 64 pre_garb).toNat = pre_garb := Nat.mod_eq_of_lt hpg_lt64
  have hb' : DenseHdrBounds h' :=
    denseHdrBounds_of_frame hbM rfl rfl (by simp [h']; exact hdst_cap)
      (by simp [h']; exact hbM.wlen_le) (by simp [h']; exact hbM.trail_end_le)
      (by simp [h']; exact hbM.propagated_le)
  have hlen' : ArrLensOk h' sparseCollectArrs vs' :=
    arrLensOk_subset_congr_hdr (rfl : hM.CfgEq h') (List.Subset.refl _)
      (arrLensOk_set hlenM .last_learned llL hll_len)
  have hll_wf : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned :=
    lastLearnedWf_of_all_sentinel hll_all
  have hvs'_ar : vs'.arena = vsM.arena := rfl
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_sparse_upd hwEnd rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
      (by change ArenaClausesInv F_cur hM.cur_vars.toNat dst.toNat vsM.arena; exact hwEnd.arena)
      (by have hs := hwEnd.srch_ok
          have halM : (hM.set_arena_len dst).arena_len = dst := by cases hM; rfl
          rw [hvs'_ar]; rwa [halM] at hs)
      (by change ModeWatchesInv F_cur hM.cur_vars.toNat dst.toNat hM.wlen.toNat
            hM.dense_mode vsM.arena vsM.watch_vec vsM.watch_stk; exact hwEnd.watches)
      rfl
      (fun idx hidx hne => by rw [hvs'_ar]; exact hwEnd.reason_inv idx hidx hne)
      (fun idx hidx hne hlg => by rw [hvs'_ar]; exact hwEnd.reason_lit_mem idx hidx hne hlg)
  have hdwl' : DenseWatchLargeOk h' vs' := fun _ => by
    change ∀ l < 2 * hM.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsM.arena dst.toNat) vsM.arena hM.oom
        hM.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsM.watch_stk (watchOff vsM.watch_vec l)
          (watchSize vsM.watch_vec l))
    have hcvM : hM.cur_vars = h0.cur_vars := by
      have h1 := hrelM.cf.cur_vars; cases hM; exact h1
    rw [hcvM]; exact hwokM
  have hscf' : SparseCollectHdrFrame h0 h' := by
    cases hM
    exact ⟨hrelM.cf.cfg, hrelM.cf.cur_vars, hrelM.cf.dense_mode, hrelM.cf.inconsistent,
      hrelM.cf.fuel, hrelM.cf.tmp_len, hrelM.cf.probing, hrelM.cf.min_clr_len,
      hrelM.cf.extend_len, hrelM.cf.delayed_len, hrelM.cf.d_cur, hrelM.cf.d_val⟩
  refine ⟨hscf',
    hb', hlen', fun a ha => ?_, by rcases hr_cases with rfl | rfl <;> decide,
    hll_wf,
    by
      have hal' : h'.arena_len = dst := by cases hM; rfl
      have hfr' : h'.first_reducible = fred' := by cases hM; rfl
      change FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
      rw [hal', hfr', hvs'_ar]; exact hfr_ok,
    hw', hdwl', by change ArenaVarsNodup dst.toNat vsM.arena; exact hndM,
    by change (BitVec.ofNat 64 pre_garb).toNat ≤ dst.toNat; rwa [hpg_tn],
    fun huf h0c => by change BitVec.ofNat 64 pre_garb = 0#64; rw [hpg_0 huf h0c],
    hrelM.cl_le,
    fun h => by rcases hr_cases with rfl | rfl <;> simp at h,
    fun hp0 => ?_, hrelM.te_le,
    fun h => by rcases hr_cases with rfl | rfl <;> simp at h,
    fun h0c l hl hne => hrelM.vals_mono0 h0c l hl hne,
    fun h => by rcases hr_cases with rfl | rfl <;> simp at h,
    fun hr2' => (hr2 hr2').2, hr3⟩
  · exact (ArrVals.get_set_ne vsM (ne_of_not_mem_sparse .last_learned ha) llL).trans
      (hrelM.unw _ ha)
  · obtain ⟨hcl_e, hv, hl, ht, htp, hte, hu⟩ := hposM hp0
    have hr2_ne : r ≠ 2#64 := fun he => by
      have he0 := (hr2 he).1
      change hM.cur_level.toNat > 0 at hp0
      rw [he0] at hp0; simp at hp0
    exact ⟨fun h => by rcases hr_cases with rfl | rfl <;> simp at h,
      hr2_ne, hcl_e, hv, hl, ht, htp, hte, hu⟩

private theorem arrVals_rewatch_get (vsM : ArrVals) (llL arW wvecW wstkW wsortW : List (BitVec 32))
    (a : ArrayFieldTag) (h1 : a ≠ .wsort := by decide) (h2 : a ≠ .watch_stk := by decide)
    (h3 : a ≠ .watch_vec := by decide) (h4 : a ≠ .arena := by decide) :
    (((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
      .watch_stk wstkW).set .wsort wsortW) a = (vsM.set .last_learned llL) a := by
  rw [ArrVals.get_set_ne _ h1 wsortW, ArrVals.get_set_ne _ h2 wstkW,
    ArrVals.get_set_ne _ h3 wvecW, ArrVals.get_set_ne _ h4 arW]

public theorem post_rewatch_exit {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hM : FullHdr} {vs0 vsM : ArrVals} {arW wvecW wstkW wsortW llL : List (BitVec 32)}
    {dst fred' ni nr wlenW wuW oomW : BitVec 64} {pre_garb : Nat}
    {use_first_red ok new_unit : Bool}
    (hbM : DenseHdrBounds hM) (hrelM : SweepHdrRel h0 hM vs0 vsM)
    (hdm0 : h0.dense_mode = 0#64) (hdst_cap : dst.toNat ≤ hM.arena_cap.toNat)
    (hpg_le : pre_garb ≤ dst.toNat) (hpg_0 : use_first_red = false → h0.cur_level = 0#64 →
        pre_garb = 0)
    (_hll_len : llL.length = 16) (hll_all : ∀ j < 16, llL[j]? = some 0xFFFFFFFF#32)
    (hwEnd : CoreWitnessInv F0 F_cur (hM.set_arena_len dst) (vsM.set .last_learned llL))
    (hndM : ArenaVarsNodup dst.toNat vsM.arena)
    (hunitM : new_unit = true → hM.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < hM.trail_end.toNat) ∧
      ∃ l < 2 * hM.cur_vars.toNat, vsM.values[l]?.getD 0#8 = 1#8 ∧
        (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))
    (hposM : 0 < hM.cur_level.toNat → new_unit = false ∧ hM.cur_level = h0.cur_level ∧
      vsM.values = vs0.values ∧ vsM.level = vs0.level ∧ vsM.trail = vs0.trail ∧
      vsM.trail_pos = vs0.trail_pos ∧ hM.trail_end = h0.trail_end ∧ hM.unflushed = h0.unflushed)
    (hbW : WatchArenaBounds (collectRewatchHdr (((((hM.set_arena_len dst).set_arena_garbage
      (BitVec.ofNat 64 pre_garb)).set_first_reducible fred').set_num_irred ni).set_num_redundant
      nr) wlenW wuW oomW))
    (hlenW : ArrLensOk (collectRewatchHdr (((((hM.set_arena_len dst).set_arena_garbage
      (BitVec.ofNat 64 pre_garb)).set_first_reducible fred').set_num_irred ni).set_num_redundant
      nr) wlenW wuW oomW)
      sparseCollectArrs
      (((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
        .watch_stk wstkW).set .wsort wsortW))
    (haW : ArenaClausesInv F_cur hM.cur_vars.toNat dst.toNat arW)
    (hwatW : WatchesInv F_cur hM.cur_vars.toNat dst.toNat wlenW.toNat arW wvecW wstkW)
    (hpermW : ArenaPermEq dst.toNat vsM.arena arW)
    (hsrchW : arenaLargeSrchOk (arenaClauseRefs arW dst.toNat) arW)
    (hwokW : ∀ l < 2 * hM.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs arW dst.toNat) arW oomW hM.cur_vars.toNat l
        (Arena.arenaWatchLargePairs wstkW (watchOff wvecW l) (watchSize wvecW l)))
    (hok_f : ok = false → oomW = 1#64) (hok_t : ok = true → oomW = 0#64)
    (hfr_ok : FirstReducibleOk dst.toNat fred' vsM.arena) :
    let r := if ok then (if new_unit then 1#64 else 0#64) else 3#64
    let h' := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fred' ni nr wlenW wuW oomW
    let vs' := ((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
      .watch_stk wstkW).set .wsort wsortW
    SparseCollectHdrFrame h0 h' ∧
    DenseHdrBounds h' ∧ ArrLensOk h' sparseCollectArrs vs' ∧
    (∀ a, a ∉ sparseCollectArrs → vs' a = vs0 a) ∧
    (r = 0#64 ∨ r = 1#64 ∨ r = 2#64 ∨ r = 3#64) ∧
    LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned ∧
    FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ DenseWatchLargeOk h' vs' ∧
    ArenaVarsNodup h'.arena_len.toNat vs'.arena ∧
    h'.arena_garbage.toNat ≤ h'.arena_len.toNat ∧
    (use_first_red = false → h0.cur_level = 0#64 → h'.arena_garbage = 0#64) ∧
    h'.cur_level.toNat ≤ h0.cur_level.toNat ∧ (r = 0#64 ∨ r = 1#64 → oomW = 0#64) ∧
    (0 < h'.cur_level.toNat → r ≠ 1#64 ∧ r ≠ 2#64 ∧ h'.cur_level = h0.cur_level ∧
      vs'.values = vs0.values ∧ vs'.level = vs0.level ∧ vs'.trail = vs0.trail ∧
      vs'.trail_pos = vs0.trail_pos ∧ h'.trail_end = h0.trail_end ∧
      h'.unflushed = h0.unflushed) ∧
    (r = 1#64 → h'.cur_level = 0#64 ∧
      (h0.cur_level = 0#64 → h0.trail_end.toNat < h'.trail_end.toNat)) ∧
    (h0.cur_level = 0#64 → h0.trail_end.toNat ≤ h'.trail_end.toNat) ∧
    (h0.cur_level = 0#64 → ∀ l < 2 * h0.cur_vars.toNat,
      vs0.values[l]?.getD 0#8 ≠ 0#8 → vs'.values[l]? = vs0.values[l]?) ∧
    (r = 1#64 → ∃ l < 2 * h'.cur_vars.toNat,
      vs'.values[l]?.getD 0#8 = 1#8 ∧
      (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8)) ∧
    (r = 2#64 → F0.Unsat) ∧ (r = 3#64 → oomW ≠ 0#64) := by
  let h' := sparseCollectOutHdr hM dst (BitVec.ofNat 64 pre_garb) fred' ni nr wlenW wuW oomW
  let vs' := ((((vsM.set .last_learned llL).set .arena arW).set .watch_vec wvecW).set
    .watch_stk wstkW).set .wsort wsortW
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hpg_lt64 : pre_garb < 2 ^ 64 := by have := hbM.arena_cap_lt; omega
  have hpg_tn : (BitVec.ofNat 64 pre_garb).toNat = pre_garb := Nat.mod_eq_of_lt hpg_lt64
  have hb' : DenseHdrBounds h' :=
    denseHdrBounds_of_frame hbM rfl rfl (by simp [h']; exact hdst_cap)
      (by simp [h']; exact hbW.hdr.wlen_le) (by simp [h']; exact hbM.trail_end_le)
      (by simp [h']; exact hbM.propagated_le)
  have hlen' : ArrLensOk h' sparseCollectArrs vs' :=
    arrLensOk_subset_congr_hdr rfl (List.Subset.refl _) hlenW
  have hll_wf : LastLearnedWf h'.arena_len.toNat vs'.arena vs'.last_learned :=
    lastLearnedWf_of_all_sentinel hll_all
  have hvs'_ar : vs'.arena = arW := rfl
  have hwat_m : ModeWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      h'.dense_mode vs'.arena vs'.watch_vec vs'.watch_stk := by
    have hdm : h'.dense_mode = 0#64 := hrelM.cf.dense_mode.trans hdm0
    unfold ModeWatchesInv; rw [ite_eq_left hdm]
    exact hwatW
  have hvs'_vals : vs'.values = (vsM.set .last_learned llL).values :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .values
  have hvs'_lvl : vs'.level = (vsM.set .last_learned llL).level :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .level
  have hvs'_tr : vs'.trail = (vsM.set .last_learned llL).trail :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .trail
  have hvs'_tp : vs'.trail_pos = (vsM.set .last_learned llL).trail_pos :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .trail_pos
  have hvs'_ft : vs'.frame_trail = (vsM.set .last_learned llL).frame_trail :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .frame_trail
  have hvs'_rsn : vs'.reason = (vsM.set .last_learned llL).reason :=
    arrVals_rewatch_get vsM llL arW wvecW wstkW wsortW .reason
  have hw' : CoreWitnessInv F0 F_cur h' vs' :=
    coreWitnessInv_sparse_upd hwEnd rfl rfl rfl rfl rfl
      hvs'_vals hvs'_lvl hvs'_tr hvs'_tp hvs'_ft
      (by change ArenaClausesInv F_cur hM.cur_vars.toNat dst.toNat arW; exact haW)
      (by rw [hvs'_ar]; exact hsrchW)
      hwat_m hvs'_rsn
      (fun idx hidx hne => by
        have hri := hwEnd.reason_inv idx hidx hne
        by_cases hlg :
            ((vsM.set .last_learned llL).reason[((vsM.set .last_learned llL).trail[idx]?.getD
              0#32).toNat / 2]?.getD 0xFFFFFFFF#32 &&& 0x80000000#32) = 0#32
        · rw [ite_eq_right (not_not.mpr hlg)] at hri ⊢
          rcases hri with ⟨href, hng, hmem⟩
          have hbase_ar : (vsM.set .last_learned llL).arena = vsM.arena := rfl
          rw [hbase_ar] at href hng hmem
          have href' : _ ∈ arenaClauseRefs arW dst.toNat := hpermW.1 ▸ href
          obtain ⟨_, hgb, hp⟩ := hpermW.2 _ href; rw [hvs'_ar]
          exact ⟨href', by rw [hgb]; exact hng, fun l hl => hmem l (hp.mem_iff.mp hl)⟩
        · rw [ite_eq_left hlg] at hri ⊢; exact hri)
      (fun idx hidx hne hlg => by
        have hm0 := hwEnd.reason_lit_mem idx hidx hne hlg
        have hri := hwEnd.reason_inv idx hidx hne
        rw [ite_eq_right (not_not.mpr hlg)] at hri
        have hbase_ar : (vsM.set .last_learned llL).arena = vsM.arena := rfl
        rw [hbase_ar] at hm0 hri; obtain ⟨_, _, hp⟩ := hpermW.2 _ hri.1; rw [hvs'_ar]
        exact hp.mem_iff.mpr hm0)
  have hbase_v := ArrVals.get_set_ne vsM (a := .last_learned) (b := .values) (by decide) llL
  have hbase_l := ArrVals.get_set_ne vsM (a := .last_learned) (b := .level) (by decide) llL
  have hbase_t := ArrVals.get_set_ne vsM (a := .last_learned) (b := .trail) (by decide) llL
  have hbase_tp := ArrVals.get_set_ne vsM (a := .last_learned) (b := .trail_pos) (by decide) llL
  have hdwl' : DenseWatchLargeOk h' vs' := fun _ => hwokW
  refine ⟨sparseCollectHdrFrame_of_sweep hrelM.cf, hb', hlen', fun a ha => ?_,
    by cases ok <;> cases new_unit <;> decide, hll_wf,
    by
      have hal' : h'.arena_len = dst := by cases hM; rfl
      have hfr' : h'.first_reducible = fred' := by cases hM; rfl
      change FirstReducibleOk h'.arena_len.toNat h'.first_reducible vs'.arena
      rw [hal', hfr', hvs'_ar]
      exact hfr_ok.imp id (fun hm => hpermW.1 ▸ hm),
    hw', hdwl',
    by rw [hvs'_ar]; exact arenaVarsNodup_of_perm_hdr hpermW hndM,
    by change (BitVec.ofNat 64 pre_garb).toNat ≤ dst.toNat; rwa [hpg_tn],
    fun huf h0c => by change BitVec.ofNat 64 pre_garb = 0#64; rw [hpg_0 huf h0c],
    hrelM.cl_le, fun hr => by
      cases hok : ok
      · rw [hok] at hr; simp only [Bool.false_eq_true, ↓reduceIte] at hr
        rcases hr with h | h <;> exact absurd h (by decide)
      · exact hok_t hok,
    fun hp0 => by
      obtain ⟨hnu, hcl_e, hv, hl, ht, htp, hte, hu⟩ := hposM hp0
      refine ⟨?_, ?_, hcl_e, (hvs'_vals.trans hbase_v).trans hv,
        (hvs'_lvl.trans hbase_l).trans hl, (hvs'_tr.trans hbase_t).trans ht,
        (hvs'_tp.trans hbase_tp).trans htp, hte, hu⟩
      · cases ok <;> simp only [hnu, Bool.false_eq_true, ↓reduceIte] <;> decide
      · cases ok <;> cases new_unit <;> decide,
    fun hr1 => by
      cases hok : ok <;> cases hnu : new_unit <;>
        simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr1 <;>
        first | exact absurd hr1 (by decide) | exact ⟨(hunitM hnu).1, (hunitM hnu).2.1⟩,
    hrelM.te_le,
    fun h0c l hl hne => by
      rw [hvs'_vals.trans hbase_v]; exact hrelM.vals_mono0 h0c l hl hne,
    fun hr1 => by
      cases hok : ok <;> cases hnu : new_unit <;>
        simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr1 <;>
        first | exact absurd hr1 (by decide) | (
          obtain ⟨_, _, l, hl_lt, hv1, hv0⟩ := hunitM hnu
          exact ⟨l, hl_lt, by rw [hvs'_vals.trans hbase_v]; exact hv1, hv0⟩),
    fun hr2 => by
      cases hok : ok <;> cases hnu : new_unit <;>
        simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr2 <;>
        exact absurd hr2 (by decide),
    fun hr3 => by
      cases hok : ok
      · rw [hok_f hok]; decide
      · cases hnu : new_unit <;>
          simp only [hok, hnu, Bool.false_eq_true, ↓reduceIte] at hr3 <;>
          exact absurd hr3 (by decide)⟩
  · change vs' a = vs0 a; dsimp only [vs']
    rw [ArrVals.get_set_ne _ (ne_of_not_mem_sparse .wsort ha) wsortW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .watch_stk ha) wstkW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .watch_vec ha) wvecW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .arena ha) arW,
      ArrVals.get_set_ne _ (ne_of_not_mem_sparse .last_learned ha) llL]
    exact hrelM.unw _ ha

private theorem sweep_preserve_watches {F_cur : List (List Nat)}
    {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals} {start : Nat} {dst : BitVec 64}
    {old_sz : BitVec 32}
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (harC_len : vsC.arena.length = h0.arena_cap.toNat)
    (hdst_cap : dst.toNat ≤ h0.arena_cap.toNat)
    (hrelL : SweepHdrRel h0 hL vs0 vsL) (hrelC_cf : CollectSweepHdrFrame h0 hC)
    (hcmpD_L : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS_L : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hpre_ar : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hcC_slices : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk dst.toNat F_cur hC.cur_vars.toNat dst.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l))
    (hwlp_eq : ∀ l < 2 * hC.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
        (watchSize vsC.watch_vec l) =
      Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l)) :
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena ∧
    (∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l))) := by
  have hpre_dst : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]? := fun i hi =>
    hpre_ar i (Or.inl (by omega))
  have ⟨hcmpD_C, _⟩ := compactRange_of_prefix_agree hcmpD_L
    (by rw [harL_len]; exact hdst_cap) (by rw [harC_len]; exact hdst_cap) hpre_dst
  have ⟨hcmpS_C, _⟩ := compactRange_of_prefix_agree hcmpS_L
    (by rw [harL_len]; omega) (by rw [harC_len]; omega) (fun i hi => hpre_dst i (by omega))
  have hltC : ∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l) := fun l hl => by
    have hwlp_lt : ∀ pr ∈ Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
        (watchSize vsC.watch_vec l), pr.2.toNat < start := fun pr hpr => by
      rw [hwlp_eq l hl] at hpr
      exact sc_wlp_lt_of_watchSliceLtOk
        (hltL l (by rw [hrelL.cf.cur_vars, ← hrelC_cf.cur_vars]; exact hl)) pr hpr
    have hsl_st := watchSliceLtOk_of_wlp_lt (hcC_slices l hl) hwlp_lt
    exact watchSliceLtOk_relocate (fun r hr _ =>
      (arenaClauseRefs_mono_prefix (by
          rw [hrelC_cf.arena_len]; exact hdst_al) hcmpD_C.arena r hr).1)
      (fun _ _ => rfl) hsl_st
  have hwokC : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l)) := by
    have h1 := sc_watchLargePairsOk_of_prefix hcmpS_L (Nat.le_refl _)
      (by rw [harL_len]; omega) (by rw [harC_len]; omega) (fun i hi => hpre_dst i (by omega)) hwokL
    intro l hl
    have h2 := h1 l hl
    rwa [← hwlp_eq l (by rw [hrelC_cf.cur_vars]; exact hl)] at h2
  exact ⟨hcmpD_C, hcmpS_C, hltC, hwokC⟩

private theorem binRsn_highbit_ne {b : BitVec 32} {r : Nat} (hr : r < 0x80000000) :
    (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32)).toNat ≠ r := by
  intro heq
  have h1 : (((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32) &&& 0x80000000#32) = 0#32 :=
    (bv32_lt_highbit_iff _).mp (by rw [heq]; exact hr)
  have h2 := congrArg (·.getLsbD 31) h1
  simp at h2

private theorem sweepFirstRed_upd_after_call {F_cur : List (List Nat)}
    {h0 hL hC : FullHdr} {vsL vsC : ArrVals} {start rwL tePre : Nat}
    {trlPre : List (BitVec 32)} {dst first_red : BitVec 64}
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (harC_len : vsC.arena.length = h0.arena_cap.toNat) (hdst_cap : dst.toNat ≤ h0.arena_cap.toNat)
    (hcmpD_L : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hpre_dst : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]?)
    (hclC_le : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL tePre
      trlPre vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hpos : 0 < hC.cur_level.toNat → vsC.values = vsL.values ∧
      ∀ (v r : Nat), r < dst.toNat → (vsC.reason[v]?.getD 0xFFFFFFFF#32).toNat = r →
        (vsL.reason[v]?.getD 0xFFFFFFFF#32).toNat = r) :
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL tePre
      trlPre vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red := by
  cases hfrL with
  | none heq => exact .none first_red heq
  | some hfr =>
    have hcmp_fr := (compactRange_of_prefix_agree hfr.2.2.1 (by rw [harL_len]; omega)
      (by rw [harC_len]; omega) (fun i hi => hpre_dst i (by omega))).1
    have hmv' := moveRangeChain_congr hfr.2.2.2.2.1 (fun i _ hi => hpre_dst i hi)
    have hrefs_eq := (compactRange_of_prefix_agree hcmpD_L (by rw [harL_len]; exact hdst_cap)
      (by rw [harC_len]; exact hdst_cap) hpre_dst).2.1
    refine .some first_red ⟨hfr.1, hfr.2.1, hcmp_fr, hfr.2.2.2.1, hmv', hrefs_eq ▸ hfr.2.2.2.2.2.1,
      fun hpC r hr idx hidx heq => ?_⟩
    have hpL : 0 < hL.cur_level.toNat := Nat.lt_of_lt_of_le hpC hclC_le
    obtain ⟨hv_eq, hrs_eq⟩ := hpos hpC
    have hrL : RefInChain vsL.arena first_red.toNat dst.toNat r :=
      refInChain_congr hr (fun i _ hi => (hpre_dst i hi).symm)
    have _ := refInChain_bounds hrL
    have heqL := hrs_eq ((trlPre[idx]?.getD 0#32).toNat / 2) r (by omega) heq
    obtain ⟨hmk_hdr, j, hj, hl_eq, hv1⟩ := hfr.2.2.2.2.2.2 hpL r hrL idx hidx heqL
    refine ⟨by rwa [hpre_dst r (by omega)], j, by rwa [hpre_dst (r + 2) (by omega)], ?_⟩
    rw [hpre_dst (r + 3 + j) (by omega)]
    exact ⟨hl_eq, by rwa [hv_eq]⟩

public theorem sweep_unit_or_sat_step {hp : BitVec 64} {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hPre hL hC : FullHdr} {vs0 vsPre vsL vsC : ArrVals} {R : Mem 64 → Prop}
    {start rwL : Nat} {src dst first_red nsrc st : BitVec 64} {old_sz : BitVec 32}
    {has_iar new_unit : Bool} {mC : Mem 64}
    (hwPre : CoreWitnessInv F0 F_cur hPre vsPre)
    (hpre_cv : hPre.cur_vars = h0.cur_vars) (hpre_al : hPre.arena_len = h0.arena_len)
    (hpre_cl : hPre.cur_level = h0.cur_level)
    (harPre_len : vsPre.arena.length = h0.arena_cap.toNat)
    (hst_dst : start ≤ dst.toNat) (hdst_src : dst.toNat ≤ src.toNat)
    (hsrc_fit : src.toNat + 3 + old_sz.toNat ≤ h0.arena_len.toNat)
    (hsrc_mem : src.toNat ∈ arenaClauseRefs vsPre.arena h0.arena_len.toNat)
    (hng_src : arenaClauseGarb vsPre.arena src.toNat = false)
    (hsz_src : arenaClauseSize vsPre.arena src.toNat = old_sz.toNat)
    (hnsrc_eq : nsrc.toNat = arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat)
    (hhas_iar : has_iar = true → first_red ≠ 0xFFFFFFFF#64)
    (hdm0 : h0.dense_mode = 0#64) (hnd0 : ArenaVarsNodup h0.arena_len.toNat vsPre.arena)
    (hstart_src : start ≤ src.toNat)
    (hpre_rsn_mk : 0 < hPre.cur_level.toNat → ∀ idx < hPre.trail_end.toNat,
      let v := (vsPre.trail[idx]?.getD 0#32).toNat / 2
      let rsn := vsPre.reason[v]?.getD 0xFFFFFFFF#32
      0 < (vsPre.level[v]?.getD 0#32).toNat → (rsn &&& 0x80000000#32) = 0#32 →
      start ≤ rsn.toNat → (arenaHdr vsPre.arena rsn.toNat &&& 0x00200000#32) ≠ 0#32)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrelL : SweepHdrRel h0 hL vs0 vsL) (hfrC_cf : CollectSweepHdrFrame hL hC)
    (hunwC : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a)
    (hllC : vsC.last_learned = vsL.last_learned)
    (hclC_le : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hteC_le : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ hC.trail_end.toNat)
    (hoomC : hC.oom = hL.oom)
    (hcC : SweepClauseCoreInv F0 F_cur dst.toNat hC vsC)
    (hcmpD_L : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS_L : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (htailL : ∀ i, src.toNat ≤ i → i < h0.arena_len.toNat → vsL.arena[i]? = vsPre.arena[i]?)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (hnu_rootL : new_unit = true → hL.cur_level = 0#64)
    (hrootL : hL.cur_level = 0#64 →
      new_unit = true → (h0.cur_level = 0#64 → h0.trail_end.toNat < hL.trail_end.toNat) ∧
        ∃ l < 2 * hL.cur_vars.toNat, vsL.values[l]?.getD 0#8 = 1#8 ∧
          (h0.cur_level = 0#64 → vs0.values[l]?.getD 0#8 = 0#8))
    (hposL : 0 < hL.cur_level.toNat → new_unit = false ∧ hL.cur_level = h0.cur_level ∧
      vsL.values = vs0.values ∧ vsL.level = vs0.level ∧ vsL.trail = vs0.trail ∧
      vsL.trail_pos = vs0.trail_pos ∧ hL.trail_end = h0.trail_end ∧ hL.unflushed = h0.unflushed ∧
      SweepReasonMapInv F_cur h0.cur_vars.toNat hPre.trail_end.toNat src.toNat dst.toNat
        vsPre.trail vsPre.reason vsPre.arena vsL.reason vsL.arena vsPre.level vsPre.values)
    (hpre_pos : 0 < h0.cur_level.toNat → vsPre.values = vs0.values ∧ vsPre.level = vs0.level ∧
      vsPre.trail = vs0.trail ∧ vsPre.trail_pos = vs0.trail_pos ∧ hPre.trail_end = h0.trail_end)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (hrsL_len : vsL.reason.length = h0.max_vars.toNat)
    (harC_len : vsC.arena.length = h0.arena_cap.toNat)
    (hpre_ar : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hwlp_eq : ∀ l < 2 * hC.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
        (watchSize vsC.watch_vec l) =
      Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l))
    (hst_cases : st = 1#64 ∨ st = 0xFFFFFFFF#64)
    (hst_1 : st = 1#64 → hC.cur_level = 0#64 ∧
      (hL.cur_level = 0#64 → hL.trail_end.toNat < hC.trail_end.toNat))
    (hvalC : hL.cur_level = 0#64 → ∀ l < 2 * hL.cur_vars.toNat,
      vsL.values[l]?.getD 0#8 ≠ 0#8 → vsC.values[l]? = vsL.values[l]?)
    (hst_1v : st = 1#64 → ∃ l < 2 * hC.cur_vars.toNat,
      vsC.values[l]?.getD 0#8 = 1#8 ∧
      (hL.cur_level = 0#64 → vsL.values[l]?.getD 0#8 = 0#8))
    (hst_pos : 0 < hC.cur_level.toNat →
      hC.cur_level = hL.cur_level ∧ vsC.values = vsL.values ∧ vsC.level = vsL.level ∧
      vsC.trail = vsL.trail ∧ vsC.trail_pos = vsL.trail_pos ∧
      vsC.frame_trail = vsL.frame_trail ∧ hC.trail_end = hL.trail_end ∧
      hC.unflushed = hL.unflushed ∧ st ≠ 1#64 ∧
      (st = 0xFFFFFFFF#64 →
        (vsC.reason = vsL.reason ∧
          ((vsL.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 ∨
            ∃ j < old_sz.toNat,
              let lit := vsL.arena[src.toNat + 3 + j]?.getD 0#32
              lit.toNat / 2 < hL.cur_vars.toNat ∧
              (vsL.level[lit.toNat / 2]?.getD 0#32).toNat = 0 ∧
              vsL.values[lit.toNat]?.getD 0#8 = 1#8)) ∨
        (let l0 := vsC.arena[dst.toNat + 3]?.getD 0#32
         let l1 := vsC.arena[dst.toNat + 4]?.getD 0#32
         let lits0 := ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat
         l0.toNat < 2 * hL.cur_vars.toNat ∧ l1.toNat < 2 * hL.cur_vars.toNat ∧
         List.Sublist [l0.toNat, l1.toNat] lits0 ∧ l0.toNat ∈ lits0 ∧ l1.toNat ∈ lits0 ∧
         (∀ l ∈ lits0, l = l0.toNat ∨ l = l1.toNat ∨
           (l < 2 * hL.cur_vars.toNat ∧ (vsL.level[l / 2]?.getD 0#32).toNat = 0 ∧
             vsL.values[l]?.getD 0#8 = 0xFF#8)) ∧
         (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat]) ∧
         vsC.reason =
           (if (vsL.arena[src.toNat]?.getD 0#32 &&& 0x00200000#32) = 0#32 then vsL.reason
            else if l0.toNat / 2 < hL.cur_vars.toNat ∧
                (vsL.reason[l0.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vsL.reason.set (l0.toNat / 2) ((l1 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else if l1.toNat / 2 < hL.cur_vars.toNat ∧
                (vsL.reason[l1.toNat / 2]?.getD 0xFFFFFFFF#32).toNat = src.toNat then
              vsL.reason.set (l1.toNat / 2) ((l0 &&& 0x7FFFFFFF#32) ||| 0x80000000#32)
            else vsL.reason))))
    (hmC : (Eq (hC.At hp) ⋆ ArrSet hC sparseCollectArrs vsC ⋆ R) mC) :
    let new_unit' := if st = 1#64 then true else new_unit
    SweepLoopInv hp F0 F_cur h0 hPre vs0 vsPre R start nsrc dst first_red has_iar false
      new_unit' mC := by
  have hdb : dimacsBound = 2 ^ 28 := rfl
  have hdst_al : dst.toNat ≤ h0.arena_len.toNat := by omega
  have hrelC := sweepHdrRel_of_sweep hrelL hfrC_cf hunwC
    (fun hpC => (hst_pos hpC).2.2.2.2.2.1) hllC hclC_le hteC_le hvalC hoomC
  have hcapC : hC.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hrelC.cf.cfg
  have hmvC : hC.max_vars = h0.max_vars := congrArg FullHdrCfg.max_vars hrelC.cf.cfg
  have hal_cap : h0.arena_len.toNat ≤ h0.arena_cap.toNat := by
    have := hbC.arena_len_le; rw [hcapC, hrelC.cf.arena_len] at this; exact this
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := by omega
  have hcap_lt0 : h0.arena_cap.toNat < 2 ^ 29 := by rw [← hcapC]; exact hbC.arena_cap_lt
  obtain ⟨hcmpD_C, hcmpS_C, hltC, hwokC⟩ := sweep_preserve_watches hst_dst hdst_al harL_len harC_len
    hdst_cap hrelL hrelC.cf hcmpD_L hcmpS_L hltL hwokL hpre_ar hcC.watch_slices hwlp_eq
  have hpre_dst : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]? := fun i hi =>
    hpre_ar i (Or.inl (by omega))
  have hst_inC : start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat := fun hlt => by
    have hcon := (compactRange_of_prefix_agree hcmpD_L (by rw [harL_len]; exact hdst_cap)
      (by rw [harC_len]; exact hdst_cap) hpre_dst).2.1
    rw [hcon]; exact hst_inL hlt
  have hnb := arenaNextOff_bounds (ar := vsPre.arena) (alen := h0.arena_len.toNat)
    (cref := src.toNat) (by omega)
  have htailC : ∀ i, nsrc.toNat ≤ i → i < h0.arena_len.toNat → vsC.arena[i]? = vsPre.arena[i]? :=
    fun i hi1 hi2 => by
      have har := hpre_ar i (Or.inr (by
        have h3 : src.toNat + 3 + old_sz.toNat ≤
            arenaNextOff vsPre.arena h0.arena_len.toNat src.toNat := by
          unfold arenaNextOff
          unfold arenaClauseSize at hsz_src
          rw [ite_eq_right (by omega), hsz_src, ite_eq_right (by omega)]
          split
          · exact (arenaSkipShrk_bounds (by omega)).1
          · exact Nat.le_refl (src.toNat + 3 + old_sz.toNat)
        omega))
      rw [har]; exact htailL i (by omega) hi2
  have hfrC : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL hPre.trail_end.toNat
      vsPre.trail vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red :=
    sweepFirstRed_upd_after_call harL_len harC_len hdst_cap hcmpD_L hpre_dst hclC_le hfrL
      fun hpC => by
        obtain ⟨_, hv, _, _, _, _, _, _, hne1, hsat⟩ := hst_pos hpC
        refine ⟨hv, fun v r hr heq => ?_⟩
        rcases hsat (hst_cases.resolve_left hne1) with ⟨hrs, _⟩ | ⟨_, _, _, _, _, _, _, hrs⟩
        · rwa [hrs] at heq
        · rw [hrs] at heq
          have hset_ne : ∀ {idx : Nat} {b : BitVec 32}, idx < hL.cur_vars.toNat →
              ((vsL.reason.set idx ((b &&& 0x7FFFFFFF#32) ||| 0x80000000#32))[v]?.getD
                0xFFFFFFFF#32).toNat = r →
              (vsL.reason[v]?.getD 0xFFFFFFFF#32).toNat = r := fun {idx b} hidx he => by
            by_cases hve : v = idx
            · have hlt : idx < vsL.reason.length := by
                have hcv_cl : hL.cur_vars.toNat ≤ vsL.reason.length := by
                  rw [hrsL_len, hrelL.cf.cur_vars, ← hrelC.cf.cur_vars, ← hmvC]
                  exact hbC.cur_vars_le
                omega
              rw [hve, List.getElem?_set_self hlt, Option.getD_some] at he
              exact absurd he (binRsn_highbit_ne (by omega))
            · rwa [List.getElem?_set_ne (Ne.symm hve)] at he
          split at heq
          · exact heq
          · split at heq
            · rename_i hc; exact hset_ne hc.1 heq
            · split at heq
              · rename_i hc; exact hset_ne hc.1 heq
              · exact heq
  refine ⟨hst_dst, Nat.le_trans hdst_src (Nat.le_trans (Nat.le_add_right _ 3)
      (by rw [hnsrc_eq]; exact hnb.1)),
    by rw [hnsrc_eq]; exact hnb.2,
    hhas_iar, fun h => absurd h (by decide), fun _ => by
      have hor := arenaClauseRefs_next_mem hwPre.arena (hpre_al ▸ hsrc_mem)
      rwa [hpre_al, ← hnsrc_eq] at hor,
    hC, vsC, rwL, hbC, hlenC, hrelC, hcmpD_C, hcmpS_C, hcC.watch_layout, hltC, hwokC,
    hst_inC, htailC, hfrC, fun h => absurd h (by decide), fun hcl0 => ?_, fun hnu => ?_,
    fun hpC => ?_, hmC⟩
  · refine ⟨?_, fun hnu => ?_⟩
    · have hdmC : hC.dense_mode = 0#64 := hrelC.cf.dense_mode.trans hdm0
      have hte_l : hC.trail_end.toNat ≤ vsC.trail.length := by
        have := hbC.trail_end_le; have := hbC.cur_vars_le
        have htl_l : vsC.trail.length = hC.max_vars.toNat := hlenC .trail (by decide)
        omega
      exact sweepClauseCoreInv_to_coreWitness hcl0 hdmC hcC hte_l dst.isLt
    · by_cases h1 : st = 1#64
      · refine ⟨fun h0c => ?_, ?_⟩
        · have hLc : hL.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
            have := hrelL.cl_le; rw [h0c] at this; simpa using this)
          exact Nat.lt_of_le_of_lt (hrelL.te_le h0c) ((hst_1 h1).2 hLc)
        · obtain ⟨l, hl_lt, hv1, hv0⟩ := hst_1v h1
          refine ⟨l, hl_lt, hv1, fun h0c => ?_⟩
          have hLc : hL.cur_level = 0#64 := BitVec.eq_of_toNat_eq (by
            have := hrelL.cl_le; rw [h0c] at this; simpa using this)
          have hvL0 : vsL.values[l]?.getD 0#8 = 0#8 := hv0 hLc
          exact Classical.byContradiction fun hne0 => by
            have hl0 : l < 2 * h0.cur_vars.toNat := by
              rw [← hrelC.cf.cur_vars]; exact hl_lt
            have hveq := hrelL.vals_mono0 h0c l hl0 hne0
            rw [hveq] at hvL0; exact hne0 hvL0
      · rw [ite_eq_right h1] at hnu
        have hLc := hnu_rootL hnu
        obtain ⟨hteL, l, hl_lt, hv1, hv0⟩ := hrootL hLc hnu
        refine ⟨fun h0c => Nat.lt_of_lt_of_le (hteL h0c) (hteC_le hLc), l,
          by rw [hfrC_cf.cur_vars]; exact hl_lt, ?_, hv0⟩
        rw [hvalC hLc l hl_lt (by rw [hv1]; decide)]; exact hv1
  · by_cases h1 : st = 1#64
    · exact (hst_1 h1).1
    · rw [ite_eq_right h1] at hnu
      have hLc := hnu_rootL hnu
      have hle := hclC_le; rw [hLc] at hle; exact BitVec.eq_of_toNat_eq (by simpa using hle)
  · have hpL : 0 < hL.cur_level.toNat := Nat.lt_of_lt_of_le hpC hclC_le
    have hp0 : 0 < h0.cur_level.toNat := Nat.lt_of_lt_of_le hpL hrelL.cl_le
    obtain ⟨hclC, hvC, hlC, htC, htpC, _, hteC, huC, hne1, hsat_fn⟩ := hst_pos hpC
    obtain ⟨hnuL, hclL, hvL, hlL, htL, htpL, hteL, huL, hrmL⟩ := hposL hpL
    obtain ⟨hpv, hpl, _, _, _⟩ := hpre_pos hp0
    have hcongrD := compactRange_of_prefix_agree hcmpD_L (by rw [harL_len]; exact hdst_cap)
      (by rw [harC_len]; exact hdst_cap) hpre_dst
    have hrmC_pre := hrmL.congr_prefix hcongrD.2.1 (fun r hr => hcongrD.2.2 r hr)
    have hrmk_cv := hpre_rsn_mk (by rw [hpre_cl]; exact hp0)
    have hsrc_lits_eq : ((vsL.arena.drop (src.toNat + 3)).take old_sz.toNat).map BitVec.toNat =
        arenaClauseLits vsPre.arena src.toNat := by
      unfold arenaClauseLits; rw [hsz_src]; congr 1
      refine List.ext_getElem (by
        simp only [List.length_take, List.length_drop, harL_len, harPre_len]) fun j hj1 _ => by
        have hj : j < old_sz.toNat := by
          simp only [List.length_take, List.length_drop, harL_len] at hj1
          exact Nat.lt_of_lt_of_le hj1 (Nat.min_le_left _ _)
        simp only [List.getElem_take, List.getElem_drop]
        have heq := htailL (src.toNat + 3 + j) (by omega) (by omega)
        rw [List.getElem?_eq_getElem (by rw [harL_len]; omega),
          List.getElem?_eq_getElem (by rw [harPre_len]; omega)] at heq
        exact Option.some.inj heq
    refine ⟨by rw [ite_eq_right hne1]; exact hnuL, hclC.trans hclL, hvC.trans hvL, hlC.trans hlL,
      htC.trans htL, htpC.trans htpL, hteC.trans hteL, huC.trans huL, ?_⟩
    rcases hsat_fn (hst_cases.resolve_left hne1) with
        ⟨hrs_eq, hsat⟩ | ⟨hl0, hl1, hsub, _, _, hdrop, hent, hrs_eq⟩
    · rw [hrs_eq, ← hpre_cv, hnsrc_eq, ← hpre_al]
      exact SweepReasonMapInv.skip_sat hwPre (hpre_al ▸ hsrc_mem) rfl
        (fun idx hidx => hrmk_cv idx hidx) hstart_src hsz_src
        (by rw [hpre_al]; exact hsrc_fit) (by rw [hpre_al, harPre_len]; exact hal_cap)
        (by
          rcases hsat with hm0 | ⟨j, hj, hl_cv, hl_lv, hl_va⟩
          · left; have he := htailL src.toNat (Nat.le_refl _) (by omega); rwa [← he]
          · right; refine ⟨j, hj, ?_, ?_, ?_⟩
            · rw [htailL (src.toNat + 3 + j) (by omega) (by omega)] at hl_cv
              rw [hpre_cv, ← hrelL.cf.cur_vars]; exact hl_cv
            · rw [htailL (src.toNat + 3 + j) (by omega) (by omega), hlL, ← hpl] at hl_lv
              exact hl_lv
            · rw [htailL (src.toNat + 3 + j) (by omega) (by omega), hvL, ← hpv] at hl_va
              exact hl_va)
        (by rw [hpre_cv]; exact hrmC_pre)
    · rw [← hpre_cv, hnsrc_eq, ← hpre_al]
      exact SweepReasonMapInv.bin_fold (rsnsL := vsL.reason) (rsns' := vsC.reason)
        hwPre (hpre_al ▸ hnd0) (hpre_al ▸ hsrc_mem) hng_src rfl (by omega)
        hstart_src hdst_src hrmk_cv
        (by rw [hpre_cv, ← hrelL.cf.cur_vars]; exact hl0)
        (by rw [hpre_cv, ← hrelL.cf.cur_vars]; exact hl1)
        (by have h1 := hbC.cur_vars_le; have _ := hbC.max_vars_lt
            rw [hrelC.cf.cur_vars, ← hpre_cv] at h1; omega)
        (by rw [hpre_cv, hrsL_len, ← hmvC, ← hrelC.cf.cur_vars]; exact hbC.cur_vars_le)
        (by rwa [← hsrc_lits_eq])
        (fun l hl => by
          rcases hdrop l (hsrc_lits_eq ▸ hl) with rfl | rfl | ⟨h1, h2, h3⟩
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨by rwa [hpre_cv, ← hrelL.cf.cur_vars],
              by rw [hpl, ← hlL]; exact h2, by rw [hpv, ← hvL]; exact h3⟩))
        hent
        (by
          rw [hrs_eq]
          have h0_ar : vsPre.arena[src.toNat]? = vsL.arena[src.toNat]? :=
            (htailL src.toNat (Nat.le_refl _) (by omega)).symm
          have h0_cv : hPre.cur_vars = hL.cur_vars := hpre_cv.trans hrelL.cf.cur_vars.symm
          simp only [h0_ar, h0_cv])
        (by rw [hpre_cv]; exact hrmC_pre)

public theorem sweep_early_unsat_oom_facts {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 hL hC : FullHdr} {vs0 vsL vsC : ArrVals}
    {start rwL te0 : Nat} {trl0 : List (BitVec 32)} {dst first_red : BitVec 64}
    {old_sz : BitVec 32}
    (hst_dst : start ≤ dst.toNat) (hdst_al : dst.toNat ≤ h0.arena_len.toNat)
    (hdm0 : h0.dense_mode = 0#64)
    (hbC : DenseHdrBounds hC) (hlenC : ArrLensOk hC sparseCollectArrs vsC)
    (hrelL : SweepHdrRel h0 hL vs0 vsL) (hfrC_cf : CollectSweepHdrFrame hL hC)
    (hunwC : ∀ a, a ∉ sparseCollectArrs → vsC a = vsL a)
    (hllC : vsC.last_learned = vsL.last_learned)
    (hclC_le : hC.cur_level.toNat ≤ hL.cur_level.toNat)
    (hteC_le : hL.cur_level = 0#64 → hL.trail_end.toNat ≤ hC.trail_end.toNat)
    (hvalC : hL.cur_level = 0#64 → ∀ l < 2 * hL.cur_vars.toNat,
      vsL.values[l]?.getD 0#8 ≠ 0#8 → vsC.values[l]? = vsL.values[l]?)
    (hcC : SweepClauseCoreInv F0 F_cur dst.toNat hC vsC)
    (hcmpD_L : CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsL.arena)
    (hcmpS_L : CompactRangeOk F_cur h0.cur_vars.toNat start start vsL.arena)
    (hltL : ∀ l < 2 * hL.cur_vars.toNat,
      WatchSliceLtOk start F_cur hL.cur_vars.toNat hL.arena_len.toNat vsL.arena vsL.watch_stk l
        (watchOff vsL.watch_vec l) (watchSize vsL.watch_vec l))
    (hwokL : ∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsL.arena start) vsL.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
          (watchSize vsL.watch_vec l)))
    (hst_inL : start < dst.toNat → start ∈ arenaClauseRefs vsL.arena dst.toNat)
    (hfrL : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL te0
      trl0 vsL.reason vsL.arena vsL.values hL.cur_level.toNat first_red)
    (harL_len : vsL.arena.length = h0.arena_cap.toNat)
    (harC_len : vsC.arena.length = h0.arena_cap.toNat)
    (hpre_ar : ∀ i, i < dst.toNat + 3 ∨ dst.toNat + 3 + old_sz.toNat ≤ i →
      vsC.arena[i]? = vsL.arena[i]?)
    (hwlp_eq : ∀ l < 2 * hC.cur_vars.toNat,
      Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
        (watchSize vsC.watch_vec l) =
      Arena.arenaWatchLargePairs vsL.watch_stk (watchOff vsL.watch_vec l)
        (watchSize vsL.watch_vec l))
    (hcl0 : hC.cur_level = 0#64) :
    SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start dst.toNat vsC.arena ∧
    CompactRangeOk F_cur h0.cur_vars.toNat start start vsC.arena ∧
    (∀ l < 2 * hC.cur_vars.toNat,
      WatchSliceLtOk start F_cur hC.cur_vars.toNat hC.arena_len.toNat vsC.arena vsC.watch_stk l
        (watchOff vsC.watch_vec l) (watchSize vsC.watch_vec l)) ∧
    (∀ l < 2 * h0.cur_vars.toNat,
      Arena.arenaWatchLargePairsOk (arenaClauseRefs vsC.arena start) vsC.arena h0.oom
        h0.cur_vars.toNat l
        (Arena.arenaWatchLargePairs vsC.watch_stk (watchOff vsC.watch_vec l)
          (watchSize vsC.watch_vec l))) ∧
    (start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat) ∧
    SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL te0
      trl0 vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red ∧
    CoreWitnessInv F0 F_cur (hC.set_arena_len (BitVec.ofNat 64 dst.toNat)) vsC := by
  have hcfC : CollectSweepHdrFrame h0 hC := collectSweepHdrFrame_trans hrelL.cf hfrC_cf
  have hcapC : hC.arena_cap = h0.arena_cap := congrArg FullHdrCfg.arena_cap hcfC.cfg
  have hdst_cap : dst.toNat ≤ h0.arena_cap.toNat := by
    have := hbC.arena_len_le; rw [hcapC, hcfC.arena_len] at this; omega
  have hrelC_oom : SweepHdrRel h0 (hC.set_oom h0.oom) vs0 vsC :=
    sweepHdrRel_of_sweep hrelL
      (collectSweepHdrFrame_trans hfrC_cf (collectSweepHdrFrame_set_oom hC h0.oom))
      hunwC (fun hp => by change 0 < hC.cur_level.toNat at hp; rw [hcl0] at hp; simp at hp)
      hllC (by change hC.cur_level.toNat ≤ _; exact hclC_le)
      (by change _ → _ ≤ hC.trail_end.toNat; exact hteC_le)
      (by change _ → ∀ l < _, _ → vsC.values[l]? = _; exact hvalC)
      (by change h0.oom = hL.oom; exact hrelL.oom_eq.symm)
  obtain ⟨hcmpD_C, hcmpS_C, hltC, hwokC⟩ := sweep_preserve_watches hst_dst hdst_al harL_len harC_len
    hdst_cap hrelL hcfC hcmpD_L hcmpS_L hltL hwokL hpre_ar hcC.watch_slices hwlp_eq
  have hpre_dst : ∀ i < dst.toNat, vsC.arena[i]? = vsL.arena[i]? := fun i hi =>
    hpre_ar i (Or.inl (by omega))
  have hst_inC : start < dst.toNat → start ∈ arenaClauseRefs vsC.arena dst.toNat := fun hlt => by
    have hcon := (compactRange_of_prefix_agree hcmpD_L (by rw [harL_len]; exact hdst_cap)
      (by rw [harC_len]; exact hdst_cap) hpre_dst).2.1
    rw [hcon]; exact hst_inL hlt
  have hfrC : SweepFirstRedOk F_cur h0.cur_vars.toNat start dst.toNat rwL te0
      trl0 vsC.reason vsC.arena vsC.values hC.cur_level.toNat first_red :=
    sweepFirstRed_upd_after_call harL_len harC_len hdst_cap hcmpD_L hpre_dst hclC_le hfrL
      fun hpC => by rw [hcl0] at hpC; simp at hpC
  have hte_l : hC.trail_end.toNat ≤ vsC.trail.length := by
    have := hbC.trail_end_le; have := hbC.cur_vars_le
    have htl_l : vsC.trail.length = hC.max_vars.toNat := hlenC .trail (by decide)
    omega
  have hw0 := sweepClauseCoreInv_to_coreWitness hcl0 (hcfC.dense_mode.trans hdm0) hcC hte_l dst.isLt
  exact ⟨hrelC_oom, hcmpD_C, hcmpS_C, hltC, hwokC, hst_inC, hfrC, hw0⟩

end LeanQbe.T.Examples.Kissat.Proofs.Collect
