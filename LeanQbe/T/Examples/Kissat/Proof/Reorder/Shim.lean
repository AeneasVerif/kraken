/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proof.Arena.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Bump.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Float64.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Heap.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Reorder.Spec
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridge
public import LeanQbe.T.Examples.Kissat.Proof.Spec.LegacyBridgeArrSet
public import LeanQbe.T.Examples.Kissat.Spec.Reorder
public import LeanQbe.T.Examples.Kissat.Src.Reorder
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proof.Lib.ContractLemmas
import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena
import LeanQbe.T.Examples.Kissat.Proof.Spec.Contracts
import LeanQbe.T.Examples.Kissat.Proofs.Reorder
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.MemLemmas

/-!
# Legacy `FullMem` Bridge & Certificate Shim for `Proof.Reorder.Cert` (`Proof.Reorder.Shim`)

Bridges the legacy `Proof.Reorder.Spec` contracts (`siftSpec`, `queueSpec`, `reorderSpec`) and
legacy callee `Bump.Spec.rescaleSpec` onto the canonical `FrameCalc` proofs in
`Proofs.Reorder.*`, retiring `Proof/Reorder/{Wp0,Wp1,Wp2,WpMem}.lean`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proof.Reorder.Shim

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Float64
open LeanQbe.T.Examples.Kissat.Spec.Heap
open LeanQbe.T.Examples.Kissat.Spec.Reorder
open LeanQbe.T.Examples.Kissat.Proofs.Reorder
open LeanQbe.T.Examples.Kissat.Proof.Lib
open LeanQbe.T.Examples.Kissat.Proof.Spec
open LeanQbe.T.Examples.Kissat.Proof.LegacyBridge

/-! ## 1. Pure Header / State / `FullMem` Bridge Lemmas -/

private theorem ofNat64_toNat_of_lt {n : Nat} (h : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).toNat = n := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem reorderHdrPres_symm {h1 h2 : FullHdr} (hp : ReorderHdrPres h1 h2) :
    ReorderHdrPres h2 h1 := by
  rcases hp with ⟨a, b, c, d, e, f, rfl⟩
  refine ⟨h1.scinc, h1.q_first, h1.q_last, h1.q_search_idx, h1.q_cur_stamp,
    h1.q_search_stamp, ?_⟩
  cases h1; rfl

/-- Update only the `6` scratch header words and `9` mutable scratch arrays of `s0`. -/
private def mkReorderState (s0 : FullState) (h : FullHdr) (vs : ArrVals) : FullState :=
  { core := s0.core
    scratch := { s0.scratch with
      scinc := h.scinc
      q_first := h.q_first
      q_last := h.q_last
      q_search_idx := h.q_search_idx
      q_cur_stamp := h.q_cur_stamp
      q_search_stamp := h.q_search_stamp
      wsort := vs.wsort
      q_prev := vs.q_prev
      q_next := vs.q_next
      q_stamp := vs.q_stamp
      tarjan_mark := vs.tarjan_mark
      tarjan_reach := vs.tarjan_reach
      score := vs.score
      heap := vs.heap
      pos := vs.pos } }

private theorem mkReorderState_toFullHdr {c : FullCfg} {s0 : FullState} {h : FullHdr}
    {vs : ArrVals} (hhp : ReorderHdrPres (toFullHdr c s0) h) :
    toFullHdr c (mkReorderState s0 h vs) = h := by
  rcases hhp with ⟨a, b, d, e, f, g, rfl⟩
  rcases s0 with ⟨kc, ⟨⟩⟩
  unfold mkReorderState toFullHdr
    FullHdr.set_q_search_stamp FullHdr.set_q_cur_stamp FullHdr.set_q_search_idx
    FullHdr.set_q_last FullHdr.set_q_first FullHdr.set_scinc
  rfl

private theorem mkReorderState_lengthsOk {c : FullCfg} {s0 : FullState} {h : FullHdr}
    {vs : ArrVals} (hlen : s0.LengthsOk c) (hpres : ReorderArrsPres (toArrVals s0) vs) :
    (mkReorderState s0 h vs).LengthsOk c := by
  refine ⟨hlen.core_ok, ?_⟩
  rcases hlen.scratch_ok with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
    hpres.heap_len.trans ‹_›, hpres.pos_len.trans ‹_›, by assumption,
    hpres.q_prev_len.trans ‹_›, hpres.q_next_len.trans ‹_›, hpres.q_stamp_len.trans ‹_›,
    hpres.wsort_len.trans ‹_›, by assumption, by assumption,
    hpres.tmk_len.trans ‹_›, hpres.trc_len.trans ‹_›, hpres.score_len.trans ‹_›,
    by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption⟩

private theorem mkReorderState_arrSet_reorder {s0 : FullState} {h : FullHdr}
    {vs : ArrVals} (hpres : ReorderArrsPres (toArrVals s0) vs) :
    ArrSet h reorderArrs (toArrVals (mkReorderState s0 h vs)) = ArrSet h reorderArrs vs := by
  apply ArrSet.congr_vals
  intro a ha
  simp only [reorderArrs, reorderReadArrs, reorderMutArrs, List.cons_append, List.nil_append,
    List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hpres.values_eq.symm
  · exact hpres.flags_eq.symm
  · exact hpres.arena_eq.symm
  · exact hpres.watch_vec_eq.symm
  · exact hpres.watch_stk_eq.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

private theorem mkReorderState_arrSet_outside {c : FullCfg} {s0 : FullState} {h : FullHdr}
    {vs : ArrVals} (hhp : ReorderHdrPres (toFullHdr c s0) h) :
    ArrSet h (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals (mkReorderState s0 h vs)) =
      ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals s0) := by
  rw [ArrSet.congr_hdr (reorderHdrPres_cfgEq (reorderHdrPres_symm hhp))]
  apply ArrSet.congr_vals
  intro a ha
  rw [List.mem_filter] at ha
  have hnot : a ∉ reorderArrs := by simpa using ha.2
  cases a <;> first | (exfalso; exact hnot (by decide)) | rfl

private theorem reorderOk_of_legacy {c : FullCfg} {s : FullState} (hlen : s.LengthsOk c) :
    ReorderOk (toFullHdr c s) (toArrVals s) := by
  have hm := c.hmaxv; have ha := c.harena; have hw := c.hwcap
  unfold Ref.dimacsBound at hm ha hw
  have hcv_le := hlen.core_ok.cur_vars_le
  have hal_le := hlen.core_ok.arena_len_le
  have hwl_le := hlen.core_ok.wlen_le
  have hcv_eq : (toFullHdr c s).cur_vars.toNat = s.core.cur_vars :=
    ofNat64_toNat_of_lt (by omega)
  have hal_eq : (toFullHdr c s).arena_len.toNat = s.core.arena_len :=
    ofNat64_toNat_of_lt (by omega)
  have hac_eq : (toFullHdr c s).arena_cap.toNat = c.arena_cap :=
    ofNat64_toNat_of_lt (by omega)
  have hwl_eq : (toFullHdr c s).wlen.toNat = s.core.wlen :=
    ofNat64_toNat_of_lt (by omega)
  have hvals := hlen.core_ok.vals_len
  have hflags := hlen.core_ok.flags_len
  have harena := hlen.core_ok.arena_len_arr
  have hwvec := hlen.core_ok.wvec_len
  have hwstk := hlen.core_ok.wstk_len_arr
  have hws := hlen.scratch_ok.wsort_len
  have hqp := hlen.scratch_ok.q_prev_len
  have hqn := hlen.scratch_ok.q_next_len
  have hqs := hlen.scratch_ok.q_stamp_len
  have htmk := hlen.scratch_ok.tarjan_mark_len
  have htrc := hlen.scratch_ok.tarjan_reach_len
  have hsc := hlen.scratch_ok.score_len
  have hhp := hlen.scratch_ok.heap_len_arr
  have hps := hlen.scratch_ok.pos_len
  exact
    { cur_vars_lt := by omega
      arena_len_lt := by omega
      wlen_lt := by omega
      vals_len := by dsimp [toArrVals]; omega
      flags_len := by dsimp [toArrVals]; omega
      arena_ok := ⟨by omega, by dsimp [toArrVals]; omega, by omega⟩
      wvec_len := by dsimp [toArrVals]; omega
      wstk_len := by dsimp [toArrVals]; omega
      wsort_len := by dsimp [toArrVals]; omega
      q_prev_len := by dsimp [toArrVals]; omega
      q_next_len := by dsimp [toArrVals]; omega
      q_stamp_len := by dsimp [toArrVals]; omega
      tmk_even := by dsimp [toArrVals]; omega
      tmk_len := by dsimp [toArrVals]; omega
      trc_even := by dsimp [toArrVals]; omega
      trc_len := by dsimp [toArrVals]; omega
      score_len := by dsimp [toArrVals]; omega
      heap_len := by dsimp [toArrVals]; omega
      pos_len := by dsimp [toArrVals]; omega }

/-- The `27`-array legacy hole plus header/address guard, invariant under `ReorderHdrPres`. -/
private def reorderHoleFrame (c : FullCfg) (s0 : FullState) : ReorderExtraFrame :=
  fun hp h m =>
    (hp = c.hdr ∧ ReorderHdrPres (toFullHdr c s0) h) ∧
    (ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals s0) ⋆
      c.pad) m

private theorem reorderHoleFrame_hdrPres (c : FullCfg) (s0 : FullState) :
    ∀ hp h1 h2, ReorderHdrPres h1 h2 →
      reorderHoleFrame c s0 hp h1 = reorderHoleFrame c s0 hp h2 := by
  intro hp h1 h2 h12
  funext m
  unfold reorderHoleFrame
  exact propext
    ⟨fun ⟨⟨he, hp1⟩, hm⟩ => ⟨⟨he, reorderHdrPres_trans hp1 h12⟩, hm⟩,
     fun ⟨⟨he, hp2⟩, hm⟩ => ⟨⟨he, reorderHdrPres_trans hp2 (reorderHdrPres_symm h12)⟩, hm⟩⟩

private theorem reorderHoleFrame_sep {c : FullCfg} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {P R : Mem 64 → Prop} {m : Mem 64} :
    (P ⋆ reorderHoleFrame c s0 hp h ⋆ R) m ↔
      (hp = c.hdr ∧ ReorderHdrPres (toFullHdr c s0) h) ∧
      ((ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ reorderArrs))
        (toArrVals s0) ⋆ c.pad) ⋆ (R ⋆ P)) m := by
  unfold reorderHoleFrame
  rw [sep_assoc, sep_comm P, sep_assoc, sep_pure_l]

private theorem fullMem_to_reorderFrame {c : FullCfg} {s0 : FullState} {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (FullMem c s0 ⋆ R) m) :
    (ReorderMem c.hdr (toFullHdr c s0) (toArrVals s0) ⋆
      reorderHoleFrame c s0 c.hdr (toFullHdr c s0) ⋆ R) m := by
  rw [fullMem_carve_arrSet c s0 reorderArrs reorderArrs_nodup] at hm
  rw [reorderHoleFrame_sep]
  refine ⟨⟨rfl, reorderHdrPres_refl _⟩, ?_⟩
  dsimp only [ReorderMem]
  framecalc using hm

private theorem fullMem_of_reorderFrame {c : FullCfg} {s0 : FullState}
    {hp : BitVec 64} {h : FullHdr} {vs : ArrVals} {R : Mem 64 → Prop} {m : Mem 64}
    (hpres : ReorderArrsPres (toArrVals s0) vs)
    (hm : (ReorderMem hp h vs ⋆ reorderHoleFrame c s0 hp h ⋆ R) m) :
    hp = c.hdr ∧ ReorderHdrPres (toFullHdr c s0) h ∧
      (FullMem c (mkReorderState s0 h vs) ⋆ R) m := by
  rw [reorderHoleFrame_sep] at hm
  rcases hm with ⟨⟨rfl, hhp⟩, hm2⟩
  refine ⟨rfl, hhp, ?_⟩
  rw [fullMem_carve_arrSet c (mkReorderState s0 h vs) reorderArrs reorderArrs_nodup,
    mkReorderState_toFullHdr hhp, mkReorderState_arrSet_reorder hpres,
    mkReorderState_arrSet_outside hhp]
  dsimp only [ReorderMem] at hm2
  framecalc using hm2

/-- Legacy `Proof.Reorder.Spec.ReorderMem c s wl wr` is literally `FullMem` with
`tarjan_mark`/`tarjan_reach` unpacked from `wl`/`wr`. -/
private theorem legacyReorderMem_eq_fullMem (c : FullCfg) (s : FullState)
    (wl wr : Proof.Reorder.Spec.Arr64 c.max_vars) :
    Proof.Reorder.Spec.ReorderMem c s wl wr =
      FullMem c { s with scratch := { s.scratch with
        tarjan_mark := unpackPairs32 wl.1, tarjan_reach := unpackPairs32 wr.1 } } := by
  unfold Proof.Reorder.Spec.ReorderMem FullMem FullScratchArrays FullScrWksArrs
  rw [← array64_eq_array_i32_unpack c.pTarjanMark wl.1,
      ← array64_eq_array_i32_unpack c.pTarjanReach wr.1]
  rfl

private theorem unpackPairs32_lengthsOk {c : FullCfg} {s : FullState}
    (hlen : s.LengthsOk c) (wl wr : Proof.Reorder.Spec.Arr64 c.max_vars) :
    ({ s with scratch := { s.scratch with
      tarjan_mark := unpackPairs32 wl.1, tarjan_reach := unpackPairs32 wr.1 } } :
      FullState).LengthsOk c := by
  refine ⟨hlen.core_ok, ?_⟩
  rcases hlen.scratch_ok with
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩
  exact ⟨by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption,
    by rw [unpackPairs32_length, wl.2], by rw [unpackPairs32_length, wr.2],
    by assumption, by assumption, by assumption, by assumption, by assumption,
    by assumption, by assumption, by assumption⟩

private theorem packPairs64_unpackPairs32_self (xs : List (BitVec 64)) :
    packPairs64 (unpackPairs32 xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [unpackPairs32, packPairs64, ih]
    congr 1; apply BitVec.eq_of_getElem_eq; intro k hk
    by_cases h32 : k < 32
    · simp [hk, h32]
    · simp [hk, h32, show k - 32 < 32 by omega, show 32 + (k - 32) = k by omega]

/-! ## 2. Legacy `siftSpec` Refinement & Callee Adapters -/

/-- Refinement from legacy `Proof.Reorder.Spec.siftSpec` to canonical `reorderSiftSpec`. -/
public theorem siftSpec_legacy_le :
    Proof.Reorder.Spec.siftSpec.Le Spec.Reorder.reorderSiftSpec := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X ⟨w, R, ⟨rfl, hlen, hwb⟩, hm, hQ⟩
  let su : FullState := { w.s with scratch := { w.s.scratch with
    tarjan_mark := unpackPairs32 w.wl.1, tarjan_reach := unpackPairs32 w.wr.1 } }
  have hsu_len : su.LengthsOk w.c := unpackPairs32_lengthsOk hlen w.wl w.wr
  have hm_full : (FullMem w.c su ⋆ R) m := by
    dsimp only at hm
    rw [legacyReorderMem_eq_fullMem w.c w.s w.wl w.wr] at hm
    exact hm
  have hm_carve : (ReorderMem w.c.hdr (toFullHdr w.c su) (toArrVals su) ⋆
      reorderHoleFrame w.c su w.c.hdr (toFullHdr w.c su) ⋆ R) m :=
    fullMem_to_reorderFrame hm_full
  have hok_su : ReorderOk (toFullHdr w.c su) (toArrVals su) := reorderOk_of_legacy hsu_len
  have hm_flat : (ReorderFlatMem w.c.hdr (toFullHdr w.c su) (toArrVals su).values
      (toArrVals su).flags (toArrVals su).arena (toArrVals su).watch_vec
      (toArrVals su).watch_stk (toArrVals su).wsort (toArrVals su).q_prev
      (toArrVals su).q_next (toArrVals su).q_stamp
      (packPairs64 (unpackPairs32 w.wl.1)) (packPairs64 (unpackPairs32 w.wr.1))
      (toArrVals su).score (toArrVals su).heap (toArrVals su).pos ⋆
      reorderHoleFrame w.c su w.c.hdr (toFullHdr w.c su) ⋆ R) m := by
    rw [sep_assoc] at hm_carve
    have hf := reorderMem_to_flat hok_su.tmk_even hok_su.trc_even hm_carve
    rw [← sep_assoc] at hf; exact hf
  rw [packPairs64_unpackPairs32_self, packPairs64_unpackPairs32_self] at hm_flat
  have hcv_eq : (toFullHdr w.c su).cur_vars.toNat = w.s.core.cur_vars := by
    have hm' := w.c.hmaxv; unfold Ref.dimacsBound at hm'
    have hcv := hlen.core_ok.cur_vars_le
    dsimp [toFullHdr, su]
    exact ofNat64_toNat_of_lt (by omega)
  have hsok : SiftOk (toFullHdr w.c su) w.s.scratch.wsort w.wl.1 w.s.scratch.q_stamp := by
    have hcv := hok_su.cur_vars_lt
    have hws := hlen.scratch_ok.wsort_len
    have hqs := hlen.scratch_ok.q_stamp_len
    have hcv_le := hlen.core_ok.cur_vars_le
    exact ⟨by omega, by omega, by rw [w.wl.2]; omega, by omega⟩
  have hwb' : Spec.Reorder.WsortBounded w.s.scratch.wsort n.toNat
      (toFullHdr w.c su).cur_vars.toNat := by
    rw [hcv_eq]; exact hwb
  dsimp only [ReorderFlatMem] at hm_flat
  refine ⟨toFullHdr w.c su, w.s.scratch.wsort, w.wl.1, w.s.scratch.q_stamp,
    array (t := i8) (toFullHdr w.c su).values (toArrVals su).values ⋆
    array (t := i32) (toFullHdr w.c su).flags (toArrVals su).flags ⋆
    array (t := i32) (toFullHdr w.c su).arena (toArrVals su).arena ⋆
    array (t := i32) (toFullHdr w.c su).watch_vec (toArrVals su).watch_vec ⋆
    array (t := i32) (toFullHdr w.c su).watch_stk (toArrVals su).watch_stk ⋆
    array (t := i32) (toFullHdr w.c su).q_prev (toArrVals su).q_prev ⋆
    array (t := i32) (toFullHdr w.c su).q_next (toArrVals su).q_next ⋆
    array64 (toFullHdr w.c su).tarjan_reach w.wr.1 ⋆
    array64 (toFullHdr w.c su).score (toArrVals su).score ⋆
    array (t := i32) (toFullHdr w.c su).heap (toArrVals su).heap ⋆
    array (t := i32) (toFullHdr w.c su).pos (toArrVals su).pos ⋆
    reorderHoleFrame w.c su w.c.hdr (toFullHdr w.c su) ⋆ R,
    hsok, hwb', by dsimp only [SiftMem]; framecalc using hm_flat,
    fun ws' m' hlen' hwb_out hpres' hm' => ?_⟩
  dsimp only [SiftMem] at hm'
  have hm_flat' : (ReorderFlatMem w.c.hdr (toFullHdr w.c su) (toArrVals su).values
      (toArrVals su).flags (toArrVals su).arena (toArrVals su).watch_vec
      (toArrVals su).watch_stk ws' (toArrVals su).q_prev
      (toArrVals su).q_next (toArrVals su).q_stamp w.wl.1 w.wr.1
      (toArrVals su).score (toArrVals su).heap (toArrVals su).pos ⋆
      reorderHoleFrame w.c su w.c.hdr (toFullHdr w.c su) ⋆ R) m' := by
    dsimp only [ReorderFlatMem]; framecalc using hm'
  have hm_mem' : (ReorderMem w.c.hdr (toFullHdr w.c su)
      (mkReorderArrVals (toArrVals su) ws' (toArrVals su).q_prev (toArrVals su).q_next
        (toArrVals su).q_stamp w.wl.1 w.wr.1 (toArrVals su).score (toArrVals su).heap
        (toArrVals su).pos) ⋆
      reorderHoleFrame w.c su w.c.hdr (toFullHdr w.c su) ⋆ R) m' := by
    rw [sep_assoc]
    exact reorderMem_of_flat (by rw [← sep_assoc]; exact hm_flat')
  have hap : ReorderArrsPres (toArrVals su)
      (mkReorderArrVals (toArrVals su) ws' (toArrVals su).q_prev (toArrVals su).q_next
        (toArrVals su).q_stamp w.wl.1 w.wr.1 (toArrVals su).score (toArrVals su).heap
        (toArrVals su).pos) :=
    ⟨rfl, rfl, rfl, rfl, rfl, hlen', rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, _, hm_full'⟩ := fullMem_of_reorderFrame hap hm_mem'
  have hst_eq : mkReorderState su (toFullHdr w.c su)
      (mkReorderArrVals (toArrVals su) ws' (toArrVals su).q_prev (toArrVals su).q_next
        (toArrVals su).q_stamp w.wl.1 w.wr.1 (toArrVals su).score (toArrVals su).heap
        (toArrVals su).pos) =
      { w.s with scratch := { w.s.scratch with
        wsort := ws', tarjan_mark := unpackPairs32 w.wl.1,
        tarjan_reach := unpackPairs32 w.wr.1 } } := by
    rcases w with ⟨c, ⟨kc, sc⟩, wl, wr⟩; cases sc; rfl
  rw [hst_eq, ← legacyReorderMem_eq_fullMem w.c
    { w.s with scratch := { w.s.scratch with wsort := ws' } } w.wl w.wr] at hm_full'
  exact hQ () ws' m' ⟨hlen', by rw [← hcv_eq]; exact hwb_out, hpres'⟩ hm_full'

private theorem adapt_rescale {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hlen0 : s0.LengthsOk c)
    (hRescale : Γ.Has "kissat_rescale_scores" Bump.Spec.rescaleSpec) :
    Γ.Has "kissat_rescale_scores"
      (rescaleScoresSpecWith (reorderHoleFrame c s0) (ReorderArrsPres (toArrVals s0))) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X ⟨h, vs, R, _hok, hpres, hm, hQ⟩
  obtain ⟨rfl, hhp, hm_full⟩ := fullMem_of_reorderFrame hpres hm
  let s1 := mkReorderState s0 h vs
  have hs1_len : s1.LengthsOk c := mkReorderState_lengthsOk hlen0 hpres
  refine hRescale (c.hdr, ()) m Q X (FullContract.intro (w := ()) hs1_len trivial hm_full ?_)
  rintro ⟨⟩ s2 m2 hs2_len ⟨hcore, hmod⟩ hm2
  have hsc_len : s2.scratch.score.length = vs.score.length := by
    have h1 := hs2_len.scratch_ok.score_len
    have h2 := hlen0.scratch_ok.score_len
    have h3 := hpres.score_len
    dsimp [toArrVals] at h3; omega
  have hs2_hdr : toFullHdr c s2 = h.set_scinc s2.scratch.scinc := by
    have hcore_eq : s2.core = s1.core := hcore
    have hm1 : toFullHdr c s1 = h :=
      mkReorderState_toFullHdr (c := c) (s0 := s0) (h := h) (vs := vs) hhp
    rw [← hm1]
    have hf : ∀ f : ScratchField, f ∉ ([.score, .scinc] : List ScratchField) →
        s2.scratch.getField f = s1.scratch.getField f :=
      fun f hf => ScratchModifies.get_of_not_mem hmod hf
    have h_hl := hf .heap_len (by decide)
    have h_rp := hf .rel_period (by decide); have h_rl := hf .rel_limit (by decide)
    have h_rw := hf .rel_wait (by decide); have h_ru := hf .rel_u (by decide)
    have h_rv := hf .rel_v (by decide); have h_rt := hf .rel_trigger (by decide)
    have h_cf := hf .conflicts (by decide); have h_ll := hf .learned_lits (by decide)
    have h_mr := hf .min_removed (by decide); have h_dl := hf .delayed_len (by decide)
    have h_st := hf .stable (by decide); have h_sw := hf .switched (by decide)
    have h_mc := hf .mode_count (by decide); have h_mcl := hf .mode_confl_lim (by decide)
    have h_mtl := hf .mode_tick_lim (by decide); have h_mst := hf .mode_saved_ticks (by decide)
    have h_stk := hf .search_ticks (by decide); have h_qf := hf .q_first (by decide)
    have h_ql := hf .q_last (by decide); have h_qsi := hf .q_search_idx (by decide)
    have h_qss := hf .q_search_stamp (by decide); have h_qcs := hf .q_cur_stamp (by decide)
    have h_ta := hf .target_assigned (by decide); have h_ba := hf .best_assigned (by decide)
    have h_rpl := hf .rephase_limit (by decide); have h_rph := hf .rephased (by decide)
    have h_rdl := hf .reduce_limit (by decide); have h_rds := hf .reductions (by decide)
    have h_t1 := hf .tier1 (by decide); have h_t2 := hf .tier2 (by decide)
    have h_rs := hf .restarts (by decide); have h_rsl := hf .restart_limit (by decide)
    have h_efb := hf .ema_fast_biased (by decide); have h_efe := hf .ema_fast_exp (by decide)
    have h_esb := hf .ema_slow_biased (by decide); have h_ese := hf .ema_slow_exp (by decide)
    have h_el := hf .extend_len (by decide); have h_rng := hf .rng_state (by decide)
    have h_cl := hf .chrono_levels (by decide); have h_ot := hf .otfs_cnt (by decide)
    have h_es := hf .eager_sub_cnt (by decide); have h_pl := hf .probe_limit (by decide)
    have h_pr := hf .probings (by decide); have h_ell := hf .elim_limit (by decide)
    have h_elm := hf .eliminations (by decide); have h_eb := hf .elim_bound (by decide)
    have h_it := hf .iterating (by decide); have h_hb := hf .hbr_cnt (by decide)
    have h_tr := hf .trans_cnt (by decide); have h_vv := hf .viv_cnt (by decide)
    have h_sb := hf .subst_cnt (by decide); have h_cg := hf .cong_cnt (by decide)
    have h_swp := hf .sweep_cnt (by decide); have h_bve := hf .bve_cnt (by decide)
    have h_bce := hf .bce_cnt (by decide); have h_bva := hf .bva_cnt (by decide)
    have h_wk := hf .walk_cnt_stat (by decide); have h_fs := hf .fwd_sub_cnt (by decide)
    have h_fstr := hf .fwd_str_cnt (by decide); have h_as := hf .ant_sz (by decide)
    have h_rz := hf .res_sz (by decide)
    rcases s2 with ⟨kc2, sc2⟩; rcases s1 with ⟨kc1, sc1⟩
    dsimp only at hcore_eq; subst hcore_eq
    cases sc1; cases sc2
    dsimp only [FullScratch.getField] at *
    subst_vars
    unfold toFullHdr FullHdr.set_scinc
    rfl
  have hhp2 : ReorderHdrPres (toFullHdr c s0) (h.set_scinc s2.scratch.scinc) :=
    reorderHdrPres_trans hhp (reorderHdrPres_set_scinc h s2.scratch.scinc)
  have hm2_carve : (ReorderMem c.hdr (h.set_scinc s2.scratch.scinc)
      { vs with score := s2.scratch.score } ⋆
      reorderHoleFrame c s0 c.hdr (h.set_scinc s2.scratch.scinc) ⋆ R) m2 := by
    rw [fullMem_carve_arrSet c s2 reorderArrs reorderArrs_nodup, hs2_hdr] at hm2
    have harr_in : ArrSet (h.set_scinc s2.scratch.scinc) reorderArrs (toArrVals s2) =
        ArrSet (h.set_scinc s2.scratch.scinc) reorderArrs
          { vs with score := s2.scratch.score } := by
      apply ArrSet.congr_vals
      intro a ha
      have hcore_eq : s2.core = s1.core := hcore
      simp only [reorderArrs, reorderReadArrs, reorderMutArrs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · dsimp [toArrVals]; rw [hcore_eq]; exact hpres.values_eq.symm
      · dsimp [toArrVals]; rw [hcore_eq]; exact hpres.flags_eq.symm
      · dsimp [toArrVals]; rw [hcore_eq]; exact hpres.arena_eq.symm
      · dsimp [toArrVals]; rw [hcore_eq]; exact hpres.watch_vec_eq.symm
      · dsimp [toArrVals]; rw [hcore_eq]; exact hpres.watch_stk_eq.symm
      · exact ScratchModifies.get_of_not_mem hmod (f := .wsort) (by decide)
      · exact ScratchModifies.get_of_not_mem hmod (f := .q_prev) (by decide)
      · exact ScratchModifies.get_of_not_mem hmod (f := .q_next) (by decide)
      · exact ScratchModifies.get_of_not_mem hmod (f := .q_stamp) (by decide)
      · exact ScratchModifies.get_of_not_mem hmod (f := .tarjan_mark) (by decide)
      · exact ScratchModifies.get_of_not_mem hmod (f := .tarjan_reach) (by decide)
      · rfl
      · exact ScratchModifies.get_of_not_mem hmod (f := .heap) (by decide)
      · exact ScratchModifies.get_of_not_mem hmod (f := .pos) (by decide)
    have harr_out : ArrSet (h.set_scinc s2.scratch.scinc)
        (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals s2) =
        ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals s0) := by
      rw [ArrSet.congr_hdr (reorderHdrPres_cfgEq (reorderHdrPres_symm hhp2))]
      apply ArrSet.congr_vals
      intro a ha
      rw [List.mem_filter] at ha
      have hnot : a ∉ reorderArrs := by simpa using ha.2
      have hcore_eq : s2.core = s1.core := hcore
      have h_wv := ScratchModifies.get_of_not_mem hmod (f := .walk_vals) (by decide)
      have h_ph := ScratchModifies.get_of_not_mem hmod (f := .phases) (by decide)
      have h_pt := ScratchModifies.get_of_not_mem hmod (f := .phases_target) (by decide)
      have h_pb := ScratchModifies.get_of_not_mem hmod (f := .phases_best) (by decide)
      have h_wb := ScratchModifies.get_of_not_mem hmod (f := .walk_best) (by decide)
      have h_ss := ScratchModifies.get_of_not_mem hmod (f := .shrink_stk) (by decide)
      have h_w1 := ScratchModifies.get_of_not_mem hmod (f := .work_stk1) (by decide)
      have h_w2 := ScratchModifies.get_of_not_mem hmod (f := .work_stk2) (by decide)
      have h_sg := ScratchModifies.get_of_not_mem hmod (f := .sim_sig) (by decide)
      have h_gu := ScratchModifies.get_of_not_mem hmod (f := .glue_used) (by decide)
      have h_ll := ScratchModifies.get_of_not_mem hmod (f := .last_learned) (by decide)
      have h_dl := ScratchModifies.get_of_not_mem hmod (f := .delayed) (by decide)
      have h_rr := ScratchModifies.get_of_not_mem hmod (f := .red_refs) (by decide)
      have h_es := ScratchModifies.get_of_not_mem hmod (f := .extend_stk) (by decide)
      have h_sb := ScratchModifies.get_of_not_mem hmod (f := .scratch_buf) (by decide)
      cases a <;>
        first
        | (exfalso; exact hnot (by decide))
        | (dsimp [toArrVals]; rw [hcore_eq]; rfl)
        | (dsimp [toArrVals]; assumption)
    rw [harr_in, harr_out] at hm2
    rw [reorderHoleFrame_sep]
    refine ⟨⟨rfl, hhp2⟩, ?_⟩
    dsimp only [ReorderMem]
    framecalc using hm2
  exact hQ s2.scratch.scinc s2.scratch.score m2 hsc_len hm2_carve

private theorem adapt_sift {Γ : Env} {c : FullCfg} {s0 : FullState}
    (hlen0 : s0.LengthsOk c)
    (hSift : Γ.Has "kissat_reorder_sift" Proof.Reorder.Spec.siftSpec) :
    Γ.Has "kissat_reorder_sift"
      (reorderSiftSpecWith (reorderHoleFrame c s0) (ReorderArrsPres (toArrVals s0))) := by
  rintro ⟨hp, start, n, ⟨⟩⟩ m Q X
    ⟨h, vs0, ws, qp, qn, qs, wl, wr, sc, hpA, psA, R, _hsok, hwb, hpres, hm, hQ⟩
  let vs1 := mkReorderArrVals vs0 ws qp qn qs wl wr sc hpA psA
  have hmM : (ReorderMem hp h vs1 ⋆ reorderHoleFrame c s0 hp h ⋆ R) m := by
    rw [sep_assoc]
    exact reorderMem_of_flat (by rw [← sep_assoc]; exact hm)
  obtain ⟨rfl, hhp, hm_full⟩ := fullMem_of_reorderFrame hpres hmM
  let s1 := mkReorderState s0 h vs1
  have hs1_len : s1.LengthsOk c := mkReorderState_lengthsOk hlen0 hpres
  have hwl_len : wl.length = c.max_vars := by
    have h1 := hs1_len.scratch_ok.tarjan_mark_len
    dsimp [s1, mkReorderState, vs1, mkReorderArrVals] at h1
    rw [unpackPairs32_length] at h1; omega
  have hwr_len : wr.length = c.max_vars := by
    have h1 := hs1_len.scratch_ok.tarjan_reach_len
    dsimp [s1, mkReorderState, vs1, mkReorderArrVals] at h1
    rw [unpackPairs32_length] at h1; omega
  have hm_rm : (Proof.Reorder.Spec.ReorderMem c s1 ⟨wl, hwl_len⟩ ⟨wr, hwr_len⟩ ⋆ R) m := by
    rw [legacyReorderMem_eq_fullMem c s1 ⟨wl, hwl_len⟩ ⟨wr, hwr_len⟩]
    exact hm_full
  have hcv_eq : h.cur_vars.toNat = s1.core.cur_vars := by
    have hm' := c.hmaxv; unfold Ref.dimacsBound at hm'
    have hcv := hlen0.core_ok.cur_vars_le
    rw [reorderHdrPres_cur_vars hhp]
    exact ofNat64_toNat_of_lt (by omega)
  have hwb_leg : Proof.Reorder.Spec.WsortBounded s1.scratch.wsort n.toNat s1.core.cur_vars := by
    rw [← hcv_eq]; exact hwb
  refine hSift (c.hdr, start, n, ()) m Q X
    ⟨⟨c, s1, ⟨wl, hwl_len⟩, ⟨wr, hwr_len⟩⟩, R, ⟨rfl, hs1_len, hwb_leg⟩, hm_rm,
     fun () ws' m' ⟨hlen', hwb', hpres'⟩ hm' => ?_⟩
  dsimp only at hm'
  rw [legacyReorderMem_eq_fullMem c { s1 with scratch := { s1.scratch with wsort := ws' } }
    ⟨wl, hwl_len⟩ ⟨wr, hwr_len⟩] at hm'
  let s2 : FullState := { s1 with scratch := { s1.scratch with wsort := ws' } }
  have hs2_eq : ({ s1 with scratch := { s1.scratch with
      wsort := ws', tarjan_mark := unpackPairs32 wl,
      tarjan_reach := unpackPairs32 wr } } : FullState) = s2 := rfl
  rw [hs2_eq] at hm'
  have hs2_hdr : toFullHdr c s2 = h := mkReorderState_toFullHdr (vs := vs1) hhp
  have hm2_mem : (ReorderMem c.hdr h (mkReorderArrVals vs0 ws' qp qn qs wl wr sc hpA psA) ⋆
      reorderHoleFrame c s0 c.hdr h ⋆ R) m' := by
    rw [fullMem_carve_arrSet c s2 reorderArrs reorderArrs_nodup, hs2_hdr] at hm'
    have harr_in : ArrSet h reorderArrs (toArrVals s2) =
        ArrSet h reorderArrs (mkReorderArrVals vs0 ws' qp qn qs wl wr sc hpA psA) := by
      apply ArrSet.congr_vals
      intro a ha
      simp only [reorderArrs, reorderReadArrs, reorderMutArrs, List.cons_append, List.nil_append,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      rcases ha with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact hpres.values_eq.symm
      · exact hpres.flags_eq.symm
      · exact hpres.arena_eq.symm
      · exact hpres.watch_vec_eq.symm
      · exact hpres.watch_stk_eq.symm
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
    have harr_out : ArrSet h (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals s2) =
        ArrSet (toFullHdr c s0) (ArrayFieldTag.all.filter (· ∉ reorderArrs)) (toArrVals s0) := by
      rw [ArrSet.congr_hdr (reorderHdrPres_cfgEq (reorderHdrPres_symm hhp))]
      apply ArrSet.congr_vals
      intro a ha
      rw [List.mem_filter] at ha
      have hnot : a ∉ reorderArrs := by simpa using ha.2
      cases a <;> first | (exfalso; exact hnot (by decide)) | rfl
    rw [harr_in, harr_out] at hm'
    rw [reorderHoleFrame_sep]
    refine ⟨⟨rfl, hhp⟩, ?_⟩
    dsimp only [ReorderMem]
    framecalc using hm'
  have htm_ev : (unpackPairs32 wl).length % 2 = 0 := by rw [unpackPairs32_length]; omega
  have htr_ev : (unpackPairs32 wr).length % 2 = 0 := by rw [unpackPairs32_length]; omega
  have hm2_flat : (ReorderFlatMem c.hdr h vs0.values vs0.flags vs0.arena vs0.watch_vec
      vs0.watch_stk ws' qp qn qs
      (packPairs64 (unpackPairs32 wl)) (packPairs64 (unpackPairs32 wr))
      sc hpA psA ⋆ reorderHoleFrame c s0 c.hdr h ⋆ R) m' := by
    rw [sep_assoc] at hm2_mem
    have hf := reorderMem_to_flat htm_ev htr_ev hm2_mem
    rw [← sep_assoc] at hf; exact hf
  rw [packPairs64_unpackPairs32_self, packPairs64_unpackPairs32_self] at hm2_flat
  exact hQ ws' m' hlen' (by rw [hcv_eq]; exact hwb') hpres' hm2_flat

/-! ## 3. Legacy `Cert` Assembly (`Proof.Reorder.Spec.specs`) -/

private theorem fid_arenaPermEq_refl (k : FullCoreState) : FullArenaPermEq k k :=
  ⟨rfl, rfl, fun _ _ => ⟨rfl, rfl, List.Perm.refl _⟩⟩

/-- External specifications required by legacy `Proof.Reorder.Cert`. -/
@[expose] public def deps : List SpecEntry :=
  Float64.Spec.specs ++ Arena.Spec.specs ++ Bump.Spec.specs ++ Heap.Spec.specs

private theorem has_f64u_add {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "f64u_add" f64uAddSpec :=
  SpecTable.has_at h.left.left.left 3 rfl Float64.Spec.f64uPure2Spec_xfree

private theorem has_f64u_mul {Γ : Env} (h : Γ.Sat deps) :
    Γ.Has "f64u_mul" f64uMulSpec :=
  SpecTable.has_at h.left.left.left 5 rfl Float64.Spec.f64uPure2Spec_xfree

private theorem has_kissat_rescale_scores {Γ : Env} (h : Γ.Sat Bump.Spec.specs) :
    Γ.Has "kissat_rescale_scores" Bump.Spec.rescaleSpec :=
  SpecTable.has_at h 1 rfl (by unfold Bump.Spec.rescaleSpec; exact FullContract.toSpec_xfree _)

private theorem siftSpec_xfree : Proof.Reorder.Spec.siftSpec.XFree := by
  unfold Proof.Reorder.Spec.siftSpec; exact FnContract.toSpec_xfree _

private theorem queueSpec_xfree : Proof.Reorder.Spec.queueSpec.XFree := by
  unfold Proof.Reorder.Spec.queueSpec; exact FullContract.toSpec_xfree _

private theorem queueSpec_wp {Γ : Env}
    (hAdd : Γ.Has "f64u_add" f64uAddSpec)
    (hMul : Γ.Has "f64u_mul" f64uMulSpec)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hRescale : Γ.Has "kissat_rescale_scores" Bump.Spec.rescaleSpec)
    (hHeapUp : Γ.Has "kissat_bubble_up" bubbleUpSpec)
    (hSift : Γ.Has "kissat_reorder_sift" Proof.Reorder.Spec.siftSpec) :
    Proof.Reorder.Spec.queueSpec.Le (Func.wp Γ Src.Reorder.kissat_reorder_impl.body) := by
  rintro ⟨hp, ⟨⟩⟩ m Q X hs
  obtain ⟨c, s0, _, R, rfl, hlen0, _, hm0, hQ⟩ := FullContract.elim hs
  refine kissat_reorder_impl_wp_framed
    (F := reorderHoleFrame c s0) (L := ReorderArrsPres (toArrVals s0))
    hAdd hMul hArenaNext (adapt_rescale hlen0 hRescale) hHeapUp (adapt_sift hlen0 hSift)
    (reorderHoleFrame_hdrPres c s0) (fun _ _ h12 h01 => reorderArrsPres_trans h01 h12)
    (c.hdr, ()) m Q X ?_
  refine ⟨toFullHdr c s0, toArrVals s0, R, reorderOk_of_legacy hlen0, reorderArrsPres_refl _,
    fullMem_to_reorderFrame hm0, fun r h' vs' m' hhp hap hm' => ?_⟩
  obtain ⟨_, _, hm_full'⟩ := fullMem_of_reorderFrame hap hm'
  exact hQ (r, ()) (mkReorderState s0 h' vs') m' (mkReorderState_lengthsOk hlen0 hap)
    ⟨rfl, ⟨rfl, rfl⟩⟩ hm_full'

private theorem reorderSpec_wp {Γ : Env}
    (hQueue : Γ.Has "kissat_reorder_impl" Proof.Reorder.Spec.queueSpec) :
    Proof.Reorder.Spec.reorderSpec.Le (Func.wp Γ Src.Reorder.kissat_reorder.body) := by
  rintro ⟨hp, budget, ⟨⟩⟩ m Q X hs
  obtain ⟨c, s, F0, R, rfl, hlen, hsp, hm, hQ⟩ := FullContract.elim hs
  have hm_hdr : (Eq ((toFullHdr c s).At c.hdr) ⋆ (FullArrs c s ⋆ R)) m := by
    rw [fullMem_eq_hdr, sep_assoc] at hm; exact hm
  exact kissat_reorder_wp_spec Γ Proof.Reorder.Spec.queueSpec hQueue hm_hdr
    (fun _ => hQ (0#64, ()) s m hsp.lengths ⟨hsp, fid_arenaPermEq_refl s.core, rfl, rfl⟩ hm)
    (fun _ => FullContract.intro (w := PUnit.unit) hsp.lengths trivial hm
      fun ⟨r, ⟨⟩⟩ s1 m1 hlen1 ⟨hc1, hpres1⟩ hm1 =>
        have hce1 : s1.core = s.core := hc1
        hQ (r, ()) s1 m1 hlen1
          ⟨FullSparseInv.of_safetySlice hsp hlen1 hce1 hpres1,
           hce1 ▸ fid_arenaPermEq_refl s.core, by rw [hce1], by rw [hce1]⟩ hm1)

/-- Legacy segment certificate for `Kissat.Src.Reorder.fns` against `Proof.Reorder.Spec.specs`,
backed entirely by canonical `Proofs.Reorder.*` proofs. -/
public theorem cert : SegCert deps Src.Reorder.fns Proof.Reorder.Spec.specs := by
  intro Γ hdeps hrows
  have hAdd := has_f64u_add hdeps
  have hMul := has_f64u_mul hdeps
  have hArenaNext := Spec.Arena.has_kissat_arena_next hdeps.left.left.right
  have hRescale := has_kissat_rescale_scores hdeps.left.right
  have hHeapUp := Spec.Heap.has_kissat_bubble_up hdeps.right
  have hSift := SpecTable.has_at hrows 0 rfl siftSpec_xfree
  have hQueue := SpecTable.has_at hrows 1 rfl queueSpec_xfree
  unfold Src.Reorder.fns Proof.Reorder.Spec.specs
  refine ⟨?_, ?_, ?_, trivial⟩
  · exact SpecEntry.Impl.of (fun a m Q X hs =>
      kissat_reorder_sift_wp Γ a m Q X (siftSpec_legacy_le a m Q X hs))
  · exact SpecEntry.Impl.of (queueSpec_wp hAdd hMul hArenaNext hRescale hHeapUp hSift)
  · exact SpecEntry.Impl.of (reorderSpec_wp hQueue)

end LeanQbe.T.Examples.Kissat.Proof.Reorder.Shim
