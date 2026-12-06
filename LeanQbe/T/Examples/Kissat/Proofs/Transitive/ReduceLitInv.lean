/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Transitive.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Watch
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec

/-!
# Outer, Compaction, and BFS Invariants for `kissat_transitive_reduce_literal`
(`Proofs.Transitive.ReduceLitInv`)

Provides `TransOuterBase`, `TransOuterInv`, `TransCompactInv`, and `TransUnrollInv` over
`FullHdr`, `ArrVals`, `DenseHdrBounds`, `ArrLensOk h transLitArrs vs`, and `CoreWitnessInv`
(`0` `Proof.*` imports, `0` `Src.*` imports, `0` module-wide `public section`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Proofs.Transitive

open Std Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Transitive
open LeanQbe.T.Examples.Kissat.Proofs.Common

private theorem watchSlice_ne_sentinel {F_cur : List (List Nat)} {cv alen : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (h : WatchSliceOk F_cur cv alen ar wstk lit p rem) :
    ∀ idx < rem, wstk[p + idx]? ≠ some 0xFFFFFFFF#32 := by
  induction h with
  | empty => intro _ hi; omega
  | @bin p rem w0 hp hf hn hl he _ ih =>
    intro idx hi
    cases idx with
    | zero => simpa [hp] using hn
    | succ j => simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih j (by omega)
  | @large p rem w0 cr hp hp1 hf hl hr _ ih =>
    intro idx hi
    cases idx with
    | zero =>
      intro heq
      have he1 : w0 = 0xFFFFFFFF#32 := Option.some.inj (hp.symm.trans heq)
      subst he1
      exact absurd hf (by decide)
    | succ j =>
      cases j with
      | zero =>
        intro heq
        have he1 : cr = 0xFFFFFFFF#32 := Option.some.inj (hp1.symm.trans heq)
        subst he1
        exact absurd hl (by decide)
      | succ k => simpa [Nat.add_assoc, Nat.add_comm 2 k] using ih k (by omega)

/-! ## 1. Outer Scan & Compaction Base Invariant (`TransOuterBase`) -/

/-- Shared outer state & watch-layout invariant of `kissat_transitive_reduce_literal` across scan
and compaction. -/
public structure TransOuterBase (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (src off end_v : Nat) (h : FullHdr) (vs : ArrVals) : Prop where
  hdr_step : TransLitHdrStep h0 h
  bounds : DenseHdrBounds h
  lens : ArrLensOk h transLitArrs vs
  nonactive_eq : ∀ a, a ∉ transLitActiveArrs → vs a = vs0 a
  values_eq : vs.values = vs0.values
  trail_pref : ∀ i < h0.trail_end.toNat, vs.trail[i]? = vs0.trail[i]?
  off_le_end : off ≤ end_v
  src_off : watchOff vs.watch_vec src = off
  src_sz : watchSize vs.watch_vec src = end_v - off
  end_le_wlen : end_v ≤ h.wlen.toNat
  off_pos : 1 ≤ off
  other_bounds : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    watchOff vs.watch_vec l + watchSize vs.watch_vec l ≤ h.wlen.toNat
  other_pos_off : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    0 < watchSize vs.watch_vec l → 1 ≤ watchOff vs.watch_vec l
  disjoint_all : ∀ l1 l2, l1 < 2 * h.cur_vars.toNat → l2 < 2 * h.cur_vars.toNat → l1 ≠ l2 →
    0 < watchSize vs.watch_vec l1 → 0 < watchSize vs.watch_vec l2 →
    watchOff vs.watch_vec l1 + watchSize vs.watch_vec l1 ≤ watchOff vs.watch_vec l2 ∨
    watchOff vs.watch_vec l2 + watchSize vs.watch_vec l2 ≤ watchOff vs.watch_vec l1
  other_no_sent : ∀ l < 2 * h.cur_vars.toNat, l ≠ src → ∀ idx < watchSize vs.watch_vec l,
    vs.watch_stk[watchOff vs.watch_vec l + idx]? ≠ some 0xFFFFFFFF#32
  other_slices : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk l
      (watchOff vs.watch_vec l) (watchSize vs.watch_vec l)
  other_watch_ok : h.dense_mode = 0#64 → ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
    Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
      h.oom h.cur_vars.toNat l
      (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))

public theorem TransOuterBase.arena_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : vs.arena = vs0.arena :=
  hb.nonactive_eq .arena (by decide)

public theorem TransOuterBase.cur_vars_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.cur_vars = h0.cur_vars := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.arena_len_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.arena_len = h0.arena_len := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.wlen_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.wlen = h0.wlen := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.trail_end_eq {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) : h.trail_end = h0.trail_end := by
  rw [hb.hdr_step]; rfl

public theorem TransOuterBase.wstk_len {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) :
    vs.watch_stk.length = h.wcap.toNat :=
  hb.lens .watch_stk (by decide)

public theorem TransOuterBase.frame_wstk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    {wstk' : List (BitVec 32)} {wu' tc' : BitVec 64}
    (hlen : wstk'.length = vs.watch_stk.length)
    (hout : ∀ idx, (idx < off ∨ end_v ≤ idx) → wstk'[idx]? = vs.watch_stk[idx]?) :
    TransOuterBase F0 F_cur h0 vs0 src off end_v
      ((h.set_wusable wu').set_trans_cnt tc') (vs.set .watch_stk wstk') := by
  let h' := (h.set_wusable wu').set_trans_cnt tc'
  let vs' := vs.set .watch_stk wstk'
  have hdisj : ∀ l < 2 * h.cur_vars.toNat, l ≠ src → ∀ idx < watchSize vs.watch_vec l,
      watchOff vs.watch_vec l + idx < off ∨ end_v ≤ watchOff vs.watch_vec l + idx := by
    intro l hl hls idx hidx
    by_cases hoff_eq : off = end_v
    · subst hoff_eq; exact Nat.lt_or_ge _ _
    · have := hb.off_le_end
      rcases hb.disjoint_all src l hsrc_lt hl hls.symm (by rw [hb.src_sz]; omega) (by omega) with
        ha | hb2
      · rw [hb.src_off, hb.src_sz] at ha; right; omega
      · rw [hb.src_off] at hb2; left; omega
  have hst' : TransLitHdrStep h0 h' := by
    have hs := hb.hdr_step
    rw [TransLitHdrStep] at hs ⊢
    dsimp only [h']; rw [hs]; cases h0; rfl
  have hc_h : h.CfgEq h' := by cases h; rfl
  refine
    { hdr_step := hst'
      bounds := { hb.bounds with }
      lens := arrLensOk_congr_hdr hc_h (arrLensOk_set hb.lens hlen)
      nonactive_eq := fun a ha => by
        have hne : a ≠ .watch_stk := fun e => ha (e ▸ by decide)
        rw [ArrVals.get_set_ne vs hne wstk']
        exact hb.nonactive_eq a ha
      values_eq := hb.values_eq
      trail_pref := hb.trail_pref
      off_le_end := hb.off_le_end
      src_off := hb.src_off
      src_sz := hb.src_sz
      end_le_wlen := hb.end_le_wlen
      off_pos := hb.off_pos
      other_bounds := hb.other_bounds
      other_pos_off := hb.other_pos_off
      disjoint_all := hb.disjoint_all
      other_no_sent := fun l hl hls idx hi => by
        change wstk'[watchOff vs.watch_vec l + idx]? ≠ some 0xFFFFFFFF#32
        rw [hout _ (hdisj l hl hls idx hi)]
        exact hb.other_no_sent l hl hls idx hi
      other_slices := fun l hl hls => watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
        (fun idx hi => hout _ (hdisj l hl hls idx hi)) (hb.other_slices l hl hls)
      other_watch_ok := fun hdm l hl hls => by
        change Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h'.arena_len.toNat)
          vs.arena h'.oom h'.cur_vars.toNat l
          (arenaWatchLargePairs wstk' (watchOff vs.watch_vec l) (watchSize vs.watch_vec l))
        rw [Proofs.Dense.arenaWatchLargePairs_congr_slice
          fun idx hi => hout _ (hdisj l hl hls idx hi)]
        exact hb.other_watch_ok hdm l hl hls }

public theorem TransOuterBase.toWitness_of_src_clean {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hclean : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk src
      (watchOff vs.watch_vec src) (watchSize vs.watch_vec src))
    (hwat_src : h.dense_mode = 0#64 →
      Spec.Arena.arenaWatchLargePairsOk (arenaClauseRefs vs.arena h.arena_len.toNat) vs.arena
        h.oom h.cur_vars.toNat src
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec src)
          (watchSize vs.watch_vec src))) :
    CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs := by
  have hcv := hb.cur_vars_eq
  have hal := hb.arena_len_eq
  have hwl := hb.wlen_eq
  have hte := hb.trail_end_eq
  have har := hb.arena_eq
  have hvals := hb.values_eq
  have hcl_eq : h.cur_level = h0.cur_level := by rw [hb.hdr_step]; rfl
  have hcl : h.cur_level = 0#64 := hcl_eq.trans hcl0
  have hcl_nat : h0.cur_level.toNat = 0 := by rw [hcl0]; rfl
  have hcl_h_nat : h.cur_level.toNat = 0 := by rw [hcl]; rfl
  have hdm : h.dense_mode = 0#64 := by rw [hb.hdr_step]; exact hdm0
  have hinc : h.inconsistent = h0.inconsistent := by rw [hb.hdr_step]; rfl
  have hlvl : vs.level = vs0.level := hb.nonactive_eq .level (by decide)
  have hrsn : vs.reason = vs0.reason := hb.nonactive_eq .reason (by decide)
  have htp : vs.trail_pos = vs0.trail_pos := hb.nonactive_eq .trail_pos (by decide)
  have hft : vs.frame_trail = vs0.frame_trail := hb.nonactive_eq .frame_trail (by decide)
  have hlay : WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk :=
    { bounds := fun l hl => by
        by_cases hls : l = src
        · subst hls; have := hb.off_le_end; rw [hb.src_off, hb.src_sz]
          exact Nat.le_trans (by omega) hb.end_le_wlen
        · exact hb.other_bounds l hl hls
      pos_off := fun l hl hp =>
        if hls : l = src then by subst hls; rw [hb.src_off]; exact hb.off_pos
        else hb.other_pos_off l hl hls hp
      disjoint := hb.disjoint_all
      no_sentinel := fun l hl =>
        if hls : l = src then hls ▸ watchSlice_ne_sentinel hclean else hb.other_no_sent l hl hls }
  have hwat : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      h.dense_mode vs.arena vs.watch_vec vs.watch_stk := by
    unfold ModeWatchesInv; simp only [hdm, ↓reduceIte]
    exact ⟨hlay, fun l hl => if hls : l = src then hls ▸ hclean else hb.other_slices l hl hls⟩
  have htrl_d : ∀ i < h.trail_end.toNat,
      (vs.trail[i]?.getD 0#32).toNat = (vs0.trail[i]?.getD 0#32).toNat :=
    fun i hi => by rw [hb.trail_pref i (hte ▸ hi)]
  have hvals_d : ∀ l : Nat, vs.values[l]?.getD 0#8 = vs0.values[l]?.getD 0#8 :=
    fun l => by rw [hvals]
  have hlvl_d : ∀ v : Nat,
      (vs.level[v]?.getD 0#32).toNat = (vs0.level[v]?.getD 0#32).toNat :=
    fun v => by rw [hlvl]
  have hrsn_d : ∀ v : Nat, vs.reason[v]?.getD 0xFFFFFFFF#32 =
      vs0.reason[v]?.getD 0xFFFFFFFF#32 := fun v => by rw [hrsn]
  refine ⟨?_, fun hdm' l hl =>
    if hls : l = src then hls ▸ hwat_src hdm' else hb.other_watch_ok hdm' l hl hls⟩
  refine
    { ext_sound := hcv.symm ▸ hw0.ext_sound
      inconsistent_sound := fun hi => hw0.inconsistent_sound (hinc ▸ hi)
      arena := by rw [hcv, hal, har]; exact hw0.arena
      watches := hwat
      cur_level_le := by rw [hcl_eq, hte]; exact hw0.cur_level_le
      trail_lits_lt := fun i hi => by
        rw [hcv, htrl_d i hi]; exact hw0.trail_lits_lt i (hte ▸ hi)
      trail_vars_nodup := fun i j hi hj he => by
        rw [htrl_d i hi, htrl_d j hj] at he
        exact hw0.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj) he
      vals_domain := fun l hl => by rw [hvals_d l]; exact hw0.vals_domain l (hcv ▸ hl)
      vals_neg_iff := fun l hl => by
        rw [hvals_d l, hvals_d (l ^^^ 1)]
        exact hw0.vals_neg_iff l (hcv ▸ hl)
      trail_vals_true := fun i hi => by
        rw [htrl_d i hi, hvals_d _]
        exact hw0.trail_vals_true i (hte ▸ hi)
      vals_pos_on_trail := fun l hl hv hp => by
        rw [hvals_d l] at hv; rw [hlvl_d] at hp
        obtain ⟨i, hi, he⟩ := hw0.vals_pos_on_trail l (hcv ▸ hl) hv hp
        exact ⟨i, hte ▸ hi, by rw [htrl_d i (hte ▸ hi), he]⟩
      vals_lvl_le := fun l hl hv => by
        rw [hvals_d l] at hv; rw [hcl_h_nat, hlvl_d]
        have := hw0.vals_lvl_le l (hcv ▸ hl) hv; omega
      dec_earliest := fun i j hi hj hleq hdec => by
        rw [htrl_d i hi, htrl_d j hj, hlvl_d, hlvl_d] at hleq
        rw [htrl_d j hj, hlvl_d, hrsn_d] at hdec
        exact hw0.dec_earliest i j (hte ▸ hi) (hte ▸ hj) hleq hdec
      levels_inhabited := fun L h1 h2 => by rw [hcl_h_nat] at h2; omega
      vals_level0_sound := fun l hl hv hl0 => by
        rw [hvals_d l] at hv; rw [hlvl_d] at hl0
        exact hw0.vals_level0_sound l (hcv ▸ hl) hv hl0
      trail_pos_inv := fun i hi => by
        rw [htp, htrl_d i hi]; exact hw0.trail_pos_inv i (hte ▸ hi)
      vals_level0_rsn_none := fun l hl hv hl0 => by
        rw [hvals_d l] at hv; rw [hlvl_d] at hl0; rw [hrsn_d]
        exact hw0.vals_level0_rsn_none l (hcv ▸ hl) hv hl0
      frame_trail_lt := fun L hL => by
        rw [hcl_h_nat] at hL; rw [hft, hte]; exact hw0.frame_trail_lt L (by omega)
      frame_trail_mono := fun L1 L2 h1 h2 => by
        rw [hcl_h_nat] at h2; rw [hft]; exact hw0.frame_trail_mono L1 L2 h1 (by omega)
      frame_trail_before_lt := fun L h1 h2 => by rw [hcl_h_nat] at h2; omega
      reason_inv := fun idx hidx hne => by
        rw [htrl_d idx hidx, hrsn_d] at hne ⊢
        have htr := hw0.trail_vals_true idx (hte ▸ hidx)
        have htrl := hw0.trail_lits_lt idx (hte ▸ hidx)
        have hl0 :
            (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
          have := hw0.vals_lvl_le _ htrl htr; omega
        exact absurd (hw0.vals_level0_rsn_none _ htrl htr hl0) hne
      reason_lit_mem := fun idx hidx hne _ => by
        rw [htrl_d idx hidx, hrsn_d] at hne
        have htr := hw0.trail_vals_true idx (hte ▸ hidx)
        have htrl := hw0.trail_lits_lt idx (hte ▸ hidx)
        have hl0 :
            (vs0.level[(vs0.trail[idx]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = 0 := by
          have := hw0.vals_lvl_le _ htrl htr; omega
        exact absurd (hw0.vals_level0_rsn_none _ htrl htr hl0) hne
      srch_ok := by rw [hal, har]; exact hw0.srch_ok }

/-! ## 2. Outer Scan Loop Invariant (`TransOuterInv`) -/

/-- Outer scan invariant over `src`'s watch list `[off ..< p) ++ [p ..< end_v)`. -/
public structure TransOuterInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (src off p end_v reduced : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  base : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs
  off_le_p : off ≤ p
  p_le_end : p ≤ end_v
  red_le : reduced ≤ p - off
  src_pref : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src off (p - off) reduced
  src_rem : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src p (end_v - p)
  src_pairs_eq : arenaWatchLargePairs vs.watch_stk off (end_v - off) =
    arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src) (watchSize vs0.watch_vec src)

private theorem arenaWatchLargePairs_set_tomb {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    (hp : off ≤ p) (hpe : p < end_v)
    (hpref : TombWatchSliceOk F_cur cv al ar wstk src off (p - off) reduced)
    (hget : wstk[p]? = some w0) (hfl : (w0 &&& 0x80000000#32) ≠ 0#32) :
    arenaWatchLargePairs (wstk.set p 0xFFFFFFFF#32) off (end_v - off) =
      arenaWatchLargePairs wstk off (end_v - off) := by
  let wstk' := wstk.set p 0xFFFFFFFF#32
  have hset_ne : ∀ idx, idx ≠ p → wstk'[idx]? = wstk[idx]? :=
    fun idx hne => List.getElem?_set_ne hne.symm
  have hpref' : TombWatchSliceOk F_cur cv al ar wstk' src off (p - off) reduced :=
    TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
      (fun idx _ hi => hset_ne idx (by omega)) hpref
  have h1 : end_v - off = (p - off) + (end_v - p) := by omega
  have h2 : off + (p - off) = p := by omega
  have h3 : end_v - p = (end_v - (p + 1)) + 1 := by omega
  rw [h1, arenaWatchLargePairs_append_tomb hpref', arenaWatchLargePairs_append_tomb hpref, h2]
  have h_pref_eq : arenaWatchLargePairs wstk' off (p - off) =
      arenaWatchLargePairs wstk off (p - off) :=
    Proofs.Dense.arenaWatchLargePairs_congr_slice fun j hj => hset_ne (off + j) (by omega)
  have h_tail_eq : arenaWatchLargePairs wstk' p (end_v - p) =
      arenaWatchLargePairs wstk p (end_v - p) := by
    rw [h3, tr_arenaWatchLargePairs_succ, tr_arenaWatchLargePairs_succ]
    have htp : wstk'[p]?.getD 0#32 = 0xFFFFFFFF#32 := by
      rw [show wstk'[p]? = some 0xFFFFFFFF#32 from
        List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]; rfl
    simp only [hget, Option.getD_some, hfl, ↓reduceIte, htp, tr_tomb_bin_flag]
    exact Proofs.Dense.arenaWatchLargePairs_congr_slice fun j _ => hset_ne (p + 1 + j) (by omega)
  rw [h_pref_eq, h_tail_eq]

public theorem TransOuterInv.src_full_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs) :
    TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (end_v - off) reduced := by
  have h1 : off + (p - off) = p := by have := hi.off_le_p; omega
  have h2 : p - off + (end_v - p) = end_v - off := by
    have := hi.off_le_p; have := hi.p_le_end; omega
  have hcomb := hi.src_pref.append (by rw [h1]; exact TombWatchSliceOk.of_watchSlice hi.src_rem)
  rwa [h2, Nat.add_zero] at hcomb

public theorem TransOuterInv.init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 : FullHdr} {vs0 : ArrVals} (hb0 : DenseHdrBounds h0)
    (hl0 : ArrLensOk h0 transLitArrs vs0) (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm : h0.dense_mode = 0#64) {src : Nat} (hsrc : src < 2 * h0.cur_vars.toNat)
    (hpos : 0 < watchSize vs0.watch_vec src) :
    let off := watchOff vs0.watch_vec src
    TransOuterInv F0 F_cur h0 vs0 src off off (off + watchSize vs0.watch_vec src) 0 h0 vs0 := by
  have hwm := hw0.watches
  unfold ModeWatchesInv at hwm
  simp only [hdm, ↓reduceIte] at hwm
  refine
    { base :=
        { hdr_step := rfl
          bounds := hb0
          lens := hl0
          nonactive_eq := fun _ _ => rfl
          values_eq := rfl
          trail_pref := fun _ _ => rfl
          off_le_end := Nat.le_add_right _ _
          src_off := rfl
          src_sz := (Nat.add_sub_cancel_left _ _).symm
          end_le_wlen := hwm.layout.bounds src hsrc
          off_pos := hwm.layout.pos_off src hsrc hpos
          other_bounds := fun l hl _ => hwm.layout.bounds l hl
          other_pos_off := fun l hl _ hp => hwm.layout.pos_off l hl hp
          disjoint_all := hwm.layout.disjoint
          other_no_sent := fun l hl _ => hwm.layout.no_sentinel l hl
          other_slices := fun l hl _ => hwm.slices l hl
          other_watch_ok := fun hdm' l hl _ => hwat0 hdm' l hl }
      off_le_p := Nat.le_refl _
      p_le_end := Nat.le_add_right _ _
      red_le := by simp
      src_pref := by simp only [Nat.sub_self]; exact .empty
      src_rem := by simpa only [Nat.add_sub_cancel_left] using hwm.slices src hsrc
      src_pairs_eq := by simp only [Nat.add_sub_cancel_left] }

public theorem TransOuterInv.skip_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp : p < end_v) (hget : vs.watch_stk[p]? = some w0)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    w0 ≠ 0xFFFFFFFF#32 ∧ (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h.cur_vars.toNat ∧
    (cnfOfClauses F_cur).EntailsClause (cnfClause [src, (w0 &&& 0x7FFFFFFF#32).toNat]) ∧
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v reduced h vs := by
  obtain ⟨hne, hlt, hent, htail⟩ := watchSlice_inv_bin hi.src_rem (by omega) hget hflag
  have h1 : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src p 1 0 := .bin hget hflag hne hlt hent .empty
  have hpref := hi.src_pref.append
    (by rw [show off + (p - off) = p by have := hi.off_le_p; omega]; exact h1)
  rw [show p - off + 1 = (p + 1) - off by have := hi.off_le_p; omega, Nat.add_zero] at hpref
  exact ⟨hne, hlt, hent,
    { hi with
      off_le_p := by have := hi.off_le_p; omega
      p_le_end := by omega
      red_le := by have := hi.red_le; omega
      src_pref := hpref
      src_rem := by rwa [show end_v - p - 1 = end_v - (p + 1) by omega] at htail
      src_pairs_eq := hi.src_pairs_eq }⟩

public theorem TransOuterInv.skip_large {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp : p < end_v) (hget : vs.watch_stk[p]? = some w0)
    (hflag : (w0 &&& 0x80000000#32) = 0#32) :
    p + 2 ≤ end_v ∧ TransOuterInv F0 F_cur h0 vs0 src off (p + 2) end_v reduced h vs := by
  obtain ⟨hle, cr, h1, hcr, href, htail⟩ := watchSlice_inv_large hi.src_rem (by omega) hget hflag
  have hs : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src p 2 0 := .large hget h1 hflag hcr href .empty
  have hpref := hi.src_pref.append
    (by rw [show off + (p - off) = p by have := hi.off_le_p; omega]; exact hs)
  rw [show p - off + 2 = (p + 2) - off by have := hi.off_le_p; omega, Nat.add_zero] at hpref
  exact ⟨by omega,
    { hi with
      off_le_p := by have := hi.off_le_p; omega
      p_le_end := by omega
      red_le := by have := hi.red_le; omega
      src_pref := hpref
      src_rem := by rwa [show end_v - p - 2 = end_v - (p + 2) by omega] at htail
      src_pairs_eq := hi.src_pairs_eq }⟩

public theorem TransOuterInv.with_flags {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat}
    {fl' : List (BitVec 32)}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hfl : fl'.length = vs.flags.length) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h (vs.set .flags fl') :=
  { hi with
    base :=
      { hi.base with
        lens := arrLensOk_set hi.base.lens hfl
        nonactive_eq := fun a ha => by
          have hne : a ≠ .flags := fun e => ha (e ▸ by decide)
          rw [ArrVals.get_set_ne vs hne fl']
          exact hi.base.nonactive_eq a ha
        other_slices := hi.base.other_slices
        other_watch_ok := hi.base.other_watch_ok }
    src_pref := hi.src_pref
    src_rem := hi.src_rem
    src_pairs_eq := hi.src_pairs_eq }

public theorem TransOuterInv.with_ant_sz {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} (as' : BitVec 64)
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced (h.set_ant_sz as') vs :=
  have hst : TransLitHdrStep h0 (h.set_ant_sz as') := by
    have hs := hi.base.hdr_step
    rw [TransLitHdrStep] at hs ⊢
    rw [hs]; cases h0; rfl
  { hi with
    base :=
      { hi.base with
        hdr_step := hst
        bounds := { hi.base.bounds with }
        lens := arrLensOk_congr_hdr (by cases h; rfl) hi.base.lens
        other_watch_ok := hi.base.other_watch_ok } }

public theorem TransOuterInv.mark_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced : Nat} {w0 : BitVec 32}
    {wu' tc' : BitVec 64}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp : p < end_v) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    (hget : vs.watch_stk[p]? = some w0) (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v (reduced + 1)
      ((h.set_wusable wu').set_trans_cnt tc')
      (vs.set .watch_stk (vs.watch_stk.set p 0xFFFFFFFF#32)) := by
  obtain ⟨_, _, _, htail⟩ := watchSlice_inv_bin hi.src_rem (by omega) hget hflag
  have hp_len : p < vs.watch_stk.length := by
    have := hi.base.end_le_wlen; have := hi.base.bounds.wlen_le
    rw [hi.base.wstk_len]; omega
  let wstk' := vs.watch_stk.set p 0xFFFFFFFF#32
  have hset_ne : ∀ idx, idx ≠ p → wstk'[idx]? = vs.watch_stk[idx]? :=
    fun idx hne => List.getElem?_set_ne hne.symm
  have hset_p : wstk'[p]? = some 0xFFFFFFFF#32 := List.getElem?_set_self hp_len
  have hpref := (TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
    (fun idx _ hi2 => hset_ne idx (by have := hi.off_le_p; omega)) hi.src_pref).append
    (by rw [show off + (p - off) = p by have := hi.off_le_p; omega]
        exact .tomb hset_p .empty)
  rw [show p - off + 1 = (p + 1) - off by have := hi.off_le_p; omega] at hpref
  exact
    { base := hi.base.frame_wstk hsrc_lt (List.length_set)
        (fun idx ho => hset_ne idx (by have := hi.off_le_p; rcases ho with ho | ho <;> omega))
      off_le_p := by have := hi.off_le_p; omega
      p_le_end := by omega
      red_le := by have := hi.off_le_p; have := hi.red_le; omega
      src_pref := hpref
      src_rem := watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
        (fun idx _ => hset_ne (p + 1 + idx) (by omega))
        (by rwa [show end_v - p - 1 = end_v - (p + 1) by omega] at htail)
      src_pairs_eq :=
        (arenaWatchLargePairs_set_tomb hi.off_le_p hp hi.src_pref hget hflag).trans
          hi.src_pairs_eq }

public theorem TransOuterInv.del_side_and_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v reduced dst : Nat}
    {w0 : BitVec 32} {wvec' wstk' : List (BitVec 32)} {wu' tc' : BitVec 64}
    (hto : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h vs)
    (hp_lt : p < end_v) (hp_wc : p < h.wcap.toNat)
    (hs_lt : src < 2 * h.cur_vars.toNat) (hd_lt : dst < 2 * h.cur_vars.toNat) (hd_ne : dst ≠ src)
    (hget : vs.watch_stk[p]? = some w0) (hfl : (w0 &&& 0x80000000#32) ≠ 0#32)
    (hl' : ArrLensOk (h.set_wusable wu') transLitArrs
      ((vs.set .watch_vec wvec').set .watch_stk wstk'))
    (hws : watchOff wvec' dst = watchOff vs.watch_vec dst ∧
      watchSize wvec' dst ≤ watchSize vs.watch_vec dst)
    (hows : ∀ l < 2 * h.cur_vars.toNat, l ≠ dst →
      watchOff wvec' l = watchOff vs.watch_vec l ∧
      watchSize wvec' l = watchSize vs.watch_vec l)
    (hout : ∀ i < h.wcap.toNat, (i < watchOff vs.watch_vec dst ∨
      watchOff vs.watch_vec dst + watchSize vs.watch_vec dst ≤ i) →
      wstk'[i]? = vs.watch_stk[i]?)
    (hsl : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk dst
        (watchOff vs.watch_vec dst) (watchSize vs.watch_vec dst) →
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' dst
        (watchOff wvec' dst) (watchSize wvec' dst))
    (hsub_l : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk dst
        (watchOff vs.watch_vec dst) (watchSize vs.watch_vec dst) →
      (arenaWatchLargePairs wstk' (watchOff wvec' dst) (watchSize wvec' dst)).Sublist
        (arenaWatchLargePairs vs.watch_stk (watchOff vs.watch_vec dst)
          (watchSize vs.watch_vec dst))) :
    TransOuterInv F0 F_cur h0 vs0 src off (p + 1) end_v (reduced + 1)
      ((h.set_wusable wu').set_trans_cnt tc')
      (((vs.set .watch_vec wvec').set .watch_stk wstk').set .watch_stk
        (wstk'.set p 0xFFFFFFFF#32)) := by
  have hb := hto.base
  let h1 := h.set_wusable wu'
  let vs1 := (vs.set .watch_vec wvec').set .watch_stk wstk'
  have hp_out : p < watchOff vs.watch_vec dst ∨
      watchOff vs.watch_vec dst + watchSize vs.watch_vec dst ≤ p := by
    by_cases hdz : watchSize vs.watch_vec dst = 0
    · omega
    rcases hb.disjoint_all src dst hs_lt hd_lt hd_ne.symm
        (by rw [hb.src_sz]; have := hto.off_le_p; omega) (Nat.pos_of_ne_zero hdz) with
      ha | hb2
    · left; have := hb.src_off; have := hb.src_sz; omega
    · right; have := hto.off_le_p; have := hb.src_off; omega
  have hws_all : ∀ l < 2 * h.cur_vars.toNat,
      watchOff wvec' l = watchOff vs.watch_vec l ∧
      watchSize wvec' l ≤ watchSize vs.watch_vec l := fun l hl => by
    by_cases hld : l = dst
    · exact hld ▸ hws
    · exact ⟨(hows l hl hld).1, by rw [(hows l hl hld).2]; exact Nat.le_refl _⟩
  have hout_range : ∀ a b, b ≤ h.wlen.toNat → (watchSize vs.watch_vec dst = 0 ∨
      b ≤ watchOff vs.watch_vec dst ∨
      watchOff vs.watch_vec dst + watchSize vs.watch_vec dst ≤ a) →
      ∀ idx, a ≤ idx → idx < b → wstk'[idx]? = vs.watch_stk[idx]? := by
    intro a b hb2 hdis idx ha1 ha2
    have hcap := hb.bounds.wlen_le
    apply hout idx (by omega)
    rcases hdis with h0 | hlt | hgt
    · rw [h0]; omega
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  have hsrc_ws := hows src hs_lt hd_ne.symm
  have hsrc_wstk : ∀ idx, off ≤ idx → idx < end_v → wstk'[idx]? = vs.watch_stk[idx]? := by
    by_cases hoff_end : off = end_v
    · intro idx _ _; omega
    · refine hout_range off end_v hb.end_le_wlen (by
        by_cases hdz : watchSize vs.watch_vec dst = 0
        · exact Or.inl hdz
        · have hds := hb.disjoint_all src dst hs_lt hd_lt hd_ne.symm
            (by rw [hb.src_sz]; have := hb.off_le_end; omega) (Nat.pos_of_ne_zero hdz)
          rw [hb.src_off, hb.src_sz, show off + (end_v - off) = end_v by
            have := hb.off_le_end; omega] at hds
          exact Or.inr hds)
  have hslice_dst := hsl (hb.other_slices dst hd_lt hd_ne)
  have hother_sl : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
      WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena wstk' l
        (watchOff wvec' l) (watchSize wvec' l) := by
    intro l hl hls
    by_cases hld : l = dst
    · subst hld; exact hslice_dst
    · have hlws := hows l hl hld; rw [hlws.1, hlws.2]
      refine watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr) (fun idx _ =>
        hout_range (watchOff vs.watch_vec l)
          (watchOff vs.watch_vec l + watchSize vs.watch_vec l) (hb.other_bounds l hl hls)
          (by
            by_cases hdz : watchSize vs.watch_vec dst = 0
            · exact Or.inl hdz
            · exact Or.inr (hb.disjoint_all l dst hl hd_lt hld (by omega)
                (Nat.pos_of_ne_zero hdz))) _ (by omega) (by omega))
        (hb.other_slices l hl hls)
  have hst1 : TransLitHdrStep h0 h1 := by
    have hs := hb.hdr_step
    rw [TransLitHdrStep] at hs ⊢
    dsimp only [h1]; rw [hs]; cases h0; rfl
  have hvs1_wv : vs1.watch_vec = wvec' := rfl
  have hvs1_ws : vs1.watch_stk = wstk' := rfl
  have hvs1_ar : vs1.arena = vs.arena := rfl
  have hto1 : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h1 vs1 :=
    { base :=
        { hdr_step := hst1
          bounds := { hb.bounds with }
          lens := hl'
          nonactive_eq := fun a ha => by
            have h1ne : a ≠ .watch_stk := fun e => ha (e ▸ by decide)
            have h2ne : a ≠ .watch_vec := fun e => ha (e ▸ by decide)
            dsimp only [vs1]
            rw [ArrVals.get_set_ne _ h1ne wstk', ArrVals.get_set_ne vs h2ne wvec']
            exact hb.nonactive_eq a ha
          values_eq := hb.values_eq
          trail_pref := hb.trail_pref
          off_le_end := hb.off_le_end
          src_off := by rw [hvs1_wv]; exact hsrc_ws.1.trans hb.src_off
          src_sz := by rw [hvs1_wv]; exact hsrc_ws.2.trans hb.src_sz
          end_le_wlen := hb.end_le_wlen
          off_pos := hb.off_pos
          other_bounds := fun l hl hls => by
            rw [hvs1_wv]; have hw := hws_all l hl
            exact Nat.le_trans (by omega) (hb.other_bounds l hl hls)
          other_pos_off := fun l hl hls hp => by
            rw [hvs1_wv] at hp ⊢; have hw := hws_all l hl
            rw [hw.1]; exact hb.other_pos_off l hl hls (by omega)
          disjoint_all := fun l1 l2 h1l h2l hne hp1 hp2 => by
            rw [hvs1_wv] at hp1 hp2 ⊢
            obtain ⟨_, hw1s⟩ := hws_all l1 h1l; obtain ⟨_, hw2s⟩ := hws_all l2 h2l
            have hw1o := (hws_all l1 h1l).1; have hw2o := (hws_all l2 h2l).1
            rcases hb.disjoint_all l1 l2 h1l h2l hne (by omega) (by omega) with ha | hb2
            · exact Or.inl (by omega)
            · exact Or.inr (by omega)
          other_no_sent := fun l hl hls => by
            rw [hvs1_wv, hvs1_ws]
            exact watchSlice_ne_sentinel (hother_sl l hl hls)
          other_slices := fun l hl hls => by
            rw [hvs1_wv, hvs1_ws, hvs1_ar]
            exact hother_sl l hl hls
          other_watch_ok := fun hdm l hl hls => by
            rw [hvs1_wv, hvs1_ws, hvs1_ar]
            have h1 := hb.other_watch_ok hdm l hl hls
            by_cases hld : l = dst
            · subst hld
              have hs_sub := hsub_l (hb.other_slices l hl hls)
              exact ⟨(hs_sub.map _).nodup h1.1, fun pr hmem => h1.2 pr (hs_sub.mem hmem)⟩
            · have hlws := hows l hl hld
              rw [hlws.1, hlws.2]
              rw [Proofs.Dense.arenaWatchLargePairs_congr_slice fun idx hi =>
                hout_range (watchOff vs.watch_vec l)
                  (watchOff vs.watch_vec l + watchSize vs.watch_vec l) (hb.other_bounds l hl hls)
                  (by by_cases hdz : watchSize vs.watch_vec dst = 0
                      · exact Or.inl hdz
                      · exact Or.inr (hb.disjoint_all l dst hl hd_lt hld (by omega)
                          (Nat.pos_of_ne_zero hdz))) _ (by omega) (by omega)]
              exact h1 }
      off_le_p := hto.off_le_p
      p_le_end := hto.p_le_end
      red_le := hto.red_le
      src_pref := TombWatchSliceOk.mono (Nat.le_refl _) (by rw [hvs1_ar]; exact fun _ hr => hr)
        (fun idx ha _ => by rw [hvs1_ws]; exact hsrc_wstk idx ha (by have := hto.p_le_end; omega))
        hto.src_pref
      src_rem := watchSlice_relocate_same (Nat.le_refl _) (by rw [hvs1_ar]; exact fun _ hr => hr)
        (fun idx _ => by
          rw [hvs1_ws]
          exact hsrc_wstk (p + idx) (by have := hto.off_le_p; omega) (by omega))
        hto.src_rem
      src_pairs_eq := by
        rw [hvs1_ws, Proofs.Dense.arenaWatchLargePairs_congr_slice
          fun idx hi => hsrc_wstk (off + idx) (by omega) (by omega)]
        exact hto.src_pairs_eq }
  have hmt := hto1.mark_tomb (wu' := wu') (tc' := tc') hp_lt hs_lt
    ((hout p hp_wc hp_out).trans hget) hfl
  have h_h : ((h1.set_wusable wu').set_trans_cnt tc') =
      ((h.set_wusable wu').set_trans_cnt tc') := by
    cases h; rfl
  rw [h_h] at hmt
  exact hmt

public theorem TransOuterInv.of_reduced0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p end_v : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hsrc : src < 2 * h0.cur_vars.toNat)
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p end_v 0 h vs) :
    CoreWitnessInv F0 F_cur h vs ∧ DenseWatchLargeOk h vs :=
  hi.base.toWitness_of_src_clean hw0 hdm0 hcl0
    (by rw [hi.base.src_off, hi.base.src_sz]; exact hi.src_full_tomb.to_watchSlice)
    (fun hdm => by
      have hcv := hi.base.cur_vars_eq; have hal := hi.base.arena_len_eq
      have har := hi.base.arena_eq
      have hoom : h.oom = h0.oom := by rw [hi.base.hdr_step]; rfl
      rw [hi.base.src_off, hi.base.src_sz, hi.src_pairs_eq, hcv, hal, har, hoom]
      exact hwat0 hdm0 src hsrc)

/-! ## 3. Compaction Loop Invariant (`TransCompactInv`) -/

/-- Compaction loop invariant: `src` watch list `[off ..< q)` compacted from `[p ..< end_v)`. -/
public structure TransCompactInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (src off q p end_v reduced : Nat)
    (h : FullHdr) (vs : ArrVals) : Prop where
  base : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs
  q_range : off ≤ q ∧ q ≤ p ∧ p ≤ end_v
  red_le : p - q ≤ reduced
  comp_pref : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src off (q - off)
  comp_rem : TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
    src p (end_v - p) (reduced - (p - q))
  pairs_eq : arenaWatchLargePairs vs.watch_stk off (q - off) ++
      arenaWatchLargePairs vs.watch_stk p (end_v - p) =
    arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src) (watchSize vs0.watch_vec src)

public theorem TransCompactInv.init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off p_old end_v reduced : Nat}
    (hi : TransOuterInv F0 F_cur h0 vs0 src off p_old end_v reduced h vs) :
    TransCompactInv F0 F_cur h0 vs0 src off off off end_v reduced h vs :=
  { base := hi.base
    q_range := ⟨Nat.le_refl _, Nat.le_refl _, hi.base.off_le_end⟩
    red_le := by simp
    comp_pref := by simp only [Nat.sub_self]; exact .empty
    comp_rem := by simpa only [Nat.sub_self, Nat.sub_zero] using hi.src_full_tomb
    pairs_eq := by
      simp only [Nat.sub_self]
      rw [show arenaWatchLargePairs vs.watch_stk off 0 = [] from rfl, List.nil_append]
      exact hi.src_pairs_eq }

public theorem TransCompactInv.step_tomb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q p end_v reduced : Nat} {w0 : BitVec 32}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q p end_v reduced h vs)
    (hp : p < end_v) (hget : vs.watch_stk[p]? = some w0) (htomb : w0 = 0xFFFFFFFF#32) :
    TransCompactInv F0 F_cur h0 vs0 src off q (p + 1) end_v reduced h vs := by
  have hstep := hc.comp_rem.inv_step (by omega) hget
  subst htomb
  simp only [tr_tomb_bin_flag, ↓reduceIte] at hstep
  have hqr := hc.q_range; have hrl := hc.red_le; obtain ⟨_, htail⟩ := hstep
  exact
    { hc with
      q_range := by omega
      red_le := by omega
      comp_rem := by rwa [show end_v - p - 1 = end_v - (p + 1) by omega,
        show reduced - (p - q) - 1 = reduced - (p + 1 - q) by omega] at htail
      pairs_eq := by
        have h_eq : arenaWatchLargePairs vs.watch_stk p (end_v - p) =
            arenaWatchLargePairs vs.watch_stk (p + 1) (end_v - (p + 1)) := by
          rw [show end_v - p = (end_v - (p + 1)) + 1 by omega, tr_arenaWatchLargePairs_succ]
          simp only [hget, Option.getD_some, tr_tomb_bin_flag, ↓reduceIte]
        rw [← h_eq]; exact hc.pairs_eq }

public theorem TransCompactInv.step_bin {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q p end_v reduced : Nat} {w0 : BitVec 32}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q p end_v reduced h vs)
    (hp : p < end_v) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    (hget : vs.watch_stk[p]? = some w0) (hne : w0 ≠ 0xFFFFFFFF#32)
    (hflag : (w0 &&& 0x80000000#32) ≠ 0#32) :
    TransCompactInv F0 F_cur h0 vs0 src off (q + 1) (p + 1) end_v reduced h
      (vs.set .watch_stk (vs.watch_stk.set q w0)) := by
  have hstep := hc.comp_rem.inv_step (by omega) hget
  simp only [hflag, ↓reduceIte, hne] at hstep
  obtain ⟨hlt, hent, htail⟩ := hstep
  have hqr := hc.q_range
  have hqlen : q < vs.watch_stk.length := by
    have := hc.base.end_le_wlen; have := hc.base.bounds.wlen_le
    rw [hc.base.wstk_len]; omega
  let wstk' := vs.watch_stk.set q w0
  have hset_ne : ∀ idx, idx ≠ q → wstk'[idx]? = vs.watch_stk[idx]? :=
    fun idx hi => List.getElem?_set_ne hi.symm
  have hpref_old := watchSlice_relocate_same (p' := off) (Nat.le_refl _) (fun _ hr => hr)
    (fun idx hi => hset_ne (off + idx) (by omega)) hc.comp_pref
  have hpref := watchSlice_append hpref_old
    (by rw [show off + (q - off) = q by omega]
        exact .bin (List.getElem?_set_self hqlen) hflag hne hlt hent .empty)
  rw [show q - off + 1 = (q + 1) - off by omega] at hpref
  have hbase := hc.base.frame_wstk hsrc_lt (wu' := h.wusable) (tc' := h.trans_cnt)
    List.length_set (fun idx ho => hset_ne idx (by omega))
  have h_h : ((h.set_wusable h.wusable).set_trans_cnt h.trans_cnt) = h := by cases h; rfl
  rw [h_h] at hbase
  exact
    { base := hbase
      q_range := by omega
      red_le := by have := hc.red_le; omega
      comp_pref := hpref
      comp_rem := by
        rw [show p + 1 - (q + 1) = p - q by omega]
        exact TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
          (fun idx ha _ => hset_ne idx (by omega))
          (by rwa [show end_v - p - 1 = end_v - (p + 1) by omega] at htail)
      pairs_eq := by
        have h1 : arenaWatchLargePairs wstk' off (q + 1 - off) =
            arenaWatchLargePairs vs.watch_stk off (q - off) := by
          rw [show q + 1 - off = (q - off) + 1 by
              omega, arenaWatchLargePairs_append_watch hpref_old,
            show off + (q - off) = q by omega, Proofs.Dense.arenaWatchLargePairs_congr_slice
              fun idx hi => hset_ne (off + idx) (by omega)]
          have hb1 : arenaWatchLargePairs wstk' q 1 = [] := by
            rw [tr_arenaWatchLargePairs_succ, List.getElem?_set_self hqlen, Option.getD_some]
            simp only [hflag, ↓reduceIte]; rfl
          rw [hb1, List.append_nil]
        have h2 : arenaWatchLargePairs wstk' (p + 1) (end_v - (p + 1)) =
            arenaWatchLargePairs vs.watch_stk p (end_v - p) := by
          rw [show end_v - p = (end_v - (p + 1)) + 1 by omega, tr_arenaWatchLargePairs_succ,
            hget, Option.getD_some]
          simp only [hflag, ↓reduceIte]
          exact Proofs.Dense.arenaWatchLargePairs_congr_slice fun idx _ =>
            hset_ne (p + 1 + idx) (by omega)
        have hws_eq : (vs.set .watch_stk wstk').watch_stk = wstk' := rfl
        rw [hws_eq, h1, h2]; exact hc.pairs_eq }

public theorem TransCompactInv.step_large {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q p end_v reduced : Nat} {w0 : BitVec 32}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q p end_v reduced h vs)
    (hp : p < end_v) (hsrc_lt : src < 2 * h.cur_vars.toNat)
    (hget : vs.watch_stk[p]? = some w0) (hflag : (w0 &&& 0x80000000#32) = 0#32) :
    p + 1 < end_v ∧ ∃ w1 : BitVec 32, vs.watch_stk[p + 1]? = some w1 ∧
      let wstk' := (vs.watch_stk.set q w0).set (q + 1) w1
      TransCompactInv F0 F_cur h0 vs0 src off (q + 2) (p + 2) end_v reduced h
        (vs.set .watch_stk wstk') := by
  have hstep := hc.comp_rem.inv_step (by omega) hget
  simp only [hflag, ↓reduceIte] at hstep
  obtain ⟨hle, cr, hcr_get, hcr_lt, hcr_ref, htail⟩ := hstep
  have hqr := hc.q_range
  refine ⟨by omega, cr, hcr_get, ?_⟩
  have hqlen : q < vs.watch_stk.length := by
    have := hc.base.end_le_wlen; have := hc.base.bounds.wlen_le
    rw [hc.base.wstk_len]; omega
  have hq1len : q + 1 < (vs.watch_stk.set q w0).length := by
    have := hc.base.end_le_wlen; have := hc.base.bounds.wlen_le
    rw [List.length_set, hc.base.wstk_len]; omega
  let wstk' := (vs.watch_stk.set q w0).set (q + 1) cr
  have hset_ne : ∀ idx, idx ≠ q → idx ≠ q + 1 → wstk'[idx]? = vs.watch_stk[idx]? :=
    fun idx h0n h1n => (List.getElem?_set_ne h1n.symm).trans (List.getElem?_set_ne h0n.symm)
  have hget_q : wstk'[q]? = some w0 :=
    (List.getElem?_set_ne (by omega : q + 1 ≠ q)).trans (List.getElem?_set_self hqlen)
  have hpref_old := watchSlice_relocate_same (p' := off) (Nat.le_refl _) (fun _ hr => hr)
    (fun idx hi => hset_ne (off + idx) (by omega) (by omega)) hc.comp_pref
  have hpref := watchSlice_append hpref_old
    (by rw [show off + (q - off) = q by omega]
        exact .large hget_q (List.getElem?_set_self hq1len) hflag hcr_lt hcr_ref .empty)
  rw [show q - off + 2 = (q + 2) - off by omega] at hpref
  have hbase := hc.base.frame_wstk hsrc_lt (wu' := h.wusable) (tc' := h.trans_cnt)
    (by simp only [wstk', List.length_set]) (fun idx ho => hset_ne idx (by omega) (by omega))
  have h_h : ((h.set_wusable h.wusable).set_trans_cnt h.trans_cnt) = h := by cases h; rfl
  rw [h_h] at hbase
  exact
    { base := hbase
      q_range := by omega
      red_le := by have := hc.red_le; omega
      comp_pref := hpref
      comp_rem := by
        rw [show p + 2 - (q + 2) = p - q by omega]
        exact TombWatchSliceOk.mono (Nat.le_refl _) (fun _ hr => hr)
          (fun idx ha _ => hset_ne idx (by omega) (by omega))
          (by rwa [show end_v - p - 2 = end_v - (p + 2) by omega] at htail)
      pairs_eq := by
        have h1 : arenaWatchLargePairs wstk' off (q + 2 - off) =
            arenaWatchLargePairs vs.watch_stk off (q - off) ++ [(w0, cr)] := by
          rw [show q + 2 - off = (q - off) + 2 by omega,
            Proofs.Dense.arenaWatchLargePairs_append_pair hpref_old
              (by rw [show off + (q - off) = q by omega]; exact hget_q)
              (by rw [show off + (q - off) + 1 = q + 1 by omega]
                  exact List.getElem?_set_self hq1len) hflag,
            Proofs.Dense.arenaWatchLargePairs_congr_slice
              fun idx hi => hset_ne (off + idx) (by omega) (by omega)]
        have h2 : arenaWatchLargePairs vs.watch_stk p (end_v - p) =
            (w0, cr) :: arenaWatchLargePairs wstk' (p + 2) (end_v - (p + 2)) := by
          rw [show end_v - p = ((end_v - (p + 2)) + 1) + 1 by omega,
            tr_arenaWatchLargePairs_succ]
          simp only [hget, hcr_get, Option.getD_some, hflag, ↓reduceIte]
          congr 1
          exact (Proofs.Dense.arenaWatchLargePairs_congr_slice fun idx _ =>
            hset_ne (p + 2 + idx) (by omega) (by omega)).symm
        have hws_eq : (vs.set .watch_stk wstk').watch_stk = wstk' := rfl
        rw [hws_eq, h1, ← hc.pairs_eq, h2]
        simp only [List.append_assoc, List.cons_append, List.nil_append] }

public theorem TransCompactInv.at_end {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q end_v reduced : Nat}
    (hc : TransCompactInv F0 F_cur h0 vs0 src off q end_v end_v reduced h vs) :
    q = end_v - reduced ∧ off ≤ end_v - reduced ∧ end_v - reduced ≤ end_v ∧
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (end_v - off - reduced) ∧
    arenaWatchLargePairs vs.watch_stk off (end_v - off - reduced) =
      arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src)
        (watchSize vs0.watch_vec src) := by
  have hqr := hc.q_range; have hrl := hc.red_le
  have hz : reduced - (end_v - q) = 0 := by
    have hr := hc.comp_rem; rw [Nat.sub_self] at hr; exact hr.eq_zero_of_rem0
  have hq : q = end_v - reduced := by omega
  have hp := hc.comp_pref
  have hpeq := hc.pairs_eq
  rw [Nat.sub_self] at hpeq
  change arenaWatchLargePairs vs.watch_stk off (q - off) ++ [] = _ at hpeq
  rw [List.append_nil, hq, show end_v - reduced - off = end_v - off - reduced by omega] at hpeq
  rw [hq, show end_v - reduced - off = end_v - off - reduced by omega] at hp
  exact ⟨hq, by omega, by omega, hp, hpeq⟩

public theorem TransOuterBase.sentinel_fill_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off q_start q end_v : Nat}
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hsrc_lt : src < 2 * h.cur_vars.toNat) (hq : off ≤ q_start ∧ q_start ≤ q ∧ q < end_v)
    (hsl : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (q_start - off)) :
    let vs' := vs.set .watch_stk (vs.watch_stk.set q 0xFFFFFFFF#32)
    TransOuterBase F0 F_cur h0 vs0 src off end_v h vs' ∧
    WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs'.arena vs'.watch_stk
      src off (q_start - off) ∧
    arenaWatchLargePairs vs'.watch_stk off (q_start - off) =
      arenaWatchLargePairs vs.watch_stk off (q_start - off) := by
  intro vs'
  have hbase := hb.frame_wstk hsrc_lt (wu' := h.wusable) (tc' := h.trans_cnt)
    (wstk' := vs.watch_stk.set q 0xFFFFFFFF#32)
    List.length_set (fun idx ho => by
      have := hq.1; have := hq.2.1; have := hq.2.2
      exact List.getElem?_set_ne (by rcases ho with h1 | h2 <;> omega))
  have h_h : ((h.set_wusable h.wusable).set_trans_cnt h.trans_cnt) = h := by cases h; rfl
  rw [h_h] at hbase
  exact ⟨hbase, watchSlice_relocate_same (p' := off) (Nat.le_refl _) (fun _ hr => hr)
    (fun idx hi => List.getElem?_set_ne (i := q) (by have := hq.1; have := hq.2.1; omega)) hsl,
    Proofs.Dense.arenaWatchLargePairs_congr_slice fun idx hi =>
      List.getElem?_set_ne (i := q) (by have := hq.1; have := hq.2.1; omega)⟩

public theorem TransOuterBase.of_compact_done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {src off end_v reduced : Nat}
    {wu' nb' : BitVec 64}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hwat0 : DenseWatchLargeOk h0 vs0)
    (hdm0 : h0.dense_mode = 0#64) (hcl0 : h0.cur_level = 0#64)
    (hb : TransOuterBase F0 F_cur h0 vs0 src off end_v h vs)
    (hsrc_lt : src < 2 * h.cur_vars.toNat) (hred : reduced ≤ end_v - off)
    (hsl : WatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk
      src off (end_v - off - reduced))
    (hpairs : arenaWatchLargePairs vs.watch_stk off (end_v - off - reduced) =
      arenaWatchLargePairs vs0.watch_stk (watchOff vs0.watch_vec src)
        (watchSize vs0.watch_vec src)) :
    let new_sz := BitVec.ofNat 32 ((end_v - off) - reduced)
    let h' := (h.set_wusable wu').set_num_binary nb'
    let vs' := vs.set .watch_vec (vs.watch_vec.set (2 * src + 1) new_sz)
    TransLitHdrStep h0 h' ∧ DenseHdrBounds h' ∧ ArrLensOk h' transLitArrs vs' ∧
    CoreWitnessInv F0 F_cur h' vs' ∧ DenseWatchLargeOk h' vs' := by
  intro new_sz h' vs'
  have hnw : new_sz.toNat = end_v - off - reduced := by
    have h1 := hb.end_le_wlen; have h2 := hb.bounds.wlen_le; have h3 := hb.bounds.wcap_lt
    unfold dimacsBound at h3
    dsimp only [new_sz]
    rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hwv_len : 2 * src + 1 < vs.watch_vec.length := by
    change 2 * src + 1 < (vs.get .watch_vec).length
    rw [hb.lens .watch_vec (by decide)]; simp only [expectedArrLen]
    have := hb.bounds.cur_vars_le; omega
  have hvs'_wv : vs'.watch_vec = vs.watch_vec.set (2 * src + 1) new_sz := rfl
  have hvs'_ws : vs'.watch_stk = vs.watch_stk := rfl
  have hvs'_ar : vs'.arena = vs.arena := rfl
  have hwv_even : ∀ l < 2 * h.cur_vars.toNat,
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l := fun l _ =>
    congrArg (fun o : Option (BitVec 32) => (o.getD 0#32).toNat)
      (List.getElem?_set_ne (by omega : 2 * src + 1 ≠ 2 * l))
  have hwv_odd_ne : ∀ l < 2 * h.cur_vars.toNat, l ≠ src →
      watchSize vs'.watch_vec l = watchSize vs.watch_vec l := fun l _ hls =>
    congrArg (fun o : Option (BitVec 32) => (o.getD 0#32).toNat)
      (List.getElem?_set_ne (by omega : 2 * src + 1 ≠ 2 * l + 1))
  have hsrc_off' : watchOff vs'.watch_vec src = off := (hwv_even src hsrc_lt).trans hb.src_off
  have hsrc_sz' : watchSize vs'.watch_vec src = end_v - off - reduced := by
    unfold watchSize
    change ((vs.watch_vec.set (2 * src + 1) new_sz)[2 * src + 1]?.getD 0#32).toNat = _
    rw [List.getElem?_set_self hwv_len]; simp [hnw]
  have hsl' : WatchSliceOk F_cur h'.cur_vars.toNat h'.arena_len.toNat vs'.arena vs'.watch_stk
      src (watchOff vs'.watch_vec src) (watchSize vs'.watch_vec src) := by
    rw [hsrc_off', hsrc_sz']
    exact watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr) (fun _ _ => rfl) hsl
  have hws : ∀ l < 2 * h.cur_vars.toNat,
      watchOff vs'.watch_vec l = watchOff vs.watch_vec l ∧
      watchSize vs'.watch_vec l ≤ watchSize vs.watch_vec l := fun l hl => by
    by_cases hls : l = src
    · subst hls; rw [hsrc_off', hsrc_sz', hb.src_off, hb.src_sz]; exact ⟨rfl, by omega⟩
    · exact ⟨hwv_even l hl, by rw [hwv_odd_ne l hl hls]; exact Nat.le_refl _⟩
  have hst' : TransLitHdrStep h0 h' := by
    have hs := hb.hdr_step; rw [TransLitHdrStep] at hs ⊢; dsimp only [h']; rw [hs]; cases h0; rfl
  have hbnds' : DenseHdrBounds h' := { hb.bounds with }
  have hlens' : ArrLensOk h' transLitArrs vs' :=
    arrLensOk_congr_hdr (by cases h; rfl) (arrLensOk_set hb.lens List.length_set)
  have := hb.off_le_end
  have hb' : TransOuterBase F0 F_cur h0 vs0 src off (end_v - reduced) h' vs' :=
    { hdr_step := hst'
      bounds := hbnds'
      lens := hlens'
      nonactive_eq := fun a ha => by
        have hne : a ≠ .watch_vec := fun e => ha (e ▸ by decide)
        exact (ArrVals.get_set_ne vs hne _).trans (hb.nonactive_eq a ha)
      values_eq := hb.values_eq
      trail_pref := hb.trail_pref
      off_le_end := by omega
      src_off := hsrc_off'
      src_sz := by rw [hsrc_sz']; omega
      end_le_wlen := Nat.le_trans (by omega) hb.end_le_wlen
      off_pos := hb.off_pos
      other_bounds := fun l hl hls => by
        rw [(hws l hl).1]; have := (hws l hl).2
        exact Nat.le_trans (by omega) (hb.other_bounds l hl hls)
      other_pos_off := fun l hl hls hp => by
        rw [(hws l hl).1]; have := (hws l hl).2; exact hb.other_pos_off l hl hls (by omega)
      disjoint_all := fun l1 l2 h1l h2l hne hp1 hp2 => by
        obtain ⟨_, hw1s⟩ := hws l1 h1l; obtain ⟨_, hw2s⟩ := hws l2 h2l
        have hw1o := (hws l1 h1l).1; have hw2o := (hws l2 h2l).1
        exact Or.imp (fun ha => by omega) (fun hb2 => by omega)
          (hb.disjoint_all l1 l2 h1l h2l hne (by omega) (by omega))
      other_no_sent := fun l hl hls => by
        rw [hwv_even l hl, hwv_odd_ne l hl hls]; exact hb.other_no_sent l hl hls
      other_slices := fun l hl hls => by
        rw [hwv_even l hl, hwv_odd_ne l hl hls]
        exact watchSlice_relocate_same (Nat.le_refl _) (fun _ hr => hr)
          (fun _ _ => rfl) (hb.other_slices l hl hls)
      other_watch_ok := fun hdm l hl hls => by
        rw [hwv_even l hl, hwv_odd_ne l hl hls]
        exact hb.other_watch_ok hdm l hl hls }
  exact ⟨hst', hbnds', hlens', hb'.toWitness_of_src_clean hw0 hdm0 hcl0 hsl'
    (fun hdm => by
      have hcv := hb'.cur_vars_eq; have hal := hb'.arena_len_eq
      have har := hb'.arena_eq; have hoom : h'.oom = h0.oom := by rw [hb'.hdr_step]; rfl
      rw [hsrc_off', hsrc_sz', hvs'_ws, hpairs, hcv, hal, har, hoom]
      exact hwat0 hdm0 src (hb.cur_vars_eq ▸ hsrc_lt))⟩

/-! ## 4. BFS & Rollback Invariant (`TransUnrollInv`) -/

/-- Unroll/BFS invariant for `kissat_transitive_reduce_literal`. -/
public structure TransUnrollInv (F0 : CNF Nat) (F_cur : List (List Nat))
    (h0 : FullHdr) (vs0 : ArrVals) (h_pre : FullHdr) (vs_pre : ArrVals)
    (src saved : Nat) (h : FullHdr) (vs : ArrVals) : Prop where
  hdr_eq : h = h_pre.set_trail_end h.trail_end
  bounds : DenseHdrBounds h
  lens : ArrLensOk h transLitArrs vs
  arrs_eq : ∀ a, a ≠ .values → a ≠ .trail → vs a = vs_pre a
  saved_eq : saved = h_pre.trail_end.toNat
  saved_le_te : saved ≤ h.trail_end.toNat
  trl_pres : ∀ i < saved, vs.trail[i]? = vs_pre.trail[i]?
  vals_pres : ∀ l < 2 * h_pre.cur_vars.toNat,
    vs_pre.values[l]?.getD 0#8 ≠ 0#8 → vs.values[l]?.getD 0#8 = vs_pre.values[l]?.getD 0#8
  vals_hi_pres : ∀ l, 2 * h_pre.cur_vars.toNat ≤ l → vs.values[l]? = vs_pre.values[l]?
  bfs_trl_inv : ∀ i, saved ≤ i → i < h.trail_end.toNat →
    ∃ l : BitVec 32, vs.trail[i]? = some l ∧ l.toNat < 2 * h_pre.cur_vars.toNat ∧
      vs_pre.values[l.toNat]?.getD 0#8 = 0#8 ∧ vs.values[l.toNat]?.getD 0#8 = 1#8 ∧
      vs.values[l.toNat ^^^ 1]?.getD 0#8 = 0xFF#8 ∧
      (cnfOfClauses F_cur).EntailsClause (cnfClause [src, l.toNat])
  bfs_vars_nodup : ∀ i j, saved ≤ i → i < j → j < h.trail_end.toNat →
    (vs.trail[i]?.getD 0#32).toNat / 2 ≠ (vs.trail[j]?.getD 0#32).toNat / 2
  vals_only_trl : ∀ l < 2 * h_pre.cur_vars.toNat,
    vs_pre.values[l]?.getD 0#8 = 0#8 → vs.values[l]?.getD 0#8 ≠ 0#8 →
    ∃ i, saved ≤ i ∧ i < h.trail_end.toNat ∧
      ((vs.trail[i]?.getD 0#32).toNat = l ∨ (vs.trail[i]?.getD 0#32).toNat ^^^ 1 = l)

public theorem TransUnrollInv.vals_domain {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved l : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hl : l < 2 * h_pre.cur_vars.toNat) :
    vs.values[l]?.getD 0#8 = 0#8 ∨ vs.values[l]?.getD 0#8 = 1#8 ∨
    vs.values[l]?.getD 0#8 = 0xFF#8 := by
  by_cases h0v : vs_pre.values[l]?.getD 0#8 = 0#8
  · by_cases hcur : vs.values[l]?.getD 0#8 = 0#8; · exact Or.inl hcur
    obtain ⟨i, hi1, hi2, he⟩ := hu.vals_only_trl l hl h0v hcur
    obtain ⟨lit, hget, _, _, hv1, hvff, _⟩ := hu.bfs_trl_inv i hi1 hi2
    rw [show (vs.trail[i]?.getD 0#32).toNat = lit.toNat by simp [hget]] at he
    rcases he with rfl | rfl <;> first | exact Or.inr (Or.inl hv1) | exact Or.inr (Or.inr hvff)
  · rw [hu.vals_pres l hl h0v, hpre_vals]; exact hw0.vals_domain l (hpre_cv ▸ hl)

public theorem TransUnrollInv.trail_end_lt_of_unassigned {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_trl : ∀ i < h0.trail_end.toNat, vs_pre.trail[i]? = vs0.trail[i]?)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hzero : vs.values[ot]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h_pre.cur_vars.toNat := by
  have hs_te : saved = h0.trail_end.toNat := by rw [hu.saved_eq, hpre_te]
  have htr : ∀ i < saved, (vs.trail[i]?.getD 0#32).toNat = (vs0.trail[i]?.getD 0#32).toNat :=
    fun i hi => by rw [hu.trl_pres i hi, hpre_trl i (hs_te ▸ hi)]
  have hcross : ∀ a b, a < saved → saved ≤ b → b < h.trail_end.toNat →
      (vs.trail[a]?.getD 0#32).toNat / 2 ≠ (vs.trail[b]?.getD 0#32).toNat / 2 := by
    intro a b ha hb1 hb2 hij
    obtain ⟨lit, hget, hlt, hpre0, _, _, _⟩ := hu.bfs_trl_inv b hb1 hb2
    have hta := hw0.trail_vals_true a (hs_te ▸ ha)
    rw [htr a ha, show (vs.trail[b]?.getD 0#32).toNat = lit.toNat by simp [hget]] at hij
    rcases (litVar_eq_iff _ _).mp hij.symm with heq | heq
    · rw [← heq, ← hpre_vals, hpre0] at hta; cases hta
    · have hf := (hw0.vals_neg_iff _ (hpre_cv ▸ hlt)).mpr
        (by rw [show lit.toNat ^^^ 1 = (vs0.trail[a]?.getD 0#32).toNat by
          rw [heq]; exact litNeg_litNeg _]; exact hta)
      rw [← hpre_vals, hpre0] at hf; cases hf
  refine inj_lt_of_missing (fun i => (vs.trail[i]?.getD 0#32).toNat / 2) ?_ ?_
    (by omega : ot / 2 < h_pre.cur_vars.toNat) ?_
  · intro i j hi hj hij
    by_cases his : i < saved <;> by_cases hjs : j < saved
    · rw [htr i his, htr j hjs] at hij
      exact hw0.trail_vars_nodup i j (hs_te ▸ his) (hs_te ▸ hjs) hij
    · exact False.elim (hcross i j his (by omega) hj hij)
    · exact False.elim (hcross j i hjs (by omega) hi hij.symm)
    · rcases Nat.lt_trichotomy i j with hlt | rfl | hgt
      · exact False.elim (hu.bfs_vars_nodup i j (by omega) hlt hj hij)
      · rfl
      · exact False.elim (hu.bfs_vars_nodup j i (by omega) hgt hi hij.symm)
  · intro i hi
    by_cases his : i < saved
    · rw [htr i his, hpre_cv]; have := hw0.trail_lits_lt i (hs_te ▸ his); omega
    · obtain ⟨_, hget, _, _⟩ := hu.bfs_trl_inv i (by omega) hi; simp [hget]; omega
  · intro i hi hij
    by_cases his : i < saved
    · have hpre_nz : vs_pre.values[ot]?.getD 0#8 ≠ 0#8 := by
        rw [hpre_vals]; intro hz; rw [htr i his] at hij
        have hta := hw0.trail_vals_true i (hs_te ▸ his)
        rcases (litVar_eq_iff _ _).mp hij with heq | heq
        · rw [heq, hz] at hta; cases hta
        · change (vs0.trail[i]?.getD 0#32).toNat = ot ^^^ 1 at heq
          have hneg := (hw0.vals_neg_iff ot (hpre_cv ▸ hot)).mpr (by rw [← heq]; exact hta)
          rw [hz] at hneg; cases hneg
      rw [hu.vals_pres ot hot hpre_nz] at hzero; exact hpre_nz hzero
    · obtain ⟨lit, hget, _, _, hv1, hvff, _⟩ := hu.bfs_trl_inv i (by omega) hi
      simp [hget] at hij; rcases (litVar_eq_iff _ _).mp hij with heq | heq
      · rw [heq, hzero] at hv1; cases hv1
      · change lit.toNat = ot ^^^ 1 at heq
        rw [show lit.toNat ^^^ 1 = ot by rw [heq]; exact litNeg_litNeg ot, hzero] at hvff
        cases hvff

private theorem pre_xor_zero {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre : FullHdr} {vs0 vs_pre : ArrVals} {l : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0)
    (hpv : vs_pre.values = vs0.values) (hpcv : h_pre.cur_vars = h0.cur_vars)
    (hl : l < 2 * h_pre.cur_vars.toNat) (h0v : vs_pre.values[l]?.getD 0#8 = 0#8) :
    vs_pre.values[l ^^^ 1]?.getD 0#8 = 0#8 := by
  rw [hpv] at h0v ⊢
  rcases hw0.vals_domain (l ^^^ 1) (hpcv ▸ litNeg_lt_two_mul hl) with h0 | h1 | hff
  · exact h0
  · have hneg := (hw0.vals_neg_iff l (hpcv ▸ hl)).mpr h1
    rw [h0v] at hneg; cases hneg
  · have hneg := (hw0.vals_neg_iff (l ^^^ 1) (hpcv ▸ litNeg_lt_two_mul hl)).mp hff
    change vs0.values[(l ^^^ 1) ^^^ 1]?.getD 0#8 = 1#8 at hneg
    rw [show (l ^^^ 1) ^^^ 1 = l from litNeg_litNeg l, h0v] at hneg; cases hneg

public theorem TransUnrollInv.init {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre : FullHdr} {vs0 vs_pre : ArrVals} {src : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hb_pre : DenseHdrBounds h_pre)
    (hl_pre : ArrLensOk h_pre transLitArrs vs_pre)
    (hpre_vals : vs_pre.values = vs0.values) (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hsrc_lt : src < 2 * h_pre.cur_vars.toNat) (hsrc0 : vs_pre.values[src]?.getD 0#8 = 0#8) :
    let saved := h_pre.trail_end.toNat; let not_src := src ^^^ 1
    let vals2 := (vs_pre.values.set not_src 1#8).set src 0xFF#8
    let trl1 := vs_pre.trail.set saved (BitVec.ofNat 32 not_src)
    let h' := h_pre.set_trail_end (h_pre.trail_end + 1#64)
    let vs' := (vs_pre.set .values vals2).set .trail trl1
    saved < h_pre.cur_vars.toNat ∧
    TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h' vs' ∧
    saved < h'.trail_end.toNat := by
  intro saved not_src vals2 trl1 h' vs'
  have hte_lt : saved < h_pre.cur_vars.toNat := by
    rw [show saved = h_pre.trail_end.toNat from rfl, hpre_te, hpre_cv]
    exact coreWitnessInv_trail_end_lt_of_unassigned hw0 (hpre_cv ▸ hsrc_lt) (hpre_vals ▸ hsrc0)
  have hnot_lt := litNeg_lt_two_mul hsrc_lt; have hnot_ne : not_src ≠ src := litNeg_ne_self src
  have hnot0 := pre_xor_zero hw0 hpre_vals hpre_cv hsrc_lt hsrc0
  have hmx := hb_pre.cur_vars_le; have hmv := hb_pre.max_vars_lt
  have hbv_not : (BitVec.ofNat 32 not_src).toNat = not_src :=
    tr_bv32_ofNat_eq (by unfold dimacsBound at hmv; omega)
  have hv_len : vs_pre.values.length = 2 * h_pre.max_vars.toNat := by
    change (vs_pre.get .values).length = _; exact hl_pre .values (by decide)
  have htrl_len : vs_pre.trail.length = h_pre.max_vars.toNat := by
    change (vs_pre.get .trail).length = _; exact hl_pre .trail (by decide)
  have hte_eq : h'.trail_end = h_pre.trail_end + 1#64 := by rfl
  have hte1 : (h_pre.trail_end + 1#64).toNat = saved + 1 :=
    tr_bv64_add1 (by unfold dimacsBound at hmv; omega)
  have hte'_nat : h'.trail_end.toNat = saved + 1 := by rw [hte_eq, hte1]
  have hvs'_vals : vs'.values = vals2 := rfl
  have hvs'_trl : vs'.trail = trl1 := rfl
  have hb' : DenseHdrBounds h' :=
    { hb_pre with
      trail_end_le := by
        have hcv' : h'.cur_vars = h_pre.cur_vars := rfl
        rw [hte'_nat, hcv']; omega
      propagated_le := by
        rw [hte'_nat]
        have : h'.propagated = h_pre.propagated := rfl
        rw [this]; have := hb_pre.propagated_le; omega }
  have hl' : ArrLensOk h' transLitArrs vs' :=
    arrLensOk_congr_hdr (by cases h_pre; rfl)
      (arrLensOk_set (arrLensOk_set hl_pre (by
        change vals2.length = (vs_pre.get .values).length
        rw [List.length_set, List.length_set]; rfl))
        (by
        change trl1.length = ((vs_pre.set .values vals2).get .trail).length
        rw [List.length_set]; rfl))
  refine ⟨hte_lt,
    { hdr_eq := by simp [h', FullHdr.set_trail_end]
      bounds := hb'
      lens := hl'
      arrs_eq := fun a hv ht => by
        rw [ArrVals.get_set_ne _ ht trl1, ArrVals.get_set_ne vs_pre hv vals2]
      saved_eq := rfl
      saved_le_te := by rw [hte'_nat]; omega
      trl_pres := fun i hi => by
        rw [hvs'_trl]; exact List.getElem?_set_ne (by omega)
      vals_pres := fun l hl hnz => by
        rw [hvs'_vals]; exact getD_set2_ne (fun e => hnz (e ▸ hnot0)) (fun e => hnz (e ▸ hsrc0))
      vals_hi_pres := fun l hl => by
        rw [hvs'_vals]
        exact (List.getElem?_set_ne (by omega)).trans (List.getElem?_set_ne (by omega))
      bfs_trl_inv := fun i hi1 hi2 => by
        rw [hte'_nat] at hi2
        have hi : i = saved := by omega
        subst hi
        rw [hvs'_trl, hvs'_vals]
        refine ⟨BitVec.ofNat 32 not_src, List.getElem?_set_self (by rw [htrl_len]; omega),
          hbv_not.symm ▸ hnot_lt, hbv_not.symm ▸ hnot0, ?_, ?_,
          hbv_not.symm ▸ entails_pair_taut src⟩
        · rw [hbv_not, List.getElem?_set_ne hnot_ne.symm,
            List.getElem?_set_self (by rw [hv_len]; omega)]; rfl
        · rw [hbv_not, show (src ^^^ 1) ^^^ 1 = src from litNeg_litNeg src,
            List.getElem?_set_self (by rw [List.length_set, hv_len]; omega)]; rfl
      bfs_vars_nodup := fun i j hi1 hij hj2 => by rw [hte'_nat] at hj2; omega
      vals_only_trl := fun l hl hpre0 hcur => by
        rw [hvs'_vals] at hcur
        have hmem : l = not_src ∨ l = src := Classical.byContradiction fun hc => by
          simp only [not_or] at hc
          rw [getD_set2_ne hc.1 hc.2, hpre0] at hcur; exact hcur rfl
        have hg : (vs'.trail[saved]?.getD 0#32).toNat = not_src := by
          rw [hvs'_trl, List.getElem?_set_self (by rw [htrl_len]; omega)]; simp [hbv_not]
        refine ⟨saved, Nat.le_refl _, by rw [hte'_nat]; omega, ?_⟩; rw [hg]
        exact hmem.elim (fun h1 => Or.inl h1.symm)
          fun h1 => Or.inr (by rw [h1]; exact litNeg_litNeg src) }, by rw [hte'_nat]; omega⟩

public theorem TransUnrollInv.push {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_te : h_pre.trail_end = h0.trail_end)
    (hpre_trl : ∀ i < h0.trail_end.toNat, vs_pre.trail[i]? = vs0.trail[i]?)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hzero : vs.values[ot]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ot])) :
    let te := h.trail_end.toNat; let vals2 := (vs.values.set ot 1#8).set (ot ^^^ 1) 0xFF#8
    let trl1 := vs.trail.set te (BitVec.ofNat 32 ot)
    let h' := h.set_trail_end (h.trail_end + 1#64)
    let vs' := (vs.set .values vals2).set .trail trl1
    te < h_pre.cur_vars.toNat ∧
    TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h' vs' := by
  intro te vals2 trl1 h' vs'
  have hte_lt := hu.trail_end_lt_of_unassigned hw0 hpre_vals hpre_te hpre_trl hpre_cv hot hzero
  have hnot_lt : ot ^^^ 1 < 2 * h_pre.cur_vars.toNat := litNeg_lt_two_mul hot
  have hnot_ne : ot ≠ ot ^^^ 1 := (litNeg_ne_self ot).symm
  have hpre_ot0 : vs_pre.values[ot]?.getD 0#8 = 0#8 := Classical.byContradiction fun hnz => by
    rw [hu.vals_pres ot hot hnz] at hzero; exact hnz hzero
  have hpre_not0 := pre_xor_zero hw0 hpre_vals hpre_cv hot hpre_ot0
  have hcv_eq : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv_eq : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv_eq ▸ hmv_eq ▸ hu.bounds.cur_vars_le
  have hmv : h_pre.max_vars.toNat < 2 * dimacsBound := hmv_eq ▸ hu.bounds.max_vars_lt
  have hbv_ot : (BitVec.ofNat 32 ot).toNat = ot :=
    tr_bv32_ofNat_eq (by unfold dimacsBound at hmv; omega)
  have hv_len : vs.values.length = 2 * h_pre.max_vars.toNat := by
    change (vs.get .values).length = _; rw [hu.lens .values (by decide)]
    simp only [expectedArrLen, hmv_eq]
  have htrl_len : vs.trail.length = h_pre.max_vars.toNat := by
    change (vs.get .trail).length = _; rw [hu.lens .trail (by decide)]
    simp only [expectedArrLen, hmv_eq]
  have hte_eq : h'.trail_end = h.trail_end + 1#64 := rfl
  have hte1 : (h.trail_end + 1#64).toNat = te + 1 :=
    tr_bv64_add1 (by unfold dimacsBound at hmv; omega)
  have hte'_nat : h'.trail_end.toNat = te + 1 := by rw [hte_eq, hte1]
  have hvs'_vals : vs'.values = vals2 := rfl
  have hvs'_trl : vs'.trail = trl1 := rfl
  have hmiss : ∀ i, saved ≤ i → i < te → (vs.trail[i]?.getD 0#32).toNat / 2 ≠ ot / 2 := by
    intro i hi1 hi2 heq; obtain ⟨lit, hget, _, _, hv1, hvff, _⟩ := hu.bfs_trl_inv i hi1 hi2
    simp [hget] at heq; rcases (litVar_eq_iff _ _).mp heq with hl | hl
    · rw [hl, hzero] at hv1; cases hv1
    · change lit.toNat = ot ^^^ 1 at hl
      rw [show lit.toNat ^^^ 1 = ot by rw [hl]; exact litNeg_litNeg ot, hzero] at hvff; cases hvff
  refine ⟨hte_lt,
    { hdr_eq := by
        have h_eq := hu.hdr_eq
        dsimp only [h']
        rw [h_eq]; cases h_pre; rfl
      bounds :=
        { hu.bounds with
          trail_end_le := by
            have hcv' : h'.cur_vars = h_pre.cur_vars := hcv_eq
            rw [hte'_nat, hcv']; omega
          propagated_le := by
            rw [hte'_nat]
            have : h'.propagated = h.propagated := rfl
            rw [this]; have := hu.bounds.propagated_le; omega }
      lens := arrLensOk_congr_hdr (by cases h; rfl)
        (arrLensOk_set (arrLensOk_set hu.lens (by
          change vals2.length = (vs.get .values).length
          rw [List.length_set, List.length_set]; rfl))
          (by
          change trl1.length = ((vs.set .values vals2).get .trail).length
          rw [List.length_set]; rfl))
      arrs_eq := fun a hv ht => by
        rw [ArrVals.get_set_ne _ ht trl1, ArrVals.get_set_ne vs hv vals2]
        exact hu.arrs_eq a hv ht
      saved_eq := hu.saved_eq
      saved_le_te := by rw [hte'_nat]; have := hu.saved_le_te; omega
      trl_pres := fun i hi => by
        rw [hvs'_trl]
        exact (List.getElem?_set_ne (by have := hu.saved_le_te; omega)).trans (hu.trl_pres i hi)
      vals_pres := fun l hl hnz => by
        rw [hvs'_vals, getD_set2_ne (fun e => hnz (by rw [e]; exact hpre_ot0))
          (fun e => hnz (by rw [e]; exact hpre_not0))]
        exact hu.vals_pres l hl hnz
      vals_hi_pres := fun l hl => by
        rw [hvs'_vals]
        exact ((List.getElem?_set_ne (by omega)).trans
          (List.getElem?_set_ne (by omega))).trans (hu.vals_hi_pres l hl)
      bfs_trl_inv := fun i hi1 hi2 => by
        rw [hte'_nat] at hi2
        by_cases hit : i = te
        · subst hit
          rw [hvs'_trl, hvs'_vals]
          have hv1 : vals2[ot]?.getD 0#8 = 1#8 := by
            rw [List.getElem?_set_ne hnot_ne.symm, List.getElem?_set_self (by rw [hv_len]; omega)]
            rfl
          have hvff : vals2[ot ^^^ 1]?.getD 0#8 = 0xFF#8 := by
            rw [List.getElem?_set_self (by rw [List.length_set, hv_len]; omega)]; rfl
          refine ⟨BitVec.ofNat 32 ot, List.getElem?_set_self (by rw [htrl_len]; omega),
            hbv_ot.symm ▸ hot, hbv_ot.symm ▸ hpre_ot0, hbv_ot.symm ▸ hv1, hbv_ot.symm ▸ hvff,
            hbv_ot.symm ▸ hent⟩
        · have hi2' : i < te := by omega
          obtain ⟨lit, hget, hlt, hp0, hv1, hvff, he⟩ := hu.bfs_trl_inv i hi1 hi2'
          obtain ⟨hne1, hne2, hne3, hne4⟩ :=
            var_ne_xor_pair (by simpa [hget] using hmiss i hi1 hi2')
          rw [hvs'_trl, hvs'_vals]
          exact ⟨lit, (List.getElem?_set_ne (Ne.symm hit)).trans hget, hlt, hp0,
            by rwa [getD_set2_ne hne1 hne2],
            by rwa [getD_set2_ne hne3 hne4], he⟩
      bfs_vars_nodup := fun i j hi1 hij hj2 => by
        rw [hte'_nat] at hj2; rw [hvs'_trl]
        have hg1 : (trl1[i]?.getD 0#32).toNat = (vs.trail[i]?.getD 0#32).toNat := by
          rw [List.getElem?_set_ne (by omega)]
        by_cases hje : j = te
        · subst hje
          have hg2 : (trl1[te]?.getD 0#32).toNat = ot := by
            rw [List.getElem?_set_self (by rw [htrl_len]; omega)]; exact hbv_ot
          rw [hg1, hg2]; exact hmiss i hi1 hij
        · have hg2 : (trl1[j]?.getD 0#32).toNat = (vs.trail[j]?.getD 0#32).toNat := by
            rw [List.getElem?_set_ne (Ne.symm hje)]
          rw [hg1, hg2]; exact hu.bfs_vars_nodup i j hi1 hij (by omega)
      vals_only_trl := fun l hl hpre0 hcur => by
        rw [hvs'_vals] at hcur; rw [hvs'_trl]
        by_cases hmem : l = ot ∨ l = ot ^^^ 1
        · have hg : (trl1[te]?.getD 0#32).toNat = ot := by
            rw [List.getElem?_set_self (by rw [htrl_len]; omega)]; exact hbv_ot
          exact ⟨te, hu.saved_le_te, by rw [hte'_nat]; omega,
            by rw [hg]; exact Or.imp Eq.symm Eq.symm hmem⟩
        · simp only [not_or] at hmem
          rw [getD_set2_ne hmem.1 hmem.2] at hcur
          obtain ⟨i, hi1, hi2, hw⟩ := hu.vals_only_trl l hl hpre0 hcur
          have hg : (trl1[i]?.getD 0#32).toNat = (vs.trail[i]?.getD 0#32).toNat := by
            rw [List.getElem?_set_ne (by omega)]
          exact ⟨i, hi1, by rw [hte'_nat]; omega, by rwa [hg]⟩ }⟩

public theorem TransUnrollInv.entails_src_of_falsified {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved ot : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hcl0 : h0.cur_level = 0#64)
    (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hot : ot < 2 * h_pre.cur_vars.toNat) (hfals : vs.values[ot]?.getD 0#8 = 0xFF#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [src, ot])) :
    (cnfOfClauses F_cur).EntailsClause (cnfClause [src]) := by
  by_cases hp0 : vs_pre.values[ot]?.getD 0#8 = 0#8
  · obtain ⟨i, hi1, hi2, hmem⟩ := hu.vals_only_trl ot hot hp0 (by rw [hfals]; decide)
    obtain ⟨lit, hget, _, _, hv1, _, hent_lit⟩ := hu.bfs_trl_inv i hi1 hi2
    simp [hget] at hmem; rcases hmem with rfl | hneg
    · rw [hfals] at hv1; cases hv1
    · rw [show lit.toNat = ot ^^^ 1 by rw [← hneg]; exact (litNeg_litNeg _).symm] at hent_lit
      exact entails_pair_collapse hent hent_lit
  · have hpre_ff : vs0.values[ot]?.getD 0#8 = 0xFF#8 := by
      rw [← hpre_vals, ← hu.vals_pres ot hot hp0, hfals]
    have hnot_lt := litNeg_lt_two_mul hot
    have hpre_t : vs0.values[ot ^^^ 1]?.getD 0#8 = 1#8 :=
      (hw0.vals_neg_iff ot (hpre_cv ▸ hot)).mp hpre_ff
    have hcl_nat : h0.cur_level.toNat = 0 := by rw [hcl0]; rfl
    have hl0 : (vs0.level[(ot ^^^ 1) / 2]?.getD 0#32).toNat = 0 := by
      have := hw0.vals_lvl_le (ot ^^^ 1) (hpre_cv ▸ hnot_lt) hpre_t; omega
    have hs := hw0.vals_level0_sound (ot ^^^ 1) (hpre_cv ▸ hnot_lt) hpre_t hl0
    exact entails_unit_resolve_pair hent hs

public theorem TransUnrollInv.unroll_step {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src saved : Nat}
    (hw0 : CoreWitnessInv F0 F_cur h0 vs0) (hpre_vals : vs_pre.values = vs0.values)
    (hpre_cv : h_pre.cur_vars = h0.cur_vars) (hb_pre : DenseHdrBounds h_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hgt : saved < h.trail_end.toNat) :
    let te' := h.trail_end.toNat - 1
    ∃ ul : BitVec 32, vs.trail[te']? = some ul ∧ ul.toNat < 2 * h_pre.cur_vars.toNat ∧
      let vals2 := (vs.values.set ul.toNat 0#8).set (ul.toNat ^^^ 1) 0#8
      let h' := h.set_trail_end (h.trail_end - 1#64)
      let vs' := vs.set .values vals2
      TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h' vs' := by
  intro te'
  obtain ⟨ul, hget, hult, hp0, _, _, _⟩ := hu.bfs_trl_inv te' (by omega) (by omega)
  refine ⟨ul, hget, hult, ?_⟩
  intro vals2 h' vs'
  have hnot_lt := litNeg_lt_two_mul hult
  have hpre_not0 := pre_xor_zero hw0 hpre_vals hpre_cv hult hp0
  have hcv_eq : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hmv_eq : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
  have hmx : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := hcv_eq ▸ hmv_eq ▸ hu.bounds.cur_vars_le
  have hv_len : vs.values.length = 2 * h_pre.max_vars.toNat := by
    change (vs.get .values).length = _; rw [hu.lens .values (by decide)]
    simp only [expectedArrLen, hmv_eq]
  have hte_eq : h'.trail_end = h.trail_end - 1#64 := rfl
  have hte_sub : (h.trail_end - 1#64).toNat = te' := by
    change (h.trail_end - 1#64).toNat = h.trail_end.toNat - 1
    bv_omega
  have hte'_nat : h'.trail_end.toNat = te' := by rw [hte_eq, hte_sub]
  have hvs'_vals : vs'.values = vals2 := rfl
  have hvs'_trl : vs'.trail = vs.trail := rfl
  have hmiss : ∀ i, saved ≤ i → i < te' →
      (vs.trail[i]?.getD 0#32).toNat / 2 ≠ ul.toNat / 2 := fun i hi1 hi2 heq => by
    have hnd := hu.bfs_vars_nodup i te' hi1 hi2 (by omega); simp [hget] at hnd; exact hnd heq
  exact
    { hdr_eq := by
        have h_eq := hu.hdr_eq
        dsimp only [h']
        rw [h_eq]; cases h_pre; rfl
      bounds :=
        { hu.bounds with
          trail_end_le := by
            have hcv' : h'.cur_vars = h.cur_vars := rfl
            rw [hte'_nat, hcv']; have := hu.bounds.trail_end_le; omega
          propagated_le := by
            rw [hte'_nat]
            have hpr : h'.propagated = h_pre.propagated := by
              change h.propagated = h_pre.propagated; rw [hu.hdr_eq]; rfl
            have : h_pre.propagated.toNat ≤ saved := hu.saved_eq ▸ hb_pre.propagated_le
            rw [hpr]; omega }
      lens := arrLensOk_congr_hdr (by cases h; rfl)
        (arrLensOk_set hu.lens (by
          change vals2.length = (vs.get .values).length
          simp only [vals2, List.length_set]; rfl))
      arrs_eq := fun a hv ht => by rw [ArrVals.get_set_ne vs hv vals2]; exact hu.arrs_eq a hv ht
      saved_eq := hu.saved_eq
      saved_le_te := by rw [hte'_nat]; omega
      trl_pres := fun i hi => by rw [hvs'_trl]; exact hu.trl_pres i hi
      vals_pres := fun l hl hnz => by
        rw [hvs'_vals, getD_set2_ne (fun he => hnz (by rw [he]; exact hp0))
          (fun he => hnz (by rw [he]; exact hpre_not0))]
        exact hu.vals_pres l hl hnz
      vals_hi_pres := fun l hl => by
        rw [hvs'_vals]
        exact ((List.getElem?_set_ne (by omega)).trans (List.getElem?_set_ne (by omega))).trans
          (hu.vals_hi_pres l hl)
      bfs_trl_inv := fun i hi1 hi2 => by
        rw [hte'_nat] at hi2
        obtain ⟨lit, hgl, hll, hpl, hv1, hvff, he⟩ := hu.bfs_trl_inv i hi1 (by omega)
        have hlit : (vs.trail[i]?.getD 0#32).toNat = lit.toNat := by simp [hgl]
        obtain ⟨hne1, hne2, hne3, hne4⟩ := var_ne_xor_pair (hlit ▸ hmiss i hi1 hi2)
        rw [hvs'_trl, hvs'_vals]
        exact ⟨lit, hgl, hll, hpl,
          by rwa [getD_set2_ne hne1 hne2],
          by rwa [getD_set2_ne hne3 hne4], he⟩
      bfs_vars_nodup := fun i j hi1 hij hj2 => by
        rw [hte'_nat] at hj2; rw [hvs'_trl]
        exact hu.bfs_vars_nodup i j hi1 hij (by omega)
      vals_only_trl := fun l hl hpre0 hcur => by
        rw [hvs'_vals] at hcur; rw [hvs'_trl]
        have hne_ul : ul.toNat ≠ ul.toNat ^^^ 1 := (litNeg_ne_self ul.toNat).symm
        have hmem : l ≠ ul.toNat ∧ l ≠ ul.toNat ^^^ 1 := by
          constructor <;> rintro rfl
          · exact hcur (by
              rw [List.getElem?_set_ne hne_ul.symm, List.getElem?_set_self (by rw [hv_len]; omega)]
              decide)
          · exact hcur (by
              rw [List.getElem?_set_self (by rw [List.length_set, hv_len]; omega)]; decide)
        rw [getD_set2_ne hmem.1 hmem.2] at hcur
        obtain ⟨i, hi1, hi2, hw⟩ := hu.vals_only_trl l hl hpre0 hcur
        have hne : i ≠ te' := by
          rintro rfl; simp [hget] at hw
          exact hw.elim (fun e => hmem.1 e.symm) (fun e => hmem.2 e.symm)
        exact ⟨i, hi1, by rw [hte'_nat]; omega, hw⟩ }

public theorem TransUnrollInv.done {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src off p end_v reduced saved : Nat}
    (ho : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h_pre vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hte : h.trail_end = h_pre.trail_end) :
    TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h_pre
      (vs_pre.set .trail vs.trail) := by
  have hvals_eq : vs.values = vs_pre.values := List.ext_getElem? fun l => by
    by_cases hl : l < 2 * h_pre.cur_vars.toNat
    · have hl1 : l < vs.values.length := by
        change l < (vs.get .values).length
        rw [hu.lens .values (by decide)]
        have h1 : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
        have h2 : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
        have h3 : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := h1 ▸ h2 ▸ hu.bounds.cur_vars_le
        simp only [expectedArrLen, h2]; omega
      have hl2 : l < vs_pre.values.length := by
        change l < (vs_pre.get .values).length
        rw [ho.base.lens .values (by decide)]
        have h1 : h_pre.cur_vars.toNat ≤ h_pre.max_vars.toNat := ho.base.bounds.cur_vars_le
        simp only [expectedArrLen]; omega
      have hgd : vs.values[l]?.getD 0#8 = vs_pre.values[l]?.getD 0#8 := by
        by_cases h0v : vs_pre.values[l]?.getD 0#8 = 0#8
        · rw [h0v]; exact Classical.byContradiction fun hnz => by
            obtain ⟨i, hi1, hi2, _⟩ := hu.vals_only_trl l hl h0v hnz
            have hte_nat : h.trail_end.toNat = saved := by rw [hte, hu.saved_eq]
            omega
        · exact hu.vals_pres l hl h0v
      rw [List.getElem?_eq_getElem hl1, List.getElem?_eq_getElem hl2] at hgd ⊢
      exact congrArg some hgd
    · exact hu.vals_hi_pres l (by omega)
  let vs' := vs_pre.set .trail vs.trail
  have htrl_len : vs.trail.length = vs_pre.trail.length := by
    have h1 : (vs.get .trail).length = expectedArrLen h .trail := hu.lens .trail (by decide)
    have h2 : (vs_pre.get .trail).length = expectedArrLen h_pre .trail :=
      ho.base.lens .trail (by decide)
    have hmv : h.max_vars = h_pre.max_vars := by rw [hu.hdr_eq]; rfl
    change (vs.get .trail).length = (vs_pre.get .trail).length
    rw [h1, h2]; simp only [expectedArrLen, hmv]
  have htr_te := ho.base.trail_end_eq
  exact
    { ho with
      base :=
        { ho.base with
          lens := arrLensOk_set ho.base.lens htrl_len
          nonactive_eq := fun a ha => by
            have hne : a ≠ .trail := fun e => ha (e ▸ by decide)
            rw [ArrVals.get_set_ne vs_pre hne vs.trail]
            exact ho.base.nonactive_eq a ha
          trail_pref := fun i hi => by
            change vs.trail[i]? = vs0.trail[i]?
            rw [hu.trl_pres i (by rw [hu.saved_eq, htr_te]; exact hi)]
            exact ho.base.trail_pref i hi
          other_slices := ho.base.other_slices
          other_watch_ok := ho.base.other_watch_ok }
      src_pref := ho.src_pref
      src_rem := ho.src_rem
      src_pairs_eq := ho.src_pairs_eq }

public theorem TransUnrollInv.watch_slice {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h0 h_pre h : FullHdr} {vs0 vs_pre vs : ArrVals} {src off p end_v reduced saved nl : Nat}
    (ho : TransOuterInv F0 F_cur h0 vs0 src off p end_v reduced h_pre vs_pre)
    (hu : TransUnrollInv F0 F_cur h0 vs0 h_pre vs_pre src saved h vs)
    (hnl : nl < 2 * h.cur_vars.toNat) :
    watchOff vs.watch_vec nl + watchSize vs.watch_vec nl ≤ h.wlen.toNat ∧ ∃ nt,
      TombWatchSliceOk F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena vs.watch_stk nl
        (watchOff vs.watch_vec nl) (watchSize vs.watch_vec nl) nt := by
  have hcv : h.cur_vars = h_pre.cur_vars := by rw [hu.hdr_eq]; rfl
  have hal : h.arena_len = h_pre.arena_len := by rw [hu.hdr_eq]; rfl
  have hwl : h.wlen = h_pre.wlen := by rw [hu.hdr_eq]; rfl
  have har : vs.arena = vs_pre.arena := hu.arrs_eq .arena (by decide) (by decide)
  have hwv : vs.watch_vec = vs_pre.watch_vec := hu.arrs_eq .watch_vec (by decide) (by decide)
  have hws : vs.watch_stk = vs_pre.watch_stk := hu.arrs_eq .watch_stk (by decide) (by decide)
  rw [hcv, hal, hwl, har, hwv, hws]
  by_cases hns : nl = src
  · subst hns; rw [ho.base.src_off, ho.base.src_sz]
    exact ⟨by have := ho.base.off_le_end; have := ho.base.end_le_wlen; omega,
      reduced, ho.src_full_tomb⟩
  · exact ⟨ho.base.other_bounds nl (hcv ▸ hnl) hns,
      0, TombWatchSliceOk.of_watchSlice (ho.base.other_slices nl (hcv ▸ hnl) hns)⟩

/-! ## 5. FrameCalc Memory Footprint & `TransLitHdrStep` Helpers -/

/-- Unrolled `transLitArrs` memory predicate with active arrays exposed for FrameCalc stepping. -/
public abbrev LitMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Std.ExtHashMap (BitVec 64) UInt8 → Prop) :
    Std.ExtHashMap (BitVec 64) UInt8 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i32) h.flags vs.flags ⋆
    array (t := i32) h.trail vs.trail ⋆ array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ ArrSet h transLitRestArrs vs ⋆ R_ctx ⋆ R

public theorem litMem_eq_arrSet (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (R_ctx R : Std.ExtHashMap (BitVec 64) UInt8 → Prop) :
    LitMem hp h vs R_ctx R = (Eq (h.At hp) ⋆ ArrSet h transLitArrs vs ⋆ R_ctx ⋆ R) := by
  rw [arrSet_transLit_split]
  simp only [LitMem, Std.ExtHashMap.sep_assoc]

public theorem transLitHdrStep_trans {h₁ h₂ h₃ : FullHdr}
    (h12 : TransLitHdrStep h₁ h₂) (h23 : TransLitHdrStep h₂ h₃) : TransLitHdrStep h₁ h₃ := by
  rw [TransLitHdrStep] at h12 h23 ⊢
  rw [h23, h12]
  cases h₁; rfl

end LeanQbe.T.Examples.Kissat.Proofs.Transitive
