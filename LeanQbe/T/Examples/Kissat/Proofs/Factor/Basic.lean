/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Factor.Base
public import LeanQbe.T.Examples.Kissat.Spec.Watch.Base
public import LeanQbe.T.Examples.Kissat.Spec.Arena.Base
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Spec.Clause.Base
public import LeanQbe.T.Examples.Kissat.Spec.Dense.Base
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Clause.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Watch.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas

/-!
# Shared Pure & Invariant Helpers for `Proofs.Factor` (`Proofs.Factor.Basic`)

Reusable `ArrSet` tag subset/nodup lemmas, `FactorHdrBounds` / updater projections,
`BitVec` / `factorStepsCap` arithmetic, `MrkZero` / `LmZero`, `FactorWatchesInv`,
and `FactorWitnessInv` / `Level0WitnessInv` transitions (`0` `public section`,
`set_option framecalc.check true`, `0` `FullMem`, `0` `Src.*` / `Proof.*` imports).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Factor

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Factor
open LeanQbe.T.Examples.Kissat.Spec.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Kissat.Proofs.Clause
open LeanQbe.T.Examples.Kissat.Proofs.Watch

/-! ## 1. `ArrSet` Tag List Facts (`length`, `Nodup`, `Subset`) -/

public theorem factorCountDegArrs_nodup : factorCountDegArrs.Nodup := by decide
public theorem factorHasCandsArrs_nodup : factorHasCandsArrs.Nodup := by decide
public theorem factorMatchLargeArrs_nodup : factorMatchLargeArrs.Nodup := by decide
public theorem factorPickCandArrs_nodup : factorPickCandArrs.Nodup := by decide
public theorem factorUpdLitArrs_nodup : factorUpdLitArrs.Nodup := by decide
public theorem factorFilterRowArrs_nodup : factorFilterRowArrs.Nodup := by decide
public theorem factorConnectArrs_nodup : factorConnectArrs.Nodup := by decide
public theorem factorScanArrs_nodup : factorScanArrs.Nodup := by decide
public theorem factorCommitArrs_nodup : factorCommitArrs.Nodup := by decide
public theorem factorTryLitArrs_nodup : factorTryLitArrs.Nodup := by decide
public theorem factorAllArrs_nodup : factorAllArrs.Nodup := by decide

public theorem factorCountDegArrs_sub_connect :
    factorCountDegArrs ⊆ factorConnectArrs := by decide

public theorem factorCountDegArrs_sub_scan :
    factorCountDegArrs ⊆ factorScanArrs := by decide

public theorem factorMatchLargeArrs_sub_scan :
    factorMatchLargeArrs ⊆ factorScanArrs := by decide

public theorem factorMatchLargeArrs_sub_filterRow :
    factorMatchLargeArrs ⊆ factorFilterRowArrs := by decide

public theorem watchPushArrs_sub_connect :
    watchPushArrs ⊆ factorConnectArrs := by decide

public theorem watchPushArrs_sub_commit :
    watchPushArrs ⊆ factorCommitArrs := by decide

public theorem watchPushArrs_sub_all :
    watchPushArrs ⊆ factorAllArrs := by decide

public theorem watchBaseArrs_sub_scan :
    watchBaseArrs ⊆ factorScanArrs := by decide

public theorem watchBaseArrs_sub_filterRow :
    watchBaseArrs ⊆ factorFilterRowArrs := by decide

public theorem watchBaseArrs_sub_commit :
    watchBaseArrs ⊆ factorCommitArrs := by decide

public theorem factorScanArrs_sub_tryLit :
    factorScanArrs ⊆ factorTryLitArrs := by decide

public theorem factorPickCandArrs_sub_tryLit :
    factorPickCandArrs ⊆ factorTryLitArrs := by decide

public theorem factorFilterRowArrs_sub_tryLit :
    factorFilterRowArrs ⊆ factorTryLitArrs := by decide

public theorem factorCommitArrs_sub_tryLit :
    factorCommitArrs ⊆ factorTryLitArrs := by decide

public theorem factorConnectArrs_sub_all :
    factorConnectArrs ⊆ factorAllArrs := by decide

public theorem factorTryLitArrs_sub_all :
    factorTryLitArrs ⊆ factorAllArrs := by decide

public theorem factorUpdLitArrs_sub_all :
    factorUpdLitArrs ⊆ factorAllArrs := by decide

public theorem factorHasCandsArrs_sub_all :
    factorHasCandsArrs ⊆ factorAllArrs := by decide

/-! ## 2. `FactorHdrBounds` & Header Updaters -/

public theorem factorHdrBounds_max_vars_lt32 {h : FullHdr} (hb : FactorHdrBounds h) :
    h.max_vars.toNat < 2 ^ 32 :=
  denseHdrBounds_max_vars_lt32 hb.toDenseHdrBounds

public theorem factorHdrBounds_arena_cap_lt32 {h : FullHdr} (hb : FactorHdrBounds h) :
    h.arena_cap.toNat < 2 ^ 32 := by
  have := hb.arena_cap_lt
  have : dimacsBound < 2 ^ 30 := by decide
  omega

public theorem factorHdrBounds_wcap_lt32 {h : FullHdr} (hb : FactorHdrBounds h) :
    h.wcap.toNat < 2 ^ 32 := by
  have := hb.wcap_lt
  have : dimacsBound < 2 ^ 30 := by decide
  omega

public theorem factorHdrBounds_scratch_cap_lt32 {h : FullHdr} (hb : FactorHdrBounds h) :
    h.scratch_cap.toNat < 2 ^ 32 := by
  have := hb.scratch_cap_lt
  have : dimacsBound < 2 ^ 30 := by decide
  omega

public theorem factorHdrBounds_toWatch {h : FullHdr} (hb : FactorHdrBounds h) :
    WatchHdrBounds h :=
  ⟨hb.max_vars_lt, hb.wcap_lt, hb.cur_vars_le, hb.wlen_le⟩

public theorem factorHdrBounds_ofWatch {h : FullHdr} (hb : FactorHdrBounds h)
    {wlen' wu' : BitVec 64} (hw : WatchHdrBounds (factorFlushHdr h wlen' wu')) :
    FactorHdrBounds (factorFlushHdr h wlen' wu') :=
  { max_vars_lt := hw.max_vars_lt
    arena_cap_lt := hb.arena_cap_lt
    wcap_lt := hw.wcap_lt
    cur_vars_le := hw.cur_vars_le
    arena_len_le := hb.arena_len_le
    wlen_le := hw.wlen_le
    trail_end_le := hb.trail_end_le
    propagated_le := hb.propagated_le
    scratch_cap_lt := hb.scratch_cap_lt }

public theorem factorHdrBounds_set_ant_sz {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_ant_sz v) :=
  { toDenseHdrBounds :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := hb.trail_end_le
        propagated_le := hb.propagated_le }
    scratch_cap_lt := hb.scratch_cap_lt }

public theorem factorHdrBounds_set_res_sz {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_res_sz v) :=
  { toDenseHdrBounds :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := hb.trail_end_le
        propagated_le := hb.propagated_le }
    scratch_cap_lt := hb.scratch_cap_lt }

public theorem factorHdrBounds_set_wusable {h : FullHdr} (hb : FactorHdrBounds h)
    (v : BitVec 64) : FactorHdrBounds (h.set_wusable v) :=
  { toDenseHdrBounds :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := hb.trail_end_le
        propagated_le := hb.propagated_le }
    scratch_cap_lt := hb.scratch_cap_lt }

public theorem factorHdrBounds_set_q_stamps {h : FullHdr} (hb : FactorHdrBounds h)
    (qcs qsi qss : BitVec 64) :
    FactorHdrBounds (((h.set_q_cur_stamp qcs).set_q_search_idx qsi).set_q_search_stamp qss) :=
  { toDenseHdrBounds :=
      { max_vars_lt := hb.max_vars_lt
        arena_cap_lt := hb.arena_cap_lt
        wcap_lt := hb.wcap_lt
        cur_vars_le := hb.cur_vars_le
        arena_len_le := hb.arena_len_le
        wlen_le := hb.wlen_le
        trail_end_le := hb.trail_end_le
        propagated_le := hb.propagated_le }
    scratch_cap_lt := hb.scratch_cap_lt }

public theorem factorCommitHdr_cfgEq (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' rsz' : BitVec 64) :
    h.CfgEq
      (factorCommitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        rsz') := by
  cases h
  simp [factorCommitHdr, FullHdr.CfgEq, FullHdr.set_cur_vars, FullHdr.set_arena_len,
    FullHdr.set_arena_garbage, FullHdr.set_wlen, FullHdr.set_wusable, FullHdr.set_trail_end,
    FullHdr.set_unassigned, FullHdr.set_unflushed, FullHdr.set_num_irred,
    FullHdr.set_num_binary, FullHdr.set_heap_len, FullHdr.set_q_first, FullHdr.set_q_last,
    FullHdr.set_inconsistent, FullHdr.set_oom, FullHdr.set_bva_cnt, FullHdr.set_res_sz]

public theorem factorTryLitHdr_cfgEq (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' asz'
      rsz' : BitVec 64) :
    h.CfgEq
      (factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        asz' rsz') := by
  have h1 :=
    factorCommitHdr_cfgEq h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
      bva' rsz'
  simp only [factorTryLitHdr, FullHdr.CfgEq] at h1 ⊢
  simpa [FullHdr.set_ant_sz] using h1

public theorem factorAllHdr_cfgEq (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' qcs' qsi' qss'
      asz' rsz' : BitVec 64) :
    h.CfgEq
      (factorAllHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        qcs' qsi' qss' asz' rsz') := by
  have h1 :=
    factorTryLitHdr_cfgEq h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom'
      bva' asz' rsz'
  simp only [factorAllHdr, FullHdr.CfgEq] at h1 ⊢
  simpa [FullHdr.set_q_cur_stamp, FullHdr.set_q_search_idx, FullHdr.set_q_search_stamp] using h1

public theorem factorFlushHdr_eq_commitHdr (h : FullHdr) (wlen' wu' : BitVec 64) :
    factorFlushHdr h wlen' wu' =
      factorCommitHdr h h.cur_vars h.arena_len h.arena_garbage wlen' wu' h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent h.oom h.bva_cnt h.res_sz := by
  cases h; rfl

public theorem factorFlushHdr_oom_eq_commitHdr (h : FullHdr) (wlen' wu' oom' : BitVec 64) :
    (factorFlushHdr h wlen' wu').set_oom oom' =
      factorCommitHdr h h.cur_vars h.arena_len h.arena_garbage wlen' wu' h.trail_end
        h.unassigned h.unflushed h.num_irred h.num_binary h.heap_len h.q_first h.q_last
        h.inconsistent oom' h.bva_cnt h.res_sz := by
  cases h; rfl

public theorem factorCommitHdr_to_tryLitHdr (h : FullHdr)
    (cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva' rsz' : BitVec 64) :
    factorCommitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        rsz' =
      factorTryLitHdr h cv' al' ag' wl' wu' te' unass' unfl' ni' nb' hl' qf' ql' inc' oom' bva'
        h.ant_sz rsz' := by
  cases h; rfl

public theorem factorTryLitHdr_comp (h : FullHdr)
    (cv1 al1 ag1 wl1 wu1 te1 ua1 uf1 ni1 nb1 hl1 qf1 ql1 in1 om1 bv1 as1 rs1
      cv2 al2 ag2 wl2 wu2 te2 ua2 uf2 ni2 nb2 hl2 qf2 ql2 in2 om2 bv2 as2 rs2 : BitVec 64) :
    factorTryLitHdr
        (factorTryLitHdr h cv1 al1 ag1 wl1 wu1 te1 ua1 uf1 ni1 nb1 hl1 qf1 ql1 in1 om1 bv1
          as1 rs1)
        cv2 al2 ag2 wl2 wu2 te2 ua2 uf2 ni2 nb2 hl2 qf2 ql2 in2 om2 bv2 as2 rs2 =
      factorTryLitHdr h cv2 al2 ag2 wl2 wu2 te2 ua2 uf2 ni2 nb2 hl2 qf2 ql2 in2 om2 bv2
        as2 rs2 := by
  cases h; rfl

/-! ## 3. Pure `factorStepsCap`, `factorClauseLines`, `BitVec`, and `List` Helpers -/

public theorem factorStepsCap_le_256 (cap : Nat) : factorStepsCap cap ≤ 256 := by
  unfold factorStepsCap
  by_cases h1 : 8192 ≤ cap <;> by_cases h2 : 1024 ≤ cap <;>
    by_cases h3 : 256 ≤ cap <;> by_cases h4 : 64 ≤ cap <;>
    simp [h1, h2, h3, h4] <;> omega

public theorem factorStepsCap_mul4_le {cap : Nat} (hpos : 0 < factorStepsCap cap) :
    4 * factorStepsCap cap ≤ cap := by
  unfold factorStepsCap at hpos ⊢
  by_cases h1 : 8192 ≤ cap <;> by_cases h2 : 1024 ≤ cap <;>
    by_cases h3 : 256 ≤ cap <;> by_cases h4 : 64 ≤ cap <;>
    simp [h1, h2, h3, h4] at hpos ⊢ <;> omega

public theorem factorStepsCap_lt_cap {cap : Nat} (hpos : 0 < factorStepsCap cap) :
    factorStepsCap cap < cap := by
  have := factorStepsCap_mul4_le hpos
  omega

public theorem factorStepsCap_zero_iff (cap : Nat) :
    factorStepsCap cap = 0 ↔ cap < 64 := by
  unfold factorStepsCap
  by_cases h1 : 8192 ≤ cap <;> by_cases h2 : 1024 ≤ cap <;>
    by_cases h3 : 256 ≤ cap <;> by_cases h4 : 64 ≤ cap <;>
    simp [h1, h2, h3, h4] <;> omega

public theorem factorClauseLines_zero : factorClauseLines 0#64 = 0#64 := by decide

public theorem factorClauseLines_pos {n : BitVec 64} (hn : n ≠ 0#64) :
    factorClauseLines n = (n + 31#64) >>> 5#64 := by
  simp [factorClauseLines, hn]

public theorem bv32_mask_7fffffff_lt (w : BitVec 32) : (w &&& 0x7fffffff#32).toNat < 2 ^ 31 := by
  grind

public theorem bv32_lit_tag_toNat {l : Nat} (hl : l < 2 ^ 31 - 1) :
    (BitVec.ofNat 32 l ||| 0x80000000#32) &&& 0x80000000#32 ≠ 0#32 ∧
      (BitVec.ofNat 32 l ||| 0x80000000#32) ≠ 0xffffffff#32 ∧
        ((BitVec.ofNat 32 l ||| 0x80000000#32) &&& 0x7fffffff#32).toNat = l := by
  have h := wt_bv32_or_bin_flag (ot := BitVec.ofNat 32 l) (by grind)
  refine ⟨h.1, h.2.1, ?_⟩
  grind

public theorem bv32_ref_tag_props {r : Nat} (hr : r < 2 ^ 31) :
    BitVec.ofNat 32 r &&& 0x80000000#32 = 0#32 ∧
      BitVec.ofNat 32 r ≠ 0xffffffff#32 ∧ (BitVec.ofNat 32 r).toNat = r := by
  exact ⟨by grind, by grind, by grind⟩

public theorem lit_xor1_lt {l n : Nat} (hl : l < 2 * n) : l ^^^ 1 < 2 * n := by
  have := Proofs.Common.nat_xor1_div2 l
  omega

public theorem lit_div2_lt {l n : Nat} (hl : l < 2 * n) : l / 2 < n := by omega

public theorem var_mul2_lt {v n : Nat} (hv : v < n) : 2 * v < 2 * n := by omega

public theorem var_mul2_add1_lt {v n : Nat} (hv : v < n) : 2 * v + 1 < 2 * n := by omega

public theorem nodup_map_div2_of_ne_var {xs : List Nat} {x : Nat}
    (hnd : (xs.map (· / 2)).Nodup) (hne : ∀ y ∈ xs, y / 2 ≠ x / 2) :
    ((x :: xs).map (· / 2)).Nodup := by
  rw [List.map_cons, List.nodup_cons]
  refine ⟨?_, hnd⟩
  intro hmem
  rw [List.mem_map] at hmem
  rcases hmem with ⟨y, hy, heq⟩
  exact absurd heq (hne y hy)

public theorem list_getElem_set_self' {α : Type} [Inhabited α] (xs : List α) {i : Nat}
    (hi : i < xs.length) (v : α) (d : α) :
    (xs.set i v)[i]?.getD d = v := by
  simp [hi]

public theorem list_getElem_set_ne' {α : Type} (xs : List α) {i j : Nat}
    (hne : i ≠ j) (v : α) :
    (xs.set i v)[j]? = xs[j]? := by
  simp [List.getElem?_set_ne hne]

/-! ## 4. `MrkZero` & `LmZero` Preservation -/

public theorem mrkZero_of_eq {h h' : FullHdr} {vs vs' : ArrVals}
    (hm : MrkZero h vs) (hmax : h'.max_vars = h.max_vars)
    (heq : ∀ v, v < h'.max_vars.toNat → vs'.mark[v]? = vs.mark[v]?) :
    MrkZero h' vs' := by
  intro v hv
  rw [heq v hv]
  exact hm v (hmax ▸ hv)

public theorem lmZero_of_eq {h h' : FullHdr} {vs vs' : ArrVals}
    (hm : LmZero h vs) (hmax : h'.max_vars = h.max_vars)
    (heq : ∀ l, l < 2 * h'.max_vars.toNat → vs'.lit_mark[l]? = vs.lit_mark[l]?) :
    LmZero h' vs' := by
  intro l hl
  rw [heq l hl]
  exact hm l (hmax ▸ hl)

public theorem lmZero_bit2_zero {h : FullHdr} {vs : ArrVals} (hlm : LmZero h vs)
    {l : Nat} (hl : l < 2 * h.max_vars.toNat) :
    vs.lit_mark[l]?.getD 0#8 &&& 2#8 = 0#8 := by
  rw [hlm l hl]; decide

/-! ## 5. `FactorWatchesInv` & `FactorWatchSliceOk` Helpers -/

public theorem factorWatchSliceOk_toBinFlush {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar wstk lit p rem) :
    BinFlushSliceOk F_cur cv wstk lit p rem := by
  induction hs with
  | empty => exact BinFlushSliceOk.empty
  | bin hw hflg hns hlt hent _ ih =>
    exact BinFlushSliceOk.bin hw hflg hns hlt hent ih
  | occ hw hflg _ _ _ ih =>
    exact BinFlushSliceOk.nonbin hw hflg ih

public theorem factorWatchesInv_toBinFlush {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk) :
    BinFlushWatchesInv F_cur cv wl wvec wstk :=
  ⟨hw.layout, fun l hl => factorWatchSliceOk_toBinFlush (hw.slices l hl)⟩

public theorem factorWatchSliceOk_mono {F F' : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (hs : FactorWatchSliceOk F cv al ar wstk lit p rem) :
    FactorWatchSliceOk F' cv al ar wstk lit p rem := by
  induction hs with
  | empty => exact FactorWatchSliceOk.empty
  | bin hw hflg hns hlt hent _ ih =>
    exact FactorWatchSliceOk.bin hw hflg hns hlt
      (Std.Sat.CNF.entails_clause_trans hF hent) ih
  | occ hw hflg h231 href _ ih =>
    exact FactorWatchSliceOk.occ hw hflg h231 href ih

public theorem factorWatchSliceOk_bounds {F_cur : List (List Nat)} {cv cv' al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hcv : cv ≤ cv')
    (hs : FactorWatchSliceOk F_cur cv al ar wstk lit p rem) :
    FactorWatchSliceOk F_cur cv' al ar wstk lit p rem := by
  induction hs with
  | empty => exact FactorWatchSliceOk.empty
  | bin hw hflg hns hlt hent _ ih =>
    exact FactorWatchSliceOk.bin hw hflg hns (by omega) hent ih
  | occ hw hflg h231 href _ ih =>
    exact FactorWatchSliceOk.occ hw hflg h231 href ih

public theorem factorWatchSliceOk_with_refs {F_cur : List (List Nat)} {cv al al' : Nat}
    {ar ar' wstk : List (BitVec 32)} {lit p rem : Nat}
    (href : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (hs : FactorWatchSliceOk F_cur cv al ar wstk lit p rem) :
    FactorWatchSliceOk F_cur cv al' ar' wstk lit p rem := by
  induction hs with
  | empty => exact FactorWatchSliceOk.empty
  | bin hw hflg hns hlt hent _ ih =>
    exact FactorWatchSliceOk.bin hw hflg hns hlt hent ih
  | occ hw hflg h231 hr _ ih =>
    exact FactorWatchSliceOk.occ hw hflg h231 (href _ hr) ih

public theorem factorWatchesInv_mono {F F' : List (List Nat)} {cv al wl : Nat}
    {ar wvec wstk : List (BitVec 32)}
    (hF : (cnfOfClauses F').Entails (cnfOfClauses F))
    (hw : FactorWatchesInv F cv al wl ar wvec wstk) :
    FactorWatchesInv F' cv al wl ar wvec wstk :=
  ⟨hw.layout, fun l hl => factorWatchSliceOk_mono hF (hw.slices l hl)⟩

public theorem factorWatchesInv_with_refs {F_cur : List (List Nat)} {cv al al' wl : Nat}
    {ar ar' wvec wstk : List (BitVec 32)}
    (href : ∀ r, r ∈ arenaClauseRefs ar al → r ∈ arenaClauseRefs ar' al')
    (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk) :
    FactorWatchesInv F_cur cv al' wl ar' wvec wstk :=
  ⟨hw.layout, fun l hl => factorWatchSliceOk_with_refs href (hw.slices l hl)⟩

public theorem watchStackLayout_ext_var {cv wl : Nat} {wvec wvec' wstk : List (BitVec 32)}
    (hl : WatchStackLayout cv wl wvec wstk)
    (heq : ∀ i, i < 4 * cv → wvec'[i]? = wvec[i]?)
    (hz0 : watchSize wvec' (2 * cv) = 0)
    (hz1 : watchSize wvec' (2 * cv + 1) = 0)
    (ho0 : watchOff wvec' (2 * cv) ≤ wl)
    (ho1 : watchOff wvec' (2 * cv + 1) ≤ wl) :
    WatchStackLayout (cv + 1) wl wvec' wstk := by
  have hkeep : ∀ l, l < 2 * cv →
      watchOff wvec' l = watchOff wvec l ∧ watchSize wvec' l = watchSize wvec l := by
    intro l hl_lt
    refine ⟨?_, ?_⟩
    · simp only [watchOff, heq (2 * l) (by omega)]
    · simp only [watchSize, heq (2 * l + 1) (by omega)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro l hl_lt
    by_cases hlt : l < 2 * cv
    · rw [(hkeep l hlt).1, (hkeep l hlt).2]; exact hl.bounds l hlt
    · have : l = 2 * cv ∨ l = 2 * cv + 1 := by omega
      rcases this with rfl | rfl <;> omega
  · intro l hl_lt hpos
    by_cases hlt : l < 2 * cv
    · rw [(hkeep l hlt).1]; rw [(hkeep l hlt).2] at hpos; exact hl.pos_off l hlt hpos
    · have : l = 2 * cv ∨ l = 2 * cv + 1 := by omega
      rcases this with rfl | rfl <;> omega
  · intro l1 l2 hl1 hl2 hne hp1 hp2
    by_cases hlt1 : l1 < 2 * cv
    · by_cases hlt2 : l2 < 2 * cv
      · rw [(hkeep l1 hlt1).1, (hkeep l1 hlt1).2, (hkeep l2 hlt2).1, (hkeep l2 hlt2).2]
        rw [(hkeep l1 hlt1).2] at hp1; rw [(hkeep l2 hlt2).2] at hp2
        exact hl.disjoint l1 l2 hlt1 hlt2 hne hp1 hp2
      · have : l2 = 2 * cv ∨ l2 = 2 * cv + 1 := by omega
        rcases this with rfl | rfl <;> omega
    · have : l1 = 2 * cv ∨ l1 = 2 * cv + 1 := by omega
      rcases this with rfl | rfl <;> omega
  · intro l hl_lt idx hidx
    by_cases hlt : l < 2 * cv
    · rw [(hkeep l hlt).1]; rw [(hkeep l hlt).2] at hidx; exact hl.no_sentinel l hlt idx hidx
    · have : l = 2 * cv ∨ l = 2 * cv + 1 := by omega
      rcases this with rfl | rfl <;> omega

public theorem factorWatchesInv_ext_var {F_cur : List (List Nat)} {cv al wl : Nat}
    {ar wvec wvec' wstk : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk)
    (heq : ∀ i, i < 4 * cv → wvec'[i]? = wvec[i]?)
    (hz0 : watchSize wvec' (2 * cv) = 0)
    (hz1 : watchSize wvec' (2 * cv + 1) = 0)
    (ho0 : watchOff wvec' (2 * cv) ≤ wl)
    (ho1 : watchOff wvec' (2 * cv + 1) ≤ wl) :
    FactorWatchesInv F_cur (cv + 1) al wl ar wvec' wstk := by
  refine ⟨watchStackLayout_ext_var hw.layout heq hz0 hz1 ho0 ho1, ?_⟩
  intro l hl
  by_cases hlt : l < 2 * cv
  · have hsz : watchSize wvec' l = watchSize wvec l := by
      simp [watchSize, heq (2 * l + 1) (by omega)]
    have hoff : watchOff wvec' l = watchOff wvec l := by simp [watchOff, heq (2 * l) (by omega)]
    rw [hoff, hsz]
    exact factorWatchSliceOk_bounds (by omega) (hw.slices l hlt)
  · have : l = 2 * cv ∨ l = 2 * cv + 1 := by omega
    rcases this with rfl | rfl
    · rw [hz0]; exact FactorWatchSliceOk.empty
    · rw [hz1]; exact FactorWatchSliceOk.empty

public theorem factorWatchSliceOk_append_bin {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar wstk lit p rem)
    {w0 : BitVec 32} (hw0 : wstk[p + rem]? = some w0)
    (hflg : w0 &&& 0x80000000#32 ≠ 0#32) (hns : w0 ≠ 0xffffffff#32)
    (hlt : (w0 &&& 0x7fffffff#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7fffffff#32).toNat])) :
    FactorWatchSliceOk F_cur cv al ar wstk lit p (rem + 1) := by
  induction hs with
  | @empty p =>
    simp only [Nat.add_zero] at hw0
    exact FactorWatchSliceOk.bin hw0 hflg hns hlt hent FactorWatchSliceOk.empty
  | @bin p rem w1 hw1 hflg1 hns1 hlt1 hent1 _ ih =>
    rw [show p + (rem + 1) = p + 1 + rem by omega] at hw0
    exact FactorWatchSliceOk.bin hw1 hflg1 hns1 hlt1 hent1 (ih hw0)
  | @occ p rem cr hcr hflg1 hlt1 href1 _ ih =>
    rw [show p + (rem + 1) = p + 1 + rem by omega] at hw0
    exact FactorWatchSliceOk.occ hcr hflg1 hlt1 href1 (ih hw0)

public theorem factorWatchSliceOk_append_occ {F_cur : List (List Nat)} {cv al : Nat}
    {ar wstk : List (BitVec 32)} {lit p rem : Nat}
    (hs : FactorWatchSliceOk F_cur cv al ar wstk lit p rem)
    {cr : BitVec 32} (hcr : wstk[p + rem]? = some cr)
    (hflg : cr &&& 0x80000000#32 = 0#32) (hlt : cr.toNat < 2 ^ 31)
    (href : cr.toNat ∈ arenaClauseRefs ar al) :
    FactorWatchSliceOk F_cur cv al ar wstk lit p (rem + 1) := by
  induction hs with
  | @empty p =>
    simp only [Nat.add_zero] at hcr
    exact FactorWatchSliceOk.occ hcr hflg hlt href FactorWatchSliceOk.empty
  | @bin p rem w1 hw1 hflg1 hns1 hlt1 hent1 _ ih =>
    rw [show p + (rem + 1) = p + 1 + rem by omega] at hcr
    exact FactorWatchSliceOk.bin hw1 hflg1 hns1 hlt1 hent1 (ih hcr)
  | @occ p rem cr1 hcr1 hflg1 hlt1 href1 _ ih =>
    rw [show p + (rem + 1) = p + 1 + rem by omega] at hcr
    exact FactorWatchSliceOk.occ hcr1 hflg1 hlt1 href1 (ih hcr)

public theorem factorWatchesInv_of_push_bin {F_cur : List (List Nat)} {cv al wl' : Nat}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al (wstk.length) ar wvec wstk)
    (hl' : WatchStackLayout cv wl' wvec' wstk')
    {lit : Nat} (hlit : lit < 2 * cv)
    (hother : ∀ l, l < 2 * cv → l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
        ∀ k, k < watchSize wvec l →
          wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 1)
    (hpref : ∀ k, k < watchSize wvec lit →
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    {w0 : BitVec 32} (hw0 : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some w0)
    (hflg : w0 &&& 0x80000000#32 ≠ 0#32) (hns : w0 ≠ 0xffffffff#32)
    (hlt : (w0 &&& 0x7fffffff#32).toNat < 2 * cv)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit, (w0 &&& 0x7fffffff#32).toNat])) :
    FactorWatchesInv F_cur cv al wl' ar wvec' wstk' := by
  refine ⟨hl', ?_⟩
  intro l hl
  by_cases heq : l = lit
  · subst l
    rw [hsz]
    have hrel := factorWatchSliceOk_relocate hpref (hw.slices lit hlit)
    exact factorWatchSliceOk_append_bin hrel hw0 hflg hns hlt hent
  · obtain ⟨hszeq, hslice⟩ := hother l hl heq
    rw [hszeq]
    exact factorWatchSliceOk_relocate hslice (hw.slices l hl)

public theorem factorWatchesInv_of_push_occ {F_cur : List (List Nat)} {cv al wl' : Nat}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al (wstk.length) ar wvec wstk)
    (hl' : WatchStackLayout cv wl' wvec' wstk')
    {lit : Nat} (hlit : lit < 2 * cv)
    (hother : ∀ l, l < 2 * cv → l ≠ lit →
      watchSize wvec' l = watchSize wvec l ∧
        ∀ k, k < watchSize wvec l →
          wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?)
    (hsz : watchSize wvec' lit = watchSize wvec lit + 1)
    (hpref : ∀ k, k < watchSize wvec lit →
      wstk'[watchOff wvec' lit + k]? = wstk[watchOff wvec lit + k]?)
    {cr : BitVec 32} (hcr : wstk'[watchOff wvec' lit + watchSize wvec lit]? = some cr)
    (hflg : cr &&& 0x80000000#32 = 0#32) (hlt : cr.toNat < 2 ^ 31)
    (href : cr.toNat ∈ arenaClauseRefs ar al) :
    FactorWatchesInv F_cur cv al wl' ar wvec' wstk' := by
  refine ⟨hl', ?_⟩
  intro l hl
  by_cases heq : l = lit
  · subst l
    rw [hsz]
    have hrel := factorWatchSliceOk_relocate hpref (hw.slices lit hlit)
    exact factorWatchSliceOk_append_occ hrel hcr hflg hlt href
  · obtain ⟨hszeq, hslice⟩ := hother l hl heq
    rw [hszeq]
    exact factorWatchSliceOk_relocate hslice (hw.slices l hl)

public theorem factorWatchesInv_of_defrag {F_cur : List (List Nat)} {cv al wl wl' : Nat}
    {ar wvec wvec' wstk wstk' : List (BitVec 32)}
    (hw : FactorWatchesInv F_cur cv al wl ar wvec wstk)
    (hl' : WatchStackLayout cv wl' wvec' wstk')
    (hkeep : ∀ l, l < 2 * cv →
      watchSize wvec' l = watchSize wvec l ∧
        ∀ k, k < watchSize wvec l →
          wstk'[watchOff wvec' l + k]? = wstk[watchOff wvec l + k]?) :
    FactorWatchesInv F_cur cv al wl' ar wvec' wstk' := by
  refine ⟨hl', ?_⟩
  intro l hl
  obtain ⟨hsz, hk⟩ := hkeep l hl
  rw [hsz]
  exact factorWatchSliceOk_relocate hk (hw.slices l hl)

/-! ## 6. `FactorWitnessInv` & `Level0WitnessInv` Transitions -/

public theorem factorWitnessInv_of_level0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : Level0WitnessInv F0 F_cur h vs)
    (hfw : FactorWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat
      vs.arena vs.watch_vec vs.watch_stk) :
    FactorWitnessInv F0 F_cur h vs :=
  { cur_level_zero := hw.cur_level_zero
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := hw.arena
    watches := hfw
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_lvl_zero := hw.vals_lvl_zero
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    srch_ok := hw.srch_ok }

public theorem level0WitnessInv_of_factor {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals}
    (hw : FactorWitnessInv F0 F_cur h vs)
    (hdw : ModeWatchesInv F_cur h.cur_vars.toNat h.arena_len.toNat h.wlen.toNat h.dense_mode
      vs.arena vs.watch_vec vs.watch_stk) :
    Level0WitnessInv F0 F_cur h vs :=
  { cur_level_zero := hw.cur_level_zero
    ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    arena := hw.arena
    watches := hdw
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_lvl_zero := hw.vals_lvl_zero
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    srch_ok := hw.srch_ok }

private theorem factorWitnessInv_toClauseTrailOk {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs) :
    ClauseTrailOk F0 F_cur h { vs with frame_trail := [] } :=
  { ext_sound := hw.ext_sound
    inconsistent_sound := hw.inconsistent_sound
    cur_level_le := by rw [hw.cur_level_zero]; simp
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_pos_on_trail := fun l hl h1 hpos => by
      have hz := hw.vals_lvl_zero l hl h1
      dsimp only at hpos
      omega
    vals_lvl_le := fun l hl h1 => by rw [hw.vals_lvl_zero l hl h1, hw.cur_level_zero]; simp
    dec_earliest := fun _ j _ hj _ hpos => by
      rw [hw.lvl_zero j hj] at hpos; omega
    levels_inhabited := fun L h1 hL => by
      rw [hw.cur_level_zero] at hL; simp at hL; omega
    vals_level0_sound := fun l hl h1 _ => hw.vals_level0_sound l hl h1
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := fun l hl h1 _ => hw.vals_level0_rsn_none l hl h1
    frame_trail_lt := fun L _ => by simp
    frame_trail_mono := fun _ _ _ _ => by simp
    frame_trail_before_lt := fun L h1 hL => by
      rw [hw.cur_level_zero] at hL; simp at hL; omega }

public theorem factorWitnessInv_vals_zero_not_trail {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hz : vs.values[l]?.getD 0#8 = 0#8) :
    ∀ i, i < h.trail_end.toNat → (vs.trail[i]?.getD 0#32).toNat / 2 ≠ l / 2 :=
  clauseTrailOk_vals_zero_not_trail (factorWitnessInv_toClauseTrailOk hw) hl hz

public theorem factorWitnessInv_trail_end_lt_of_unassigned {F0 : CNF Nat}
    {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hw : FactorWitnessInv F0 F_cur h vs)
    {l : Nat} (hl : l < 2 * h.cur_vars.toNat) (hun : vs.values[l]?.getD 0#8 = 0#8) :
    h.trail_end.toNat < h.cur_vars.toNat :=
  clauseTrailOk_trail_end_lt_of_unassigned (factorWitnessInv_toClauseTrailOk hw) hl hun

public theorem factorWitnessInv_inconsistent_unsat {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hinc : h.inconsistent ≠ 0#64) : F0.Unsat :=
  hw.ext_sound.2 (hw.inconsistent_sound hinc)

public theorem factorWitnessInv_set_inc {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (huns : (cnfOfClauses F_cur).Unsat) :
    FactorWitnessInv F0 F_cur (h.set_inconsistent 1#64) vs :=
  { cur_level_zero := hw.cur_level_zero
    ext_sound := hw.ext_sound
    inconsistent_sound := fun _ => huns
    arena := hw.arena
    watches := hw.watches
    trail_lits_lt := hw.trail_lits_lt
    trail_vars_nodup := hw.trail_vars_nodup
    vals_domain := hw.vals_domain
    vals_neg_iff := hw.vals_neg_iff
    trail_vals_true := hw.trail_vals_true
    vals_lvl_zero := hw.vals_lvl_zero
    vals_level0_sound := hw.vals_level0_sound
    trail_pos_inv := hw.trail_pos_inv
    vals_level0_rsn_none := hw.vals_level0_rsn_none
    srch_ok := hw.srch_ok }

public theorem factorWitnessInv_hdr_update {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hcl : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent) (hal : h'.arena_len = h.arena_len)
    (hwl : h'.wlen = h.wlen) (hte : h'.trail_end = h.trail_end) :
    FactorWitnessInv F0 F_cur h' vs :=
  { cur_level_zero := hcl
    ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
    arena := hcv ▸ hal ▸ hw.arena
    watches := hcv ▸ hal ▸ hwl ▸ hw.watches
    trail_lits_lt := fun i hi => hcv ▸ hw.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => hw.vals_domain l (hcv ▸ hl)
    vals_neg_iff := fun l hl => hw.vals_neg_iff l (hcv ▸ hl)
    trail_vals_true := fun i hi => hw.trail_vals_true i (hte ▸ hi)
    vals_lvl_zero := fun l hl => hw.vals_lvl_zero l (hcv ▸ hl)
    vals_level0_sound := fun l hl => hw.vals_level0_sound l (hcv ▸ hl)
    trail_pos_inv := fun i hi => hw.trail_pos_inv i (hte ▸ hi)
    vals_level0_rsn_none := fun l hl => hw.vals_level0_rsn_none l (hcv ▸ hl)
    srch_ok := hal ▸ hw.srch_ok }

public theorem factorWitnessInv_update_watches {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h h' : FullHdr} {vs vs' : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hcl : h'.cur_level = 0#64) (hcv : h'.cur_vars = h.cur_vars)
    (hinc : h'.inconsistent = h.inconsistent) (hal : h'.arena_len = h.arena_len)
    (hte : h'.trail_end = h.trail_end)
    (har : vs'.arena = vs.arena) (hval : vs'.values = vs.values)
    (htrl : vs'.trail = vs.trail) (hlvl : vs'.level = vs.level)
    (htpos : vs'.trail_pos = vs.trail_pos) (hrsn : vs'.reason = vs.reason)
    (hfw : FactorWatchesInv F_cur h'.cur_vars.toNat h'.arena_len.toNat h'.wlen.toNat
      vs'.arena vs'.watch_vec vs'.watch_stk) :
    FactorWitnessInv F0 F_cur h' vs' :=
  { cur_level_zero := hcl
    ext_sound := hcv ▸ hw.ext_sound
    inconsistent_sound := fun hne => hw.inconsistent_sound (hinc ▸ hne)
    arena := hcv ▸ hal ▸ har ▸ hw.arena
    watches := hfw
    trail_lits_lt := fun i hi => by
      rw [htrl, hcv]; exact hw.trail_lits_lt i (hte ▸ hi)
    trail_vars_nodup := fun i j hi hj => by
      rw [htrl]; exact hw.trail_vars_nodup i j (hte ▸ hi) (hte ▸ hj)
    vals_domain := fun l hl => by
      rw [hval]; exact hw.vals_domain l (hcv ▸ hl)
    vals_neg_iff := fun l hl => by
      rw [hval]; exact hw.vals_neg_iff l (hcv ▸ hl)
    trail_vals_true := fun i hi => by
      rw [hval, htrl]; exact hw.trail_vals_true i (hte ▸ hi)
    vals_lvl_zero := fun l hl h1 => by
      rw [hlvl]; exact hw.vals_lvl_zero l (hcv ▸ hl) (hval ▸ h1)
    vals_level0_sound := fun l hl h1 => hw.vals_level0_sound l (hcv ▸ hl) (hval ▸ h1)
    trail_pos_inv := fun i hi => by
      rw [htpos, htrl]; exact hw.trail_pos_inv i (hte ▸ hi)
    vals_level0_rsn_none := fun l hl h1 => by
      rw [hrsn]; exact hw.vals_level0_rsn_none l (hcv ▸ hl) (hval ▸ h1)
    srch_ok := hal ▸ har ▸ hw.srch_ok }

public theorem factorWitnessInv_assignLvl0 {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hmv : h.max_vars.toNat < 2 * dimacsBound) (hcv : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (hvals_len : vs.values.length = 2 * h.max_vars.toNat)
    (hlvl_len : vs.level.length = h.max_vars.toNat)
    (hrsn_len : vs.reason.length = h.max_vars.toNat)
    (htrl_len : vs.trail.length = h.max_vars.toNat)
    (htp_len : vs.trail_pos.length = h.max_vars.toNat)
    {lit : BitVec 32} (hlit : lit.toNat < 2 * h.cur_vars.toNat)
    (hun : vs.values[lit.toNat]?.getD 0#8 = 0#8)
    (hent : (cnfOfClauses F_cur).EntailsClause (cnfClause [lit.toNat]))
    (h' : FullHdr) (hcfg : h.CfgEq h') (hcv' : h'.cur_vars = h.cur_vars)
    (hinc' : h'.inconsistent = h.inconsistent) (hcl' : h'.cur_level = 0#64)
    (hte' : h'.trail_end.toNat = h.trail_end.toNat + 1)
    (hal' : h'.arena_len = h.arena_len) (hwl' : h'.wlen = h.wlen)
    (flags' : List (BitVec 32)) (phases' : List (BitVec 8)) :
    have v := lit.toNat / 2
    have vs' :=
      ((((((vs.set .values ((vs.values.set lit.toNat 1#8).set (lit.toNat ^^^ 1) 255#8)).set
        .phases phases').set .flags flags').set .level (vs.level.set v 0#32)).set
        .reason (vs.reason.set v 4294967295#32)).set
        .trail (vs.trail.set h.trail_end.toNat lit)).set
        .trail_pos (vs.trail_pos.set v (BitVec.ofNat 32 h.trail_end.toNat))
    FactorWitnessInv F0 F_cur h' vs' := by
  intro v vs'
  have hct := clauseTrailOk_assignLvl0 (factorWitnessInv_toClauseTrailOk hw) hmv hcv
    hw.cur_level_zero hvals_len hlvl_len hrsn_len htrl_len htp_len hlit hun hent
    h' hcfg hcv' hinc' hcl' hte' flags' phases'
  dsimp only [ArrVals.set] at hct vs'
  exact
    { cur_level_zero := hcl'
      ext_sound := hct.ext_sound
      inconsistent_sound := hct.inconsistent_sound
      arena := hcv' ▸ hal' ▸ hw.arena
      watches := hcv' ▸ hal' ▸ hwl' ▸ hw.watches
      trail_lits_lt := hct.trail_lits_lt
      trail_vars_nodup := hct.trail_vars_nodup
      vals_domain := hct.vals_domain
      vals_neg_iff := hct.vals_neg_iff
      trail_vals_true := hct.trail_vals_true
      vals_lvl_zero := fun l hl h1 => by
        have hle := hct.vals_lvl_le l hl h1
        rw [hcl'] at hle
        simpa [vs', arrset_simp] using hle
      vals_level0_sound := fun l hl h1 => hct.vals_level0_sound l hl h1 (by
        have hle := hct.vals_lvl_le l hl h1
        rw [hcl'] at hle
        simpa [vs', arrset_simp] using hle)
      trail_pos_inv := hct.trail_pos_inv
      vals_level0_rsn_none := fun l hl h1 => hct.vals_level0_rsn_none l hl h1 (by
        have hle := hct.vals_lvl_le l hl h1
        rw [hcl'] at hle
        simpa [vs', arrset_simp] using hle)
      srch_ok := hal' ▸ hw.srch_ok }

public theorem factorWitnessInv_mark_garb {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (halen : h.arena_len.toNat ≤ vs.arena.length)
    (hw : FactorWitnessInv F0 F_cur h vs)
    {cref : Nat} (href : cref ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (ag' : BitVec 64) :
    have ar' := vs.arena.set cref (arenaHdr vs.arena cref ||| 524288#32)
    have vs' := vs.set .arena ar'
    have h' := h.set_arena_garbage ag'
    arenaClauseRefs ar' h.arena_len.toNat = arenaClauseRefs vs.arena h.arena_len.toNat ∧
      FactorWitnessInv F0 F_cur h' vs' ∧
        (ArenaVarsNodup h.arena_len.toNat vs.arena →
          ArenaVarsNodup h.arena_len.toNat ar') := by
  intro ar' vs' h'
  obtain ⟨hrefs, har', hnod, _, _⟩ := arenaClausesInv_markGarb halen hw.arena href
  refine ⟨hrefs, ?_, hnod⟩
  refine
    { cur_level_zero := hw.cur_level_zero
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := har'
      watches := factorWatchesInv_with_refs (fun r hr => hrefs ▸ hr) hw.watches
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := arenaLargeSrchOk_markGarb halen hw.arena href hw.srch_ok }

public theorem factorWitnessInv_append_clause {F0 : CNF Nat} {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} (hw : FactorWitnessInv F0 F_cur h vs)
    (hal_le : h.arena_len.toNat ≤ vs.arena.length)
    {len : Nat} (hge3 : 3 ≤ len)
    {ar' tmp : List (BitVec 32)}
    (hal'_le : h.arena_len.toNat + 3 + len ≤ ar'.length)
    (htmp_le : len ≤ tmp.length)
    (hlits_lt : ∀ l, l ∈ List.map BitVec.toNat (tmp.take len) → l < 2 * h.cur_vars.toNat)
    (hnodup : (List.map (fun x => x.toNat / 2) (tmp.take len)).Nodup)
    (hent : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (List.map BitVec.toNat (tmp.take len))))
    (hhold : ∀ i, i < h.arena_len.toNat → ar'[i]? = vs.arena[i]?)
    (hnoshrk : ar'[h.arena_len.toNat]?.getD 0#32 &&& 8388608#32 = 0#32)
    (hnogarb : ar'[h.arena_len.toNat]?.getD 0#32 &&& 524288#32 = 0#32)
    (hsrch_slot : (ar'[h.arena_len.toNat + 1]?.getD 0#32).toNat = 2)
    (hsz : (ar'[h.arena_len.toNat + 2]?.getD 0#32).toNat = len)
    (hlits_eq : ∀ i, i < len → ar'[h.arena_len.toNat + 3 + i]? = tmp[i]?)
    {al' : BitVec 64} (hal'_eq : al'.toNat = h.arena_len.toNat + 3 + len) :
    have h' := h.set_arena_len al'
    have vs' := vs.set .arena ar'
    arenaClauseRefs ar' al'.toNat =
        arenaClauseRefs vs.arena h.arena_len.toNat ++ [h.arena_len.toNat] ∧
      (∀ r, r ∈ arenaClauseRefs vs.arena h.arena_len.toNat →
        arenaClauseGarb ar' r = arenaClauseGarb vs.arena r ∧
          arenaClauseLits ar' r = arenaClauseLits vs.arena r) ∧
        arenaClauseGarb ar' h.arena_len.toNat = false ∧
          arenaClauseLits ar' h.arena_len.toNat = List.map BitVec.toNat (tmp.take len) ∧
            FactorWitnessInv F0 F_cur h' vs' ∧
              (ArenaVarsNodup h.arena_len.toNat vs.arena →
                ArenaVarsNodup al'.toNat ar') := by
  intro h' vs'
  obtain ⟨hrefs, hkeep, hng, hlits, har', hnod⟩ := arenaClausesInv_append hw.arena hal_le hge3
    hal'_le htmp_le hlits_lt hnodup hent hhold hnoshrk hnogarb hsz hlits_eq
  refine ⟨hal'_eq ▸ hrefs, hkeep, hng, hlits, ?_, hal'_eq ▸ hnod⟩
  refine
    { cur_level_zero := hw.cur_level_zero
      ext_sound := hw.ext_sound
      inconsistent_sound := hw.inconsistent_sound
      arena := hal'_eq ▸ har'
      watches := factorWatchesInv_with_refs
        (fun r hr => hal'_eq ▸ hrefs ▸ List.mem_append.mpr (Or.inl hr)) hw.watches
      trail_lits_lt := hw.trail_lits_lt
      trail_vars_nodup := hw.trail_vars_nodup
      vals_domain := hw.vals_domain
      vals_neg_iff := hw.vals_neg_iff
      trail_vals_true := hw.trail_vals_true
      vals_lvl_zero := hw.vals_lvl_zero
      vals_level0_sound := hw.vals_level0_sound
      trail_pos_inv := hw.trail_pos_inv
      vals_level0_rsn_none := hw.vals_level0_rsn_none
      srch_ok := hal'_eq ▸ arenaLargeSrchOk_append hw.srch_ok
        (fun r hr => (hw.arena.refs_wf r hr).1) hrefs hhold hsrch_slot (hsz ▸ hge3) }

public abbrev cLet {rs as bs : List Ty} (c : OpCode as bs)
    (args : Tup (Arg Val) as) (k : Tup Val bs → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.let_ { sig := as, code := c, args := args } k

public abbrev cLd {rs : List Ty} (t : Ty) (a : Arg Val i64)
    (k : Val t → Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.load t a k

public abbrev cSt {rs : List Ty} (t : Ty) (v : Arg Val t) (a : Arg Val i64)
    (k : Expr Val Cont rs) : Expr Val Cont rs :=
  Expr.store (t := t) v a k

public theorem wp_eq_expr {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {e₁ e₂ : Expr Val Cont rs} {m : Mem 64} (he : e₁ = e₂) (h : wp Γ Q X e₁ m) :
    wp Γ Q X e₂ m := he ▸ h

end LeanQbe.T.Examples.Kissat.Proofs.Factor
