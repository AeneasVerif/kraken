/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Deps
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Substitute.Basic

/-!
# Tarjan SCC DFS Invariant & Core Transitions (`Proofs.Substitute.TarjanInv`)

Defines `TarjanLoopBase`, `TarjanDfsInv`, termination `measure`, `scc_pop_equiv`, and the
root-init, `dpos`-advance, back-edge, and watch-slice step transitions for
`kissat_determine_representatives` (`set_option framecalc.check true`, zero `Proof.*` imports,
zero `FullMem`, zero `public section`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Kissat.Proofs.Substitute

open Std.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Substitute
open LeanQbe.T.Examples.Kissat.Proofs.Dense

/-- Pure pigeonhole helper: an injection `f : Fin k → Fin n` missing some `v < n` gives `k < n`. -/
public theorem tarjan_inj_lt_of_missing {k n v : Nat} (f : Nat → Nat)
    (hinj : ∀ i j, i < k → j < k → f i = f j → i = j)
    (hrng : ∀ i < k, f i < n) (hv : v < n) (hmiss : ∀ i < k, f i ≠ v) : k < n := by
  induction n generalizing k v f with
  | zero => omega
  | succ m ih =>
    by_cases hk : k = 0
    · omega
    · by_cases hvm : v = m
      · subst v
        have hrng' : ∀ i < k, f i < m := fun i hi => by
          have := hrng i hi; have := hmiss i hi; omega
        by_cases hhit : ∃ i < k, f i = m - 1
        · obtain ⟨i0, hi0, hfi0⟩ := hhit
          let g : Nat → Nat := fun i =>
            if i < i0 then f i else f (i + 1)
          have hgm : ∀ i < k - 1, g i < m := fun i hi => by
            dsimp only [g]; split <;> exact hrng' _ (by omega)
          have hginj : ∀ a b, a < k - 1 → b < k - 1 → g a = g b → a = b := fun a b ha hb heq => by
            dsimp only [g] at heq
            split at heq <;> split at heq
            · exact hinj a b (by omega) (by omega) heq
            · have := hinj a (b + 1) (by omega) (by omega) heq; omega
            · have := hinj (a + 1) b (by omega) (by omega) heq; omega
            · have := hinj (a + 1) (b + 1) (by omega) (by omega) heq; omega
          have hgmiss : ∀ i < k - 1, g i ≠ m - 1 := fun i hi heq => by
            dsimp only [g] at heq
            split at heq
            · have := hinj i i0 (by omega) hi0 (heq.trans hfi0.symm); omega
            · have := hinj (i + 1) i0 (by omega) hi0 (heq.trans hfi0.symm); omega
          have hmpos : 0 < m := by have := hrng' i0 hi0; omega
          have hlt := ih (k := k - 1) (v := m - 1) g hginj hgm (by omega) hgmiss
          omega
        · have hmpos : 0 < m := by have := hrng' 0 (by omega); omega
          have hlt := ih (k := k) (v := m - 1) f hinj hrng' (by omega)
            fun i hi heq => hhit ⟨i, hi, heq⟩
          omega
      · let g : Nat → Nat := fun i => if f i = m then v else f i
        have hginj : ∀ a b, a < k → b < k → g a = g b → a = b := fun a b ha hb heq => by
          dsimp only [g] at heq
          split at heq <;> split at heq
          · exact hinj a b ha hb (by omega)
          · exact absurd heq.symm (hmiss b hb)
          · exact absurd heq (hmiss a ha)
          · exact hinj a b ha hb heq
        have hgrng : ∀ i < k, g i < m := fun i hi => by
          dsimp only [g]; split
          · omega
          · have := hrng i hi; omega
        by_cases hhit : ∃ i < k, f i = m
        · obtain ⟨i0, hi0, hfi0⟩ := hhit
          let g2 : Nat → Nat := fun i => if i < i0 then g i else g (i + 1)
          have hg2inj : ∀ a b, a < k - 1 → b < k - 1 → g2 a = g2 b → a = b :=
            fun a b ha hb heq => by
              dsimp only [g2] at heq
              split at heq <;> split at heq
              · exact hginj a b (by omega) (by omega) heq
              · have := hginj a (b + 1) (by omega) (by omega) heq; omega
              · have := hginj (a + 1) b (by omega) (by omega) heq; omega
              · have := hginj (a + 1) (b + 1) (by omega) (by omega) heq; omega
          have hg2rng : ∀ i < k - 1, g2 i < m := fun i hi => by
            dsimp only [g2]; split <;> exact hgrng _ (by omega)
          have hg2miss : ∀ i < k - 1, g2 i ≠ v := fun i hi heq => by
            have hgi0 : g i0 = v := by simp [g, hfi0]
            dsimp only [g2] at heq
            split at heq
            · have := hginj i i0 (by omega) hi0 (heq.trans hgi0.symm); omega
            · have := hginj (i + 1) i0 (by omega) hi0 (heq.trans hgi0.symm); omega
          have hlt := ih (k := k - 1) (v := v) g2 hg2inj hg2rng (by omega) hg2miss
          omega
        · have hlt := ih (k := k) (v := v) f hinj
            (fun i hi => by have := hrng i hi; have : f i ≠ m := fun h => hhit ⟨i, hi, h⟩; omega)
            (by omega) hmiss
          omega

/-- Header agreement for `kissat_determine_representatives`: only `tmp_cnt`, `inconsistent`, and
`res_sz` change. -/
@[expose] public def TarjanHdrEq (h0 h : FullHdr) : Prop :=
  h = ((h0.set_tmp_cnt h.tmp_cnt).set_inconsistent h.inconsistent).set_res_sz h.res_sz

public theorem tarjanHdrEq_refl (h : FullHdr) : TarjanHdrEq h h := by
  unfold TarjanHdrEq; cases h; rfl

public theorem tarjanHdrEq_set_tmp_cnt {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) (v : BitVec 64) :
    TarjanHdrEq h0 (h.set_tmp_cnt v) := by
  unfold TarjanHdrEq at heq ⊢; rw [heq]; cases h0; rfl

public theorem tarjanHdrEq_set_res_sz {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) (v : BitVec 64) :
    TarjanHdrEq h0 (h.set_res_sz v) := by
  unfold TarjanHdrEq at heq ⊢; rw [heq]; cases h0; rfl

public theorem tarjanHdrEq_set_inconsistent {h0 h : FullHdr} (heq : TarjanHdrEq h0 h)
    (v : BitVec 64) : TarjanHdrEq h0 (h.set_inconsistent v) := by
  unfold TarjanHdrEq at heq ⊢; rw [heq]; cases h0; rfl

public theorem tarjanHdrEq_denseFrame {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) :
    DenseHdrFrame h0 h := by
  rw [heq]; cases h0; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

public theorem tarjanHdrEq_bounds {h0 h : FullHdr} (heq : TarjanHdrEq h0 h)
    (hb : DenseHdrBounds h0) : DenseHdrBounds h := by
  rw [heq]; exact { hb with }

public theorem tarjanHdrEq_max_vars {h0 h : FullHdr} (heq : TarjanHdrEq h0 h) :
    h.max_vars = h0.max_vars := by
  rw [heq]; cases h0; rfl

/-- Common base invariants carried across all `kissat_determine_representatives` loops and joins. -/
@[expose] public def TarjanLoopBase (F_cur : List (List Nat)) (h0 h : FullHdr)
    (vs0 vs : ArrVals) : Prop :=
  TarjanHdrEq h0 h ∧
  ArrLensOk h tarjanSccArrs vs ∧
  vs.flags = vs0.flags ∧ vs.watch_vec = vs0.watch_vec ∧ vs.watch_stk = vs0.watch_stk ∧
  h.res_sz.toNat ≤ h0.max_vars.toNat ∧
  PartialReprInv F_cur h0.cur_vars.toNat vs.repr ∧
  UnitsSoundInv F_cur h0.cur_vars.toNat vs.shrink_stk h.res_sz.toNat ∧
  (h.inconsistent ≠ 0#64 → (cnfOfClauses F_cur).Unsat)

/-- A literal is active in `vs0.flags` and within `2 * h0.cur_vars`. -/
@[expose] public def activeLit (h0 : FullHdr) (vs0 : ArrVals) (l : Nat) : Prop :=
  l < 2 * h0.cur_vars.toNat ∧ (vs0.flags[l / 2]?.getD 0#32 &&& 1#32) ≠ 0#32

/-- Active binary implication graph edge `u → v` read from `vs0.watch_vec`/`vs0.watch_stk`. -/
@[expose] public def activeEdge (h0 : FullHdr) (vs0 : ArrVals) (u v : Nat) : Prop :=
  activeLit h0 vs0 u ∧ activeLit h0 vs0 v ∧
  v ∈ sliceBinsFrom vs0.watch_stk (watchOff vs0.watch_vec (u ^^^ 1))
    (watchSize vs0.watch_vec (u ^^^ 1))

public theorem activeEdge_binEdge {F_cur : List (List Nat)} {h0 : FullHdr}
    {ar : List (BitVec 32)} {vs0 : ArrVals}
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    {u v : Nat} (he : activeEdge h0 vs0 u v) : BinEdge (cnfOfClauses F_cur) u v := by
  have hbe :=
    watchSlice_mem_sliceBinsFrom (hwat.slices (u ^^^ 1) (litNeg_lt_two_mul he.1.1)) v he.2.2
  have hnn : (u ^^^ 1) ^^^ 1 = u := by simpa [litNeg] using litNeg_litNeg u
  simpa only [hnn] using hbe.2

/-- Membership on the Tarjan SCC stack `work_stk1[0 ..< tmp_cnt)`. -/
@[expose] public def onScc (h : FullHdr) (vs : ArrVals) (l : Nat) : Prop :=
  ∃ j < h.tmp_cnt.toNat, (vs.work_stk1[j]?.getD 0#32).toNat = l

/-- Membership on the DFS call stack `work_stk2[0 ..< dsp)`. -/
@[expose] public def onDv (vs : ArrVals) (dsp l : Nat) : Prop :=
  ∃ i < dsp, (vs.work_stk2[i]?.getD 0#32).toNat = l

/-- Remaining watch-scan work sum across the `k` open DFS frames. -/
@[expose] public def dvWorkSum (vs0 vs : ArrVals) : Nat → Nat
  | 0 => 0
  | k + 1 =>
    let lit := (vs.work_stk2[k]?.getD 0#32).toNat
    let sz := watchSize vs0.watch_vec (lit ^^^ 1)
    let pos := (vs.wsort[k]?.getD 0#32).toNat
    dvWorkSum vs0 vs k + (sz - pos + 1)

public theorem dvWorkSum_congr {vs0 vs1 vs2 : ArrVals} :
    ∀ k, (∀ i < k, vs1.work_stk2[i]? = vs2.work_stk2[i]? ∧
      vs1.wsort[i]? = vs2.wsort[i]?) →
      dvWorkSum vs0 vs1 k = dvWorkSum vs0 vs2 k
  | 0, _ => rfl
  | k + 1, h => by
    unfold dvWorkSum
    rw [dvWorkSum_congr k (fun i hi => h i (by omega)), (h k (by omega)).1, (h k (by omega)).2]

/-- Complete Tarjan SCC DFS invariant over `FullHdr` and `ArrVals`. -/
public structure TarjanDfsInv (F_cur : List (List Nat)) (ar : List (BitVec 32))
    (h0 h : FullHdr) (vs0 vs : ArrVals) (root mroot reached dsp : Nat) : Prop where
  hdr_eq : TarjanHdrEq h0 h
  len_ok : ArrLensOk h tarjanSccArrs vs
  flags_eq : vs.flags = vs0.flags
  wvec_eq : vs.watch_vec = vs0.watch_vec
  wstk_eq : vs.watch_stk = vs0.watch_stk
  inc0 : h.inconsistent = 0#64
  rsz_le : h.res_sz.toNat ≤ h0.max_vars.toNat
  partial_repr : PartialReprInv F_cur h0.cur_vars.toNat vs.repr
  units_ok : UnitsSoundInv F_cur h0.cur_vars.toNat vs.shrink_stk h.res_sz.toNat
  reached_le : reached ≤ 2 * h0.cur_vars.toNat
  tmk_le : ∀ l < 2 * h0.cur_vars.toNat, (vs.tarjan_mark[l]?.getD 0#32).toNat ≤ reached
  tmk_inj : ∀ a b, a < 2 * h0.cur_vars.toNat → b < 2 * h0.cur_vars.toNat →
    1 ≤ (vs.tarjan_mark[a]?.getD 0#32).toNat →
    (vs.tarjan_mark[a]?.getD 0#32).toNat = (vs.tarjan_mark[b]?.getD 0#32).toNat → a = b
  tmk_surj : ∀ t, 1 ≤ t → t ≤ reached →
    ∃ l < 2 * h0.cur_vars.toNat, (vs.tarjan_mark[l]?.getD 0#32).toNat = t
  tmk_active : ∀ l < 2 * h0.cur_vars.toNat,
    1 ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat → activeLit h0 vs0 l
  top_le : h.tmp_cnt.toNat ≤ reached
  scc_lt : ∀ i < h.tmp_cnt.toNat, (vs.work_stk1[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat
  scc_tmk_ge : ∀ i < h.tmp_cnt.toNat,
    1 ≤ mroot ∧
    mroot ≤ (vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32).toNat
  scc_tmk_mono : ∀ i j, i < j → j < h.tmp_cnt.toNat →
    (vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32).toNat <
    (vs.tarjan_mark[(vs.work_stk1[j]?.getD 0#32).toNat]?.getD 0#32).toNat
  scc_iff_trc : ∀ l < 2 * h0.cur_vars.toNat,
    onScc h vs l ↔
      (1 ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat ∧
       vs.tarjan_reach[l]?.getD 0#32 ≠ 0xFFFFFFFF#32)
  trc_range : ∀ i < h.tmp_cnt.toNat,
    let x := (vs.work_stk1[i]?.getD 0#32).toNat
    mroot ≤ (vs.tarjan_reach[x]?.getD 0#32).toNat ∧
    (vs.tarjan_reach[x]?.getD 0#32).toNat ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat
  trc_witness : ∀ i < h.tmp_cnt.toNat,
    let x := (vs.work_stk1[i]?.getD 0#32).toNat
    ∃ w < 2 * h0.cur_vars.toNat, onScc h vs w ∧
      (vs.tarjan_mark[w]?.getD 0#32).toNat = (vs.tarjan_reach[x]?.getD 0#32).toNat ∧
      BinReach (cnfOfClauses F_cur) x w
  dsp_le : dsp ≤ h.tmp_cnt.toNat
  dv_on_scc : ∀ i < dsp, onScc h vs (vs.work_stk2[i]?.getD 0#32).toNat
  dv_tmk_mono : ∀ i j, i < j → j < dsp →
    (vs.tarjan_mark[(vs.work_stk2[i]?.getD 0#32).toNat]?.getD 0#32).toNat <
    (vs.tarjan_mark[(vs.work_stk2[j]?.getD 0#32).toNat]?.getD 0#32).toNat
  dv0_root : 0 < dsp →
    (vs.work_stk2[0]?.getD 0#32).toNat = root ∧
    (vs.work_stk1[0]?.getD 0#32).toNat = root ∧
    (vs.tarjan_mark[root]?.getD 0#32).toNat = mroot ∧ activeLit h0 vs0 root
  dv_edges : ∀ i, i + 1 < dsp →
    activeEdge h0 vs0 (vs.work_stk2[i]?.getD 0#32).toNat
      (vs.work_stk2[i + 1]?.getD 0#32).toNat
  dpos_slice : ∀ i < dsp,
    let lit := (vs.work_stk2[i]?.getD 0#32).toNat
    let nl := lit ^^^ 1
    let off := watchOff vs0.watch_vec nl
    let sz := watchSize vs0.watch_vec nl
    let pos := (vs.wsort[i]?.getD 0#32).toNat
    pos ≤ sz ∧
    WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
      nl (off + pos) (sz - pos) ∧
    ∃ scanned, sliceBinsFrom vs0.watch_stk off sz =
        scanned ++ sliceBinsFrom vs0.watch_stk (off + pos) (sz - pos) ∧
      ∀ ot ∈ scanned, activeLit h0 vs0 ot →
        1 ≤ (vs.tarjan_mark[ot]?.getD 0#32).toNat ∧
        (onScc h vs ot → (i + 1 < dsp → ot ≠ (vs.work_stk2[i + 1]?.getD 0#32).toNat) →
          (vs.tarjan_reach[lit]?.getD 0#32).toNat ≤ (vs.tarjan_reach[ot]?.getD 0#32).toNat) ∧
        (i + 1 < dsp → ot = (vs.work_stk2[i + 1]?.getD 0#32).toNat ∨
          (vs.tarjan_mark[ot]?.getD 0#32).toNat <
            (vs.tarjan_mark[(vs.work_stk2[i + 1]?.getD 0#32).toNat]?.getD 0#32).toNat)
  pop_trc_lt : ∀ u, onScc h vs u → ¬ onDv vs dsp u →
    (vs.tarjan_reach[u]?.getD 0#32).toNat < (vs.tarjan_mark[u]?.getD 0#32).toNat
  pop_edges_vis : ∀ u v, onScc h vs u → ¬ onDv vs dsp u → activeEdge h0 vs0 u v →
    1 ≤ (vs.tarjan_mark[v]?.getD 0#32).toNat
  pop_trc_fwd : ∀ u v, onScc h vs u → ¬ onDv vs dsp u → activeEdge h0 vs0 u v → onScc h vs v →
    (vs.tarjan_mark[u]?.getD 0#32).toNat < (vs.tarjan_mark[v]?.getD 0#32).toNat →
    (vs.tarjan_reach[u]?.getD 0#32).toNat ≤ (vs.tarjan_reach[v]?.getD 0#32).toNat
  pop_dv_order : ∀ u i, onScc h vs u → ¬ onDv vs dsp u → i < dsp →
    activeEdge h0 vs0 u (vs.work_stk2[i]?.getD 0#32).toNat →
    (vs.tarjan_mark[(vs.work_stk2[i]?.getD 0#32).toNat]?.getD 0#32).toNat <
    (vs.tarjan_mark[u]?.getD 0#32).toNat
  scc_parent_ge : ∀ j < h.tmp_cnt.toNat, ∀ d < dsp,
    (vs.tarjan_mark[(vs.work_stk2[d]?.getD 0#32).toNat]?.getD 0#32).toNat <
    (vs.tarjan_mark[(vs.work_stk1[j]?.getD 0#32).toNat]?.getD 0#32).toNat →
    ∃ i < j,
      (vs.tarjan_mark[(vs.work_stk2[d]?.getD 0#32).toNat]?.getD 0#32).toNat ≤
        (vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32).toNat ∧
      activeEdge h0 vs0 (vs.work_stk1[i]?.getD 0#32).toNat (vs.work_stk1[j]?.getD 0#32).toNat
  mroot_reach : 0 < dsp →
    ∀ l < 2 * h0.cur_vars.toNat,
      mroot ≤ (vs.tarjan_mark[l]?.getD 0#32).toNat → BinReach (cnfOfClauses F_cur) root l

namespace TarjanDfsInv

variable {F_cur : List (List Nat)} {ar : List (BitVec 32)}
  {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat}

public theorem toBase (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp) :
    TarjanLoopBase F_cur h0 h vs0 vs :=
  ⟨hd.hdr_eq, hd.len_ok, hd.flags_eq, hd.wvec_eq, hd.wstk_eq, hd.rsz_le, hd.partial_repr,
   hd.units_ok, fun hc => absurd hd.inc0 hc⟩

public theorem onScc_lt (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    {u : Nat} (hu : onScc h vs u) : u < 2 * h0.cur_vars.toNat :=
  let ⟨j, hj, hje⟩ := hu; hje ▸ hd.scc_lt j hj

public theorem dv_lt (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    {i : Nat} (hi : i < dsp) : (vs.work_stk2[i]?.getD 0#32).toNat < 2 * h0.cur_vars.toNat :=
  hd.onScc_lt (hd.dv_on_scc i hi)

public theorem reached_lt_of_unvisited
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    {l : Nat} (hl : l < 2 * h0.cur_vars.toNat)
    (h0m : (vs.tarjan_mark[l]?.getD 0#32).toNat = 0) : reached < 2 * h0.cur_vars.toNat := by
  let f : Nat → Nat := fun k =>
    if hk : k < reached then (hd.tmk_surj (k + 1) (by omega) (by omega)).choose else 0
  have hf : ∀ k (hk : k < reached),
      f k < 2 * h0.cur_vars.toNat ∧ (vs.tarjan_mark[f k]?.getD 0#32).toNat = k + 1 :=
    fun k hk => by
      simp only [f, hk, ↓reduceDIte]
      exact (hd.tmk_surj (k + 1) (by omega) (by omega)).choose_spec
  refine tarjan_inj_lt_of_missing (v := l) f (fun i j hi hj heq => ?_)
    (fun i hi => (hf i hi).1) hl (fun i hi heq => ?_)
  · have h1 := (hf i hi).2; have h2 := (hf j hj).2; rw [heq] at h1; omega
  · have h1 := (hf i hi).2; rw [heq, h0m] at h1; omega

@[expose] public def measure (h0 : FullHdr) (vs0 vs : ArrVals) (reached dsp : Nat) : Nat :=
  (2 * h0.cur_vars.toNat - reached) * (h0.wcap.toNat + 2) + dvWorkSum vs0 vs dsp

public theorem dvWorkSum_split_aux {vs0 vs : ArrVals} {dsp : Nat} (hdsp : 0 < dsp) :
    dvWorkSum vs0 vs dsp = dvWorkSum vs0 vs (dsp - 1) +
      (watchSize vs0.watch_vec ((vs.work_stk2[dsp - 1]?.getD 0#32).toNat ^^^ 1) -
        (vs.wsort[dsp - 1]?.getD 0#32).toNat + 1) := by
  cases dsp with | zero => omega | succ _ => rfl

public theorem measure_pos (hdsp : 0 < dsp) : 0 < measure h0 vs0 vs reached dsp := by
  cases dsp with
  | zero => omega
  | succ k =>
    have hs := dvWorkSum_split_aux (vs0 := vs0) (vs := vs) (Nat.succ_pos k)
    dsimp only [measure]; rw [hs]; omega

public theorem reset_empty (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (htc0 : h.tmp_cnt.toNat = 0) : TarjanDfsInv F_cur ar h0 h vs0 vs 0 1 reached 0 :=
  { hd with
    top_le := by omega, scc_lt := by omega, scc_tmk_ge := by omega, scc_tmk_mono := by omega
    trc_range := by omega, trc_witness := by omega, dsp_le := by omega, dv_on_scc := by omega
    dv_tmk_mono := by omega, dv0_root := by omega, dv_edges := by omega, dpos_slice := by omega
    pop_trc_lt := fun _ ⟨_, h, _⟩ => by omega, pop_edges_vis := fun _ _ ⟨_, h, _⟩ => by omega
    pop_trc_fwd := fun _ _ ⟨_, h, _⟩ => by omega, pop_dv_order := fun _ _ ⟨_, h, _⟩ => by omega
    scc_parent_ge := by omega, mroot_reach := by omega }

public theorem scc_pop_equiv (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hdsp : 0 < dsp)
    (htrc_eq : (vs.tarjan_reach[(vs.work_stk2[dsp - 1]?.getD 0#32).toNat]?.getD 0#32).toNat =
      (vs.tarjan_mark[(vs.work_stk2[dsp - 1]?.getD 0#32).toNat]?.getD 0#32).toNat)
    (hscan : ∀ v, activeEdge h0 vs0 (vs.work_stk2[dsp - 1]?.getD 0#32).toNat v → onScc h vs v →
      (vs.tarjan_mark[(vs.work_stk2[dsp - 1]?.getD 0#32).toNat]?.getD 0#32).toNat ≤
        (vs.tarjan_reach[v]?.getD 0#32).toNat) :
    ∃ k0 < h.tmp_cnt.toNat,
      vs.work_stk1[k0]?.getD 0#32 = vs.work_stk2[dsp - 1]?.getD 0#32 ∧
      (∀ j, k0 < j → j < h.tmp_cnt.toNat →
        vs.work_stk1[j]?.getD 0#32 ≠ vs.work_stk2[dsp - 1]?.getD 0#32) ∧
      (dsp = 1 → k0 = 0) ∧
      (∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
        LitEquiv (cnfOfClauses F_cur) (vs.work_stk1[j]?.getD 0#32).toNat
          (vs.work_stk2[dsp - 1]?.getD 0#32).toNat) := by
  let lit := (vs.work_stk2[dsp - 1]?.getD 0#32).toNat
  obtain ⟨k0, hk0_lt, hk0_eq⟩ := hd.dv_on_scc (dsp - 1) (by omega)
  have hk0_bv : vs.work_stk1[k0]?.getD 0#32 = vs.work_stk2[dsp - 1]?.getD 0#32 :=
    BitVec.eq_of_toNat_eq hk0_eq
  have hk0_uniq : ∀ j, k0 < j → j < h.tmp_cnt.toNat →
      vs.work_stk1[j]?.getD 0#32 ≠ vs.work_stk2[dsp - 1]?.getD 0#32 :=
    fun j hj1 hj2 heq => by have := hd.scc_tmk_mono k0 j hj1 hj2; rw [heq, hk0_bv] at this; omega
  have hk0_zero : dsp = 1 → k0 = 0 := fun h1 => Classical.byContradiction fun hz => by
    have h0r := hd.dv0_root hdsp; have hmt := hd.scc_tmk_mono 0 k0 (by omega) hk0_lt
    have hk0_rt : (vs.work_stk1[k0]?.getD 0#32).toNat = root := by rw [hk0_eq, h1]; exact h0r.1
    rw [h0r.2.1, hk0_rt] at hmt; omega
  have hnot_dv : ∀ j, k0 < j → j < h.tmp_cnt.toNat →
      ¬ onDv vs dsp (vs.work_stk1[j]?.getD 0#32).toNat := fun j hj1 hj2 ⟨d, hd', hdeq⟩ => by
    have hlt1 := hd.scc_tmk_mono k0 j hj1 hj2; rw [hk0_eq, ← hdeq] at hlt1
    by_cases hde : d = dsp - 1
    · subst hde; omega
    · have := hd.dv_tmk_mono d (dsp - 1) (by omega) (by omega); omega
  have hge_of_tmk : ∀ i < h.tmp_cnt.toNat,
      (vs.tarjan_mark[lit]?.getD 0#32).toNat ≤
        (vs.tarjan_mark[(vs.work_stk1[i]?.getD 0#32).toNat]?.getD 0#32).toNat →
      k0 ≤ i := fun i hi hle => Classical.byContradiction fun hlt => by
    have hmt := hd.scc_tmk_mono i k0 (by omega) hk0_lt; rw [hk0_eq] at hmt
    dsimp only [lit] at hle; omega
  have htrc_ge : ∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
      (vs.tarjan_mark[lit]?.getD 0#32).toNat ≤
        (vs.tarjan_reach[(vs.work_stk1[j]?.getD 0#32).toNat]?.getD 0#32).toNat := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj1 hj2; rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
      · rw [hk0_eq]; exact Nat.le_of_eq htrc_eq.symm
      · have hlt := hd.scc_tmk_mono k0 j hgt hj2; rw [hk0_eq] at hlt
        obtain ⟨i, hij, hi_tmk, hedge⟩ := hd.scc_parent_ge j hj2 (dsp - 1) (by omega) hlt
        have hi_ge := hge_of_tmk i (by omega) hi_tmk
        rcases Nat.eq_or_lt_of_le hi_ge with rfl | higt
        · rw [hk0_eq] at hedge; exact hscan _ hedge ⟨j, hj2, rfl⟩
        · exact Nat.le_trans (ih i hij hi_ge (by omega))
            (hd.pop_trc_fwd _ _ ⟨i, by omega, rfl⟩ (hnot_dv i higt (by omega)) hedge
              ⟨j, hj2, rfl⟩ (hd.scc_tmk_mono i j hij hj2))
  have hdown : ∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
      BinReach (cnfOfClauses F_cur) lit (vs.work_stk1[j]?.getD 0#32).toNat := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj1 hj2; rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
      · dsimp only [lit]; rw [hk0_eq]; exact BinReach.refl _
      · have hlt := hd.scc_tmk_mono k0 j hgt hj2; rw [hk0_eq] at hlt
        obtain ⟨i, hij, hi_tmk, hedge⟩ := hd.scc_parent_ge j hj2 (dsp - 1) (by omega) hlt
        exact binReach_trans (ih i hij (hge_of_tmk i (by omega) hi_tmk) (by omega))
          (BinReach.step (activeEdge_binEdge hwat hedge) (BinReach.refl _))
  have hup : ∀ j, k0 ≤ j → j < h.tmp_cnt.toNat →
      BinReach (cnfOfClauses F_cur) (vs.work_stk1[j]?.getD 0#32).toNat lit := by
    intro j; induction j using Nat.strongRecOn with
    | ind j ih =>
      intro hj1 hj2; rcases Nat.eq_or_lt_of_le hj1 with rfl | hgt
      · dsimp only [lit]; rw [hk0_eq]; exact BinReach.refl _
      · have hlt_trc := hd.pop_trc_lt _ ⟨j, hj2, rfl⟩ (hnot_dv j hgt hj2)
        have hge_trc := htrc_ge j hj1 hj2
        obtain ⟨_, _, ⟨i, hi_lt, rfl⟩, htmk_w, hreach_w⟩ := hd.trc_witness j hj2
        have hij : i < j := Classical.byContradiction fun hle => by
          rcases Nat.eq_or_lt_of_le (Nat.le_of_not_gt hle) with rfl | hji
          · omega
          · have := hd.scc_tmk_mono j i hji hi_lt; omega
        exact binReach_trans hreach_w (ih i hij (hge_of_tmk i hi_lt (by omega)) hi_lt)
  refine ⟨k0, hk0_lt, hk0_bv, hk0_uniq, hk0_zero, fun j hj1 hj2 =>
    ⟨binReach_sound (hup j hj1 hj2), ?_⟩⟩
  have hd_s := binReach_sound (hdown j hj1 hj2)
  rw [CNF.entails_clause_def] at hd_s ⊢; intro α hα
  have h1 := (clauseEvalVal_iff α _).mpr (hd_s α hα); rw [← clauseEvalVal_iff]
  simp only [clauseEvalVal, List.any_cons, List.any_nil, Bool.or_false] at h1 ⊢
  simpa [Bool.or_comm] using h1

end TarjanDfsInv

attribute [local grind =] List.getElem?_set_self List.getElem?_set_ne Option.getD_some

public theorem dvWorkSum_split {vs0 vs : ArrVals} {dsp : Nat} (hdsp : 0 < dsp) :
    dvWorkSum vs0 vs dsp = dvWorkSum vs0 vs (dsp - 1) +
      (watchSize vs0.watch_vec ((vs.work_stk2[dsp - 1]?.getD 0#32).toNat ^^^ 1) -
        (vs.wsort[dsp - 1]?.getD 0#32).toNat + 1) :=
  TarjanDfsInv.dvWorkSum_split_aux hdsp

public theorem tarjan_arrLensOk_upd {h0 h h' : FullHdr} {vs vs' : ArrVals}
    (heq : TarjanHdrEq h0 h) (heq' : TarjanHdrEq h0 h')
    (hlen : ArrLensOk h tarjanSccArrs vs)
    (hrep : vs'.repr.length = vs.repr.length)
    (htmk : vs'.tarjan_mark.length = vs.tarjan_mark.length)
    (htrc : vs'.tarjan_reach.length = vs.tarjan_reach.length)
    (hws1 : vs'.work_stk1.length = vs.work_stk1.length)
    (hws2 : vs'.work_stk2.length = vs.work_stk2.length)
    (hwso : vs'.wsort.length = vs.wsort.length)
    (hsst : vs'.shrink_stk.length = vs.shrink_stk.length)
    (hfl : vs'.flags = vs.flags)
    (hwv : vs'.watch_vec = vs.watch_vec)
    (hws : vs'.watch_stk = vs.watch_stk) :
    ArrLensOk h' tarjanSccArrs vs' := by
  have hcfg : h.CfgEq h' := by
    have hc1 : h0.CfgEq h := (tarjanHdrEq_denseFrame heq).cfg
    have hc2 : h0.CfgEq h' := (tarjanHdrEq_denseFrame heq').cfg
    exact hc1.symm.trans hc2
  intro a ha
  rw [expectedArrLen_congr_hdr hcfg a]
  have h0a := hlen a ha
  cases a with
  | repr => exact hrep.trans h0a
  | tarjan_mark => exact htmk.trans h0a
  | tarjan_reach => exact htrc.trans h0a
  | work_stk1 => exact hws1.trans h0a
  | work_stk2 => exact hws2.trans h0a
  | wsort => exact hwso.trans h0a
  | shrink_stk => exact hsst.trans h0a
  | flags => exact (congrArg List.length hfl).trans h0a
  | watch_vec => exact (congrArg List.length hwv).trans h0a
  | watch_stk => exact (congrArg List.length hws).trans h0a
  | _ => exact absurd ha (by decide)

public theorem tarjan_init_root {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached : Nat}
    (hb0 : DenseHdrBounds h0)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs 0 mroot reached 0)
    (htop0 : h.tmp_cnt.toNat = 0)
    (hact : activeLit h0 vs0 root)
    (h0m : (vs.tarjan_mark[root]?.getD 0#32).toNat = 0) :
    let reached' := reached + 1
    let r32 := BitVec.ofNat 32 reached'; let rt32 := BitVec.ofNat 32 root
    let h' := h.set_tmp_cnt 1#64
    let vs' : ArrVals :=
      { vs with
        work_stk2 := vs.work_stk2.set 0 rt32, wsort := vs.wsort.set 0 0#32
        tarjan_mark := vs.tarjan_mark.set root r32
        tarjan_reach := vs.tarjan_reach.set root r32
        work_stk1 := vs.work_stk1.set 0 rt32 }
    reached' ≤ 2 * h0.cur_vars.toNat ∧
    TarjanDfsInv F_cur ar h0 h' vs0 vs' root reached' reached' 1 := by
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hreach_lt := hd.reached_lt_of_unvisited hact.1 h0m
  have hr32 : (BitVec.ofNat 32 (reached + 1)).toNat = reached + 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hrt32 : (BitVec.ofNat 32 root).toNat = root := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := hact.1; omega)]
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd.hdr_eq
  have hscc_l : vs.work_stk1.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .work_stk1 (by decide)
  have hdv_l : vs.work_stk2.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .work_stk2 (by decide)
  have hdp_l : vs.wsort.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .wsort (by decide)
  have htmk_l : vs.tarjan_mark.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .tarjan_mark (by decide)
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .tarjan_reach (by decide)
  have hrt_lt : root < 2 * h0.max_vars.toNat := by have := hact.1; omega
  have h0_lt : 0 < 2 * h0.max_vars.toNat := by omega
  intro reached' r32 rt32 h' vs'
  have heq' : TarjanHdrEq h0 h' := tarjanHdrEq_set_tmp_cnt hd.hdr_eq 1#64
  have htc' : h'.tmp_cnt.toNat = 1 := rfl
  have hscc_onDv : ∀ u, onScc h' vs' u → onDv vs' 1 u := by
    rintro u ⟨j, hj, hjeq⟩; rw [htc'] at hj; obtain rfl : j = 0 := by omega
    exact ⟨0, by omega, by dsimp only [vs'] at hjeq ⊢; grind⟩
  refine ⟨by omega, {
      hdr_eq := heq'
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq heq' hd.len_ok rfl (by simp [vs']) (by simp [vs'])
        (by simp [vs']) (by simp [vs']) (by simp [vs']) rfl rfl rfl rfl
      flags_eq := hd.flags_eq, wvec_eq := hd.wvec_eq, wstk_eq := hd.wstk_eq
      inc0 := hd.inc0, rsz_le := hd.rsz_le, reached_le := by omega
      partial_repr := hd.partial_repr, units_ok := hd.units_ok
      tmk_le := fun l hl => by
        dsimp only [vs']; by_cases hlr : l = root; · subst hlr; grind
        · have := hd.tmk_le l hl; grind
      tmk_inj := fun a b ha hb hpos heq => by
        dsimp only [vs'] at hpos heq; by_cases har : a = root <;> by_cases hbr : b = root
        · omega
        · subst har; have := hd.tmk_le b hb; grind
        · subst hbr; have := hd.tmk_le a ha; grind
        · rw [List.getElem?_set_ne (Ne.symm har)] at hpos heq
          rw [List.getElem?_set_ne (Ne.symm hbr)] at heq; exact hd.tmk_inj a b ha hb hpos heq
      tmk_surj := fun t ht1 ht2 => by
        dsimp only [vs']; by_cases htr : t = reached + 1
        · subst htr; exact ⟨root, hact.1, by grind⟩
        · obtain ⟨l, hl, hlt⟩ := hd.tmk_surj t ht1 (by omega)
          exact ⟨l, hl, by rw [List.getElem?_set_ne (fun he => by subst he; omega)]; exact hlt⟩
      tmk_active := fun l hl hpos => by
        dsimp only [vs'] at hpos; by_cases hlr : l = root; · subst hlr; exact hact
        · rw [List.getElem?_set_ne (Ne.symm hlr)] at hpos; exact hd.tmk_active l hl hpos
      top_le := by rw [htc']; omega
      scc_lt := fun i hi => by
        rw [htc'] at hi; obtain rfl : i = 0 := by omega
        dsimp only [vs']; have := hact.1; grind
      scc_tmk_ge := fun i hi => by
        rw [htc'] at hi; obtain rfl : i = 0 := by omega
        dsimp only [vs']; grind
      scc_tmk_mono := fun _ _ _ hlt => by rw [htc'] at hlt; omega
      scc_iff_trc := fun l hl => by
        dsimp only [onScc, vs']; rw [htc']; constructor
        · rintro ⟨j, hj, hjeq⟩; obtain rfl : j = 0 := by omega
          have hlr : root = l := by grind
          subst hlr; refine ⟨by grind, fun heq => ?_⟩
          rw [List.getElem?_set_self (by omega), Option.getD_some] at heq
          have := congrArg BitVec.toNat heq; rw [hr32] at this; revert this; simp; omega
        · rintro ⟨hpos, hne⟩; by_cases hlr : l = root; · subst hlr; exact ⟨0, by omega, by grind⟩
          · rw [List.getElem?_set_ne (Ne.symm hlr)] at hpos hne
            obtain ⟨_, hj, _⟩ := (hd.scc_iff_trc l hl).mpr ⟨hpos, hne⟩; omega
      trc_range := fun i hi => by
        rw [htc'] at hi
        obtain rfl : i = 0 := by omega
        dsimp only [vs']; grind
      trc_witness := fun i hi => by
        rw [htc'] at hi; obtain rfl : i = 0 := by omega
        refine ⟨root, hact.1, ⟨0, by rw [htc']; omega, by dsimp only [vs']; grind⟩,
          by dsimp only [vs']; grind, ?_⟩
        dsimp only [vs']
        rw [List.getElem?_set_self (by omega), Option.getD_some, hrt32]; exact BinReach.refl _
      dsp_le := by rw [htc']; omega
      dv_on_scc := fun i hi => by
        obtain rfl : i = 0 := by omega
        exact ⟨0, by rw [htc']; omega, by dsimp only [vs']; grind⟩
      dv_tmk_mono := by omega
      dv0_root := fun _ =>
        ⟨by dsimp only [vs']; grind, by dsimp only [vs']; grind, by dsimp only [vs']; grind, hact⟩
      dv_edges := fun _ hi => by omega
      dpos_slice := fun i hi => by
        obtain rfl : i = 0 := by omega
        dsimp only [vs']
        rw [List.getElem?_set_self (by omega), List.getElem?_set_self (by omega),
          Option.getD_some, Option.getD_some, hrt32]
        simp only [show (0#32 : BitVec 32).toNat = 0 from rfl, Nat.add_zero, Nat.sub_zero]
        exact ⟨Nat.zero_le _, hwat.slices _ (litNeg_lt_two_mul hact.1), [], by simp,
          fun _ hm => nomatch hm⟩
      pop_trc_lt := fun u hu hnd => absurd (hscc_onDv u hu) hnd
      pop_edges_vis := fun u _ hu hnd => absurd (hscc_onDv u hu) hnd
      pop_trc_fwd := fun u _ hu hnd => absurd (hscc_onDv u hu) hnd
      pop_dv_order := fun u _ hu hnd => absurd (hscc_onDv u hu) hnd
      scc_parent_ge := fun j hj d hdt hlt => by
        rw [htc'] at hj
        obtain rfl : j = 0 := by omega
        obtain rfl : d = 0 := by omega
        dsimp only [vs'] at hlt; grind
      mroot_reach := fun _ l hl hge => by
        dsimp only [vs'] at hge; by_cases hlr : l = root; · subst hlr; exact BinReach.refl _
        · have := hd.tmk_le l hl; grind }⟩

public theorem tarjan_advance_dpos {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat}
    (hb0 : DenseHdrBounds h0)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) {pos' : BitVec 32}
    (hpos_gt : (vs.wsort[dsp - 1]?.getD 0#32).toNat < pos'.toNat)
    (hslice' : let lit := (vs.work_stk2[dsp - 1]?.getD 0#32).toNat; let nl := lit ^^^ 1
      let off := watchOff vs0.watch_vec nl; let sz := watchSize vs0.watch_vec nl
      pos'.toNat ≤ sz ∧
      WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
        nl (off + pos'.toNat) (sz - pos'.toNat) ∧
      ∃ scanned, sliceBinsFrom vs0.watch_stk off sz =
          scanned ++ sliceBinsFrom vs0.watch_stk (off + pos'.toNat) (sz - pos'.toNat) ∧
        ∀ ot ∈ scanned, activeLit h0 vs0 ot →
          1 ≤ (vs.tarjan_mark[ot]?.getD 0#32).toNat ∧
          (onScc h vs ot →
            (vs.tarjan_reach[lit]?.getD 0#32).toNat ≤ (vs.tarjan_reach[ot]?.getD 0#32).toNat)) :
    let vs' : ArrVals := { vs with wsort := vs.wsort.set (dsp - 1) pos' }
    TarjanDfsInv F_cur ar h0 h vs0 vs' root mroot reached dsp ∧
    TarjanDfsInv.measure h0 vs0 vs' reached dsp <
      TarjanDfsInv.measure h0 vs0 vs reached dsp := by
  intro vs'
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd.hdr_eq
  have hdp_l : vs.wsort.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .wsort (by decide)
  have hcv_le := hb0.cur_vars_le
  have hdsp_lt : dsp - 1 < vs.wsort.length := by
    have := hd.dsp_le; have := hd.top_le; have := hd.reached_le; omega
  refine ⟨{ hd with
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq hd.hdr_eq hd.len_ok rfl rfl rfl rfl rfl
        (by simp [vs']) rfl rfl rfl rfl
      dpos_slice := fun i hi => by
        dsimp only [vs']; by_cases hid : i = dsp - 1
        · subst hid; rw [List.getElem?_set_self hdsp_lt, Option.getD_some]
          obtain ⟨h1, h2, sc, h3, h4⟩ := hslice'
          exact ⟨h1, h2, sc, h3, fun ot ho ha =>
            ⟨(h4 ot ho ha).1, fun hs _ => (h4 ot ho ha).2 hs, fun hbad => by omega⟩⟩
        · rw [List.getElem?_set_ne (Ne.symm hid)]; exact hd.dpos_slice i hi }, ?_⟩
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun i hi => ⟨rfl, List.getElem?_set_ne (by omega)⟩
  have hsz_ge := hslice'.1; unfold TarjanDfsInv.measure
  rw [dvWorkSum_split (vs := vs') hdsp, dvWorkSum_split (vs := vs) hdsp, hcongr]
  dsimp only [vs']; rw [List.getElem?_set_self hdsp_lt, Option.getD_some]; omega

public theorem tarjan_back_edge {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {root mroot reached dsp : Nat}
    (hb0 : DenseHdrBounds h0)
    (hwat : WatchesInv F_cur h0.cur_vars.toNat h0.arena_len.toNat h0.wlen.toNat
      ar vs0.watch_vec vs0.watch_stk)
    (hd : TarjanDfsInv F_cur ar h0 h vs0 vs root mroot reached dsp)
    (hdsp : 0 < dsp) {ot pos1 trc_ot : BitVec 32}
    (hpos1 : pos1.toNat = (vs.wsort[dsp - 1]?.getD 0#32).toNat + 1)
    (hedge : activeEdge h0 vs0 (vs.work_stk2[dsp - 1]?.getD 0#32).toNat ot.toNat)
    (h0_pos : 1 ≤ (vs.tarjan_mark[ot.toNat]?.getD 0#32).toNat)
    (htrc_ot : trc_ot = vs.tarjan_reach[ot.toNat]?.getD 0#32)
    (hlt_trc : trc_ot.toNat <
      (vs.tarjan_reach[(vs.work_stk2[dsp - 1]?.getD 0#32).toNat]?.getD 0#32).toNat)
    (hslice1 :
      let lit := (vs.work_stk2[dsp - 1]?.getD 0#32).toNat
      let nl := lit ^^^ 1; let off := watchOff vs0.watch_vec nl
      let sz := watchSize vs0.watch_vec nl
      pos1.toNat ≤ sz ∧
      WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
        nl (off + pos1.toNat) (sz - pos1.toNat) ∧
      ∃ scanned, sliceBinsFrom vs0.watch_stk off sz =
          scanned ++ sliceBinsFrom vs0.watch_stk (off + pos1.toNat) (sz - pos1.toNat) ∧
        ∀ x ∈ scanned, activeLit h0 vs0 x →
          x = ot.toNat ∨
          (1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
            (onScc h vs x →
              (vs.tarjan_reach[lit]?.getD 0#32).toNat ≤ (vs.tarjan_reach[x]?.getD 0#32).toNat))) :
    let lit := (vs.work_stk2[dsp - 1]?.getD 0#32).toNat
    let vs' : ArrVals :=
      { vs with
        wsort := vs.wsort.set (dsp - 1) pos1
        tarjan_reach := vs.tarjan_reach.set lit trc_ot }
    TarjanDfsInv F_cur ar h0 h vs0 vs' root mroot reached dsp ∧
    TarjanDfsInv.measure h0 vs0 vs' reached dsp <
      TarjanDfsInv.measure h0 vs0 vs reached dsp := by
  intro lit vs'
  have hmx := hb0.max_vars_lt; unfold dimacsBound at hmx
  have hcv_le := hb0.cur_vars_le
  have hmv_eq : h.max_vars = h0.max_vars := tarjanHdrEq_max_vars hd.hdr_eq
  have hlit_lt : lit < 2 * h0.cur_vars.toNat := hd.dv_lt (by omega)
  have hot_lt : ot.toNat < 2 * h0.cur_vars.toNat := hedge.2.1.1
  obtain ⟨jlit, hjlit, hjliteq⟩ := hd.dv_on_scc (dsp - 1) (by omega)
  have hlit_rng := hd.trc_range jlit hjlit
  dsimp only at hlit_rng; rw [hjliteq] at hlit_rng
  have hlit_tmk := hd.tmk_le lit hlit_lt; have hre := hd.reached_le
  have htrc_ot_ne_ff : vs.tarjan_reach[ot.toNat]?.getD 0#32 ≠ 0xFFFFFFFF#32 :=
    fun heq => by rw [← htrc_ot] at heq; rw [heq] at hlt_trc; revert hlt_trc; simp; omega
  obtain ⟨jot, hjot, hjoteq⟩ := (hd.scc_iff_trc ot.toNat hot_lt).mpr ⟨h0_pos, htrc_ot_ne_ff⟩
  have hot_rng := hd.trc_range jot hjot
  dsimp only at hot_rng; rw [hjoteq, ← htrc_ot] at hot_rng
  obtain ⟨w, hw_lt, hwon, hwtmk, hwbr⟩ := hd.trc_witness jot hjot
  rw [hjoteq] at hwtmk hwbr; rw [← htrc_ot] at hwtmk
  have hot_ne_lit : ot.toNat ≠ lit := fun heq => by
    dsimp only [lit] at heq; rw [heq] at htrc_ot; rw [← htrc_ot] at hlt_trc; omega
  have hw_scc : onScc h vs' w := by obtain ⟨jw, hjw, hjwe⟩ := hwon; exact ⟨jw, hjw, hjwe⟩
  have htrc_l : vs.tarjan_reach.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .tarjan_reach (by decide)
  have hdp_l : vs.wsort.length = 2 * h0.max_vars.toNat := by
    rw [← hmv_eq]; exact hd.len_ok .wsort (by decide)
  have hdsp_lt : dsp - 1 < vs.wsort.length := by have := hd.dsp_le; have := hd.top_le; omega
  refine ⟨{ hd with
      len_ok := tarjan_arrLensOk_upd hd.hdr_eq hd.hdr_eq hd.len_ok rfl rfl (by simp [vs'])
        rfl rfl (by simp [vs']) rfl rfl rfl rfl
      scc_iff_trc := fun l hl => by
        dsimp only [onScc, vs']
        by_cases hll : l = lit
        · subst hll; constructor
          · intro _; refine ⟨((hd.scc_iff_trc lit hl).mp ⟨jlit, hjlit, hjliteq⟩).1, fun heq => ?_⟩
            rw [List.getElem?_set_self (by omega), Option.getD_some] at heq
            exact htrc_ot_ne_ff (htrc_ot ▸ heq)
          · intro _; exact ⟨jlit, hjlit, hjliteq⟩
        · rw [List.getElem?_set_ne (Ne.symm hll)]; exact hd.scc_iff_trc l hl
      trc_range := fun i hi => by
        dsimp only [vs']; by_cases hxl : (vs.work_stk1[i]?.getD 0#32).toNat = lit
        · rw [hxl, List.getElem?_set_self (by omega), Option.getD_some]
          have hrm := hlit_rng.2; dsimp only [lit]; exact ⟨hot_rng.1, by omega⟩
        · rw [List.getElem?_set_ne (Ne.symm hxl)]; exact hd.trc_range i hi
      trc_witness := fun i hi => by
        dsimp only [vs']; by_cases hxl : (vs.work_stk1[i]?.getD 0#32).toNat = lit
        · rw [hxl, List.getElem?_set_self (by omega), Option.getD_some]
          exact ⟨w, hw_lt, hw_scc, hwtmk,
            binReach_trans (BinReach.step (activeEdge_binEdge hwat hedge) (BinReach.refl _)) hwbr⟩
        · rw [List.getElem?_set_ne (Ne.symm hxl)]; exact hd.trc_witness i hi
      dpos_slice := fun i hi => by
        by_cases hid : i = dsp - 1
        · subst hid
          obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hslice1
          have hdp_set : (vs'.wsort[dsp - 1]?.getD 0#32).toNat = pos1.toNat := by
            dsimp only [vs']; rw [List.getElem?_set_self (by omega), Option.getD_some]
          have hdv_set : (vs'.work_stk2[dsp - 1]?.getD 0#32).toNat = lit := rfl
          rw [hdv_set, hdp_set]
          refine ⟨hle, hslc, sc, hseq, fun x hx hax => ?_⟩
          rcases hsok x hx hax with rfl | ⟨htmk_x, htrc_x⟩
          · refine ⟨h0_pos, fun _ _ => ?_, fun hbad => by omega⟩
            dsimp only [vs']
            rw [List.getElem?_set_self (by omega), Option.getD_some,
              List.getElem?_set_ne hot_ne_lit.symm, ← htrc_ot]
            exact Nat.le_refl _
          · refine ⟨htmk_x, fun hx_scc _ => ?_, fun hbad => by omega⟩
            have hle_x := htrc_x hx_scc
            dsimp only [vs']
            rw [List.getElem?_set_self (by omega), Option.getD_some]
            by_cases hxl : x = lit
            · subst hxl; rw [List.getElem?_set_self (by omega), Option.getD_some]
              exact Nat.le_refl _
            · rw [List.getElem?_set_ne (Ne.symm hxl)]; omega
        · have hdv_ne_lit : (vs.work_stk2[i]?.getD 0#32).toNat ≠ lit := fun heq => by
            have := hd.dv_tmk_mono i (dsp - 1) (by omega) (by omega)
            dsimp only [lit] at heq; rw [← heq] at this; omega
          have hdp_eq : (vs'.wsort[i]?.getD 0#32).toNat = (vs.wsort[i]?.getD 0#32).toNat := by
            dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hid)]
          have hdv_eq : (vs'.work_stk2[i]?.getD 0#32).toNat = (vs.work_stk2[i]?.getD 0#32).toNat :=
            rfl
          rw [hdv_eq, hdp_eq]
          obtain ⟨hle, hslc, sc, hseq, hsok⟩ := hd.dpos_slice i hi
          refine ⟨hle, hslc, sc, hseq, fun x hx hax => ?_⟩
          obtain ⟨h1, h2, h3⟩ := hsok x hx hax
          refine ⟨h1, fun hsx hne => ?_, fun hi' => h3 hi'⟩
          have hx_ne_lit : x ≠ lit := by
            by_cases hi2 : i = dsp - 2
            · subst hi2
              exact fun he => hne (by omega) (by rw [he, show dsp - 2 + 1 = dsp - 1 by omega])
            · have hlt_i1 := hd.dv_tmk_mono (i + 1) (dsp - 1) (by omega) (by omega)
              rcases h3 (by omega) with rfl | hlt_x
              · intro he; dsimp only [lit] at he; rw [he] at hlt_i1; omega
              · intro he; dsimp only [lit] at he; rw [he] at hlt_x; omega
          dsimp only [vs']
          rw [List.getElem?_set_ne hdv_ne_lit.symm, List.getElem?_set_ne hx_ne_lit.symm]
          exact h2 hsx hne
      pop_trc_lt := fun u hu hnd => by
        have hnul : u ≠ lit := fun he => hnd ⟨dsp - 1, by omega, he.symm⟩
        dsimp only [vs']; rw [List.getElem?_set_ne (Ne.symm hnul)]; exact hd.pop_trc_lt u hu hnd
      pop_trc_fwd := fun u v hu hnd huv hv htlt => by
        have hnul : u ≠ lit := fun he => hnd ⟨dsp - 1, by omega, he.symm⟩
        have hnvl : v ≠ lit := fun he => by
          have huv' := huv; rw [he] at huv'; dsimp only [lit] at huv'
          have := hd.pop_dv_order u (dsp - 1) hu hnd (by omega) huv'
          dsimp only [vs'] at htlt; rw [he] at htlt; dsimp only [lit] at htlt; omega
        dsimp only [vs'] at htlt ⊢
        rw [List.getElem?_set_ne (Ne.symm hnul), List.getElem?_set_ne (Ne.symm hnvl)]
        exact hd.pop_trc_fwd u v hu hnd huv hv htlt }, ?_⟩
  have hcongr : dvWorkSum vs0 vs' (dsp - 1) = dvWorkSum vs0 vs (dsp - 1) :=
    dvWorkSum_congr (dsp - 1) fun i hi => ⟨rfl, List.getElem?_set_ne (by omega)⟩
  have hsz_ge := hslice1.1; unfold TarjanDfsInv.measure
  rw [dvWorkSum_split (vs := vs') hdsp, dvWorkSum_split (vs := vs) hdsp, hcongr]
  dsimp only [vs']; rw [List.getElem?_set_self hdsp_lt, Option.getD_some]; omega

public theorem dpos_step_nonbin {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {nl off sz pos pos2 : Nat}
    (hpos_lt : pos < sz) (hpos2 : pos2 = pos + 2)
    (hslc : WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
      nl (off + pos) (sz - pos))
    (hflag0 : (vs0.watch_stk[off + pos]?.getD 0#32 &&& 0x80000000#32) = 0#32)
    (hsc : ∃ sc, sliceBinsFrom vs0.watch_stk off sz =
        sc ++ sliceBinsFrom vs0.watch_stk (off + pos) (sz - pos) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
        (onScc h vs x →
          (vs.tarjan_reach[nl ^^^ 1]?.getD 0#32).toNat ≤ (vs.tarjan_reach[x]?.getD 0#32).toNat)) :
    pos2 ≤ sz ∧
    WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
      nl (off + pos2) (sz - pos2) ∧
    ∃ sc, sliceBinsFrom vs0.watch_stk off sz =
        sc ++ sliceBinsFrom vs0.watch_stk (off + pos2) (sz - pos2) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
        (onScc h vs x →
          (vs.tarjan_reach[nl ^^^ 1]?.getD 0#32).toNat ≤
            (vs.tarjan_reach[x]?.getD 0#32).toNat) := by
  obtain ⟨_, _, h2le, _, _, _, _, _, hrest, hbins_eq⟩ :=
    watchSlice_step_nonbin hslc (by omega) hflag0
  obtain ⟨sc, hseq, hsok⟩ := hsc; refine ⟨by omega, ?_, sc, ?_, hsok⟩
  · rw [show off + pos2 = off + pos + 2 by omega, show sz - pos2 = sz - pos - 2 by omega]
    exact hrest
  · rw [hseq, hbins_eq, show off + pos2 = off + pos + 2 by omega,
      show sz - pos2 = sz - pos - 2 by omega]

public theorem dpos_step_bin {F_cur : List (List Nat)} {ar : List (BitVec 32)}
    {h0 h : FullHdr} {vs0 vs : ArrVals} {nl off sz pos pos1 : Nat}
    (hpos_lt : pos < sz) (hpos1 : pos1 = pos + 1)
    (hslc : WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
      nl (off + pos) (sz - pos))
    (hflag1 : (vs0.watch_stk[off + pos]?.getD 0#32 &&& 0x80000000#32) ≠ 0#32)
    (hsc : ∃ sc, sliceBinsFrom vs0.watch_stk off sz =
        sc ++ sliceBinsFrom vs0.watch_stk (off + pos) (sz - pos) ∧
      ∀ x ∈ sc, activeLit h0 vs0 x →
        1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
        (onScc h vs x →
          (vs.tarjan_reach[nl ^^^ 1]?.getD 0#32).toNat ≤ (vs.tarjan_reach[x]?.getD 0#32).toNat)) :
    ∃ w0, vs0.watch_stk[off + pos]? = some w0 ∧
      (w0 &&& 0x7FFFFFFF#32).toNat < 2 * h0.cur_vars.toNat ∧
      (w0 &&& 0x7FFFFFFF#32).toNat ∈ sliceBinsFrom vs0.watch_stk off sz ∧
      pos1 ≤ sz ∧
      WatchSliceOk F_cur h0.cur_vars.toNat h0.arena_len.toNat ar vs0.watch_stk
        nl (off + pos1) (sz - pos1) ∧
      ∃ sc, sliceBinsFrom vs0.watch_stk off sz =
          sc ++ sliceBinsFrom vs0.watch_stk (off + pos1) (sz - pos1) ∧
        ∀ x ∈ sc, activeLit h0 vs0 x →
          x = (w0 &&& 0x7FFFFFFF#32).toNat ∨
          (1 ≤ (vs.tarjan_mark[x]?.getD 0#32).toNat ∧
            (onScc h vs x →
              (vs.tarjan_reach[nl ^^^ 1]?.getD 0#32).toNat ≤
                (vs.tarjan_reach[x]?.getD 0#32).toNat)) := by
  obtain ⟨w0, hw0_eq, _, _, hot_lt, _, hrest, hbins_eq⟩ :=
    watchSlice_step_bin hslc (by omega) hflag1
  obtain ⟨sc, hseq, hsok⟩ := hsc
  refine ⟨w0, hw0_eq, hot_lt,
    by rw [hseq, hbins_eq, List.mem_append, List.mem_cons]; exact Or.inr (Or.inl rfl),
    by omega, ?_, sc ++ [(w0 &&& 0x7FFFFFFF#32).toNat], ?_, fun x hx hax => ?_⟩
  · rw [show off + pos1 = off + pos + 1 by omega, show sz - pos1 = sz - pos - 1 by omega]
    exact hrest
  · rw [hseq, hbins_eq, List.append_assoc, List.singleton_append,
      show off + pos1 = off + pos + 1 by omega, show sz - pos1 = sz - pos - 1 by omega]
  · rcases List.mem_append.mp hx with h1 | h2
    · exact Or.inr (hsok x h1 hax)
    · simp only [List.mem_singleton] at h2; exact Or.inl h2

end LeanQbe.T.Examples.Kissat.Proofs.Substitute
