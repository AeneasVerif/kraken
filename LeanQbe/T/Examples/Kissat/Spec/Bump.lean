/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Tiers.Base
public import LeanQbe.T.Examples.Kissat.Spec.Internal.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Mem
public import Kraken.Separation

/-!
# Canonical Upward-Only Specification Module for `Bump` (`Spec.Bump`)

Coalesced specification module defining `Bump` contracts and `specs` matching
`Src.Bump.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Bump

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.Tiers
open LeanQbe.T.Examples.Kissat.Spec.Internal

/-! ## 1. Score & Heap-Bump Preconditions -/

/-- Minimal bounds for `kissat_rescale_scores_impl`, `kissat_rescale_scores`, and
`kissat_bump_score_increment`: `cur_vars ≤ score.length < 2^61` so `8 * i` byte offsets never
overflow `u64`. -/
structure ScoreOk (h : FullHdr) (sc : List (BitVec 64)) : Prop where
  cur_vars_le : h.cur_vars.toNat ≤ sc.length
  sc_lt : sc.length < 2 ^ 61

/-- Minimal bounds for `kissat_bump_variable`: `HeapOk` plus `sc.length < 2^61`. -/
structure BumpVarOk (h : FullHdr) (hp ps : List (BitVec 32)) (sc : List (BitVec 64)) : Prop where
  cur_vars_lt : h.cur_vars.toNat < 2 ^ 32
  hp_len : h.cur_vars.toNat ≤ hp.length
  ps_len : h.cur_vars.toNat ≤ ps.length
  sc_len : h.cur_vars.toNat ≤ sc.length
  sc_lt : sc.length < 2 ^ 61

/-! ## 2. VMTF Queue Bounds & Header Setter -/

/-- Minimal bounds for `kissat_reassign_queue_stamps(h)`. -/
structure QueueReassignOk (h : FullHdr) (qn qs : List (BitVec 32)) : Prop where
  cur_vars_le_qn : h.cur_vars.toNat ≤ qn.length
  cur_vars_le_qs : h.cur_vars.toNat ≤ qs.length
  qn_lt : qn.length < 2 ^ 62
  qs_lt : qs.length < 2 ^ 62

/-- Minimal bounds for `kissat_move_to_front(h, v)`. -/
structure MoveToFrontOk (h : FullHdr) (qp qn qs : List (BitVec 32))
    (vals : List (BitVec 8)) : Prop where
  cur_vars_le_qp : h.cur_vars.toNat ≤ qp.length
  cur_vars_le_qn : h.cur_vars.toNat ≤ qn.length
  cur_vars_le_qs : h.cur_vars.toNat ≤ qs.length
  cur_vars2_le_vals : 2 * h.cur_vars.toNat ≤ vals.length
  qp_lt : qp.length < 2 ^ 62
  qn_lt : qn.length < 2 ^ 62
  qs_lt : qs.length < 2 ^ 62
  vals_lt : vals.length < 2 ^ 63

/-- Exact `FullHdr` update produced by `kissat_move_to_front(h, v)`: updates only the `5` VMTF
queue scalar fields (`q_first`, `q_last`, `q_cur_stamp`, `q_search_idx`, `q_search_stamp`). -/
@[expose] noncomputable def queueHdrSet (h : FullHdr)
    (qf ql qcs qsi qss : BitVec 64) : FullHdr :=
  ((((h.set_q_first qf).set_q_last ql).set_q_cur_stamp qcs).set_q_search_idx qsi).set_q_search_stamp
    qss

/-! ## 3. Queue Sift & Sort Pre/Post Packages -/

/-- Precondition package for `kissat_bump_queue_sift(qs, ana, cv, start, n)`. -/
structure BumpQueueSiftPre (qs ana : List (BitVec 32)) (cv start n : BitVec 64) : Prop where
  cv_le : cv.toNat ≤ qs.length
  start_le : start.toNat ≤ n.toNat
  n_le : n.toNat ≤ ana.length
  n_lt : n.toNat < 2 ^ 62
  cov : ∀ k < n.toNat, (ana[k]?.getD 0#32).toNat < cv.toNat

/-- Postcondition package for `kissat_bump_queue_sift(qs, ana, cv, start, n)`. -/
structure BumpQueueSiftPost (ana ana' : List (BitVec 32)) (cv n : BitVec 64) : Prop where
  len : ana'.length = ana.length
  perm : (ana'.take n.toNat).Perm (ana.take n.toNat)
  tail : ∀ k, n.toNat ≤ k → ana'[k]? = ana[k]?
  cov : ∀ k < n.toNat, (ana'[k]?.getD 0#32).toNat < cv.toNat

/-- Precondition package for `kissat_sort_bump_queue(h, n)`. -/
structure SortBumpQueuePre (h : FullHdr) (qs ana rp ws sb : List (BitVec 32))
    (n : BitVec 64) : Prop where
  n_le_cv : n.toNat ≤ h.cur_vars.toNat
  cv_le_qs : h.cur_vars.toNat ≤ qs.length
  n_le_ana : n.toNat ≤ ana.length
  n2_le_rp : 2 * n.toNat ≤ rp.length
  rp_even : rp.length % 2 = 0
  n2_le_ws : 2 * n.toNat ≤ ws.length
  ws_even : ws.length % 2 = 0
  scap_le_sb : h.scratch_cap.toNat ≤ sb.length
  qs_lt : qs.length < 2 ^ 62
  ana_lt : ana.length < 2 ^ 62
  rp_lt : rp.length < 2 ^ 62
  ws_lt : ws.length < 2 ^ 62
  sb_lt : sb.length < 2 ^ 62
  n_lt32 : n.toNat < 2 ^ 32
  cov : ∀ k < n.toNat, (ana[k]?.getD 0#32).toNat < h.cur_vars.toNat

/-- Postcondition package for `kissat_sort_bump_queue(h, n)`. -/
structure SortBumpQueuePost (h : FullHdr) (ana rp ws sb ana' rp' ws' sb' : List (BitVec 32))
    (n : BitVec 64) : Prop where
  ana_len : ana'.length = ana.length
  rp_len : rp'.length = rp.length
  ws_len : ws'.length = ws.length
  sb_len : sb'.length = sb.length
  perm : (ana'.take n.toNat).Perm (ana.take n.toNat)
  tail : ∀ k, n.toNat ≤ k → ana'[k]? = ana[k]?
  cov : ∀ k < n.toNat, (ana'[k]?.getD 0#32).toNat < h.cur_vars.toNat

/-! ## 4. `kissat_bump_analyzed` `17`-Array Bundle, Header Frame & Pre/Post Packages -/

/-- Projection of the `28` core scalar words of `FullHdr` excluding `min_clr_len`. -/
structure BumpCoreHdrExceptMcl where
  d_cur : BitVec 64
  d_val : BitVec 64
  cur_vars : BitVec 64
  unassigned : BitVec 64
  arena_len : BitVec 64
  wlen : BitVec 64
  wusable : BitVec 64
  arena_garbage : BitVec 64
  first_reducible : BitVec 64
  num_irred : BitVec 64
  num_redundant : BitVec 64
  num_binary : BitVec 64
  unflushed : BitVec 64
  probing : BitVec 64
  trail_end : BitVec 64
  propagated : BitVec 64
  cur_level : BitVec 64
  fuel : BitVec 64
  confl_ref : BitVec 64
  confl_type : BitVec 64
  confl_lit0 : BitVec 64
  confl_lit1 : BitVec 64
  tmp_cnt : BitVec 64
  tmp_len : BitVec 64
  min_clr_full : BitVec 64
  oom : BitVec 64
  dense_mode : BitVec 64
  inconsistent : BitVec 64

/-- Reducible view of all `28` core scalar words of `FullHdr` except `min_clr_len`. -/
@[expose, reducible] def bumpCoreHdrExceptMcl (h : FullHdr) : BumpCoreHdrExceptMcl :=
  ⟨h.d.cur, h.d.val, h.cur_vars, h.unassigned, h.arena_len, h.wlen, h.wusable, h.arena_garbage,
   h.first_reducible, h.num_irred, h.num_redundant, h.num_binary, h.unflushed, h.probing,
   h.trail_end, h.propagated, h.cur_level, h.fuel, h.confl_ref, h.confl_type, h.confl_lit0,
   h.confl_lit1, h.tmp_cnt, h.tmp_len, h.min_clr_full, h.oom, h.dense_mode, h.inconsistent⟩

/-- Header frame preserved by `kissat_bump_analyzed`: `FullHdr.CfgEq`, all `28` core scalars
except `min_clr_len`, and `extend_len`. -/
structure BumpHdrFrame (h h' : FullHdr) : Prop where
  cfg : h.CfgEq h'
  core : bumpCoreHdrExceptMcl h' = bumpCoreHdrExceptMcl h
  extend_len : h'.extend_len = h.extend_len

/-- Exact `17` array contents owned by `kissat_bump_analyzed`. -/
structure BumpArrs where
  values : List (BitVec 8)
  mark : List (BitVec 8)
  flags : List (BitVec 32)
  level : List (BitVec 32)
  reason : List (BitVec 32)
  tmp_lits : List (BitVec 32)
  repr : List (BitVec 32)
  arena : List (BitVec 32)
  heap : List (BitVec 32)
  pos : List (BitVec 32)
  q_prev : List (BitVec 32)
  q_next : List (BitVec 32)
  q_stamp : List (BitVec 32)
  wsort : List (BitVec 32)
  work_stk1 : List (BitVec 32)
  score : List (BitVec 64)
  scratch_buf : List (BitVec 32)

/-- Spatial footprint of `kissat_bump_analyzed`: `FullHdr`, `2,304`-byte `M6HdrExt`, and the `17`
arrays in `BumpArrs`. -/
@[expose] def BumpMem (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (arrs : BumpArrs) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array64 (hp - 2304#64) ext ⋆
    array (t := i8) h.values arrs.values ⋆
    array (t := i8) h.mark arrs.mark ⋆
    array (t := i32) h.flags arrs.flags ⋆
    array (t := i32) h.level arrs.level ⋆
    array (t := i32) h.reason arrs.reason ⋆
    array (t := i32) h.tmp_lits arrs.tmp_lits ⋆
    array (t := i32) h.repr arrs.repr ⋆
    array (t := i32) h.arena arrs.arena ⋆
    array (t := i32) h.heap arrs.heap ⋆
    array (t := i32) h.pos arrs.pos ⋆
    array (t := i32) h.q_prev arrs.q_prev ⋆
    array (t := i32) h.q_next arrs.q_next ⋆
    array (t := i32) h.q_stamp arrs.q_stamp ⋆
    array (t := i32) h.wsort arrs.wsort ⋆
    array (t := i32) h.work_stk1 arrs.work_stk1 ⋆
    array64 h.score arrs.score ⋆
    array (t := i32) h.scratch_buf arrs.scratch_buf

/-- Capacity and array-length bounds for the `17` arrays owned by `kissat_bump_analyzed`. -/
structure BumpLengthsOk (h : FullHdr) (arrs : BumpArrs) : Prop where
  max_vars_lt : h.max_vars.toNat < 2 * dimacsBound
  arena_cap_lt : h.arena_cap.toNat < 2 * dimacsBound
  scratch_cap_lt : h.scratch_cap.toNat < dimacsBound
  cur_vars_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  arena_len_le : h.arena_len.toNat ≤ h.arena_cap.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  min_clr_len_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  values_len : arrs.values.length = 2 * h.max_vars.toNat
  mark_len : arrs.mark.length = h.max_vars.toNat
  flags_len : arrs.flags.length = h.max_vars.toNat
  level_len : arrs.level.length = h.max_vars.toNat
  reason_len : arrs.reason.length = h.max_vars.toNat
  tmp_lits_len : arrs.tmp_lits.length = h.max_vars.toNat
  repr_len : arrs.repr.length = 2 * h.max_vars.toNat
  arena_len_arr : arrs.arena.length = h.arena_cap.toNat
  heap_len_arr : arrs.heap.length = h.max_vars.toNat
  pos_len : arrs.pos.length = h.max_vars.toNat
  q_prev_len : arrs.q_prev.length = h.max_vars.toNat
  q_next_len : arrs.q_next.length = h.max_vars.toNat
  q_stamp_len : arrs.q_stamp.length = h.max_vars.toNat
  wsort_len : arrs.wsort.length = 2 * h.max_vars.toNat
  work_stk1_len : arrs.work_stk1.length = 2 * h.max_vars.toNat
  score_len : arrs.score.length = h.max_vars.toNat
  scratch_buf_len : arrs.scratch_buf.length = h.scratch_cap.toNat

/-- Variable-mark coverage invariant: `ws1[0 ..< h.min_clr_len)` is a `Nodup` list of
`< h.cur_vars` marked variables covering every nonzero `mrk[v]` for `v < h.max_vars`. -/
@[expose] def BumpMarksCov (h : FullHdr) (mrk : List (BitVec 8))
    (ws1 : List (BitVec 32)) : Prop :=
  h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
  ((ws1.take h.min_clr_len.toNat).map BitVec.toNat).Nodup ∧
  (∀ k < h.min_clr_len.toNat,
    (ws1[k]?.getD 0#32).toNat < h.cur_vars.toNat ∧
    mrk[(ws1[k]?.getD 0#32).toNat]?.getD 0#8 ≠ 0#8) ∧
  (∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 ≠ 0#8 →
    ∃ i < h.min_clr_len.toNat, (ws1[i]?.getD 0#32).toNat = v)

/-- Mode-dependent precondition on `(h, arrs)` for `kissat_bump_analyzed`. -/
@[expose] def BumpAnalyzedModePre (allow_reasons : Bool) (h : FullHdr)
    (arrs : BumpArrs) : Prop :=
  if allow_reasons then BumpMarksCov h arrs.mark arrs.work_stk1
  else h.min_clr_len.toNat ≤ h.cur_vars.toNat ∧
    ∀ k < h.min_clr_len.toNat, (arrs.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat

/-- Full precondition package for `kissat_bump_analyzed`. -/
structure BumpAnalyzedPre (allow_reasons : Bool) (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (arrs : BumpArrs) : Prop where
  m6 : M6Geom hp ext
  lengths : BumpLengthsOk h arrs
  mode : BumpAnalyzedModePre allow_reasons h arrs

/-- Postcondition package for `kissat_bump_analyzed`, parameterized by the `M6HdrExt` `W2b`
preservation relation `W2b`. -/
structure BumpAnalyzedPostW (W2b : List (BitVec 64) → List (BitVec 64) → Prop)
    (allow_reasons : Bool) (hp : BitVec 64) (h h' : FullHdr)
    (ext ext' : List (BitVec 64)) (arrs arrs' : BumpArrs) : Prop where
  hdr : BumpHdrFrame h h'
  m6 : M6Geom hp ext'
  ext_w2a : M6ExtInitOk ext → M6ExtInitOk ext' ∧ W2b ext ext'
  lengths : BumpLengthsOk h' arrs'
  values_eq : arrs'.values = arrs.values
  flags_eq : arrs'.flags = arrs.flags
  level_eq : arrs'.level = arrs.level
  reason_eq : arrs'.reason = arrs.reason
  tmp_lits_eq : arrs'.tmp_lits = arrs.tmp_lits
  arena_eq : arrs'.arena = arrs.arena
  cov_pres : BumpMarksCov h arrs.mark arrs.work_stk1 →
    BumpMarksCov h' arrs'.mark arrs'.work_stk1
  no_reasons : allow_reasons = false →
    arrs'.mark = arrs.mark ∧ h'.min_clr_len = h.min_clr_len ∧ ext' = ext ∧
    ∀ k < h'.min_clr_len.toNat, (arrs'.work_stk1[k]?.getD 0#32).toNat < h.cur_vars.toNat

/-- Canonical postcondition package for `kissat_bump_analyzed`. -/
abbrev BumpAnalyzedPost (allow_reasons : Bool) (hp : BitVec 64) (h h' : FullHdr)
    (ext ext' : List (BitVec 64)) (arrs arrs' : BumpArrs) : Prop :=
  BumpAnalyzedPostW M6ExtW2bPres allow_reasons hp h h' ext ext' arrs arrs'

/-- Small-footprint specification of `kissat_rescale_scores_impl(h)`: owns only `FullHdr` and
`score` (`i64[]`), updating `h.scinc` and `score` while preserving `score.length` and all other
header fields. -/
@[expose] def rescaleScoresImplSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      ScoreOk h sc ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_rescale_scores(h)`: owns only `FullHdr` and `score`
(`i64[]`), updating `h.scinc` and `score` while preserving `score.length` and all other header
fields. -/
@[expose] def rescaleScoresSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      ScoreOk h sc ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_bump_variable(h, v)`: owns `FullHdr`, `heap`, `pos`,
and `score`, updating `h.scinc`, `heap`, `pos`, and `score` while preserving array lengths and all
other header fields. -/
@[expose] def bumpVariableSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (hpArr psArr : List (BitVec 32)) (sc : List (BitVec 64))
      (R : Mem 64 → Prop),
      BumpVarOk h hpArr psArr sc ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.heap hpArr ⋆
        array (t := i32) h.pos psArr ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (hp' ps' : List (BitVec 32)) (sc' : List (BitVec 64))
        (m' : Mem 64),
        hp'.length = hpArr.length → ps'.length = psArr.length → sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array (t := i32) h.heap hp' ⋆
          array (t := i32) h.pos ps' ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_bump_score_increment(h)`: owns only `FullHdr` and
`score` (`i64[]`), updating `h.scinc` and `score` while preserving `score.length` and all other
header fields. -/
@[expose] def bumpScoreIncrementSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (sc : List (BitVec 64)) (R : Mem 64 → Prop),
      ScoreOk h sc ∧
      (Eq (h.At hp) ⋆ array64 h.score sc ⋆ R) m ∧
      ∀ (scinc' : BitVec 64) (sc' : List (BitVec 64)) (m' : Mem 64),
        sc'.length = sc.length →
        (Eq ((h.set_scinc scinc').At hp) ⋆ array64 h.score sc' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_reassign_queue_stamps(h)`: owns `FullHdr`, read-only
`q_next`, and `q_stamp`, updating `h.q_cur_stamp`, `h.q_search_stamp`, and `q_stamp` while
preserving `q_stamp.length`. -/
@[expose] def reassignQueueStampsSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (qn qs : List (BitVec 32)) (R : Mem 64 → Prop),
      QueueReassignOk h qn qs ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs ⋆ R) m ∧
      ∀ (qcs' qss' : BitVec 64) (qs' : List (BitVec 32)) (m' : Mem 64),
        qs'.length = qs.length →
        (Eq (((h.set_q_cur_stamp qcs').set_q_search_stamp qss').At hp) ⋆
          array (t := i32) h.q_next qn ⋆ array (t := i32) h.q_stamp qs' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_move_to_front(h, v)`: owns `FullHdr`, `q_prev`,
`q_next`, `q_stamp`, and read-only `values`, updating the `5` VMTF queue scalars and `q_prev`/
`q_next`/`q_stamp` while preserving their lengths. -/
@[expose] def moveToFrontSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (qp qn qs : List (BitVec 32)) (vals : List (BitVec 8))
      (R : Mem 64 → Prop),
      MoveToFrontOk h qp qn qs vals ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_prev qp ⋆ array (t := i32) h.q_next qn ⋆
        array (t := i32) h.q_stamp qs ⋆ array (t := i8) h.values vals ⋆ R) m ∧
      ∀ (qp' qn' qs' : List (BitVec 32)) (qf' ql' qcs' qsi' qss' : BitVec 64) (m' : Mem 64),
        qp'.length = qp.length → qn'.length = qn.length → qs'.length = qs.length →
        (Eq ((queueHdrSet h qf' ql' qcs' qsi' qss').At hp) ⋆
          array (t := i32) h.q_prev qp' ⋆ array (t := i32) h.q_next qn' ⋆
          array (t := i32) h.q_stamp qs' ⋆ array (t := i8) h.values vals ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_bump_queue_sift(qs, ana, cv, start, n)`: raw 2-array
heap sift-down preserving permutation, suffix `[n ..)`, and `< cv` bounds on `ana[0 ..< n)`. -/
@[expose] def bumpQueueSiftSpec : Spec [i64, i64, i64, i64, i64] [] :=
  fun (qsPtr, anaPtr, cv, start, n, ()) m Q _ =>
    ∃ (qs ana : List (BitVec 32)) (R : Mem 64 → Prop),
      BumpQueueSiftPre qs ana cv start n ∧
      (array (t := i32) qsPtr qs ⋆ array (t := i32) anaPtr ana ⋆ R) m ∧
      ∀ (ana' : List (BitVec 32)) (m' : Mem 64),
        BumpQueueSiftPost ana ana' cv n →
        (array (t := i32) qsPtr qs ⋆ array (t := i32) anaPtr ana' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_sort_bump_queue(h, n)`: owns `FullHdr`, read-only
`q_stamp`, `work_stk1`, `repr`, `wsort`, and `scratch_buf`, permuting `work_stk1[0 ..< n)` while
preserving `FullHdr`, suffix `[n ..)`, array lengths, and `< h.cur_vars` element bounds. -/
@[expose] def sortBumpQueueSpec : Spec [i64, i64] [] :=
  fun (hp, n, ()) m Q _ =>
    ∃ (h : FullHdr) (qs ana rp ws sb : List (BitVec 32)) (R : Mem 64 → Prop),
      SortBumpQueuePre h qs ana rp ws sb n ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana ⋆
        array (t := i32) h.repr rp ⋆ array (t := i32) h.wsort ws ⋆
        array (t := i32) h.scratch_buf sb ⋆ R) m ∧
      ∀ (ana' rp' ws' sb' : List (BitVec 32)) (m' : Mem 64),
        SortBumpQueuePost h ana rp ws sb ana' rp' ws' sb' n →
        (Eq (h.At hp) ⋆ array (t := i32) h.q_stamp qs ⋆ array (t := i32) h.work_stk1 ana' ⋆
          array (t := i32) h.repr rp' ⋆ array (t := i32) h.wsort ws' ⋆
          array (t := i32) h.scratch_buf sb' ⋆ R) m' →
        Q () m'

/-- Small-footprint (`17` arrays + `M6HdrExt`) specification of
`kissat_bump_analyzed(h, allow_reasons)`: bumps analyzed variables (plus reason-side variables when
`allow_reasons = true` and delay/decision-rate gates allow), preserving `BumpHdrFrame`, M6 W2b
extension words, and `BumpMarksCov`. -/
@[expose] def bumpAnalyzedSpec : Spec [i64, .bool] [] :=
  fun (hp, allow_reasons, ()) m Q _ =>
    ∃ (h : FullHdr) (ext : List (BitVec 64)) (arrs : BumpArrs) (R : Mem 64 → Prop),
      BumpAnalyzedPre allow_reasons hp h ext arrs ∧
      (BumpMem hp h ext arrs ⋆ R) m ∧
      ∀ (h' : FullHdr) (ext' : List (BitVec 64)) (arrs' : BumpArrs) (m' : Mem 64),
        BumpAnalyzedPost allow_reasons hp h h' ext ext' arrs arrs' →
        (BumpMem hp h' ext' arrs' ⋆ R) m' →
        Q () m'

/-- Canonical `9`-row `SpecEntry` table aligned 1-to-1 with `Src.Bump.fns`. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_rescale_scores_impl", [i64], [], rescaleScoresImplSpec, true⟩
  , ⟨"kissat_rescale_scores", [i64], [], rescaleScoresSpec, true⟩
  , ⟨"kissat_bump_variable", [i64, i32], [], bumpVariableSpec, true⟩
  , ⟨"kissat_bump_score_increment", [i64], [], bumpScoreIncrementSpec, true⟩
  , ⟨"kissat_reassign_queue_stamps", [i64], [], reassignQueueStampsSpec, true⟩
  , ⟨"kissat_move_to_front", [i64, i32], [], moveToFrontSpec, true⟩
  , ⟨"kissat_bump_queue_sift", [i64, i64, i64, i64, i64], [], bumpQueueSiftSpec, true⟩
  , ⟨"kissat_sort_bump_queue", [i64, i64], [], sortBumpQueueSpec, true⟩
  , ⟨"kissat_bump_analyzed", [i64, .bool], [], bumpAnalyzedSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Bump
