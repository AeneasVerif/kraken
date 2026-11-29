/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Src.Header
public import LeanQbe.T.Examples.Kissat.Proof.Spec.Arena1
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Logic.FrameCalc.Std.Bytes
public import Kraken.Mem
public import Kraken.Separation
import LeanQbe.T.Frontend.C0.RecordBytesElab
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.MemLemmas

/-!
# `framecalc` Record Views & Bridges for `ExportCnf*`

Provides `c0_header_record_bytes! [FullHdr] "kissat_internal.h"` (`KissatDimacs` + `FullHdr`)
and `c0_record_bytes! [KissatExportOut]`, plus equality bridges connecting existing Kissat
`dimacsState`/`array64`/`cell64` spatial predicates to canonical `Eq (s.At p)`.
-/

set_option autoImplicit false
set_option framecalc.check false

namespace LeanQbe.T.Examples.Kissat.ExportCnfRec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proof.Spec
open scoped LeanQbe.T.FC

public section

c0_header_record_bytes! [FullHdr] "kissat_internal.h"

c0_record_bytes! [KissatExportOut] "
typedef struct {
  u64 out_ptr;
  u64 out_cap;
  u64 out_len;
} KissatExportOut;
"

/-- Construct the `FullHdr` record value matching `(c, s)` in `FullMem c s`. -/
@[expose] def fullHdrOf (c : FullCfg) (s : FullState) : FullHdr where
  d := ⟨BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, s.core.d_cur, s.core.d_val⟩
  arena_cap := BitVec.ofNat 64 c.arena_cap
  wcap := BitVec.ofNat 64 c.wcap
  arena_len := BitVec.ofNat 64 s.core.arena_len
  wlen := BitVec.ofNat 64 s.core.wlen
  values := c.pVals
  mark := c.pMark
  level := c.pLevel
  reason := c.pReason
  trail := c.pTrail
  watch_vec := c.pWvec
  arena := c.pArena
  watch_stk := c.pWstk
  delayed := c.pDelayed
  tmp_lits := c.pTmp
  trail_end := BitVec.ofNat 64 s.core.trail_end
  propagated := BitVec.ofNat 64 s.core.propagated
  cur_level := BitVec.ofNat 64 s.core.cur_level
  fuel := s.core.fuel
  confl_ref := s.core.confl_ref
  tmp_cnt := BitVec.ofNat 64 s.core.tmp_cnt
  tmp_len := BitVec.ofNat 64 s.core.tmp_len
  heap := c.pHeap
  pos := c.pPos
  score := c.pScore
  phases := c.pPhases
  min_stk := c.pMinStk
  min_clr := c.pMinClr
  heap_len := BitVec.ofNat 64 s.scratch.heap_len
  scinc := s.scratch.scinc
  min_depth := BitVec.ofNat 64 c.minDepth
  min_clr_len := BitVec.ofNat 64 s.core.min_clr_len
  min_clr_full := s.core.min_clr_full
  rel_period := s.scratch.rel_period
  rel_limit := s.scratch.rel_limit
  rel_wait := s.scratch.rel_wait
  rel_u := s.scratch.rel_u
  rel_v := s.scratch.rel_v
  rel_trigger := s.scratch.rel_trigger
  conflicts := s.scratch.conflicts
  learned_lits := s.scratch.learned_lits
  min_removed := s.scratch.min_removed
  trail_pos := c.pTrailPos
  q_prev := c.pQPrev
  q_next := c.pQNext
  q_stamp := c.pQStamp
  phases_target := c.pPhasesTarget
  phases_best := c.pPhasesBest
  wsort := c.pWsort
  shrink_stk := c.pShrinkStk
  red_refs := c.pRedRefs
  glue_used := c.pGlueUsed
  red_cap := BitVec.ofNat 64 c.red_cap
  delayed_cap := BitVec.ofNat 64 c.delayed_cap
  delayed_len := BitVec.ofNat 64 s.scratch.delayed_len
  wusable := s.core.wusable
  arena_garbage := s.core.arena_garbage
  first_reducible := s.core.first_reducible
  num_irred := s.core.num_irred
  num_redundant := s.core.num_redundant
  num_binary := s.core.num_binary
  unflushed := s.core.unflushed
  probing := s.core.probing
  confl_type := s.core.confl_type
  confl_lit0 := s.core.confl_lit0
  confl_lit1 := s.core.confl_lit1
  stable := s.scratch.stable
  switched := s.scratch.switched
  mode_count := s.scratch.mode_count
  mode_confl_lim := s.scratch.mode_confl_lim
  mode_tick_lim := s.scratch.mode_tick_lim
  mode_saved_ticks := s.scratch.mode_saved_ticks
  search_ticks := s.scratch.search_ticks
  q_first := s.scratch.q_first
  q_last := s.scratch.q_last
  q_search_idx := s.scratch.q_search_idx
  q_search_stamp := s.scratch.q_search_stamp
  q_cur_stamp := s.scratch.q_cur_stamp
  target_assigned := s.scratch.target_assigned
  best_assigned := s.scratch.best_assigned
  rephase_limit := s.scratch.rephase_limit
  rephased := s.scratch.rephased
  reduce_limit := s.scratch.reduce_limit
  reductions := s.scratch.reductions
  tier1 := s.scratch.tier1
  tier2 := s.scratch.tier2
  restarts := s.scratch.restarts
  restart_limit := s.scratch.restart_limit
  ema_fast_biased := s.scratch.ema_fast_biased
  ema_fast_exp := s.scratch.ema_fast_exp
  ema_slow_biased := s.scratch.ema_slow_biased
  ema_slow_exp := s.scratch.ema_slow_exp
  oom := s.core.oom
  max_vars := BitVec.ofNat 64 c.max_vars
  cur_vars := BitVec.ofNat 64 s.core.cur_vars
  bva_cap := BitVec.ofNat 64 c.bva_cap
  unassigned := s.core.unassigned
  flags := c.pFlags
  lit_mark := c.pLitMark
  repr := c.pRepr
  sim_sig := c.pSimSig
  frame_trail := c.pFrameTrail
  frame_dec := c.pFrameDec
  work_stk1 := c.pWorkStk1
  work_stk2 := c.pWorkStk2
  tarjan_mark := c.pTarjanMark
  tarjan_reach := c.pTarjanReach
  walk_vals := c.pWalkVals
  walk_best := c.pWalkBest
  extend_stk := c.pExtendStk
  extend_cap := BitVec.ofNat 64 c.extend_cap
  extend_len := BitVec.ofNat 64 s.scratch.extend_len
  scratch_buf := c.pScratchBuf
  scratch_cap := BitVec.ofNat 64 c.scratch_cap
  last_learned := c.pLastLearned
  rng_state := s.scratch.rng_state
  chrono_levels := s.scratch.chrono_levels
  otfs_cnt := s.scratch.otfs_cnt
  eager_sub_cnt := s.scratch.eager_sub_cnt
  probe_limit := s.scratch.probe_limit
  probings := s.scratch.probings
  elim_limit := s.scratch.elim_limit
  eliminations := s.scratch.eliminations
  elim_bound := s.scratch.elim_bound
  dense_mode := s.core.dense_mode
  inconsistent := s.core.inconsistent
  iterating := s.scratch.iterating
  hbr_cnt := s.scratch.hbr_cnt
  trans_cnt := s.scratch.trans_cnt
  viv_cnt := s.scratch.viv_cnt
  subst_cnt := s.scratch.subst_cnt
  cong_cnt := s.scratch.cong_cnt
  sweep_cnt := s.scratch.sweep_cnt
  bve_cnt := s.scratch.bve_cnt
  bce_cnt := s.scratch.bce_cnt
  bva_cnt := s.scratch.bva_cnt
  walk_cnt_stat := s.scratch.walk_cnt_stat
  fwd_sub_cnt := s.scratch.fwd_sub_cnt
  fwd_str_cnt := s.scratch.fwd_str_cnt
  ant_sz := s.scratch.ant_sz
  res_sz := s.scratch.res_sz

private theorem array64_eq_At_bytes64 (a : BitVec 64) (xs : List (BitVec 64))
    (hfit : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytes64 xs).At a) := by
  have hbo : bytesOf (t := i64) xs = bytes64 xs := rfl
  funext m
  apply propext
  constructor
  · intro hm
    rw [array64_eq_array] at hm
    have heq := (array_eq_bytesOf (t := i64) a xs hfit hm).symm
    rwa [hbo] at heq
  · intro hm
    subst hm
    exact array64_bytes a xs hfit

private theorem fullHdrOf_toBytes (c : FullCfg) (s : FullState) :
    (fullHdrOf c s).toBytes =
      bytes64 ([BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, s.core.d_cur, s.core.d_val] ++
        hdrTailWords c s) := by
  delta FullHdr.toBytes KissatDimacs.toBytes fullHdrOf hdrTailWords
    HdrWordField.tailChunk0 HdrWordField.tailChunk1
    HdrWordField.tailChunk2 HdrWordField.tailChunk3
  simp only [bytes64, List.cons_append, List.nil_append,
    List.flatMap_cons, List.flatMap_nil, List.append_assoc, List.append_nil]

theorem fullHdr_mem_eq_At (c : FullCfg) (s : FullState) :
    (dimacsState c.hdr (BitVec.ofNat 64 c.mv) (BitVec.ofNat 64 c.nc) s.core.d_cur s.core.d_val ⋆
      array64 (c.hdr + 32) (hdrTailWords c s)) =
    Eq ((fullHdrOf c s).At c.hdr) := by
  unfold dimacsState
  have h32 : c.hdr + 32 = c.hdr + BitVec.ofNat 64
      (8 * [BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, s.core.d_cur, s.core.d_val].length) := rfl
  rw [h32, ← array64_append]
  have hfit : 8 * ([BitVec.ofNat 64 c.mv, BitVec.ofNat 64 c.nc, s.core.d_cur, s.core.d_val] ++
      hdrTailWords c s).length ≤ 2 ^ 64 := by
    simp [hdrTailWords, HdrWordField.tailChunk0, HdrWordField.tailChunk1,
      HdrWordField.tailChunk2, HdrWordField.tailChunk3]
  rw [array64_eq_At_bytes64 _ _ hfit, ← fullHdrOf_toBytes c s]

theorem fullMem_eq_At_hdr (c : FullCfg) (s : FullState) :
    ∃ R0 : Mem 64 → Prop,
      FullMem c s = (Eq ((fullHdrOf c s).At c.hdr) ⋆ R0) := by
  refine ⟨FullCoreArrays c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad, ?_⟩
  unfold FullMem
  rw [← sep_assoc, fullHdr_mem_eq_At]
  simp only [sep_assoc]

theorem fullMem_split_arena (c : FullCfg) (s : FullState) :
    ∃ R0 : Mem 64 → Prop, FullMem c s =
      (Eq ((fullHdrOf c s).At c.hdr) ⋆ array (t := i32) c.pArena s.core.arena ⋆ R0) := by
  refine ⟨FullCoreByteArrs c s.core ⋆ FullCoreU32A c s.core ⋆ FullCoreU32B c s.core ⋆
      array (t := i32) c.pWstk s.core.wstk ⋆ FullScratchArrays c s.scratch ⋆ c.pad, ?_⟩
  unfold FullMem FullCoreArrays FullCoreDynArrs
  rw [← sep_assoc, fullHdr_mem_eq_At]
  funext m; apply propext; constructor <;> intro hm <;> framecalc using hm

theorem fullMem_split_trail (c : FullCfg) (s : FullState) :
    ∃ R0 : Mem 64 → Prop, FullMem c s =
      (Eq ((fullHdrOf c s).At c.hdr) ⋆ array (t := i32) c.pTrail s.core.trl ⋆ R0) := by
  refine ⟨FullCoreByteArrs c s.core ⋆ array (t := i32) c.pFlags s.core.flags ⋆
      array (t := i32) c.pLevel s.core.lvl ⋆ array (t := i32) c.pReason s.core.rsns ⋆
      array (t := i32) c.pTrailPos s.core.trail_pos ⋆ array (t := i32) c.pTmp s.core.tmp ⋆
      array (t := i32) c.pMinClr s.core.min_clr ⋆ FullCoreU32B c s.core ⋆
      FullCoreDynArrs c s.core ⋆ FullScratchArrays c s.scratch ⋆ c.pad, ?_⟩
  unfold FullMem FullCoreArrays FullCoreU32A
  rw [← sep_assoc, fullHdr_mem_eq_At]
  funext m; apply propext; constructor <;> intro hm <;> framecalc using hm

theorem fullMem_split_watch (c : FullCfg) (s : FullState) :
    ∃ R0 : Mem 64 → Prop,
      FullMem c s = (Eq ((fullHdrOf c s).At c.hdr) ⋆ array (t := i32) c.pWvec s.core.wvec ⋆
        array (t := i32) c.pWstk s.core.wstk ⋆ R0) := by
  refine ⟨FullCoreByteArrs c s.core ⋆ FullCoreU32A c s.core ⋆
      array (t := i32) c.pFrameTrail s.core.frame_trail ⋆
      array (t := i32) c.pFrameDec s.core.frame_dec ⋆ array (t := i32) c.pRepr s.core.repr ⋆
      array (t := i32) c.pMinStk s.core.min_stk ⋆ array (t := i32) c.pArena s.core.arena ⋆
      FullScratchArrays c s.scratch ⋆ c.pad, ?_⟩
  unfold FullMem FullCoreArrays FullCoreU32B FullCoreDynArrs
  rw [← sep_assoc, fullHdr_mem_eq_At]
  funext m; apply propext; constructor <;> intro hm <;> framecalc using hm

theorem kissatExportOut_cells_eq_At (outDesc outPtr outCap outLen : BitVec 64) :
    (cell64 outDesc outPtr ⋆ cell64 (outDesc + 8#64) outCap ⋆
      cell64 (outDesc + 16#64) outLen) =
    Eq (({ out_ptr := outPtr, out_cap := outCap, out_len := outLen :
        KissatExportOut }).At outDesc) := by
  have hb : ({ out_ptr := outPtr, out_cap := outCap, out_len := outLen :
      KissatExportOut }).toBytes =
      bytes64 [outPtr, outCap, outLen] := by
    delta KissatExportOut.toBytes
    simp [bytes64]
  have h3 : (cell64 outDesc outPtr ⋆ cell64 (outDesc + 8#64) outCap ⋆
      cell64 (outDesc + 16#64) outLen) = array64 outDesc [outPtr, outCap, outLen] := by
    rw [array64_cons, array64_cons, array64_cons, array64_nil]
    have h8 : (outDesc + 8#64 : BitVec 64) = outDesc + 8 := rfl
    have h16 : (outDesc + 16#64 : BitVec 64) = outDesc + 8 + 8 := by bv_omega
    rw [h8, h16]
    funext m; apply propext
    constructor <;> intro hm <;> framecalc using hm
  rw [h3, array64_eq_At_bytes64 outDesc [outPtr, outCap, outLen] (by simp), ← hb]

end

end LeanQbe.T.Examples.Kissat.ExportCnfRec
