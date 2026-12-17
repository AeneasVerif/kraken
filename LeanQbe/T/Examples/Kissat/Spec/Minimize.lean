/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Internal.Sat.CNF.Entails
public import LeanQbe.T.Examples.Kissat.Spec.Backtrack.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Logic.CanonicalEnv

/-!
# Canonical Upward-Only Specification Module for `Minimize` (`Spec.Minimize`)

Coalesced specification module defining `Minimize` contracts and `specs` matching `Src.Minimize.fns`
1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Minimize

open Std.ExtHashMap
open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec

/-! ## 1. Pure Helpers for `kissat_minimize_mark` & Header Updates -/

/-- Active (non-deleted `≠ 0xFFFFFFFF`) literal indices in `tmp[0 ..< len)`. -/
@[expose] def activeTmpLits (tmp : List (BitVec 32)) (len : Nat) : List Nat :=
  ((tmp.take len).filter (· ≠ 0xFFFFFFFF#32)).map BitVec.toNat

/-- Pure `FullHdr` update performed by `kissat_minimize_mark(h, v, tag)`. -/
@[expose] noncomputable def minMarkHdr (h : FullHdr) (mrk : List (BitVec 8))
    (v : Nat) (tag : BitVec 8) : FullHdr :=
  let cur := mrk[v]?.getD 0#8
  if h.cur_vars.toNat ≤ v ∨ (cur &&& tag) ≠ 0#8 then h
  else if cur = 0#8 then
    if h.min_clr_len.toNat < h.cur_vars.toNat then
      h.set_min_clr_len (h.min_clr_len + 1#64)
    else
      h.set_min_clr_full 1#64
  else h

/-- Pure `mark` array update performed by `kissat_minimize_mark(h, v, tag)`. -/
@[expose] def minMarkMrk (h : FullHdr) (mrk : List (BitVec 8))
    (v : Nat) (tag : BitVec 8) : List (BitVec 8) :=
  let cur := mrk[v]?.getD 0#8
  if h.cur_vars.toNat ≤ v ∨ (cur &&& tag) ≠ 0#8 then mrk
  else mrk.set v (cur ||| tag)

/-- Pure `min_clr` array update performed by `kissat_minimize_mark(h, v, tag)`. -/
@[expose] def minMarkMclr (h : FullHdr) (mrk : List (BitVec 8))
    (mclr : List (BitVec 32)) (v : Nat) (tag : BitVec 8) : List (BitVec 32) :=
  let cur := mrk[v]?.getD 0#8
  if h.cur_vars.toNat ≤ v ∨ (cur &&& tag) ≠ 0#8 then mclr
  else if cur = 0#8 ∧ h.min_clr_len.toNat < h.cur_vars.toNat then
    mclr.set h.min_clr_len.toNat (BitVec.ofNat 32 v)
  else mclr

/-- Pure `FullHdr` projection after `kissat_minimize_literal`, `kissat_shrink_lower_literal`,
or `kissat_shrink_block`. -/
@[expose] noncomputable def minDfsHdrUpd (h : FullHdr) (mcl mcf ticks : BitVec 64) : FullHdr :=
  ((h.set_min_clr_len mcl).set_min_clr_full mcf).set_search_ticks ticks

/-- Pure `FullHdr` projection after `kissat_shrink_and_minimize_impl`. -/
@[expose] noncomputable def minShrinkHdrUpd (h : FullHdr)
    (tlen mcl mcf conf llits mrem ticks resSz : BitVec 64) : FullHdr :=
  ((((((((h.set_tmp_len tlen).set_min_clr_len mcl).set_min_clr_full mcf).set_conflicts
    conf).set_learned_lits llits).set_min_removed mrem).set_search_ticks ticks).set_res_sz resSz)

/-! ## 2. Pure Arena Projections (`PH_SHRK`-Aware) -/

/-- Arena clause header word at `cref`. -/
@[expose] def arenaHdr (ar : List (BitVec 32)) (cref : Nat) : BitVec 32 :=
  ar[cref]?.getD 0#32

/-- Arena clause literal count at `cref`. -/
@[expose] def arenaClauseSize (ar : List (BitVec 32)) (cref : Nat) : Nat :=
  (ar[cref + 2]?.getD 0#32).toNat

/-- Arena clause garbage bit (`0x00080000`) at `cref`. -/
@[expose] def arenaClauseGarb (ar : List (BitVec 32)) (cref : Nat) : Bool :=
  (arenaHdr ar cref &&& 0x00080000#32) != 0#32

/-- Arena clause literal slice at `cref`. -/
@[expose] def arenaClauseLits (ar : List (BitVec 32)) (cref : Nat) : List Nat :=
  ((ar.drop (cref + 3)).take (arenaClauseSize ar cref)).map BitVec.toNat

/-- Skip shrunk padding words up to and including `0xFFFFFFFF#32`. -/
@[expose] def arenaSkipShrk (ar : List (BitVec 32)) (alen p : Nat) : Nat → Nat
  | 0 => min p alen
  | fuel + 1 =>
    if p < alen then
      if ar[p]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 then arenaSkipShrk ar alen (p + 1) fuel
      else p + 1
    else alen

/-- Word offset of the block immediately following `cref`. -/
@[expose] def arenaNextOff (ar : List (BitVec 32)) (alen cref : Nat) : Nat :=
  if cref + 3 > alen then alen
  else
    let hdr := ar[cref]?.getD 0#32
    let sz := (ar[cref + 2]?.getD 0#32).toNat
    let p := cref + 3 + sz
    if p > alen then alen
    else if (hdr &&& 0x00800000#32) ≠ 0#32 then arenaSkipShrk ar alen p (alen - p)
    else p

/-- Scan valid arena clause references starting from `pos`. -/
@[expose] def arenaScanRefs (ar : List (BitVec 32)) (alen pos : Nat) : Nat → List Nat
  | 0 => []
  | fuel + 1 =>
    if pos + 3 ≤ alen then pos :: arenaScanRefs ar alen (arenaNextOff ar alen pos) fuel
    else []

/-- All clause references in `ar[0 ..< alen)`. -/
@[expose] def arenaClauseRefs (ar : List (BitVec 32)) (alen : Nat) : List Nat :=
  arenaScanRefs ar alen 0 alen

/-! ## 3. Pure Invariants (`MinArenaInv`, `MinTrailInv`, `MinMarkInv`) -/

/-- Pure arena well-formedness & clause entailment needed by minimization/shrinking. -/
structure MinArenaInv (F_cur : List (List Nat)) (cv alen : Nat)
    (ar : List (BitVec 32)) : Prop where
  refs_wf : ∀ r ∈ arenaClauseRefs ar alen,
    r + 3 ≤ alen ∧ 2 < arenaClauseSize ar r ∧
    r + 3 + arenaClauseSize ar r ≤ alen ∧
    arenaNextOff ar alen r ≤ alen
  lits_lt : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseGarb ar r = false →
    ∀ l ∈ arenaClauseLits ar r, l < 2 * cv
  entails : ∀ r ∈ arenaClauseRefs ar alen, arenaClauseGarb ar r = false →
    (cnfOfClauses F_cur).EntailsClause (cnfClause (arenaClauseLits ar r))

/-- Pure trail/reason/level invariant needed by minimization & block shrinking. -/
structure MinTrailInv (F_cur : List (List Nat)) (h : FullHdr) (vals : List (BitVec 8))
    (lvl rsns trl ar : List (BitVec 32)) : Prop where
  arena : MinArenaInv F_cur h.cur_vars.toNat h.arena_len.toNat ar
  cur_level_le : h.cur_level.toNat ≤ h.trail_end.toNat
  trail_lits_lt : ∀ i < h.trail_end.toNat, (trl[i]?.getD 0#32).toNat < 2 * h.cur_vars.toNat
  trail_vars_nodup : ∀ i j, i < h.trail_end.toNat → j < h.trail_end.toNat →
    (trl[i]?.getD 0#32).toNat / 2 = (trl[j]?.getD 0#32).toNat / 2 → i = j
  vals_neg_iff : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 0xFF#8 ↔ vals[l ^^^ 1]?.getD 0#8 = 1#8
  trail_vals_true : ∀ i < h.trail_end.toNat,
    vals[(trl[i]?.getD 0#32).toNat]?.getD 0#8 = 1#8
  vals_pos_on_trail : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 1#8 →
    0 < (lvl[l / 2]?.getD 0#32).toNat →
    ∃ i < h.trail_end.toNat, (trl[i]?.getD 0#32).toNat = l
  vals_lvl_le : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 1#8 →
    (lvl[l / 2]?.getD 0#32).toNat ≤ h.cur_level.toNat
  vals_level0_sound : ∀ l < 2 * h.cur_vars.toNat,
    vals[l]?.getD 0#8 = 1#8 →
    (lvl[l / 2]?.getD 0#32).toNat = 0 →
    (cnfOfClauses F_cur).EntailsClause (cnfClause [l])
  reason_inv_below : ∀ idx < h.trail_end.toNat,
    let p := (trl[idx]?.getD 0#32).toNat
    let rsn := rsns[p / 2]?.getD 0xFFFFFFFF#32
    (lvl[p / 2]?.getD 0#32).toNat < h.cur_level.toNat → rsn ≠ 0xFFFFFFFF#32 →
    if (rsn &&& 0x80000000#32) ≠ 0#32 then
      let ot := (rsn &&& 0x7FFFFFFF#32).toNat
      ot < 2 * h.cur_vars.toNat ∧ (cnfOfClauses F_cur).EntailsClause (cnfClause [p, ot]) ∧
      (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < idx, (trl[m]?.getD 0#32).toNat = ot ^^^ 1 ∧
          (lvl[ot / 2]?.getD 0#32).toNat ≤ (lvl[p / 2]?.getD 0#32).toNat)
    else
      rsn.toNat ∈ arenaClauseRefs ar h.arena_len.toNat ∧
      arenaClauseGarb ar rsn.toNat = false ∧
      ∀ q ∈ arenaClauseLits ar rsn.toNat,
        q = p ∨
        ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
        ∃ m < idx, (trl[m]?.getD 0#32).toNat = q ^^^ 1 ∧
          (lvl[q / 2]?.getD 0#32).toNat ≤ (lvl[p / 2]?.getD 0#32).toNat

/-- Pure structural minimization mark invariant (`mrk` domain, `min_clr` coverage, and
soundness of removable trail literals). -/
structure MinMarkInv (cv clvl trl_end alen mcl : Nat) (mcf : BitVec 64)
    (vals mrk : List (BitVec 8)) (mclr trl lvl rsns ar : List (BitVec 32))
    (keep : List Nat) : Prop where
  mrk_dom : ∀ v < cv, (mrk[v]?.getD 0#8 &&& 0xF1#8) = 0#8
  clr_cov : mcf = 0#64 → ∀ v < cv, (mrk[v]?.getD 0#8 &&& 6#8) ≠ 0#8 →
    ∃ j < mcl, (mclr[j]?.getD 0#32).toNat = v
  rem_sound : ∀ idx < trl_end,
    let p := (trl[idx]?.getD 0#32).toNat
    (mrk[p / 2]?.getD 0#8 &&& 2#8) ≠ 0#8 →
    (p ^^^ 1) ∈ keep ∨
      (lvl[p / 2]?.getD 0#32).toNat < clvl ∧
      let rsn := rsns[p / 2]?.getD 0xFFFFFFFF#32
      rsn ≠ 0xFFFFFFFF#32 ∧
      if (rsn &&& 0x80000000#32) ≠ 0#32 then
        let ot := (rsn &&& 0x7FFFFFFF#32).toNat
        ot < 2 * cv ∧
        (((lvl[ot / 2]?.getD 0#32).toNat = 0 ∧ vals[ot]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx, (trl[j]?.getD 0#32).toNat = ot ^^^ 1 ∧
            ((lvl[ot / 2]?.getD 0#32).toNat = 0 ∨ (mrk[ot / 2]?.getD 0#8 &&& 2#8) ≠ 0#8))
      else
        rsn.toNat ∈ arenaClauseRefs ar alen ∧ arenaClauseGarb ar rsn.toNat = false ∧
        ∀ q ∈ arenaClauseLits ar rsn.toNat,
          q = p ∨
          ((lvl[q / 2]?.getD 0#32).toNat = 0 ∧ vals[q]?.getD 0#8 = 0xFF#8) ∨
          ∃ j < idx, (trl[j]?.getD 0#32).toNat = q ^^^ 1 ∧
            ((lvl[q / 2]?.getD 0#32).toNat = 0 ∨ (mrk[q / 2]?.getD 0#8 &&& 2#8) ≠ 0#8)

/-! ## 4. Factored Pre / Post Packages -/

/-- Pure precondition package for `kissat_sort_deduced_clause`. -/
structure SortDeducedPre (h : FullHdr) (tmp lvl wsort : List (BitVec 32)) : Prop where
  mv_lt : h.max_vars.toNat < 2 ^ 32
  tlen_le : h.tmp_len.toNat ≤ h.max_vars.toNat
  tmp_len : h.max_vars.toNat ≤ tmp.length
  lvl_len : h.max_vars.toNat ≤ lvl.length
  wsort_len : 2 * h.max_vars.toNat ≤ wsort.length
  lits_lt : ∀ k, 1 ≤ k → k < h.tmp_len.toNat → (tmp[k]?.getD 0#32).toNat < 2 * h.max_vars.toNat

/-- Pure postcondition package for `kissat_sort_deduced_clause`. -/
structure SortDeducedPost (h : FullHdr)
    (tmp lvl wsort tmp' wsort' : List (BitVec 32)) : Prop where
  tmp_len : tmp'.length = tmp.length
  wsort_len : wsort'.length = wsort.length
  perm : (tmp'.take h.tmp_len.toNat).Perm (tmp.take h.tmp_len.toNat)
  head_pres : 0 < h.tmp_len.toNat → tmp'[0]? = tmp[0]?
  tail_pres : ∀ q, h.tmp_len.toNat ≤ q → tmp'[q]? = tmp[q]?
  fwd_mem : ∀ j, 1 ≤ j → j < h.tmp_len.toNat →
    ∃ i, 1 ≤ i ∧ i < h.tmp_len.toNat ∧ tmp'[j]? = tmp[i]?
  bwd_mem : ∀ i, 1 ≤ i → i < h.tmp_len.toNat →
    ∃ j, 1 ≤ j ∧ j < h.tmp_len.toNat ∧ tmp[i]? = tmp'[j]?
  levels_sorted : ∀ i j, 1 ≤ i → i ≤ j → j < h.tmp_len.toNat →
    (lvl[(tmp'[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≤
    (lvl[(tmp'[j]?.getD 0#32).toNat / 2]?.getD 0#32).toNat

/-- Shared header & array length bounds for minimization / shrinking functions. -/
structure MinBaseBounds (h : FullHdr) (mrk : List (BitVec 8))
    (mclr lvl rsns ws2 wsort ar trl : List (BitVec 32)) (vals : List (BitVec 8)) : Prop where
  mv_lt : h.max_vars.toNat < 2 ^ 31
  cv_le : h.cur_vars.toNat ≤ h.max_vars.toNat
  alen_lt : h.arena_len.toNat < 2 ^ 32
  trl_end_le : h.trail_end.toNat ≤ h.cur_vars.toNat
  mcl_le : h.min_clr_len.toNat ≤ h.max_vars.toNat
  mrk_len : h.max_vars.toNat ≤ mrk.length
  mclr_len : h.max_vars.toNat ≤ mclr.length
  lvl_len : h.max_vars.toNat ≤ lvl.length
  rsns_len : h.max_vars.toNat ≤ rsns.length
  ws2_len : h.max_vars.toNat ≤ ws2.length
  wsort_len : 2 * h.max_vars.toNat ≤ wsort.length
  ar_len : h.arena_len.toNat ≤ ar.length
  trl_len : h.trail_end.toNat ≤ trl.length
  vals_len : 2 * h.cur_vars.toNat ≤ vals.length

/-- Shared precondition for `kissat_minimize_literal` and `kissat_shrink_lower_literal`. -/
structure MinLitDfsPre (F_cur : List (List Nat)) (h : FullHdr) (lit : BitVec 32)
    (vals mrk : List (BitVec 8)) (mclr lvl rsns ws2 wsort ar trl : List (BitVec 32))
    (keepSet : List Nat) : Prop where
  bounds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals
  trail_inv : MinTrailInv F_cur h vals lvl rsns trl ar
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    h.min_clr_len.toNat h.min_clr_full vals mrk mclr trl lvl rsns ar keepSet
  lit_lt : lit.toNat < 2 * h.cur_vars.toNat
  lit_false : vals[lit.toNat]?.getD 0#8 = 0xFF#8
  lvl_lt : (lvl[lit.toNat / 2]?.getD 0#32).toNat < h.cur_level.toNat
  no_bit8 : ∀ v < h.cur_vars.toNat,
    (lvl[v]?.getD 0#32).toNat ≤ (lvl[lit.toNat / 2]?.getD 0#32).toNat →
    (mrk[v]?.getD 0#8 &&& 8#8) = 0#8

/-- Shared mark-preservation postcondition for `kissat_minimize_literal` and
`kissat_shrink_lower_literal`. -/
structure MinMarkPost (h : FullHdr) (vals mrk mrk' : List (BitVec 8))
    (mclr mclr' wsort wsort' trl lvl rsns ar : List (BitVec 32))
    (mcl' mcf' : BitVec 64) (keepSet : List Nat) : Prop where
  mrk_len : mrk'.length = mrk.length
  mclr_len : mclr'.length = mclr.length
  wsort_len : wsort'.length = wsort.length
  mcl_le : mcl'.toNat ≤ h.max_vars.toNat
  mrk_hi_pres : ∀ v, h.cur_vars.toNat ≤ v → mrk'[v]? = mrk[v]?
  bit2_mono : ∀ v < h.cur_vars.toNat,
    (mrk[v]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[v]?.getD 0#8 &&& 2#8) ≠ 0#8
  bit8_pres : ∀ v < h.cur_vars.toNat,
    (mrk'[v]?.getD 0#8 &&& 8#8) = (mrk[v]?.getD 0#8 &&& 8#8)
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar keepSet

/-- Precondition package for `kissat_shrink_block`. -/
structure ShrinkBlkPre (F_cur : List (List Nat)) (h : FullHdr) (keepLen : Nat)
    (beg end_b max_tr : BitVec 64) (blvl : BitVec 32)
    (vals mrk : List (BitVec 8)) (tmp mclr lvl rsns sstk ws2 wsort ar trl tpos : List (BitVec 32)) :
    Prop where
  bounds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals
  sstk_len : h.max_vars.toNat ≤ sstk.length
  tmp_len : h.max_vars.toNat ≤ tmp.length
  tpos_len : h.max_vars.toNat ≤ tpos.length
  trail_inv : MinTrailInv F_cur h vals lvl rsns trl ar
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    h.min_clr_len.toNat h.min_clr_full vals mrk mclr trl lvl rsns ar (activeTmpLits tmp keepLen)
  no_bit8 : ∀ v < h.cur_vars.toNat, (mrk[v]?.getD 0#8 &&& 8#8) = 0#8
  beg_pos : 1 ≤ beg.toNat
  beg_lt_end : beg.toNat < end_b.toNat
  end_le_keep : end_b.toNat ≤ keepLen
  keep_le_vars : keepLen ≤ h.cur_vars.toNat
  blvl_bounds : 0 < blvl.toNat ∧ blvl.toNat < h.cur_level.toNat
  blk_ok : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
    let l := (tmp[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
    (lvl[l / 2]?.getD 0#32).toNat = blvl.toNat ∧
    (tpos[l / 2]?.getD 0#32).toNat ≤ max_tr.toNat
  keep_ok : ∀ k < keepLen, tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    let l := (tmp[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
    (mrk[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8

/-- Postcondition package for `kissat_shrink_block`. -/
structure ShrinkBlkPost (F_cur : List (List Nat)) (h : FullHdr) (keepLen : Nat)
    (beg end_b : BitVec 64) (blvl : BitVec 32) (ok : Bool)
    (vals mrk mrk' : List (BitVec 8))
    (tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl : List (BitVec 32))
    (mcl' mcf' : BitVec 64) : Prop where
  tmp_len : tmp'.length = tmp.length
  mrk_len : mrk'.length = mrk.length
  mclr_len : mclr'.length = mclr.length
  sstk_len : sstk'.length = sstk.length
  wsort_len : wsort'.length = wsort.length
  mcl_le : mcl'.toNat ≤ h.max_vars.toNat
  min_inv : MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
    mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar (activeTmpLits tmp' keepLen)
  mrk_hi_pres : ∀ v, h.cur_vars.toNat ≤ v → mrk'[v]? = mrk[v]?
  no_bit8 : ∀ v < h.cur_vars.toNat, (mrk'[v]?.getD 0#8 &&& 8#8) = 0#8
  bit2_mono : ∀ v < h.cur_vars.toNat,
    (mrk[v]?.getD 0#8 &&& 2#8) ≠ 0#8 → (mrk'[v]?.getD 0#8 &&& 2#8) ≠ 0#8
  false_tmp_eq : ok = false → tmp' = tmp
  outside_tmp_eq : ∀ k < keepLen, (k < beg.toNat ∨ end_b.toNat ≤ k) → tmp'[k]? = tmp[k]?
  tail_tmp_eq : ∀ k, keepLen ≤ k → tmp'[k]? = tmp[k]?
  blk_lvl_ok : ∀ k, beg.toNat ≤ k → k < end_b.toNat →
    tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    (lvl[(tmp'[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = blvl.toNat
  nodup_pres : ((activeTmpLits tmp keepLen).map (· / 2)).Nodup →
    (∀ k < keepLen, (k < beg.toNat ∨ end_b.toNat ≤ k) →
      tmp[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
      (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat ≠ blvl.toNat) →
    ((activeTmpLits tmp' keepLen).map (· / 2)).Nodup
  entails_pres : (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits tmp keepLen)) →
    (cnfOfClauses F_cur).EntailsClause (cnfClause (activeTmpLits tmp' keepLen))
  keep_ok : ∀ k < keepLen, tmp'[k]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 →
    let l := (tmp'[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧
    (mrk'[l / 2]?.getD 0#8 &&& 2#8) ≠ 0#8

/-- Precondition package for `kissat_shrink_and_minimize_impl`. -/
structure MinShrinkPre (F_cur : List (List Nat)) (h : FullHdr)
    (vals mrk : List (BitVec 8))
    (tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1 : List (BitVec 32)) : Prop where
  bounds : MinBaseBounds h mrk mclr lvl rsns ws2 wsort ar trl vals
  sstk_len : h.max_vars.toNat ≤ sstk.length
  tmp_len : h.max_vars.toNat ≤ tmp.length
  tpos_len : h.max_vars.toNat ≤ tpos.length
  ws1_len : h.max_vars.toNat ≤ ws1.length
  trail_inv : MinTrailInv F_cur h vals lvl rsns trl ar
  trail_pos_inv : ∀ i < h.trail_end.toNat,
    (tpos[(trl[i]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = i
  mrk_zero : ∀ v < h.max_vars.toNat, mrk[v]?.getD 0#8 = 0#8
  tmp_len_pos : 1 ≤ h.tmp_len.toNat
  tmp_len_le : h.tmp_len.toNat ≤ h.cur_vars.toNat
  vars_nodup : ((tmp.take h.tmp_len.toNat).map fun x => x.toNat / 2).Nodup
  entails : (cnfOfClauses F_cur).EntailsClause
    (cnfClause ((tmp.take h.tmp_len.toNat).map BitVec.toNat))
  lits_falsified : ∀ k < h.tmp_len.toNat,
    let l := (tmp[k]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8
  tail_levels : ∀ k, 1 ≤ k → k < h.tmp_len.toNat →
    let lv := (lvl[(tmp[k]?.getD 0#32).toNat / 2]?.getD 0#32).toNat
    0 < lv ∧ lv < h.cur_level.toNat
  uip_level : (lvl[(tmp[0]?.getD 0#32).toNat / 2]?.getD 0#32).toNat = h.cur_level.toNat

/-- Postcondition package for `kissat_shrink_and_minimize_impl`. -/
structure MinShrinkPost (F_cur : List (List Nat)) (h : FullHdr)
    (vals mrk mrk' : List (BitVec 8))
    (tmp tmp' mclr mclr' lvl sstk sstk' ws2 ws2' wsort wsort' ws1 ws1' : List (BitVec 32))
    (tl' mcl' : BitVec 64) : Prop where
  tmp_len : tmp'.length = tmp.length
  mrk_len : mrk'.length = mrk.length
  mclr_len : mclr'.length = mclr.length
  sstk_len : sstk'.length = sstk.length
  ws2_len : ws2'.length = ws2.length
  wsort_len : wsort'.length = wsort.length
  ws1_len : ws1'.length = ws1.length
  mcl_le : mcl'.toNat ≤ h.max_vars.toNat
  mrk_zero : ∀ v < h.max_vars.toNat, mrk'[v]?.getD 0#8 = 0#8
  tl_pos : 1 ≤ tl'.toNat
  tl_le : tl'.toNat ≤ h.tmp_len.toNat
  head_eq : tmp'[0]? = tmp[0]?
  vars_nodup : ((tmp'.take tl'.toNat).map fun x => x.toNat / 2).Nodup
  tail_ok : ∀ j, 1 ≤ j → j < tl'.toNat →
    let l := (tmp'[j]?.getD 0#32).toNat
    let lv := (lvl[l / 2]?.getD 0#32).toNat
    l < 2 * h.cur_vars.toNat ∧ vals[l]?.getD 0#8 = 0xFF#8 ∧ 0 < lv ∧ lv < h.cur_level.toNat
  entails : (cnfOfClauses F_cur).EntailsClause
    (cnfClause ((tmp'.take tl'.toNat).map BitVec.toNat))

/-- Small-footprint specification of `kissat_minimize_mark(h, v, tag)`: marks variable `v` with
`tag` in `mark` and records newly marked variables in `min_clr` (or sets `min_clr_full := 1`). -/
@[expose] def kissatMinimizeMarkSpec : Spec [i64, i32, i8] [] :=
  fun (hp, v, tag, ()) m Q _ =>
    ∃ (h : FullHdr) (mrk : List (BitVec 8)) (mclr : List (BitVec 32)) (R : Mem 64 → Prop),
      h.cur_vars.toNat < 2 ^ 32 ∧ h.cur_vars.toNat ≤ mrk.length ∧
      h.cur_vars.toNat ≤ mclr.length ∧
      (Eq (h.At hp) ⋆ array (t := i8) h.mark mrk ⋆ array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ m',
        (Eq ((minMarkHdr h mrk v.toNat tag).At hp) ⋆
         array (t := i8) h.mark (minMarkMrk h mrk v.toNat tag) ⋆
         array (t := i32) h.min_clr (minMarkMclr h mrk mclr v.toNat tag) ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_sort_deduced_clause(h)`: level-only sort of
`tmp[1 ..< tmp_len)` keeping `tmp[0]` fixed (`FullHdr` unchanged; `wsort` untouched when
`tmp_len ≤ 32`). -/
@[expose] def kissatSortDeducedClauseSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (tmp lvl wsort : List (BitVec 32)) (R : Mem 64 → Prop),
      SortDeducedPre h tmp lvl wsort ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort ⋆ R) m ∧
      ∀ tmp' wsort' m',
        SortDeducedPost h tmp lvl wsort tmp' wsort' →
        (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.wsort wsort' ⋆ R) m' →
        Q () m'

/-- Small-footprint specification of `kissat_minimize_literal(h, root_lit, minimizing,
lit_in_clause)`:
iterative DFS minimization check for `root_lit`. -/
@[expose] def kissatMinimizeLiteralSpec : Spec [i64, i32, .bool, .bool] [.bool] :=
  fun (hp, root_lit, _, _, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vals mrk : List (BitVec 8))
      (mclr lvl rsns ws2 wsort ar trl : List (BitVec 32)) (keepSet : List Nat)
      (R : Mem 64 → Prop),
      MinLitDfsPre F_cur h root_lit vals mrk mclr lvl rsns ws2 wsort ar trl keepSet ∧
      0 < (lvl[root_lit.toNat / 2]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
        let h' := minDfsHdrUpd h mcl' mcf' ticks'
        MinMarkPost h vals mrk mrk' mclr mclr' wsort wsort' trl lvl rsns ar mcl' mcf' keepSet →
        (ok = true →
          (∀ keep', (∀ l ∈ keepSet, l = root_lit.toNat ∨ l ∈ keep') →
            MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
              mcl'.toNat mcf' vals mrk' mclr' trl lvl rsns ar keep') ∧
          MinMarkInv h.cur_vars.toNat h.cur_level.toNat h.trail_end.toNat h.arena_len.toNat
            (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_len.toNat
            (minMarkHdr h' mrk' (root_lit.toNat / 2) 2#8).min_clr_full
            vals (minMarkMrk h' mrk' (root_lit.toNat / 2) 2#8)
            (minMarkMclr h' mrk' mclr' (root_lit.toNat / 2) 2#8) trl lvl rsns ar keepSet) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.min_clr mclr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint specification of `kissat_shrink_lower_literal(h, ot, ov)`: lower-level
antecedent check during block shrinking. -/
@[expose] def kissatShrinkLowerLiteralSpec : Spec [i64, i32, i32] [.bool] :=
  fun (hp, ot, ov, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vals mrk : List (BitVec 8))
      (mclr lvl rsns ws2 wsort ar trl : List (BitVec 32)) (keepSet : List Nat)
      (R : Mem 64 → Prop),
      ov.toNat = ot.toNat / 2 ∧
      MinLitDfsPre F_cur h ot vals mrk mclr lvl rsns ws2 wsort ar trl keepSet ∧
      0 < (lvl[ot.toNat / 2]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8)) (mclr' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
        let h' := minDfsHdrUpd h mcl' mcf' ticks'
        MinMarkPost h vals mrk mrk' mclr mclr' wsort wsort' trl lvl rsns ar mcl' mcf' keepSet →
        (ok = true → (mrk'[ov.toNat]?.getD 0#8 &&& 2#8) ≠ 0#8) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.reason rsns ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.work_stk2 ws2 ⋆
         array (t := i32) h.min_clr mclr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint specification of `kissat_shrink_block(h, beg, end_b, blvl, max_tr)`:
block-level UIP shrinking of `tmp[beg ..< end_b)` at decision level `blvl`. -/
@[expose] def kissatShrinkBlockSpec : Spec [i64, i64, i64, i32, i64] [.bool] :=
  fun (hp, beg, end_b, blvl, max_tr, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (keepLen : Nat)
      (vals mrk : List (BitVec 8))
      (tmp mclr lvl rsns sstk ws2 wsort ar trl tpos : List (BitVec 32))
      (R : Mem 64 → Prop),
      ShrinkBlkPre F_cur h keepLen beg end_b max_tr blvl
        vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk ⋆
       array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.arena ar ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆ R) m ∧
      ∀ (ok : Bool) (mrk' : List (BitVec 8))
        (tmp' mclr' sstk' wsort' : List (BitVec 32))
        (mcl' mcf' ticks' : BitVec 64) (m' : Mem 64),
        let h' := minDfsHdrUpd h mcl' mcf' ticks'
        ShrinkBlkPost F_cur h keepLen beg end_b blvl ok
          vals mrk mrk' tmp tmp' mclr mclr' lvl rsns sstk sstk' wsort wsort' ar trl mcl' mcf' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.shrink_stk sstk' ⋆
         array (t := i32) h.work_stk2 ws2 ⋆ array (t := i32) h.arena ar ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.min_clr mclr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Small-footprint specification of `kissat_shrink_and_minimize_impl(h)`: top-level clause
minimization and block shrinking of `tmp[0 ..< tmp_len)`. -/
@[expose] def kissatShrinkAndMinimizeImplSpec : Spec [i64] [i64] :=
  fun (hp, ()) m Q _ =>
    ∃ (F_cur : List (List Nat)) (h : FullHdr) (vals mrk : List (BitVec 8))
      (tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1 : List (BitVec 32))
      (R : Mem 64 → Prop),
      MinShrinkPre F_cur h vals mrk tmp mclr lvl rsns sstk ws2 wsort ar trl tpos ws1 ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.tmp_lits tmp ⋆ array (t := i8) h.mark mrk ⋆
       array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
       array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
       array (t := i32) h.shrink_stk sstk ⋆ array (t := i32) h.work_stk2 ws2 ⋆
       array (t := i32) h.wsort wsort ⋆ array (t := i32) h.min_clr mclr ⋆
       array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1 ⋆ R) m ∧
      ∀ (preGlue : BitVec 64) (mrk' : List (BitVec 8))
        (tmp' mclr' sstk' ws2' wsort' ws1' : List (BitVec 32))
        (tl' mcl' mcf' conf' llits' mrem' ticks' resSz' : BitVec 64) (m' : Mem 64),
        let h' := minShrinkHdrUpd h tl' mcl' mcf' conf' llits' mrem' ticks' resSz'
        MinShrinkPost F_cur h vals mrk mrk' tmp tmp' mclr mclr' lvl sstk sstk' ws2 ws2'
          wsort wsort' ws1 ws1' tl' mcl' →
        (Eq (h'.At hp) ⋆ array (t := i32) h.tmp_lits tmp' ⋆ array (t := i8) h.mark mrk' ⋆
         array (t := i32) h.level lvl ⋆ array (t := i32) h.reason rsns ⋆
         array (t := i32) h.trail trl ⋆ array (t := i32) h.trail_pos tpos ⋆
         array (t := i32) h.shrink_stk sstk' ⋆ array (t := i32) h.work_stk2 ws2' ⋆
         array (t := i32) h.wsort wsort' ⋆ array (t := i32) h.min_clr mclr' ⋆
         array (t := i32) h.arena ar ⋆ array (t := i32) h.work_stk1 ws1' ⋆ R) m' →
        Q (preGlue, ()) m'

/-- Canonical `6`-row `SpecEntry` table matching `Src.Minimize.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_minimize_mark", [i64, i32, i8], [], kissatMinimizeMarkSpec, true⟩
  , ⟨"kissat_sort_deduced_clause", [i64], [], kissatSortDeducedClauseSpec, true⟩
  , ⟨"kissat_minimize_literal", [i64, i32, .bool, .bool], [.bool],
      kissatMinimizeLiteralSpec, true⟩
  , ⟨"kissat_shrink_lower_literal", [i64, i32, i32], [.bool],
      kissatShrinkLowerLiteralSpec, true⟩
  , ⟨"kissat_shrink_block", [i64, i64, i64, i32, i64], [.bool],
      kissatShrinkBlockSpec, true⟩
  , ⟨"kissat_shrink_and_minimize_impl", [i64], [i64],
      kissatShrinkAndMinimizeImplSpec, true⟩
  ]

end LeanQbe.T.Examples.Kissat.Spec.Minimize
