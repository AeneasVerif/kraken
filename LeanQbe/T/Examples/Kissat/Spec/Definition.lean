/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Kissat.Spec.Definition.Base
public import LeanQbe.T.Examples.Kissat.Ref.Base
public import LeanQbe.T.Logic.CanonicalEnv
public import Std.Internal.Sat.CNF.Basic

/-!
# Canonical Upward-Only Specification Module for `Definition` (`Spec.Definition`)

Coalesced specification module defining all `17` `Definition` function contracts and `specs`
matching `Src.Definition.fns` 1-to-1 (`0` `Src.*` imports, `0` `Proof.*` imports, `0` theorems).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Kissat.Spec.Definition

open Std.Internal.Sat
open LeanQbe.T
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Gates

/-- Canonical witness-free contract for `kissat_def_certify_unit`. -/
@[expose] def defCertifyUnitSpec : Spec [i64, i32, i32, i32, i32, i32] [.bool] :=
  fun (hp, _v, unit, side_off, side_cnt, side_mask, ()) m Q _ =>
    ∃ (h : FullHdr) (F : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk F h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m7DefMinCap ≤ h.scratch_cap.toNat ∧
      unit.toNat < 2 * h.cur_vars.toNat ∧
      side_cnt.toNat ≤ m8NegOff ∧ side_off.toNat + side_cnt.toNat ≤ m8PosMask ∧
      (side_mask = 1024#32 ∨ side_mask = 1040#32 ∨
        side_mask = 4002#32 ∨ side_mask = 4066#32) ∧
      ((side_mask = 1024#32 ∨ side_mask = 1040#32) → side_cnt.toNat ≤ m7NegOff) ∧
      (∀ i < side_cnt.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat unit.toNat
          (vs.scratch_buf[side_off.toNat + i]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ R) m ∧
      ∀ (ok : Bool) (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefUnitExt F false (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < fidK6Base, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m' →
        Q (ok, ()) m'

/-- Exact pure specification for `kissat_def_kitten_max_vars`. -/
@[expose] def defKittenMaxVarsSpec : Spec [i64] [i64] :=
  fun (cap, ()) m Q _ =>
    Q (BitVec.ofNat 64 (fidK6MaxV cap.toNat), ()) m

/-- Minimal-footprint contract for `kissat_def_kitten_add_ticks`. -/
@[expose] def defKittenAddTicksSpec : Spec [i64, i64] [] :=
  fun (hp, _delta, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6MinLen ≤ scr.length ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (tk' : BitVec 32) (m' : Mem 64),
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf (scr.set fkhTicks tk') ⋆ R) m' →
        Q () m'

/-- Minimal-footprint contract for `kissat_def_kitten_watch`. -/
@[expose] def defKittenWatchSpec : Spec [i64, i32, i32, i32, i32] [] :=
  fun (hp, cid, l0, l1, sz, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4224 + 11 * mv ∨
            (4224 + 29 * mv ≤ idx ∧ idx < 4224 + 45 * mv) ∨
            4224 + 47 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6WatchPost scr cid l0 l1 sz scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Minimal-footprint contract for `kissat_def_kitten_assign`. -/
@[expose] def defKittenAssignSpec : Spec [i64, i32, i32] [] :=
  fun (hp, lit, rsn_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' →
        DefK6AssignFrame scr scr' →
        (scr[fkhNunits]?.getD 0#32).toNat ≤ (scr'[fkhNunits]?.getD 0#32).toNat →
        (DefK6AssignPre scr lit rsn_cid →
          DefK6Inv scr' ∧
          ∀ l < 2 * (scr[fkhNv]?.getD 0#32).toNat,
            scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?.getD 0#32 ≠ 0#32 →
            scr'[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]? =
              scr[4224 + 9 * (scr[fkhMaxV]?.getD 0#32).toNat + l]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Minimal-footprint contract for `kissat_def_kitten_mtf`. -/
@[expose] def defKittenMtfSpec : Spec [i64, i32] [] :=
  fun (hp, _v, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4200 ∨ idx = 4202 ∨ (4204 ≤ idx ∧ idx < 4224 + 2 * mv) ∨
            4224 + 5 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Minimal-footprint contract for `kissat_def_kitten_backtrack`. -/
@[expose] def defKittenBacktrackSpec : Spec [i64, i32] [] :=
  fun (hp, target_lvl, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4195 ∨ (4199 ≤ idx ∧ idx < 4202) ∨ (4203 ≤ idx ∧ idx < 4224) ∨
            (4224 + 2 * mv ≤ idx ∧ idx < 4224 + 9 * mv) ∨ 4224 + 11 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6BtPost scr target_lvl scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Minimal-footprint contract for `kissat_def_kitten_propagate`. -/
@[expose] def defKittenPropagateSpec : Spec [i64] [i32] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        scr'[fkhLvl]? = scr[fkhLvl]? →
        (∀ i, 4199 ≤ i → i < 4204 → scr'[i]? = scr[i]?) →
        scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        (∀ i, 4208 ≤ i → i < 4211 → scr'[i]? = scr[i]?) →
        (∀ i, 4212 ≤ i → i < 4224 → scr'[i]? = scr[i]?) →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        DefK6PropPost scr r scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

/-- Minimal-footprint contract for `kissat_def_kitten_analyze_clause`. -/
@[expose] def defKittenAnalyzeClauseSpec : Spec [i64, i32, i32] [] :=
  fun (hp, cid, skip_v, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          idx ≠ fkhNana → idx ≠ fkhNkl → idx ≠ fkhNres → idx ≠ fkhOpen →
          (idx < 4224 + 6 * mv ∨ 4224 + 9 * mv ≤ idx) →
          (idx < 4224 + 43 * mv ∨ 4224 + 45 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        DefK6AnaClPost scr cid skip_v scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Minimal-footprint contract for `kissat_def_kitten_analyze`. -/
@[expose] def defKittenAnalyzeSpec : Spec [i64, i32] [.bool] :=
  fun (hp, confl_cid, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (scr' : List (BitVec 32)) (m' : Mem 64),
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < 4193, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? →
        (scr[fkhNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhIncons]? = scr[fkhIncons]? → scr'[fkhTickLim]? = scr[fkhTickLim]? →
        scr'[fkhAcap]? = scr[fkhAcap]? →
        scr'[fkhPhase]? = scr[fkhPhase]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        scr'[fkhMaxCl]? = scr[fkhMaxCl]? → scr'[fkhMaxOrig]? = scr[fkhMaxOrig]? →
        DefK6AnaPost scr confl_cid scr' →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Minimal-footprint contract for `kissat_def_kitten_solve`. -/
@[expose] def defKittenSolveSpec : Spec [i64, i32] [i64] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (r : BitVec 64) (scr' : List (BitVec 32)) (fuel' : BitVec 64) (m' : Mem 64),
        let h' : FullHdr := h.set_fuel fuel'
        FidK6BufOk scr' → scr'.length = scr.length →
        (∀ i < fidK6Base, scr'[i]? = scr[i]?) →
        scr'[fkhOrigNc]? = scr[fkhOrigNc]? → scr'[fkhMaxV]? = scr[fkhMaxV]? →
        (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat →
        (∀ cid < (scr[fkhOrigNc]?.getD 0#32).toNat,
          scr'[4224 + 37 * mv + cid]? = scr[4224 + 37 * mv + cid]?) →
        scr'[fkhNv]? = scr[fkhNv]? →
        fuel'.toNat ≤ h.fuel.toNat →
        (DefK6Inv scr →
          DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
          (r = 20#64 → scr'[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32)) →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (r, ()) m'

/-- Minimal-footprint contract for `kissat_def_kitten_core`. -/
@[expose] def defKittenCoreSpec : Spec [i64] [] :=
  fun (hp, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length,
          (idx < 4224 + 6 * mv ∨ (4224 + 7 * mv ≤ idx ∧ idx < 4224 + 33 * mv) ∨
            4224 + 37 * mv ≤ idx) →
          scr'[idx]? = scr[idx]?) →
        FidK6BufOk scr' →
        (DefK6Inv scr →
          DefK6Inv scr' ∧ DefK6OrigPres scr scr' ∧
          (scr[fkhIncons]?.getD 0xFFFFFFFF#32 ≠ 0xFFFFFFFF#32 → DefK6CoreUnsat scr')) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' → Q () m'

/-- Minimal-footprint contract for `kissat_def_pick_random(h, r)`: advances the 64-bit K6 PRNG
state stored at `scratch_buf[fkhGenLo ..= fkhGenHi]` and returns `0#32` when `r = 0#32`, or a
bounded index `< r` when `0 < r.toNat`. -/
@[expose] def defPickRandomSpec : Spec [i64, i32] [i32] :=
  fun (hp, r, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      fidK6Base ≤ scr.length ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ret : BitVec 32) (scr' : List (BitVec 32)) (m' : Mem 64),
        scr'.length = scr.length →
        (∀ idx < scr.length, (idx < fkhGenLo ∨ fkhGenHi < idx) → scr'[idx]? = scr[idx]?) →
        (r = 0#32 → ret = 0#32) →
        (0 < r.toNat → ret.toNat < r.toNat) →
        (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ret, ()) m'

/-- Minimal-footprint contract for `kissat_def_kitten_shrink_and_shuffle(h, tick_lim)`:
compacts core clauses in the fidelity K6 slab, randomly shuffles variable queue order and watch
lists using `kissat_def_pick_random`, re-solves, and writes gate/core masks into
`scratch_buf[m8PosMask .. 4132)` while preserving `[0 .. m8PosMask)` and `[4132 .. fkhGenLo)`. -/
@[expose] def defKittenShrinkAndShuffleSpec : Spec [i64, i32] [.bool] :=
  fun (hp, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (scr : List (BitVec 32)) (R : Mem 64 → Prop),
      let mv := (scr[fkhMaxV]?.getD 0#32).toNat
      FidK6BufOk scr ∧
      0 < (scr[fkhNv]?.getD 0#32).toNat ∧
      (scr[fkhNv]?.getD 0#32).toNat ≤ mv ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
      (scr[fkhOrigNc]?.getD 0#32).toNat ≤ (scr[fkhNc]?.getD 0#32).toNat ∧
      (Eq (h.At hp) ⋆ array (t := i32) h.scratch_buf scr ⋆ R) m ∧
      ∀ (ok : Bool) (fuel' : BitVec 64) (scr' : List (BitVec 32)) (m' : Mem 64),
        let h' : FullHdr := h.set_fuel fuel'
        scr'.length = scr.length →
        fuel'.toNat ≤ h.fuel.toNat →
        (∀ i < m8PosMask, scr'[i]? = scr[i]?) →
        (∀ i, 4132 ≤ i → i < fkhGenLo → scr'[i]? = scr[i]?) →
        (DefK6Inv scr → ok = true →
          DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧ DefK6OrigSubset scr scr') →
        (Eq (h'.At hp) ⋆ array (t := i32) h.scratch_buf scr' ⋆ R) m' →
        Q (ok, ()) m'

/-- Canonical witness-free `6`-array contract for
`kissat_def_kitten_extract_and_solve(h, v, np, nn, mode, tick_lim)`: returns `0#64` (no core),
`1#64` (solved core in K6, leaving `FidK6BufOk` ready for `shrink_and_shuffle`), or `2#64`
(trivial unit contradiction). -/
@[expose] def defKittenExtractAndSolveSpec : Spec [i64, i32, i32, i32, i32, i32] [i64] :=
  fun (hp, v, np, nn, _mode, _tick_lim, ()) m Q _ =>
    ∃ (h : FullHdr) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defExtractArrs vs ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        GateEntryOk vs.arena h.cur_vars.toNat (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defExtractArrs vs ⋆ R) m ∧
      ∀ (r : BitVec 64) (fuel' : BitVec 64)
        (tmp' wsort' tmk' scr' : List (BitVec 32)) (m' : Mem 64),
        let h' := h.set_fuel fuel'
        let vs' :=
          { vs with tmp_lits := tmp', wsort := wsort', tarjan_mark := tmk', scratch_buf := scr' }
        DefArrLensOk h' defExtractArrs vs' →
        TmkZeroArr tmk' h.cur_vars.toNat →
        fuel'.toNat ≤ h.fuel.toNat →
        (r = 0#64 ∨ r = 1#64 ∨ r = 2#64) →
        (r = 1#64 →
          let mv := (scr'[fkhMaxV]?.getD 0#32).toNat
          FidK6BufOk scr' ∧
          0 < (scr'[fkhNv]?.getD 0#32).toNat ∧
          (scr'[fkhNv]?.getD 0#32).toNat ≤ mv ∧
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ 2 * mv ∧
          (scr'[fkhOrigNc]?.getD 0#32).toNat ≤ (scr'[fkhNc]?.getD 0#32).toNat ∧
          DefK6Inv scr' ∧ DefK6CoreUnsat scr' ∧ DefK6MaskCoversCore scr' ∧
          ∃ exp : Nat → Nat,
            DefK6OrigMapped vs.arena vs.scratch_buf v.toNat np.toNat nn.toNat exp scr') →
        (r = 2#64 → DefK6TrivOk vs.arena vs.scratch_buf scr' v.toNat np.toNat nn.toNat) →
        (∀ i < m8PosMask, scr'[i]? = vs.scratch_buf[i]?) →
        (∀ i, 4132 ≤ i → i < fidK6Base → scr'[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defExtractArrs vs' ⋆ R) m' →
        Q (r, ()) m'

/-- Canonical witness-free contract for `kissat_find_definition_dir(h, v, np, nn, swap)`. -/
@[expose] def findDefinitionDirSpec : Spec [i64, i32, i32, i32, .bool] [] :=
  fun (hp, v, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (F : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefHdrBounds h ∧ DefArrLensOk h defUnitArrs vs ∧
      DefValsOk F h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧ m8MinCap ≤ h.scratch_cap.toNat ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (Eq (h.At hp) ⋆ ArrSet h defUnitArrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefUnitExt F false (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (∀ i, 4132 ≤ i → i < fkhInitCnt → vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (Eq (h'.At hp) ⋆ ArrSet h' defUnitArrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical witness-free `20`-array V2 contract for `kissat_find_gates_dir(h, v, np, nn, swap)`.
Supports M8 BVE gate extraction (including `kissat_bve_elim_clause` on satisfied arena clauses)
and falls back to `kissat_find_definition_dir`. -/
@[expose] def findGatesDirSpec : Spec [i64, i32, i32, i32, .bool] [] :=
  fun (hp, v, np, nn, _swap, ()) m Q _ =>
    ∃ (h : FullHdr) (F : List (List Nat)) (vs : ArrVals) (R : Mem 64 → Prop),
      DefGatesM8Bounds h ∧ DefArrLensOk h defGatesM8Arrs vs ∧
      DefValsOk F h.cur_vars.toNat h.trail_end.toNat vs.values ∧
      LitMarkClear vs.lit_mark ∧ TmkZeroArr vs.tarjan_mark h.cur_vars.toNat ∧
      WatchStackLayout h.cur_vars.toNat h.wlen.toNat vs.watch_vec vs.watch_stk ∧
      v.toNat < h.cur_vars.toNat ∧ np.toNat ≤ m8NegOff ∧ nn.toNat ≤ m8NegOff ∧
      (∀ i < np.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat)
          (vs.scratch_buf[i]?.getD 0#32)) ∧
      (∀ j < nn.toNat,
        DefEntryOk F vs.arena h.cur_vars.toNat (2 * v.toNat + 1)
          (vs.scratch_buf[m8NegOff + j]?.getD 0#32)) ∧
      (vs.scratch_buf[bveHeapIdx h]?.getD 0#32).toNat ≤ h.cur_vars.toNat ∧
      DefNonBinDisjoint vs.scratch_buf vs.arena np.toNat nn.toNat ∧
      (Eq (h.At hp) ⋆ ArrSet h defGatesM8Arrs vs ⋆ R) m ∧
      ∀ (h' : FullHdr) (vs' : ArrVals) (m' : Mem 64),
        DefGatesM8Ext F np.toNat nn.toNat vs.scratch_buf (h, vs) (h', vs') →
        TmkZeroArr vs'.tarjan_mark h.cur_vars.toNat →
        (∀ i < np.toNat, vs'.scratch_buf[i]? = vs.scratch_buf[i]?) →
        (∀ j < nn.toNat, vs'.scratch_buf[m8NegOff + j]? = vs.scratch_buf[m8NegOff + j]?) →
        (vs'.scratch_buf[bveHeapIdx h']?.getD 0#32).toNat ≤ h'.cur_vars.toNat →
        (Eq (h'.At hp) ⋆ ArrSet h' defGatesM8Arrs vs' ⋆ R) m' →
        Q () m'

/-- Canonical `17`-row `SpecEntry` table matching `Src.Definition.fns` 1-to-1. -/
@[expose] def specs : List SpecEntry :=
  [ ⟨"kissat_def_certify_unit", [i64, i32, i32, i32, i32, i32], [.bool],
      defCertifyUnitSpec, true⟩
  , ⟨"kissat_def_kitten_max_vars", [i64], [i64],
      defKittenMaxVarsSpec, true⟩
  , ⟨"kissat_def_kitten_add_ticks", [i64, i64], [],
      defKittenAddTicksSpec, true⟩
  , ⟨"kissat_def_kitten_watch", [i64, i32, i32, i32, i32], [],
      defKittenWatchSpec, true⟩
  , ⟨"kissat_def_kitten_assign", [i64, i32, i32], [],
      defKittenAssignSpec, true⟩
  , ⟨"kissat_def_kitten_mtf", [i64, i32], [],
      defKittenMtfSpec, true⟩
  , ⟨"kissat_def_kitten_backtrack", [i64, i32], [],
      defKittenBacktrackSpec, true⟩
  , ⟨"kissat_def_kitten_propagate", [i64], [i32],
      defKittenPropagateSpec, true⟩
  , ⟨"kissat_def_kitten_analyze_clause", [i64, i32, i32], [],
      defKittenAnalyzeClauseSpec, true⟩
  , ⟨"kissat_def_kitten_analyze", [i64, i32], [.bool],
      defKittenAnalyzeSpec, true⟩
  , ⟨"kissat_def_kitten_solve", [i64, i32], [i64],
      defKittenSolveSpec, true⟩
  , ⟨"kissat_def_kitten_core", [i64], [],
      defKittenCoreSpec, true⟩
  , ⟨"kissat_def_pick_random", [i64, i32], [i32],
      defPickRandomSpec, true⟩
  , ⟨"kissat_def_kitten_shrink_and_shuffle", [i64, i32], [.bool],
      defKittenShrinkAndShuffleSpec, true⟩
  , ⟨"kissat_def_kitten_extract_and_solve", [i64, i32, i32, i32, i32, i32], [i64],
      defKittenExtractAndSolveSpec, true⟩
  , ⟨"kissat_find_definition_dir", [i64, i32, i32, i32, .bool], [],
      findDefinitionDirSpec, true⟩
  , ⟨"kissat_find_gates_dir", [i64, i32, i32, i32, .bool], [],
      findGatesDirSpec, true⟩ ]

end LeanQbe.T.Examples.Kissat.Spec.Definition
