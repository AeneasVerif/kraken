/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cec.ShardCover
import LeanQbe.T.Examples.Native.Collatz
import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Native.ExecConfig
import LeanQbe.T.Native.InterpCodec
meta import Lean
meta import LeanQbe.T.Examples.Cec.ShardCover
meta import LeanQbe.T.Examples.Native.Collatz
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.ExecConfig
meta import LeanQbe.T.Native.InterpCodec

/-!
# Multi-Core CEC Shard Cover, COI-Trim & Parallel Execution Tests (`CecShardCoverTest`)

Comprehensive `<= std3` verification and live multi-core stress tests for:
1. `#assert_std3` axiom/purity audits across all `ShardCover` theorems.
2. `O(k)` `checkRangeCover` and `O(N log₄(N/64))` `Trie4` bitmask `checkMaskCover` (including
   multi-word `> 64`-output interleaved clusters, exact `64`-bit boundaries, `6,011`-output
   `16`-shard cover, and single-bit gap rejection).
3. Pure-Lean `checkTrimWitness` + `trimCoi_sound` + `MiterEquiv.of_remap_cover` +
   `MiterEquiv.of_trim_cover` on gate-renumbered COI-trimmed shards (exercising both sorted
   two-pointer and unsorted `Trie4` output verification, inverted literals, and negative witness
   rejection), plus `MiterNonEquiv.of_remap_sub` early-exit counterexample lifting.
4. Infinite-horizon sequential `TraceEquiv.of_aiger_trim_cover` and `TraceEquiv.of_shard_cover`
   on an `AigerSeq` pair split into gate-renumbered COI-trimmed shards.
5. Multi-core `runParallelIO` concurrent stress test (`>= 16` parallel `IO.asTask` tasks, `0`
   races, exact order preservation, error cleanup without deadlock, and parallel verified
   interpreter throughput on `Collatz`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.CecShardCoverTest

open LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover
open LeanQbe.T.Examples.Native.Collatz

/-! ## 1. `#assert_std3` Audits on `Cec.ShardCover` -/

#assert_std3 checkRangeCover_sound
#assert_std3 checkMaskCover_sound
#assert_std3 trimCoi_sound
#assert_std3 MiterEquiv.of_cover
#assert_std3 MiterEquiv.of_index_cover
#assert_std3 MiterEquiv.of_range_cover
#assert_std3 MiterEquiv.of_mask_cover
#assert_std3 MiterEquiv.of_remap_cover
#assert_std3 MiterEquiv.of_trim_cover
#assert_std3 MiterNonEquiv.of_subset
#assert_std3 MiterNonEquiv.of_selectOuts
#assert_std3 MiterNonEquiv.of_remap_sub
#assert_std3 TraceEquiv.of_shard_cover
#assert_std3 TraceEquiv.of_aiger_shard_cover
#assert_std3 TraceEquiv.of_aiger_trim_cover

/-! ## 2. `checkRangeCover` & Multi-Word `Trie4` `checkMaskCover` -/

private theorem rangeCover_exact :
    checkRangeCover 16 [(0, 4), (4, 8), (8, 12), (12, 16)] = true := by decide

private theorem rangeCover_overlap :
    checkRangeCover 10 [(0, 6), (4, 10)] = true := by decide

private theorem rangeCover_gap_reject :
    checkRangeCover 10 [(0, 4), (5, 10)] = false := by decide

private theorem rangeCover_nonzero_start_reject :
    checkRangeCover 4 [(1, 4)] = false := by decide

/-- Build `k` non-contiguous interleaved shards partitioning `[0, n)` (plus optional overlap). -/
private def interleavedShards (n k : Nat) (extra : List Nat := []) : List (List Nat) :=
  (List.range k).map fun r =>
    ((List.range n).filter fun j => j % k == r) ++ if r == 0 then extra else []

set_option maxRecDepth 2048 in
private theorem maskCover_128_exact_word_boundary :
    checkMaskCover 128 (interleavedShards 128 4 [0, 63, 64, 127]) = true := rfl

set_option maxRecDepth 2048 in
private theorem maskCover_200_noncontig_overlap :
    checkMaskCover 200 (interleavedShards 200 4 [17, 63, 64, 199]) = true := rfl

set_option maxRecDepth 2048 in
private theorem maskCover_missing_bit63_reject :
    checkMaskCover 128 [((List.range 128).filter (· != 63))] = false := rfl

set_option maxRecDepth 2048 in
private theorem maskCover_missing_bit64_reject :
    checkMaskCover 128 [((List.range 128).filter (· != 64))] = false := rfl

set_option maxRecDepth 2048 in
private theorem maskCover_missing_tail_reject :
    checkMaskCover 200 [((List.range 200).filter (· != 199))] = false := rfl

private theorem maskCover_oob_ignored_reject :
    checkMaskCover 5 [[0, 1, 2, 3, 999]] = false := rfl

/-! ## 3. COI-Trim Certificate (`checkTrimWitness` + `trimCoi_sound`) & `MiterEquiv` Composition -/

/-- Full 4-PI (`a=2, b=4, c=6, d=8`), 6-gate, 3-output AIG miter:
- gate 0 (node 5, lit 10): `a ∧ b`
- gate 1 (node 6, lit 12): `b ∧ a`
- gate 2 (node 7, lit 14): `c ∧ d`
- gate 3 (node 8, lit 16): `a ∧ c`
- gate 4 (node 9, lit 18): `(a ∧ c) ∧ d`
- gate 5 (node 10, lit 20): `(c ∧ d) ∧ a`
Outputs: `[(10, 12), (18, 20), (11, 13)]` (including inverted pair `(11, 13)`). -/
private def fullAig : Aig :=
  { A := 4, nodes := #[(2, 4), (4, 2), (6, 8), (2, 6), (16, 8), (14, 2)] }

private def fullOuts : List (UInt32 × UInt32) :=
  [(10, 12), (18, 20), (11, 13)]

private def fullMiter : CecMiter :=
  ⟨fullAig, fullOuts⟩

private theorem fullAig_wf : fullAig.Wf := fun i hi =>
  match i, hi with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => by dsimp [fullAig]; decide

/-- Trimmed Shard 0 keeping orig gates `[0, 1]` and outputs `[2, 0]` (unsorted `outIdxs`,
exercising inverted polarity `(11, 13)` and the `Trie4` fallback output checker!). -/
private def trimShard0 : CecProb :=
  { orig := { A := 4, nodes := #[(2, 4), (4, 2)] }
    outs := [(11, 13), (10, 12)] }

/-- Trimmed Shard 1 keeping orig gates `[2, 3, 4, 5]` (renumbered to local gates `[0, 1, 2, 3]`,
nodes `5..8`, lits `10..16`) and sorted `outIdxs = [1]` (exercising `checkTrimOutsSorted`!). -/
private def trimShard1 : CecProb :=
  { orig := { A := 4, nodes := #[(6, 8), (2, 6), (12, 8), (10, 2)] }
    outs := [(14, 16)] }

private theorem trimShard0_witness_ok :
    checkTrimWitness fullAig fullOuts trimShard0 [0, 1] [2, 0] = true := by decide

private theorem trimShard1_witness_ok :
    checkTrimWitness fullAig fullOuts trimShard1 [2, 3, 4, 5] [1] = true := by decide

-- Negative witness checks: corrupted origIdx, non-monotone origIdx, wrong output lit,
-- out-of-bounds output lit, and mismatched PI count `A` must all return `false`.
private theorem trim_neg_bad_origIdx :
    checkTrimWitness fullAig fullOuts trimShard1 [1, 3, 4, 5] [1] = false := by decide

private theorem trim_neg_nonmono_origIdx :
    checkTrimWitness fullAig fullOuts trimShard0 [1, 0] [2, 0] = false := by decide

private theorem trim_neg_bad_outLit :
    checkTrimWitness fullAig fullOuts { trimShard1 with outs := [(14, 17)] } [2, 3, 4, 5] [1] =
      false := by decide

private theorem trim_neg_oob_outLit :
    checkTrimWitness fullAig fullOuts
      { trimShard0 with outs := [(20, 20), (10, 12)] } [0, 1] [2, 0] = false := by decide

private theorem trim_neg_bad_piCount :
    checkTrimWitness fullAig fullOuts
      { trimShard0 with orig := { trimShard0.orig with A := 3 } } [0, 1] [2, 0] = false := by decide

private theorem trimShard0_equiv : MiterEquiv trimShard0.toMiter := by
  have hwf : trimShard0.orig.Wf := (trimCoi_sound fullAig_wf trimShard0_witness_ok).1
  intro ρ p hp
  have h0 : trimShard0.orig.evalNode ρ 5 = (ρ 1 && ρ 2) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 0) (by decide)
    simpa [trimShard0, Aig.evalLit, Aig.evalNode_atom] using hg
  have h1 : trimShard0.orig.evalNode ρ 6 = (ρ 2 && ρ 1) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 1) (by decide)
    simpa [trimShard0, Aig.evalLit, Aig.evalNode_atom] using hg
  simp only [CecProb.toMiter, trimShard0, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl
  · simp [CecProb.toMiter, Aig.evalLit, h0, h1, Bool.and_comm]
  · simp [CecProb.toMiter, Aig.evalLit, h0, h1, Bool.and_comm]

private theorem trimShard1_equiv : MiterEquiv trimShard1.toMiter := by
  have hwf : trimShard1.orig.Wf := (trimCoi_sound fullAig_wf trimShard1_witness_ok).1
  intro ρ p hp
  have h0 : trimShard1.orig.evalNode ρ 5 = (ρ 3 && ρ 4) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 0) (by decide)
    simpa [trimShard1, Aig.evalLit, Aig.evalNode_atom] using hg
  have h1 : trimShard1.orig.evalNode ρ 6 = (ρ 1 && ρ 3) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 1) (by decide)
    simpa [trimShard1, Aig.evalLit, Aig.evalNode_atom] using hg
  have h2 : trimShard1.orig.evalNode ρ 7 = ((ρ 1 && ρ 3) && ρ 4) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 2) (by decide)
    have h1' : ({ A := 4, nodes := #[(6, 8), (2, 6), (12, 8), (10, 2)] } : Aig).evalNode ρ 6 =
        (ρ 1 && ρ 3) := h1
    simpa [trimShard1, Aig.evalLit, Aig.evalNode_atom, h1'] using hg
  have h3 : trimShard1.orig.evalNode ρ 8 = ((ρ 3 && ρ 4) && ρ 1) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 3) (by decide)
    have h0' : ({ A := 4, nodes := #[(6, 8), (2, 6), (12, 8), (10, 2)] } : Aig).evalNode ρ 5 =
        (ρ 3 && ρ 4) := h0
    simpa [trimShard1, Aig.evalLit, Aig.evalNode_atom, h0'] using hg
  simp only [CecProb.toMiter, trimShard1, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl
  simp only [CecProb.toMiter, Aig.evalLit]
  change (trimShard1.orig.evalNode ρ 7 ^^ false) = (trimShard1.orig.evalNode ρ 8 ^^ false)
  rw [h2, h3]
  cases ρ 1 <;> cases ρ 3 <;> cases ρ 4 <;> rfl

/-- End-to-end `MiterEquiv.of_trim_cover` composition from 2 COI-trimmed gate-renumbered shards. -/
private theorem fullMiter_equiv_of_trim : MiterEquiv fullMiter := by
  refine MiterEquiv.of_trim_cover fullMiter fullAig_wf
    [(trimShard0, [0, 1], [2, 0]), (trimShard1, [2, 3, 4, 5], [1])] (by decide) ?_ ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact trimShard0_witness_ok
    · exact trimShard1_witness_ok
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact trimShard0_equiv
    · exact trimShard1_equiv

#assert_std3 fullMiter_equiv_of_trim

/-- Early-exit `MiterNonEquiv.of_remap_sub` lifting from a buggy COI-trimmed shard. -/
private def buggyFullMiter : CecMiter :=
  ⟨fullAig, [(10, 12), (10, 14)]⟩

private def buggyTrimShard : CecProb :=
  { orig := { A := 4, nodes := #[(2, 4), (6, 8)] }
    outs := [(10, 12)] }

private theorem buggyTrimShard_witness_ok :
    checkTrimWitness fullAig buggyFullMiter.outs buggyTrimShard [0, 2] [1] = true := by decide

private theorem buggyFullMiter_nonEquiv : MiterNonEquiv buggyFullMiter := by
  have hts := trimCoi_sound fullAig_wf buggyTrimShard_witness_ok
  have hwf := hts.1
  have hsub : ∀ q ∈ buggyTrimShard.toMiter.outs, ∃ p ∈ buggyFullMiter.outs,
      ∀ ρ : Nat → Bool, buggyTrimShard.orig.evalLit ρ q.1 = buggyFullMiter.orig.evalLit ρ p.1 ∧
                        buggyTrimShard.orig.evalLit ρ q.2 = buggyFullMiter.orig.evalLit ρ p.2 := by
    intro q hq
    simp only [CecProb.toMiter, buggyTrimShard, List.mem_cons, List.not_mem_nil, or_false] at hq
    subst hq
    obtain ⟨_, q', hq', hagree⟩ := hts.2 0 (by decide)
    simp only [buggyTrimShard, List.mem_cons, List.not_mem_nil, or_false] at hq'
    subst hq'
    exact ⟨(10, 14), by simp [buggyFullMiter], hagree⟩
  refine MiterNonEquiv.of_remap_sub hsub ?_
  refine ⟨fun n => n == 1 || n == 2, (10, 12), by simp [CecProb.toMiter, buggyTrimShard], ?_⟩
  have h0 : buggyTrimShard.orig.evalNode (fun n => n == 1 || n == 2) 5 = true := by
    have hg := Aig.evalNode_gate hwf (fun n => n == 1 || n == 2) (i := 0) (by decide)
    simpa [buggyTrimShard, Aig.evalLit, Aig.evalNode_atom] using hg
  have h1 : buggyTrimShard.orig.evalNode (fun n => n == 1 || n == 2) 6 = false := by
    have hg := Aig.evalNode_gate hwf (fun n => n == 1 || n == 2) (i := 1) (by decide)
    simpa [buggyTrimShard, Aig.evalLit, Aig.evalNode_atom] using hg
  simp [CecProb.toMiter, Aig.evalLit, h0, h1]

#assert_std3 buggyFullMiter_nonEquiv

/-! ## 4. Infinite-Horizon Sequential `TraceEquiv.of_aiger_trim_cover` -/

private def seqGold : AigerSeq where
  I := 2
  L := 1
  O := 1
  A := 2
  latchNext := #[10]
  latchReset := #[.zero]
  outs := #[8]
  ands := #[(2, 4), (6, 8)]

private def seqImpl : AigerSeq where
  I := 2
  L := 1
  O := 1
  A := 3
  latchNext := #[12]
  latchReset := #[.zero]
  outs := #[10]
  ands := #[(2, 6), (2, 4), (4, 8)]

private def seqRMap : RMap where
  entries := #[.goldBit 0 false]
  piConsts := []

private theorem seqGold_wf : seqGold.Wf where
  m_le := by decide
  latchNext_sz := rfl
  latchReset_sz := rfl
  outs_sz := rfl
  ands_sz := rfl
  latchNext_bd := fun i hi => match i, hi with | 0, _ => by dsimp [seqGold, AigerSeq.M]; decide
  outs_bd := fun j hj => match j, hj with | 0, _ => by dsimp [seqGold, AigerSeq.M]; decide
  ands_wf := fun j hj => match j, hj with | 0, _ | 1, _ => by dsimp [seqGold]; decide

private theorem seqImpl_wf : seqImpl.Wf where
  m_le := by decide
  latchNext_sz := rfl
  latchReset_sz := rfl
  outs_sz := rfl
  ands_sz := rfl
  latchNext_bd := fun i hi => match i, hi with | 0, _ => by dsimp [seqImpl, AigerSeq.M]; decide
  outs_bd := fun j hj => match j, hj with | 0, _ => by dsimp [seqImpl, AigerSeq.M]; decide
  ands_wf := fun j hj => match j, hj with | 0, _ | 1, _ | 2, _ => by dsimp [seqImpl]; decide

private theorem seqRMap_wf : seqRMap.Wf seqGold.I seqGold.L seqImpl.L where
  entries_sz := rfl
  entries_bd := fun i hi => match i, hi with | 0, _ => by dsimp [seqRMap, seqGold]; decide
  pi_bd := fun _ hc => by simp [seqRMap] at hc
  pi_sorted := by simp [seqRMap]

private def seqStepProb : CecProb :=
  { orig := { A := 3, nodes := #[(2, 4), (6, 8), (2, 6), (2, 4), (4, 12)] }
    outs := [(8, 14), (10, 16)] }

private theorem seqStepProb_eq :
    buildStepMiterProb seqGold seqImpl seqRMap = some seqStepProb := by
  simp [buildStepMiterProb, buildStepMiterOk, buildStepMiterOuts, RMap.nFree, countFreeBefore,
    remapGoldLit, remapGoldNode, remapImplLit, remapImplNode, piConstLookup,
    List.finRange, List.ofFn, Fin.foldr_succ, Fin.foldr_zero,
    cecMaxNodes, cecMaxOut, seqGold, seqImpl, seqRMap, seqStepProb]

/-- COI-trimmed PO shard (orig gates `[0, 3]` -> local `[0, 1]`, `outIdxs = [0]`). -/
private def seqTrimPo : CecProb :=
  { orig := { A := 3, nodes := #[(2, 4), (2, 4)] }
    outs := [(8, 10)] }

/-- COI-trimmed latch shard (orig gates `[0, 1, 2, 4]` -> local `[0, 1, 2, 3]`, `outIdxs = [1]`). -/
private def seqTrimLatch : CecProb :=
  { orig := { A := 3, nodes := #[(2, 4), (6, 8), (2, 6), (4, 12)] }
    outs := [(10, 14)] }

private theorem seqTrimPo_ok :
    checkTrimWitness seqStepProb.orig seqStepProb.outs seqTrimPo [0, 3] [0] = true := by decide

private theorem seqTrimLatch_ok :
    checkTrimWitness seqStepProb.orig seqStepProb.outs seqTrimLatch [0, 1, 2, 4] [1] = true := by
  decide

private theorem seqTrimPo_equiv : MiterEquiv seqTrimPo.toMiter := by
  have horig := (buildStepMiterProb_wf seqGold_wf seqImpl_wf seqRMap_wf seqStepProb_eq).orig_wf
  have hwf := (trimCoi_sound horig seqTrimPo_ok).1
  intro ρ p hp
  simp only [CecProb.toMiter, seqTrimPo, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  have h0 : seqTrimPo.orig.evalNode ρ 4 = (ρ 1 && ρ 2) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 0) (by decide)
    simpa [seqTrimPo, Aig.evalLit, Aig.evalNode_atom] using hg
  have h1 : seqTrimPo.orig.evalNode ρ 5 = (ρ 1 && ρ 2) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 1) (by decide)
    simpa [seqTrimPo, Aig.evalLit, Aig.evalNode_atom] using hg
  simp [CecProb.toMiter, Aig.evalLit, h0, h1]

private theorem seqTrimLatch_equiv : MiterEquiv seqTrimLatch.toMiter := by
  have horig := (buildStepMiterProb_wf seqGold_wf seqImpl_wf seqRMap_wf seqStepProb_eq).orig_wf
  have hwf := (trimCoi_sound horig seqTrimLatch_ok).1
  intro ρ p hp
  simp only [CecProb.toMiter, seqTrimLatch, List.mem_cons, List.not_mem_nil, or_false] at hp
  subst hp
  have h0 : seqTrimLatch.orig.evalNode ρ 4 = (ρ 1 && ρ 2) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 0) (by decide)
    simpa [seqTrimLatch, Aig.evalLit, Aig.evalNode_atom] using hg
  have h1 : seqTrimLatch.orig.evalNode ρ 5 = (ρ 3 && (ρ 1 && ρ 2)) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 1) (by decide)
    have h0' : ({ A := 3, nodes := #[(2, 4), (6, 8), (2, 6), (4, 12)] } : Aig).evalNode ρ 4 =
        (ρ 1 && ρ 2) := h0
    simpa [seqTrimLatch, Aig.evalLit, Aig.evalNode_atom, h0'] using hg
  have h2 : seqTrimLatch.orig.evalNode ρ 6 = (ρ 1 && ρ 3) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 2) (by decide)
    simpa [seqTrimLatch, Aig.evalLit, Aig.evalNode_atom] using hg
  have h3 : seqTrimLatch.orig.evalNode ρ 7 = (ρ 2 && (ρ 1 && ρ 3)) := by
    have hg := Aig.evalNode_gate hwf ρ (i := 3) (by decide)
    have h2' : ({ A := 3, nodes := #[(2, 4), (6, 8), (2, 6), (4, 12)] } : Aig).evalNode ρ 6 =
        (ρ 1 && ρ 3) := h2
    simpa [seqTrimLatch, Aig.evalLit, Aig.evalNode_atom, h2'] using hg
  simp only [CecProb.toMiter, Aig.evalLit]
  change (seqTrimLatch.orig.evalNode ρ 5 ^^ false) = (seqTrimLatch.orig.evalNode ρ 7 ^^ false)
  rw [h1, h3]
  cases ρ 1 <;> cases ρ 2 <;> cases ρ 3 <;> rfl

/-- Infinite-horizon cycle-for-cycle `TraceEquiv` composed from 2 COI-trimmed shards. -/
private theorem seqPair_traceEquiv_sharded :
    TraceEquiv (seqGold.toSeqCircuit seqRMap.piConsts) (seqImpl.toSeqCircuit seqRMap.piConsts)
      rfl rfl (seqRMap.toRegCorr seqGold.L seqImpl.L seqRMap_wf).Rel := by
  refine TraceEquiv.of_aiger_trim_cover seqGold_wf seqImpl_wf seqRMap_wf seqStepProb_eq rfl rfl
    [(seqTrimPo, [0, 3], [0]), (seqTrimLatch, [0, 1, 2, 4], [1])] (by decide) ?_ ?_
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact seqTrimPo_ok
    · exact seqTrimLatch_ok
  · intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact seqTrimPo_equiv
    · exact seqTrimLatch_equiv

#assert_std3 seqPair_traceEquiv_sharded

/-! ## 5. Multi-Core `runParallelIO` Stress Test (`>= 16` Parallel Tasks, `0` Races) -/

meta section
open Lean Meta

run_meta do
  -- 5a. Large-scale `checkMaskCover` on 6,011 compare points across 16 non-contiguous shards.
  let nOutBig := 6011
  let bigShards := (List.range 16).map fun r =>
    (List.range nOutBig).filter fun j => j % 16 == r
  let tMask0 ← IO.monoNanosNow
  let okBig := checkMaskCover nOutBig bigShards
  let tMask1 ← IO.monoNanosNow
  unless okBig do
    throwError "checkMaskCover failed on 6011-output 16-shard partition"
  let badShards := bigShards.map fun idxs => idxs.filter (· != 4097)
  if checkMaskCover nOutBig badShards then
    throwError "checkMaskCover accepted partition missing output 4097"

  -- 5b. `ExecConfig.maxJobs` and `resolveExecOpts` option resolution.
  let (_, _, defJobs) ← resolveExecOpts {}
  unless defJobs == 16 do
    throwError "expected default leanqbe.exec.jobs = 16, got {defJobs}"
  let (_, _, ovJobs) ← resolveExecOpts { maxJobs := some 8 }
  unless ovJobs == 8 do
    throwError "expected overridden maxJobs = 8, got {ovJobs}"

  -- 5c. Concurrent `runParallelIO` work-stealing stress test (64 jobs across 16 tasks):
  -- verifies exact order preservation, 0 races, and clean error propagation with zero deadlock.
  let counter ← Std.Mutex.new (0 : Nat)
  let jobs64 : Array (IO Nat) := (Array.range 64).map fun i => do
    let _ ← counter.atomically (modify (· + 1))
    let mut acc := i
    for k in [:2000] do
      acc := (acc * 1103515245 + k + 12345) % 0x7FFFFFFF
    return acc * 64 + i
  let par64 ← runParallelIO 16 jobs64
  let seq64 ← runParallelIO 1 jobs64
  unless par64 == seq64 do
    throwError "runParallelIO 16 order/value mismatch vs sequential!"
  unless (← counter.atomically get) == 128 do
    throwError "runParallelIO counter race detected!"

  -- Error propagation must join all workers cleanly without deadlock.
  let errCaught ← try
      let _ ← runParallelIO 8 <| (Array.range 16).map fun i => do
        if i == 5 then throw (IO.userError "injected worker error")
        return i
      pure false
    catch e =>
      pure ((((← e.toMessageData.toString).splitOn "injected worker error").length) > 1)
  unless errCaught do
    throwError "runParallelIO failed to propagate injected worker error"

  -- 5d. Live parallel verified QBE interpreter stress test (`16` concurrent tasks):
  -- mirrors Phase 2 of `runExecBatch` (single hoisted `decodeFlatModule` -> `runParallelIO 16`).
  let flatNat := encodeModuleToNat collatzMod
  let some fm := decodeFlatModule flatNat | throwError "decodeFlatModule collatzMod failed"
  let seeds : Array UInt64 := #[
    837799, 626331, 939497, 704623, 511935, 410011, 35655, 77031,
    106239, 142587, 156159, 216367, 230631, 410011, 626331, 837799
  ]
  let collatzJobs : Array (IO UInt64) := seeds.map fun n => do
    let abi := NativeAbi.ofArgs #[.imm n, .imm 1000]
    match interpFlatCallBA fm "collatz_check" abi #[] 200000 with
    | .ok rc _ => pure rc
    | _ => throw (IO.userError s!"collatz_check failed on {n}")
  let tSeq0 ← IO.monoNanosNow
  let resSeq ← runParallelIO 1 collatzJobs
  let tSeq1 ← IO.monoNanosNow
  let tPar0 ← IO.monoNanosNow
  let resPar ← runParallelIO 16 collatzJobs
  let tPar1 ← IO.monoNanosNow
  unless resSeq == resPar && resPar.all (· == 1) do
    throwError "parallel collatz interp mismatch: seq={resSeq} par={resPar}"
  let seqMs := (tSeq1 - tSeq0).toFloat / 1000000.0
  let parMs := (tPar1 - tPar0).toFloat / 1000000.0
  let maskMs := (tMask1 - tMask0).toFloat / 1000000.0
  logInfo s!"CecShardCoverTest PASS: checkMaskCover(6011/16)={maskMs}ms, \
    64x16w order+race OK, err-cleanup OK, 16x Collatz interp seq={seqMs}ms par={parMs}ms"

end

end LeanQbeTest.T.CecShardCoverTest
