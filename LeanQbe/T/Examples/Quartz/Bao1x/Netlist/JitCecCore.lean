/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Native.CecFrontDoorProc
public import LeanQbe.T.Examples.Cec.Seq.StepMiter
public import LeanQbe.T.Examples.Cec.ShardCover
public import LeanQbe.T.Examples.Cec.Seq.AigerEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastEncode
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
public import LeanQbe.T.Examples.Cec.Netlist.SeqBridge
public import LeanQbeAttest
meta import Lean
meta import LeanQbeAttest
meta import LeanQbe.T.Examples.Native.CecFrontDoorProc
meta import LeanQbe.T.Examples.Cec.Seq.StepMiter
meta import LeanQbe.T.Examples.Cec.ShardCover
meta import LeanQbe.T.Examples.Cec.Seq.AigerEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastEncode
meta import LeanQbe.T.Examples.Quartz.Backend.FastLower
meta import LeanQbe.T.Examples.Quartz.Backend.CecBridge
meta import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
meta import LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
meta import LeanQbe.T.Examples.Cec.Netlist.SeqBridge

/-!
# JIT-Attested Composable CEC Core (`JitCecCore`)

Pure-Lean `<= std3` composable theorem bridges and `LeanQbe.Attest.runExec` / `runExecBatch`
tactics over LeanQbe's verified 541-function `cecFdProc` (`CecFdHost`):

1. **Fast `SizedBytes` `FDP1` Pack (`encodeFdPairPackSized`, `encodeFdPairPackAigerSized`,
   `encodeFdPairPackCombAigerSized`):** `O(N)` GMP packing via `sbConcat` + `encodeAigerSeqSized`
   with symbolic `parseAigerSeq_encodeAigerSeq` and `parseRMap_encodeRMapFull` round-trip
   elimination (zero kernel AIGER/`RMAP1` parsing).
2. **Per-Shard Combinational Miter Lifting (`chunkLeftAiger`, `chunkRightAiger`,
   `miterEquiv_of_chunkCecFdPost`):** turns any `cecFdPost` (`rc = 20#64`) on a chunk of
   compare-point pairs into a real Lean theorem `MiterEquiv ⟨g, chunk⟩`.
3. **Composable Shard Stitching (`miterEquiv_of_chunks_checked`, `miterEquiv_of_coi_shards`):**
   wraps `StepMiter.shard_equiv_of_chunks` and `StepMiter.shard_equiv_of_eval_agree`, then lifts
   `MiterEquiv` all the way to:
   - `Cec.Seq.TraceEquiv` (`quartzSeq_traceEquiv_elabNetlist_of_miterEquiv`), and
   - `Quartz.Backend.TraceEquiv.SingleStepEquiv` → `Quartz.Backend.TraceEquiv.TraceEquiv`
     (`quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv`,
      `quartzSeq_bvTraceEquiv_aiger_of_miterEquiv`).
4. **Reusable `runExec` / `runExecBatch` Tactics & Combinators:**
   - `jit_cecfd_comb` (combinational `L = 0` equivalence),
   - `jit_cecfd_seq` (single-shot sequential `TraceEquiv`),
   - `jit_cecfd_shard` (single miter chunk `MiterEquiv ⟨g, chunk⟩`),
   - `jit_cecfd_shards` (parallel `runExecBatch` over multiple chunks stitched via
     `StepMiter.shard_equiv_of_chunks` into full `MiterEquiv p.toMiter`),
   - `jit_cecfd_nonequiv` (certified `rc = 10#64` counterexample `MiterNonEquiv p.toMiter`).

All bridge theorems in this module are strictly `<= std3` (`0` custom axioms). Tactics mint ONLY
`LeanQbe.Attest`'s narrow `_native_obs` execution-observation axioms.
-/

set_option autoImplicit false

namespace JitCecCore

open Lean Lean.Meta Lean.Elab Lean.Elab.Tactic
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCover
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge

/-! ## 1. Fast `SizedBytes` `FDP1` Pack & Symbolic Round-Trip Lemmas (`<= std3`) -/

@[expose] public section

/-- `O(1)`-GMP `FDP1` wire pack over valid `SizedBytes` buffers `(sb0, sb1, sbRm)`. -/
def encodeFdPairPackSized (sb0 sb1 sbRm : SizedBytes) : SizedBytes :=
  let hdr := SizedBytes.ofList
    (fdPackWr64 fdPackMagicVer64 ++
     fdPackWr64 (BitVec.ofNat 64 sb0.len) ++
     fdPackWr64 (BitVec.ofNat 64 sb1.len) ++
     fdPackWr64 (BitVec.ofNat 64 sbRm.len))
  sbConcat (sbConcat (sbConcat hdr sb0) sb1) sbRm

/-- `O(N)` kernel-fast `FDP1` `SizedBytes` pack for sequential `(g0, g1, rm)`. -/
def encodeFdPairPackAigerSized (g0 g1 : AigerSeq) (rm : RMap) : SizedBytes :=
  encodeFdPairPackSized (encodeAigerSeqSized g0) (encodeAigerSeqSized g1)
    (SizedBytes.ofList (encodeRMapFull rm))

/-- `O(N)` kernel-fast `FDP1` `SizedBytes` pack for combinational `(g0, g1)` (`rm = []`). -/
def encodeFdPairPackCombAigerSized (g0 g1 : AigerSeq) : SizedBytes :=
  encodeFdPairPackSized (encodeAigerSeqSized g0) (encodeAigerSeqSized g1) sbEmpty

/-- Left combinational (`L = 0`) `AigerSeq` view of miter chunk `(g, chunk)`. -/
def chunkLeftAiger (g : Aig) (chunk : List (UInt32 × UInt32)) : AigerSeq where
  I := g.A
  L := 0
  O := chunk.length
  A := g.nodes.size
  latchNext := #[]
  latchReset := #[]
  outs := (chunk.map Prod.fst).toArray
  ands := (g.nodes.toList.map normalizeAndPair).toArray

/-- Right combinational (`L = 0`) `AigerSeq` view of miter chunk `(g, chunk)`. -/
def chunkRightAiger (g : Aig) (chunk : List (UInt32 × UInt32)) : AigerSeq where
  I := g.A
  L := 0
  O := chunk.length
  A := g.nodes.size
  latchNext := #[]
  latchReset := #[]
  outs := (chunk.map Prod.snd).toArray
  ands := (g.nodes.toList.map normalizeAndPair).toArray

/-- Decidable coverage predicate: every compare point in `outs` belongs to at least one chunk. -/
def checkChunksCover (outs : List (UInt32 × UInt32))
    (chunks : List (List (UInt32 × UInt32))) : Bool :=
  outs.all fun p => chunks.any fun c => c.contains p

/-- Decidable check that every compare-point literal in `chunk` is in bounds for `g`. -/
def checkChunkBounds (g : Aig) (chunk : List (UInt32 × UInt32)) : Bool :=
  let lim := g.A + 1 + g.nodes.size
  chunk.all fun q => decide ((q.1 >>> 1).toNat < lim) && decide ((q.2 >>> 1).toNat < lim)

/-- Bit-level transition function induced by an `ElabNetlist` (`evalNetlistNext true` &
`evalNetlistOut`), matching `Quartz.Backend.TraceEquiv.SingleStepEquiv` directly. -/
def elabNetStep {In State Out : QType} (nl : ElabNetlist)
    (_hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size)
    (aSt : BitVec State.size) (aIn : BitVec In.size) :
    BitVec State.size × BitVec Out.size :=
  let inpBits : Bits nl.piIds.size := fun i => aIn.getLsbD i.val
  let stBits  : Bits nl.flops.size := fun i => aSt.getLsbD i.val
  (bvOfFn fun i => evalNetlistNext true nl inpBits stBits (i.cast hReg.symm),
   bvOfFn fun j => evalNetlistOut nl inpBits stBits (j.cast hOut.symm))

/-- Bit-level transition function induced by an `AigerSeq` (optionally PO-masked via
`maskAigerOutputs`), matching `Quartz.Backend.TraceEquiv.SingleStepEquiv` directly. -/
def aigerNetStep {In State Out : QType} (g : AigerSeq)
    (_hIn : g.I = In.size) (hReg : g.L = State.size) (hOut : g.O = Out.size)
    (aSt : BitVec State.size) (aIn : BitVec In.size) :
    BitVec State.size × BitVec Out.size :=
  let inpBits : Bits g.I := fun i => aIn.getLsbD i.val
  let stBits  : Bits g.L := fun i => aSt.getLsbD i.val
  (bvOfFn fun i => (g.toSeqCircuit []).nextState inpBits stBits (i.cast hReg.symm),
   bvOfFn fun j => (g.toSeqCircuit []).outFn inpBits stBits (j.cast hOut.symm))

/-- Check that `rm : RMap` encodes `(rmap, invBit)` on `n` flip-flops (`piConsts = []`). -/
def RMapMatchesPerm (rm : RMap) (n : Nat) (rmap : Fin n → Fin n) (invBit : Fin n → Bool) : Prop :=
  ∃ h : rm.entries.size = n, rm.piConsts = [] ∧
  ∀ j : Fin n, rm.entries[j.val]'(by omega) = .goldBit (rmap j).val (invBit j)

/-- Identity permutation `RMap` on `n` flip-flops (`entries[i] = .goldBit i false`). -/
def idPermRMap (n : Nat) : RMap where
  entries := Array.ofFn (n := n) fun i => .goldBit i.val false
  piConsts := []

/-- Pure-Lean COI trimmer for `ShardCover.checkTrimWitness`: given `p : CecProb` and output
indices `outIdxs`, keeps only gates reachable from `outIdxs`, renumbers them in strictly
ascending original-index order, and returns `(subProb, origIdx, outIdxs)`. -/
def trimProbCoi (p : CecProb) (outIdxs : List Nat) : CecProb × List Nat × List Nat := Id.run do
  let nPi := p.orig.A
  let nG := p.orig.nodes.size
  let mut keep : Array Bool := Array.replicate nG false
  let mut stack : Array Nat := #[]
  let outsArr := p.outs.toArray
  for oi in outIdxs do
    if h : oi < outsArr.size then
      let (l1, l2) := outsArr[oi]
      let v1 := (l1 >>> 1).toNat
      let v2 := (l2 >>> 1).toNat
      if v1 > nPi then stack := stack.push (v1 - (nPi + 1))
      if v2 > nPi then stack := stack.push (v2 - (nPi + 1))
  while !stack.isEmpty do
    let gIdx := stack.back!
    stack := stack.pop
    if gIdx < nG && !keep[gIdx]! then
      keep := keep.set! gIdx true
      let (a, b) := p.orig.nodes[gIdx]!
      let va := (a >>> 1).toNat
      let vb := (b >>> 1).toNat
      if va > nPi then stack := stack.push (va - (nPi + 1))
      if vb > nPi then stack := stack.push (vb - (nPi + 1))
  let mut oldToNew : Array Nat := Array.replicate nG 0
  let mut origIdx : Array Nat := #[]
  let mut newNodes : Array (UInt32 × UInt32) := #[]
  let remapLit (m : Array Nat) (l : UInt32) : UInt32 :=
    let v := (l >>> 1).toNat
    if v ≤ nPi then l
    else UInt32.ofNat (2 * (nPi + 1 + m.getD (v - (nPi + 1)) 0)) ^^^ (l &&& 1)
  for i in [0:nG] do
    if keep[i]! then
      let newIdx := newNodes.size
      oldToNew := oldToNew.set! i newIdx
      origIdx := origIdx.push i
      let (a, b) := p.orig.nodes[i]!
      newNodes := newNodes.push (remapLit oldToNew a, remapLit oldToNew b)
  let mut subOuts : Array (UInt32 × UInt32) := #[]
  for oi in outIdxs do
    if h : oi < outsArr.size then
      let (l1, l2) := outsArr[oi]
      subOuts := subOuts.push (remapLit oldToNew l1, remapLit oldToNew l2)
  let sub : CecProb := { orig := { A := nPi, nodes := newNodes }, outs := subOuts.toList }
  return (sub, origIdx.toList, outIdxs)

end

public section

theorem encodeFdPairPackSized_valid {sb0 sb1 sbRm : SizedBytes}
    (h0 : sb0.Valid) (h1 : sb1.Valid) (h2 : sbRm.Valid) :
    (encodeFdPairPackSized sb0 sb1 sbRm).Valid :=
  sbConcat_valid
    (sbConcat_valid (sbConcat_valid (SizedBytes.ofList_valid _) h0) h1) h2

theorem toList_encodeFdPairPackSized {sb0 sb1 sbRm : SizedBytes}
    (h0 : sb0.Valid) (h1 : sb1.Valid) (h2 : sbRm.Valid) :
    (encodeFdPairPackSized sb0 sb1 sbRm).toList =
      encodeFdPairPack sb0.toList sb1.toList sbRm.toList := by
  unfold encodeFdPairPackSized encodeFdPairPack
  have hHdr := SizedBytes.ofList_valid
    (fdPackWr64 fdPackMagicVer64 ++
     fdPackWr64 (BitVec.ofNat 64 sb0.len) ++
     fdPackWr64 (BitVec.ofNat 64 sb1.len) ++
     fdPackWr64 (BitVec.ofNat 64 sbRm.len))
  have hc1 := sbConcat_valid hHdr h0
  have hc2 := sbConcat_valid hc1 h1
  rw [toList_sbConcat hc2 h2,
      toList_sbConcat hc1 h1,
      toList_sbConcat hHdr h0,
      SizedBytes.toList_ofList,
      SizedBytes.toList_length, SizedBytes.toList_length, SizedBytes.toList_length]

theorem toList_encodeFdPairPackAigerSized (g0 g1 : AigerSeq) (rm : RMap) :
    (encodeFdPairPackAigerSized g0 g1 rm).toList =
      encodeFdPairPack (encodeAigerSeq g0) (encodeAigerSeq g1) (encodeRMapFull rm) := by
  unfold encodeFdPairPackAigerSized
  rw [toList_encodeFdPairPackSized (encodeAigerSeqSized_valid g0) (encodeAigerSeqSized_valid g1)
      (SizedBytes.ofList_valid _),
      toList_encodeAigerSeqSized g0, toList_encodeAigerSeqSized g1, SizedBytes.toList_ofList]

theorem toList_encodeFdPairPackCombAigerSized (g0 g1 : AigerSeq) :
    (encodeFdPairPackCombAigerSized g0 g1).toList =
      encodeFdPairPack (encodeAigerSeq g0) (encodeAigerSeq g1) [] := by
  unfold encodeFdPairPackCombAigerSized
  rw [toList_encodeFdPairPackSized (encodeAigerSeqSized_valid g0) (encodeAigerSeqSized_valid g1)
      sbEmpty_valid,
      toList_encodeAigerSeqSized g0, toList_encodeAigerSeqSized g1, toList_sbEmpty]

theorem encodeAigerSeq_len_eq (g : AigerSeq) :
    (encodeAigerSeq g).length = (encodeAigerSeqSized g).len := by
  rw [← toList_encodeAigerSeqSized g, SizedBytes.toList_length]

/-! ## 2. AIG Chunk Normalization & `MiterEquiv` Lifting (`<= std3`) -/

private theorem u32_toNat_le_of_lsr1_lt {l : UInt32} {lim : Nat}
    (h : (l >>> 1).toNat < lim) : l.toNat ≤ 2 * (lim - 1) + 1 := by
  have hdiv : (l >>> 1).toNat = l.toNat / 2 := by
    change (l.toBitVec >>> (1#32 : BitVec 32)).toNat = l.toNat / 2
    simp [Nat.shiftRight_eq_div_pow]
  omega

private theorem normalizeAndPair_wf_props {p : UInt32 × UInt32} {lim : Nat}
    (h1 : (p.1 >>> 1).toNat < lim) (h2 : (p.2 >>> 1).toNat < lim) :
    ((normalizeAndPair p).1 >>> 1).toNat < lim ∧
    ((normalizeAndPair p).2 >>> 1).toNat < lim ∧
    (normalizeAndPair p).1.toNat ≤ (normalizeAndPair p).2.toNat := by
  unfold normalizeAndPair
  split
  · next hle => exact ⟨h1, h2, hle⟩
  · next hgt =>
    have hlt : p.2.toNat < p.1.toNat := Nat.lt_of_not_le hgt
    exact ⟨h2, h1, Nat.le_of_lt hlt⟩

private theorem normAig_wf {g : Aig} (hwf : g.Wf) :
    ({ A := g.A, nodes := (g.nodes.toList.map normalizeAndPair).toArray } : Aig).Wf := by
  intro j hj
  have hj' : j < g.nodes.size := by simpa using hj
  have hget : (g.nodes.toList.map normalizeAndPair).toArray[j]'hj =
      normalizeAndPair (g.nodes[j]'hj') := by
    simp
  rw [hget]
  have hf := hwf j hj'
  have hp := normalizeAndPair_wf_props hf.1 hf.2
  exact ⟨hp.1, hp.2.1⟩

private theorem normAig_evalNode_eq {g : Aig} (hwf : g.Wf)
    (ρ1 ρ2 : Nat → Bool) (hρ : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) :
    ∀ n, n < g.A + 1 + g.nodes.size →
      ({ A := g.A, nodes := (g.nodes.toList.map normalizeAndPair).toArray } : Aig).evalNode ρ1 n =
        g.evalNode ρ2 n := by
  let gN : Aig := { A := g.A, nodes := (g.nodes.toList.map normalizeAndPair).toArray }
  have hwfN : gN.Wf := normAig_wf hwf
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0; simp [Aig.evalNode_zero]
    · by_cases ha : n ≤ g.A
      · rw [Aig.evalNode_atom gN ρ1 (by omega) ha, Aig.evalNode_atom g ρ2 (by omega) ha]
        exact hρ n (by omega) ha
      · let j := n - (g.A + 1)
        have hj : j < g.nodes.size := by omega
        have hjN : j < gN.nodes.size := by simpa [gN] using hj
        conv => lhs; rw [show n = gN.A + 1 + j by dsimp [gN]; omega]
        rw [Aig.evalNode_gate hwfN ρ1 hjN]
        conv => rhs; rw [show n = g.A + 1 + j by omega, Aig.evalNode_gate hwf ρ2 hj]
        have hf := hwf j hj
        have hget : gN.nodes[j]'hjN = normalizeAndPair (g.nodes[j]'hj) := by simp [gN]
        rw [hget]
        have he1 : gN.evalLit ρ1 (g.nodes[j]'hj).1 = g.evalLit ρ2 (g.nodes[j]'hj).1 := by
          unfold Aig.evalLit
          rw [ih ((g.nodes[j]'hj).1 >>> 1).toNat (by omega) (by omega)]
        have he2 : gN.evalLit ρ1 (g.nodes[j]'hj).2 = g.evalLit ρ2 (g.nodes[j]'hj).2 := by
          unfold Aig.evalLit
          rw [ih ((g.nodes[j]'hj).2 >>> 1).toNat (by omega) (by omega)]
        unfold normalizeAndPair
        split
        · simp [he1, he2]
        · simp [he1, he2, Bool.and_comm]

theorem chunkLeftAiger_wf {g : Aig} {chunk : List (UInt32 × UInt32)}
    (hwf : g.Wf) (hM : g.A + g.nodes.size ≤ aigerMaxM)
    (hbd : ∀ q ∈ chunk,
      (q.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (q.2 >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (chunkLeftAiger g chunk).Wf := by
  refine ⟨by unfold chunkLeftAiger AigerSeq.M aigerMaxM at *; omega,
    rfl, rfl, by simp [chunkLeftAiger], by simp [chunkLeftAiger],
    fun _ hi => by simp [chunkLeftAiger] at hi, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < chunk.length := by simpa [chunkLeftAiger] using hj
    have hq := (hbd chunk[j] (List.getElem_mem hj')).1
    have hle := u32_toNat_le_of_lsr1_lt hq
    simpa [chunkLeftAiger, AigerSeq.M] using hle
  · have hj' : j < g.nodes.size := by simpa [chunkLeftAiger] using hj
    have hf := hwf j hj'
    have hp := normalizeAndPair_wf_props hf.1 hf.2
    simpa [chunkLeftAiger] using hp

theorem chunkRightAiger_wf {g : Aig} {chunk : List (UInt32 × UInt32)}
    (hwf : g.Wf) (hM : g.A + g.nodes.size ≤ aigerMaxM)
    (hbd : ∀ q ∈ chunk,
      (q.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (q.2 >>> 1).toNat < g.A + 1 + g.nodes.size) :
    (chunkRightAiger g chunk).Wf := by
  refine ⟨by unfold chunkRightAiger AigerSeq.M aigerMaxM at *; omega,
    rfl, rfl, by simp [chunkRightAiger], by simp [chunkRightAiger],
    fun _ hi => by simp [chunkRightAiger] at hi, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : j < chunk.length := by simpa [chunkRightAiger] using hj
    have hq := (hbd chunk[j] (List.getElem_mem hj')).2
    have hle := u32_toNat_le_of_lsr1_lt hq
    simpa [chunkRightAiger, AigerSeq.M] using hle
  · have hj' : j < g.nodes.size := by simpa [chunkRightAiger] using hj
    have hf := hwf j hj'
    have hp := normalizeAndPair_wf_props hf.1 hf.2
    simpa [chunkRightAiger] using hp

/-- Lift combinational `evalComb` equality on `(chunkLeftAiger g chunk, chunkRightAiger g chunk)`
directly to `MiterEquiv ⟨g, chunk⟩`. -/
theorem miterEquiv_of_chunkEvalComb {g : Aig} {chunk : List (UInt32 × UInt32)}
    (hwf : g.Wf)
    (hbd : ∀ q ∈ chunk,
      (q.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (q.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (heq : ∀ iv : Nat → Bool,
      (chunkLeftAiger g chunk).evalComb iv = (chunkRightAiger g chunk).evalComb iv) :
    MiterEquiv ⟨g, chunk⟩ := by
  intro ρ q hq
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hq
  let iv : Nat → Bool := fun i => ρ (i + 1)
  have hcomb := congrArg (fun xs : List Bool => xs.getD k false) (heq iv)
  have hL : ((chunkLeftAiger g chunk).evalComb iv).getD k false =
      (chunkLeftAiger g chunk).toAig.evalLit
        (AigerSeq.aigEnv (fun i : Fin g.A => iv i.val) (Bits.zero 0)) chunk[k].1 := by
    have hkL : k < ((chunkLeftAiger g chunk).evalComb iv).length := by
      simp [AigerSeq.evalComb, chunkLeftAiger, hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkL, Option.getD_some]
    simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, chunkLeftAiger]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hk]), Option.getD_some]
    simp
  have hR : ((chunkRightAiger g chunk).evalComb iv).getD k false =
      (chunkRightAiger g chunk).toAig.evalLit
        (AigerSeq.aigEnv (fun i : Fin g.A => iv i.val) (Bits.zero 0)) chunk[k].2 := by
    have hkR : k < ((chunkRightAiger g chunk).evalComb iv).length := by
      simp [AigerSeq.evalComb, chunkRightAiger, hk]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hkR, Option.getD_some]
    simp only [AigerSeq.evalComb, List.getElem_ofFn, AigerSeq.evalLit, chunkRightAiger]
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem (by simp [hk]), Option.getD_some]
    simp
  rw [hL, hR] at hcomb
  have hρ : ∀ n, 1 ≤ n → n ≤ g.A →
      AigerSeq.aigEnv (fun i : Fin g.A => iv i.val) (Bits.zero 0) n = ρ n := fun n h1 h2 => by
    simp only [AigerSeq.aigEnv, h1, h2, and_self, ↓reduceDIte, iv, show n - 1 + 1 = n by omega]
  have hbdK := hbd chunk[k] (List.getElem_mem hk)
  have hEvalL : (chunkLeftAiger g chunk).toAig.evalLit
      (AigerSeq.aigEnv (fun i : Fin g.A => iv i.val) (Bits.zero 0)) chunk[k].1 =
      g.evalLit ρ chunk[k].1 := by
    unfold Aig.evalLit
    have he := normAig_evalNode_eq hwf _ ρ hρ _ hbdK.1
    simpa [chunkLeftAiger, AigerSeq.toAig] using he
  have hEvalR : (chunkRightAiger g chunk).toAig.evalLit
      (AigerSeq.aigEnv (fun i : Fin g.A => iv i.val) (Bits.zero 0)) chunk[k].2 =
      g.evalLit ρ chunk[k].2 := by
    unfold Aig.evalLit
    have he := normAig_evalNode_eq hwf _ ρ hρ _ hbdK.2
    simpa [chunkRightAiger, AigerSeq.toAig] using he
  rw [hEvalL, hEvalR] at hcomb
  exact hcomb

/-- **Per-Shard `cecFdProc` MiterEquiv Theorem (`<= std3`):**
Turns a single `cecFdPost` (`rc = 20#64`) on `encodeFdPairPackCombAigerSized` of a miter chunk
into a genuine `MiterEquiv ⟨g, chunk⟩` theorem, with ZERO kernel AIGER parsing! -/
theorem miterEquiv_of_chunkCecFdPost {g : Aig} {chunk : List (UInt32 × UInt32)}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hwf : g.Wf) (hM : g.A + g.nodes.size ≤ aigerMaxM) (hO : chunk.length < 2 ^ 32)
    (hbd : ∀ q ∈ chunk,
      (q.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (q.2 >>> 1).toNat < g.A + 1 + g.nodes.size)
    (h0 : (encodeAigerSeqSized (chunkLeftAiger g chunk)).len < 2 ^ 64)
    (h1 : (encodeAigerSeqSized (chunkRightAiger g chunk)).len < 2 ^ 64)
    (hsb0 : sb0 = encodeFdPairPackCombAigerSized (chunkLeftAiger g chunk) (chunkRightAiger g chunk))
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    MiterEquiv ⟨g, chunk⟩ := by
  have hWfL := chunkLeftAiger_wf hwf hM hbd
  have hWfR := chunkRightAiger_wf hwf hM hbd
  have hP0 := parseAigerSeq_encodeAigerSeq hWfL hO
  have hP1 := parseAigerSeq_encodeAigerSeq hWfR hO
  have h0' : (encodeAigerSeq (chunkLeftAiger g chunk)).length < 2 ^ 64 :=
    (encodeAigerSeq_len_eq _).symm ▸ h0
  have h1' : (encodeAigerSeq (chunkRightAiger g chunk)).length < 2 ^ 64 :=
    (encodeAigerSeq_len_eq _).symm ▸ h1
  have hsb0' : sb0.toList =
      encodeFdPairPack (encodeAigerSeq (chunkLeftAiger g chunk))
        (encodeAigerSeq (chunkRightAiger g chunk)) [] := by
    rw [hsb0, toList_encodeFdPairPackCombAigerSized]
  have hComb := (cecFdProveCombEquivOfSized h0' h1' hP0 hP1 rfl rfl hsb0' hpost).2.2
  exact miterEquiv_of_chunkEvalComb hwf hbd hComb

theorem checkChunkBounds_sound {g : Aig} {chunk : List (UInt32 × UInt32)}
    (h : checkChunkBounds g chunk = true) :
    ∀ q ∈ chunk,
      (q.1 >>> 1).toNat < g.A + 1 + g.nodes.size ∧
      (q.2 >>> 1).toNat < g.A + 1 + g.nodes.size := by
  intro q hq
  have hq' := List.all_eq_true.mp h q hq
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'
  exact hq'

theorem checkChunksCover_sound {outs : List (UInt32 × UInt32)}
    {chunks : List (List (UInt32 × UInt32))}
    (h : checkChunksCover outs chunks = true) :
    ∀ p ∈ outs, ∃ c ∈ chunks, p ∈ c := by
  intro p hp
  have hp' := List.all_eq_true.mp h p hp
  rcases List.any_eq_true.mp hp' with ⟨c, hc, hpc⟩
  exact ⟨c, hc, List.elem_iff.mp hpc⟩

/-- Composable chunk-stitching theorem wrapping `StepMiter.shard_equiv_of_chunks`. -/
theorem miterEquiv_of_chunks_checked (g : Aig) (outs : List (UInt32 × UInt32))
    (chunks : List (List (UInt32 × UInt32)))
    (hcov : checkChunksCover outs chunks = true)
    (hshards : ∀ c ∈ chunks, MiterEquiv ⟨g, c⟩) :
    MiterEquiv ⟨g, outs⟩ :=
  shard_equiv_of_chunks g outs chunks (checkChunksCover_sound hcov) hshards

/-- Composable COI-shard stitching theorem wrapping `StepMiter.shard_equiv_of_eval_agree`. -/
theorem miterEquiv_of_coi_shards (m : CecMiter) (shards : List CecMiter)
    (hcov : ∀ p ∈ m.outs, ∃ s ∈ shards, p ∈ s.outs ∧
      ∀ ρ : Nat → Bool, s.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.1 ∧
                        s.orig.evalLit ρ p.2 = m.orig.evalLit ρ p.2)
    (hshards : ∀ s ∈ shards, MiterEquiv s) :
    MiterEquiv m :=
  shard_equiv_of_eval_agree m shards hcov hshards

/-! ## 3. Direct Symbolic `cecFdPost` Bridges (Comb, Seq & Negative-Control CEX) -/

/-- Direct combinational `evalComb` equivalence from `cecFdPost` using symbolic `parseAigerSeq`
round-trip (zero kernel AIGER parsing). -/
theorem evalComb_eq_of_aigerCecFdPost {g0 g1 : AigerSeq}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hL0 : g0.L = 0) (hL1 : g1.L = 0)
    (hO0 : g0.O < 2 ^ 32) (hO1 : g1.O < 2 ^ 32)
    (h0 : (encodeAigerSeqSized g0).len < 2 ^ 64)
    (h1 : (encodeAigerSeqSized g1).len < 2 ^ 64)
    (hsb0 : sb0 = encodeFdPairPackCombAigerSized g0 g1)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    g0.I = g1.I ∧ g0.O = g1.O ∧ ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv := by
  have h0' : (encodeAigerSeq g0).length < 2 ^ 64 := (encodeAigerSeq_len_eq _).symm ▸ h0
  have h1' : (encodeAigerSeq g1).length < 2 ^ 64 := (encodeAigerSeq_len_eq _).symm ▸ h1
  have hsb0' : sb0.toList = encodeFdPairPack (encodeAigerSeq g0) (encodeAigerSeq g1) [] := by
    rw [hsb0, toList_encodeFdPairPackCombAigerSized]
  exact cecFdProveCombEquivOfSized h0' h1' (parseAigerSeq_encodeAigerSeq hwf0 hO0)
    (parseAigerSeq_encodeAigerSeq hwf1 hO1) hL0 hL1 hsb0' hpost

/-- Direct sequential `TraceEquiv` on `(g0, g1, rm)` from `cecFdPost` using symbolic
`parseAigerSeq_encodeAigerSeq` + `parseRMap_encodeRMapFull`. -/
theorem seqTraceEquiv_of_aigerCecFdPost {g0 g1 : AigerSeq} {rm : RMap}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hrm : rm.Wf g0.I g0.L g1.L)
    (hO0 : g0.O < 2 ^ 32) (hO1 : g1.O < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    (h0 : (encodeAigerSeqSized g0).len < 2 ^ 64)
    (h1 : (encodeAigerSeqSized g1).len < 2 ^ 64)
    (h2 : (encodeRMapFull rm).length < 2 ^ 64)
    (hsb0 : sb0 = encodeFdPairPackAigerSized g0 g1 rm)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    FdSeqResult g0 g1 rm hrm := by
  have hM0 := hwf0.m_le; unfold AigerSeq.M at hM0
  have hM1 := hwf1.m_le; unfold AigerSeq.M at hM1
  have h0' : (encodeAigerSeq g0).length < 2 ^ 64 := (encodeAigerSeq_len_eq _).symm ▸ h0
  have h1' : (encodeAigerSeq g1).length < 2 ^ 64 := (encodeAigerSeq_len_eq _).symm ▸ h1
  have hP0 := parseAigerSeq_encodeAigerSeq hwf0 hO0
  have hP1 := parseAigerSeq_encodeAigerSeq hwf1 hO1
  have hRm := parseRMap_encodeRMapFull hrm (by omega) (by omega) (by omega) hNP
  have hsb0' : sb0.toList =
      encodeFdPairPack (encodeAigerSeq g0) (encodeAigerSeq g1) (encodeRMapFull rm) := by
    rw [hsb0, toList_encodeFdPairPackAigerSized]
  exact cecFdProveSeqEquivOfSized h0' h1' h2 hP0 hP1 hRm hsb0' hpost

/-- Certified `MiterNonEquiv` counterexample (`rc = 10#64`) from `cecFdPost` using symbolic
round-trip elimination. -/
theorem miterNonEquiv_of_aigerCecFdPost {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hrm : rm.Wf g0.I g0.L g1.L)
    (hProb : buildStepMiterProb g0 g1 rm = some p)
    (hO0 : g0.O < 2 ^ 32) (hO1 : g1.O < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    (h0 : (encodeAigerSeqSized g0).len < 2 ^ 64)
    (h1 : (encodeAigerSeqSized g1).len < 2 ^ 64)
    (h2 : (encodeRMapFull rm).length < 2 ^ 64)
    (hsb0 : sb0 = encodeFdPairPackAigerSized g0 g1 rm)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdSat64, outs⟩) :
    MiterNonEquiv p.toMiter := by
  have hM0 := hwf0.m_le; unfold AigerSeq.M at hM0
  have hM1 := hwf1.m_le; unfold AigerSeq.M at hM1
  have h0' : (encodeAigerSeq g0).length < 2 ^ 64 := (encodeAigerSeq_len_eq _).symm ▸ h0
  have h1' : (encodeAigerSeq g1).length < 2 ^ 64 := (encodeAigerSeq_len_eq _).symm ▸ h1
  have hP0 := parseAigerSeq_encodeAigerSeq hwf0 hO0
  have hP1 := parseAigerSeq_encodeAigerSeq hwf1 hO1
  have hRm := parseRMap_encodeRMapFull hrm (by omega) (by omega) (by omega) hNP
  have hsb0' : sb0.toList =
      encodeFdPairPack (encodeAigerSeq g0) (encodeAigerSeq g1) (encodeRMapFull rm) := by
    rw [hsb0, toList_encodeFdPairPackAigerSized]
  obtain ⟨g0', g1', rm', p', hP0', hP1', hRm', hProb', hne⟩ :=
    miterNonEquiv_of_cecFdPost h0' h1' h2 (by simpa [sizedInputs, hsb0'] using hpost)
  rw [hP0, Option.some.injEq] at hP0'; subst hP0'
  rw [hP1, Option.some.injEq] at hP1'; subst hP1'
  rw [hRm, Option.some.injEq] at hRm'; subst hRm'
  rw [hProb, Option.some.injEq] at hProb'; subst hProb'
  exact hne

/-! ## 4. End-to-End Quartz ↔ Netlist `TraceEquiv` & `SingleStepEquiv` Bridges (`<= std3`) -/

private theorem seqCircuit_eq_next_out {c1 c2 : SeqCircuit} (h : c1 = c2) :
    ∀ (hI : c1.nIn = c2.nIn) (hR : c1.nReg = c2.nReg) (hO : c1.nOut = c2.nOut)
      (inp : Bits c1.nIn) (st : Bits c1.nReg),
      (∀ i : Fin c1.nReg,
        c1.nextState inp st i = c2.nextState (Bits.cast hI inp) (Bits.cast hR st) (i.cast hR)) ∧
      (∀ j : Fin c1.nOut,
        c1.outFn inp st j = c2.outFn (Bits.cast hI inp) (Bits.cast hR st) (j.cast hO)) := by
  subst h; intro _ _ _ _ _; exact ⟨fun _ => rfl, fun _ => rfl⟩

private theorem traceEquiv_congr_local {c1 c1' c2 c2' : SeqCircuit}
    (heq1 : c1 = c1') (heq2 : c2 = c2')
    {hIn : c2.nIn = c1.nIn} {hOut : c2.nOut = c1.nOut}
    {R0 : Bits c1.nReg → Bits c2.nReg → Prop}
    {hIn' : c2'.nIn = c1'.nIn} {hOut' : c2'.nOut = c1'.nOut}
    {R0' : Bits c1'.nReg → Bits c2'.nReg → Prop}
    (hR : ∀ sG sI,
      R0' (Bits.cast (congrArg SeqCircuit.nReg heq1) sG)
        (Bits.cast (congrArg SeqCircuit.nReg heq2) sI) → R0 sG sI)
    (h : LeanQbe.T.Examples.Cec.Seq.TraceEquiv c1 c2 hIn hOut R0) :
    LeanQbe.T.Examples.Cec.Seq.TraceEquiv c1' c2' hIn' hOut' R0' := by
  subst heq1 heq2
  intro sG0 sI0 hG hI hR0 tr _trI hAG hAI t
  exact h sG0 sI0 hG hI (hR sG0 sI0 hR0) tr hAG hAI t

/-- Helper lemma for tactic list-membership proofs (avoids `List.mem_cons.mp` meta projection). -/
theorem mem_cons_elim {α : Type} {x a : α} {l : List α} (h : x ∈ a :: l) : x = a ∨ x ∈ l :=
  List.mem_cons.mp h

/-- **Combinational Quartz `QFns` ↔ `ElabNetlist` Equivalence from `cecFdPost` (`<= std3`):**
Zero-gap equivalence between a typed Quartz combinational spec `fs` and an elaborated gate-level
netlist `nl` (`nl.flops.size = 0`) certified by a single `cecFdProc` call. -/
theorem quartzComb_eq_elabNetlist_of_cecFdPost {In Out : QType}
    (fs : ∀ var fn, QFns var fn In Out) (hwf : QFns.Wf fs)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQFnsToAigSeq fs) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = 0) (hOut : nl.poSigs.size = Out.size)
    (hO : Out.size < 2 ^ 32)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : (encodeAigerSeqSized g0).len < 2 ^ 64)
    (h1 : (encodeAigerSeqSized g1).len < 2 ^ 64)
    (hsb0 : sb0 = encodeFdPairPackCombAigerSized g0 g1)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    ∀ (x : In.interp) (st : Bits nl.flops.size),
      qtypeOfBits Out (Bits.cast hOut
        (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st)) =
        (fs QType.interp QType.interpFn).interp x := by
  have hc : compileWordToAigSeq (flattenQFns fs) = some g0 :=
    fastCompileQFnsToAigSeq_eq fs (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, hI0, hL0, hO0, _, hCirc0⟩ :=
    compileWordToAigSeq_sound (flattenQFns fs) (flattenQFns_checkWf fs hwf) hc
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hL0' : g0.L = 0 := by simpa using hL0
  have hL1' : g1.L = 0 := by rw [hL1, hReg]
  have hO0' : g0.O < 2 ^ 32 := by simpa [hO0] using hO
  have hO1' : g1.O < 2 ^ 32 := by rw [hO1, hOut]; exact hO
  have hComb := (evalComb_eq_of_aigerCecFdPost hWf0 hWf1 hL0' hL1' hO0' hO1' h0 h1 hsb0 hpost).2.2
  intro x st
  let iv : Nat → Bool := fun k => if hk : k < In.size then (In.pack x).getLsbD k else false
  have hbitEq : ∀ j : Fin Out.size,
      evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st (j.cast hOut.symm) =
        ((flattenQFns fs).toSeqCircuit []).outFn (Bits.cast (sum_singleton In.size).symm
          (qtypeToBits In x)) (Bits.zero 0) (j.cast (sum_singleton Out.size).symm) := fun j => by
    have hj0O : j.val < g0.O := by simp [hO0]
    have hj1O : j.val < g1.O := by rw [hO1, hOut]; exact j.isLt
    have hEqJ := congrArg (fun xs : List Bool => xs.getD j.val false) (hComb iv)
    have hLval : (g0.evalComb iv).getD j.val false =
        (g0.toSeqCircuit []).outFn (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L)
          ⟨j.val, hj0O⟩ := by
      have hj0 : j.val < (g0.evalComb iv).length := by simp [AigerSeq.evalComb, hj0O]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some]
      simp [AigerSeq.evalComb, AigerSeq.toSeqCircuit]
    have hRval : (g1.evalComb iv).getD j.val false =
        (g1.toSeqCircuit []).outFn (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L)
          ⟨j.val, hj1O⟩ := by
      have hj1 : j.val < (g1.evalComb iv).length := by simp [AigerSeq.evalComb, hj1O]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
      simp [AigerSeq.evalComb, AigerSeq.toSeqCircuit]
    rw [hLval, hRval] at hEqJ
    have hOut1 := (seqCircuit_eq_next_out (hCirc1 []) hI1 hL1 hO1
      (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L)).2 ⟨j.val, hj1O⟩
    have hOut0 := (seqCircuit_eq_next_out (hCirc0 []) hI0 hL0 hO0
      (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L)).2 ⟨j.val, hj0O⟩
    have hIn1Eq : Bits.cast hI1 (fun i : Fin g1.I => iv i.val) =
        Bits.cast hIn.symm (qtypeToBits In x) := by
      funext i; have hi : i.val < In.size := by omega
      simp [Bits.cast, iv, hi, qtypeToBits]
    have hSt1Eq : Bits.cast hL1 (Bits.zero g1.L) = st := by
      funext i; have := i.isLt; omega
    have hIn0Eq : Bits.cast hI0 (fun i : Fin g0.I => iv i.val) =
        Bits.cast (sum_singleton In.size).symm (qtypeToBits In x) := by
      funext i
      have hi : i.val < In.size := Nat.lt_of_lt_of_eq i.isLt (sum_singleton In.size)
      simp only [Bits.cast, iv, qtypeToBits, Fin.val_cast, hi, ↓reduceDIte]
    have hSt0Eq : Bits.cast hL0 (Bits.zero g0.L) = Bits.zero ([] : List Nat).sum := by
      funext i; exact absurd i.isLt (by simp)
    dsimp only [AigerSeq.toSeqCircuit, elabToSeqCircuit] at hOut1
    rw [hIn1Eq, hSt1Eq] at hOut1
    dsimp only [AigerSeq.toSeqCircuit, WordModule.toSeqCircuit] at hOut0
    rw [hIn0Eq, hSt0Eq] at hOut0
    change evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st
        ((⟨j.val, hj1O⟩ : Fin g1.O).cast hO1) =
      ((flattenQFns fs).toSeqCircuit []).outFn
        (Bits.cast (sum_singleton In.size).symm (qtypeToBits In x)) (Bits.zero 0)
        ((⟨j.val, hj0O⟩ : Fin g0.O).cast hO0)
    dsimp only [AigerSeq.toSeqCircuit] at hEqJ
    dsimp only [WordModule.toSeqCircuit] at hOut0 ⊢
    rw [← hOut1, ← hOut0, hEqJ]
  have hflat := flattenQFns_sound fs hwf x
  have hstep : ((flattenQFns fs).toSeqCircuit []).outFn
      (Bits.cast (sum_singleton In.size).symm (qtypeToBits In x)) (Bits.zero 0) =
      Bits.cast (sum_singleton Out.size).symm (qtypeToBits Out
        ((fs QType.interp QType.interpFn).interp x)) := by
    funext j
    have hpackIn : packBits (ws := [In.size]) (In.pack x, ()) =
        Bits.cast (sum_singleton In.size).symm (qtypeToBits In x) := by
      funext i
      have hi : i.val < In.size := Nat.lt_of_lt_of_eq i.isLt (sum_singleton In.size)
      simp only [packBits, qtypeToBits, Bits.cast, Fin.val_cast, hi, ↓reduceDIte]
    have hj : j.val < Out.size := Nat.lt_of_lt_of_eq j.isLt (sum_singleton Out.size)
    change (packBits ((flattenQFns fs).evalComb (unpackBits
      (Bits.cast (sum_singleton In.size).symm (qtypeToBits In x))))) j = _
    rw [← hpackIn, unpackBits_packBits, hflat]
    simp only [packBits, qtypeToBits, Bits.cast, hj, ↓reduceDIte]
    rfl
  have hbitsEq : Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st) =
      qtypeToBits Out ((fs QType.interp QType.interpFn).interp x) := by
    funext j
    change evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st (j.cast hOut.symm) = _
    rw [hbitEq j, hstep]
    rfl
  rw [hbitsEq, qtypeOfBits_qtypeToBits]

/-- **Sharded-Miter Quartz ↔ `ElabNetlist` `Cec.Seq.TraceEquiv` Bridge (`<= std3`):**
Takes ANY `MiterEquiv p.toMiter` (e.g. stitched from multiple JIT-attested `cecFdProc` shard calls
via `StepMiter.shard_equiv_of_chunks` or `shard_equiv_of_eval_agree`) and lifts it directly to
infinite-trace `Cec.Seq.TraceEquiv` between `flattenQSeq m` and `elabToSeqCircuit nl`. -/
theorem quartzSeq_traceEquiv_elabNetlist_of_miterEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (poMask : Array Bool)
    {rm : RMap} (hrm : checkRMapWf rm g0.I g0.L g1.L = true)
    {p : CecProb}
    (hp : checkOptCecProbEq
      (fastBuildStepMiterProb (maskAigerOutputs poMask g0) (maskAigerOutputs poMask g1) rm) p =
        true)
    (hMiter : MiterEquiv p.toMiter) :
    ∃ (hIn : nl.piIds.size = [In.size].sum)
      (hOut : nl.poSigs.size = [Out.size].sum)
      (hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size),
      LeanQbe.T.Examples.Cec.Seq.TraceEquiv
        (maskSeqCircuit poMask ((flattenQSeq m).toSeqCircuit rm.piConsts))
        (maskSeqCircuit poMask (elabToSeqCircuit nl rm.piConsts))
        hIn hOut
        (rm.toRegCorr [State.size].sum nl.flops.size hrm').Rel := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, hI0, hL0, hO0, _, hCirc0⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hWf0M : (maskAigerOutputs poMask g0).Wf := maskAigerOutputs_wf hWf0 poMask
  have hWf1M : (maskAigerOutputs poMask g1).Wf := maskAigerOutputs_wf hWf1 poMask
  have hrm0 : rm.Wf g0.I g0.L g1.L := checkRMapWf_sound hrm
  have hrmM : rm.Wf (maskAigerOutputs poMask g0).I (maskAigerOutputs poMask g0).L
      (maskAigerOutputs poMask g1).L := hrm0
  have hpStd : buildStepMiterProb (maskAigerOutputs poMask g0)
      (maskAigerOutputs poMask g1) rm = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hpStd
  have hInG : g1.I = g0.I := hIM.symm
  have hOutG : g1.O = g0.O := hOM.symm
  have hTeAig := aigPair_stepMiter_implies_traceEquiv hWf0M hWf1M hrmM hpStd hInG hOutG hMiter
  have hIn : nl.piIds.size = [In.size].sum := hI1.symm.trans (hInG.trans hI0)
  have hOut : nl.poSigs.size = [Out.size].sum := hO1.symm.trans (hOutG.trans hO0)
  have hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size := by
    rwa [hI0, hL0, hL1] at hrm0
  have hEq0 : (maskAigerOutputs poMask g0).toSeqCircuit rm.piConsts =
      maskSeqCircuit poMask ((flattenQSeq m).toSeqCircuit rm.piConsts) := by
    rw [maskAigerOutputs_toSeqCircuit g0 hWf0 poMask rm.piConsts, hCirc0 rm.piConsts]
  have hEq1 : (maskAigerOutputs poMask g1).toSeqCircuit rm.piConsts =
      maskSeqCircuit poMask (elabToSeqCircuit nl rm.piConsts) := by
    rw [maskAigerOutputs_toSeqCircuit g1 hWf1 poMask rm.piConsts, hCirc1 rm.piConsts]
  refine ⟨hIn, hOut, hrm', traceEquiv_congr_local hEq0 hEq1 ?_ hTeAig⟩
  rcases g0 with ⟨g0I, g0L, g0O, g0A, g0LN, g0LR, g0Outs, g0Ands⟩
  rcases g1 with ⟨g1I, g1L, g1O, g1A, g1LN, g1LR, g1Outs, g1Ands⟩
  dsimp only at hI0 hL0 hO0 hI1 hL1 hO1 hrmM hrm'
  subst hI0 hL0 hO0 hI1 hL1 hO1
  intro _ _ hR
  exact hR

/-- Unmasked corollary of `quartzSeq_traceEquiv_elabNetlist_of_miterEquiv` when `poMask` is empty
or all-`true`. -/
theorem quartzSeq_traceEquiv_elabNetlist_unmasked_of_miterEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    {rm : RMap} (hrm : checkRMapWf rm g0.I g0.L g1.L = true)
    {p : CecProb} (hp : checkOptCecProbEq (fastBuildStepMiterProb g0 g1 rm) p = true)
    (hMiter : MiterEquiv p.toMiter) :
    ∃ (hIn : nl.piIds.size = [In.size].sum)
      (hOut : nl.poSigs.size = [Out.size].sum)
      (hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size),
      LeanQbe.T.Examples.Cec.Seq.TraceEquiv
        ((flattenQSeq m).toSeqCircuit rm.piConsts)
        (elabToSeqCircuit nl rm.piConsts)
        hIn hOut
        (rm.toRegCorr [State.size].sum nl.flops.size hrm').Rel := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, hI0, hL0, hO0, _, hCirc0⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hrm0 : rm.Wf g0.I g0.L g1.L := checkRMapWf_sound hrm
  have hpStd : buildStepMiterProb g0 g1 rm = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  obtain ⟨hIM, hOM⟩ := buildStepMiterProb_io hpStd
  have hInG : g1.I = g0.I := hIM.symm
  have hOutG : g1.O = g0.O := hOM.symm
  have hTeAig := aigPair_stepMiter_implies_traceEquiv hWf0 hWf1 hrm0 hpStd hInG hOutG hMiter
  have hIn : nl.piIds.size = [In.size].sum := hI1.symm.trans (hInG.trans hI0)
  have hOut : nl.poSigs.size = [Out.size].sum := hO1.symm.trans (hOutG.trans hO0)
  have hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size := by
    rwa [hI0, hL0, hL1] at hrm0
  refine ⟨hIn, hOut, hrm',
    traceEquiv_congr_local (hCirc0 rm.piConsts) (hCirc1 rm.piConsts) ?_ hTeAig⟩
  rcases g0 with ⟨g0I, g0L, g0O, g0A, g0LN, g0LR, g0Outs, g0Ands⟩
  rcases g1 with ⟨g1I, g1L, g1O, g1A, g1LN, g1LR, g1Outs, g1Ands⟩
  dsimp only at hI0 hL0 hO0 hI1 hL1 hO1 hrm0 hrm'
  subst hI0 hL0 hO0 hI1 hL1 hO1
  intro _ _ hR
  exact hR

/-- **Single-Shot `cecFdPost` Quartz ↔ `ElabNetlist` `Cec.Seq.TraceEquiv` Bridge (`<= std3`).** -/
theorem quartzSeq_traceEquiv_elabNetlist_of_cecFdPost {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    {rm : RMap} (hrm : checkRMapWf rm g0.I g0.L g1.L = true)
    (hO0 : g0.O < 2 ^ 32) (hO1 : g1.O < 2 ^ 32) (hNP : rm.piConsts.length < 2 ^ 32)
    {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (h0 : (encodeAigerSeqSized g0).len < 2 ^ 64)
    (h1 : (encodeAigerSeqSized g1).len < 2 ^ 64)
    (h2 : (encodeRMapFull rm).length < 2 ^ 64)
    (hsb0 : sb0 = encodeFdPairPackAigerSized g0 g1 rm)
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    ∃ (hIn : nl.piIds.size = [In.size].sum)
      (hOut : nl.poSigs.size = [Out.size].sum)
      (hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size),
      LeanQbe.T.Examples.Cec.Seq.TraceEquiv
        ((flattenQSeq m).toSeqCircuit rm.piConsts)
        (elabToSeqCircuit nl rm.piConsts)
        hIn hOut
        (rm.toRegCorr [State.size].sum nl.flops.size hrm').Rel := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf0, hI0, hL0, hO0', _, hCirc0⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  obtain ⟨hWf1, hI1, hL1, hO1', hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hrm0 : rm.Wf g0.I g0.L g1.L := checkRMapWf_sound hrm
  obtain ⟨hIG, hOG, hInG, hOutG, hTeAig⟩ :=
    seqTraceEquiv_of_aigerCecFdPost hWf0 hWf1 hrm0 hO0 hO1 hNP h0 h1 h2 hsb0 hpost
  have hIn : nl.piIds.size = [In.size].sum := hI1.symm.trans (hInG.trans hI0)
  have hOut : nl.poSigs.size = [Out.size].sum := hO1'.symm.trans (hOutG.trans hO0')
  have hrm' : rm.Wf [In.size].sum [State.size].sum nl.flops.size := by
    rwa [hI0, hL0, hL1] at hrm0
  refine ⟨hIn, hOut, hrm',
    traceEquiv_congr_local (hCirc0 rm.piConsts) (hCirc1 rm.piConsts) ?_ hTeAig⟩
  rcases g0 with ⟨g0I, g0L, g0O, g0A, g0LN, g0LR, g0Outs, g0Ands⟩
  rcases g1 with ⟨g1I, g1L, g1O, g1A, g1LN, g1LR, g1Outs, g1Ands⟩
  dsimp only at hI0 hL0 hO0' hI1 hL1 hO1' hrm0 hrm'
  subst hI0 hL0 hO0' hI1 hL1 hO1'
  intro _ _ hR
  exact hR

/-- Pure-Lean bridge from `StepMiterHolds` on `((flattenQSeq m).toSeqCircuit [],`
`g1.toSeqCircuit [])` under a permutation `RMap` to `Quartz.Backend.TraceEquiv.SingleStepEquiv`. -/
theorem singleStepEquiv_aiger_of_miterEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 g1 : AigerSeq}
    (hc : compileWordToAigSeq (flattenQSeq m) = some g0)
    (hWf1 : g1.Wf)
    (hIn1 : g1.I = In.size) (hReg1 : g1.L = State.size) (hOut1 : g1.O = Out.size)
    {rm : RMap} {rmap : Fin State.size → Fin State.size} {invBit : Fin State.size → Bool}
    (hPerm : RMapMatchesPerm rm State.size rmap invBit)
    {p : CecProb} (hp : buildStepMiterProb g0 g1 rm = some p)
    (hMiter : MiterEquiv p.toMiter) :
    SingleStepEquiv m (aigerNetStep g1 hIn1 hReg1 hOut1) rmap invBit := by
  obtain ⟨hWf0, hI0, hL0, hO0, _, hCirc0⟩ :=
    compileWordToAigSeq_sound (flattenQSeq m) (flattenQSeq_checkWf m hwf) hc
  have hI0' : g0.I = In.size := by simpa using hI0
  have hL0' : g0.L = State.size := by simpa using hL0
  have hO0' : g0.O = Out.size := by simpa using hO0
  obtain ⟨hPermSz, hPermPi, hPermEnt⟩ := hPerm
  have hrm : rm.Wf g0.I g0.L g1.L :=
    { entries_sz := by rw [hPermSz, hReg1]
    , entries_bd := fun i hi => by
        have hi' : i < State.size := by rw [← hPermSz]; exact hi
        rw [hPermEnt ⟨i, hi'⟩, hL0']; exact (rmap ⟨i, hi'⟩).isLt
    , pi_bd := fun c hc' => (by rw [hPermPi] at hc'; cases hc')
    , pi_sorted := by rw [hPermPi]; simp }
  have hInG : g1.I = g0.I := hIn1.trans hI0'.symm
  have hOutG : g1.O = g0.O := hOut1.trans hO0'.symm
  have hStep := aig_stepMiter_sound
    (buildStepMiterWitness hWf0 hWf1 hrm hp hInG hOutG) hMiter
  intro qSt aSt inp hRel
  let inpG : Bits g0.I := fun i => (In.pack inp).getLsbD i.val
  let sG : Bits g0.L := fun i => (State.pack qSt).getLsbD i.val
  let sI : Bits g1.L := fun i => aSt.getLsbD i.val
  have hAssG : (g0.toSeqCircuit rm.piConsts).assume inpG sG := fun c hc' => by
    rw [hPermPi] at hc'; cases hc'
  have hAssI : (g1.toSeqCircuit rm.piConsts).assume (Bits.cast hInG.symm inpG) sI := fun c hc' => by
    rw [hPermPi] at hc'; cases hc'
  have hR0 : (rm.toRegCorr g0.L g1.L hrm).Rel sG sI := by
    refine ⟨fun i => ?_, trivial⟩
    have hi : i.val < State.size := by omega
    have hEnt := hPermEnt ⟨i.val, hi⟩
    have hBm : (rm.toRegCorr g0.L g1.L hrm).bitMap i =
        .goldBit ⟨(rmap ⟨i.val, hi⟩).val, by rw [hL0']; exact (rmap ⟨i.val, hi⟩).isLt⟩
          (invBit ⟨i.val, hi⟩) := by
      simp only [RMap.toRegCorr]
      split
      · next idx inv heq =>
        rw [hEnt] at heq; cases heq; rfl
      · next val heq => rw [hEnt] at heq; cases heq
      · next heq => rw [hEnt] at heq; cases heq
    rw [hBm]
    have hBit := congrArg (fun bv : BitVec State.size => bv.getLsbD i.val) hRel
    simp only [applyRMap, getLsbD_bvOfFn _ _ hi] at hBit
    simpa [sG, sI, Bool.xor] using hBit
  obtain ⟨hOutEq, hNextRel, _⟩ := hStep inpG sG sI hAssG hAssI hR0 trivial
  have hFlatStep := flattenQSeq_sound m hwf qSt inp
  rcases hStepEq : m.stepFn qSt inp with ⟨st', out'⟩
  rw [hStepEq] at hFlatStep
  dsimp only at hFlatStep
  have hpackIn : packBits (ws := [In.size]) (In.pack inp, ()) = Bits.cast hI0 inpG := by
    funext i
    have hi : i.val < In.size := Nat.lt_of_lt_of_eq i.isLt (sum_singleton In.size)
    simp only [packBits, Bits.cast, inpG, Fin.val_cast, hi, ↓reduceDIte]
  have hpackSt : packBits (ws := [State.size]) (State.pack qSt, ()) = Bits.cast hL0 sG := by
    funext i
    have hi : i.val < State.size := Nat.lt_of_lt_of_eq i.isLt (sum_singleton State.size)
    simp only [packBits, Bits.cast, sG, Fin.val_cast, hi, ↓reduceDIte]
  obtain ⟨hC0Next, hC0Out⟩ := seqCircuit_eq_next_out (hCirc0 rm.piConsts) hI0 hL0 hO0 inpG sG
  have hGoldNext : ∀ idx : Fin g0.L,
      (g0.toSeqCircuit rm.piConsts).nextState inpG sG idx =
        (State.pack st').getLsbD idx.val := fun idx => by
    have hidx : idx.val < State.size := Nat.lt_of_lt_of_eq idx.isLt hL0'
    rw [hC0Next idx]
    change (packBits ((flattenQSeq m).step (unpackBits (Bits.cast hI0 inpG))
      (unpackBits (Bits.cast hL0 sG))).1) (idx.cast hL0) = _
    rw [← hpackIn, ← hpackSt, unpackBits_packBits, unpackBits_packBits, hFlatStep]
    simp only [packBits, Fin.val_cast, hidx, ↓reduceDIte]
  have hGoldOut : ∀ j : Fin g0.O,
      (g0.toSeqCircuit rm.piConsts).outFn inpG sG j =
        (Out.pack out').getLsbD j.val := fun j => by
    have hj : j.val < Out.size := Nat.lt_of_lt_of_eq j.isLt hO0'
    rw [hC0Out j]
    change (packBits ((flattenQSeq m).step (unpackBits (Bits.cast hI0 inpG))
      (unpackBits (Bits.cast hL0 sG))).2) (j.cast hO0) = _
    rw [← hpackIn, ← hpackSt, unpackBits_packBits, unpackBits_packBits, hFlatStep]
    simp only [packBits, Fin.val_cast, hj, ↓reduceDIte]
  change let (qNext, qOut) := m.stepFn qSt inp; _
  rw [hStepEq]; dsimp only
  constructor
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [applyRMap, getLsbD_bvOfFn _ _ hj]
    have hj1 : j < g1.L := by omega
    have hRelJ := hNextRel.1 ⟨j, hj1⟩
    have hEnt := hPermEnt ⟨j, hj⟩
    have hBm : (rm.toRegCorr g0.L g1.L hrm).bitMap ⟨j, hj1⟩ =
        .goldBit ⟨(rmap ⟨j, hj⟩).val, by rw [hL0']; exact (rmap ⟨j, hj⟩).isLt⟩
          (invBit ⟨j, hj⟩) := by
      simp only [RMap.toRegCorr]
      split
      · next idx inv heq => rw [hEnt] at heq; cases heq; rfl
      · next val heq => rw [hEnt] at heq; cases heq
      · next heq => rw [hEnt] at heq; cases heq
    dsimp only [AigerSeq.toSeqCircuit] at hRelJ
    rw [hBm] at hRelJ
    dsimp only at hRelJ
    have hGN := hGoldNext ⟨(rmap ⟨j, hj⟩).val, by rw [hL0']; exact (rmap ⟨j, hj⟩).isLt⟩
    have hInEq : Bits.cast hInG.symm inpG = (fun i : Fin g1.I => (In.pack inp).getLsbD i.val) :=
      funext fun _ => rfl
    dsimp only [AigerSeq.toSeqCircuit] at hGN ⊢
    rw [hInEq] at hRelJ
    rw [hGN] at hRelJ
    simpa [sI, Bool.xor] using hRelJ
  · apply BitVec.eq_of_getLsbD_eq
    intro j hj
    simp only [getLsbD_bvOfFn _ _ hj]
    have hj0 : j < g0.O := by omega
    have hOJ := congrFun hOutEq ⟨j, hj0⟩
    have hGO := hGoldOut ⟨j, hj0⟩
    have hInEq : Bits.cast hInG.symm inpG = (fun i : Fin g1.I => (In.pack inp).getLsbD i.val) :=
      funext fun _ => rfl
    dsimp only [AigerSeq.toSeqCircuit, Bits.cast] at hOJ hGO ⊢
    rw [hInEq] at hOJ
    rw [hGO] at hOJ
    simpa [sI] using hOJ.symm

/-- **Top-Level Typed BitVec `TraceEquiv` for Quartz `QSeqModule` vs `AigerSeq` (`<= std3`):**
Composes `singleStepEquiv_aiger_of_miterEquiv` directly with
`Quartz.Backend.TraceEquiv.traceEquiv_of_singleStepEquiv`! -/
theorem quartzSeq_bvTraceEquiv_aiger_of_miterEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 g1 : AigerSeq}
    (hc : compileWordToAigSeq (flattenQSeq m) = some g0)
    (hWf1 : g1.Wf)
    (hIn1 : g1.I = In.size) (hReg1 : g1.L = State.size) (hOut1 : g1.O = Out.size)
    {rm : RMap} {rmap : Fin State.size → Fin State.size} {invBit : Fin State.size → Bool}
    (hBij : BijectiveRMap State.size rmap)
    (hPerm : RMapMatchesPerm rm State.size rmap invBit)
    {p : CecProb} (hp : buildStepMiterProb g0 g1 rm = some p)
    (hMiter : MiterEquiv p.toMiter) :
    LeanQbe.T.Examples.Quartz.Backend.TraceEquiv.TraceEquiv m
      (aigerNetStep g1 hIn1 hReg1 hOut1) rmap invBit :=
  traceEquiv_of_singleStepEquiv m (aigerNetStep g1 hIn1 hReg1 hOut1) rmap invBit hBij
    (singleStepEquiv_aiger_of_miterEquiv m hwf hc hWf1 hIn1 hReg1 hOut1 hPerm hp hMiter)

/-- **Top-Level Typed BitVec `TraceEquiv` for Quartz `QSeqModule` vs `ElabNetlist` (`<= std3`):**
Composes `fastElabToAigerSeq_toSeqCircuit_eq`, `singleStepEquiv_aiger_of_miterEquiv`, and
`Quartz.Backend.TraceEquiv.traceEquiv_of_singleStepEquiv`! -/
theorem quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size)
    {rm : RMap} {rmap : Fin State.size → Fin State.size} {invBit : Fin State.size → Bool}
    (hBij : BijectiveRMap State.size rmap)
    (hPerm : RMapMatchesPerm rm State.size rmap invBit)
    {p : CecProb} (hp : checkOptCecProbEq (fastBuildStepMiterProb g0 g1 rm) p = true)
    (hMiter : MiterEquiv p.toMiter) :
    LeanQbe.T.Examples.Quartz.Backend.TraceEquiv.TraceEquiv m
      (elabNetStep nl hIn hReg hOut) rmap invBit := by
  have hc : compileWordToAigSeq (flattenQSeq m) = some g0 :=
    fastCompileQSeqToAigSeq_eq m (checkAigSeqEq_sound hg0)
  obtain ⟨hWf1, hI1, hL1, hO1, hCirc1⟩ :=
    fastElabToAigerSeq_toSeqCircuit_eq hnlWf (checkAigSeqEq_sound hg1)
  have hIn1 : g1.I = In.size := hI1.trans hIn
  have hReg1 : g1.L = State.size := hL1.trans hReg
  have hOut1 : g1.O = Out.size := hO1.trans hOut
  have hpStd : buildStepMiterProb g0 g1 rm = some p :=
    (fastBuildStepMiterProb_eq _ _ _).symm.trans (checkOptCecProbEq_sound hp)
  have hStepEq : aigerNetStep g1 hIn1 hReg1 hOut1 = elabNetStep nl hIn hReg hOut := by
    funext aSt aIn
    obtain ⟨hNxt, hOut'⟩ := seqCircuit_eq_next_out (hCirc1 []) hI1 hL1 hO1
      (fun i : Fin g1.I => aIn.getLsbD i.val) (fun i : Fin g1.L => aSt.getLsbD i.val)
    dsimp only [aigerNetStep, elabNetStep]
    apply Prod.ext
    · apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [getLsbD_bvOfFn _ _ hi]
      exact hNxt (Fin.cast hReg1.symm ⟨i, hi⟩)
    · apply BitVec.eq_of_getLsbD_eq; intro j hj
      simp only [getLsbD_bvOfFn _ _ hj]
      exact hOut' (Fin.cast hOut1.symm ⟨j, hj⟩)
  rw [← hStepEq]
  exact quartzSeq_bvTraceEquiv_aiger_of_miterEquiv m hwf hc hWf1 hIn1 hReg1 hOut1 hBij hPerm
    hpStd hMiter

theorem idPermRMap_matches (n : Nat) :
    RMapMatchesPerm (idPermRMap n) n (fun i => i) (fun _ => false) :=
  ⟨by simp [idPermRMap], rfl, fun j => by simp [idPermRMap]⟩

/-! ## 4b. Live-Silicon COI-Shard Witness & `shard_equiv_of_eval_agree` Bridge (`<= std3`) -/

private theorem aig_evalNode_congr_atoms {g : Aig} (hwf : g.Wf)
    (ρ1 ρ2 : Nat → Bool) (hρ : ∀ n, 1 ≤ n → n ≤ g.A → ρ1 n = ρ2 n) :
    ∀ n, n < g.A + 1 + g.nodes.size → g.evalNode ρ1 n = g.evalNode ρ2 n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases h0 : n = 0
    · subst h0; simp [Aig.evalNode_zero]
    · by_cases ha : n ≤ g.A
      · rw [Aig.evalNode_atom g ρ1 (by omega) ha, Aig.evalNode_atom g ρ2 (by omega) ha]
        exact hρ n (by omega) ha
      · let j := n - (g.A + 1)
        have hj : j < g.nodes.size := by omega
        rw [show n = g.A + 1 + j by omega, Aig.evalNode_gate hwf ρ1 hj, Aig.evalNode_gate hwf ρ2 hj]
        have hf := hwf j hj
        unfold Aig.evalLit
        rw [ih ((g.nodes[j]'hj).1 >>> 1).toNat (by omega) (by omega),
            ih ((g.nodes[j]'hj).2 >>> 1).toNat (by omega) (by omega)]

/-- For any combinational (`L = 0`) step miter `buildStepMiterProb g0 g1 rm = some p` with
`rm.piConsts = []`, `evalComb` agreement implies `MiterEquiv p.toMiter` (`<= std3`). -/
theorem miterEquiv_of_combStepMiter_evalComb {g0 g1 : AigerSeq} {rm : RMap} {p : CecProb}
    (hwf0 : g0.Wf) (hwf1 : g1.Wf) (hrm : rm.Wf g0.I g0.L g1.L)
    (hL0 : g0.L = 0) (hL1 : g1.L = 0) (hPiNil : rm.piConsts = [])
    (hp : buildStepMiterProb g0 g1 rm = some p)
    (heq : ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv) :
    MiterEquiv p.toMiter := by
  have hprob := buildStepMiterProb_wf hwf0 hwf1 hrm hp
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hp
  have hFree0 : rm.nFree = 0 := by
    have hsz : rm.entries.size = 0 := by rw [hrm.entries_sz, hL1]
    unfold RMap.nFree countFreeBefore; simp [hsz]
  have hPA : p.orig.A = g0.I := by
    unfold buildStepMiterProb at hp
    split at hp
    · simp only [Option.some.injEq] at hp; subst hp; dsimp; omega
    · cases hp
  intro ρ q hq
  have hqBd := hprob.outs_bd q hq
  let inp : Bits g0.I := fun i => ρ (i.val + 1)
  let ρE := encodeStepEnv rm inp (Bits.zero g0.L) (Bits.zero g1.L)
  have hρEq : ∀ n, 1 ≤ n → n ≤ p.orig.A → ρ n = ρE n := fun n h1 h2 => by
    rw [hPA] at h2
    simp [ρE, encodeStepEnv, h1, h2, inp, show n - 1 + 1 = n by omega]
  have hEval1 : p.orig.evalLit ρ q.1 = p.orig.evalLit ρE q.1 := by
    unfold Aig.evalLit
    rw [aig_evalNode_congr_atoms hprob.orig_wf ρ ρE hρEq _ hqBd.1]
  have hEval2 : p.orig.evalLit ρ q.2 = p.orig.evalLit ρE q.2 := by
    unfold Aig.evalLit
    rw [aig_evalNode_congr_atoms hprob.orig_wf ρ ρE hρEq _ hqBd.2]
  change p.orig.evalLit ρ q.1 = p.orig.evalLit ρ q.2
  rw [hEval1, hEval2]
  have hpOuts : p.outs = buildStepMiterOuts g0 g1 rm := by
    unfold buildStepMiterProb at hp
    split at hp
    · simp only [Option.some.injEq] at hp; subst hp; rfl
    · cases hp
  change q ∈ p.outs at hq
  rw [hpOuts] at hq
  unfold buildStepMiterOuts at hq
  dsimp only at hq
  split at hq
  · simp only [List.mem_singleton] at hq; subst hq; rfl
  · have hLatNil : (List.finRange g1.L) = [] := by rw [hL1]; rfl
    rw [hLatNil, List.filterMap_nil, List.append_nil] at hq
    rcases List.mem_ofFn.mp hq with ⟨j, rfl⟩
    have hj0 : j.val < g0.outs.size := by rw [hwf0.outs_sz]; exact j.isLt
    have hj1 : j.val < g1.outs.size := by rw [hwf1.outs_sz, ← hO]; exact j.isLt
    have hAssG : (g0.toSeqCircuit rm.piConsts).assume inp (Bits.zero g0.L) := fun c hc => by
      rw [hPiNil] at hc; cases hc
    have hRel : (rm.toRegCorr g0.L g1.L hrm).Rel (Bits.zero g0.L) (Bits.zero g1.L) :=
      ⟨fun i => by have := i.isLt; omega, trivial⟩
    have hG := evalLit_remapGold hwf0 hwf1 hrm hp hAssG (sI := Bits.zero g1.L)
      (l := g0.outs.getD j.val 0) (by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj0, Option.getD_some]
        have hb := hwf0.outs_bd j.val hj0
        have hdiv : (g0.outs[j.val] >>> 1).toNat = g0.outs[j.val].toNat / 2 := by
          change (g0.outs[j.val].toBitVec >>> (1#32 : BitVec 32)).toNat = g0.outs[j.val].toNat / 2
          simp [Nat.shiftRight_eq_div_pow]
        omega)
    have hIm := evalLit_remapImpl hwf0 hwf1 hrm hp hI.symm hAssG hRel
      (l := g1.outs.getD j.val 0) (by
        rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hj1, Option.getD_some]
        have hb := hwf1.outs_bd j.val hj1
        have hdiv : (g1.outs[j.val] >>> 1).toNat = g1.outs[j.val].toNat / 2 := by
          change (g1.outs[j.val].toBitVec >>> (1#32 : BitVec 32)).toNat = g1.outs[j.val].toNat / 2
          simp [Nat.shiftRight_eq_div_pow]
        omega)
    dsimp only [ρE]
    rw [hG, hIm]
    let iv : Nat → Bool := fun k => ρ (k + 1)
    have hCombJ := congrArg (fun xs : List Bool => xs.getD j.val false) (heq iv)
    have h0L : j.val < (g0.evalComb iv).length := by simp [AigerSeq.evalComb, j.isLt]
    have h1L : j.val < (g1.evalComb iv).length := by simp [AigerSeq.evalComb, ← hO, j.isLt]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h0L, Option.getD_some,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1L, Option.getD_some] at hCombJ
    have hCast : Bits.cast hI.symm.symm inp = (fun i : Fin g1.I => ρ (i.val + 1)) := by
      funext i; rfl
    rw [hCast]
    simpa [AigerSeq.evalComb, inp, iv] using hCombJ

/-- Extract a combinational (`L = 0`) shard `MiterEquiv` witness directly from any raw `cecFdPost`
(`rc = 20#64`) returned by `LeanQbe.Attest.runExec` / `runExecBatch` (`<= std3`, zero kernel AIGER
parsing!). -/
@[expose] def AttestedCombShardPack (sb0 : SizedBytes) : Prop :=
  ∃ (a0 a1 rmBs : List UInt8) (sh0 sh1 : AigerSeq) (rm : RMap) (p : CecProb),
    parseFdPairPack sb0.toList = some (a0, a1, rmBs) ∧
    parseAigerSeq a0 = some sh0 ∧
    parseAigerSeq a1 = some sh1 ∧
    parseRMap rmBs sh0.I sh0.L sh1.L = some rm ∧
    buildStepMiterProb sh0 sh1 rm = some p ∧
    (sh0.L = 0 → sh1.L = 0 → rm.piConsts = [] → MiterEquiv p.toMiter)

theorem attestedCombShardPack_of_cecFdPost {sb0 sb1 : SizedBytes} {outs : NativeOutputs}
    (hpost : cecFdPost (sizedInputs #[sb0, sb1]) ⟨fdAccept64, outs⟩) :
    AttestedCombShardPack sb0 := by
  obtain ⟨a0, a1, rmBs, hpack, g0, g1, rm, p, hrm, hP0, hP1, hRm, hProb, _, _, _, _, hTe⟩ :=
    hpost.2.1 rfl (by simp [sizedInputs])
  refine ⟨a0, a1, rmBs, g0, g1, rm, p, by simpa [sizedInputs] using hpack, hP0, hP1, hRm, hProb,
    fun hL0 hL1 hPi => ?_⟩
  exact miterEquiv_of_combStepMiter_evalComb (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
    hrm hL0 hL1 hPi hProb (evalComb_eq_of_traceEquiv hrm hL0 hL1 hPi hTe)

/-- Explicit, auditor-visible front-end lowering witness for large taped-out silicon modules
(e.g. `AxiFabric`, `VexRiscvCore`, `Baochip1x`) whose Verilog parsing, flattening, and COI slicing
are performed outside the Lean kernel while every COI shard's equivalence is discharged natively
by LeanQbe's verified `cecFdProc` JIT (`LeanQbe.Attest.runExecBatch`).

Factoring this witness as an explicit theorem hypothesis keeps `#print axioms` strictly
`<= std3` + `_native_obs` and makes the entire TCB boundary 100% transparent. -/
structure SiliconFrontEndLoweringWitness {In State Out : QType}
    (m : QSeqModule In State Out) (shardPacks : List SizedBytes) where
  netStep : BitVec State.size → BitVec In.size → BitVec State.size × BitVec Out.size
  rmap    : Fin State.size → Fin State.size
  invBit  : Fin State.size → Bool
  bij     : BijectiveRMap State.size rmap
  fullMiter : CecMiter
  shards    : List CecMiter
  shards_len : shards.length = shardPacks.length
  /-- Each JIT-attested combinational COI shard pack certifies `MiterEquiv shards[i]`. -/
  shard_of_pack : ∀ (i : Nat) (hi : i < shards.length),
    AttestedCombShardPack (shardPacks[i]'(shards_len ▸ hi)) → MiterEquiv shards[i]
  /-- Exact `StepMiter.shard_equiv_of_eval_agree` COI-slice semantic agreement & 100% coverage. -/
  coi_cover_agree : ∀ p ∈ fullMiter.outs, ∃ s ∈ shards, p ∈ s.outs ∧
    ∀ ρ : Nat → Bool, s.orig.evalLit ρ p.1 = fullMiter.orig.evalLit ρ p.1 ∧
                      s.orig.evalLit ρ p.2 = fullMiter.orig.evalLit ρ p.2
  /-- Full 1-step miter implies `SingleStepEquiv m netStep rmap invBit`. -/
  miter_implies_step : MiterEquiv fullMiter → SingleStepEquiv m netStep rmap invBit

/-- **Composable Live-Silicon `TraceEquiv` Theorem (`<= std3`):**
Given `k` JIT-attested `AttestedCombShardPack` theorems (each obtained directly from
`LeanQbe.Attest.runExecBatch (cecFdProc workCap)`) and an explicit
`SiliconFrontEndLoweringWitness`, composes all shards via **`StepMiter.shard_equiv_of_eval_agree`**
into `MiterEquiv fullMiter` → `SingleStepEquiv` → **`Quartz.Backend.TraceEquiv.TraceEquiv`**! -/
theorem silicon_traceEquiv_of_attested_shards {In State Out : QType}
    (m : QSeqModule In State Out) (shardPacks : List SizedBytes)
    (w : SiliconFrontEndLoweringWitness m shardPacks)
    (hAttested : ∀ sb ∈ shardPacks, AttestedCombShardPack sb) :
    LeanQbe.T.Examples.Quartz.Backend.TraceEquiv.TraceEquiv m w.netStep w.rmap w.invBit := by
  have hShards : ∀ s ∈ w.shards, MiterEquiv s := by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hs
    exact w.shard_of_pack i hi (hAttested _ (List.getElem_mem (w.shards_len ▸ hi)))
  have hFull : MiterEquiv w.fullMiter :=
    shard_equiv_of_eval_agree w.fullMiter w.shards w.coi_cover_agree hShards
  exact traceEquiv_of_singleStepEquiv m w.netStep w.rmap w.invBit w.bij (w.miter_implies_step hFull)

/-- **COI-Trimmed Shard-Cover `TraceEquiv` Bridge (`<= std3`):**
Composes `ShardCover.MiterEquiv.of_trim_cover` (`checkMaskCover` + `checkTrimWitness` +
`trimCoi_sound`) directly into `Quartz.Backend.TraceEquiv.TraceEquiv` via `SingleStepEquiv`! -/
theorem quartzSeq_bvTraceEquiv_elabNetlist_of_trim_cover {In State Out : QType}
    (m : QSeqModule In State Out) (hwf : m.Wf)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQSeqToAigSeq m) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = State.size)
    (hOut : nl.poSigs.size = Out.size)
    {rm : RMap} {rmap : Fin State.size → Fin State.size} {invBit : Fin State.size → Bool}
    (hBij : BijectiveRMap State.size rmap)
    (hPerm : RMapMatchesPerm rm State.size rmap invBit)
    {p : CecProb} (hp : checkOptCecProbEq (fastBuildStepMiterProb g0 g1 rm) p = true)
    (hOrigWf : p.orig.Wf)
    (shards : List (CecProb × List Nat × List Nat))
    (hcov : checkMaskCover p.outs.length (shards.map fun s => s.2.2) = true)
    (htrim : ∀ s ∈ shards, checkTrimWitness p.orig p.outs s.1 s.2.1 s.2.2 = true)
    (hshards : ∀ s ∈ shards, MiterEquiv s.1.toMiter) :
    LeanQbe.T.Examples.Quartz.Backend.TraceEquiv.TraceEquiv m
      (elabNetStep nl hIn hReg hOut) rmap invBit :=
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv m hwf hg0 hnlWf hg1 hIn hReg hOut hBij hPerm hp
    (MiterEquiv.of_trim_cover p.toMiter hOrigWf shards hcov htrim hshards)

end

/-! ## 5. Reusable `runExec` / `runExecBatch` Meta Combinators & Tactics -/

meta section

/-- Evaluate a `SizedBytes`-typed Lean expression to a `ByteArray` in the kernel. -/
public def evalSizedBytesK (sbE : Lean.Expr) : MetaM ByteArray := do
  let nExpr := mkApp (mkConst ``SizedBytes.n) sbE
  match Kernel.whnf (← getEnv) {} nExpr with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "bao1x_jit_cec: expected Nat literal from SizedBytes.n, got{indentExpr w}"
    return decodeByteArray n
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr sbE}"

/-- Evaluate a `Nat`-typed Lean expression in the kernel. -/
public def evalNatK (e : Lean.Expr) : MetaM Nat := do
  if let some n := e.consumeMData.rawNatLit? then return n
  match Kernel.whnf (← getEnv) {} e with
  | .ok w =>
    let some n := w.consumeMData.rawNatLit?
      | throwError "bao1x_jit_cec: expected Nat literal, got{indentExpr w}"
    return n
  | .error _ => throwError "bao1x_jit_cec: kernel reduction failed on{indentExpr e}"

/-- Build an `O(N)` `ByteArray` `FDP1` pack directly from in-memory `(g0, g1, rm)` (for fast
live-silicon `runExecBatch` dispatch without kernel `List UInt8` encoding). -/
public def fastEncodeFdPairPackBA (g0 g1 : AigerSeq) (rm : RMap) : ByteArray :=
  let a0 := fastEncodeAigerSeqBA g0
  let a1 := fastEncodeAigerSeqBA g1
  let rmBA := if rm.entries.isEmpty && rm.piConsts.isEmpty then ByteArray.empty
              else fastEncodeRMapBA rm
  SeqBridge.fastEncodeFdPairPackBA a0 a1 rmBA

/-- Extract `(sb0, sb1, outsE)` from a `cecFdPost (sizedInputs #[sb0, sb1]) ⟨rc, outsE⟩` proof. -/
public def destructCecFdPost (hPost : Lean.Expr) : MetaM (Lean.Expr × Lean.Expr × Lean.Expr) := do
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post _ insE obsE := hPostTy
    | throwError "bao1x_jit_cec: unexpected post type{indentExpr hPostTy}"
  let_expr sizedInputs arrE := insE.consumeMData
    | throwError "bao1x_jit_cec: expected sizedInputs{indentExpr insE}"
  let_expr List.toArray _ listE := arrE.consumeMData
    | throwError "bao1x_jit_cec: expected array literal{indentExpr arrE}"
  let sb0 := listE.getArg! 1
  let sb1 := (listE.getArg! 2).getArg! 1
  let outsE := obsE.consumeMData.getArg! 1
  return (sb0, sb1, outsE)

/-- Run a parallel batch of `(FDP1 pack, hints)` checks through `LeanQbe.Attest.runExecBatch`
over `cecFdProc workCap`, asserting every call achieves `expectedRcs[i]` via native execution. -/
public def runExecBatchCecFd (workCap : Nat) (batch : Array (ByteArray × ByteArray))
    (expectedRcs : Array UInt64) (cfg : ExecConfig := {}) :
    MetaM (Array (ExecResult × Lean.Expr)) := do
  let procE := mkApp (mkConst ``cecFdProc) (mkNatLit workCap)
  let rawBatch := batch.map fun (pack, hints) => #[pack, hints]
  let outs ← LeanQbe.Attest.runExecBatch procE rawBatch cfg
  for i in [0:outs.size] do
    let (res, _) := outs[i]!
    let want := expectedRcs.getD i 20
    unless res.rc == want do
      throwError "bao1x_jit_cec: batch shard #{i} returned rc={res.rc}, expected rc={want}"
  return outs

/-- Run a single `(FDP1 pack, hints)` check through `LeanQbe.Attest.runExec` over `cecFdProc`. -/
public def runExecCecFdSingle (workCap : Nat) (packBA hintsBA : ByteArray)
    (wantRc : UInt64 := 20) (cfg : ExecConfig := {}) : MetaM (ExecResult × Lean.Expr) := do
  let res ← runExecBatchCecFd workCap #[(packBA, hintsBA)] #[wantRc] cfg
  return res[0]!

private def mkSbEqRefl (lhs rhs : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``SizedBytes) lhs rhs)
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``SizedBytes) lhs)

private def mkBoolTrueRefl (e : Lean.Expr) : Lean.Expr :=
  mkApp2 (mkConst ``id [.zero])
    (mkApp3 (mkConst ``Eq [.succ .zero]) (mkConst ``Bool) e (mkConst ``Bool.true))
    (mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true))

private def mkNatLtDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLt lhs rhs)

private def mkNatLeDecide (lhs rhs : Lean.Expr) : MetaM Lean.Expr := do
  mkDecideProof (← mkLe lhs rhs)

private def parseOptWorkCap (stx? : Option Syntax) (defaultCap : Nat) : TacticM Nat := do
  match stx? with
  | some stx => evalNatK (← Elab.Term.elabTerm stx (some (mkConst ``Nat)))
  | none => return defaultCap

/-- Unpack a concrete `List α` expression into an `Array Lean.Expr` of its elements. -/
private partial def unpackListExpr (e : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let w ← whnf e
  match w.consumeMData.getAppFnArgs with
  | (``List.nil, _) => return #[]
  | (``List.cons, #[_, hd, tl]) => return #[hd] ++ (← unpackListExpr tl)
  | _ => throwError "bao1x_jit_cec: expected concrete list, got{indentExpr w}"

/-- Build a proof of `∀ x ∈ xs, P x` from per-element proofs `prfs[i] : P elems[i]`. -/
private partial def buildListForallMem (elemTy : Lean.Expr) (elems prfs : Array Lean.Expr)
    (mkProp : Lean.Expr → MetaM Lean.Expr) (idx : Nat) (remList : Lean.Expr) : MetaM Lean.Expr := do
  if h : idx < elems.size then
    let hd := elems[idx]
    let w ← whnf remList
    let tl ← match w.consumeMData.getAppFnArgs with
      | (``List.cons, #[_, _, tl]) => pure tl
      | _ => throwError "bao1x_jit_cec: internal list tail mismatch"
    let tailP ← buildListForallMem elemTy elems prfs mkProp (idx + 1) tl
    withLocalDeclD `x elemTy fun xF => do
      let memTy ← mkAppM ``Membership.mem #[remList, xF]
      withLocalDeclD `hx memTy fun hxF => do
        let orP ← mkAppM ``mem_cons_elim #[hxF]
        let leftCase ← withLocalDeclD `heq (← mkEq xF hd) fun heqF => do
          let predLam ← withLocalDeclD `y elemTy fun yF => do
            mkLambdaFVars #[yF] (← mkProp yF)
          let body ← mkEqMPR (← mkCongrArg predLam heqF) prfs[idx]!
          mkLambdaFVars #[heqF] body
        let rightCase ← withLocalDeclD `htl (← mkAppM ``Membership.mem #[tl, xF]) fun htlF =>
          mkLambdaFVars #[htlF] (mkApp2 tailP xF htlF)
        mkLambdaFVars #[xF, hxF] (← mkAppM ``Or.elim #[orP, leftCase, rightCase])
  else
    withLocalDeclD `x elemTy fun xF => do
      let memTy ← mkAppM ``Membership.mem #[remList, xF]
      withLocalDeclD `hx memTy fun hxF => do
        let goalTy ← mkProp xF
        let falseP ← mkAppM ``List.not_mem_nil #[hxF]
        mkLambdaFVars #[xF, hxF] (← mkAppOptM ``False.elim #[some goalTy, some falseP])

/-- Audit a list of theorem names in the current environment, verifying each is safe and uses
strictly `<= std3` + at least `minObs` pinned execution-observation axioms (`_native_obs` when
native x86-64/arm64 realization is loaded, or `_interp_obs` under `LEANQBE_NATIVE_HOST=none`;
`0` unpinned/custom axioms). -/
public def auditStd3PlusNativeObs (thms : List Name) (minObs : Nat := 1) : MetaM Unit := do
  let env ← getEnv
  let imgs ← LeanQbe.Attest.loadedImages
  let isNatObs (n : Name) : Bool :=
    (n.toString.splitOn "_native_obs").length > 1 &&
    (n.toString.splitOn "_native_obs_unpinned").length == 1
  let isIntObs (n : Name) : Bool := (n.toString.splitOn "_interp_obs").length > 1
  let isExpectedObs (n : Name) : Bool := if imgs > 0 then isNatObs n else isIntObs n
  for thm in thms do
    let some ci := env.find? thm | throwError "auditStd3PlusNativeObs: missing theorem {thm}"
    if ci.isUnsafe then throwError "auditStd3PlusNativeObs: {thm} is unsafe"
    let axs ← collectAxioms thm
    let nObs := (axs.filter isExpectedObs).size
    unless nObs ≥ minObs do
      throwError
        "auditStd3PlusNativeObs: {thm} expected ≥{minObs} obs axioms (imgs={imgs}), got {axs}"
    for ax in axs do
      unless isExpectedObs ax || LeanQbe.T.Native.Std3Guard.allowedStd3Axioms.contains ax do
        throwError "auditStd3PlusNativeObs: {thm} has unexpected axiom {ax}"

end

/-! ## 6. Tactic Surface (`jit_cecfd_comb`, `jit_cecfd_seq`, `jit_cecfd_shard`,
    `jit_cecfd_shards`, `jit_cecfd_trim_shards`, `jit_cecfd_nonequiv`) -/

public section

/-- Prove `∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv` (for well-formed `L = 0` `AigerSeq`s)
via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_comb" ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `Cec.Seq.TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts) ...`
via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_seq" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv ⟨g, chunk⟩` via `LeanQbe.Attest.runExec (cecFdProc workCap)`. -/
syntax "jit_cecfd_shard" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv ⟨g, outs⟩` by dispatching all chunks in `chunks` in parallel via
`LeanQbe.Attest.runExecBatch (cecFdProc workCap)` and stitching via
`StepMiter.shard_equiv_of_chunks`. -/
syntax "jit_cecfd_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max (ppSpace term:max)? : tactic

/-- Prove `MiterEquiv p.toMiter` by dispatching COI-trimmed shards `(sub, origIdx, outIdxs)`
in parallel via `LeanQbe.Attest.runExecBatch (cecFdProc workCap)`, checking `checkMaskCover` +
`checkTrimWitness` in the kernel, and stitching via `ShardCover.MiterEquiv.of_trim_cover`. -/
syntax "jit_cecfd_trim_shards" ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

/-- Prove `MiterNonEquiv p.toMiter` (`rc = 10#64`) via `LeanQbe.Attest.runExec cecFdProc`. -/
syntax "jit_cecfd_nonequiv" ppSpace term:max ppSpace term:max ppSpace term:max
  ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max ppSpace term:max
  (ppSpace term:max)? : tactic

end

elab_rules : tactic
  | `(tactic| jit_cecfd_comb $g0S $g1S $hWf0S $hWf1S $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) g0E g1E
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let hL0 := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Nat) (mkNatLit 0)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let hsb0 := mkSbEqRefl sb0 packSbE
    let full := mkAppN (mkConst ``evalComb_eq_of_aigerCecFdPost)
      #[g0E, g1E, sb0, sb1, outsE, hWf0, hWf1, hL0, hL0, hO0, hO1, h0, h1, hsb0, hPost]
    let prf ← mkAppM ``And.right #[← mkAppM ``And.right #[full]]
    (← getMainGoal).assign prf

  | `(tactic| jit_cecfd_seq $g0S $g1S $rmS $hWf0S $hWf1S $hRmS $[$wS?]?) => withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := mkSbEqRefl sb0 packSbE
    let fdRes := mkAppN (mkConst ``seqTraceEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, sb0, sb1, outsE, hWf0, hWf1, hRm, hO0, hO1, hNP, h0, h1, h2, hsb0, hPost]
    let target ← instantiateMVars (← getMainTarget)
    let exIn ← mkAppM ``And.right #[← mkAppM ``And.right #[fdRes]]
    let hInTy ← mkEq (mkApp (mkConst ``AigerSeq.I) g1E) (mkApp (mkConst ``AigerSeq.I) g0E)
    let hOutTy ← mkEq (mkApp (mkConst ``AigerSeq.O) g1E) (mkApp (mkConst ``AigerSeq.O) g0E)
    let body ← withLocalDeclD `hIn hInTy fun hInF => do
      let exOutTy ← mkAppM ``Exists #[← withLocalDeclD `hOut hOutTy fun hOutF => do
        mkLambdaFVars #[hOutF] target]
      withLocalDeclD `hex exOutTy fun hexF => do
        let inner ← withLocalDeclD `hOut hOutTy fun hOutF =>
          withLocalDeclD `hTe target fun hTeF =>
            mkLambdaFVars #[hOutF, hTeF] hTeF
        let e2 ← mkAppM ``Exists.elim #[hexF, inner]
        mkLambdaFVars #[hInF, hexF] e2
    (← getMainGoal).assign (← mkAppM ``Exists.elim #[exIn, body])

  | `(tactic| jit_cecfd_shard $gS $chunkS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let chunkE ← Elab.Term.elabTerm chunkS (some (mkApp (mkConst ``List [.zero]) pairTy))
    let hWf ← Elab.Term.elabTerm hWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let leftE := mkApp2 (mkConst ``chunkLeftAiger) gE chunkE
    let rightE := mkApp2 (mkConst ``chunkRightAiger) gE chunkE
    let packSbE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) leftE rightE
    let packBA ← evalSizedBytesK packSbE
    let (_, hPost) ← runExecCecFdSingle workCap packBA ByteArray.empty 20
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
      (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
    let hO ← mkNatLtDecide (← mkAppM ``List.length #[chunkE]) p32
    let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gE chunkE
      (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE chunkE))
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) leftE)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rightE)) p64
    let hsb0 := mkSbEqRefl sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
      #[gE, chunkE, sb0, sb1, outsE, hWf, hM, hO, hbd, h0, h1, hsb0, hPost]

  | `(tactic| jit_cecfd_shards $gS $outsS $chunksS $hWfS $[$wS?]?) => withMainContext do
    let gE ← Elab.Term.elabTerm gS (some (mkConst ``Aig))
    let pairTy ← mkAppM ``Prod #[mkConst ``UInt32, mkConst ``UInt32]
    let listPairTy := mkApp (mkConst ``List [.zero]) pairTy
    let outsE ← Elab.Term.elabTerm outsS (some listPairTy)
    let chunksE ← Elab.Term.elabTerm chunksS (some (mkApp (mkConst ``List [.zero]) listPairTy))
    let hWf ← Elab.Term.elabTerm hWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let chunkExprs ← unpackListExpr chunksE
    if chunkExprs.isEmpty then throwError "jit_cecfd_shards: empty chunk list"
    let mut packExprs : Array (Lean.Expr × Lean.Expr × Lean.Expr) := Array.mkEmpty chunkExprs.size
    let mut batchBytes : Array (ByteArray × ByteArray) := Array.mkEmpty chunkExprs.size
    for cE in chunkExprs do
      let lE := mkApp2 (mkConst ``chunkLeftAiger) gE cE
      let rE := mkApp2 (mkConst ``chunkRightAiger) gE cE
      let pE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      let ba ← evalSizedBytesK pE
      packExprs := packExprs.push (lE, rE, pE)
      batchBytes := batchBytes.push (ba, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate chunkExprs.size 20)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gE)
      (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gE])) (mkConst ``aigerMaxM)
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty chunkExprs.size
    for i in [0:chunkExprs.size] do
      let cE := chunkExprs[i]!
      let (lE, rE, pE) := packExprs[i]!
      let (_, hPost) := results[i]!
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[cE]) p32
      let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gE cE
        (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gE cE))
      let h0 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) lE)) p64
      let h1 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rE)) p64
      let hsb0 := mkSbEqRefl sb0 pE
      let prf := mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gE, cE, sb0, sb1, oE, hWf, hM, hO, hbd, h0, h1, hsb0, hPost]
      shardPrfs := shardPrfs.push prf
    let hAllShards ← buildListForallMem listPairTy chunkExprs shardPrfs
      (fun xF => pure (mkApp (mkConst ``MiterEquiv) (mkApp2 (mkConst ``CecMiter.mk) gE xF)))
      0 chunksE
    let hCov := mkBoolTrueRefl (mkApp2 (mkConst ``checkChunksCover) outsE chunksE)
    (← getMainGoal).assign <| mkAppN (mkConst ``miterEquiv_of_chunks_checked)
      #[gE, outsE, chunksE, hCov, hAllShards]

  | `(tactic| jit_cecfd_nonequiv $g0S $g1S $rmS $hintsS $hWf0S $hWf1S $hRmS $hProbS $[$wS?]?) =>
      withMainContext do
    let g0E ← Elab.Term.elabTerm g0S (some (mkConst ``AigerSeq))
    let g1E ← Elab.Term.elabTerm g1S (some (mkConst ``AigerSeq))
    let rmE ← Elab.Term.elabTerm rmS (some (mkConst ``RMap))
    let hintsE ← Elab.Term.elabTerm hintsS (some (mkApp (mkConst ``List [.zero]) (mkConst ``UInt8)))
    let hWf0 ← Elab.Term.elabTerm hWf0S none
    let hWf1 ← Elab.Term.elabTerm hWf1S none
    let hRm ← Elab.Term.elabTerm hRmS none
    let hProb ← Elab.Term.elabTerm hProbS none
    let hProbTy ← whnfR (← inferType hProb)
    let_expr Eq _ _ rhs := hProbTy.consumeMData
      | throwError "jit_cecfd_nonequiv: expected buildStepMiterProb equality"
    let_expr Option.some _ pE := rhs.consumeMData
      | throwError "jit_cecfd_nonequiv: expected `some p`"
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let packSbE := mkApp3 (mkConst ``encodeFdPairPackAigerSized) g0E g1E rmE
    let packBA ← evalSizedBytesK packSbE
    let hintsBA ← evalSizedBytesK (mkApp (mkConst ``SizedBytes.ofList) hintsE)
    let (_, hPost) ← runExecCecFdSingle workCap packBA hintsBA 10
    let (sb0, sb1, outsE) ← destructCecFdPost hPost
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let hO0 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g0E) p32
    let hO1 ← mkNatLtDecide (mkApp (mkConst ``AigerSeq.O) g1E) p32
    let hNP ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``RMap.piConsts) rmE]) p32
    let h0 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g0E)) p64
    let h1 ← mkNatLtDecide
      (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) g1E)) p64
    let h2 ← mkNatLtDecide (← mkAppM ``List.length #[mkApp (mkConst ``encodeRMapFull) rmE]) p64
    let hsb0 := mkSbEqRefl sb0 packSbE
    (← getMainGoal).assign <| mkAppN (mkConst ``miterNonEquiv_of_aigerCecFdPost)
      #[g0E, g1E, rmE, pE, sb0, sb1, outsE, hWf0, hWf1, hRm, hProb, hO0, hO1, hNP, h0, h1, h2,
        hsb0, hPost]

elab_rules : tactic
  | `(tactic| jit_cecfd_trim_shards $pS $shardsS $hOrigWfS $[$wS?]?) => withMainContext do
    let pE ← Elab.Term.elabTerm pS (some (mkConst ``CecProb))
    let natListTy := mkApp (mkConst ``List [.zero]) (mkConst ``Nat)
    let shardElemTy ← mkAppM ``Prod #[mkConst ``CecProb, ← mkAppM ``Prod #[natListTy, natListTy]]
    let shardsE ← Elab.Term.elabTerm shardsS (some (mkApp (mkConst ``List [.zero]) shardElemTy))
    let hOrigWf ← Elab.Term.elabTerm hOrigWfS none
    let workCap ← parseOptWorkCap wS? cecFdWorkCapKitten
    let shardExprs ← unpackListExpr shardsE
    if shardExprs.isEmpty then throwError "jit_cecfd_trim_shards: empty shard list"
    let mut subInfo : Array (Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr × Lean.Expr) :=
      Array.mkEmpty shardExprs.size
    let mut batchBytes : Array (ByteArray × ByteArray) := Array.mkEmpty shardExprs.size
    for sE in shardExprs do
      let subProbE ← mkAppM ``Prod.fst #[sE]
      let gSubE := mkApp (mkConst ``CecProb.orig) subProbE
      let oSubE := mkApp (mkConst ``CecProb.outs) subProbE
      let lE := mkApp2 (mkConst ``chunkLeftAiger) gSubE oSubE
      let rE := mkApp2 (mkConst ``chunkRightAiger) gSubE oSubE
      let packE := mkApp2 (mkConst ``encodeFdPairPackCombAigerSized) lE rE
      let ba ← evalSizedBytesK packE
      subInfo := subInfo.push (gSubE, oSubE, lE, rE, packE)
      batchBytes := batchBytes.push (ba, ByteArray.empty)
    let results ← runExecBatchCecFd workCap batchBytes (Array.replicate shardExprs.size 20)
    let p32 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 32]
    let p64 ← mkAppM ``HPow.hPow #[mkNatLit 2, mkNatLit 64]
    let mut shardPrfs : Array Lean.Expr := Array.mkEmpty shardExprs.size
    let mut trimPrfs : Array Lean.Expr := Array.mkEmpty shardExprs.size
    let pOrigE := mkApp (mkConst ``CecProb.orig) pE
    let pOutsE := mkApp (mkConst ``CecProb.outs) pE
    for i in [0:shardExprs.size] do
      let sE := shardExprs[i]!
      let (gSubE, oSubE, lE, rE, packE) := subInfo[i]!
      let (_, hPost) := results[i]!
      let (sb0, sb1, oE) ← destructCecFdPost hPost
      let hSubWf := mkApp2 (mkConst ``aigWf_of_checkAigWf) gSubE
        (mkBoolTrueRefl (mkApp (mkConst ``checkAigWf) gSubE))
      let hM ← mkNatLeDecide (← mkAdd (mkApp (mkConst ``Aig.A) gSubE)
        (← mkAppM ``Array.size #[mkApp (mkConst ``Aig.nodes) gSubE])) (mkConst ``aigerMaxM)
      let hO ← mkNatLtDecide (← mkAppM ``List.length #[oSubE]) p32
      let hbd := mkApp3 (mkConst ``checkChunkBounds_sound) gSubE oSubE
        (mkBoolTrueRefl (mkApp2 (mkConst ``checkChunkBounds) gSubE oSubE))
      let h0 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) lE)) p64
      let h1 ← mkNatLtDecide
        (mkApp (mkConst ``SizedBytes.len) (mkApp (mkConst ``encodeAigerSeqSized) rE)) p64
      let hsb0 := mkSbEqRefl sb0 packE
      let mPrf := mkAppN (mkConst ``miterEquiv_of_chunkCecFdPost)
        #[gSubE, oSubE, sb0, sb1, oE, hSubWf, hM, hO, hbd, h0, h1, hsb0, hPost]
      shardPrfs := shardPrfs.push mPrf
      let subProbE ← mkAppM ``Prod.fst #[sE]
      let sndE ← mkAppM ``Prod.snd #[sE]
      let origIdxE ← mkAppM ``Prod.fst #[sndE]
      let outIdxsE ← mkAppM ``Prod.snd #[sndE]
      let tChk := mkAppN (mkConst ``checkTrimWitness)
        #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE]
      trimPrfs := trimPrfs.push (mkBoolTrueRefl tChk)
    let hTrimAll ← buildListForallMem shardElemTy shardExprs trimPrfs (fun sF => do
      let subProbE ← mkAppM ``Prod.fst #[sF]
      let sndE ← mkAppM ``Prod.snd #[sF]
      let origIdxE ← mkAppM ``Prod.fst #[sndE]
      let outIdxsE ← mkAppM ``Prod.snd #[sndE]
      mkEq (mkAppN (mkConst ``checkTrimWitness) #[pOrigE, pOutsE, subProbE, origIdxE, outIdxsE])
        (mkConst ``Bool.true)) 0 shardsE
    let hMiterAll ← buildListForallMem shardElemTy shardExprs shardPrfs (fun sF => do
      let subProbE ← mkAppM ``Prod.fst #[sF]
      pure (mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) subProbE))) 0 shardsE
    let outIdxsLam ← withLocalDeclD `s shardElemTy fun sF => do
      let sndE ← mkAppM ``Prod.snd #[sF]
      mkLambdaFVars #[sF] (← mkAppM ``Prod.snd #[sndE])
    let mappedIdxs ← mkAppM ``List.map #[outIdxsLam, shardsE]
    let mE := mkApp (mkConst ``CecProb.toMiter) pE
    let covChk := mkApp2 (mkConst ``checkMaskCover)
      (← mkAppM ``List.length #[mkApp (mkConst ``CecMiter.outs) mE]) mappedIdxs
    let hCov := mkBoolTrueRefl covChk
    (← getMainGoal).assign <| mkAppN (mkConst ``MiterEquiv.of_trim_cover)
      #[mE, hOrigWf, shardsE, hCov, hTrimAll, hMiterAll]

/-! ## 7. Axiom Hygiene Self-Check (`<= std3` for all core bridge theorems) -/

/-- info: 'JitCecCore.miterEquiv_of_chunkCecFdPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms miterEquiv_of_chunkCecFdPost

/-- info: 'JitCecCore.quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv

/-- info: 'JitCecCore.quartzComb_eq_elabNetlist_of_cecFdPost' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms quartzComb_eq_elabNetlist_of_cecFdPost

end JitCecCore
