/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Bao1xNetlist.JitCecCore
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
import Tier1.Host.CecFdX64
meta import Lean
meta import LeanQbeAttest
meta import Bao1xNetlist.JitCecCore
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import Tier1.Host.CecFdX64

/-!
# Self-Contained Zero-Gap JIT-Attested Netlist-to-Quartz Equivalence (`SyntheticCec`)

Builds cleanly in CI with **zero external netlist required** (`loadedImages = 1`, native x86-64
verified `cecFdProc`), establishing end-to-end zero-gap JIT-attested theorems (`<= std3` +
`_native_obs` ONLY):

1. **Multi-Shard Sequential Netlist-to-Quartz `TraceEquiv` (`qDualPipe` vs `dualPipeNl`):**
   - `10`-PI, `9`-FF (async-clear + clock-gated), `9`-PO (`18` step-miter compare points).
   - Split into **3 COI shards** (arithmetic adder shard, XOR datapath shard, parity control shard):
     - Demonstrated both **incrementally** (3 separate `jit_cecfd_shard` theorems stitched via
       `StepMiter.shard_equiv_of_chunks`) AND in **parallel batch** (`jit_cecfd_shards` calling
       `LeanQbe.Attest.runExecBatch`).
   - Composed all the way to BOTH `Cec.Seq.TraceEquiv` AND `Quartz.Backend.TraceEquiv.TraceEquiv`
     (via `SingleStepEquiv` → `traceEquiv_of_singleStepEquiv`).
2. **Real Bao1x Leaf RTL Units:**
   - `Arch.Soc.SramWrappers.qFdreCosim` (`1`-FF async-clear wrapper) vs gate-level `fdreCosimNl`
     (`TraceEquiv` via `runExec cecFdProc`).
   - `Arch.Soc.AddrMap` (`isIoRangeHi3` & `decodeCrossbarAperture`) vs minimized gate-level
     netlists (`runExec cecFdProc` → `quartzComb_eq_elabNetlist_of_cecFdPost`).
   - `Arch.VexRiscv.Lsu` (`lsuByteMaskMod` & `lsuIsMisalignedMod`) vs minimized gate-level
     netlists (`runExec cecFdProc` → `quartzComb_eq_elabNetlist_of_cecFdPost`).
3. **Negative-Control Mutant (`rc = 10#64` `MiterNonEquiv` + Equivalence Rejection):**
   - `fdreCosimMutNl` (omits the silicon tie-high `D = 1` optimization, routing `D = d` instead)
     is proven `MiterNonEquiv` with `rc = 10#64` and cleanly rejected by `fail_if_success` (`0`
     axioms minted).
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 50000000

namespace SyntheticCec

open Lean Lean.Meta
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Native.CecFrontDoorProc
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AxiTypes
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.SramWrappers
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Soc.AddrMap
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.VexRiscv.Lsu
open LeanQbe.T.Examples.Cec.Netlist.SeqBridge
open JitCecCore

/-! ## 1. Multi-Output Sequential Design (`qDualPipe` vs Gate-Level `dualPipeNl`) -/

public section

quartz_struct! DualPipeIn where
  rst : BitVec 1
  en  : BitVec 1
  a   : BitVec 4
  b   : BitVec 4

quartz_struct! DualPipeState where
  acc    : BitVec 4
  parity : BitVec 1
  tag    : BitVec 4

quartz_struct! DualPipeOut where
  sum    : BitVec 4
  xorOut : BitVec 4
  valid  : BitVec 1

end

@[expose] public section

/-- Multi-output sequential Quartz specification (`10` PI, `9` FF, `9` PO):
independent 4-bit accumulating adder (`acc`/`sum`), 4-bit XOR datapath (`tag`/`xorOut`), and
1-bit parity tracker (`parity`/`valid`) sharing async reset `rst` and clock enable `en`. -/
def qDualPipe : QSeqModule DualPipeIn.qtype DualPipeState.qtype DualPipeOut.qtype :=
  mkSeq "dual_pipe" fun {_var _fn} =>
    (quartz|
      fn step (arg) :=
        let (st, inp) := arg
        let accN := if inp.rst then 0#4 else if inp.en then st.acc + inp.a else st.acc
        let parN := if inp.rst then false else if inp.en then (inp.a[0] ^^^ inp.b[0]) else st.parity
        let tagN := if inp.rst then 0#4 else if inp.en then st.tag ^^^ inp.b else st.tag
        let nxt : DualPipeState.qtype := { acc := accN, parity := parN, tag := tagN }
        let out : DualPipeOut.qtype := { sum := st.acc + inp.b, xorOut := st.tag ^^^ inp.a,
          valid := st.parity }
        (nxt, out))

/-- Gate-level structural `ElabNetlist` for `qDualPipe` with explicit ripple-carry full-adder
chains (`HA`/`FA`), XOR gates, and `9` async-clear clock-enabled flip-flops.

Net layout (matching tail-low `QType.pack`):
- PIs (`0..9`): `b[0..3] = 0..3`, `a[0..3] = 4..7`, `en = 8`, `rst = 9`
- Flops (`10..18`): `tag[0..3] = 10..13`, `parity = 14`, `acc[0..3] = 15..18`
- POs (`0..8`): `valid = 14`, `xorOut[0..3] = 19..22`, `sum[0..3] = 23..26` -/
def dualPipeNl : ElabNetlist :=
  let enC : List ElabEnable := [{ enSig := .net 8, enActive := true, teSig? := none }]
  let rstC : ElabReset :=
    { kind := .async, sig? := some (.net 9), active := true, resetVal := false }
  { numNets := 48
  , piIds := #[0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
  , poSigs := #[.net 14, .net 19, .net 20, .net 21, .net 22, .net 23, .net 28, .net 31, .net 34]
  , flops :=
      #[ { instName := "tag_0", qId := 10, dSig := .net 35, enConds := enC, rst := rstC }
       , { instName := "tag_1", qId := 11, dSig := .net 36, enConds := enC, rst := rstC }
       , { instName := "tag_2", qId := 12, dSig := .net 37, enConds := enC, rst := rstC }
       , { instName := "tag_3", qId := 13, dSig := .net 38, enConds := enC, rst := rstC }
       , { instName := "par_0", qId := 14, dSig := .net 39, enConds := enC, rst := rstC }
       , { instName := "acc_0", qId := 15, dSig := .net 40, enConds := enC, rst := rstC }
       , { instName := "acc_1", qId := 16, dSig := .net 42, enConds := enC, rst := rstC }
       , { instName := "acc_2", qId := 17, dSig := .net 45, enConds := enC, rst := rstC }
       , { instName := "acc_3", qId := 18, dSig := .net 47, enConds := enC, rst := rstC } ]
  , drivers :=
      [ -- xorOut[0..3] = tag[0..3] ^ a[0..3]
        { outId := 19, expr := .xor (.net 10) (.net 4) }
      , { outId := 20, expr := .xor (.net 11) (.net 5) }
      , { outId := 21, expr := .xor (.net 12) (.net 6) }
      , { outId := 22, expr := .xor (.net 13) (.net 7) }
        -- sum[0..3] = acc[0..3] + b[0..3] (ripple-carry HA + 3x FA)
      , { outId := 23, expr := .xor (.net 15) (.net 0) }
      , { outId := 24, expr := .and (.net 15) (.net 0) }
      , { outId := 25, expr := .xor (.net 16) (.net 1) }
      , { outId := 26, expr := .and (.net 16) (.net 1) }
      , { outId := 27, expr := .and (.net 25) (.net 24) }
      , { outId := 28, expr := .xor (.net 25) (.net 24) } -- sum[1]
      , { outId := 29, expr := .or  (.net 26) (.net 27) } -- c2
      , { outId := 30, expr := .xor (.net 17) (.net 2) }
      , { outId := 31, expr := .xor (.net 30) (.net 29) } -- sum[2]
      , { outId := 32, expr := .or (.and (.net 17) (.net 2)) (.and (.net 30) (.net 29)) } -- c3
      , { outId := 33, expr := .xor (.net 18) (.net 3) }
      , { outId := 34, expr := .xor (.net 33) (.net 32) } -- sum[3]
        -- tag_d[0..3] = tag[0..3] ^ b[0..3]
      , { outId := 35, expr := .xor (.net 10) (.net 0) }
      , { outId := 36, expr := .xor (.net 11) (.net 1) }
      , { outId := 37, expr := .xor (.net 12) (.net 2) }
      , { outId := 38, expr := .xor (.net 13) (.net 3) }
        -- par_d = a[0] ^ b[0]
      , { outId := 39, expr := .xor (.net 4) (.net 0) }
        -- acc_d[0..3] = acc[0..3] + a[0..3] (ripple-carry HA + 3x FA)
      , { outId := 40, expr := .xor (.net 15) (.net 4) } -- acc_d[0]
      , { outId := 41, expr := .and (.net 15) (.net 4) } -- ac1
      , { outId := 42, expr := .xor (.xor (.net 16) (.net 5)) (.net 41) } -- acc_d[1]
      , { outId := 43, expr := .or (.and (.net 16) (.net 5))
                                   (.and (.xor (.net 16) (.net 5)) (.net 41)) } -- ac2
      , { outId := 44, expr := .xor (.net 17) (.net 6) }
      , { outId := 45, expr := .xor (.net 44) (.net 43) } -- acc_d[2]
      , { outId := 46, expr := .or (.and (.net 17) (.net 6)) (.and (.net 44) (.net 43)) } -- ac3
      , { outId := 47, expr := .xor (.xor (.net 18) (.net 7)) (.net 46) } ] -- acc_d[3]
  , blackboxes := [] }

def dualPipeGold : AigerSeq :=
  (fastCompileQSeqToAigSeq qDualPipe).getD default
def dualPipeImpl : AigerSeq :=
  (fastElabToAigerSeq dualPipeNl).getD default
def dualPipeRMap : RMap := idPermRMap 9
def dualPipeProb : CecProb :=
  (fastBuildStepMiterProb dualPipeGold dualPipeImpl dualPipeRMap).getD
    { orig := { A := 0, nodes := #[] }, outs := [] }

/-- Three disjoint compare-point COI shards partitioning all `18` compare points of `dualPipeProb`:
- Shard 0 (control/parity cone): PO `0` (`valid`) + latch `4` (`parity`)
- Shard 1 (XOR datapath cone): POs `1..4` (`xorOut[0..3]`) + latches `0..3` (`tag[0..3]`)
- Shard 2 (arithmetic adder cone): POs `5..8` (`sum[0..3]`) + latches `5..8` (`acc[0..3]`) -/
def dualPipeChunkCtrl : List (UInt32 × UInt32) :=
  [dualPipeProb.outs.getD 0 (0, 0), dualPipeProb.outs.getD 13 (0, 0)]

def dualPipeChunkXor : List (UInt32 × UInt32) :=
  [ dualPipeProb.outs.getD 1 (0, 0), dualPipeProb.outs.getD 2 (0, 0)
  , dualPipeProb.outs.getD 3 (0, 0), dualPipeProb.outs.getD 4 (0, 0)
  , dualPipeProb.outs.getD 9 (0, 0), dualPipeProb.outs.getD 10 (0, 0)
  , dualPipeProb.outs.getD 11 (0, 0), dualPipeProb.outs.getD 12 (0, 0) ]

def dualPipeChunkArith : List (UInt32 × UInt32) :=
  [ dualPipeProb.outs.getD 5 (0, 0), dualPipeProb.outs.getD 6 (0, 0)
  , dualPipeProb.outs.getD 7 (0, 0), dualPipeProb.outs.getD 8 (0, 0)
  , dualPipeProb.outs.getD 14 (0, 0), dualPipeProb.outs.getD 15 (0, 0)
  , dualPipeProb.outs.getD 16 (0, 0), dualPipeProb.outs.getD 17 (0, 0) ]

def dualPipeChunks : List (List (UInt32 × UInt32)) :=
  [dualPipeChunkCtrl, dualPipeChunkXor, dualPipeChunkArith]

/-- Three COI-trimmed `ShardCover` shards `(subProb, origIdx, outIdxs)` partitioning all `18`
compare points of `dualPipeProb` (`checkMaskCover` + `checkTrimWitness` verified in kernel!). -/
def dualPipeTrimShards : List (CecProb × List Nat × List Nat) :=
  [ trimProbCoi dualPipeProb [0, 13]
  , trimProbCoi dualPipeProb [1, 2, 3, 4, 9, 10, 11, 12]
  , trimProbCoi dualPipeProb [5, 6, 7, 8, 14, 15, 16, 17] ]

end

public section

theorem qDualPipe_wf : qDualPipe.Wf := by
  dsimp only [QSeqModule.Wf, qDualPipe, mkSeq]
  quartz_wf

theorem dualPipeGold_eq :
    checkAigSeqEq (fastCompileQSeqToAigSeq qDualPipe) dualPipeGold = true := by
  decide +kernel

theorem dualPipeNl_wf : fastCheckElabWf dualPipeNl = true := by
  decide +kernel

theorem dualPipeImpl_eq : checkAigSeqEq (fastElabToAigerSeq dualPipeNl) dualPipeImpl = true := by
  decide +kernel

theorem dualPipeRMap_wf :
    checkRMapWf dualPipeRMap dualPipeGold.I dualPipeGold.L dualPipeImpl.L = true := by
  decide +kernel

theorem dualPipeProb_eq :
    checkOptCecProbEq (fastBuildStepMiterProb dualPipeGold dualPipeImpl dualPipeRMap) dualPipeProb =
      true := by
  decide +kernel

theorem dualPipeProb_orig_wf : dualPipeProb.orig.Wf :=
  aigWf_of_checkAigWf (by decide +kernel : checkAigWf dualPipeProb.orig = true)

/-- **Shard 0 (Control/Parity Cone):** proved by its own `runExec cecFdProc` call. -/
theorem dualPipe_shard_ctrl_equiv :
    MiterEquiv ⟨dualPipeProb.orig, dualPipeChunkCtrl⟩ := by
  jit_cecfd_shard dualPipeProb.orig dualPipeChunkCtrl dualPipeProb_orig_wf

/-- **Shard 1 (XOR Datapath Cone):** proved by its own `runExec cecFdProc` call. -/
theorem dualPipe_shard_xor_equiv :
    MiterEquiv ⟨dualPipeProb.orig, dualPipeChunkXor⟩ := by
  jit_cecfd_shard dualPipeProb.orig dualPipeChunkXor dualPipeProb_orig_wf

/-- **Shard 2 (Arithmetic Adder Cone):** proved by its own `runExec cecFdProc` call. -/
theorem dualPipe_shard_arith_equiv :
    MiterEquiv ⟨dualPipeProb.orig, dualPipeChunkArith⟩ := by
  jit_cecfd_shard dualPipeProb.orig dualPipeChunkArith dualPipeProb_orig_wf

/-- **Incremental Shard Composition via `StepMiter.shard_equiv_of_chunks`:**
composes the 3 independently-proved shard theorems (`ctrl`, `xor`, `arith`) into full `MiterEquiv`
with zero additional CEC calls! -/
theorem dualPipe_miter_equiv_incremental : MiterEquiv dualPipeProb.toMiter := by
  refine miterEquiv_of_chunks_checked dualPipeProb.orig dualPipeProb.outs dualPipeChunks
    (by decide +kernel) ?_
  intro c hc
  simp only [dualPipeChunks, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl
  · exact dualPipe_shard_ctrl_equiv
  · exact dualPipe_shard_xor_equiv
  · exact dualPipe_shard_arith_equiv

/-- **Parallel Batch Composition (`LeanQbe.Attest.runExecBatch`):**
dispatches all 3 COI shards concurrently in one `runExecBatch` call over `cecFdProc` and stitches
them via `StepMiter.shard_equiv_of_chunks`! -/
theorem dualPipe_miter_equiv_batch : MiterEquiv dualPipeProb.toMiter := by
  jit_cecfd_shards dualPipeProb.orig dualPipeProb.outs dualPipeChunks dualPipeProb_orig_wf

/-- **End-to-End Zero-Gap `Cec.Seq.TraceEquiv` (`qDualPipe` vs `dualPipeNl`, 3 shards):** -/
theorem dualPipe_cecSeq_traceEquiv :
    ∃ (hIn : dualPipeNl.piIds.size = [DualPipeIn.qtype.size].sum)
      (hOut : dualPipeNl.poSigs.size = [DualPipeOut.qtype.size].sum)
      (hrm' : dualPipeRMap.Wf [DualPipeIn.qtype.size].sum [DualPipeState.qtype.size].sum
        dualPipeNl.flops.size),
      Cec.Seq.TraceEquiv
        ((flattenQSeq qDualPipe).toSeqCircuit dualPipeRMap.piConsts)
        (elabToSeqCircuit dualPipeNl dualPipeRMap.piConsts)
        hIn hOut
        (dualPipeRMap.toRegCorr [DualPipeState.qtype.size].sum dualPipeNl.flops.size hrm').Rel :=
  quartzSeq_traceEquiv_elabNetlist_unmasked_of_miterEquiv qDualPipe qDualPipe_wf
    dualPipeGold_eq dualPipeNl_wf dualPipeImpl_eq dualPipeRMap_wf dualPipeProb_eq
    dualPipe_miter_equiv_incremental

/-- **End-to-End Zero-Gap Typed BitVec `TraceEquiv` (`qDualPipe` vs `dualPipeNl`):**
Composed from 3 separate JIT-attested `cecFdProc` shard proofs → `StepMiter.shard_equiv_of_chunks`
→ `SingleStepEquiv` → `Quartz.Backend.TraceEquiv.traceEquiv_of_singleStepEquiv`! -/
theorem dualPipe_bv_traceEquiv :
    Quartz.Backend.TraceEquiv.TraceEquiv qDualPipe
      (elabNetStep dualPipeNl (rfl : dualPipeNl.piIds.size = DualPipeIn.qtype.size)
        (rfl : dualPipeNl.flops.size = DualPipeState.qtype.size)
        (rfl : dualPipeNl.poSigs.size = DualPipeOut.qtype.size))
      (fun i => i) (fun _ => false) :=
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv qDualPipe qDualPipe_wf
    dualPipeGold_eq dualPipeNl_wf dualPipeImpl_eq rfl rfl rfl
    (BijectiveRMap.id 9) (idPermRMap_matches 9) dualPipeProb_eq
    dualPipe_miter_equiv_incremental

/-- **Parallel COI-Trimmed Batch Composition (`ShardCover.MiterEquiv.of_trim_cover`):**
COI-trims each of the 3 shards (`dualPipeTrimShards`), dispatches all 3 smaller COI-trimmed
sub-miters concurrently in one `LeanQbe.Attest.runExecBatch` call over `cecFdProc`, verifies
`checkMaskCover` + `checkTrimWitness` in the kernel, and stitches via `MiterEquiv.of_trim_cover`! -/
theorem dualPipe_miter_equiv_coi_trimmed : MiterEquiv dualPipeProb.toMiter := by
  jit_cecfd_trim_shards dualPipeProb dualPipeTrimShards dualPipeProb_orig_wf

/-- Same end-to-end `TraceEquiv` driven by the parallel `runExecBatch` sharded proof. -/
theorem dualPipe_bv_traceEquiv_batch :
    Quartz.Backend.TraceEquiv.TraceEquiv qDualPipe
      (elabNetStep dualPipeNl (rfl : dualPipeNl.piIds.size = DualPipeIn.qtype.size)
        (rfl : dualPipeNl.flops.size = DualPipeState.qtype.size)
        (rfl : dualPipeNl.poSigs.size = DualPipeOut.qtype.size))
      (fun i => i) (fun _ => false) :=
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv qDualPipe qDualPipe_wf
    dualPipeGold_eq dualPipeNl_wf dualPipeImpl_eq rfl rfl rfl
    (BijectiveRMap.id 9) (idPermRMap_matches 9) dualPipeProb_eq
    dualPipe_miter_equiv_batch

/-- **End-to-End Zero-Gap COI-Trimmed `TraceEquiv` (`ShardCover.MiterEquiv.of_trim_cover`):** -/
theorem dualPipe_bv_traceEquiv_coi_trimmed :
    Quartz.Backend.TraceEquiv.TraceEquiv qDualPipe
      (elabNetStep dualPipeNl (rfl : dualPipeNl.piIds.size = DualPipeIn.qtype.size)
        (rfl : dualPipeNl.flops.size = DualPipeState.qtype.size)
        (rfl : dualPipeNl.poSigs.size = DualPipeOut.qtype.size))
      (fun i => i) (fun _ => false) :=
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv qDualPipe qDualPipe_wf
    dualPipeGold_eq dualPipeNl_wf dualPipeImpl_eq rfl rfl rfl
    (BijectiveRMap.id 9) (idPermRMap_matches 9) dualPipeProb_eq
    dualPipe_miter_equiv_coi_trimmed

end

/-! ## 2. Real Bao1x Leaf Unit #1: `Arch.Soc.SramWrappers.qFdreCosim` (1-FF Async-Clear Wrapper) -/

@[expose] public section

/-- Gate-level TSMC 22ULP `ElabNetlist` matching silicon `fdre_cosim` (`MUX2D(.I0(Q), .I1(1'b1),
.S(CE), .Z(n4))` + `INVD(.I(R), .ZN(cdn))` + `SDFCNQD(.D(n4), .CDN(cdn), .Q(Q))`).
Inputs (tail-low `FdreIn`): `pi[0] = d`, `pi[1] = ce`, `pi[2] = rst`. Flop `qId = 3`. -/
def fdreCosimNl : ElabNetlist where
  numNets := 6
  piIds := #[0, 1, 2]
  poSigs := #[.net 3]
  flops :=
    #[ { instName := "u_sdfcnqd"
       , qId := 3
       , dSig := .net 4
       , enConds := []
       , rst := { kind := .async, sig? := some (.net 5), active := false, resetVal := false } } ]
  drivers :=
    [ { outId := 4, expr := .ite (.net 1) (.const true) (.net 3) } -- MUX2D(I0=Q, I1=1, S=CE)
    , { outId := 5, expr := .not (.net 2) } ]                       -- INVD(.I(R), .ZN(cdn))
  blackboxes := []

/-- Negative-control mutant of `fdreCosimNl`: routes `D = d` instead of silicon's tied-high `1`. -/
def fdreCosimMutNl : ElabNetlist where
  numNets := 6
  piIds := #[0, 1, 2]
  poSigs := #[.net 3]
  flops :=
    #[ { instName := "u_sdfcnqd_mut"
       , qId := 3
       , dSig := .net 4
       , enConds := []
       , rst := { kind := .async, sig? := some (.net 5), active := false, resetVal := false } } ]
  drivers :=
    [ { outId := 4, expr := .ite (.net 1) (.net 0) (.net 3) } -- BUG: feeds `d` instead of `1'b1`
    , { outId := 5, expr := .not (.net 2) } ]
  blackboxes := []

def fdreGold : AigerSeq := (fastCompileQSeqToAigSeq qFdreCosim).getD default
def fdreImpl : AigerSeq := (fastElabToAigerSeq fdreCosimNl).getD default
def fdreMutImpl : AigerSeq := (fastElabToAigerSeq fdreCosimMutNl).getD default
def fdreRMap : RMap := idPermRMap 1
def fdreProb : CecProb :=
  (fastBuildStepMiterProb fdreGold fdreImpl fdreRMap).getD
    { orig := { A := 0, nodes := #[] }, outs := [] }
def fdreMutProb : CecProb :=
  (fastBuildStepMiterProb fdreGold fdreMutImpl fdreRMap).getD
    { orig := { A := 0, nodes := #[] }, outs := [] }

/-- `CEH2` `CEX_PI` hint (`piMask = 0x2`: `d=0, ce=1, rst=0, q=0`) witnessing mismatch. -/
def fdreMutCexHints : List UInt8 := encodeCecHints [.cexPi #[2]]

end

public section

theorem fdreGold_eq : checkAigSeqEq (fastCompileQSeqToAigSeq qFdreCosim) fdreGold = true := by
  decide +kernel
theorem fdreNl_wf : fastCheckElabWf fdreCosimNl = true := by decide +kernel
theorem fdreImpl_eq : checkAigSeqEq (fastElabToAigerSeq fdreCosimNl) fdreImpl = true := by
  decide +kernel
theorem fdreMutNl_wf : fastCheckElabWf fdreCosimMutNl = true := by decide +kernel
theorem fdreMutImpl_eq : checkAigSeqEq (fastElabToAigerSeq fdreCosimMutNl) fdreMutImpl = true := by
  decide +kernel
theorem fdreRMap_wf : checkRMapWf fdreRMap fdreGold.I fdreGold.L fdreImpl.L = true := by
  decide +kernel
theorem fdreProb_eq :
    checkOptCecProbEq (fastBuildStepMiterProb fdreGold fdreImpl fdreRMap) fdreProb = true := by
  decide +kernel
theorem fdreMutProb_eq :
    buildStepMiterProb fdreGold fdreMutImpl fdreRMap = some fdreMutProb := by
  exact (fastBuildStepMiterProb_eq _ _ _).symm.trans
    (checkOptCecProbEq_sound (by decide +kernel :
      checkOptCecProbEq (fastBuildStepMiterProb fdreGold fdreMutImpl fdreRMap) fdreMutProb = true))

theorem fdreGold_wf : fdreGold.Wf :=
  (compileWordToAigSeq_sound (flattenQSeq qFdreCosim) (flattenQSeq_checkWf qFdreCosim qFdreCosim_wf)
    (fastCompileQSeqToAigSeq_eq qFdreCosim (checkAigSeqEq_sound fdreGold_eq))).1
theorem fdreImpl_wf : fdreImpl.Wf :=
  (fastElabToAigerSeq_toSeqCircuit_eq fdreNl_wf (checkAigSeqEq_sound fdreImpl_eq)).1
theorem fdreMutImpl_wf : fdreMutImpl.Wf :=
  (fastElabToAigerSeq_toSeqCircuit_eq fdreMutNl_wf (checkAigSeqEq_sound fdreMutImpl_eq)).1
theorem fdreProb_orig_wf : fdreProb.orig.Wf :=
  aigWf_of_checkAigWf (by decide +kernel : checkAigWf fdreProb.orig = true)

/-- **Real Bao1x `qFdreCosim` `MiterEquiv` via `runExec cecFdProc`.** -/
theorem fdreCosim_miter_equiv : MiterEquiv fdreProb.toMiter := by
  jit_cecfd_shard fdreProb.orig fdreProb.outs fdreProb_orig_wf

/-- **Real Bao1x `qFdreCosim` vs `fdreCosimNl` `Cec.Seq.TraceEquiv` (`runExec cecFdProc`).** -/
theorem fdreCosim_cecSeq_traceEquiv :
    ∃ (hIn : fdreCosimNl.piIds.size = [FdreIn.qtype.size].sum)
      (hOut : fdreCosimNl.poSigs.size = [QType.bool.size].sum)
      (hrm' : fdreRMap.Wf [FdreIn.qtype.size].sum [FdreState.qtype.size].sum
        fdreCosimNl.flops.size),
      Cec.Seq.TraceEquiv
        ((flattenQSeq qFdreCosim).toSeqCircuit fdreRMap.piConsts)
        (elabToSeqCircuit fdreCosimNl fdreRMap.piConsts)
        hIn hOut
        (fdreRMap.toRegCorr [FdreState.qtype.size].sum fdreCosimNl.flops.size hrm').Rel :=
  quartzSeq_traceEquiv_elabNetlist_unmasked_of_miterEquiv qFdreCosim qFdreCosim_wf
    fdreGold_eq fdreNl_wf fdreImpl_eq fdreRMap_wf fdreProb_eq fdreCosim_miter_equiv

/-- **Real Bao1x `qFdreCosim` vs `fdreCosimNl` Typed BitVec `TraceEquiv` (zero-gap).** -/
theorem fdreCosim_bv_traceEquiv :
    Quartz.Backend.TraceEquiv.TraceEquiv qFdreCosim
      (elabNetStep fdreCosimNl (rfl : fdreCosimNl.piIds.size = FdreIn.qtype.size)
        (rfl : fdreCosimNl.flops.size = FdreState.qtype.size)
        (rfl : fdreCosimNl.poSigs.size = QType.bool.size))
      (fun i => i) (fun _ => false) :=
  quartzSeq_bvTraceEquiv_elabNetlist_of_miterEquiv qFdreCosim qFdreCosim_wf
    fdreGold_eq fdreNl_wf fdreImpl_eq rfl rfl rfl
    (BijectiveRMap.id 1) (idPermRMap_matches 1) fdreProb_eq fdreCosim_miter_equiv

/-- **Negative-Control Mutant (`rc = 10#64` SAT):**
proves `MiterNonEquiv` separating `qFdreCosim` from `fdreCosimMutNl` via `runExec cecFdProc`! -/
theorem fdreCosim_mutant_nonequiv : MiterNonEquiv fdreMutProb.toMiter := by
  jit_cecfd_nonequiv fdreGold fdreMutImpl fdreRMap fdreMutCexHints
    fdreGold_wf fdreMutImpl_wf (checkRMapWf_sound fdreRMap_wf) fdreMutProb_eq

/-- Negative-control rejection: attempting to prove `fdreCosimMutNl` equivalent fails with `0`
axioms minted. -/
theorem fdreCosim_mutant_equiv_rejected : True := by
  fail_if_success (
    have : MiterEquiv fdreMutProb.toMiter := by
      have hwf : fdreMutProb.orig.Wf :=
        aigWf_of_checkAigWf (by decide +kernel : checkAigWf fdreMutProb.orig = true)
      jit_cecfd_shard fdreMutProb.orig fdreMutProb.outs hwf
  )
  trivial

end

/-! ## 3. Real Bao1x Leaf Unit #2: `Arch.Soc.AddrMap` Combinational Cones -/

@[expose] public section

/-- Standalone `QFns` wrapper for `AddrMap.decodeCrossbarAperture` (`4` PI → `3` PO). -/
def addrMapCrossbarFn {var fn} : QFns var fn (.bits 4) (.pair .bool AxiAperture.qtype) :=
  .retFn "decodeCrossbarAperture" "top4" fun top4 =>
    .ret (decodeCrossbarAperture (.var top4))

/-- Standalone `QFns` wrapper for `AddrMap.isIoRangeHi3` (`3` PI → `1` PO). -/
def addrMapIsIoHi3Fn {var fn} : QFns var fn (.bits 3) .bool :=
  .retFn "isIoRangeHi3" "hi3" fun hi3 =>
    .ret (isIoRangeHi3 (.var hi3))

/-- Minimized gate-level `ElabNetlist` for `AddrMap.decodeCrossbarAperture`.
Inputs: `t0=0, t1=1, t2=2, t3=3`. Outputs (LSB-first `(.pair .bool AxiAperture)`):
- `po[0] = ap[0] = t3 | ~t2`
- `po[1] = ap[1] = ~((~t3 & t2 & ~t1) | (t3 & t2 & t1 & ~t0))`
- `po[2] = hit   = t2 & (~t3 | (t1 & ~t0))` -/
def addrMapCrossbarNl : ElabNetlist where
  numNets := 12
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 6, .net 10, .net 11]
  flops := #[]
  drivers :=
    [ { outId := 4,  expr := .not (.net 3) }                           -- ~t3
    , { outId := 5,  expr := .not (.net 2) }                           -- ~t2
    , { outId := 6,  expr := .or (.net 3) (.net 5) }                   -- ap[0]
    , { outId := 7,  expr := .and (.net 1) (.not (.net 0)) }           -- t1 & ~t0
    , { outId := 8,  expr := .and (.and (.net 4) (.net 2)) (.not (.net 1)) } -- m0 (010?)
    , { outId := 9,  expr := .and (.and (.net 3) (.net 2)) (.net 7) }  -- m1 (1110)
    , { outId := 10, expr := .not (.or (.net 8) (.net 9)) }            -- ap[1]
    , { outId := 11, expr := .and (.net 2) (.or (.net 4) (.net 7)) } ] -- hit
  blackboxes := []

/-- Minimized NAND/AOI gate-level `ElabNetlist` for `AddrMap.isIoRangeHi3` (`3` PI → `1` PO). -/
def addrMapIsIoHi3Nl : ElabNetlist where
  numNets := 7
  piIds := #[0, 1, 2]
  poSigs := #[.net 6]
  flops := #[]
  drivers :=
    [ { outId := 3, expr := .and (.net 2) (.or (.net 1) (.net 0)) }
    , { outId := 4, expr := .and (.not (.net 2)) (.net 1) }
    , { outId := 5, expr := .and (.net 4) (.not (.net 0)) }
    , { outId := 6, expr := .or (.net 3) (.net 5) } ]
  blackboxes := []

def addrMapCrossbarGold : AigerSeq := (fastCompileQFnsToAigSeq (@addrMapCrossbarFn)).getD default
def addrMapCrossbarImpl : AigerSeq := (fastElabToAigerSeq addrMapCrossbarNl).getD default
def addrMapIsIoGold : AigerSeq := (fastCompileQFnsToAigSeq (@addrMapIsIoHi3Fn)).getD default
def addrMapIsIoImpl : AigerSeq := (fastElabToAigerSeq addrMapIsIoHi3Nl).getD default

end

public section

theorem addrMapCrossbarFn_wf : QFns.Wf (@addrMapCrossbarFn) := by
  intro var1 var2 fn1 fn2 γv γf
  refine QFnsRel.retFn fun x1 x2 hx => QEExprRel.ret (decodeCrossbarAperture_rel (QExprRel.var hx))

theorem addrMapIsIoHi3Fn_wf : QFns.Wf (@addrMapIsIoHi3Fn) := by
  intro var1 var2 fn1 fn2 γv γf
  refine QFnsRel.retFn fun x1 x2 hx => QEExprRel.ret (isIoRangeHi3_rel (QExprRel.var hx))

theorem addrMapCrossbarGold_eq :
    checkAigSeqEq (fastCompileQFnsToAigSeq (@addrMapCrossbarFn)) addrMapCrossbarGold = true := by
  decide +kernel
theorem addrMapCrossbarNl_wf : fastCheckElabWf addrMapCrossbarNl = true := by decide +kernel
theorem addrMapCrossbarImpl_eq :
    checkAigSeqEq (fastElabToAigerSeq addrMapCrossbarNl) addrMapCrossbarImpl = true := by
  decide +kernel

theorem addrMapIsIoGold_eq :
    checkAigSeqEq (fastCompileQFnsToAigSeq (@addrMapIsIoHi3Fn)) addrMapIsIoGold = true := by
  decide +kernel
theorem addrMapIsIoNl_wf : fastCheckElabWf addrMapIsIoHi3Nl = true := by decide +kernel
theorem addrMapIsIoImpl_eq :
    checkAigSeqEq (fastElabToAigerSeq addrMapIsIoHi3Nl) addrMapIsIoImpl = true := by
  decide +kernel

/-- Helper tactic closing a combinational `QFns` vs `ElabNetlist` goal via `runExec cecFdProc`. -/
private theorem comb_eval_to_quartz {In Out : QType}
    (fs : ∀ var fn, QFns var fn In Out) (hwf : QFns.Wf fs)
    {g0 : AigerSeq} (hg0 : checkAigSeqEq (fastCompileQFnsToAigSeq fs) g0 = true)
    {nl : ElabNetlist} (hnlWf : fastCheckElabWf nl = true)
    {g1 : AigerSeq} (hg1 : checkAigSeqEq (fastElabToAigerSeq nl) g1 = true)
    (hIn : nl.piIds.size = In.size) (hReg : nl.flops.size = 0) (hOut : nl.poSigs.size = Out.size)
    (heq : ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv) :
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
  intro x st
  let iv : Nat → Bool := fun k => if hk : k < In.size then (In.pack x).getLsbD k else false
  have hbitEq : ∀ j : Fin Out.size,
      evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st (j.cast hOut.symm) =
        ((flattenQFns fs).toSeqCircuit []).outFn (Bits.cast (sum_singleton In.size).symm
          (qtypeToBits In x)) (Bits.zero 0) (j.cast (sum_singleton Out.size).symm) := fun j => by
    have hEqJ := congrArg (fun xs : List Bool => xs.getD j.val false) (heq iv)
    have hLval : (g0.evalComb iv).getD j.val false =
        (g0.toSeqCircuit []).outFn (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L)
          ⟨j.val, by simpa [hO0] using j.isLt⟩ := by
      have hj0 : j.val < (g0.evalComb iv).length := by simp [AigerSeq.evalComb, hO0, j.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj0, Option.getD_some]
      simp [AigerSeq.evalComb, AigerSeq.toSeqCircuit]
    have hRval : (g1.evalComb iv).getD j.val false =
        (g1.toSeqCircuit []).outFn (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L)
          ⟨j.val, by rw [hO1, hOut]; exact j.isLt⟩ := by
      have hj1 : j.val < (g1.evalComb iv).length := by
        simp [AigerSeq.evalComb, hO1, hOut, j.isLt]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj1, Option.getD_some]
      simp [AigerSeq.evalComb, AigerSeq.toSeqCircuit]
    rw [hLval, hRval] at hEqJ
    have hC0 := hCirc0 []
    have hC1 := hCirc1 []
    have hOut1 : (g1.toSeqCircuit []).outFn (fun i : Fin g1.I => iv i.val) (Bits.zero g1.L)
        ⟨j.val, by rw [hO1, hOut]; exact j.isLt⟩ =
        evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st (j.cast hOut.symm) := by
      have hstEq : Bits.zero g1.L = Bits.cast hL1.symm st := by
        funext i; have := i.isLt; omega
      have hinEq : (fun i : Fin g1.I => iv i.val) =
          Bits.cast hI1.symm (Bits.cast hIn.symm (qtypeToBits In x)) := by
        funext i; have hi : i.val < In.size := by omega
        simp [iv, hi, Bits.cast, qtypeToBits]
      rw [hstEq, hinEq]
      cases g1 with | mk gI gL gO gA gLN gLR gOuts gAnds =>
      dsimp only at hI1 hL1 hO1 hC1 ⊢
      subst hI1 hL1 hO1
      rw [hC1]; rfl
    have hOut0 : (g0.toSeqCircuit []).outFn (fun i : Fin g0.I => iv i.val) (Bits.zero g0.L)
        ⟨j.val, by simpa [hO0] using j.isLt⟩ =
        ((flattenQFns fs).toSeqCircuit []).outFn
          (Bits.cast (sum_singleton In.size).symm (qtypeToBits In x)) (Bits.zero 0)
          (j.cast (sum_singleton Out.size).symm) := by
      have hinEq : (fun i : Fin g0.I => iv i.val) =
          Bits.cast hI0.symm (Bits.cast (sum_singleton In.size).symm (qtypeToBits In x)) := by
        funext i; have hi : i.val < In.size := by simp [hI0] at *; exact i.isLt
        simp [iv, hi, Bits.cast, qtypeToBits]
      rw [hinEq]
      cases g0 with | mk gI gL gO gA gLN gLR gOuts gAnds =>
      dsimp only at hI0 hL0 hO0 hC0 ⊢
      have hL0z : gL = 0 := by simpa using hL0
      subst hI0 hL0z hO0
      rw [hC0]; rfl
    rw [← hOut1, ← hOut0, hEqJ]
  have hflat := flattenQFns_sound fs hwf x
  have hstep : ((flattenQFns fs).toSeqCircuit []).outFn
      (Bits.cast (sum_singleton In.size).symm (qtypeToBits In x)) (Bits.zero 0) =
      Bits.cast (sum_singleton Out.size).symm (qtypeToBits Out
        ((fs QType.interp QType.interpFn).interp x)) := by
    funext j
    have hpackIn : packBits (ws := [In.size]) (In.pack x, ()) =
        Bits.cast (sum_singleton In.size).symm (qtypeToBits In x) := by
      funext i; have hi : i.val < In.size := by simpa using i.isLt
      simp [packBits, qtypeToBits, Bits.cast, hi]
    have hj : j.val < Out.size := by simpa using j.isLt
    change (packBits ((flattenQFns fs).evalComb (unpackBits _))) j = _
    rw [← hpackIn, unpackBits_packBits, hflat]
    simp [packBits, qtypeToBits, Bits.cast, hj]
  have hbitsEq : Bits.cast hOut (evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st) =
      qtypeToBits Out ((fs QType.interp QType.interpFn).interp x) := by
    funext j
    change evalNetlistOut nl (Bits.cast hIn.symm (qtypeToBits In x)) st (j.cast hOut.symm) = _
    rw [hbitEq j, hstep]; rfl
  rw [hbitsEq, qtypeOfBits_qtypeToBits]

/-- **Real Bao1x `AddrMap.decodeCrossbarAperture` vs Gate-Level Netlist (`runExec cecFdProc`).** -/
theorem addrMapCrossbar_eq_netlist :
    ∀ (x : (QType.bits 4).interp) (st : Bits addrMapCrossbarNl.flops.size),
      qtypeOfBits (.pair .bool AxiAperture.qtype)
        (Bits.cast (rfl : addrMapCrossbarNl.poSigs.size = (QType.pair .bool AxiAperture.qtype).size)
          (evalNetlistOut addrMapCrossbarNl
            (Bits.cast (rfl : addrMapCrossbarNl.piIds.size = (QType.bits 4).size).symm
              (qtypeToBits (.bits 4) x)) st)) =
        (addrMapCrossbarFn QType.interp QType.interpFn).interp x := by
  have hWf0 : addrMapCrossbarGold.Wf :=
    (compileWordToAigSeq_sound (flattenQFns (@addrMapCrossbarFn))
      (flattenQFns_checkWf (@addrMapCrossbarFn) addrMapCrossbarFn_wf)
      (fastCompileQFnsToAigSeq_eq _ (checkAigSeqEq_sound addrMapCrossbarGold_eq))).1
  have hWf1 : addrMapCrossbarImpl.Wf :=
    (fastElabToAigerSeq_toSeqCircuit_eq addrMapCrossbarNl_wf
      (checkAigSeqEq_sound addrMapCrossbarImpl_eq)).1
  have hComb : ∀ iv : Nat → Bool,
      addrMapCrossbarGold.evalComb iv = addrMapCrossbarImpl.evalComb iv := by
    jit_cecfd_comb addrMapCrossbarGold addrMapCrossbarImpl hWf0 hWf1
  exact comb_eval_to_quartz (@addrMapCrossbarFn) addrMapCrossbarFn_wf
    addrMapCrossbarGold_eq addrMapCrossbarNl_wf addrMapCrossbarImpl_eq rfl rfl rfl hComb

/-- **Real Bao1x `AddrMap.isIoRangeHi3` vs Gate-Level Netlist (`runExec cecFdProc`).** -/
theorem addrMapIsIoHi3_eq_netlist :
    ∀ (x : (QType.bits 3).interp) (st : Bits addrMapIsIoHi3Nl.flops.size),
      qtypeOfBits .bool
        (Bits.cast (rfl : addrMapIsIoHi3Nl.poSigs.size = QType.bool.size)
          (evalNetlistOut addrMapIsIoHi3Nl
            (Bits.cast (rfl : addrMapIsIoHi3Nl.piIds.size = (QType.bits 3).size).symm
              (qtypeToBits (.bits 3) x)) st)) =
        (addrMapIsIoHi3Fn QType.interp QType.interpFn).interp x := by
  have hWf0 : addrMapIsIoGold.Wf :=
    (compileWordToAigSeq_sound (flattenQFns (@addrMapIsIoHi3Fn))
      (flattenQFns_checkWf (@addrMapIsIoHi3Fn) addrMapIsIoHi3Fn_wf)
      (fastCompileQFnsToAigSeq_eq _ (checkAigSeqEq_sound addrMapIsIoGold_eq))).1
  have hWf1 : addrMapIsIoImpl.Wf :=
    (fastElabToAigerSeq_toSeqCircuit_eq addrMapIsIoNl_wf
      (checkAigSeqEq_sound addrMapIsIoImpl_eq)).1
  have hComb : ∀ iv : Nat → Bool, addrMapIsIoGold.evalComb iv = addrMapIsIoImpl.evalComb iv := by
    jit_cecfd_comb addrMapIsIoGold addrMapIsIoImpl hWf0 hWf1
  exact comb_eval_to_quartz (@addrMapIsIoHi3Fn) addrMapIsIoHi3Fn_wf
    addrMapIsIoGold_eq addrMapIsIoNl_wf addrMapIsIoImpl_eq rfl rfl rfl hComb

end

/-! ## 4. Real Bao1x Leaf Unit #3: `Arch.VexRiscv.Lsu` Combinational Cones -/

@[expose] public section

/-- Minimized gate-level `ElabNetlist` for `VexRiscv.Lsu.lsuByteMaskMod` (replacing barrel shift
with direct 4-lane SOP synthesis).
Inputs (tail-low `LsuAddrSizeIn`): `pi[0] = size[0]`, `pi[1] = size[1]`, `pi[2] = va[0]`,
`pi[3] = va[1]`. -/
def lsuByteMaskNl : ElabNetlist where
  numNets := 12
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 6, .net 7, .net 10, .net 11]
  flops := #[]
  drivers :=
    [ { outId := 4,  expr := .not (.net 3) }                                -- ~va[1]
    , { outId := 5,  expr := .not (.net 2) }                                -- ~va[0]
    , { outId := 6,  expr := .and (.net 4) (.net 5) }                       -- m[0]
    , { outId := 7,  expr := .and (.net 4) (.or (.net 2) (.or (.net 1) (.net 0))) } -- m[1]
    , { outId := 8,  expr := .and (.net 3) (.net 5) }                       -- va==10
    , { outId := 9,  expr := .and (.net 4) (.or (.net 1) (.and (.net 2) (.net 0))) }
    , { outId := 10, expr := .or (.net 8) (.net 9) }                        -- m[2]
    , { outId := 11, expr := .or (.net 1) (.and (.net 3) (.or (.net 2) (.net 0))) } ] -- m[3]
  blackboxes := []

/-- Minimized XOR-factored gate-level `ElabNetlist` for `VexRiscv.Lsu.lsuIsMisalignedMod`. -/
def lsuIsMisalignedNl : ElabNetlist where
  numNets := 7
  piIds := #[0, 1, 2, 3]
  poSigs := #[.net 6]
  flops := #[]
  drivers :=
    [ { outId := 4, expr := .xor (.net 1) (.net 0) }                  -- size[1] ^ size[0]
    , { outId := 5, expr := .or (.net 2) (.and (.net 1) (.net 3)) }   -- va[0] | (size[1] & va[1])
    , { outId := 6, expr := .and (.net 4) (.net 5) } ]
  blackboxes := []

def lsuByteMaskGold : AigerSeq := (fastCompileQFnsToAigSeq lsuByteMaskMod.body).getD default
def lsuByteMaskImpl : AigerSeq := (fastElabToAigerSeq lsuByteMaskNl).getD default
def lsuMisalignedGold : AigerSeq := (fastCompileQFnsToAigSeq lsuIsMisalignedMod.body).getD default
def lsuMisalignedImpl : AigerSeq := (fastElabToAigerSeq lsuIsMisalignedNl).getD default

end

public section

theorem lsuByteMaskGold_eq :
    checkAigSeqEq (fastCompileQFnsToAigSeq lsuByteMaskMod.body) lsuByteMaskGold = true := by
  decide +kernel
theorem lsuByteMaskNl_wf : fastCheckElabWf lsuByteMaskNl = true := by decide +kernel
theorem lsuByteMaskImpl_eq :
    checkAigSeqEq (fastElabToAigerSeq lsuByteMaskNl) lsuByteMaskImpl = true := by
  decide +kernel

theorem lsuMisalignedGold_eq :
    checkAigSeqEq (fastCompileQFnsToAigSeq lsuIsMisalignedMod.body) lsuMisalignedGold = true := by
  decide +kernel
theorem lsuMisalignedNl_wf : fastCheckElabWf lsuIsMisalignedNl = true := by decide +kernel
theorem lsuMisalignedImpl_eq :
    checkAigSeqEq (fastElabToAigerSeq lsuIsMisalignedNl) lsuMisalignedImpl = true := by
  decide +kernel

/-- **Real Bao1x `VexRiscv.Lsu.lsuByteMaskMod` vs Gate-Level Netlist (`runExec cecFdProc`).** -/
theorem lsuByteMask_eq_netlist :
    ∀ (x : LsuAddrSizeIn.interp) (st : Bits lsuByteMaskNl.flops.size),
      qtypeOfBits (.bits 4)
        (Bits.cast (rfl : lsuByteMaskNl.poSigs.size = (QType.bits 4).size)
          (evalNetlistOut lsuByteMaskNl
            (Bits.cast (rfl : lsuByteMaskNl.piIds.size = LsuAddrSizeIn.size).symm
              (qtypeToBits LsuAddrSizeIn x)) st)) =
        (lsuByteMaskMod.body QType.interp QType.interpFn).interp x := by
  have hWf0 : lsuByteMaskGold.Wf :=
    (compileWordToAigSeq_sound (flattenQFns lsuByteMaskMod.body)
      (flattenQFns_checkWf lsuByteMaskMod.body lsuByteMaskMod_wf)
      (fastCompileQFnsToAigSeq_eq _ (checkAigSeqEq_sound lsuByteMaskGold_eq))).1
  have hWf1 : lsuByteMaskImpl.Wf :=
    (fastElabToAigerSeq_toSeqCircuit_eq lsuByteMaskNl_wf
      (checkAigSeqEq_sound lsuByteMaskImpl_eq)).1
  have hComb : ∀ iv : Nat → Bool, lsuByteMaskGold.evalComb iv = lsuByteMaskImpl.evalComb iv := by
    jit_cecfd_comb lsuByteMaskGold lsuByteMaskImpl hWf0 hWf1
  exact comb_eval_to_quartz lsuByteMaskMod.body lsuByteMaskMod_wf
    lsuByteMaskGold_eq lsuByteMaskNl_wf lsuByteMaskImpl_eq rfl rfl rfl hComb

/-- **Real Bao1x `VexRiscv.Lsu.lsuIsMisalignedMod` vs Gate-Level Netlist (`runExec cecFdProc`).** -/
theorem lsuIsMisaligned_eq_netlist :
    ∀ (x : LsuAddrSizeIn.interp) (st : Bits lsuIsMisalignedNl.flops.size),
      qtypeOfBits .bool
        (Bits.cast (rfl : lsuIsMisalignedNl.poSigs.size = QType.bool.size)
          (evalNetlistOut lsuIsMisalignedNl
            (Bits.cast (rfl : lsuIsMisalignedNl.piIds.size = LsuAddrSizeIn.size).symm
              (qtypeToBits LsuAddrSizeIn x)) st)) =
        (lsuIsMisalignedMod.body QType.interp QType.interpFn).interp x := by
  have hWf0 : lsuMisalignedGold.Wf :=
    (compileWordToAigSeq_sound (flattenQFns lsuIsMisalignedMod.body)
      (flattenQFns_checkWf lsuIsMisalignedMod.body lsuIsMisalignedMod_wf)
      (fastCompileQFnsToAigSeq_eq _ (checkAigSeqEq_sound lsuMisalignedGold_eq))).1
  have hWf1 : lsuMisalignedImpl.Wf :=
    (fastElabToAigerSeq_toSeqCircuit_eq lsuMisalignedNl_wf
      (checkAigSeqEq_sound lsuMisalignedImpl_eq)).1
  have hComb : ∀ iv : Nat → Bool,
      lsuMisalignedGold.evalComb iv = lsuMisalignedImpl.evalComb iv := by
    jit_cecfd_comb lsuMisalignedGold lsuMisalignedImpl hWf0 hWf1
  exact comb_eval_to_quartz lsuIsMisalignedMod.body lsuIsMisalignedMod_wf
    lsuMisalignedGold_eq lsuMisalignedNl_wf lsuMisalignedImpl_eq rfl rfl rfl hComb

end

/-! ## 5. Axiom Printouts & Compile-Time Hygiene Gate (`<= std3` + `_native_obs` ONLY) -/

#print axioms dualPipe_bv_traceEquiv
#print axioms dualPipe_bv_traceEquiv_batch
#print axioms dualPipe_bv_traceEquiv_coi_trimmed
#print axioms fdreCosim_bv_traceEquiv
#print axioms addrMapCrossbar_eq_netlist
#print axioms lsuByteMask_eq_netlist
#print axioms lsuIsMisaligned_eq_netlist
#print axioms fdreCosim_mutant_nonequiv

/-- info: 'SyntheticCec.fdreCosim_mutant_equiv_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms fdreCosim_mutant_equiv_rejected

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 1 || (imgs == 0 && fms == 1) do
    throwError "expected imgs=1 (native) or flat=1 (interp), got ({imgs},{fms})"
  -- Composed 3-shard TraceEquiv theorems must depend on 3 observation axioms!
  auditStd3PlusNativeObs [``dualPipe_bv_traceEquiv, ``dualPipe_cecSeq_traceEquiv,
    ``dualPipe_bv_traceEquiv_batch, ``dualPipe_bv_traceEquiv_coi_trimmed] 3
  -- Single-shot Bao1x leaf & negative-control theorems must depend on 1 observation axiom!
  auditStd3PlusNativeObs [``fdreCosim_bv_traceEquiv, ``fdreCosim_cecSeq_traceEquiv,
    ``fdreCosim_mutant_nonequiv, ``addrMapCrossbar_eq_netlist, ``addrMapIsIoHi3_eq_netlist,
    ``lsuByteMask_eq_netlist, ``lsuIsMisaligned_eq_netlist] 1
  let mode := if imgs == 1 then "native" else "interp"
  IO.println <|
    s!"SyntheticCec OK: mode={mode}, loadedImages={imgs}, loadedFlat={fms}, " ++
    "dualPipe_shards=3, all_std3_plus_obs=true"

end SyntheticCec
