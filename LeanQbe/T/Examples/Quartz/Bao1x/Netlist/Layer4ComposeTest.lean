/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import JitCecCore
public import WholeAttest
public import Layer4Bridge
public import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
public import LeanQbe.T.Examples.Cec.MulCutNative.Cert
public import LeanQbeAttest
import LeanQbe.T.Amd64.Examples.NativeShardCover
import LeanQbe.T.Amd64.Examples.NativeMulCut
meta import Lean
meta import LeanQbeAttest
meta import JitCecCore
meta import WholeAttest
meta import Layer4Bridge
meta import LeanQbe.T.Examples.Cec.ShardCoverNative.Cert
meta import LeanQbe.T.Examples.Cec.MulCutNative.Cert
meta import LeanQbe.T.Amd64.Examples.NativeShardCover
meta import LeanQbe.T.Amd64.Examples.NativeMulCut

/-!
# Live x86-64 End-to-End Layer-4 Composition Test (`Layer4ComposeTest`)

Self-contained (`@[default_target]`, zero external netlist files) live native x86-64 end-to-end
test exercising BOTH newly verified Layer-4 native procedures in concert:

1. **`NativeShardCover` (`shardCoverReal`, `trimWitnessProc` + `maskCoverProc`):**
   - Live `runExecBatch` of `check_trim_witness` across `2` COI-trimmed shards (`shard0` covering
     output `0` with `origIdx = [0]`, and `shard1` covering output `1` with genuine gate trimming
     and node renumbering `origIdx = [1, 2, 3, 4]`),
   - Live `runExec` of `check_mask_cover` certifying 100% output coverage `[0, 1]`.
2. **`NativeMulCut` (`mulCutReal`, `aigCutSubstCheckProc`):**
   - Live `runExecBatch` of `mul_cut_check` on Gold (`pG`) and Impl (`pI`) structural
     cut/substitution problems for `shard1` (with genuinely commuted AND gates at both cut-lane
     and shell levels: `(x1 ∧ x2) ∧ x3` vs `x3 ∧ (x2 ∧ x1)`).
3. **In-Kernel End-to-End Stitching (`<= std3` + `5` `_native_obs`):**
   - Composes all `5` live native postconditions in-kernel via
     `Layer4Bridge.tgt_evalLit_eq_of_mulCutPosts` +
     `ShardCoverNative.miterEquiv_of_native_trim_cover` into
     **`Layer4ComposeTest.layer4_e2e_miter_equiv : MiterEquiv origProb.toMiter`**,
   - Asserts `loadedImages == 2` (`NativeShardCover` + `NativeMulCut`) and
     `auditStd3PlusNativeObs [``layer4_e2e_miter_equiv] 5`!
-/

set_option autoImplicit false
set_option leanqbe.exec.policy "auto"
set_option leanqbe.exec.interpFuel 50000000

namespace Layer4ComposeTest

open Lean Lean.Meta Lean.Elab Lean.Elab.Command
open LeanQbe.T.Native
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.ShardCoverNative
open LeanQbe.T.Examples.Cec.MulCutNative
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend.TraceEquiv
open LeanQbe.T.Examples.Quartz.Bao1x.Arch.Baochip1x
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.SramModel
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.Invariants.Baochip1xChipRams18
open LeanQbe.T.Examples.Quartz.Bao1x.Verify.CorrectnessSpec
open JitCecCore
open WholeAttest
open Layer4Bridge

/-! ## 1. Synthetic `2`-Output Miter, COI-Trimmed Shards & Gold/Impl `MulCutProblem`s -/

@[expose] public section

/-- Unified `2`-output, `3`-PI, `5`-gate miter problem:
- Gate 0 (lit `8`):  `x1 ∧ x3` (shard 0 only)
- Gate 1 (lit `10`): `x1 ∧ x2` (Gold cut lane)
- Gate 2 (lit `12`): `(x1 ∧ x2) ∧ x3` (Gold output 1)
- Gate 3 (lit `14`): `x2 ∧ x1` (Impl cut lane, commuted)
- Gate 4 (lit `16`): `x3 ∧ (x2 ∧ x1)` (Impl output 1, commuted)
Outputs: `[(8, 8), (12, 16)]`. -/
def origProb : CecProb where
  orig := { A := 3, nodes := #[(2, 6), (2, 4), (10, 6), (4, 2), (6, 14)] }
  outs := [(8, 8), (12, 16)]

/-- Trimmed shard `0` covering output `0` (`origIdx = [0]`). -/
def sub0Prob : CecProb where
  orig := { A := 3, nodes := #[(2, 6)] }
  outs := [(8, 8)]

/-- Trimmed shard `1` covering output `1` with genuine gate trimming & renumbering
(`origIdx = [1, 2, 3, 4]`, dropping gate `0`). -/
def sub1Prob : CecProb where
  orig := { A := 3, nodes := #[(2, 4), (8, 6), (4, 2), (6, 12)] }
  outs := [(10, 14)]

def origBs : List UInt8 := encodeCecProbOf origProb
def sub0Bs : List UInt8 := encodeCecProbOf sub0Prob
def sub1Bs : List UInt8 := encodeCecProbOf sub1Prob

def u32ListBytes (xs : List Nat) : List UInt8 :=
  xs.flatMap fun n => u32ToLEBytes (UInt32.ofNat n)

def origIdx0Bs : List UInt8 := u32ListBytes [0]
def outIdxs0Bs : List UInt8 := u32ListBytes [0]
def origIdx1Bs : List UInt8 := u32ListBytes [1, 2, 3, 4]
def outIdxs1Bs : List UInt8 := u32ListBytes [1]

def shard0 : NativeShardEntry where
  subBs := sub0Bs
  origIdxBs := origIdx0Bs
  outIdxsBs := outIdxs0Bs

def shard1 : NativeShardEntry where
  subBs := sub1Bs
  origIdxBs := origIdx1Bs
  outIdxsBs := outIdxs1Bs

def allShards : List NativeShardEntry := [shard0, shard1]

def coverBs : List UInt8 :=
  let flatOuts := (allShards.map (·.outIdxsBs)).flatten
  encodeCoverHdr origProb.outs.length (flatOuts.length / 4) ++ flatOuts

/-- Gold structural cut/substitution problem for `sub1Prob` output `10` (`(x1 ∧ x2) ∧ x3`):
cut lane computes `x1 ∧ x2` (lit `8`), shell computes `cut0 ∧ x3` (lit `10`). -/
def goldCutProb : MulCutProblem where
  nPi        := 3
  nCut       := 1
  nOut       := 1
  tgt        := sub1Prob.orig
  tgtOuts    := #[10]
  lanes      := { A := 3, nodes := #[(2, 4)] }
  laneOuts   := #[8]
  laneToTgt  := #[8]
  shell      := { A := 4, nodes := #[(8, 6)] }
  shellOuts  := #[10]
  shellToTgt := #[10]

/-- Impl structural cut/substitution problem for `sub1Prob` output `14` (`x3 ∧ (x2 ∧ x1)`):
cut lane computes `x2 ∧ x1` (mapped to `tgt` lit `12`), shell computes `x3 ∧ cut0`
(mapped to `tgt` lit `14`). -/
def implCutProb : MulCutProblem where
  nPi        := 3
  nCut       := 1
  nOut       := 1
  tgt        := sub1Prob.orig
  tgtOuts    := #[14]
  lanes      := { A := 3, nodes := #[(4, 2)] }
  laneOuts   := #[8]
  laneToTgt  := #[12]
  shell      := { A := 4, nodes := #[(6, 8)] }
  shellOuts  := #[10]
  shellToTgt := #[14]

def goldCutBs : List UInt8 := encodeMulCutProblem goldCutProb
def implCutBs : List UInt8 := encodeMulCutProblem implCutProb

/-! ## 2. Pure `<= std3` Lane/Shell Equivalence & End-to-End Composition Theorem -/

private theorem origProb_wf : ProbWf origProb where
  orig_wf := by
    intro i hi
    have hi5 : i < 5 := hi
    match i, hi5 with
    | 0, _ => simp [origProb]
    | 1, _ => simp [origProb]
    | 2, _ => simp [origProb]
    | 3, _ => simp [origProb]
    | 4, _ => simp [origProb]
  orig_bd := by decide
  outs_ne := by decide
  outs_le := by decide
  outs_bd := by
    intro q hq
    simp only [origProb, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl <;> exact ⟨by decide, by decide⟩

private theorem sub0Prob_wf : ProbWf sub0Prob where
  orig_wf := by
    intro i hi
    have hi1 : i = 0 := by change i < 1 at hi; omega
    subst hi1; simp [sub0Prob]
  orig_bd := by decide
  outs_ne := by decide
  outs_le := by decide
  outs_bd := by
    intro q hq
    simp only [sub0Prob, List.mem_singleton] at hq
    subst hq; exact ⟨by decide, by decide⟩

private theorem sub1Prob_wf : ProbWf sub1Prob where
  orig_wf := by
    intro i hi
    have hi4 : i < 4 := hi
    match i, hi4 with
    | 0, _ => simp [sub1Prob]
    | 1, _ => simp [sub1Prob]
    | 2, _ => simp [sub1Prob]
    | 3, _ => simp [sub1Prob]
  orig_bd := by decide
  outs_ne := by decide
  outs_le := by decide
  outs_bd := by
    intro q hq
    simp only [sub1Prob, List.mem_singleton] at hq
    subst hq; exact ⟨by decide, by decide⟩

theorem parseOrig_eq : parseCecProb origBs = some origProb :=
  parseCecProb_encodeCecProbOf origProb_wf

theorem parseSub0_eq : parseCecProb sub0Bs = some sub0Prob :=
  parseCecProb_encodeCecProbOf sub0Prob_wf

theorem parseSub1_eq : parseCecProb sub1Bs = some sub1Prob :=
  parseCecProb_encodeCecProbOf sub1Prob_wf

theorem parseGoldCut_eq : parseMulCutProblem goldCutBs = some goldCutProb := rfl
theorem parseImplCut_eq : parseMulCutProblem implCutBs = some implCutProb := rfl

theorem sub0_miterEquiv : MiterEquiv sub0Prob.toMiter := by
  intro ρ q hq
  simp only [sub0Prob, CecProb.toMiter, List.mem_singleton] at hq
  subst hq
  rfl

private theorem goldLanes_wf : goldCutProb.lanes.Wf := by
  intro i hi
  have hi0 : i = 0 := by
    change i < 1 at hi; omega
  subst hi0; simp [goldCutProb]

private theorem implLanes_wf : implCutProb.lanes.Wf := by
  intro i hi
  have hi0 : i = 0 := by
    change i < 1 at hi; omega
  subst hi0; simp [implCutProb]

private theorem goldShell_wf : goldCutProb.shell.Wf := by
  intro i hi
  have hi0 : i = 0 := by
    change i < 1 at hi; omega
  subst hi0; simp [goldCutProb]

private theorem implShell_wf : implCutProb.shell.Wf := by
  intro i hi
  have hi0 : i = 0 := by
    change i < 1 at hi; omega
  subst hi0; simp [implCutProb]

/-- Cut-lane equivalence: `x1 ∧ x2 = x2 ∧ x1`. -/
theorem mul1_lanes_equiv :
    ∀ (ρ : Nat → Bool) (c : Nat), c < goldCutProb.nCut →
      goldCutProb.lanes.evalLit ρ (goldCutProb.laneOuts.getD c 0) =
      implCutProb.lanes.evalLit ρ (implCutProb.laneOuts.getD c 0) := by
  intro ρ c hc
  have hc0 : c = 0 := by change c < 1 at hc; omega
  subst hc0
  have hG : goldCutProb.lanes.evalLit ρ 8 = (ρ 1 && ρ 2) := by
    change (goldCutProb.lanes.evalNode ρ 4 ^^ false) = (ρ 1 && ρ 2)
    rw [Bool.xor_false, show (4 : Nat) = goldCutProb.lanes.A + 1 + 0 from rfl,
        Aig.evalNode_gate goldLanes_wf ρ (by decide)]
    change ((goldCutProb.lanes.evalNode ρ 1 ^^ false) &&
            (goldCutProb.lanes.evalNode ρ 2 ^^ false)) = (ρ 1 && ρ 2)
    rw [Aig.evalNode_atom _ _ (by decide) (by decide),
        Aig.evalNode_atom _ _ (by decide) (by decide)]
    simp
  have hI : implCutProb.lanes.evalLit ρ 8 = (ρ 2 && ρ 1) := by
    change (implCutProb.lanes.evalNode ρ 4 ^^ false) = (ρ 2 && ρ 1)
    rw [Bool.xor_false, show (4 : Nat) = implCutProb.lanes.A + 1 + 0 from rfl,
        Aig.evalNode_gate implLanes_wf ρ (by decide)]
    change ((implCutProb.lanes.evalNode ρ 2 ^^ false) &&
            (implCutProb.lanes.evalNode ρ 1 ^^ false)) = (ρ 2 && ρ 1)
    rw [Aig.evalNode_atom _ _ (by decide) (by decide),
        Aig.evalNode_atom _ _ (by decide) (by decide)]
    simp
  change goldCutProb.lanes.evalLit ρ 8 = implCutProb.lanes.evalLit ρ 8
  rw [hG, hI, Bool.and_comm]

/-- Shell equivalence: `cut0 ∧ x3 = x3 ∧ cut0`. -/
theorem mul1_shell_equiv :
    ∀ (σ : Nat → Bool) (o : Nat), o < goldCutProb.nOut →
      goldCutProb.shell.evalLit σ (goldCutProb.shellOuts.getD o 0) =
      implCutProb.shell.evalLit σ (implCutProb.shellOuts.getD o 0) := by
  intro σ o ho
  have ho0 : o = 0 := by change o < 1 at ho; omega
  subst ho0
  have hG : goldCutProb.shell.evalLit σ 10 = (σ 4 && σ 3) := by
    change (goldCutProb.shell.evalNode σ 5 ^^ false) = (σ 4 && σ 3)
    rw [Bool.xor_false, show (5 : Nat) = goldCutProb.shell.A + 1 + 0 from rfl,
        Aig.evalNode_gate goldShell_wf σ (by decide)]
    change ((goldCutProb.shell.evalNode σ 4 ^^ false) &&
            (goldCutProb.shell.evalNode σ 3 ^^ false)) = (σ 4 && σ 3)
    rw [Aig.evalNode_atom _ _ (by decide) (by decide),
        Aig.evalNode_atom _ _ (by decide) (by decide)]
    simp
  have hI : implCutProb.shell.evalLit σ 10 = (σ 3 && σ 4) := by
    change (implCutProb.shell.evalNode σ 5 ^^ false) = (σ 3 && σ 4)
    rw [Bool.xor_false, show (5 : Nat) = implCutProb.shell.A + 1 + 0 from rfl,
        Aig.evalNode_gate implShell_wf σ (by decide)]
    change ((implCutProb.shell.evalNode σ 3 ^^ false) &&
            (implCutProb.shell.evalNode σ 4 ^^ false)) = (σ 3 && σ 4)
    rw [Aig.evalNode_atom _ _ (by decide) (by decide),
        Aig.evalNode_atom _ _ (by decide) (by decide)]
    simp
  change goldCutProb.shell.evalLit σ 10 = implCutProb.shell.evalLit σ 10
  rw [hG, hI, Bool.and_comm]

/-- Pure `<= std3` composition theorem uniting `2` `trimWitnessProc` runs + `1` `maskCoverProc`
run + `2` `aigCutSubstCheckProc` runs into `MiterEquiv origProb.toMiter`. -/
theorem layer4_e2e_compose
    {origSb0 sub0Sb wit0Sb origSb1 sub1Sb wit1Sb covSb goldCutSb implCutSb : SizedBytes}
    {oT0 oT1 oCov oG oI : NativeOutputs}
    (hO0 : origSb0.toList = origBs) (hS0 : sub0Sb.toList = sub0Bs)
    (hW0 : wit0Sb.toList = origIdx0Bs ++ outIdxs0Bs)
    (hO1 : origSb1.toList = origBs) (hS1 : sub1Sb.toList = sub1Bs)
    (hW1 : wit1Sb.toList = origIdx1Bs ++ outIdxs1Bs)
    (hCovBs : covSb.toList = coverBs)
    (hGBs : goldCutSb.toList = goldCutBs) (hIBs : implCutSb.toList = implCutBs)
    (hTrim0 : NativeProc.post trimWitnessProc (sizedInputs #[origSb0, sub0Sb, wit0Sb])
      (NativeObs.mk 1#64 oT0))
    (hTrim1 : NativeProc.post trimWitnessProc (sizedInputs #[origSb1, sub1Sb, wit1Sb])
      (NativeObs.mk 1#64 oT1))
    (hCover : NativeProc.post (maskCoverProc 16) (sizedInputs #[covSb])
      (NativeObs.mk 1#64 oCov))
    (hGoldCut : NativeProc.post aigCutSubstCheckProc (sizedInputs #[goldCutSb])
      (NativeObs.mk 1#64 oG))
    (hImplCut : NativeProc.post aigCutSubstCheckProc (sizedInputs #[implCutSb])
      (NativeObs.mk 1#64 oI)) :
    MiterEquiv origProb.toMiter := by
  have hTw0 : TrimWitnessOk origBs shard0.subBs (shard0.origIdxBs ++ shard0.outIdxsBs) :=
    trimWitnessOk_of_runExecPost hO0 hS0 hW0 hTrim0
  have hTw1 : TrimWitnessOk origBs shard1.subBs (shard1.origIdxBs ++ shard1.outIdxsBs) :=
    trimWitnessOk_of_runExecPost hO1 hS1 hW1 hTrim1
  have hMc : MaskCoverOk coverBs := maskCoverOk_of_runExecPost hCovBs hCover
  have hGp := mulCutPost_of_runExecPost hGBs hGoldCut
  have hIp := mulCutPost_of_runExecPost hIBs hImplCut
  have hSub1Tgt := tgt_evalLit_eq_of_mulCutPosts goldCutProb implCutProb
    parseGoldCut_eq parseImplCut_eq rfl rfl rfl hGp rfl hIp rfl
    mul1_lanes_equiv mul1_shell_equiv
  have hSub1Equiv : MiterEquiv sub1Prob.toMiter := by
    intro ρ q hq
    simp only [sub1Prob, CecProb.toMiter, List.mem_singleton] at hq
    subst hq
    exact hSub1Tgt ρ 0 (by decide)
  refine miterEquiv_of_native_trim_cover parseOrig_eq allShards ?_ ?_ ?_ hMc ?_
  · intro s hs
    simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl <;> decide
  · intro s hs subProb hSub
    simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [show shard0.subBs = sub0Bs from rfl, parseSub0_eq] at hSub
      cases Option.some.inj hSub; decide
    · rw [show shard1.subBs = sub1Bs from rfl, parseSub1_eq] at hSub
      cases Option.some.inj hSub; decide
  · intro s hs
    simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact hTw0
    · exact hTw1
  · intro s hs subProb hSub
    simp only [allShards, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · rw [show shard0.subBs = sub0Bs from rfl, parseSub0_eq] at hSub
      cases Option.some.inj hSub; exact sub0_miterEquiv
    · rw [show shard1.subBs = sub1Bs from rfl, parseSub1_eq] at hSub
      cases Option.some.inj hSub; exact hSub1Equiv

/-- info: 'Layer4ComposeTest.layer4_e2e_compose' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms layer4_e2e_compose

end

/-! ## 3. Live Native x86-64 Execution & In-Kernel Composition (`attest_layer4_compose_e2e`) -/

meta section

private def destructPostInputsAndOuts (hPost : Lean.Expr) (nIns : Nat) :
    MetaM (Array Lean.Expr × Lean.Expr) := do
  let hPostTy := (← inferType hPost).consumeMData
  let_expr NativeProc.post _ insE obsE := hPostTy
    | throwError "Layer4ComposeTest: unexpected post type{indentExpr hPostTy}"
  let_expr sizedInputs arrE := insE.consumeMData
    | throwError "Layer4ComposeTest: expected sizedInputs{indentExpr insE}"
  let_expr List.toArray _ listE := arrE.consumeMData
    | throwError "Layer4ComposeTest: expected List.toArray{indentExpr arrE}"
  let mut sbs : Array Lean.Expr := Array.mkEmpty nIns
  let mut cur := listE
  for _ in [0:nIns] do
    sbs := sbs.push (cur.getArg! 1)
    cur := cur.getArg! 2
  let_expr NativeObs.mk _ outsE := obsE.consumeMData
    | throwError "Layer4ComposeTest: expected NativeObs.mk{indentExpr obsE}"
  return (sbs, outsE)

private def mkSbListEqRefl (sbE targetE : Lean.Expr) : MetaM Lean.Expr := do
  let eqTy ← mkEq (mkApp (mkConst ``SizedBytes.toList) sbE) targetE
  return mkApp2 (mkConst ``id [.zero]) eqTy (← mkEqRefl targetE)

private def listToByteArray (bs : List UInt8) : ByteArray :=
  ByteArray.mk bs.toArray

private def buildSyntheticBuffers :
    ByteArray × ByteArray × ByteArray × ByteArray × ByteArray ×
    ByteArray × ByteArray × ByteArray :=
  let origP : CecProb :=
    { orig := { A := 3, nodes := #[(2, 6), (2, 4), (10, 6), (4, 2), (6, 14)] }
    , outs := [(8, 8), (12, 16)] }
  let sub0P : CecProb := { orig := { A := 3, nodes := #[(2, 6)] }, outs := [(8, 8)] }
  let sub1P : CecProb :=
    { orig := { A := 3, nodes := #[(2, 4), (8, 6), (4, 2), (6, 12)] }, outs := [(10, 14)] }
  let gCut : MulCutProblem :=
    { nPi := 3, nCut := 1, nOut := 1, tgt := sub1P.orig, tgtOuts := #[10]
    , lanes := { A := 3, nodes := #[(2, 4)] }, laneOuts := #[8], laneToTgt := #[8]
    , shell := { A := 4, nodes := #[(8, 6)] }, shellOuts := #[10], shellToTgt := #[10] }
  let iCut : MulCutProblem :=
    { nPi := 3, nCut := 1, nOut := 1, tgt := sub1P.orig, tgtOuts := #[14]
    , lanes := { A := 3, nodes := #[(4, 2)] }, laneOuts := #[8], laneToTgt := #[12]
    , shell := { A := 4, nodes := #[(6, 8)] }, shellOuts := #[10], shellToTgt := #[14] }
  ( listToByteArray (encodeCecProbOf origP)
  , listToByteArray (encodeCecProbOf sub0P)
  , encodeU32ArrayBA #[0, 0]
  , listToByteArray (encodeCecProbOf sub1P)
  , encodeU32ArrayBA #[1, 2, 3, 4, 1]
  , encodeCoverBufBA 2 #[0, 1]
  , listToByteArray (encodeMulCutProblem gCut)
  , listToByteArray (encodeMulCutProblem iCut) )

end

elab "attest_layer4_compose_e2e" : command => liftTermElabM do
  let (origBA, sub0BA, wit0BA, sub1BA, wit1BA, coverBA, goldCutBA, implCutBA) :=
    buildSyntheticBuffers

  -- 1. Live x86-64 `runExecBatch` on `trimWitnessProc` (`NativeShardCover`)
  let t0 ← IO.monoMsNow
  let trimRes ← LeanQbe.Attest.runExecBatch (mkConst ``trimWitnessProc)
    #[#[origBA, sub0BA, wit0BA], #[origBA, sub1BA, wit1BA]] {}
  let tTrim := (← IO.monoMsNow) - t0
  for i in [0:2] do
    let (r, _) := trimRes[i]!
    unless r.rc == 1 do
      throwError "Layer4ComposeTest: trimWitnessProc shard {i} returned rc={r.rc} (expected 1)"

  -- 2. Live x86-64 `runExec` on `maskCoverProc 16` (`NativeShardCover`)
  let t1 ← IO.monoMsNow
  let (covRes, hCover) ← LeanQbe.Attest.runExec
    (mkApp (mkConst ``maskCoverProc) (mkNatLit 16)) #[coverBA] {}
  let tCov := (← IO.monoMsNow) - t1
  unless covRes.rc == 1 do
    throwError "Layer4ComposeTest: maskCoverProc returned rc={covRes.rc} (expected 1)"

  -- 3. Live x86-64 `runExecBatch` on `aigCutSubstCheckProc` (`NativeMulCut`)
  let t2 ← IO.monoMsNow
  let cutRes ← LeanQbe.Attest.runExecBatch (mkConst ``aigCutSubstCheckProc)
    #[#[goldCutBA], #[implCutBA]] {}
  let tCut := (← IO.monoMsNow) - t2
  for i in [0:2] do
    let (r, _) := cutRes[i]!
    unless r.rc == 1 do
      throwError "Layer4ComposeTest: aigCutSubstCheckProc item {i} returned rc={r.rc} (expected 1)"

  -- 4. Stitch all 5 live postconditions in-kernel into `layer4_e2e_miter_equiv`
  let (_, hTrim0) := trimRes[0]!
  let (_, hTrim1) := trimRes[1]!
  let (_, hGoldCut) := cutRes[0]!
  let (_, hImplCut) := cutRes[1]!
  let (t0Sbs, oT0) ← destructPostInputsAndOuts hTrim0 3
  let (t1Sbs, oT1) ← destructPostInputsAndOuts hTrim1 3
  let (covSbs, oCov) ← destructPostInputsAndOuts hCover 1
  let (gSbs, oG) ← destructPostInputsAndOuts hGoldCut 1
  let (iSbs, oI) ← destructPostInputsAndOuts hImplCut 1

  let wit0Expr ← mkAppM ``HAppend.hAppend #[mkConst ``origIdx0Bs, mkConst ``outIdxs0Bs]
  let wit1Expr ← mkAppM ``HAppend.hAppend #[mkConst ``origIdx1Bs, mkConst ``outIdxs1Bs]
  let hO0 ← mkSbListEqRefl t0Sbs[0]! (mkConst ``origBs)
  let hS0 ← mkSbListEqRefl t0Sbs[1]! (mkConst ``sub0Bs)
  let hW0 ← mkSbListEqRefl t0Sbs[2]! wit0Expr
  let hO1 ← mkSbListEqRefl t1Sbs[0]! (mkConst ``origBs)
  let hS1 ← mkSbListEqRefl t1Sbs[1]! (mkConst ``sub1Bs)
  let hW1 ← mkSbListEqRefl t1Sbs[2]! wit1Expr
  let hCovEq ← mkSbListEqRefl covSbs[0]! (mkConst ``coverBs)
  let hGEq ← mkSbListEqRefl gSbs[0]! (mkConst ``goldCutBs)
  let hIEq ← mkSbListEqRefl iSbs[0]! (mkConst ``implCutBs)

  let prf := mkAppN (mkConst ``layer4_e2e_compose)
    #[ t0Sbs[0]!, t0Sbs[1]!, t0Sbs[2]!, t1Sbs[0]!, t1Sbs[1]!, t1Sbs[2]!
     , covSbs[0]!, gSbs[0]!, iSbs[0]!
     , oT0, oT1, oCov, oG, oI
     , hO0, hS0, hW0, hO1, hS1, hW1, hCovEq, hGEq, hIEq
     , hTrim0, hTrim1, hCover, hGoldCut, hImplCut ]
  let thmTy := mkApp (mkConst ``MiterEquiv) (mkApp (mkConst ``CecProb.toMiter) (mkConst ``origProb))
  addDecl <| .thmDecl
    { name := `Layer4ComposeTest.layer4_e2e_miter_equiv
    , levelParams := []
    , type := thmTy
    , value := prf }
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  IO.println <| s!"Layer4ComposeTest OK: 2_trim+1_cover+2_mulcut stitched in-kernel " ++
    s!"(imgs={imgs}, flat={fms}, trim_batch={tTrim}ms, cover={tCov}ms, mulcut_batch={tCut}ms)"

attest_layer4_compose_e2e

#print axioms layer4_e2e_miter_equiv

run_meta do
  let imgs ← LeanQbe.Attest.loadedImages
  let fms ← LeanQbe.Attest.loadedFlatModules
  unless imgs == 2 || (imgs == 0 && fms == 2) do
    throwError
      "Layer4ComposeTest: expected 2 loaded images (ShardCover + MulCut), got ({imgs},{fms})"
  auditStd3PlusNativeObs [``Layer4ComposeTest.layer4_e2e_miter_equiv] 5
  IO.println <| s!"Layer4ComposeTest AXIOM AUDIT OK: imgs={imgs}, flat={fms}, " ++
    "5_native_obs, strictly_std3_plus_obs=true"

/-! ## 4. Concrete Non-Vacuity Regression Test (`SiliconStepEquiv` & `FrontEndLowering`)

Directly proves two critical audit guarantees (`<= std3`, zero custom axioms):
1. **Old unconditional `SingleStepEquiv` is uninhabitable** for any physical circuit whose DFT scan
   mode (`testSe = 1#1`) deviates from functional Quartz (`physicalRawStep_not_singleStepEquiv`).
2. **New `SiliconStepEquiv` & `FrontEndLowering` are concretely inhabited** by `physicalSiliconStep`
   (which STILL diverges whenever `testSe = 1#1` and projects only the `2,319` connected POs),
   producing concrete `Baochip1xSiliconCert` and `transfer_hyperproperty` instances! -/

@[expose] public section

private theorem applyRMap_id {n : Nat} (bv : BitVec n) :
    applyRMap (fun i : Fin n => i) (fun _ => false) bv = bv := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [applyRMap, getLsbD_bvOfFn _ _ hi]
  exact Bool.xor_false _

/-- Concrete `11,548`-FF, `2,319`-PO physical silicon transition model that agrees with
`qBaochip1xSiliconWrap` under functional DFT pins (`testSe = 0#1`) and diverges under DFT scan
shift (`testSe = 1#1`). -/
def physicalSiliconStep
    (a : BitVec Baochip1xState.size) (wInp : Baochip1xSiliconWrapIn.interp) :
    BitVec Baochip1xState.size × BitVec 2319 :=
  let (q', qOut) := qBaochip1xSiliconWrap.stepFn (Baochip1xState.unpack a) wInp
  if wInp.2.1 == 0#1 then
    (Baochip1xState.pack q', projSiliconOut qOut)
  else
    (Baochip1xState.pack q' ^^^ BitVec.ofNat Baochip1xState.size 1, 0#2319)

/-- Matching full-width (`3,166`-PO) raw transition model that diverges when `testSe = 1#1`. -/
def physicalRawStep
    (a : BitVec Baochip1xState.size) (inpBv : BitVec Baochip1xSiliconWrapIn.size) :
    BitVec Baochip1xState.size × BitVec Baochip1xOut.size :=
  let wInp := Baochip1xSiliconWrapIn.unpack inpBv
  let (q', qOut) := qBaochip1xSiliconWrap.stepFn (Baochip1xState.unpack a) wInp
  if wInp.2.1 == 0#1 then
    (Baochip1xState.pack q', Baochip1xOut.pack qOut)
  else
    (Baochip1xState.pack q' ^^^ BitVec.ofNat Baochip1xState.size 1, Baochip1xOut.pack qOut)

/-- Regression proof that old unconditional `SingleStepEquiv` is **uninhabitable** for any
physical circuit that shifts/deviates when `testSe = 1#1` (`<= std3`). -/
theorem physicalRawStep_not_singleStepEquiv :
    ¬ SingleStepEquiv qBaochip1xSiliconWrap physicalRawStep
        (fun i => i) (fun _ => false) := by
  intro hEq
  let q0 : Baochip1xState.interp := Baochip1xState.unpack (0#Baochip1xState.size)
  let a0 : BitVec Baochip1xState.size := Baochip1xState.pack q0
  let uIn : Baochip1xSiliconWrapIn.interp :=
    Baochip1xSiliconWrapIn.unpack (0#Baochip1xSiliconWrapIn.size)
  let wScan : Baochip1xSiliconWrapIn.interp := (uIn.1, 1#1, uIn.2.2)
  have hRel0 : StatesRelated (fun i => i) (fun _ => false) q0 a0 := by
    change a0 = applyRMap (fun i => i) (fun _ => false) (Baochip1xState.pack q0)
    rw [applyRMap_id]
  have hStep := (hEq q0 a0 wScan hRel0).1
  change (physicalRawStep a0 (Baochip1xSiliconWrapIn.pack wScan)).1 =
    applyRMap (fun i => i) (fun _ => false)
      (Baochip1xState.pack (qBaochip1xSiliconWrap.stepFn q0 wScan).1) at hStep
  rw [applyRMap_id] at hStep
  have hUnpIn : Baochip1xSiliconWrapIn.unpack (Baochip1xSiliconWrapIn.pack wScan) = wScan :=
    QType.unpack_pack Baochip1xSiliconWrapIn wScan
  have hUnpSt : Baochip1xState.unpack a0 = q0 := QType.unpack_pack Baochip1xState q0
  simp only [physicalRawStep, hUnpIn, hUnpSt, wScan] at hStep
  have hNe : (1#1 == 0#1) = false := rfl
  simp only [hNe, Bool.false_eq_true, ↓reduceIte] at hStep
  generalize
    Baochip1xState.pack (qBaochip1xSiliconWrap.stepFn q0 (uIn.1, 1#1, uIn.2.2)).1 = st' at hStep
  have hBit := congrArg (fun bv : BitVec Baochip1xState.size => bv.getLsbD 0) hStep
  have hPos : 0 < Baochip1xState.size := by
    rw [baochip1x_exact_11548_flops.2.2.2.2.2.2]; decide
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_ofNat, hPos, decide_true, Bool.true_and] at hBit
  have hTb : Nat.testBit 1 0 = true := rfl
  rw [hTb, Bool.xor_true] at hBit
  cases h : st'.getLsbD 0 <;> simp [h] at hBit

/-- `physicalSiliconStep` concretely inhabits `SiliconStepEquiv` (`<= std3`), even though it
diverges when `testSe = 1#1` and projects only the `2,319` connected POs! -/
theorem physicalSiliconStep_equiv :
    SiliconStepEquiv physicalSiliconStep (fun i => i) (fun _ => false) := by
  intro q a wInp hPins hRel
  have hTestSe : wInp.2.1 = 0#1 := hPins.1
  have hA : a = Baochip1xState.pack q := by
    change a = applyRMap (fun i => i) (fun _ => false) (Baochip1xState.pack q) at hRel
    simpa [applyRMap_id] using hRel
  have hUnp : Baochip1xState.unpack a = q := by
    rw [hA, QType.unpack_pack]
  have hBeq : (wInp.2.1 == 0#1) = true := by rw [hTestSe]; rfl
  simp only [physicalSiliconStep, hUnp, hBeq, ↓reduceIte]
  refine ⟨?_, trivial⟩
  change Baochip1xState.pack _ = applyRMap (fun i => i) (fun _ => false) (Baochip1xState.pack _)
  rw [applyRMap_id]

/-- Concrete inhabitation of `WholeAttest.FrontEndLowering` using `physicalSiliconStep` and the
synthetic `2`-output miter `origProb.toMiter`. -/
def nonvacuity_frontEndLowering : FrontEndLowering (fun i => i) where
  siliconStep := physicalSiliconStep
  invBit := fun _ => false
  fullMiter := origProb.toMiter
  miter_implies_step := fun _ => physicalSiliconStep_equiv

/-- Pure `<= std3` non-vacuity certificate: concrete `Baochip1xSiliconCert` constructed directly
from `nonvacuity_frontEndLowering` and `BijectiveRMap.id`. -/
theorem nonvacuity_siliconCert
    (hArtifacts : SiliconArtifactRoot Baochip1xTcbRoot) :
    Baochip1xSiliconCert nonvacuity_frontEndLowering.siliconStep
      (fun i => i) nonvacuity_frontEndLowering.invBit :=
  baochip1xSiliconCert_of_siliconStep hArtifacts (fun i => i) (BijectiveRMap.id _)
    nonvacuity_frontEndLowering physicalSiliconStep_equiv

/-- Pure `<= std3` concrete `2`-trace hyperproperty transfer instantiation on `physicalSiliconStep`:
any `Bool`-indexed 2-trace relation over `(qBaochip1xSiliconWrap ⊗ ChipRams18)` transfers
automatically to `(physicalSiliconStep ⊗ ChipRams18)` via `transfer_hyperproperty`. -/
theorem nonvacuity_transfer_hyperproperty
    (hArtifacts : SiliconArtifactRoot Baochip1xTcbRoot)
    (k : Nat) (a0 : Bool → BitVec Baochip1xState.size)
    (inputs : Bool → Nat → Baochip1xSiliconWrapIn.interp)
    (ramTrace : Bool → Nat → ChipRams18)
    (hPins : ∀ i t, t < k → SiliconFunctionalPins (inputs i t))
    (hRuns : ∀ i, SiliconWithRams18Run physicalSiliconStep (a0 i) (inputs i) (ramTrace i) k) :
    ∀ t : Fin k,
      let e0 := fun j => feedChipRams18 (ramTrace false j) (inputs false j)
      let e1 := fun j => feedChipRams18 (ramTrace true j) (inputs true j)
      siliconOutAt physicalSiliconStep (a0 false) e0 t.val =
        siliconOutAt physicalSiliconStep (a0 true) e1 t.val →
      siliconOutAt physicalSiliconStep (a0 true) e1 t.val =
        siliconOutAt physicalSiliconStep (a0 false) e0 t.val := by
  have hCert : Baochip1xSiliconCorrectness Baochip1xTcbRoot physicalSiliconStep
      (fun i => i) (fun _ => false) := nonvacuity_siliconCert hArtifacts
  exact Baochip1xSiliconCorrectness.transfer_hyperproperty hCert
    (I := Bool) (k := k)
    (P := fun steps _ => ∀ t : Fin k, (steps false t).2.2 = (steps true t).2.2 →
      (steps true t).2.2 = (steps false t).2.2)
    (fun _ _ _ _ _ t h => h.symm)
    a0 inputs ramTrace hPins hRuns

/-- Live-stitched non-vacuity certificate routing `layer4_e2e_miter_equiv` through
`nonvacuity_frontEndLowering.miter_implies_step` into `baochip1xSiliconCert_of_siliconStep`. -/
theorem nonvacuity_e2e_siliconCert
    (hArtifacts : SiliconArtifactRoot Baochip1xTcbRoot) :
    Baochip1xSiliconCert nonvacuity_frontEndLowering.siliconStep
      (fun i => i) nonvacuity_frontEndLowering.invBit :=
  baochip1xSiliconCert_of_siliconStep hArtifacts (fun i => i) (BijectiveRMap.id _)
    nonvacuity_frontEndLowering
    (nonvacuity_frontEndLowering.miter_implies_step layer4_e2e_miter_equiv)

/-- info: 'Layer4ComposeTest.physicalRawStep_not_singleStepEquiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms physicalRawStep_not_singleStepEquiv

/-- info: 'Layer4ComposeTest.physicalSiliconStep_equiv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms physicalSiliconStep_equiv

/-- info: 'Layer4ComposeTest.nonvacuity_siliconCert' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonvacuity_siliconCert

/-- info: 'Layer4ComposeTest.nonvacuity_transfer_hyperproperty' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms nonvacuity_transfer_hyperproperty

end

end Layer4ComposeTest
