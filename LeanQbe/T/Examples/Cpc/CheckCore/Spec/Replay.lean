/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay

/-!
# Shared CPC/Sundance Pass-2 Replay Specifications (`Cpc.CheckCore.Spec.Replay`)

100% theorem-free `[P-Spec]`-pure FrameCalc `Spec` contracts (`≤ 12` conjuncts per `pre`/`post`)
for `Cpc.CheckCore.Src.Replay` (`cpc_is_false_node`, `cpc_dispatch_rule`, `cpc_replay_one_step`,
`cpc_replay_loop`, and `cpc_check_control_bytes`), parametric in any `R : RawStepRulePred`.
All `*_xfree`, `*_sigs`, `*_nodup`, and `has_*` theorems live in `Cpc.CheckCore.Proofs.SpecMeta`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Replay
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-- `cpc_is_false_node(in0_ptr, cert_ptr, tid)` checks canonical `boolFalse` across
`PROB.NODE ‖ CERT.NODEX` (`DagView.isFalseNodeB`). -/
@[expose] def cpcIsFalseNodeSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, ()) m Q _ =>
    ∃ (p : Prob) (c : Cert) (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (∃ rom, splitIn0 in0 = some (p, rom)) ∧
      decodeCert cert = some c ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if (DagView.mk p c).isFalseNodeB (UInt32.ofBitVec tid) then 1#64 else 0#64, ()) m

/-- Pluggable non-control rule-dispatch contract for `cpc_dispatch_rule` parameterized by rule
predicate `R : RawStepRulePred` (`DispatchRefines`). -/
@[expose] def cpcDispatchRuleSpec (R : RawStepRulePred) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, _modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (s : StepRec) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      c.steps[stepIdx.toNat]? = some s ∧
      RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c allNodes stepIdx.toNat pos.toNat ws ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m') →
        (r = 1#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' ∧
          ∀ opc premTerms,
            StepOp.ofUInt16? s.header.opc = some opc →
            opc ≠ .assume → opc ≠ .lemma → opc ≠ .push → opc ≠ .pop →
            rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
              s.prems.toList = some premTerms →
            R p c s premTerms) →
        Q (r, ()) m'

/-- Single-step Pass-2 replay contract (`cpc_replay_one_step`) preserving `RawStepLoopInv` and
advancing `ReplayWorkInv R` across both control and rule-dispatched steps. -/
@[expose] def cpcReplayOneStepSpec (R : RawStepRulePred) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, _modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c allNodes stepIdx.toNat pos.toNat ws ∧
      ReplayWorkInv R p c allNodes ws stepIdx.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (nextPos : BitVec 64) (m' : Mem 64),
        (nextPos = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m') →
        (nextPos ≠ 0#64 →
          ∃ ws' : CpcWork,
            RawStepLoopInv in0Ptr in0Len certPtr certLen workPtr workLen cert
              p c allNodes (stepIdx.toNat + 1) nextPos.toNat ws' ∧
            ReplayWorkInv R p c allNodes ws' (stepIdx.toNat + 1) ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ F) m') →
        Q (nextPos, ()) m'

/-- Shared Pass-2 replay loop contract (`cpc_replay_loop`): returns `r ∈ {0, 1}`, restores
`region workPtr workLen`, and establishes `RawProofOk R p c` whenever `r = 1#64`. -/
@[expose] def cpcReplayLoopSpec (R : RawStepRulePred) : Spec [i64, i64] [i64] :=
  fun (workPtr, _modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (F : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      RawCertTablesValid in0 cert ∧
      splitIn0 in0 = some (p, rom) ∧
      decodeCert cert = some c ∧
      ({ prob := p, cert := c } : DagView).validateTables? =
        some (allSorts, allSyms, allNodes) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 → RawProofOk R p c) →
        Q (r, ()) m'

/-- Fail-closed control-only rule predicate (`False` for all non-control opcodes, definitionally
identical to `Cpc.Rules.noExtraRule`). -/
@[expose] def rawNoExtraRule : RawStepRulePred :=
  fun _ _ _ _ => False

/-- End-to-end 6-argument `buf2Work` contract for `cpc_check_control_bytes`: returns `r ∈ {0, 1}`,
preserves `in0`/`cert`/`region work`,
  and establishes `RawProofOk rawNoExtraRule p c` when `r = 1`. -/
@[expose] def cpcCheckControlBytesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (F : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            p.Wf ∧
            RawProofOk rawNoExtraRule p c) →
        Q (r, ()) m'

/-- 5-row specification suffix for the replay functions (`dispatch_rule`, `is_false_node`,
`replay_one_step`, `replay_loop`, `check_control_bytes`). -/
@[expose] def replayControlSuffixSpecs : List SpecEntry :=
  [ ⟨"cpc_dispatch_rule", [i64, i64, i64, i32, i64], [i64],
      cpcDispatchRuleSpec rawNoExtraRule, true⟩
  , ⟨"cpc_is_false_node", [i64, i64, i32], [i64], cpcIsFalseNodeSpec, true⟩
  , ⟨"cpc_replay_one_step", [i64, i64, i64, i32, i64], [i64],
      cpcReplayOneStepSpec rawNoExtraRule, true⟩
  , ⟨"cpc_replay_loop", [i64, i64], [i64], cpcReplayLoopSpec rawNoExtraRule, true⟩
  , ⟨"cpc_check_control_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckControlBytesSpec, true⟩
  ]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.Replay
