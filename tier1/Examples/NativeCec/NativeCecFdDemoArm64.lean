module

public import Tier1.Host.CecFdArm64
public import Examples.NativeCec.CecFdCore
public meta import Lean
public meta import Tier1.Host.CecFdArm64
public meta import Examples.NativeCec.CecFdCore

/-! Native AArch64 `CecFrontDoor` 541-fn showcase (`Tier1.Host.CecFdArm64`). -/

set_option autoImplicit false
set_option leanqbe.exec.policy "nativeOnly"

namespace Examples.NativeCec.NativeCecFdDemoArm64

open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Spec LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Native.CecFrontDoorProc NativeCecFdDemo

public section

public theorem mux_evalComb_eq :
    ∀ iv : Nat → Bool, muxGoldSeq.evalComb iv = muxImplSeq.evalComb iv := by
  native_cecfd_comb muxGoldAigBs muxImplAigBs muxGold_parse muxImpl_parse

public theorem combNv_evalComb_eq :
    ∀ iv : Nat → Bool, combGoldSeq.evalComb iv = combImplSeq.evalComb iv := by
  native_cecfd_comb combGoldBs combImplBs combGold_parse combImpl_parse cecFdWorkCapSmoke

public theorem seqNv_traceEquiv :
    TraceEquiv (seqGoldSeq.toSeqCircuit seqRmap.piConsts)
      (seqImplSeq.toSeqCircuit seqRmap.piConsts) rfl rfl
      (seqRmap.toRegCorr seqGoldSeq.L seqImplSeq.L (parseRMap_wf seqRmap_parse)).Rel := by
  native_cecfd_seq seqGoldBs seqImplBs seqRmapBs seqGold_parse seqImpl_parse seqRmap_parse
    cecFdWorkCapSmoke

public theorem lat_traceEquiv :
    TraceEquiv (latGoldSeq.toSeqCircuit latRmap.piConsts)
      (latImplSeq.toSeqCircuit latRmap.piConsts) rfl rfl
      (latRmap.toRegCorr latGoldSeq.L latImplSeq.L (parseRMap_wf latRmap_parse)).Rel := by
  native_cecfd_seq latGoldBs latImplBs latRmapBs latGold_parse latImpl_parse latRmap_parse

public theorem combNv_miterNonEquiv : MiterNonEquiv combNeMiterProb.toMiter := by
  native_cecfd_nonequiv combGoldBs neImplBs [] neCexHintsBs
    combGold_parse neImpl_parse emptyRmap_parse combNeProb_eq

public theorem combNv_stepSat : FdStepSat combGoldBs neImplBs [] :=
  ⟨combGoldSeq, neImplSeq, emptyRmap, combNeMiterProb,
    combGold_parse, neImpl_parse, emptyRmap_parse, combNeProb_eq, combNv_miterNonEquiv⟩

public theorem ne_equiv_rejected : True := by
  fail_if_success (
    have : ∀ iv : Nat → Bool, combGoldSeq.evalComb iv = neImplSeq.evalComb iv := by
      native_cecfd_comb combGoldBs neImplBs combGold_parse neImpl_parse
  )
  trivial

end

/-- info: 'Examples.NativeCec.NativeCecFdDemoArm64.ne_equiv_rejected' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms ne_equiv_rejected

/-- info: NativeCecFdDemo OK: native=true, loadedImages=0, std3=true -/
#guard_msgs in
run_meta do
  auditCecFdDemo
    [``mux_evalComb_eq, ``combNv_evalComb_eq, ``seqNv_traceEquiv,
     ``lat_traceEquiv, ``combNv_stepSat, ``combNv_miterNonEquiv]

end Examples.NativeCec.NativeCecFdDemoArm64
