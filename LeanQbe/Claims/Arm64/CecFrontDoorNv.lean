/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Examples.Cec.FrontDoor.Spec.Core
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
public import LeanQbe.T.Examples.Cec.Build.Arm64.FrontDoorLinked
import LeanQbe.T.Arm64.CecFrontDoorCert

/-!
# AAPCS64 Arm64 Front-Door AIGER Pair NV Runs (`Claims/Arm64/CecFrontDoorNv.lean`)

Closed `armInit` machine execution witnesses (`cecFd_arm64_nv_comb_run`, `cecFd_arm64_nv_cex_run`,
`cecFd_arm64_nv_seq_run`) for `FrontDoorLinked.cecFdCert.host` (`<= std3` axioms; main bounds and
arbitrary-host theorems live in `Claims/Arm64/CecFrontDoor.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.CecFrontDoorNv

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Asm LeanQbe.T.Arm64
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64

public section

section KeyDefinitions

/-- Relational sequential trace equivalence `TraceEquiv`. -/
theorem TraceEquiv_def (gold impl : SeqCircuit) (hIn : impl.nIn = gold.nIn)
    (hOut : impl.nOut = gold.nOut) (R0 : Bits gold.nReg → Bits impl.nReg → Prop) :
    TraceEquiv gold impl hIn hOut R0 =
      ∀ (sG0 : Bits gold.nReg) (sI0 : Bits impl.nReg),
        gold.initOk sG0 → impl.initOk sI0 → R0 sG0 sI0 →
        ∀ (tr : Nat → Bits gold.nIn),
          let trI : Nat → Bits impl.nIn := fun t => Bits.cast hIn.symm (tr t)
          (∀ t, gold.assume (tr t) (stateAt gold sG0 tr t)) →
          (∀ t, impl.assume (trI t) (stateAt impl sI0 trI t)) →
          ∀ t : Nat,
            Bits.cast hOut (runTrace impl sI0 trI t).2 = (runTrace gold sG0 tr t).2 := rfl

/-- Combinational equivalence of a dual-output AIG miter under every PI assignment `ρ`. -/
theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔ ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 :=
  Iff.rfl

/-- Combinational non-equivalence: existence of a distinguishing PI assignment `ρ`. -/
theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔ ∃ ρ : Nat → Bool, MiterCounterexample m ρ := Iff.rfl

end KeyDefinitions

/-- Closed `armInit` non-vacuity witness: combinational `L = 0` accept (`X0 = 20#64`). -/
theorem cecFd_arm64_nv_comb_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_nv_comb_run

/-- Closed `armInit` non-vacuity witness: combinational `L = 0` CEX (`X0 = 10#64`). -/
theorem cecFd_arm64_nv_cex_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdSat64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧ parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_nv_cex_run

/-- Closed `armInit` non-vacuity witness: sequential `L = 1` accept (`X0 = 20#64`) with
explicit `RMAP1`. -/
theorem cecFd_arm64_nv_seq_run :
    Eventually (armTarget.mach.step FrontDoorLinked.cecFdCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        (st.data.regs.getXReg .X0).toBitVec = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧ parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧ buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧ ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
            TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64])
          (FrontDoorLinked.cecFdCert.bound "cec_check_aiger_pair") seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (armTarget.mach.labelAddr FrontDoorLinked.cecFdCert.host "cec_check_aiger_pair")) :=
  CecFrontDoorCert.cecFd_arm64_nv_seq_run

end

/-! ## Axiom Checks (`<= std3`) -/

/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoorNv.TraceEquiv_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoorNv.TraceEquiv_def
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoorNv.cecFd_arm64_nv_comb_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoorNv.cecFd_arm64_nv_comb_run
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoorNv.cecFd_arm64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoorNv.cecFd_arm64_nv_cex_run
/-- info: 'LeanQbe.Claims.Arm64.CecFrontDoorNv.cecFd_arm64_nv_seq_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecFrontDoorNv.cecFd_arm64_nv_seq_run

end LeanQbe.Claims.Arm64.CecFrontDoorNv
