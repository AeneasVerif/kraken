/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-!
# Arch-Free AIGER 1.9 Front-Door CEC Claims (`Claims.Core.CecFrontDoor19`)

Self-contained audit entrypoint for LeanQBE's AIGER 1.9 combinational & sequential equivalence
front-door (`cecFd19PairModule`, `28` fns, linked onto `cecPlanLinkedMod` -> `584`-fn
`cecFd19LinkedMod`), verifying `ResetCompat`, `TraceEquiv`, `MiterNonEquiv`, and `NV-1` runs.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Core.CecFrontDoor19

open Std.ExtHashMap Kraken LeanQbe.T
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec (bytesMem)
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

public section

section KeyDefinitions

/-- Latch reset compatibility predicate enforced by `fd19_check_resets`. -/
theorem ResetCompat_def (g0 g1 : AigerSeq) (rm : RMap) :
    ResetCompat g0 g1 rm = ∀ j : Nat, j < g1.L → match rm.entries.getD j .free with
      | .goldBit idx inv => ∃ b : Bool, g1.latchReset.getD j .undef = LatchReset.ofBool b ∧
        g0.latchReset.getD idx .undef = LatchReset.ofBool (b ^^ inv)
      | .constVal v => g1.latchReset.getD j .undef = LatchReset.ofBool v
      | .free => True := rfl

/-- Unlinked `28`-fn AIGER 1.9 front-door module (sole extern `cec_check_bytes`). -/
theorem cecFd19PairModule_def :
    cecFd19PairModule =
      { fns := cecFd19PairFns
        externs := cecFd19PairExterns
        exits := [] } := rfl

/-- Closed `584`-fn linked AIGER 1.9 front-door + CEC + Bitblast + Kissat module. -/
theorem cecFd19LinkedMod_def :
    cecFd19LinkedMod = cecPlanLinkedMod.link cecFd19PairModule := rfl

end KeyDefinitions

/-- Closed `ModuleOk` for `28`-fn `cecFd19PairModule` against `fd19PairEnv`. -/
theorem cecFd19Pair_moduleOk : ModuleOk fd19PairEnv cecFd19PairModule :=
  Examples.Cec.FrontDoor19.Proofs.Full.cecFd19Pair_moduleOk

/-- Closed `ModuleOk` for `584`-fn `cecFd19LinkedMod` (`0` externs, `0` exits). -/
theorem cecFd19Linked_moduleOk : ModuleOk cecFd19LinkedEnv cecFd19LinkedMod :=
  Examples.Cec.FrontDoor19.Link.cecFd19Linked_moduleOk

/-- Exact function count of closed `cecFd19LinkedMod` (`556` base + `28` front-door 1.9). -/
theorem cecFd19LinkedMod_fns_length : cecFd19LinkedMod.fns.length = 584 :=
  Examples.Cec.FrontDoor19.Link.cecFd19LinkedMod_fns_length

/-- End-to-end closed IR WP soundness for `cec_check_aiger19_pair`. -/
theorem cec_check_aiger19_pair_linked_sound
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hNz : descPtr ≠ 0#64) (hA0 : aig0Bs.length = d.aig0_len.toNat)
    (hA1 : aig1Bs.length = d.aig1_len.toNat) (hRm : rmapBs.length = d.rmap_len.toNat)
    (hH : hintsBs.length = hintsLen.toNat) (hW : workBs.length = d.work_cap.toNat)
    (hm : (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
      bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs ⋆ R) m) :
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv)
      cec_check_aiger19_pair_body (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' => ∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
        (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
        (cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆ bytesMem d.aig1_ptr aig1Bs ⋆
          bytesMem d.rmap_ptr rmapBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs' ⋆ R) m' ∧
        (res = fdAccept64 → ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
          (hrm : rm.Wf h0.base.I h0.base.L h1.base.L), parseAiger19 aig0Bs = some h0 ∧
          parseAiger19 aig1Bs = some h1 ∧ h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
          TraceEquiv (h0.base.toSeqCircuit rm.piConsts) (h1.base.toSeqCircuit rm.piConsts)
            hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        (res = fdSat64 → ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
          parseAiger19 aig0Bs = some h0 ∧ parseAiger19 aig1Bs = some h1 ∧ h0.cons.size = 0 ∧
          h1.cons.size = 0 ∧ parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧ buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterNonEquiv p.toMiter)) (fun _ _ _ _ => False) :=
  Examples.Cec.FrontDoor19.Link.cec_check_aiger19_pair_linked_sound descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R m hNz hA0 hA1 hRm hH hW hm

/-- Kernel-verified `NV-1` witness: `9`-field header accept (`20#64`). -/
theorem cec_fd19_hdr9_accept_nv : ∀ Q : Post [i64],
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv) cec_check_aiger19_pair_body
      (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ())
      hdr9NvCase.mem Q (fun _ _ _ _ => False) → ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_hdr9_accept_nv

/-- Kernel-verified `NV-1` witness: `B/J/F ≠ 0` sequential accept (`20#64`). -/
theorem cec_fd19_bjf_accept_nv : ∀ Q : Post [i64],
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv) cec_check_aiger19_pair_body
      (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ())
      bjfNvCase.mem Q (fun _ _ _ _ => False) → ∃ m' : Mem 64, Q (fdAccept64, ()) m' :=
  Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_bjf_accept_nv

/-- Kernel-verified `NV-1` witness: reset mismatch reject (`0#64`). -/
theorem cec_fd19_rst_mismatch_reject_nv : ∀ Q : Post [i64],
    Func.wp (Env.ofModule cecFd19LinkedMod cecFd19LinkedEnv) cec_check_aiger19_pair_body
      (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ())
      rstNvCase.mem Q (fun _ _ _ _ => False) → ∃ m' : Mem 64, Q (fdReject64, ()) m' :=
  Examples.Cec.FrontDoor19.Proofs.FullNv.cec_fd19_rst_mismatch_reject_nv

end

/-- info: 'LeanQbe.Claims.Core.CecFrontDoor19.ResetCompat_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor19.ResetCompat_def
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor19.cecFd19Linked_moduleOk' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor19.cecFd19Linked_moduleOk
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor19.cec_check_aiger19_pair_linked_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor19.cec_check_aiger19_pair_linked_sound
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor19.cec_fd19_hdr9_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor19.cec_fd19_hdr9_accept_nv
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor19.cec_fd19_bjf_accept_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor19.cec_fd19_bjf_accept_nv
/-- info: 'LeanQbe.Claims.Core.CecFrontDoor19.cec_fd19_rst_mismatch_reject_nv' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Core.CecFrontDoor19.cec_fd19_rst_mismatch_reject_nv

end LeanQbe.Claims.Core.CecFrontDoor19
