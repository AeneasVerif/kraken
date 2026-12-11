/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

/-!
# Arch-Free Front-Door Linked Certificate Bridge (`Cec.FrontDoorLinkedBridge`)

Strictly arch-free (`0` ISA imports, `0` `Spill`/`Live` imports, `<= std3`) bridge instantiating
`FrontDoor.SharedSpine` over `Cec.FrontDoor.Link.cecFrontDoorLinkedMod` (`576` fns, `0` externs,
`0` exits).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

/-- Contiguous separation-logic heap footprint required by `cec_check_aiger_pair`. -/
@[expose] def fdPairFootprint (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) : Mem 64 → Prop :=
  fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs

/-- Lift any closed `LinkedCert` for `cecFrontDoorLinkedMod` on host `hh` into `Defined` +
`FnSpec` for `"cec_check_aiger_pair"` with exit-insensitive `cecFrontDoorLinkedEnv`. -/
theorem cec_fd_fnSpec_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "cec_check_aiger_pair" ∧
      A.T.FnSpec hh "cec_check_aiger_pair"
        (cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64])
        (cert.bound "cec_check_aiger_pair") 0 :=
  fd_fnSpec_of_linked_cert cecFrontDoorLinked_moduleOk cecFrontDoorLinkedMod_fn_mem
    cecFrontDoorLinkedEnv_noExit A cert hh k₀ hc hu

/-- General machine soundness for `cec_check_aiger_pair` over `BenchAbi`: returns `20 | 10 | 0`,
preserves the descriptor/AIG/RMAP/hints footprint alongside a mutable work arena, proves
`20#64 → TraceEquiv` under `rm.toRegCorr`, and proves `10#64 → MiterNonEquiv`. -/
theorem cec_fd_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr) (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen) (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 ∨
          A.retGpr (A.T.mach.data st) = fdSat64 ∨
          A.retGpr (A.T.mach.data st) = fdReject64) ∧
        (∃ workBs' : List UInt8, workBs'.length = d.work_cap.toNat ∧
          (A.T.mach.mem (A.T.mach.data st) =⋆
            fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            A.exitFrame s (cert.bound "cec_check_aiger_pair") ⋆ R)) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → FdAcceptTrace aig0Bs aig1Bs rmapBs) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → FdMiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  fd_sound_of_linked_cert A cert hh s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R
    (cec_fd_fnSpec_of_linked_cert A cert hh k₀ hc hu).2
    (fun m hm => fd_linkedEnv_pair_spec_intro cecFrontDoorPairModule_fns_split
      fdPairSpecs_nodup 19 rfl descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs rmapBs hintsBs workBs emp m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm fd_acceptTrace_of_miterEquiv)
    harg0 harg1 harg2 hsp hmem

/-- Machine accept soundness (`ret = 20#64` = `fdAccept64`) implying `TraceEquiv`. -/
theorem cec_fd_accept_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr) (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen) (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → FdAcceptTrace aig0Bs aig1Bs rmapBs))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  fd_accept_of_sound (cec_fd_sound_of_linked_cert A cert hh k₀ hc hu s ra
    descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    harg0 harg1 harg2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)

/-- Combinational (`L = 0`, empty RMAP) machine accept soundness (`ret = 20#64` = `fdAccept64`). -/
theorem cec_fd_comb_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr) (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen) (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → FdCombAccept aig0Bs aig1Bs))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  fd_comb_of_accept fd_combAccept_of_acceptTrace
    (cec_fd_accept_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len (by simp [hRmZero]) hHintsLen hWCapLen hmem)

/-- Machine counterexample soundness (`ret = 10#64` = `fdSat64`) yielding `MiterNonEquiv`. -/
theorem cec_fd_cex_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr) (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen) (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64) (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat) (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat) (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → FdMiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) :=
  fd_cex_of_sound (cec_fd_sound_of_linked_cert A cert hh k₀ hc hu s ra
    descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    harg0 harg1 harg2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)

/-- Closed machine execution non-vacuity witness: combinational `L = 0` accept (`ret = 20#64`). -/
theorem cec_fd_nv_comb_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdAccept64 ∧
        FdMiterRel combGoldBs combImplBs [] MiterEquiv)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          combNvCase.slabBytes
          (FrontDoor.Proofs.FullNv.fdNvDescPtr, combNvCase.hintsPtr,
            BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) :=
  fd_nv_run_of_linked_cert cecFrontDoorLinked_moduleOk nvFdTbl_in_linked
    cecFrontDoorLinkedMod_fn_mem cecFrontDoorLinkedEnv_noExit A cert hb
    combNvCase fdAccept64 combNvCase_run fd_nv_comb_equiv

/-- Closed machine execution non-vacuity witness: combinational `L = 0` CEX (`ret = 10#64`). -/
theorem cec_fd_nv_cex_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdSat64 ∧
        FdMiterRel combGoldBs neImplBs [] MiterNonEquiv)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          neNvCase.slabBytes
          (FrontDoor.Proofs.FullNv.fdNvDescPtr, neNvCase.hintsPtr,
            BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) :=
  fd_nv_run_of_linked_cert cecFrontDoorLinked_moduleOk nvFdTbl_in_linked
    cecFrontDoorLinkedMod_fn_mem cecFrontDoorLinkedEnv_noExit A cert hb
    neNvCase fdSat64 neNvCase_run fd_nv_comb_nonequiv

/-- Closed machine execution non-vacuity witness: sequential `L = 1` accept (`ret = 20#64`). -/
theorem cec_fd_nv_seq_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdAccept64 ∧
        FdAcceptTrace seqGoldBs seqImplBs seqRmapBs)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          seqNvCase.slabBytes
          (FrontDoor.Proofs.FullNv.fdNvDescPtr, seqNvCase.hintsPtr,
            BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) :=
  fd_nv_run_of_linked_cert cecFrontDoorLinked_moduleOk nvFdTbl_in_linked
    cecFrontDoorLinkedMod_fn_mem cecFrontDoorLinkedEnv_noExit A cert hb
    seqNvCase fdAccept64 seqNvCase_run (fd_acceptTrace_of_miterEquiv fd_nv_seq_equiv)

end LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
