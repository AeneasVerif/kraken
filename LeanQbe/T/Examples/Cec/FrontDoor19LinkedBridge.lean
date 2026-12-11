/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-!
# Arch-Free AIGER 1.9 Front-Door Linked Certificate Bridge (`Cec.FrontDoor19LinkedBridge`)

Strictly arch-free (`0` ISA imports, `0` `Spill`/`Live` imports, `<= std3`) bridge instantiating
`FrontDoor.SharedSpine` over `Cec.FrontDoor19.Link.cecFd19LinkedMod` (`584` fns, `0` externs,
`0` exits).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.SharedSpine
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-- Contiguous separation-logic heap footprint required by `cec_check_aiger19_pair`. -/
@[expose] def fd19PairFootprint (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) : Mem 64 → Prop :=
  fdPairMem descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs

/-- Lift any closed `LinkedCert` for `cecFd19LinkedMod` on host `hh` into `Defined` + `FnSpec`
for `"cec_check_aiger19_pair"`. -/
theorem cec_fd19_fnSpec_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh) :
    A.T.Defined hh "cec_check_aiger19_pair" ∧
      A.T.FnSpec hh "cec_check_aiger19_pair"
        (cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64])
        (cert.bound "cec_check_aiger19_pair") 0 :=
  fd_fnSpec_of_linked_cert cecFd19Linked_moduleOk cecFd19LinkedMod_fn_mem
    cecFd19LinkedEnv_noExit A cert hh k₀ hc hu

/-- General machine soundness for `cec_check_aiger19_pair` over `BenchAbi`: returns `20 | 10 | 0`,
preserves footprint alongside work arena, proves `20#64 → C0=C1=0 ∧ ResetCompat ∧ TraceEquiv`,
and `10#64 → MiterNonEquiv`. -/
theorem cec_fd19_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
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
            fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆
            A.exitFrame s (cert.bound "cec_check_aiger19_pair") ⋆ R)) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → Fd19AcceptTrace aig0Bs aig1Bs rmapBs) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → Fd19MiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  fd_sound_of_linked_cert A cert hh s ra descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs R
    (cec_fd19_fnSpec_of_linked_cert A cert hh k₀ hc hu).2
    (fun m hm => fd_linkedEnv_pair_spec_intro cecFd19PairModule_fns_split
      fd19PairSpecs_nodup 27 rfl descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs rmapBs hintsBs workBs emp m
      hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hm fd19_acceptTrace_of_miterEquiv)
    harg0 harg1 harg2 hsp hmem

/-- Machine accept soundness (`ret = 20#64` = `fdAccept64`) implying AIGER 1.9 `TraceEquiv`. -/
theorem cec_fd19_accept_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → Fd19AcceptTrace aig0Bs aig1Bs rmapBs))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  fd_accept_of_sound (cec_fd19_sound_of_linked_cert A cert hh k₀ hc hu s ra
    descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    harg0 harg1 harg2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)

/-- Combinational (`L = 0`, empty RMAP) machine accept soundness (`ret = 20#64` = `fdAccept64`). -/
theorem cec_fd19_comb_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 → Fd19CombAccept aig0Bs aig1Bs))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  fd_comb_of_accept fd19_combAccept_of_acceptTrace
    (cec_fd19_accept_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len (by simp [hRmZero]) hHintsLen hWCapLen hmem)

/-- Machine counterexample soundness (`ret = 10#64` = `fdSat64`) yielding `MiterNonEquiv`. -/
theorem cec_fd19_cex_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 → Fd19MiterRel aig0Bs aig1Bs rmapBs MiterNonEquiv))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) :=
  fd_cex_of_sound (cec_fd19_sound_of_linked_cert A cert hh k₀ hc hu s ra
    descPtr hintsPtr hintsLen d aig0Bs aig1Bs rmapBs hintsBs workBs R
    harg0 harg1 harg2 hsp hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)

/-- Closed machine execution non-vacuity witness: `9`-field `0 0 0 0` accept (`ret = 20#64`). -/
theorem cec_fd19_nv_hdr9_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger19_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdAccept64 ∧
        ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
          parseAiger19 hdr9GoldBs = some h0 ∧
          parseAiger19 hdr9ImplBs = some h1 ∧
          h0.nFields = 9 ∧ h1.nFields = 9 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap [] h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧
          buildStepMiterProb h0.base h1.base rm = some p ∧
          MiterEquiv p.toMiter)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger19_pair")
          hdr9NvCase.slabBytes
          (fd19NvDescPtr, hdr9NvCase.hintsPtr, BitVec.ofNat 64 hdr9NvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) :=
  fd_nv_run_of_linked_cert cecFd19Linked_moduleOk nvFd19Tbl_in_linked
    cecFd19LinkedMod_fn_mem cecFd19LinkedEnv_noExit A cert hb
    hdr9NvCase fdAccept64 hdr9NvCase_run fd19_nv_hdr9_equiv

/-- Closed machine execution non-vacuity witness: non-zero `B/J/F` sequential accept (`20#64`). -/
theorem cec_fd19_nv_bjf_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger19_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdAccept64 ∧
        ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
          (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
          parseAiger19 bjfGoldBs = some h0 ∧
          parseAiger19 bjfImplBs = some h1 ∧
          h0.bad.size = 1 ∧ h0.justice.size = 1 ∧ h0.fair.size = 1 ∧
          h0.cons.size = 0 ∧ h1.cons.size = 0 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ResetCompat h0.base h1.base rm ∧
          buildStepMiterProb h0.base h1.base rm = some p ∧
          h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
          ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
            TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
              (h1.base.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger19_pair")
          bjfNvCase.slabBytes
          (fd19NvDescPtr, bjfNvCase.hintsPtr, BitVec.ofNat 64 bjfNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) := by
  refine fd_nv_run_of_linked_cert cecFd19Linked_moduleOk nvFd19Tbl_in_linked
    cecFd19LinkedMod_fn_mem cecFd19LinkedEnv_noExit A cert hb
    bjfNvCase fdAccept64 bjfNvCase_run ?_
  obtain ⟨h0, h1, rm, p, hP0, hP1, hB, hJ, hF, hC0, hC1, hrmp, hRst, hprob, hmit⟩ :=
    fd19_nv_bjf_seq_equiv
  have hrmWf := parseRMap_wf hrmp
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hprob
  exact ⟨h0, h1, rm, p, hrmWf, hP0, hP1, hB, hJ, hF, hC0, hC1, hrmp, hRst, hprob,
    hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAiger19_wf hP0).base_wf
      (parseAiger19_wf hP1).base_wf hrmWf hprob hI.symm hO.symm hmit⟩

/-- Closed machine execution non-vacuity witness: latch-reset mismatch reject (`ret = 0#64`). -/
theorem cec_fd19_nv_rst_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger19_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdReject64 ∧
        ∃ (h0 h1 : Aiger19) (rm : RMap),
          parseAiger19 rstGoldBs = some h0 ∧
          parseAiger19 rstImplBs = some h1 ∧
          parseRMap seq19RmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
          ¬ ResetCompat h0.base h1.base rm)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger19_pair")
          rstNvCase.slabBytes
          (fd19NvDescPtr, rstNvCase.hintsPtr, BitVec.ofNat 64 rstNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) :=
  fd_nv_run_of_linked_cert cecFd19Linked_moduleOk nvFd19Tbl_in_linked
    cecFd19LinkedMod_fn_mem cecFd19LinkedEnv_noExit A cert hb
    rstNvCase fdReject64 rstNvCase_run fd19_nv_rst_mismatch

end LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge
