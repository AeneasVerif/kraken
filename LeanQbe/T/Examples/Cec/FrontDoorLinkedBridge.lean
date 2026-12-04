/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.FrontDoor.Link
public import LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas

/-!
# Arch-Free Front-Door Linked Certificate Bridge (`Cec.FrontDoorLinkedBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0`
`Spill`/`Live` imports, `<= std3`) bridge lifting any zero-recompilation `LinkedCert` for
`Cec.FrontDoor.Link.cecFrontDoorLinkedMod` (`543` fns, `0` externs, `0` exits) into:
1. `cec_fd_fnSpec_of_linked_cert`: target `Defined` + `FnSpec` for `"cec_check_aiger_pair"`.
2. `cec_fd_sound_of_linked_cert` / `accept_sound` / `cex_sound`: `BenchAbi` `Eventually`
   machine soundness (`20#64 → TraceEquiv`, `10#64 → MiterNonEquiv`, `0#64` reject).
3. `cec_fd_nv_{comb,cex,seq}_run_of_linked_cert`: closed `TargetInit` non-vacuous execution
   witnesses for combinational `L = 0` accept (`20#64`), `L = 0` CEX (`10#64`), and sequential
   `L = 1` accept (`20#64` with explicit `RMAP1`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor.Link
open LeanQbe.T.Examples.Cec.FrontDoor.Proofs.FullNv

/-! ## 1. Separation Footprint & Linked Module `ModuleOk` Helpers -/

/-- Contiguous separation-logic heap footprint required by `cec_check_aiger_pair`. -/
@[expose] def fdPairFootprint (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) : Mem 64 → Prop :=
  cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
    bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true := by
  simp only [Module.checkAcyclic, Bool.and_eq_true]
  refine ⟨listNodup_iff.mpr hM.nodup, checkFnsCallsOk_of_forall _ _ [] _ fun pre fn post hsp => ?_⟩
  simpa using (hM.fnsOk pre fn post hsp).2.1

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem cecFrontDoorLinked_wp :
    ∀ f ∈ cecFrontDoorLinkedMod.fns, ∀ xs m Q X,
      cecFrontDoorLinkedEnv f.name f.as f.rs xs m Q X →
      Func.wp cecFrontDoorLinkedEnv f.body xs m Q X := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (cecFrontDoorLinked_moduleOk.fnsOk pre f post hsp).2.2

private theorem fdPairEnv_spec_intro
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m) :
    cecFrontDoorLinkedEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              g0.I = g1.I ∧ g0.O = g1.O ∧
              ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
                TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
              parseAigerSeq aig0Bs = some g0 ∧
              parseAigerSeq aig1Bs = some g1 ∧
              parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
              buildStepMiterProb g0 g1 rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
  have hPairSig : cecCheckAigerPairFn.sig ∈ cecFrontDoorPairModule.fns.map Fn.sig :=
    List.mem_map_of_mem (by
      rw [cecFrontDoorPairModule_fns_split]
      exact List.mem_append_right _ List.mem_cons_self)
  refine Env.linkUnion_inr hPairSig ?_
  refine fdPairEnv_row_at 19
    ⟨"cec_check_aiger_pair", [i64, i64, i64], [i64], cecCheckAigerPairSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h)
    (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
  dsimp only [fdPairFootprint] at hm ⊢
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hRes hAcc hSat hm'
  refine ⟨workBs', hLen, hRes, hm', ?_, hSat⟩
  intro hEqAcc
  obtain ⟨g0, g1, rm, p, hP0, hP1, hRm, hProb, hMiter⟩ := hAcc hEqAcc
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨g0, g1, rm, p, parseRMap_wf hRm, hP0, hP1, hRm, hProb, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAigerSeq_wf hP0) (parseAigerSeq_wf hP1)
      (parseRMap_wf hRm) hProb hI.symm hO.symm hMiter⟩

/-! ## 2. Arch-Free `BenchAbi` Soundness Lifts -/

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
  cert.fnSpec_noExit_id hh cecFrontDoorLinkedEnv k₀ hc hu
    (moduleOk_checkAcyclic cecFrontDoorLinked_moduleOk)
    (moduleOk_wf cecFrontDoorLinked_moduleOk)
    cecFrontDoorLinked_wp
    cecFrontDoorLinkedMod_fn_mem
    (legalSig_three_i64 A.legalSig_i64)
    A.legalSig_i64
    (fun args m Q X X' h => cecFrontDoorLinkedEnv_noExit _ _ _ args m Q X X' h)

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
    (harg0 : A.argAt 0 s = descPtr)
    (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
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
        (A.retGpr (A.T.mach.data st) = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) := by
  have hfn := (cec_fd_fnSpec_of_linked_cert A cert hh k₀ hc hu).2
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hmEmp :
      (fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hspec := fdPairEnv_spec_intro descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs emp m
    hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmEmp
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_3 harg0 harg1 harg2) hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨workBs', hwLen, hres, hm', hacc, hsat⟩, hmSt⟩
  rw [sep_emp] at hm'
  exact ⟨hpc, hcs, hsp', hres,
    ⟨workBs', hwLen, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmSt⟩, hacc, hsat⟩

/-- Machine accept soundness (`ret = 20#64` = `fdAccept64`) implying relational
sequential `TraceEquiv` between parsed AIGER circuits under `rm.toRegCorr`. -/
theorem cec_fd_accept_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr)
    (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
              TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (cec_fd_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs rmapBs hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)
  rintro st ⟨hpc, hcs, hsp', _, _, hacc, _⟩
  exact ⟨hpc, hcs, hsp', hacc⟩

/-- Combinational (`L = 0`, empty RMAP) machine accept soundness (`ret = 20#64` = `fdAccept64`)
yielding `g0.I = g1.I ∧ g0.O = g1.O` and `∀ iv, g0.evalComb iv = g1.evalComb iv`. -/
theorem cec_fd_comb_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr)
    (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmZero : d.rmap_len = 0#64)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 →
          ∃ g0 g1 : AigerSeq,
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            g0.I = g1.I ∧ g0.O = g1.O ∧
            (g0.L = 0 ∧ g1.L = 0 →
              ∀ iv : Nat → Bool, g0.evalComb iv = g1.evalComb iv)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) := by
  have hRmLen : ([] : List UInt8).length = d.rmap_len.toNat := by simp [hRmZero]
  refine eventually_weaken _ _ _ _ ?_
    (cec_fd_accept_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)
  rintro st ⟨hpc, hcs, hsp', hacc⟩
  refine ⟨hpc, hcs, hsp', fun hEq => ?_⟩
  obtain ⟨g0, g1, rm, p, hrm, hP0, hP1, hRm, _, hI, hO, _, _, hTe⟩ := hacc hEq
  exact ⟨g0, g1, hP0, hP1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

/-- Machine counterexample soundness (`ret = 10#64` = `fdSat64`) yielding `MiterNonEquiv`
for the derived step-miter problem. -/
theorem cec_fd_cex_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hh : A.T.mach.Host) (k₀ : Nat)
    (hc : cert.code.IsInfixAt (A.T.mach.prog hh) k₀) (hu : A.T.LabelsUnique hh)
    (s : A.T.mach.MData) (ra : A.T.mach.Addr)
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop)
    (harg0 : A.argAt 0 s = descPtr)
    (harg1 : A.argAt 1 s = hintsPtr)
    (harg2 : A.argAt 2 s = hintsLen)
    (hsp : A.stackPre s ra)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hmem : (A.T.mach.mem s =⋆
      fdPairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 →
          ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
            parseAigerSeq aig0Bs = some g0 ∧
            parseAigerSeq aig1Bs = some g1 ∧
            parseRMap rmapBs g0.I g0.L g1.L = some rm ∧
            buildStepMiterProb g0 g1 rm = some p ∧
            MiterNonEquiv p.toMiter))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (cec_fd_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs rmapBs hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)
  rintro st ⟨hpc, hcs, hsp', _, _, _, hsat⟩
  exact ⟨hpc, hcs, hsp', hsat⟩

/-! ## 3. Closed Machine-Code Non-Vacuity Witnesses (`comb` / `cex` / `seq`) -/

private noncomputable def nvFdPlanEnv : Env :=
  fun f as bs xs m Q X =>
    cecFrontDoorLinkedEnv f as bs xs m Q X ∨ slabEnv nvFdTbl f as bs xs m Q X

private theorem nvFdPlanEnv_wp :
    ∀ f ∈ cecFrontDoorLinkedMod.fns, ∀ xs m Q X,
      nvFdPlanEnv f.name f.as f.rs xs m Q X → Func.wp nvFdPlanEnv f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      (cecFrontDoorLinked_wp f hf xs m Q X hOrig)
  · exact slabEnv_wp_of_mem (List.nodup_append.mp cecFrontDoorLinked_moduleOk.nodup).1
      nvFdTbl_in_linked (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

private theorem nvFdPlanEnv_noExit :
    ∀ f as bs xs m Q X X',
      nvFdPlanEnv f as bs xs m Q X → nvFdPlanEnv f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (cecFrontDoorLinkedEnv_noExit f as bs xs m Q X X' h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

private theorem nvFdCase_run_witness (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack)
    (c : FdNvCase) (retVal : BitVec 64)
    (hrunEq : (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000
      "cec_check_aiger_pair"
      (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
      c.slab).map Prod.fst = some (retVal, ())) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          c.slabBytes (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) := by
  have hfn :=
    (cert.fnSpec_noExit_id cert.host nvFdPlanEnv 0
      cert.code_infix_host cert.labelsUnique
      (moduleOk_checkAcyclic cecFrontDoorLinked_moduleOk)
      (moduleOk_wf cecFrontDoorLinked_moduleOk)
      nvFdPlanEnv_wp
      cecFrontDoorLinkedMod_fn_mem
      (legalSig_three_i64 A.legalSig_i64)
      A.legalSig_i64
      (fun xs m Q X X' h => nvFdPlanEnv_noExit _ _ _ xs m Q X X' h)).2
  let args : Tup Val [i64, i64, i64] :=
    (fdNvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
  have hargs : (A.T.toIsa.assignArgs [i64, i64, i64]).isSome = true :=
    A.assignArgs_i64 3 (by decide)
  have hlen : c.slabBytes.length ≤ A.maxMem := by
    rw [c.slabBytes_len]
    exact Nat.le_trans (by decide) A.maxMem_ge
  have hwit : nvFdPlanEnv "cec_check_aiger_pair" [i64, i64, i64] [i64]
      args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) := by
    cases hrc : runCall (as := [i64, i64, i64]) (bs := [i64]) nvFdTbl 200000
        "cec_check_aiger_pair" args c.slab with
    | none => rw [hrc] at hrunEq; cases hrunEq
    | some p =>
      rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
      rw [hrc] at hrunEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at hrunEq
      exact Or.inr (slabEnv_of_runCall_q c.slab_rel hrc
        (fun rets _ => rets = (retVal, ())) (fun _ _ => congrArg (·, ()) hrunEq)
        (fun _ _ _ _ => False))
  have hmem := A.init.mem_entry (cert.bound "cec_check_aiger_pair") c.slabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "cec_check_aiger_pair") c.slabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) hwit
      (A.init.initState (cert.bound "cec_check_aiger_pair") c.slabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
  · exact hx.elim

/-- Closed machine execution non-vacuity witness: combinational `L = 0` accept (`ret = 20#64`)
paired with `MiterEquiv` on `(combGoldBs, combImplBs)`. -/
theorem cec_fd_nv_comb_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq combImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterEquiv p.toMiter)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          combNvCase.slabBytes
          (fdNvDescPtr, combNvCase.hintsPtr, BitVec.ofNat 64 combNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvFdCase_run_witness A cert hb combNvCase fdAccept64 combNvCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, fd_nv_comb_equiv⟩

/-- Closed machine execution non-vacuity witness: combinational `L = 0` CEX (`ret = 10#64`)
paired with `MiterNonEquiv` on `(combGoldBs, neImplBs)`. -/
theorem cec_fd_nv_cex_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdSat64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb),
          parseAigerSeq combGoldBs = some g0 ∧
          parseAigerSeq neImplBs = some g1 ∧
          parseRMap [] g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          MiterNonEquiv p.toMiter)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          neNvCase.slabBytes
          (fdNvDescPtr, neNvCase.hintsPtr, BitVec.ofNat 64 neNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvFdCase_run_witness A cert hb neNvCase fdSat64 neNvCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, fd_nv_comb_nonequiv⟩

/-- Closed machine execution non-vacuity witness: sequential `L = 1` accept (`ret = 20#64`)
with explicit `RMAP1` paired with `TraceEquiv` under `rm.toRegCorr` on `(seqGoldBs, seqImplBs)`. -/
theorem cec_fd_nv_seq_run_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFrontDoorLinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger_pair" ≤ A.maxStack) :
    Eventually (A.T.mach.step cert.host)
      (fun st =>
        A.T.mach.pc st = A.init.ra0 ∧
        A.retGpr (A.T.mach.data st) = fdAccept64 ∧
        ∃ (g0 g1 : AigerSeq) (rm : RMap) (p : CecProb) (hrm : rm.Wf g0.I g0.L g1.L),
          parseAigerSeq seqGoldBs = some g0 ∧
          parseAigerSeq seqImplBs = some g1 ∧
          parseRMap seqRmapBs g0.I g0.L g1.L = some rm ∧
          buildStepMiterProb g0 g1 rm = some p ∧
          g0.I = g1.I ∧ g0.O = g1.O ∧
          ∃ (hIn : g1.I = g0.I) (hOut : g1.O = g0.O),
            TraceEquiv (g0.toSeqCircuit rm.piConsts) (g1.toSeqCircuit rm.piConsts)
              hIn hOut (rm.toRegCorr g0.L g1.L hrm).Rel)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger_pair")
          seqNvCase.slabBytes
          (fdNvDescPtr, seqNvCase.hintsPtr, BitVec.ofNat 64 seqNvCase.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvFdCase_run_witness A cert hb seqNvCase fdAccept64 seqNvCase_run)
  rintro st ⟨hpc, hret⟩
  obtain ⟨g0, g1, rm, p, h0, h1, hrmp, hprob, hmit⟩ := fd_nv_seq_equiv
  have hrmWf := parseRMap_wf hrmp
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hprob
  exact ⟨hpc, hret, g0, g1, rm, p, hrmWf, h0, h1, hrmp, hprob, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAigerSeq_wf h0) (parseAigerSeq_wf h1)
      hrmWf hprob hI.symm hO.symm hmit⟩

end LeanQbe.T.Examples.Cec.FrontDoorLinkedBridge
