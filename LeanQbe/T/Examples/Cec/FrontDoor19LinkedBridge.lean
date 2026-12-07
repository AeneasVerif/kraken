/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.BenchmarkCertKit
public import LeanQbe.T.Examples.Cec.FrontDoor19.Link
public import LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv
import LeanQbe.T.NvKit.InterpPin
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg

/-!
# Arch-Free AIGER 1.9 Front-Door Linked Certificate Bridge (`Cec.FrontDoor19LinkedBridge`)

Strictly arch-free (`0` `Amd64`/`Arm64`/`Kraken.X64`/`Kraken.AArch64` imports, `0`
`Spill`/`Live` imports, `<= std3`) bridge lifting any zero-recompilation `LinkedCert` for
`Cec.FrontDoor19.Link.cecFd19LinkedMod` (`584` fns, `0` externs, `0` exits) into:
1. `cec_fd19_fnSpec_of_linked_cert`: target `Defined` + `FnSpec` for `"cec_check_aiger19_pair"`.
2. `cec_fd19_sound_of_linked_cert` / `accept_sound` / `comb_sound` / `cex_sound`: `BenchAbi`
   `Eventually` machine soundness (`20#64 → TraceEquiv` + `ResetCompat`, `10#64 → MiterNonEquiv`).
3. `cec_fd19_nv_{hdr9,bjf,rst}_run_of_linked_cert`: closed `TargetInit` non-vacuous execution
   witnesses for `9`-field accept (`20#64`), `B/J/F ≠ 0` seq accept (`20#64`), and reset
   mismatch reject (`0#64`).
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.NvKit LeanQbe.T.BenchmarkCertKit
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Spec
open LeanQbe.T.Examples.Cec.FrontDoor.Src.StepMiter
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.CheckReset
open LeanQbe.T.Examples.Cec.FrontDoor19.Src.Module
open LeanQbe.T.Examples.Cec.FrontDoor19.Spec
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.Full
open LeanQbe.T.Examples.Cec.FrontDoor19.Link
open LeanQbe.T.Examples.Cec.FrontDoor19.Proofs.FullNv

/-! ## 1. Separation Footprint & Linked Module `ModuleOk` Helpers -/

/-- Contiguous separation-logic heap footprint required by `cec_check_aiger19_pair`. -/
@[expose] def fd19PairFootprint (descPtr hintsPtr : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) : Mem 64 → Prop :=
  cecPairDescMem descPtr d ⋆ bytesMem d.aig0_ptr aig0Bs ⋆
    bytesMem d.aig1_ptr aig1Bs ⋆ bytesMem d.rmap_ptr rmapBs ⋆
    bytesMem hintsPtr hintsBs ⋆ bytesMem d.work_ptr workBs

private theorem moduleOk_checkAcyclic {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    M.checkAcyclic = true :=
  LeanQbe.T.Examples.Kissat.Spec.moduleCheckAcyclic_of_moduleOk hM

private theorem moduleOk_wf {Γ : Env} {M : Module} (hM : ModuleOk Γ M) :
    ∀ f ∈ M.fns, f.Wf := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (hM.fnsOk pre f post hsp).1

private theorem cecFd19Linked_wp :
    ∀ f ∈ cecFd19LinkedMod.fns, ∀ xs m Q X,
      cecFd19LinkedEnv f.name f.as f.rs xs m Q X →
      Func.wp cecFd19LinkedEnv f.body xs m Q X := fun f hf => by
  obtain ⟨pre, post, hsp⟩ := List.append_of_mem hf
  exact (cecFd19Linked_moduleOk.fnsOk pre f post hsp).2.2

private theorem fd19PairEnv_spec_intro
    (descPtr hintsPtr hintsLen : BitVec 64) (d : CecPairDescState)
    (aig0Bs aig1Bs rmapBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop) (m : Mem 64)
    (hDescNz : descPtr ≠ 0#64)
    (hA0Len : aig0Bs.length = d.aig0_len.toNat)
    (hA1Len : aig1Bs.length = d.aig1_len.toNat)
    (hRmLen : rmapBs.length = d.rmap_len.toNat)
    (hHintsLen : hintsBs.length = hintsLen.toNat)
    (hWCapLen : workBs.length = d.work_cap.toNat)
    (hm : (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ R) m) :
    cecFd19LinkedEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64]
      (descPtr, hintsPtr, hintsLen, ()) m
      (fun (res, ()) m' =>
        ∃ workBs' : List UInt8,
          workBs'.length = d.work_cap.toNat ∧
          (res = fdAccept64 ∨ res = fdSat64 ∨ res = fdReject64) ∧
          (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs' ⋆ R) m' ∧
          (res = fdAccept64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
              (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
              ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
                TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                  (h1.base.toSeqCircuit rm.piConsts)
                  hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
          (res = fdSat64 →
            ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
              parseAiger19 aig0Bs = some h0 ∧
              parseAiger19 aig1Bs = some h1 ∧
              h0.cons.size = 0 ∧
              h1.cons.size = 0 ∧
              parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
              ResetCompat h0.base h1.base rm ∧
              buildStepMiterProb h0.base h1.base rm = some p ∧
              MiterNonEquiv p.toMiter))
      (fun _ _ _ _ => False) := by
  have hPairSig : cecCheckAiger19PairFn.sig ∈ cecFd19PairModule.fns.map Fn.sig :=
    List.mem_map_of_mem (by
      rw [cecFd19PairModule_fns_split]
      exact List.mem_append_right _ List.mem_cons_self)
  refine Env.linkUnion_inr hPairSig ?_
  refine fd19PairEnv_row_at 27
    ⟨"cec_check_aiger19_pair", [i64, i64, i64], [i64], cecCheckAiger19PairSpec, true⟩
    (by rfl) (by intro _ _ _ _ h; exact h)
    (descPtr, hintsPtr, hintsLen, ()) m _ (fun _ _ _ _ => False) ?_
  dsimp only [fd19PairFootprint] at hm ⊢
  refine ⟨d, aig0Bs, aig1Bs, rmapBs, hintsBs, workBs, R,
    hDescNz, hA0Len, hA1Len, hRmLen, hHintsLen, hWCapLen, hm, ?_⟩
  intro res workBs' m' hLen hRes hAcc hSat hm'
  refine ⟨workBs', hLen, hRes, hm', ?_, hSat⟩
  intro hEqAcc
  obtain ⟨h0, h1, rm, p, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hMiter⟩ := hAcc hEqAcc
  have hwf0 := (parseAiger19_wf hP0).base_wf
  have hwf1 := (parseAiger19_wf hP1).base_wf
  have hrm := parseRMap_wf hRm
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hProb
  exact ⟨h0, h1, rm, p, hrm, hP0, hP1, hC0, hC1, hRm, hRst, hProb, hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv hwf0 hwf1 hrm hProb hI.symm hO.symm hMiter⟩

/-! ## 2. Arch-Free `BenchAbi` Soundness Lifts -/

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
  cert.fnSpec_noExit_id hh cecFd19LinkedEnv k₀ hc hu
    (moduleOk_checkAcyclic cecFd19Linked_moduleOk)
    (moduleOk_wf cecFd19Linked_moduleOk)
    cecFd19Linked_wp
    cecFd19LinkedMod_fn_mem
    (legalSig_three_i64 A.legalSig_i64)
    A.legalSig_i64
    (fun args m Q X X' h => cecFd19LinkedEnv_noExit _ _ _ args m Q X X' h)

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
        (A.retGpr (A.T.mach.data st) = fdAccept64 →
          ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
            (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧
            parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧
            h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
              TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                (h1.base.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 →
          ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
            parseAiger19 aig0Bs = some h0 ∧
            parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧
            h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) := by
  have hfn := (cec_fd19_fnSpec_of_linked_cert A cert hh k₀ hc hu).2
  obtain ⟨m, hm, hmEq⟩ := sep_extract_eq hmem
  have hmEmp :
      (fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆ emp) m := by
    rw [sep_emp]; exact hm
  have hspec := fd19PairEnv_spec_intro descPtr hintsPtr hintsLen d
    aig0Bs aig1Bs rmapBs hintsBs workBs emp m
    hDescNz hA0Len hA1Len hRmLen hHintsLen hWCapLen hmEmp
  refine eventually_weaken _ _ _ _ ?_
    (abi_of_returns_ret1_q A hh hfn hspec s ra R (A.argsIn_3 harg0 harg1 harg2) hsp hmEq)
  rintro st ⟨hpc, hcs, hsp', m', ⟨workBs', hwLen, hres, hm', hacc, hsat⟩, hmSt⟩
  rw [sep_emp] at hm'
  exact ⟨hpc, hcs, hsp', hres,
    ⟨workBs', hwLen, sep_mono (fun _ => sep_mono (fun _ e => e ▸ hm')) hmSt⟩, hacc, hsat⟩

/-- Machine accept soundness (`ret = 20#64` = `fdAccept64`) implying AIGER 1.9 `TraceEquiv`. -/
theorem cec_fd19_accept_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 →
          ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb)
            (hrm : rm.Wf h0.base.I h0.base.L h1.base.L),
            parseAiger19 aig0Bs = some h0 ∧
            parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧
            h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            ∃ (hIn : h1.base.I = h0.base.I) (hOut : h1.base.O = h0.base.O),
              TraceEquiv (h0.base.toSeqCircuit rm.piConsts)
                (h1.base.toSeqCircuit rm.piConsts)
                hIn hOut (rm.toRegCorr h0.base.L h1.base.L hrm).Rel))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (cec_fd19_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs rmapBs hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)
  rintro st ⟨hpc, hcs, hsp', _, _, hacc, _⟩
  exact ⟨hpc, hcs, hsp', hacc⟩

/-- Combinational (`L = 0`, empty RMAP) machine accept soundness (`ret = 20#64` = `fdAccept64`). -/
theorem cec_fd19_comb_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs [] hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdAccept64 →
          ∃ h0 h1 : Aiger19,
            parseAiger19 aig0Bs = some h0 ∧
            parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧
            h1.cons.size = 0 ∧
            h0.base.I = h1.base.I ∧ h0.base.O = h1.base.O ∧
            (h0.base.L = 0 ∧ h1.base.L = 0 →
              ∀ iv : Nat → Bool, h0.base.evalComb iv = h1.base.evalComb iv)))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) := by
  have hRmLen : ([] : List UInt8).length = d.rmap_len.toNat := by simp [hRmZero]
  refine eventually_weaken _ _ _ _ ?_
    (cec_fd19_accept_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs [] hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)
  rintro st ⟨hpc, hcs, hsp', hacc⟩
  refine ⟨hpc, hcs, hsp', fun hEq => ?_⟩
  obtain ⟨h0, h1, rm, p, hrm, hP0, hP1, hC0, hC1, hRm, _, _, hI, hO, _, _, hTe⟩ := hacc hEq
  exact ⟨h0, h1, hP0, hP1, hC0, hC1, hI, hO, fun ⟨hL0, hL1⟩ =>
    evalComb_eq_of_traceEquiv hrm hL0 hL1 (parseRMap_empty_piConsts hRm) hTe⟩

/-- Machine counterexample soundness (`ret = 10#64` = `fdSat64`) yielding `MiterNonEquiv`. -/
theorem cec_fd19_cex_sound_of_linked_cert (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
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
      fd19PairFootprint descPtr hintsPtr d aig0Bs aig1Bs rmapBs hintsBs workBs ⋆
      A.entryFrame s ra (cert.bound "cec_check_aiger19_pair") ⋆ R)) :
    Eventually (A.T.mach.step hh)
      (fun st =>
        A.T.mach.pc st = ra ∧
        A.calleeSavedOk s (A.T.mach.data st) ∧
        A.spRestored s (A.T.mach.data st) ∧
        (A.retGpr (A.T.mach.data st) = fdSat64 →
          ∃ (h0 h1 : Aiger19) (rm : RMap) (p : CecProb),
            parseAiger19 aig0Bs = some h0 ∧
            parseAiger19 aig1Bs = some h1 ∧
            h0.cons.size = 0 ∧
            h1.cons.size = 0 ∧
            parseRMap rmapBs h0.base.I h0.base.L h1.base.L = some rm ∧
            ResetCompat h0.base h1.base rm ∧
            buildStepMiterProb h0.base h1.base rm = some p ∧
            MiterNonEquiv p.toMiter))
      (A.T.mach.mkState s (A.T.mach.labelAddr hh "cec_check_aiger19_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (cec_fd19_sound_of_linked_cert A cert hh k₀ hc hu s ra descPtr hintsPtr hintsLen d
      aig0Bs aig1Bs rmapBs hintsBs workBs R harg0 harg1 harg2 hsp hDescNz
      hA0Len hA1Len hRmLen hHintsLen hWCapLen hmem)
  rintro st ⟨hpc, hcs, hsp', _, _, _, hsat⟩
  exact ⟨hpc, hcs, hsp', hsat⟩

/-! ## 3. Closed Machine-Code Non-Vacuity Witnesses (`hdr9` / `bjf` / `rst`) -/

private noncomputable def nvFd19PlanEnv : Env :=
  fun f as bs xs m Q X =>
    cecFd19LinkedEnv f as bs xs m Q X ∨ slabEnv nvFd19Tbl f as bs xs m Q X

private theorem nvFd19PlanEnv_wp :
    ∀ f ∈ cecFd19LinkedMod.fns, ∀ xs m Q X,
      nvFd19PlanEnv f.name f.as f.rs xs m Q X → Func.wp nvFd19PlanEnv f.body xs m Q X := by
  intro f hf xs m Q X h
  rcases h with hOrig | hSlab
  · exact Func.spec_env_mono (fun _ _ _ _ _ _ _ hg => Or.inl hg)
      (cecFd19Linked_wp f hf xs m Q X hOrig)
  · exact slabEnv_wp_of_mem (List.nodup_append.mp cecFd19Linked_moduleOk.nodup).1
      nvFd19Tbl_in_linked (fun _ _ _ _ _ _ _ hs => Or.inr hs) f hf xs m Q X hSlab

private theorem nvFd19PlanEnv_noExit :
    ∀ f as bs xs m Q X X',
      nvFd19PlanEnv f as bs xs m Q X → nvFd19PlanEnv f as bs xs m Q X' := by
  intro f as bs xs m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (cecFd19LinkedEnv_noExit f as bs xs m Q X X' h1)
  · rcases h2 with ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩
    exact Or.inr ⟨tf, fuel, s, s', res, hl, hrel, hrun, hQ⟩

private theorem nvFd19Case_run_witness (A : BenchAbi) [PostPairOk A.T] {maxB : Nat}
    (cert : LinkedCert A.T A.L A.lt A.hcl cecFd19LinkedMod [] [] 0 maxB)
    (hb : cert.bound "cec_check_aiger19_pair" ≤ A.maxStack)
    (c : Fd19NvCase) (retVal : BitVec 64)
    (hrunEq : (runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000
      "cec_check_aiger19_pair"
      (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
      c.slab).map Prod.fst = some (retVal, ())) :
    Eventually (A.T.mach.step cert.host)
      (fun st => A.T.mach.pc st = A.init.ra0 ∧ A.retGpr (A.T.mach.data st) = retVal)
      (A.T.mach.mkState
        (A.init.initState (as := [i64, i64, i64]) (cert.bound "cec_check_aiger19_pair")
          c.slabBytes (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ()))
        (A.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) := by
  have hfn :=
    (cert.fnSpec_noExit_id cert.host nvFd19PlanEnv 0
      cert.code_infix_host cert.labelsUnique
      (moduleOk_checkAcyclic cecFd19Linked_moduleOk)
      (moduleOk_wf cecFd19Linked_moduleOk)
      nvFd19PlanEnv_wp
      cecFd19LinkedMod_fn_mem
      (legalSig_three_i64 A.legalSig_i64)
      A.legalSig_i64
      (fun xs m Q X X' h => nvFd19PlanEnv_noExit _ _ _ xs m Q X X' h)).2
  let args : Tup Val [i64, i64, i64] :=
    (fd19NvDescPtr, c.hintsPtr, BitVec.ofNat 64 c.hintsBs.length, ())
  have hargs : (A.T.toIsa.assignArgs [i64, i64, i64]).isSome = true :=
    A.assignArgs_i64 3 (by decide)
  have hlen : c.slabBytes.length ≤ A.maxMem := by
    rw [c.slabBytes_len]
    exact Nat.le_trans (by decide) A.maxMem_ge
  have hwit : nvFd19PlanEnv "cec_check_aiger19_pair" [i64, i64, i64] [i64]
      args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) := by
    cases hrc : runCall (as := [i64, i64, i64]) (bs := [i64]) nvFd19Tbl 200000
        "cec_check_aiger19_pair" args c.slab with
    | none => rw [hrc] at hrunEq; cases hrunEq
    | some p =>
      rcases p with ⟨⟨r, ⟨⟩⟩, s'⟩
      rw [hrc] at hrunEq
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, and_true] at hrunEq
      exact Or.inr (slabEnv_of_runCall_q c.slab_rel hrc
        (fun rets _ => rets = (retVal, ())) (fun _ _ => congrArg (·, ()) hrunEq)
        (fun _ _ _ _ => False))
  have hmem := A.init.mem_entry (cert.bound "cec_check_aiger19_pair") c.slabBytes args hb hlen
  rw [← A.init.get_sp (cert.bound "cec_check_aiger19_pair") c.slabBytes args] at hmem
  refine eventually_weaken _ _ _ _ ?_
    (hfn args c.mem (fun rets _ => rets = (retVal, ())) (fun _ _ _ _ => False) hwit
      (A.init.initState (cert.bound "cec_check_aiger19_pair") c.slabBytes args)
      A.init.ra0 emp
      (A.init.argsIn _ _ _ hargs)
      (A.init.raReg _ _ _)
      (by rw [A.init.get_sp]; exact A.init.spEntry)
      hmem)
  rintro st (⟨hpc, _, _, hret, hrets, _, _⟩ | ⟨_, _, _, _, hx, _⟩)
  · subst hret
    exact ⟨hpc, A.retGpr_eq_of_retsIn hrets⟩
  · exact hx.elim

/-- Closed machine execution non-vacuity witness: `9`-field `0 0 0 0` accept (`ret = 20#64`)
paired with `fd19_nv_hdr9_equiv`. -/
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
        (A.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvFd19Case_run_witness A cert hb hdr9NvCase fdAccept64 hdr9NvCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, fd19_nv_hdr9_equiv⟩

/-- Closed machine execution non-vacuity witness: non-zero `B/J/F` sequential accept
(`ret = 20#64`) paired with `TraceEquiv` on `(bjfGoldBs, bjfImplBs, seq19RmapBs)`. -/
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
  refine eventually_weaken _ _ _ _ ?_
    (nvFd19Case_run_witness A cert hb bjfNvCase fdAccept64 bjfNvCase_run)
  rintro st ⟨hpc, hret⟩
  obtain ⟨h0, h1, rm, p, hP0, hP1, hB, hJ, hF, hC0, hC1, hrmp, hRst, hprob, hmit⟩ :=
    fd19_nv_bjf_seq_equiv
  have hrmWf := parseRMap_wf hrmp
  obtain ⟨hI, hO⟩ := buildStepMiterProb_io hprob
  exact ⟨hpc, hret, h0, h1, rm, p, hrmWf, hP0, hP1, hB, hJ, hF, hC0, hC1, hrmp, hRst, hprob,
    hI, hO, hI.symm, hO.symm,
    aigPair_stepMiter_implies_traceEquiv (parseAiger19_wf hP0).base_wf
      (parseAiger19_wf hP1).base_wf hrmWf hprob hI.symm hO.symm hmit⟩

/-- Closed machine execution non-vacuity witness: latch-reset mismatch (`0` vs `1`) reject
(`ret = 0#64`) paired with `fd19_nv_rst_mismatch`. -/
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
        (A.T.mach.labelAddr cert.host "cec_check_aiger19_pair")) := by
  refine eventually_weaken _ _ _ _ ?_
    (nvFd19Case_run_witness A cert hb rstNvCase fdReject64 rstNvCase_run)
  rintro st ⟨hpc, hret⟩
  exact ⟨hpc, hret, fd19_nv_rst_mismatch⟩

end LeanQbe.T.Examples.Cec.FrontDoor19LinkedBridge
