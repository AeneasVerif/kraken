/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSeg
public import LeanQbe.T.Examples.Kissat.Proofs.Full
public import LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp
public import LeanQbe.T.Examples.Kissat.NvCdcl.FullNvCdcl
import LeanQbe.T.Examples.Kissat.Proofs.UnsatPkg
import LeanQbe.T.FlatLemmas

/-!
# Target-Parametric Non-Vacuity Lifts (`Build.Common.FidelityNvCommon`)

Architecture-free (`0` `Amd64`/`Arm64`/`Kraken.{X64,AArch64}` imports, `0` `KissatAbiCommon`,
`0` `public section`) closed-host execution combinators lifting kernel-verified `3v8c` genuine-CDCL
(`NvCdcl.FullNvCdcl`), `PHP(3,2)` UNSAT, and SAT (`Proofs.FullNvPhp`) witnesses onto any
`LinkedCert ... (kissatModule.inlinePlan plan)`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Kissat.Build.Common.FidelityNvCommon

open Std Std.Internal.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.NvKit
open LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Proofs.Full
open LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp
open LeanQbe.T.Examples.Kissat.NvCdcl

/-- Extended environment combining `fullEnv` with `uSlabRunEnv kissatModule`. -/
@[expose] public noncomputable def cdclEnv : Env :=
  fun f as bs xs m Q X =>
    fullEnv f as bs xs m Q X ∨ uSlabRunEnv kissatModule f as bs xs m Q X

public theorem cdcl_moduleOk : ModuleOk cdclEnv kissatModule :=
  ModuleOk.or_uSlabRunEnv full_moduleOk

public theorem cdclEnv_noExit :
    ∀ args m Q X X',
      cdclEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X →
      cdclEnv fullSolveBytesFn.name fullSolveBytesFn.as fullSolveBytesFn.rs args m Q X' := by
  intro args m Q X X' h
  rcases h with h1 | h2
  · exact Or.inl (fullEnv_noExit fullSolveBytesFn fullSolveBytesFn_mem args m Q X X' h1)
  · exact Or.inr (uSlabRunEnv_noExit h2)

private theorem kissat_nv_run_of_cert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    [PostPairOk T] {plan : InlPlan} {maxBound maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan plan) [] [] 0 maxBound)
    (I : TargetInit T maxStack maxMem)
    (hleg : lt.legalSig fullSolveBytesFn.as = fullSolveBytesFn.as ∧
      lt.legalSig fullSolveBytesFn.rs = fullSolveBytesFn.rs)
    (hassign : (T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true)
    (Γ : Env) (hM : ModuleOk Γ kissatModule) (hnoex : InlNoExit Γ fullSolveBytesFn)
    (cnfBytes : List UInt8) (workPtr fuel : BitVec 64) (retVal : Val i64)
    (P : Mem 64 → Prop)
    (hcblen : cnfBytes.length ≤ 2048) (hmemle : 8192 ≤ maxMem) (hbound : maxBound ≤ maxStack)
    (hwitness : Γ fullSolveBytesFn.name fullSolveBytesFn.as [i64]
      (nvM6CnfPtr, BitVec.ofNat 64 cnfBytes.length,
        workPtr, BitVec.ofNat 64 m6NvWorkLen, fuel, ())
      ((m6NvPayload cnfBytes).At 0x1000#64) (fun rets m' => rets = (retVal, ()) ∧ P m')
      (fun _ _ _ _ => False)) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = retVal ∧
        (T.mach.mem (T.mach.data st) =⋆
          P ⋆ T.Exit I.sp0 (cert.bound "kissat_solve_bytes") ⋆ emp))
      (T.mach.mkState (I.initState (as := [i64, i64, i64, i64, i64])
        (cert.bound "kissat_solve_bytes") (m6NvPayload cnfBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cnfBytes.length,
          workPtr, BitVec.ofNat 64 m6NvWorkLen, fuel, ()))
        (T.mach.labelAddr cert.host "kissat_solve_bytes")) := by
  have hbs : (m6NvPayload cnfBytes).length ≤ maxMem := by
    rw [m6NvPayload_length, m6NvWorkLen_eq]
    omega
  exact cert.eventually_ret1_sep_i64_inlinePlan I Γ hM fullSolveBytesFn_mem rfl
    hleg.1 hleg.2 hnoex (m6NvPayload cnfBytes)
    (nvM6CnfPtr, BitVec.ofNat 64 cnfBytes.length,
      workPtr, BitVec.ofNat 64 m6NvWorkLen, fuel, ())
    retVal P hbs hassign hwitness (fun _ _ h => h) hbound

/-- Closed concrete-host `3v8c` genuine-CDCL UNSAT execution lift for any inline-plan `cert`. -/
public theorem run_unsat_cdcl_of_cert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    [PostPairOk T] {plan : InlPlan} {maxBound maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan plan) [] [] 0 maxBound)
    (I : TargetInit T maxStack maxMem)
    (hleg : lt.legalSig fullSolveBytesFn.as = fullSolveBytesFn.as ∧
      lt.legalSig fullSolveBytesFn.rs = fullSolveBytesFn.rs)
    (hassign : (T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true)
    (hmemle : 8192 ≤ maxMem := by decide) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 20#64 ∧
        (T.mach.mem (T.mach.data st) =⋆
          (fun m' => cdclCnf.Unsat ∧
            (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
            loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
            (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
            loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64) ⋆
          T.Exit I.sp0 (cert.bound "kissat_solve_bytes") ⋆ emp))
      (T.mach.mkState (I.initState (as := [i64, i64, i64, i64, i64])
        (cert.bound "kissat_solve_bytes") (m6NvPayload cdclBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
          cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (T.mach.labelAddr cert.host "kissat_solve_bytes")) :=
  kissat_nv_run_of_cert cert I hleg hassign cdclEnv cdcl_moduleOk cdclEnv_noExit
    cdclBytes cdclWorkPtr 1024#64 20#64 _
    (by rw [cdclBytes_length]; decide) hmemle hbound (Or.inr cdcl_uSlabRunEnv_witness)

/-- Closed concrete-host `PHP(3,2)` UNSAT execution lift for any inline-plan `cert`. -/
public theorem run_unsat_php_of_cert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    [PostPairOk T] {plan : InlPlan} {maxBound maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan plan) [] [] 0 maxBound)
    (I : TargetInit T maxStack maxMem)
    (hleg : lt.legalSig fullSolveBytesFn.as = fullSolveBytesFn.as ∧
      lt.legalSig fullSolveBytesFn.rs = fullSolveBytesFn.rs)
    (hassign : (T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true)
    (hmemle : 8192 ≤ maxMem := by decide) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 20#64 ∧
        (T.mach.mem (T.mach.data st) =⋆
          (fun m' => phpCnf.Unsat ∧
            (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          T.Exit I.sp0 (cert.bound "kissat_solve_bytes") ⋆ emp))
      (T.mach.mkState (I.initState (as := [i64, i64, i64, i64, i64])
        (cert.bound "kissat_solve_bytes") (m6NvPayload phpBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
          phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (T.mach.labelAddr cert.host "kissat_solve_bytes")) :=
  kissat_nv_run_of_cert cert I hleg hassign phpEnv php_moduleOk phpEnv_noExit
    phpBytes phpWorkPtr 1024#64 20#64 _
    (by rw [phpBytes_length]; decide) hmemle hbound phpEnv_witness

/-- Closed concrete-host SAT execution lift for any inline-plan `cert`. -/
public theorem run_sat_of_cert
    {T : Target} {L : TargetLayout T} {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa}
    [PostPairOk T] {plan : InlPlan} {maxBound maxStack maxMem : Nat}
    (cert : LinkedCert T L lt hcl (kissatModule.inlinePlan plan) [] [] 0 maxBound)
    (I : TargetInit T maxStack maxMem)
    (hleg : lt.legalSig fullSolveBytesFn.as = fullSolveBytesFn.as ∧
      lt.legalSig fullSolveBytesFn.rs = fullSolveBytesFn.rs)
    (hassign : (T.toIsa.assignArgs [i64, i64, i64, i64, i64]).isSome = true)
    (hmemle : 8192 ≤ maxMem := by decide) (hbound : maxBound ≤ maxStack := by omega) :
    Eventually (T.mach.step cert.host)
      (fun st => T.mach.pc st = I.ra0 ∧ T.mach.getGpr (T.mach.data st) I.ret0 = 10#64 ∧
        (T.mach.mem (T.mach.data st) =⋆
          (fun m' => ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
            (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          T.Exit I.sp0 (cert.bound "kissat_solve_bytes") ⋆ emp))
      (T.mach.mkState (I.initState (as := [i64, i64, i64, i64, i64])
        (cert.bound "kissat_solve_bytes") (m6NvPayload satBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
          satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (T.mach.labelAddr cert.host "kissat_solve_bytes")) :=
  kissat_nv_run_of_cert cert I hleg hassign phpEnv php_moduleOk phpEnv_noExit
    satBytes satWorkPtr 1024#64 10#64 _
    (by rw [satBytes_length]; decide) hmemle hbound satEnv_witness

end LeanQbe.T.Examples.Kissat.Build.Common.FidelityNvCommon
