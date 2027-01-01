/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatAbi
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
public import LeanQbe.T.Examples.Kissat.Build.Arm64.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSeg

/-!
# Materialized AAPCS64 AArch64 Dual SAT+UNSAT Soundness & Non-Vacuity for Kissat 4.0.4 (`454` fns)
Composes `Build.Arm64.Full.fullCert` with `Proofs.Full.full_moduleOk` (`454` fns, `<= std3`,
`XPost := False`): whole-module `FnSpec`, entry dual SAT+UNSAT soundness (`20 → Unsat`,
`10 → ∃ cnf α, Sat`), exact stack bound (`1600` B), and concrete `Mem 64` UNSAT non-vacuity
(`run_unsat`, `run_unsat_maxB`).
-/

set_option autoImplicit false
public section
namespace LeanQbe.T.Arm64.KissatFidelity

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat
open Kraken.AArch64
open Kraken (Labels)
open Ref Src.Full Spec Proofs.Full Build.Arm64.Full
open Build.Common.CertParamCommon Build.Common.CertParamDual

/-- All `454` signatures in `Src.Full.kissatModule` are fixed by `armLegalTarget.legalSig`. -/
theorem legalSigAll : LegalSigAll armLegalTarget kissatModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Exact AAPCS64 AArch64 stack bound (`1664` bytes) for `"kissat_solve_bytes"` in `fullCert`. -/
theorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1664 :=
  (fullCert.bound_eq_chunk (SegChunks.mem_allChunks
    (List.getElem_mem (l := Build.Arm64.Search.cert.part1.chunks) (n := 1) (by decide))
    (List.mem_of_getElem? (rfl : allSegChunks[280]? = some _))) (by decide)).trans rfl

private theorem entry_fnSpec (hh : Host) (k₀ : Nat)
    (hc : fullCert.code.IsInfixAt (armTarget.mach.prog hh) k₀) (hu : armTarget.LabelsUnique hh) :
    armTarget.FnSpec hh "kissat_solve_bytes" (fullEnv "kissat_solve_bytes"
      [i64, i64, i64, i64, i64] [i64]) (fullCert.bound "kissat_solve_bytes") 0 :=
  (fullCert.fnSpec_noExit_id_inlinePlan hh fullEnv k₀ hc hu full_moduleOk
    fullSolveBytesFn_mem rfl rfl (fullEnv_noExit _ fullSolveBytesFn_mem)).2

/-- Whole-module AAPCS64 AArch64 `Defined` + `FnSpec` for all `454` functions in `kissatModule`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (fullEnv f.name f.as f.rs) (fullCert.bound f.name) 0 :=
  fullCert.fnSpec_noExit_of_legalSigAll_inlinePlan hh fullEnv k₀ hc hu full_moduleOk legalSigAll
    hf (fullEnv_noExit f hf)

/-- Unconditional AAPCS64 AArch64 dual SAT+UNSAT soundness + ABI/memory framing
(`XPost := False`). -/
theorem solve_bytes_unsat_arm64 [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0) (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
          (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
            (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h3s, ⟨h4, h5⟩, h6⟩ => ⟨h1, h2, h3, h3s, h4, h5, h6⟩)
    (solve_bytes_dual_entry_of_cert arm64KissatAbi kissatDualPkg fullCert hh
      (entry_fnSpec hh k₀ hc hu) cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R
      ⟨hx0, hx1, hx2, hx3, hx4⟩ ⟨hra, hsp⟩ hmem)

/-- Answer-only AAPCS64 AArch64 dual SAT+UNSAT soundness (`20 → Unsat`, `10 → ∃ cnf α, Sat`). -/
theorem unsat_correct [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0) (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
          (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (solve_bytes_unsat_arm64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
      hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem)

/-- Closed concrete-host AAPCS64 AArch64 UNSAT execution on `fullCert.host` (exact bound). -/
theorem run_unsat :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_unsat_entry_of_cert arm64KissatAbi kissatUnsatPkg fullCert
    (entry_fnSpec fullCert.host 0 fullCert.code_infix_host fullCert.labelsUnique)
    arm64KissatAbi.maxStack_ge

/-- Closed concrete-host AAPCS64 AArch64 UNSAT execution on `fullCert.host` (`2048B` stack). -/
theorem run_unsat_maxB :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 2048 ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64]) 2048
        (m6NvPayload nvM6UnsatBytes) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_unsat_maxB_of_cert arm64KissatAbi kissatUnsatPkg 2048 fullCert
    (entry_fnSpec fullCert.host 0 fullCert.code_infix_host fullCert.labelsUnique)
    (Nat.le_refl _) (by decide) arm64KissatAbi.maxStack_ge

end LeanQbe.T.Arm64.KissatFidelity
