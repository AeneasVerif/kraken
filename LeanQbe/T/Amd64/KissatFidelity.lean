/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.KissatAbi
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
public import LeanQbe.T.Examples.Kissat.Build.Amd64.Full
public import LeanQbe.T.Examples.Kissat.Proofs.Full
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas

/-!
# Materialized SysV x86-64 Dual SAT+UNSAT Soundness & Non-Vacuity for Kissat 4.0.4 (`421` fns)
Composes `Build.Amd64.Full.fullCert` with `Proofs.Full.full_moduleOk` (`421` fns, `<= std3`,
`XPost := False`): whole-module `FnSpec`, entry dual SAT+UNSAT soundness (`20 → Unsat`,
`10 → ∃ cnf α, Sat`), exact stack bound (`1752` B), and concrete `Mem 64` UNSAT non-vacuity
(`run_unsat`, `run_unsat_maxB`).
-/

set_option autoImplicit false
public section
namespace LeanQbe.T.Amd64.KissatFidelity

open Std Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64 Kraken LeanQbe.T.Examples.Kissat
open Ref Src.Full Spec Proofs.Full Build.Amd64.Full
open Build.Common.CertParamCommon Build.Common.CertParamDual

private theorem mem_allChunks {s : SegChunks x64Target x64LegalTarget [] 0 2048}
    {c : CompiledChunk x64Target x64LegalTarget [] 0} (hc : c ∈ s.chunks) :
    ∀ {segs}, s ∈ segs → c ∈ SegChunks.allChunks segs
  | [], hs => nomatch hs
  | _ :: _, hs => (List.mem_cons.mp hs).elim (fun h => List.mem_append_left _ (h ▸ hc))
      (fun h => List.mem_append_right _ (mem_allChunks hc h))

/-- All `421` signatures in `Src.Full.kissatModule` are fixed by `x64LegalTarget.legalSig`. -/
theorem legalSigAll : LegalSigAll x64LegalTarget kissatModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Exact SysV x86-64 stack bound (`1752` bytes) for `"kissat_solve_bytes"` in `fullCert`. -/
theorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1752 :=
  (fullCert.bound_eq_chunk (mem_allChunks (List.getElem_mem (l := Build.Amd64.Search.cert.chunks)
    (n := 4) (by decide)) (List.mem_of_getElem? (rfl : allSegChunks[118]? = some _)))
    (by decide)).trans rfl

private theorem entry_fnSpec (hh : Host) (k₀ : Nat)
    (hc : fullCert.code.IsInfixAt (x64Target.mach.prog hh) k₀) (hu : x64Target.LabelsUnique hh) :
    x64Target.FnSpec hh "kissat_solve_bytes" (fullEnv "kissat_solve_bytes"
      [i64, i64, i64, i64, i64] [i64]) (fullCert.bound "kissat_solve_bytes") 0 :=
  (fullCert.fnSpec_noExit_id_inlinePlan hh fullEnv k₀ hc hu full_moduleOk
    fullSolveBytesFn_mem rfl rfl (fullEnv_noExit _ fullSolveBytesFn_mem)).2

/-- Whole-module SysV x86-64 `Defined` + `FnSpec` for all `421` functions in `kissatModule`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (fullEnv f.name f.as f.rs) (fullCert.bound f.name) 0 :=
  fullCert.fnSpec_noExit_of_legalSigAll_inlinePlan hh fullEnv k₀ hc hu full_moduleOk legalSigAll
    hf (fullEnv_noExit f hf)

/-- Unconditional SysV x86-64 dual SAT+UNSAT soundness + ABI/memory framing (`XPost := False`). -/
theorem solve_bytes_unsat_x64 [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
            (fullCert.bound "kissat_solve_bytes" + 8) ⋆ R) st.data.dmem)
      ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h3s, ⟨h4, h5⟩, h6⟩ => ⟨h1, h2, h3, h3s, h4, h5, h6⟩)
    (solve_bytes_dual_entry_of_cert x64KissatAbi kissatDualPkg fullCert hh
      (entry_fnSpec hh k₀ hc hu) cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R
      ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ hsp hmem)

/-- Answer-only SysV x86-64 dual SAT+UNSAT soundness (`20 → Unsat`, `10 → ∃ cnf α, Sat`). -/
theorem unsat_correct [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (solve_bytes_unsat_x64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
      hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem)

/-- Closed concrete-host SysV x86-64 UNSAT execution on `fullCert.host` (exact bound). -/
theorem run_unsat :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_unsat_entry_of_cert x64KissatAbi kissatUnsatPkg fullCert
    (entry_fnSpec fullCert.host 0 fullCert.code_infix_host fullCert.labelsUnique)
    x64KissatAbi.maxStack_ge

/-- Closed concrete-host SysV x86-64 UNSAT execution on `fullCert.host` (`2048B` stack). -/
theorem run_unsat_maxB :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 2048 ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64]) 2048
        (m6NvPayload nvM6UnsatBytes) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  run_unsat_maxB_of_cert x64KissatAbi kissatUnsatPkg 2048 fullCert
    (entry_fnSpec fullCert.host 0 fullCert.code_infix_host fullCert.labelsUnique)
    (Nat.le_refl _) (by decide) x64KissatAbi.maxStack_ge

end LeanQbe.T.Amd64.KissatFidelity
