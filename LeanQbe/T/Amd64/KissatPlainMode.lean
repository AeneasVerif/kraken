/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.KissatAbi
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
public import LeanQbe.T.Examples.Kissat.Build.Amd64.PlainMode
public import LeanQbe.T.Examples.Kissat.Proofs.PlainMode
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSeg
import LeanQbe.T.AbiLemmas

/-!
# Materialized SysV x86-64 Kissat `--plain` (`cfgIdPlain`) Dual SAT+UNSAT Soundness
(`LeanQbe.T.Amd64.KissatPlainMode`)

Composes `Build.Amd64.PlainMode.fullCfgCert` (`462` functions) with
`Proofs.PlainMode.fullCfg_moduleOk` (`<= std3`, `XPost := False`):
1. Exact stack bounds (`plain_stack_bound = 1736 B`, `cfg_stack_bound = 1784 B`) and whole-module
   `cfg_module_fnspec` across all `462` functions.
2. `solve_bytes_plain_x64` & `plain_unsat_correct`: SysV x86-64 dual SAT+UNSAT soundness, totality,
   and callee-saved/heap framing for `"kissat_solve_bytes_plain"`.
3. `solve_bytes_cfg_plain_x64`: SysV x86-64 dual SAT+UNSAT + 13-option `PlainOptions13Ok` soundness
   for `"kissat_solve_bytes_cfg"` called with `%r9 = cfgIdPlain` (`1#64`).
4. `run_plain_unsat`: Closed concrete-host UNSAT execution on `fullCfgCert.host`.
-/

set_option autoImplicit false
public section

namespace LeanQbe.T.Amd64.KissatPlainMode

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.Kissat
open Kraken (Labels)
open Ref Src.PlainMode Spec Spec.Config Spec.PlainMode Proofs.PlainMode
open Build.Amd64.PlainMode Build.Common.CertParamCommon Build.Common.CertParamDual

/-- All `462` signatures in `Src.PlainMode.kissatCfgModule` are fixed by
`x64LegalTarget.legalSig`. -/
theorem legalSigAll : LegalSigAll x64LegalTarget kissatCfgModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Exact SysV x86-64 stack bound (`1736` bytes) for `"kissat_solve_bytes_plain"`. -/
theorem plain_stack_bound : fullCfgCert.bound "kissat_solve_bytes_plain" = 1736 :=
  (fullCfgCert.bound_eq_chunk (SegChunks.mem_allChunks
    (List.getElem_mem (l := Build.Amd64.PlainMode.cert.part2.chunks) (n := 1) (by decide))
    (List.mem_of_getElem? (rfl : allCfgSegChunks[289]? = some _))) (by decide)).trans rfl

/-- Exact SysV x86-64 stack bound (`1784` bytes) for `"kissat_solve_bytes_cfg"`. -/
theorem cfg_stack_bound : fullCfgCert.bound "kissat_solve_bytes_cfg" = 1784 :=
  (fullCfgCert.bound_eq_chunk (SegChunks.mem_allChunks
    (List.getElem_mem (l := Build.Amd64.PlainMode.cert.part2.chunks) (n := 2) (by decide))
    (List.mem_of_getElem? (rfl : allCfgSegChunks[289]? = some _))) (by decide)).trans rfl

private theorem plain_entry_fnSpec (hh : Host) (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt (x64Target.mach.prog hh) k₀)
    (hu : x64Target.LabelsUnique hh) :
    x64Target.FnSpec hh "kissat_solve_bytes_plain"
      (fullCfgEnv "kissat_solve_bytes_plain" [i64, i64, i64, i64, i64] [i64])
      (fullCfgCert.bound "kissat_solve_bytes_plain") 0 :=
  (fullCfgCert.fnSpec_noExit_id_inlinePlan hh fullCfgEnv k₀ hc hu fullCfg_moduleOk
    plainSolveBytesFn_mem rfl rfl (fullCfgEnv_noExit _ plainSolveBytesFn_mem)).2

private theorem cfg_entry_fnSpec (hh : Host) (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt (x64Target.mach.prog hh) k₀)
    (hu : x64Target.LabelsUnique hh) :
    x64Target.FnSpec hh "kissat_solve_bytes_cfg"
      (fullCfgEnv "kissat_solve_bytes_cfg" [i64, i64, i64, i64, i64, i64] [i64])
      (fullCfgCert.bound "kissat_solve_bytes_cfg") 0 :=
  (fullCfgCert.fnSpec_noExit_id_inlinePlan hh fullCfgEnv k₀ hc hu fullCfg_moduleOk
    cfgSolveBytesFn_mem rfl rfl (fullCfgEnv_noExit _ cfgSolveBytesFn_mem)).2

/-- Whole-module SysV x86-64 `Defined` + `FnSpec` for all `462` functions in `kissatCfgModule`. -/
theorem cfg_module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCfgCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatCfgModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (fullCfgEnv f.name f.as f.rs) (fullCfgCert.bound f.name) 0 :=
  fullCfgCert.fnSpec_noExit_of_legalSigAll_inlinePlan hh fullCfgEnv k₀ hc hu fullCfg_moduleOk
    legalSigAll hf (fullCfgEnv_noExit f hf)

/-- Unconditional SysV x86-64 dual SAT+UNSAT soundness + framing for `"kissat_solve_bytes_plain"`.
-/
theorem solve_bytes_plain_x64 [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
        (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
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
          region (s.regs.get64 .rsp -
            BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
            (fullCfgCert.bound "kissat_solve_bytes_plain" + 8) ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes_plain"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h3s, ⟨h4, h5⟩, h6⟩ => ⟨h1, h2, h3, h3s, h4, h5, h6⟩)
    (solve_bytes_dual_of_fnspec x64KissatAbi kissatPlainDualPkg hh
      (plain_entry_fnSpec hh k₀ hc hu) cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R
      ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ hsp hmem)

/-- Answer-only SysV x86-64 dual SAT+UNSAT soundness for `"kissat_solve_bytes_plain"`. -/
theorem plain_unsat_correct [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
        (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes_plain"⟩ :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (solve_bytes_plain_x64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
      hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem)

/-- SysV x86-64 dual SAT+UNSAT + 13-option `PlainOptions13Ok` soundness for
`"kissat_solve_bytes_cfg"` called with `%r9 = cfgIdPlain` (`1#64`). -/
theorem solve_bytes_cfg_plain_x64 [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hr9 : s.regs.get64 .r9 = cfgIdPlain)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_cfg"))
        (fullCfgCert.bound "kissat_solve_bytes_cfg") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∃ w, cfgOfId? cfgIdPlain = some w ∧ PlainOptions13Ok w) ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          region (s.regs.get64 .rsp -
            BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_cfg"))
            (fullCfgCert.bound "kissat_solve_bytes_cfg" + 8) ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes_cfg"⟩ := by
  let b := fullCfgCert.bound "kissat_solve_bytes_cfg"
  have hm0 : ((bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
      (x64Target.Entry (s.regs.get64 .rsp) ra b ⋆ R)) s.dmem := by
    rw [← sep_assoc]; exact hmem
  obtain ⟨m, hm_in, hm_dmem⟩ := KissatCertCommon.sep_exists_eq hm0
  have hm_dmem' : (Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra b ⋆ R) s.dmem := by
    rw [sep_assoc]; exact hm_dmem
  have hspec : fullCfgEnv "kissat_solve_bytes_cfg" [i64, i64, i64, i64, i64, i64] [i64]
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel,
        cfgIdPlain, ()) m
      (fun r m' =>
        (∃ w, cfgOfId? cfgIdPlain = some w ∧ PlainOptions13Ok w) ∧
        (r.fst = 0#64 ∨ r.fst = 10#64 ∨ r.fst = 20#64) ∧
        (r.fst = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (r.fst = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) m')
      (fun _ _ _ _ => False) := by
    refine fullCfgEnv_solve_bytes_cfg_of ?_
    unfold solveBytesCfgDualSpec Spec.Lib.FnContract.toSpec
    refine ⟨(cnfBytes, wlen), emp, ⟨rfl, rfl, hcfit, hwfit⟩,
      by rw [sep_emp]; exact hm_in, ?_⟩
    rintro ⟨r, ⟨⟩⟩ ⟨⟩ m' ⟨_, hpl, _⟩ hm'
    rw [sep_emp] at hm'
    obtain ⟨w, hw, h13, ⟨⟨hdom, h20, _⟩, h10⟩⟩ := hpl rfl
    exact ⟨⟨w, hw, h13⟩, hdom, h20, h10, hm'⟩
  have hargs : x64Target.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel,
        cfgIdPlain, ()) s := by
    dsimp only [Target.ArgsIn]
    exact ⟨_, rfl,
      .cons ⟨by decide, by simpa using hrdi⟩
        (.cons ⟨by decide, by simpa using hrsi⟩
          (.cons ⟨by decide, by simpa using hrdx⟩
            (.cons ⟨by decide, by simpa using hrcx⟩
              (.cons ⟨by decide, by simpa using hr8⟩
                (.cons ⟨by decide, by simpa using hr9⟩ .nil)))))⟩
  refine eventually_weaken _ _ _ _ ?_
    (cfg_entry_fnSpec hh k₀ hc hu _ m _ _ hspec s ra R hargs trivial hsp hm_dmem')
  rintro st (⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨h13, hdom, h20, h10, hm'⟩, hret, hrest, hst⟩ |
    ⟨_, _, _, _, hX, _⟩)
  · have hrv : st.data.regs.get64 .rax = rv := x64Init.retsIn_singleton _ _ hret
    rw [← hrv] at hdom h20 h10
    dsimp only [Target.Exit, x64Target, x64Frame] at hst
    rw [sep_assoc] at hst
    have hst' := sep_mono (fun _ heq => heq ▸ hm') hst
    rw [← sep_assoc] at hst'
    exact ⟨hpc, h13, hdom, h20, h10, fun r hr => hrest.1 r hr, hrest.2, hst'⟩
  · exact False.elim hX

/-- Closed concrete-host SysV x86-64 UNSAT execution on `fullCfgCert.host` (`--plain`). -/
theorem run_plain_unsat :
    Eventually (x64Target.mach.step fullCfgCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCfgCert.bound "kissat_solve_bytes_plain") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr fullCfgCert.host "kissat_solve_bytes_plain")) :=
  run_unsat_entry_of_cert x64KissatAbi kissatPlainUnsatPkg fullCfgCert
    (plain_entry_fnSpec fullCfgCert.host 0 fullCfgCert.code_infix_host fullCfgCert.labelsUnique)
    x64KissatAbi.maxStack_ge

end LeanQbe.T.Amd64.KissatPlainMode
