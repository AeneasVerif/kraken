/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatAbi
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
public import LeanQbe.T.Examples.Kissat.Build.Common.CertParamDual
public import LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode
public import LeanQbe.T.Examples.Kissat.Proofs.PlainMode
import Kraken.Mem
import Kraken.Separation
import LeanQbe.T.FlatLemmas
import LeanQbe.T.MainCertSeg
import LeanQbe.T.AbiLemmas
import LeanQbe.T.Logic.Bytes

/-!
# Materialized AAPCS64 Arm64 Kissat `--plain` (`cfgIdPlain`) Dual SAT+UNSAT Soundness
(`LeanQbe.T.Arm64.KissatPlainMode`)

Composes `Build.Arm64.PlainMode.fullCfgCert` (`462` functions) with
`Proofs.PlainMode.fullCfg_moduleOk` (`<= std3`, `XPost := False`):
1. Exact stack bounds (`plain_stack_bound = 1536 B`, `cfg_stack_bound = 1680 B`) and whole-module
   `cfg_module_fnspec` across all `462` functions.
2. `solve_bytes_plain_arm64` & `plain_unsat_correct`: AAPCS64 Arm64 dual SAT+UNSAT soundness,
   totality, and callee-saved/heap framing for `"kissat_solve_bytes_plain"`.
3. `solve_bytes_cfg_plain_arm64`: AAPCS64 Arm64 dual SAT+UNSAT + 13-option `PlainOptions13Ok`
   soundness for `"kissat_solve_bytes_cfg"` called with `X5 = cfgIdPlain` (`1#64`).
4. `run_plain_unsat`: Closed concrete-host UNSAT execution on `fullCfgCert.host`.
-/

set_option autoImplicit false
public section

namespace LeanQbe.T.Arm64.KissatPlainMode

open Std Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat
open Kraken (Labels)
open Ref Src.PlainMode Spec Spec.Config Spec.PlainMode Proofs.PlainMode
open Build.Arm64.PlainMode Build.Common.CertParamCommon Build.Common.CertParamDual

/-- All `462` signatures in `Src.PlainMode.kissatCfgModule` are fixed by
`armLegalTarget.legalSig`. -/
theorem legalSigAll : LegalSigAll armLegalTarget kissatCfgModule.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Exact AAPCS64 Arm64 stack bound (`1536` bytes) for `"kissat_solve_bytes_plain"`. -/
theorem plain_stack_bound : fullCfgCert.bound "kissat_solve_bytes_plain" = 1536 :=
  (fullCfgCert.bound_eq_chunk (SegChunks.mem_allChunks
    (List.getElem_mem (l := Build.Arm64.PlainMode.cert.part2.chunks) (n := 1) (by decide))
    (List.mem_of_getElem? (rfl : allCfgSegChunks[289]? = some _))) (by decide)).trans rfl

/-- Exact AAPCS64 Arm64 stack bound (`1680` bytes) for `"kissat_solve_bytes_cfg"`. -/
theorem cfg_stack_bound : fullCfgCert.bound "kissat_solve_bytes_cfg" = 1680 :=
  (fullCfgCert.bound_eq_chunk (SegChunks.mem_allChunks
    (List.getElem_mem (l := Build.Arm64.PlainMode.cert.part2.chunks) (n := 2) (by decide))
    (List.mem_of_getElem? (rfl : allCfgSegChunks[289]? = some _))) (by decide)).trans rfl

private theorem plain_entry_fnSpec (hh : Host) (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt (armTarget.mach.prog hh) k₀)
    (hu : armTarget.LabelsUnique hh) :
    armTarget.FnSpec hh "kissat_solve_bytes_plain"
      (fullCfgEnv "kissat_solve_bytes_plain" [i64, i64, i64, i64, i64] [i64])
      (fullCfgCert.bound "kissat_solve_bytes_plain") 0 :=
  (fullCfgCert.fnSpec_noExit_id_inlinePlan hh fullCfgEnv k₀ hc hu fullCfg_moduleOk
    plainSolveBytesFn_mem rfl rfl (fullCfgEnv_noExit _ plainSolveBytesFn_mem)).2

private theorem cfg_entry_fnSpec (hh : Host) (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt (armTarget.mach.prog hh) k₀)
    (hu : armTarget.LabelsUnique hh) :
    armTarget.FnSpec hh "kissat_solve_bytes_cfg"
      (fullCfgEnv "kissat_solve_bytes_cfg" [i64, i64, i64, i64, i64, i64] [i64])
      (fullCfgCert.bound "kissat_solve_bytes_cfg") 0 :=
  (fullCfgCert.fnSpec_noExit_id_inlinePlan hh fullCfgEnv k₀ hc hu fullCfg_moduleOk
    cfgSolveBytesFn_mem rfl rfl (fullCfgEnv_noExit _ cfgSolveBytesFn_mem)).2

/-- Whole-module AAPCS64 Arm64 `Defined` + `FnSpec` for all `462` functions in `kissatCfgModule`. -/
theorem cfg_module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCfgCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatCfgModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (fullCfgEnv f.name f.as f.rs) (fullCfgCert.bound f.name) 0 :=
  fullCfgCert.fnSpec_noExit_of_legalSigAll_inlinePlan hh fullCfgEnv k₀ hc hu fullCfg_moduleOk
    legalSigAll hf (fullCfgEnv_noExit f hf)

/-- Unconditional AAPCS64 Arm64 dual SAT+UNSAT soundness + framing for `"kissat_solve_bytes_plain"`.
-/
theorem solve_bytes_plain_arm64 [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
        (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ R) s.dmem) :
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
          region (s.regs.SP.toBitVec -
            BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
            (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes_plain"⟩ :=
  eventually_weaken _ _ _ _ (fun _ ⟨h1, h2, h3, h3s, ⟨h4, h5⟩, h6⟩ => ⟨h1, h2, h3, h3s, h4, h5, h6⟩)
    (solve_bytes_dual_of_fnspec arm64KissatAbi kissatPlainDualPkg hh
      (plain_entry_fnSpec hh k₀ hc hu) cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R
      ⟨hx0, hx1, hx2, hx3, hx4⟩ ⟨hra, hsp⟩ hmem)

/-- Answer-only AAPCS64 Arm64 dual SAT+UNSAT soundness for `"kissat_solve_bytes_plain"`. -/
theorem plain_unsat_correct [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
        (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
          (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes_plain"⟩ :=
  eventually_weaken _ _ _ _ (fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩)
    (solve_bytes_plain_arm64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
      hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem)

/-- AAPCS64 Arm64 dual SAT+UNSAT + 13-option `PlainOptions13Ok` soundness for
`"kissat_solve_bytes_cfg"` called with `X5 = cfgIdPlain` (`1#64`). -/
theorem solve_bytes_cfg_plain_arm64 [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hx5 : (s.regs.getXReg .X5).toBitVec = cfgIdPlain)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_cfg"))
        (fullCfgCert.bound "kissat_solve_bytes_cfg") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∃ w, cfgOfId? cfgIdPlain = some w ∧ PlainOptions13Ok w) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
          (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          region (s.regs.SP.toBitVec -
            BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_cfg"))
            (fullCfgCert.bound "kissat_solve_bytes_cfg") ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes_cfg"⟩ := by
  let b := fullCfgCert.bound "kissat_solve_bytes_cfg"
  have hmem_entry : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra b ⋆ R) s.dmem := by
    dsimp only [Target.Entry, armTarget, armFrameTarget, armFramePreds, get]
    simp only [region_zero, sep_emp]
    exact hmem
  have hm0 : ((bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
      (armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra b ⋆ R)) s.dmem := by
    rw [← sep_assoc]; exact hmem_entry
  obtain ⟨m, hm_in, hm_dmem⟩ := KissatCertCommon.sep_exists_eq hm0
  have hm_dmem' : (Eq m ⋆ armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra b ⋆ R)
      s.dmem := by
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
  have hargs : armTarget.ArgsIn (as := [i64, i64, i64, i64, i64, i64])
      (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, work_ptr, BitVec.ofNat 64 wlen, fuel,
        cfgIdPlain, ()) s := by
    dsimp only [Target.ArgsIn]
    exact ⟨_, rfl,
      .cons ⟨by decide, by dsimp only [get_reg]; exact hx0⟩
        (.cons ⟨by decide, by dsimp only [get_reg]; exact hx1⟩
          (.cons ⟨by decide, by dsimp only [get_reg]; exact hx2⟩
            (.cons ⟨by decide, by dsimp only [get_reg]; exact hx3⟩
              (.cons ⟨by decide, by dsimp only [get_reg]; exact hx4⟩
                (.cons ⟨by decide, by dsimp only [get_reg]; exact hx5⟩ .nil)))))⟩
  have ⟨hra', hsp'⟩ := arm64KissatAbi.raReg_spEntry_of_stackPre (s := s) (ra := ra) ⟨hra, hsp⟩
  refine eventually_weaken _ _ _ _ ?_
    (cfg_entry_fnSpec hh k₀ hc hu _ m _ _ hspec s ra R hargs hra' hsp' hm_dmem')
  rintro st (⟨hpc, ⟨rv, ⟨⟩⟩, m', ⟨h13, hdom, h20, h10, hm'⟩, hret, hrest, hst⟩ |
    ⟨_, _, _, _, hX, _⟩)
  · have hrv : (st.data.regs.getXReg .X0).toBitVec = rv := armInit.retsIn_singleton _ _ hret
    rw [← hrv] at hdom h20 h10
    have ⟨hcal, hsp_eq⟩ := arm64KissatAbi.calleeSpOk_of_restored hrest
    have hst1 : (Eq m' ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b ⋆ R) st.data.dmem := by
      dsimp only [Target.Exit, armTarget, armFrame, get] at hst
      simp only [Nat.add_zero] at hst
      exact hst
    rw [sep_assoc] at hst1
    have hst' := sep_mono (fun _ heq => heq ▸ hm') hst1
    rw [← sep_assoc] at hst'
    exact ⟨hpc, h13, hdom, h20, h10, hcal, hsp_eq, hst'⟩
  · exact False.elim hX

/-- Closed concrete-host AAPCS64 Arm64 UNSAT execution on `fullCfgCert.host` (`--plain`). -/
theorem run_plain_unsat :
    Eventually (armTarget.mach.step fullCfgCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCfgCert.bound "kissat_solve_bytes_plain") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr fullCfgCert.host "kissat_solve_bytes_plain")) :=
  run_unsat_entry_of_cert arm64KissatAbi kissatPlainUnsatPkg fullCfgCert
    (plain_entry_fnSpec fullCfgCert.host 0 fullCfgCert.code_infix_host fullCfgCert.labelsUnique)
    arm64KissatAbi.maxStack_ge

end LeanQbe.T.Arm64.KissatPlainMode
