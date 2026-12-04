/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Examples.Cec.LinkedPlanBridge
public import LeanQbe.T.Examples.Cec.Build.Arm64.Linked
import LeanQbe.T.Arm64.KissatAbi
import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.FlatLemmas

/-!
# AAPCS64 Arm64 End-to-End Certificate for SAT-Only CEC v2 (`Arm64.CecCert`)

Derives host-generic `Defined` + `FnSpec`, concrete Kraken AArch64 `Eventually` accept
(`X0 = 20#64 → MiterEquiv`) and counterexample (`X0 = 10#64 → MiterNonEquiv`) soundness, and closed
concrete-host machine-code non-vacuity runs (`cec_arm64_nv_accept_run`, `cec_arm64_nv_cex_run`)
directly from the zero-recompilation modular certificate `Cec.Build.Arm64.Linked.cecCert`
(`KLinked.kbCoreCert.append Core.cecCoreLC`, `523` fns, `0` externs, `0` exits, `0` `ModuleOk`
hypotheses), together with kernel-proven `cec_arm64_emit_eq` bridging `EmitData.{fns, hints}` to
`cecCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecCert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Arm64 Kraken
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

/-- Static signature legality for `Linked.cecMod` (`523` fns) under `armLegalTarget`. -/
theorem cec_arm64_legalSigAll : LegalSigAll armLegalTarget Linked.cecMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_arm64_bound_le : Linked.cecCert.bound "cec_check_bytes" ≤ 4096 :=
  Linked.cec_bound_le

/-- Exact stack bound (`1824` B, `≤ 2048` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_arm64_bound_eq : Linked.cecCert.bound "cec_check_bytes" = 1824 :=
  Linked.cec_bound_eq

/-- Tight stack bound (`≤ 2048` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_arm64_bound_le_2048 : Linked.cecCert.bound "cec_check_bytes" ≤ 2048 :=
  Linked.cec_bound_le_2048

/-- Whole-module stack bound check (`≤ 4096` B across all `523` functions). -/
theorem cec_arm64_bounds_le : Linked.cecCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  Linked.cec_bounds_le

/-- Kernel-proven emission equality tying `EmitData.{fns, hints}` to `Linked.cecCert`. -/
theorem cec_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        EmitData.fns EmitData.hints =
      Except.ok (Linked.cecCert.code, Linked.cecCert.bounds) :=
  Linked.cec_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` from `Linked.cecCert`. -/
theorem cec_arm64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_bytes" ∧
      armTarget.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (Linked.cecCert.bound "cec_check_bytes") 0 :=
  cec_check_bytes_fnSpec_of_plan_cert arm64KissatAbi Linked.cecCert cec_arm64_legalSigAll
    hh k₀ hc hu

/-- Arbitrary-host AAPCS64 Arm64 combined accept + counterexample soundness + framing for
`Linked.cecCert` (`X0 ∈ {20#64, 10#64, 0#64}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cec_arm64_sound_of_host
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 0#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_sound_of_plan_cert arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Arbitrary-host AAPCS64 Arm64 accept soundness (`X0 = 20#64 → MiterEquiv`) + framing for
`Linked.cecCert`. -/
theorem cec_arm64_accept_sound
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_accept_sound_of_plan_cert arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll
    hh k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Arbitrary-host AAPCS64 Arm64 counterexample soundness (`X0 = 10#64 → MiterNonEquiv`) + framing
for `Linked.cecCert`. -/
theorem cec_arm64_cex_sound
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_cex_sound_of_plan_cert arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll
    hh k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Closed concrete-host AAPCS64 Arm64 accepting (`X0 = 20#64`) non-vacuity run on
`Linked.cecCert.host` for `nvProbBs` (`0`-gate equivalent miter, empty hints, `640` B workspace). -/
theorem cec_arm64_nv_accept_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_accept_run_of_plan_cert arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll
    cec_arm64_bound_le_2048

/-- Closed concrete-host AAPCS64 Arm64 counterexample (`X0 = 10#64`) non-vacuity run on
`Linked.cecCert.host` for `nvBadProbBs` + `nvCexHintsBs` (`0`-gate non-equivalent miter). -/
theorem cec_arm64_nv_cex_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 10#64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_cex_run_of_plan_cert arm64BenchAbi Linked.cecCert cec_arm64_legalSigAll
    cec_arm64_bound_le_2048

end LeanQbe.T.Arm64.CecCert
