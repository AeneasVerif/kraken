/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Examples.Cec.LinkedPlanBridge
public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
import LeanQbe.T.Amd64.KissatAbi
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.FlatLemmas

/-!
# SysV x64 End-to-End Certificate for SAT-Only CEC v2 (`Amd64.CecCert`)

Derives host-generic `Defined` + `FnSpec`, concrete Kraken x64 `Eventually` accept (`%rax = 20#64 →
MiterEquiv`) and counterexample (`%rax = 10#64 → MiterNonEquiv`) soundness, and closed
concrete-host machine-code non-vacuity runs (`cec_x64_nv_accept_run`, `cec_x64_nv_cex_run`)
directly from the zero-recompilation modular certificate `Cec.Build.Amd64.Linked.cecCert`
(`KLinked.kbCoreCert.append Core.cecCoreLC`, `519` fns, `0` externs, `0` exits, `0` `ModuleOk`
hypotheses), together with kernel-proven `cec_x64_emit_eq` bridging `EmitData.{fns, hints}` to
`cecCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecCert

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Amd64 Kraken
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.LinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

/-- Static signature legality for `Linked.cecMod` (`519` fns) under `x64LegalTarget`. -/
theorem cec_x64_legalSigAll : LegalSigAll x64LegalTarget Linked.cecMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_le : Linked.cecCert.bound "cec_check_bytes" ≤ 4096 :=
  Linked.cec_bound_le

/-- Exact stack bound (`2040` B, `≤ 2048` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_eq : Linked.cecCert.bound "cec_check_bytes" = 2040 :=
  Linked.cec_bound_eq

/-- Tight stack bound (`≤ 2048` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_le_2048 : Linked.cecCert.bound "cec_check_bytes" ≤ 2048 :=
  Linked.cec_bound_le_2048

/-- Whole-module stack bound check (`≤ 4096` B across all `519` functions). -/
theorem cec_x64_bounds_le : Linked.cecCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  Linked.cec_bounds_le

/-- Kernel-proven emission equality tying `EmitData.{fns, hints}` to `Linked.cecCert`. -/
theorem cec_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        EmitData.fns EmitData.hints =
      Except.ok (Linked.cecCert.code, Linked.cecCert.bounds) :=
  Linked.cec_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"cec_check_bytes"` from `Linked.cecCert`. -/
theorem cec_x64_fnSpec
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes" ∧
      x64Target.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (Linked.cecCert.bound "cec_check_bytes") 0 :=
  cec_check_bytes_fnSpec_of_plan_cert x64KissatAbi Linked.cecCert cec_x64_legalSigAll hh k₀ hc hu

/-- Arbitrary-host SysV x64 combined accept + counterexample soundness + framing for
`Linked.cecCert` (`%rax ∈ {20#64, 10#64, 0#64}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cec_x64_sound_of_host
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
          (Linked.cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (st.data.regs.get64 .rax = 20#64 ∨
            st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 0#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (st.data.regs.get64 .rax = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_sound_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Arbitrary-host SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing for
`Linked.cecCert`. -/
theorem cec_x64_accept_sound
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
          (Linked.cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_accept_sound_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll
    hh k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Arbitrary-host SysV x64 counterexample soundness (`%rax = 10#64 → MiterNonEquiv`) + framing for
`Linked.cecCert`. -/
theorem cec_x64_cex_sound
    [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr)
    (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr)
    (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr)
    (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
          (Linked.cecCert.bound "cec_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label "cec_check_bytes"⟩ :=
  cec_check_bytes_cex_sound_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll
    hh k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Closed concrete-host SysV x64 accepting (`%rax = 20#64`) non-vacuity run on
`Linked.cecCert.host` for `nvProbBs` (`0`-gate equivalent miter, empty hints, `640` B workspace). -/
theorem cec_x64_nv_accept_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_accept_run_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll
    cec_x64_bound_le_2048

/-- Closed concrete-host SysV x64 counterexample (`%rax = 10#64`) non-vacuity run on
`Linked.cecCert.host` for `nvBadProbBs` + `nvCexHintsBs` (`0`-gate non-equivalent miter). -/
theorem cec_x64_nv_cex_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 10#64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  cec_check_bytes_nv_cex_run_of_plan_cert x64BenchAbi Linked.cecCert cec_x64_legalSigAll
    cec_x64_bound_le_2048

end LeanQbe.T.Amd64.CecCert
