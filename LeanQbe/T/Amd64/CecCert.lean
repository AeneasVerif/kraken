/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Build.Amd64.Linked
public import LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
import LeanQbe.T.Amd64.Examples.BenchWindow

/-!
# Closed x86-64 `cecCert` Machine-Code Theorem & Non-Vacuity (`Amd64.CecCert`)

Packages `Build.Amd64.Linked.cecCert` (`556`-fn `cecPlanLinkedMod`, `2,120 B <= 4,096 B` stack)
and delegates `FnSpec`, host soundness, and `NV-1` witnesses to `CecCertCommon` + `x64ArchTarget4K`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecCert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Amd64.EmitData
open LeanQbe.T.Examples.Cec.Build.Amd64.Linked
open LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

/-- All `556` functions in `cecMod` have x86-64 identity-legalized signatures. -/
theorem cec_x64_legalSigAll : LegalSigAll x64LegalTarget cecMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Kernel-checked stack upper bound (`cecCert.bound "cec_check_bytes" ≤ 4096`). -/
theorem cec_x64_bound_le : cecCert.bound "cec_check_bytes" ≤ 4096 := cec_bound_le

/-- Exact kernel-checked x86-64 frame size (`cecCert.bound "cec_check_bytes" = 2072`). -/
theorem cec_x64_bound_eq : cecCert.bound "cec_check_bytes" = 2072 := cec_bound_eq

/-- Every compiled function in `cecCert.bounds` satisfies `bound ≤ 4096`. -/
theorem cec_x64_bounds_le : cecCert.bounds.all (fun p => p.2.ble 4096) = true := cec_bounds_le

/-- `compileModule` emission identity reproducing `(cecCert.code, cecCert.bounds)`. -/
theorem cec_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0 fns hints =
      Except.ok (cecCert.code, cecCert.bounds) :=
  cec_emit_eq

/-- Host-parametric x86-64 `T.Defined` + `T.FnSpec` for `"cec_check_bytes"`. -/
theorem cec_x64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes" ∧
      x64Target.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (cecCert.bound "cec_check_bytes") 0 :=
  cec_fnSpec_of_target x64ArchTarget4K cecCert cec_x64_legalSigAll hh k₀ hc hu

/-- Arbitrary-host SysV x86-64 soundness for `"cec_check_bytes"`: returns `20 | 10 | 0`,
`20#64 → MiterEquiv`, `10#64 → MiterNonEquiv`, preserves callee-saved regs, `rsp+8`, and frame. -/
theorem cec_x64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : s.regs.get64 .rdi = probPtr) (h1 : s.regs.get64 .rsi = probLen)
    (h2 : s.regs.get64 .rdx = hintsPtr) (h3 : s.regs.get64 .rcx = hintsLen)
    (h4 : s.regs.get64 .r8 = workPtr) (h5 : s.regs.get64 .r9 = workCap)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0)
    (hs : (Eq m ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (st.data.regs.get64 .rax = 20#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 0#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (st.data.regs.get64 .rax = 10#64 →
            ∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (Eq m' ⋆ region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes" + 8) ⋆ R) st.data.dmem)
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_bytes")) :=
  cec_sound_of_target x64ArchTarget4K cecCert cec_x64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 hsp hs

/-- Accept-focused specialization: `%rax = 20#64 → MiterEquiv`. -/
theorem cec_x64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : s.regs.get64 .rdi = probPtr) (h1 : s.regs.get64 .rsi = probLen)
    (h2 : s.regs.get64 .rdx = hintsPtr) (h3 : s.regs.get64 .rcx = hintsLen)
    (h4 : s.regs.get64 .r8 = workPtr) (h5 : s.regs.get64 .r9 = workCap)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0)
    (hs : (Eq m ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (Eq m' ⋆ region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes" + 8) ⋆ R) st.data.dmem)
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_bytes")) :=
  cec_accept_sound_of_target x64ArchTarget4K cecCert cec_x64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 hsp hs

/-- Counterexample-focused specialization: `%rax = 10#64 → MiterNonEquiv`. -/
theorem cec_x64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : s.regs.get64 .rdi = probPtr) (h1 : s.regs.get64 .rsi = probLen)
    (h2 : s.regs.get64 .rdx = hintsPtr) (h3 : s.regs.get64 .rcx = hintsLen)
    (h4 : s.regs.get64 .r8 = workPtr) (h5 : s.regs.get64 .r9 = workCap)
    (hsp : BitVec.toNat (s.regs.get64 .rsp + 8#64) % 16 = 0)
    (hs : (Eq m ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆
      cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (Eq m' ⋆ region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes" + 8) ⋆ R) st.data.dmem)
      (x64Target.mach.mkState s (x64Target.mach.labelAddr hh "cec_check_bytes")) :=
  cec_cex_sound_of_target x64ArchTarget4K cecCert cec_x64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 hsp hs

/-- Unconditional concrete-host `NV-1` accept run (`20#64 → MiterEquiv`). -/
theorem cec_x64_nv_accept_run :
    have args := (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∃ p, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_accept_run_of_target x64ArchTarget4K cecCert cec_x64_legalSigAll cec_x64_bound_le

/-- Unconditional concrete-host `NV-1` CEX run (`10#64 → MiterNonEquiv`). -/
theorem cec_x64_nv_cex_run :
    have args := (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step cecCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 10#64 ∧
        ∃ p, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (as := [i64, i64, i64, i64, i64, i64])
          (cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (x64Target.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_cex_run_of_target x64ArchTarget4K cecCert cec_x64_legalSigAll cec_x64_bound_le

end LeanQbe.T.Amd64.CecCert
