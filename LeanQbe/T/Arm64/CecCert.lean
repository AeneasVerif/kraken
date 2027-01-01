/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cec.Build.Arm64.Linked
public import LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon
import LeanQbe.T.Arm64.Examples.BenchWindow

/-!
# Closed AAPCS64 `cecCert` Machine-Code Theorem & Non-Vacuity (`Arm64.CecCert`)

Packages `Build.Arm64.Linked.cecCert` (`520`-fn `cecPlanLinkedMod`, `1,968 B <= 2,048 B` stack)
and delegates `FnSpec`, host soundness, and `NV-1` witnesses to `CecCertCommon` + `arm64ArchTarget`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecCert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Examples.BenchWindow
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.KissatLink
open LeanQbe.T.Examples.Cec.Proofs.FullNv
open LeanQbe.T.Examples.Cec.Build.Arm64.EmitData
open LeanQbe.T.Examples.Cec.Build.Arm64.Linked
open LeanQbe.T.Examples.Cec.Build.Common.CecCertCommon

/-- All `520` functions in `cecMod` have Arm64 identity-legalized signatures. -/
theorem cec_arm64_legalSigAll : LegalSigAll armLegalTarget cecMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Kernel-checked stack upper bound (`cecCert.bound "cec_check_bytes" ≤ 4096`). -/
theorem cec_arm64_bound_le : cecCert.bound "cec_check_bytes" ≤ 4096 := cec_bound_le

/-- Kernel-checked AAPCS64 stack bound (`cecCert.bound "cec_check_bytes" ≤ 2048`). -/
theorem cec_arm64_bound_le_2048 : cecCert.bound "cec_check_bytes" ≤ 2048 := cec_bound_le_2048

/-- Exact kernel-checked AAPCS64 frame size (`cecCert.bound "cec_check_bytes" = 1968`). -/
theorem cec_arm64_bound_eq : cecCert.bound "cec_check_bytes" = 1968 := cec_bound_eq

/-- Every compiled function in `cecCert.bounds` satisfies `bound ≤ 4096`. -/
theorem cec_arm64_bounds_le : cecCert.bounds.all (fun p => p.2.ble 4096) = true := cec_bounds_le

/-- `compileModule` emission identity reproducing `(cecCert.code, cecCert.bounds)`. -/
theorem cec_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0 fns hints =
      Except.ok (cecCert.code, cecCert.bounds) :=
  cec_emit_eq

/-- Host-parametric Arm64 `T.Defined` + `T.FnSpec` for `"cec_check_bytes"`. -/
theorem cec_arm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_bytes" ∧
      armTarget.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (cecCert.bound "cec_check_bytes") 0 :=
  cec_fnSpec_of_target arm64ArchTarget cecCert cec_arm64_legalSigAll hh k₀ hc hu

/-- Arbitrary-host AAPCS64 soundness for `"cec_check_bytes"`: returns `20 | 10 | 0`,
`20#64 → MiterEquiv`, `10#64 → MiterNonEquiv`, preserves `X19..X29`, `SP`, and frame. -/
theorem cec_arm64_sound_of_host [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (h3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (h4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (h5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (h30 : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hs : (Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 0#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
            ∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes") ⋆ R) st.data.dmem)
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_bytes")) :=
  cec_sound_of_target arm64ArchTarget cecCert cec_arm64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 ⟨h30, hsp⟩ hs

/-- Accept-focused specialization: `X0 = 20#64 → MiterEquiv`. -/
theorem cec_arm64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (h3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (h4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (h5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (h30 : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hs : (Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ p, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes") ⋆ R) st.data.dmem)
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_bytes")) :=
  cec_accept_sound_of_target arm64ArchTarget cecCert cec_arm64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 ⟨h30, hsp⟩ hs

/-- Counterexample-focused specialization: `X0 = 10#64 → MiterNonEquiv`. -/
theorem cec_arm64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hp : probBs.length = probLen.toNat) (hhint : hintsBs.length = hintsLen.toNat)
    (hwork : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (h0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (h1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (h2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (h3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (h4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (h5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (h30 : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hs : (Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
        (cecCert.bound "cec_check_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st =>
        st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ p, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ workBs' m',
          workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (cecCert.bound "cec_check_bytes"))
              (cecCert.bound "cec_check_bytes") ⋆ R) st.data.dmem)
      (armTarget.mach.mkState s (armTarget.mach.labelAddr hh "cec_check_bytes")) :=
  cec_cex_sound_of_target arm64ArchTarget cecCert cec_arm64_legalSigAll hh k₀ hc hu
    probPtr probLen hintsPtr hintsLen workPtr workCap probBs hintsBs workBs m Rm R s ra
    hp hhint hwork hm h0 h1 h2 h3 h4 h5 ⟨h30, hsp⟩ hs

/-- Unconditional concrete-host `NV-1` accept run (`20#64 → MiterEquiv`). -/
theorem cec_arm64_nv_accept_run :
    have args := (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (armTarget.mach.step cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∃ p, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64, i64, i64, i64])
          (cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (armTarget.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_accept_run_of_target arm64ArchTarget cecCert cec_arm64_legalSigAll
    (by show cecCert.bound "cec_check_bytes" ≤ 2048; exact cec_arm64_bound_le_2048)

/-- Unconditional concrete-host `NV-1` CEX run (`10#64 → MiterNonEquiv`). -/
theorem cec_arm64_nv_cex_run :
    have args := (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (armTarget.mach.step cecCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 10#64 ∧
        ∃ p, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (as := [i64, i64, i64, i64, i64, i64])
          (cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (armTarget.mach.labelAddr cecCert.host "cec_check_bytes")) :=
  cec_nv_cex_run_of_target arm64ArchTarget cecCert cec_arm64_legalSigAll
    (by show cecCert.bound "cec_check_bytes" ≤ 2048; exact cec_arm64_bound_le_2048)

end LeanQbe.T.Arm64.CecCert
