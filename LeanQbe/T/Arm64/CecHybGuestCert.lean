/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecHybCert
public import LeanQbe.T.Arm64.AriscaCertWasmGuest
import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.FlatLemmas

/-!
# Closed AAPCS64 Arm64 Certificate for Hybrid CEC v2 + 310-fn Wasm32 Guest (`Arm64.CecHybGuestCert`)

Discharges the parametric guest hypotheses of `LeanQbe.T.Arm64.CecHybCert` using the closed
`310`-fn Wasm32 guest certificate `guestArm64CertScc` (`6656 B ≤ 30720 B`) via
`HybLinkedPlanBridge.cec_check_bytes_hybrid_*_of_validate_renorm`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecHybGuestCert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Arm64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

/-- Verified `310`-fn Wasm guest entry stack bound (`6656` B) for `guestArm64CertScc`. -/
theorem cecHyb_arm64_guest_bound_eq :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" = 6656 :=
  guestArm64_entry_bound_val

/-- Verified `310`-fn Wasm guest entry stack bound (`≤ 30720` B) for `guestArm64CertScc`. -/
theorem cecHyb_arm64_guest_bound_le :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64 :=
  guestArm64_entry_bound_le

section ClosedGuest
variable [hh : Host]

/-- Closed arbitrary-`Host` AAPCS64 Arm64 `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"`
composing `HybLinked.cecHybCert` (`620` host fns) with the closed `310`-fn Wasm guest
`guestArm64CertScc` (`0` `ModuleOk` and `0` `decodeNormalizeAndLowerWasm` hypotheses). -/
theorem cecHyb_arm64_guest_linked_fnSpec (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_bytes_hybrid" ∧
      armTarget.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  cec_check_bytes_hybrid_fnSpec_of_validate_renorm guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok
    guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome guestWmEntryWf_type
    guestTopoFlatMod_entry_mem guestArm64CertScc guestArm64_acyc guestArm64_entry_bound_le
    (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Closed arbitrary-`Host` AAPCS64 Arm64 combined accept + counterexample `Eventually`
soundness + framing for `HybLinked.cecHybCert` + `guestArm64CertScc`
(`X0 ∈ {20#64, 10#64, 0#64}`, `20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cecHyb_arm64_guest_sound_of_host (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
            (st.data.regs.getXReg .X0).toBitVec = 0#64) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  cec_check_bytes_hybrid_sound_of_validate_renorm arm64BenchAbi guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestArm64CertScc guestArm64_acyc
    guestArm64_entry_bound_le (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Closed arbitrary-`Host` AAPCS64 Arm64 accept soundness (`X0 = 20#64 → MiterEquiv`) + framing
for `HybLinked.cecHybCert` + `guestArm64CertScc`. -/
theorem cecHyb_arm64_guest_accept_sound (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  cec_check_bytes_hybrid_accept_sound_of_validate_renorm arm64BenchAbi guestWm_valid
    guestWm_auxBytes guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name
    guestWm_mem_isSome guestWmEntryWf_type guestTopoFlatMod_entry_mem guestArm64CertScc
    guestArm64_acyc guestArm64_entry_bound_le (by decide) HybLinked.cecHybCert hh k_g k_h hc_g
    hc_h hu rfl rfl probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase
    memCap m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Closed arbitrary-`Host` AAPCS64 Arm64 counterexample soundness (`X0 = 10#64 → MiterNonEquiv`) +
framing for `HybLinked.cecHybCert` + `guestArm64CertScc`. -/
theorem cecHyb_arm64_guest_cex_sound (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  cec_check_bytes_hybrid_cex_sound_of_validate_renorm arm64BenchAbi guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestArm64CertScc guestArm64_acyc
    guestArm64_entry_bound_le (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

end ClosedGuest

end LeanQbe.T.Arm64.CecHybGuestCert
