/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecHybCert
public import LeanQbe.T.Amd64.AriscaCertWasmGuest
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.FlatLemmas

/-!
# Closed SysV x86-64 Certificate for Hybrid CEC v2 + 310-fn Wasm32 Guest (`Amd64.CecHybGuestCert`)

Discharges the parametric guest hypotheses of `LeanQbe.T.Amd64.CecHybCert` using the closed
`310`-fn Wasm32 guest certificate `guestX64CertScc` (`6272 B ≤ 30720 B`) via
`HybLinkedPlanBridge.cec_check_bytes_hybrid_*_of_validate_renorm`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecHybGuestCert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Amd64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.Build.GuestWm
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

/-- Verified `310`-fn Wasm guest entry stack bound (`6272` B) for `guestX64CertScc`. -/
theorem cecHyb_x64_guest_bound_eq :
    guestX64CertScc.bound "arisca_wasm_solve_aig" = 6272 :=
  guestX64_entry_bound_val

/-- Verified `310`-fn Wasm guest entry stack bound (`≤ 30720` B) for `guestX64CertScc`. -/
theorem cecHyb_x64_guest_bound_le :
    guestX64CertScc.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64 :=
  guestX64_entry_bound_le

section ClosedGuest
variable [hh : Host]

/-- Closed arbitrary-`Host` SysV x64 `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"` composing
`HybLinked.cecHybCert` (`620` host fns) with the closed `310`-fn Wasm guest `guestX64CertScc`
(`0` `ModuleOk` and `0` `decodeNormalizeAndLowerWasm` hypotheses). -/
theorem cecHyb_x64_guest_linked_fnSpec (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes_hybrid" ∧
      x64Target.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  cec_check_bytes_hybrid_fnSpec_of_validate_renorm guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok
    guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome guestWmEntryWf_type
    guestTopoFlatMod_entry_mem guestX64CertScc guestX64_acyc guestX64_entry_bound_le
    (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Closed arbitrary-`Host` SysV x64 combined accept + counterexample `Eventually` soundness +
framing for `HybLinked.cecHybCert` + `guestX64CertScc` (`%rax ∈ {20#64, 10#64, 0#64}`,
`20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cecHyb_x64_guest_sound_of_host (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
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
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
          (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (st.data.regs.get64 .rax = 20#64 ∨
            st.data.regs.get64 .rax = 10#64 ∨
            st.data.regs.get64 .rax = 0#64) ∧
          (st.data.regs.get64 .rax = 20#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
          (st.data.regs.get64 .rax = 10#64 →
            ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  cec_check_bytes_hybrid_sound_of_validate_renorm x64BenchAbi guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestX64CertScc guestX64_acyc
    guestX64_entry_bound_le (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R
    s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Closed arbitrary-`Host` SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing
for `HybLinked.cecHybCert` + `guestX64CertScc`. -/
theorem cecHyb_x64_guest_accept_sound (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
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
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
          (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  cec_check_bytes_hybrid_accept_sound_of_validate_renorm x64BenchAbi guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestX64CertScc guestX64_acyc
    guestX64_entry_bound_le (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R
    s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Closed arbitrary-`Host` SysV x64 counterexample soundness (`%rax = 10#64 → MiterNonEquiv`) +
framing for `HybLinked.cecHybCert` + `guestX64CertScc`. -/
theorem cecHyb_x64_guest_cex_sound (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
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
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
          (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64),
          workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  cec_check_bytes_hybrid_cex_sound_of_validate_renorm x64BenchAbi guestWm_valid guestWm_auxBytes
    guestTopoFlatMod_renorm_ok guestWmEntryWf_mem guestWmEntryWf_name guestWm_mem_isSome
    guestWmEntryWf_type guestTopoFlatMod_entry_mem guestX64CertScc guestX64_acyc
    guestX64_entry_bound_le (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R
    s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

end ClosedGuest

end LeanQbe.T.Amd64.CecHybGuestCert
