/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.CecHybGuestCert
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

/-!
# Closed Hybrid CEC v2 + 310-fn Wasm32 Guest Certificate on x86-64 (`CecHybridGuest`)

**Assurance Level:** **Assembly** (Kraken SysV x86-64 assembly-level, layout-polymorphic over
directives) composing the zero-recompilation `584`-fn host certificate `HybLinked.cecHybCert`
(`31120` B entry stack) with the closed `310`-fn compiled-C++ Wasm guest `guestX64CertScc`
(`6272 B ≤ 30720 B` stack, `0` `ModuleOk` and `0` `decodeNormalizeAndLowerWasm` hypotheses).

## Plain-English Claim
1. `cecHyb_x64_guest_bound_eq` (`6272` B) & `cecHyb_x64_guest_bound_le` (`≤ 30720` B): Exact
   and budget-checked native stack bound for the `310`-fn Wasm guest entry `arisca_wasm_solve_aig`.
2. `cecHyb_x64_guest_linked_fnSpec`, `cecHyb_x64_guest_sound_of_host`,
   `cecHyb_x64_guest_accept_sound`, & `cecHyb_x64_guest_cex_sound`: For any `[hh : Host]` embedding
   both `guestX64CertScc.code` and `HybLinked.cecHybCert.code` with `LabelsUnique`,
   `"cec_check_bytes_hybrid"` terminates at `ra` with restored callee-saved registers / `rsp + 8`
   and hybrid/Wasm SFI framing, proving `%rax = 20#64 → MiterEquiv` and `%rax = 10#64 →
   MiterNonEquiv` with zero parametric guest hypotheses.
3. `cecHyb_x64_guest_wasmBytes_decode` (`cecHyb_x64_guest_wasmBytes_size`): Kernel-proved
   (`≤ std3`) `.wasm` provenance showing `guestWmWasmBytes` (`225,273` B) decodes, normalizes,
   and lowers to `guestWm` (C++20→`.wasm` via `build_wasm.py` sits outside Lean).

## Trusted Definitions (TCB)
* `Aig`, `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `parseCecProb`, `bytesMem`,
  `WasmMemInv`, `cecWasmMem`, `cecHybDescMem`, `cecCheckBytesHybridSpec`, `HybLinked.cecHybCert`,
  `guestWm`, `guestX64CertScc`, `x64Target`, `Host`, `step1`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken scope (`step1`, not `stepB`)**: Machine-byte ELF/JIT lowering belongs in
  `Claims/X64/AsmV2.lean` and `Claims/X64/ByteSem.lean`. Standard Lean kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`) enforced via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.CecHybridGuest

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Amd64.CecHybCert LeanQbe.T.Amd64.CecHybGuestCert
open LeanQbe.T.Amd64.AriscaCertWasmFull LeanQbe.T.Amd64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.Build.GuestWm LeanQbe.T.Examples.Arisca.Build.GuestWmWasm
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge LeanQbe.T.Examples.Cec.Build.Amd64

public section

section KeyDefinitions
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.FnSpec h sym spec n nX`: SysV execution satisfies `spec` on `n`-byte frame `R`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
/-- Top-level hybrid `cec_check_bytes_hybrid` contract (`cecCheckBytesHybridSpec`). -/
public theorem cecCheckBytesHybridSpec_def
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecCheckBytesHybridSpec (probPtr, probLen, hintsPtr, hintsLen, vmCtx, hdPtr, ()) m Q X ↔
      ∃ (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
        (memBase memCap : BitVec 64) (R : Mem 64 → Prop),
        probBs.length = probLen.toNat ∧ hintsBs.length = hintsLen.toNat ∧
        workBs.length = d.work_cap.toNat ∧
        (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
          bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
          cecWasmMem vmCtx memBase memCap ⋆ R) m ∧
        ∀ (res : BitVec 64) (workBs' : List UInt8) m',
          workBs'.length = d.work_cap.toNat →
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
          (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
          (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ R) m' → Q (res, ()) m' := Iff.rfl
end KeyDefinitions

/-- Verified `310`-fn Wasm guest entry stack bound (`6272` B) for `guestX64CertScc`. -/
theorem cecHyb_x64_guest_bound_eq :
    guestX64CertScc.bound "arisca_wasm_solve_aig" = 6272 :=
  LeanQbe.T.Amd64.CecHybGuestCert.cecHyb_x64_guest_bound_eq

/-- Verified `310`-fn Wasm guest entry stack bound (`≤ 30720` B) for `guestX64CertScc`. -/
theorem cecHyb_x64_guest_bound_le :
    guestX64CertScc.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64 :=
  LeanQbe.T.Amd64.CecHybGuestCert.cecHyb_x64_guest_bound_le

/-- Closed arbitrary-`Host` SysV x64 `Defined` + `FnSpec` composing `HybLinked.cecHybCert` with
`guestX64CertScc` (`0` guest hypotheses). -/
theorem cecHyb_x64_guest_linked_fnSpec [hh : Host] (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes_hybrid" ∧
      x64Target.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  LeanQbe.T.Amd64.CecHybGuestCert.cecHyb_x64_guest_linked_fnSpec k_g k_h hc_g hc_h hu

/-- Closed arbitrary-`Host` SysV x64 combined accept+CEX soundness + framing (`guestX64CertScc` +
`HybLinked.cecHybCert`). -/
theorem cecHyb_x64_guest_sound_of_host [hh : Host] (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat) (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
          (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (st.data.regs.get64 .rax = 20#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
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
  LeanQbe.T.Amd64.CecHybGuestCert.cecHyb_x64_guest_sound_of_host k_g k_h hc_g hc_h hu probPtr
    probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R s ra
    hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmemS

/-- Closed arbitrary-`Host` SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing. -/
theorem cecHyb_x64_guest_accept_sound [hh : Host] (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat) (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
          (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Amd64.CecHybGuestCert.cecHyb_x64_guest_accept_sound k_g k_h hc_g hc_h hu probPtr probLen
    hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen
    hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmemS

/-- Closed arbitrary-`Host` SysV x64 CEX soundness (`%rax = 10#64 → MiterNonEquiv`) + framing. -/
theorem cecHyb_x64_guest_cex_sound [hh : Host] (k_g k_h : Nat)
    (hc_g : guestX64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen vmCtx hdPtr : BitVec 64)
    (d : CecHybDescState) (probBs hintsBs workBs : List UInt8)
    (memBase memCap : BitVec 64) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64)
    (hplen : probBs.length = probLen.toNat) (hhlen : hintsBs.length = hintsLen.toNat)
    (hwlen : workBs.length = d.work_cap.toNat)
    (hm : (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
      bytesMem d.work_ptr workBs ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
      cecWasmMem vmCtx memBase memCap ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = vmCtx) (hr9 : s.regs.get64 .r9 = hdPtr)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp -
          BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
          (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp -
                BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
              (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Amd64.CecHybGuestCert.cecHyb_x64_guest_cex_sound k_g k_h hc_g hc_h hu probPtr probLen
    hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen
    hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmemS

/-- Kernel-checked `.wasm` binary provenance (`≤ std3`): `guestWmWasmBytes` (`225,273` B)
decodes, normalizes, and lowers directly to `guestWm` (`guestX64CertScc`). -/
theorem cecHyb_x64_guest_wasmBytes_decode :
    decodeNormalizeAndLowerWasm coreNormCfg guestWmWasmBytes =
      .ok (guestWm, lowerModule guestWm) :=
  guestWm_decodeNormalizeAndLowerWasm

/-- Exact canonical `.wasm` binary size (`225,273` bytes) for `guestWmWasmBytes`. -/
theorem cecHyb_x64_guest_wasmBytes_size :
    guestWmWasmBytes.size = 225273 :=
  guestWmWasmBytes_size
end

/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecCheckBytesHybridSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecCheckBytesHybridSpec_def
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_bound_eq
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_bound_le
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_linked_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_linked_fnSpec
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_sound_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_sound_of_host
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_accept_sound
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_cex_sound
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_wasmBytes_decode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_wasmBytes_decode
/-- info: 'LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_wasmBytes_size'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.CecHybridGuest.cecHyb_x64_guest_wasmBytes_size
end LeanQbe.Claims.X64.CecHybridGuest
