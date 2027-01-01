/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.CecHybGuestCert
public import LeanQbe.T.Examples.Arisca.Build.GuestWmWasm

/-!
# Closed Hybrid CEC v2 + 310-fn Wasm32 Guest Certificate on Arm64 (`CecHybridGuest`)

**Assurance Level:** **Assembly** (Kraken AAPCS64 Arm64 assembly-level, layout-polymorphic over
directives) composing the zero-recompilation `584`-fn host certificate `HybLinked.cecHybCert`
(`31120` B entry stack) with the closed `310`-fn compiled-C++ Wasm guest `guestArm64CertScc`
(`6656 B ≤ 30720 B` stack, `0` `ModuleOk` and `0` `decodeNormalizeAndLowerWasm` hypotheses).

## Plain-English Claim
1. `cecHyb_arm64_guest_bound_eq` (`6656` B) & `cecHyb_arm64_guest_bound_le` (`≤ 30720` B): Exact
   and budget-checked native stack bound for the `310`-fn Wasm guest entry `arisca_wasm_solve_aig`.
2. `cecHyb_arm64_guest_linked_fnSpec`, `cecHyb_arm64_guest_sound_of_host`,
   `cecHyb_arm64_guest_accept_sound`, & `cecHyb_arm64_guest_cex_sound`: For any `[hh : Host]`
   embedding both `guestArm64CertScc.code` and `HybLinked.cecHybCert.code` with `LabelsUnique`,
   `"cec_check_bytes_hybrid"` terminates at `ra` with restored callee-saved `X19..X29` / `SP` and
   hybrid/Wasm SFI framing, proving `X0 = 20#64 → MiterEquiv` and `X0 = 10#64 → MiterNonEquiv`
   with zero parametric guest hypotheses.
3. `cecHyb_arm64_guest_wasmBytes_decode` (`cecHyb_arm64_guest_wasmBytes_size`): Kernel-proved
   (`≤ std3`) `.wasm` provenance showing `guestWmWasmBytes` (`225,273` B) decodes, normalizes,
   and lowers to `guestWm` (C++20→`.wasm` via `build_wasm.py` sits outside Lean).

## Trusted Definitions (TCB)
* `Aig`, `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `parseCecProb`, `bytesMem`,
  `WasmMemInv`, `cecWasmMem`, `cecHybDescMem`, `cecCheckBytesHybridSpec`, `HybLinked.cecHybCert`,
  `guestWm`, `guestArm64CertScc`, `armTarget`, `Host`, `step1`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken scope (`step1`, not `stepB`)**: Machine-byte ELF/JIT lowering belongs in
  `Claims/Arm64/AsmV2.lean` and `Claims/Arm64/ByteSem.lean`. Standard Lean kernel axioms
  (`propext`, `Classical.choice`, `Quot.sound`) enforced via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.CecHybridGuest

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Arm64.CecHybCert LeanQbe.T.Arm64.CecHybGuestCert
open LeanQbe.T.Arm64.AriscaCertWasmFull LeanQbe.T.Arm64.AriscaCertWasmGuest
open LeanQbe.T.Examples.Arisca.Build.GuestWm LeanQbe.T.Examples.Arisca.Build.GuestWmWasm
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge LeanQbe.T.Examples.Cec.Build.Arm64

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl
/-- `armTarget.FnSpec h sym spec n nX`: AAPCS64 execution satisfies `spec` on `n`-byte frame `R`. -/
public theorem armTarget_FnSpec_def (h : Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl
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

/-- Verified `310`-fn Wasm guest entry stack bound (`6656` B) for `guestArm64CertScc`. -/
theorem cecHyb_arm64_guest_bound_eq :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" = 6656 :=
  LeanQbe.T.Arm64.CecHybGuestCert.cecHyb_arm64_guest_bound_eq

/-- Verified `310`-fn Wasm guest entry stack bound (`≤ 30720` B) for `guestArm64CertScc`. -/
theorem cecHyb_arm64_guest_bound_le :
    guestArm64CertScc.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64 :=
  LeanQbe.T.Arm64.CecHybGuestCert.cecHyb_arm64_guest_bound_le

/-- Closed arbitrary-`Host` AAPCS64 Arm64 `Defined` + `FnSpec` composing `HybLinked.cecHybCert`
with `guestArm64CertScc` (`0` guest hypotheses). -/
theorem cecHyb_arm64_guest_linked_fnSpec [hh : Host] (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_bytes_hybrid" ∧
      armTarget.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  LeanQbe.T.Arm64.CecHybGuestCert.cecHyb_arm64_guest_linked_fnSpec k_g k_h hc_g hc_h hu

/-- Closed arbitrary-`Host` AAPCS64 Arm64 combined accept+CEX soundness + framing
(`guestArm64CertScc` + `HybLinked.cecHybCert`). -/
theorem cecHyb_arm64_guest_sound_of_host [hh : Host] (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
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
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
      (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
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
          (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
            (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Arm64.CecHybGuestCert.cecHyb_arm64_guest_sound_of_host k_g k_h hc_g hc_h hu probPtr
    probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R s ra
    hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmemS

/-- Closed arbitrary-`Host` AAPCS64 Arm64 accept soundness (`X0 = 20#64 → MiterEquiv`) + framing. -/
theorem cecHyb_arm64_guest_accept_sound [hh : Host] (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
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
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
      (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
            (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Arm64.CecHybGuestCert.cecHyb_arm64_guest_accept_sound k_g k_h hc_g hc_h hu probPtr
    probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R s ra
    hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmemS

/-- Closed arbitrary-`Host` AAPCS64 Arm64 CEX soundness (`X0 = 10#64 → MiterNonEquiv`) + framing. -/
theorem cecHyb_arm64_guest_cex_sound [hh : Host] (k_g k_h : Nat)
    (hc_g : guestArm64CertScc.code.IsInfixAt Host.prog k_g)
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
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = vmCtx)
    (hx5 : (s.regs.getXReg .X5).toBitVec = hdPtr)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmemS : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
      (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = d.work_cap.toNat ∧
          (cecHybDescMem hdPtr d ⋆ bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem d.work_ptr workBs' ⋆ region d.ar_work_ptr d.ar_work_cap.toNat ⋆
            cecWasmMem vmCtx memBase memCap ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆ region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid"))
            (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes_hybrid"⟩ :=
  LeanQbe.T.Arm64.CecHybGuestCert.cecHyb_arm64_guest_cex_sound k_g k_h hc_g hc_h hu probPtr probLen
    hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R s ra hplen hhlen
    hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmemS

/-- Kernel-checked `.wasm` binary provenance (`≤ std3`): `guestWmWasmBytes` (`225,273` B)
decodes, normalizes, and lowers directly to `guestWm` (`guestArm64CertScc`). -/
theorem cecHyb_arm64_guest_wasmBytes_decode :
    decodeNormalizeAndLowerWasm coreNormCfg guestWmWasmBytes =
      .ok (guestWm, lowerModule guestWm) :=
  guestWm_decodeNormalizeAndLowerWasm

/-- Exact canonical `.wasm` binary size (`225,273` bytes) for `guestWmWasmBytes`. -/
theorem cecHyb_arm64_guest_wasmBytes_size :
    guestWmWasmBytes.size = 225273 :=
  guestWmWasmBytes_size
end

/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.armTarget_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.armTarget_FnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecCheckBytesHybridSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecCheckBytesHybridSpec_def
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_bound_le
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_linked_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_linked_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_sound_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_sound_of_host
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_accept_sound
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_cex_sound
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_wasmBytes_decode'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_wasmBytes_decode
/-- info: 'LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_wasmBytes_size'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.CecHybridGuest.cecHyb_arm64_guest_wasmBytes_size
end LeanQbe.Claims.Arm64.CecHybridGuest
