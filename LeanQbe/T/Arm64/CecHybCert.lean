/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Isa
public import LeanQbe.T.Arm64.TargLemmas
public import LeanQbe.T.Arm64.AriscaCertWasmFull
public import LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
public import LeanQbe.T.Examples.Cec.Build.Arm64.HybLinked
import LeanQbe.T.Arm64.BenchAbi
import LeanQbe.T.FlatLemmas

/-!
# AAPCS64 Arm64 End-to-End Certificate for Hybrid CEC v2 (`Arm64.CecHybCert`)

Composes the zero-recompilation hybrid host certificate `Cec.Build.Arm64.HybLinked.cecHybCert`
(`ALinked.baCert` + deduplicated `Kissat.Build.Arm64.Full.fullCert` + `Core.cecCoreLC` +
`Art.cecArtLC`, sole extern `wasmGuestExtern` at `wasmGuestStackBoundArm64 = 30720` B, `0`
`ModuleOk` hypotheses, no LRAT) with any `decodeNormalizeAndLowerWasm`-validated `.wasm` guest
`LinkedCertScc` (`HostGuestLink.linked_certScc_host_fnSpec` via `HybLinkedPlanBridge`), plus
kernel-proven `cecHyb_arm64_emit_eq` tying `HybEmitData.{fns, hints}` to `cecHybCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64.CecHybCert

open Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Arm64
open Kraken (Labels)
open LeanQbe.T.Arm64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Arm64

/-- Static signature legality for `HybLinked.cecHybMod` under `armLegalTarget`. -/
theorem cecHyb_arm64_legalSigAll : LegalSigAll armLegalTarget HybLinked.cecHybMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 34816` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`.
-/
theorem cecHyb_arm64_bound_le : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" ≤ 34816 :=
  HybLinked.cecHyb_bound_le

/-- Exact stack bound (`31120` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`. -/
theorem cecHyb_arm64_bound_eq : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" = 31120 :=
  HybLinked.cecHyb_bound_eq

/-- Whole-module stack bound check (`≤ 34816` B across all hybrid host functions). -/
theorem cecHyb_arm64_bounds_le :
    HybLinked.cecHybCert.bounds.all (fun p => Nat.ble p.2 34816) = true :=
  HybLinked.cecHyb_bounds_le

/-- Kernel-proven emission equality tying `HybEmitData.{fns, hints}` to `HybLinked.cecHybCert`.
-/
theorem cecHyb_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes ALinked.baExt [] 0
        HybEmitData.fns HybEmitData.hints =
      Except.ok (HybLinked.cecHybCert.code, HybLinked.cecHybCert.bounds) :=
  HybLinked.cecHyb_emit_eq

section Generic
variable [hh : Host]

/-- Closed AAPCS64 Arm64 `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"` on any host
`[hh : Host]` containing both a validated `.wasm` guest `LinkedCertScc` (`≤ 30720` B) and
`HybLinked.cecHybCert`. -/
theorem cecHyb_arm64_fnSpec {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    armTarget.Defined hh "cec_check_bytes_hybrid" ∧
      armTarget.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  cec_check_bytes_hybrid_fnSpec_of_plan_cert hdec haux hsub hwf hname hmem hft hmemTopo guestCert
    hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Arbitrary-host AAPCS64 Arm64 combined accept + counterexample soundness + framing for
`HybLinked.cecHybCert` + validated Wasm32 guest (`X0 ∈ {20#64, 10#64, 0#64}`,
`20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cecHyb_arm64_sound_of_host {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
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
  cec_check_bytes_hybrid_sound_of_plan_cert arm64BenchAbi hdec haux hsub hwf hname hmemW hft
    hmemTopo guestCert hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu
    rfl rfl probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Arbitrary-host AAPCS64 Arm64 accept soundness (`X0 = 20#64 → MiterEquiv`) + framing for
`HybLinked.cecHybCert` + validated Wasm32 guest. -/
theorem cecHyb_arm64_accept_sound {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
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
  cec_check_bytes_hybrid_accept_sound_of_plan_cert arm64BenchAbi hdec haux hsub hwf hname hmemW hft
    hmemTopo guestCert hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu
    rfl rfl probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

/-- Arbitrary-host AAPCS64 Arm64 counterexample soundness (`X0 = 10#64 → MiterNonEquiv`) +
framing for `HybLinked.cecHybCert` + validated Wasm32 guest. -/
theorem cecHyb_arm64_cex_sound {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundArm64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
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
  cec_check_bytes_hybrid_cex_sound_of_plan_cert arm64BenchAbi hdec haux hsub hwf hname hmemW hft
    hmemTopo guestCert hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu
    rfl rfl probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 ⟨hra, hsp⟩ hmem

end Generic

end LeanQbe.T.Arm64.CecHybCert
