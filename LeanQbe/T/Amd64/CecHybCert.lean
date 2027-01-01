/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Isa
public import LeanQbe.T.Amd64.TargLemmas
public import LeanQbe.T.Amd64.AriscaCertWasmFull
public import LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
public import LeanQbe.T.Examples.Cec.Build.Amd64.HybLinked
import LeanQbe.T.Amd64.BenchAbi
import LeanQbe.T.FlatLemmas

/-!
# SysV x64 End-to-End Certificate for Hybrid CEC v2 (`Amd64.CecHybCert`)

Composes the zero-recompilation hybrid host certificate `Cec.Build.Amd64.HybLinked.cecHybCert`
(`ALinked.baCert` + deduplicated `Kissat.Build.Amd64.Full.fullCert` + `Core.cecCoreLC` +
`Art.cecArtLC`, sole extern `wasmGuestExtern` at `wasmGuestStackBoundX64 = 30720` B, `0`
`ModuleOk` hypotheses, no LRAT) with any `decodeNormalizeAndLowerWasm`-validated `.wasm` guest
`LinkedCertScc` (`HostGuestLink.linked_certScc_host_fnSpec` via `HybLinkedPlanBridge`), plus
kernel-proven `cecHyb_x64_emit_eq` tying `HybEmitData.{fns, hints}` to `cecHybCert`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.CecHybCert

open Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Wasm LeanQbe.T.Amd64
open Kraken (Labels)
open LeanQbe.T.Amd64.AriscaCertWasmFull
open LeanQbe.T.Examples.Bitblast.Build.Amd64
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Spec
open LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Spec.ArtBridge
open LeanQbe.T.Examples.Cec.HybLinkedPlanBridge
open LeanQbe.T.Examples.Cec.Build.Amd64

/-- Static signature legality for `HybLinked.cecHybMod` under `x64LegalTarget`. -/
theorem cecHyb_x64_legalSigAll : LegalSigAll x64LegalTarget HybLinked.cecHybMod.fns :=
  legalSigAll_of_check (by t_kernel_rfl)

/-- Stack bound guarantee (`≤ 34816` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`.
-/
theorem cecHyb_x64_bound_le : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" ≤ 34816 :=
  HybLinked.cecHyb_bound_le

/-- Exact stack bound (`31120` B) for `"cec_check_bytes_hybrid"` in `HybLinked.cecHybCert`. -/
theorem cecHyb_x64_bound_eq : HybLinked.cecHybCert.bound "cec_check_bytes_hybrid" = 31120 :=
  HybLinked.cecHyb_bound_eq

/-- Whole-module stack bound check (`≤ 34816` B across all hybrid host functions). -/
theorem cecHyb_x64_bounds_le :
    HybLinked.cecHybCert.bounds.all (fun p => Nat.ble p.2 34816) = true :=
  HybLinked.cecHyb_bounds_le

/-- Kernel-proven emission equality tying `HybEmitData.{fns, hints}` to `HybLinked.cecHybCert`.
-/
theorem cecHyb_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes ALinked.baExt [] 0
        HybEmitData.fns HybEmitData.hints =
      Except.ok (HybLinked.cecHybCert.code, HybLinked.cecHybCert.bounds) :=
  HybLinked.cecHyb_emit_eq

section Generic
variable [hh : Host]

/-- Closed SysV x64 `Defined` + `FnSpec` for `"cec_check_bytes_hybrid"` on any host `[hh : Host]`
containing both a validated `.wasm` guest `LinkedCertScc` (`≤ 30720` B) and
`HybLinked.cecHybCert`. -/
theorem cecHyb_x64_fnSpec {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmem : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
    (k_g k_h : Nat)
    (hc_g : guestCert.code.IsInfixAt Host.prog k_g)
    (hc_h : HybLinked.cecHybCert.code.IsInfixAt Host.prog k_h)
    (hu : Host.LabelsUnique) :
    x64Target.Defined hh "cec_check_bytes_hybrid" ∧
      x64Target.FnSpec hh "cec_check_bytes_hybrid" cecCheckBytesHybridSpec
        (HybLinked.cecHybCert.bound "cec_check_bytes_hybrid") 0 :=
  cec_check_bytes_hybrid_fnSpec_of_plan_cert hdec haux hsub hwf hname hmem hft hmemTopo guestCert
    hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu rfl rfl rfl

/-- Arbitrary-host SysV x64 combined accept + counterexample soundness + framing for
`HybLinked.cecHybCert` + validated Wasm32 guest (`%rax ∈ {20#64, 10#64, 0#64}`,
`20 → MiterEquiv`, `10 → MiterNonEquiv`). -/
theorem cecHyb_x64_sound_of_host {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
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
  cec_check_bytes_hybrid_sound_of_plan_cert x64BenchAbi hdec haux hsub hwf hname hmemW hft
    hmemTopo guestCert hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu
    rfl rfl
    probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap m Rm R
    s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Arbitrary-host SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing for
`HybLinked.cecHybCert` + validated Wasm32 guest. -/
theorem cecHyb_x64_accept_sound {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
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
  cec_check_bytes_hybrid_accept_sound_of_plan_cert x64BenchAbi hdec haux hsub hwf hname hmemW hft
    hmemTopo guestCert hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu
    rfl rfl probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Arbitrary-host SysV x64 counterexample soundness (`%rax = 10#64 → MiterNonEquiv`) + framing
for `HybLinked.cecHybCert` + validated Wasm32 guest. -/
theorem cecHyb_x64_cex_sound {maxBG : Nat}
    {cfg : WNormConfig} {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = .ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs)
    (hname : wf.name = "arisca_wasm_solve_aig") (hmemW : wm.memory.isSome = true)
    (hft : ((wm.types[wf.typeIdx]?).getD {}) = ⟨[.i32, .i32, .i32], [.i32]⟩)
    (hmemTopo : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean
      topoMod [] [] 0 maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hbound : guestCert.bound "arisca_wasm_solve_aig" ≤ wasmGuestStackBoundX64)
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
  cec_check_bytes_hybrid_cex_sound_of_plan_cert x64BenchAbi hdec haux hsub hwf hname hmemW hft
    hmemTopo guestCert hacyc hbound (by decide) HybLinked.cecHybCert hh k_g k_h hc_g hc_h hu
    rfl rfl probPtr probLen hintsPtr hintsLen vmCtx hdPtr d probBs hintsBs workBs memBase memCap
    m Rm R s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

end Generic

end LeanQbe.T.Amd64.CecHybCert
