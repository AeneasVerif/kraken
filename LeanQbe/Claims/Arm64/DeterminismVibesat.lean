/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Determinism
public import LeanQbe.T.Det.ClaimTypes

/-!
# AAPCS64 Arm64 Vibesat Determinism (`Claims/Arm64/DeterminismVibesat.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level `step1 Host.exe`, universal over arbitrary
`[hh : Host]` embedding `vibesatArm64HostCert.code` + acyclic reloc-checked Wasm `XorGauss` guest,
`0` `ModuleOk` hypotheses, `<= std3`).

## Plain-English Claim
`vibesat_solve_bytes_det_arm64` & `vibesat_solve_bytes_zero_work_det_arm64` prove **Theorem B**
for `472`-fn `vibesatArm64HostCert` + any acyclic reloc-checked Wasm `XorGauss` guest on AAPCS64.
Kissat and Bitblast determinism claims live in `Claims/Arm64/Determinism.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.DeterminismVibesat

public section

open Kraken LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Determinism LeanQbe.T.Wasm
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc
open LeanQbe.T.Examples.Vibesat.Link.Arm64

section KeyDefinitions

/-- Scalar-byte equality between two Vibesat work buffers (`FullHdr` + `WasmVmCtx.mem_base`). -/
public theorem vibesatScalarBytesEq_def (w1 w2 : List UInt8) :
    vibesatScalarBytesEq w1 w2 ↔
      w1.length = w2.length ∧
      ∀ off < w1.length, isVibesatScalarOff w1.length off = true → w1[off]? = w2[off]? := Iff.rfl

end KeyDefinitions

/-- Guest-parametric arbitrary-`Host` AAPCS64 Arm64 buffer-address-independent determinism for
472-fn `vibesatArm64HostCert` + acyclic Wasm guest. -/
public theorem vibesat_solve_bytes_det_arm64 {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} {guestTbl : SigTable} {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatArm64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          (s.regs.getXReg .X0).toBitVec = cnfPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 workInit.length →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
              (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8, workOut.length = workInit.length ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                vibesatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "vibesat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.Determinism.vibesat_solve_bytes_det_arm64 hdec haux hsub hwf hnm hmem hty
    hfEntry hdisj hGuestEntrySig hGuestReloc guestCert hacyc hble

/-- Zero-initialized work buffer specialization for AAPCS64 Arm64 Vibesat. -/
public theorem vibesat_solve_bytes_zero_work_det_arm64 {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module} {guestTbl : SigTable}
    {guestHints : Sym → BlockHints}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name)
    (hGuestEntrySig : guestTbl.lookup "vibesat_wasm_xorgauss" = some vibesatWasmExtRelocSig)
    (hGuestReloc : fnsRelocChecked vibesatRelocCfg guestTbl guestHints topoMod.fns = true)
    (guestCert : LinkedCertScc armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound) :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatArm64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          (s.regs.getXReg .X0).toBitVec = cnfPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            region (s.regs.SP.toBitVec -
              BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
              (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8, workOut.length = wlen ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "vibesat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.Determinism.vibesat_solve_bytes_zero_work_det_arm64 hdec haux hsub hwf hnm hmem
    hty hfEntry hdisj hGuestEntrySig hGuestReloc guestCert hacyc hble

end

/-- info: 'LeanQbe.Claims.Arm64.DeterminismVibesat.vibesatScalarBytesEq_def'
depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatScalarBytesEq_def
/-- info: 'LeanQbe.Claims.Arm64.DeterminismVibesat.vibesat_solve_bytes_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_det_arm64
/-- info: 'LeanQbe.Claims.Arm64.DeterminismVibesat.vibesat_solve_bytes_zero_work_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_zero_work_det_arm64

end LeanQbe.Claims.Arm64.DeterminismVibesat
