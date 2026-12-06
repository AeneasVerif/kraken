/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.Determinism
public import LeanQbe.T.Det.ClaimTypes

/-!
# AAPCS64 Arm64 Buffer-Address-Independent Output Determinism (`Claims/Arm64/Determinism.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level `step1 Host.exe`, universal over arbitrary
`[hh : Host]` embedding compiled code, `0` `ModuleOk` hypotheses, `<= std3`).

## Plain-English Claim
All three compiled SAT/BV/Wasm solvers prove **Theorem B** on AAPCS64 AArch64: there exists a
pure buffer-address-independent function `F` predicting return code, SAT model (when `X0 = 10#64`),
and scalar work-buffer output across ALL valid buffer placements `(cnfPtr, workPtr)` and ALL hosts:
1. `kissat_solve_bytes_det_arm64` & `kissat_solve_bytes_zero_work_det_arm64` (`454`-fn `fullCert`).
2. `bv_solve_bytes_det_arm64` & `bv_solve_bytes_zero_work_det_arm64` (`518`-fn `KLinked.kbCert`).
3. `vibesat_solve_bytes_det_arm64` & `vibesat_solve_bytes_zero_work_det_arm64` (`472`-fn
   `vibesatArm64HostCert` + any acyclic reloc-checked Wasm `XorGauss` guest).

## Trusted Definitions (TCB)
* `DetBuffersOk`, `readU64LE`, `extractSolverModel`, `kissatScalarBytesEq`, `vibesatScalarBytesEq`.
* `arm64KissatAbi`, `armTarget`, `step1`, `Eventually`.
* Certificates `fullCert`, `KLinked.kbCert`, `vibesatArm64HostCert`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Determinism

public section

open Kraken LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.Determinism LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full LeanQbe.T.Examples.Kissat.DetReloc
open LeanQbe.T.Examples.Bitblast.Src
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc
open LeanQbe.T.Examples.Vibesat.Link.Arm64

section KeyDefinitions

/-- Placement admissibility for two disjoint buffers `(inPtr, workPtr)`. -/
public theorem DetBuffersOk_def (inPtr workPtr : BitVec 64) (inLen workLen : Nat) :
    DetBuffersOk inPtr workPtr inLen workLen ↔
      inPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧ workPtr.toNat % 64 = 0 ∧
      inPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      workPtr.toNat + inLen + workLen + 2 ^ 40 < 2 ^ 64 ∧
      inLen + workLen < 2 ^ 56 := DetBuffersOk.iff _ _ _ _

/-- SAT model bytes `[valsOff, valsOff + 2 * mv)` extracted from a solver work buffer. -/
public theorem extractSolverModel_def (workPtr : BitVec 64) (workOut : List UInt8) :
    extractSolverModel workPtr workOut =
      let mv := (readU64LE workOut 2304).toNat
      let valsPtr := readU64LE workOut 2368
      let valsOff := (valsPtr - workPtr).toNat
      workOut.extract valsOff (valsOff + 2 * mv) := rfl

/-- Scalar-byte equality between two Kissat work buffers (`[2304, 3456)` pointers masked). -/
public theorem kissatScalarBytesEq_def (w1 w2 : List UInt8) :
    kissatScalarBytesEq w1 w2 ↔
      w1.length = w2.length ∧
      ∀ off < w1.length, isKissatScalarOff off = true → w1[off]? = w2[off]? :=
  Iff.rfl

/-- Scalar-byte equality between two Vibesat work buffers (`FullHdr` + `WasmVmCtx.mem_base`). -/
public theorem vibesatScalarBytesEq_def (w1 w2 : List UInt8) :
    vibesatScalarBytesEq w1 w2 ↔
      w1.length = w2.length ∧
      ∀ off < w1.length, isVibesatScalarOff w1.length off = true → w1[off]? = w2[off]? := Iff.rfl

/-- AAPCS64 Arm64 ABI parameter and frame predicates (`arm64KissatAbi`). -/
public theorem arm64KissatAbi_det_def (s s' : MachineData) (a0 a1 a2 a3 a4 : BitVec 64)
    (ra : Int64) (b : Nat) :
    (arm64KissatAbi.args5Ok s a0 a1 a2 a3 a4 ↔
      (s.regs.getXReg .X0).toBitVec = a0 ∧ (s.regs.getXReg .X1).toBitVec = a1 ∧
      (s.regs.getXReg .X2).toBitVec = a2 ∧ (s.regs.getXReg .X3).toBitVec = a3 ∧
      (s.regs.getXReg .X4).toBitVec = a4) ∧
    (arm64KissatAbi.stackPre s ra ↔ s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0) ∧
    (arm64KissatAbi.entryFrame s ra b = region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b) ∧
    (arm64KissatAbi.exitFrame s b = region (s.regs.SP.toBitVec - BitVec.ofNat 64 b) b) ∧
    (arm64KissatAbi.calleeSpOk s s' ↔
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        s'.regs.getXReg r = s.regs.getXReg r) ∧ s'.regs.SP = s.regs.SP) ∧
    (arm64KissatAbi.retGpr s = (s.regs.getXReg .X0).toBitVec) :=
  ⟨Iff.rfl, Iff.rfl, rfl, rfl, Iff.rfl, rfl⟩

end KeyDefinitions

/-! ### 1. Kissat (`kissat_solve_bytes`, `454` fns, `fullCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` AAPCS64 Arm64 buffer-address-independent determinism for 454-fn Kissat. -/
public theorem kissat_solve_bytes_det_arm64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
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
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8, workOut.length = workInit.length ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                kissatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.Determinism.kissat_solve_bytes_det_arm64

/-- Zero-initialized work buffer specialization for AAPCS64 Arm64 Kissat `fullCert`. -/
public theorem kissat_solve_bytes_zero_work_det_arm64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        fullCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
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
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
              (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem →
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
                    BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
                    (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.Determinism.kissat_solve_bytes_zero_work_det_arm64

/-! ### 2. Bitblast (`bv_solve_bytes`, `518` fns, `KLinked.kbCert`, arbitrary `Host`) -/

/-- Arbitrary-`Host` AAPCS64 Arm64 buffer-address-independent determinism for 518-fn Bitblast +
Kissat `KLinked.kbCert`. -/
public theorem bv_solve_bytes_det_arm64 :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length workInit.length →
          (s.regs.getXReg .X0).toBitVec = progPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 progBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 workInit.length →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr workInit ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = (F progBytes workInit fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8, workOut.length = workInit.length ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  readU64LE workOut 0 = (F progBytes workInit fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes workInit fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "bv_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.Determinism.bv_solve_bytes_det_arm64

/-- Zero-initialized work buffer specialization for AAPCS64 Arm64 Bitblast `KLinked.kbCert`. -/
public theorem bv_solve_bytes_zero_work_det_arm64 :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × BitVec 64 × List UInt8,
      ∀ [Host] (k₀ : Nat),
        KLinked.kbCert.code.IsInfixAt Host.prog k₀ → Host.LabelsUnique →
        ∀ (progPtr workPtr fuel : BitVec 64) (progBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk progPtr workPtr progBytes.length wlen →
          (s.regs.getXReg .X0).toBitVec = progPtr →
          (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 progBytes.length →
          (s.regs.getXReg .X2).toBitVec = workPtr →
          (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen →
          (s.regs.getXReg .X4).toBitVec = fuel →
          s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0 →
          (bytes progPtr progBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
              (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec = (F progBytes wlen fuel).1 ∧
              (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
                st.data.regs.getXReg r = s.regs.getXReg r) ∧
              st.data.regs.SP = s.regs.SP ∧
              ∃ workOut : List UInt8, workOut.length = wlen ∧
                ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
                  readU64LE workOut 0 = (F progBytes wlen fuel).2.1 ∧
                  (readU64LE workOut 0 ≠ bvTrivialSatMagic →
                    extractSolverModel workPtr workOut = (F progBytes wlen fuel).2.2)) ∧
                (bytes progPtr progBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.SP.toBitVec -
                    BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
                    (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) st.data.dmem)
            ⟨s, Labels.label "bv_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.Determinism.bv_solve_bytes_zero_work_det_arm64

/-! ### 3. Vibesat (`vibesat_solve_bytes`, `472` host fns + acyclic Wasm guest, arbitrary `Host`) -/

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
      maxBG []) (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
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
      maxBG []) (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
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

/-- info: 'LeanQbe.Claims.Arm64.Determinism.DetBuffersOk_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms DetBuffersOk_def
/--
info: 'LeanQbe.Claims.Arm64.Determinism.extractSolverModel_def'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms extractSolverModel_def
/--
info: 'LeanQbe.Claims.Arm64.Determinism.kissatScalarBytesEq_def'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms kissatScalarBytesEq_def
/--
info: 'LeanQbe.Claims.Arm64.Determinism.vibesatScalarBytesEq_def'
depends on axioms: [propext, Classical.choice]
-/
#guard_msgs (whitespace := lax) in #print axioms vibesatScalarBytesEq_def
/--
info: 'LeanQbe.Claims.Arm64.Determinism.arm64KissatAbi_det_def'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms arm64KissatAbi_det_def
/--
info: 'LeanQbe.Claims.Arm64.Determinism.kissat_solve_bytes_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kissat_solve_bytes_det_arm64
/--
info: 'LeanQbe.Claims.Arm64.Determinism.kissat_solve_bytes_zero_work_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms kissat_solve_bytes_zero_work_det_arm64
/--
info: 'LeanQbe.Claims.Arm64.Determinism.bv_solve_bytes_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bv_solve_bytes_det_arm64
/--
info: 'LeanQbe.Claims.Arm64.Determinism.bv_solve_bytes_zero_work_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms bv_solve_bytes_zero_work_det_arm64
/--
info: 'LeanQbe.Claims.Arm64.Determinism.vibesat_solve_bytes_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_det_arm64
/--
info: 'LeanQbe.Claims.Arm64.Determinism.vibesat_solve_bytes_zero_work_det_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_zero_work_det_arm64

end LeanQbe.Claims.Arm64.Determinism
