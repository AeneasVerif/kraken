/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Det.ClaimTypes
public import LeanQbe.T.Examples.Vibesat.DetReloc.SolverSpec
public import LeanQbe.T.Examples.Vibesat.Link.Amd64
public import LeanQbe.T.Examples.Vibesat.DetReloc.Target
import LeanQbe.T.Amd64.Determinism

/-!
# SysV x86-64 Vibesat Buffer-Address-Independent Determinism (`Claims/X64/DeterminismVibesat.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level `step1 Host.exe`, universal over arbitrary
`[hh : Host]` embedding `vibesatX64HostCert.code` + acyclic reloc-checked Wasm `XorGauss` guest,
`0` `ModuleOk` hypotheses, `<= std3`).

## Plain-English Claim
`vibesat_solve_bytes_det_x64` & `vibesat_solve_bytes_zero_work_det_x64` prove **Theorem B** for
`472`-fn `vibesatX64HostCert` + any acyclic reloc-checked Wasm `XorGauss` guest on SysV x86-64.
Kissat and Bitblast determinism claims live in `Claims/X64/Determinism.lean`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.DeterminismVibesat

public section

open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Examples.Vibesat.Src.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.DetReloc
open LeanQbe.T.Examples.Vibesat.Link.Amd64

section KeyDefinitions

/-- Scalar-byte equality between two Vibesat work buffers (`FullHdr` + `WasmVmCtx.mem_base`). -/
public theorem vibesatScalarBytesEq_def (w1 w2 : List UInt8) :
    vibesatScalarBytesEq w1 w2 ↔
      w1.length = w2.length ∧
      ∀ off < w1.length, isVibesatScalarOff w1.length off = true → w1[off]? = w2[off]? := Iff.rfl

end KeyDefinitions

/-- Guest-parametric arbitrary-`Host` SysV x86-64 buffer-address-independent determinism for
472-fn `vibesatX64HostCert` + acyclic Wasm guest. -/
public theorem vibesat_solve_bytes_det_x64 {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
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
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound) :
    ∃ F : List UInt8 → List UInt8 → BitVec 64 → BitVec 64 × List UInt8 × List UInt8,
      ∀ [Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatX64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes workInit : List UInt8)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length workInit.length →
          s.regs.get64 .rdi = cnfPtr → s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr → s.regs.get64 .rcx = BitVec.ofNat 64 workInit.length →
          s.regs.get64 .r8 = fuel → (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr workInit ⋆
            (region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
              (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes workInit fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = workInit.length ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes workInit fuel).2.1) ∧
                vibesatScalarBytesEq workOut (F cnfBytes workInit fuel).2.2 ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatX64HostCert.bound "vibesat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label! "vibesat_solve_bytes"⟩ := by
  have hmax : vibesatX64GuestBound + x64Target.frame.raBytes ≤ 2 ^ 64 := by decide
  obtain ⟨F, hdet⟩ := vibesat_solve_bytes_det_of_cert hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble hmax vibesatX64HostCert rfl rfl
  refine ⟨F, fun [hh : Host] k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes workInit s ra R
      hbuf hrdi hrsi hrdx hrcx hr8 hsp hmemPre => ?_⟩
  have ⟨ha, hra, hsp', hmem'⟩ := Determinism.abi_det_pre x64KissatAbi (ra := ra)
    ⟨hrdi, hrsi, hrdx, hrcx, hr8⟩ hsp hmemPre
  have hev := hdet hh k_g k_h hc_g hc_h hu cnfBytes workInit fuel cnfPtr workPtr hbuf s ra R ha
    hra hsp' hmem'
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrets, hrest, workOut, hwl, h10, hsc, hmemOut⟩
  have ⟨hrax, hcal, hmemOut'⟩ := Determinism.abi_det_post x64KissatAbi hrets hrest hmemOut
  exact ⟨hpc, hrax, hcal.1, hcal.2, workOut, hwl, fun hr => h10 (hrax.symm.trans hr), hsc, hmemOut'⟩

/-- Zero-initialized work buffer specialization for SysV x86-64 Vibesat. -/
public theorem vibesat_solve_bytes_zero_work_det_x64 {maxBG : Nat} {cfg : WNormConfig}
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
    (guestCert : LinkedCertScc x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0
      maxBG [])
    (hacyc : ∀ c ∈ guestCert.chunks, ∃ cc, c = Chunk.acyc cc)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound) :
    ∃ F : List UInt8 → Nat → BitVec 64 → BitVec 64 × List UInt8,
      ∀ [Host] (k_g k_h : Nat),
        guestCert.code.IsInfixAt Host.prog k_g →
        vibesatX64HostCert.code.IsInfixAt Host.prog k_h → Host.LabelsUnique →
        ∀ (cnfPtr workPtr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
          (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
          DetBuffersOk cnfPtr workPtr cnfBytes.length wlen →
          s.regs.get64 .rdi = cnfPtr → s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length →
          s.regs.get64 .rdx = workPtr → s.regs.get64 .rcx = BitVec.ofNat 64 wlen →
          s.regs.get64 .r8 = fuel → (s.regs.get64 .rsp + 8#64).toNat % 16 = 0 →
          (bytes cnfPtr cnfBytes ⋆ bytes workPtr (List.replicate wlen 0) ⋆
            (region (s.regs.get64 .rsp -
              BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
              (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆
              cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) s.dmem →
          Eventually (step1 Host.exe)
            (fun st =>
              st.pc = ra ∧
              st.data.regs.get64 .rax = (F cnfBytes wlen fuel).1 ∧
              (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
                st.data.regs.get64 r = s.regs.get64 r) ∧
              st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
              ∃ workOut : List UInt8,
                workOut.length = wlen ∧
                (st.data.regs.get64 .rax = 10#64 →
                  extractSolverModel workPtr workOut = (F cnfBytes wlen fuel).2) ∧
                (bytes cnfPtr cnfBytes ⋆ bytes workPtr workOut ⋆
                  region (s.regs.get64 .rsp -
                    BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
                    (vibesatX64HostCert.bound "vibesat_solve_bytes" + 8) ⋆ R) st.data.dmem)
            ⟨s, Labels.label! "vibesat_solve_bytes"⟩ := by
  obtain ⟨F0, hdet⟩ := vibesat_solve_bytes_det_x64 hdec haux hsub hwf hnm hmem hty hfEntry hdisj
    hGuestEntrySig hGuestReloc guestCert hacyc hble
  refine ⟨fun cb wl fl =>
      ((F0 cb (List.replicate wl 0) fl).1, (F0 cb (List.replicate wl 0) fl).2.1),
    fun [hh : Host] k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes wlen s ra R hbuf hrdi hrsi
      hrdx hrcx hr8 hsp hmemPre => ?_⟩
  have hw_len : (List.replicate wlen (0 : UInt8)).length = wlen := List.length_replicate
  have hev := hdet k_g k_h hc_g hc_h hu cnfPtr workPtr fuel cnfBytes (List.replicate wlen 0) s ra R
    (by rw [hw_len]; exact hbuf) hrdi hrsi hrdx (by rw [hw_len]; exact hrcx) hr8 hsp hmemPre
  refine eventually_weaken _ _ _ _ (fun st hpost => ?_) hev
  rcases hpost with ⟨hpc, hrax, hcal, hrsp, wOut, hwl, h10, _, hmemOut⟩
  exact ⟨hpc, hrax, hcal, hrsp, wOut, hwl.trans hw_len, h10, hmemOut⟩

end

/-- info: 'LeanQbe.Claims.X64.DeterminismVibesat.vibesatScalarBytesEq_def'
depends on axioms: [propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatScalarBytesEq_def
/-- info: 'LeanQbe.Claims.X64.DeterminismVibesat.vibesat_solve_bytes_det_x64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_det_x64
/-- info: 'LeanQbe.Claims.X64.DeterminismVibesat.vibesat_solve_bytes_zero_work_det_x64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_solve_bytes_zero_work_det_x64

end LeanQbe.Claims.X64.DeterminismVibesat
