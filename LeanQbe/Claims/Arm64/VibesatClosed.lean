/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.Separation
public import LeanQbe.T.Examples.Vibesat.Link.Arm64

/-!
# Closed-Host Vibesat SAT+UNSAT Theorems on AAPCS64 (`LeanQbe/Claims/Arm64/VibesatClosed.lean`)

**Assurance Level:** **Assembly** (fixed-layout `vibesatClosedHost` linking `vibesatArm64HostCert`
with any validated acyclic Wasm `XorGauss` guest `LinkedCert`; SAT+UNSAT; arbitrary-`Host` host
bounds and `FnSpec` theorems live in `Claims/Arm64/Vibesat.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.VibesatClosed

open Std.Internal.Sat Std.ExtHashMap
open Kraken.AArch64
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Vibesat.Spec LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.Link.Arm64

section KeyDefinitions

/-- Concrete AAPCS64 Arm64 stack-frame limit (`864` B) allocated to `vibesat_wasm_xorgauss`. -/
public theorem vibesatArm64GuestBound_def : vibesatArm64GuestBound = 864 := rfl

/-- Exact extern signature required of the lowered Wasm `XorGauss` entrypoint. -/
public theorem vibesatWasmExtSig_def :
    vibesatWasmExtSig = ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) :=
  rfl

/-- `vibesatClosedHost` produces a `LabelsUnique` host whenever guest names are `Nodup`,
`fnNameOk`, and disjoint from `vibesatHostInlMod`. -/
public theorem vibesatClosedHost_labelsUnique {maxBG : Nat} {topoMod : Module}
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    armTarget.LabelsUnique (vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall) :=
  Common.vibesatClosedHost_labelsUnique armLayout armLabelClean guestCert vibesatArm64HostCert
    hsmall hndG hokG hdisj

end KeyDefinitions

/-- Closed-host Arm64 `FnSpec` on `vibesatClosedHost` combining `guestCert` & host cert. -/
public theorem vibesat_arm64_closed_linked_fnSpec {maxBG : Nat} {cfg : WNormConfig}
    {bs : ByteArray} {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let h := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    armTarget.Defined h "vibesat_solve_bytes" ∧ armTarget.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") 0 :=
  Arm64.vibesat_arm64_closed_linked_fnSpec hdec haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry guestCert hble hsmall hndG hokG hdisj

/-- End-to-end AAPCS64 Arm64 UNSAT soundness + callee-saved/heap framing (`1648` B stack) over any
disjoint DIMACS buffer, workspace, and validated acyclic Wasm `XorGauss` guest. -/
public theorem vibesat_arm64_solve_bytes_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs =
      Except.ok (wm, qm)) (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true) (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] }) (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : (s.regs.getXReg .X0).toBitVec = cnf_ptr ∧ (s.regs.getXReg .X1).toBitVec =
      BitVec.ofNat 64 cnfBytes.length ∧ (s.regs.getXReg .X2).toBitVec = work_ptr ∧
      (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen ∧ (s.regs.getXReg .X4).toBitVec = fuel)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 0#64
      ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
        cnf.Unsat) ∧ ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
      ((∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP) ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
        (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) st.data.dmem)
      ⟨s, armTarget.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  Arm64.vibesat_arm64_solve_bytes_unsat hdec haux hsub hacyc hext hexits hwf hnm hmem hty
    hfEntry guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s
    ra R hargs hsp hmemPre

/-- Simplified AAPCS64 Arm64 UNSAT soundness corollary (`X0 = 20#64 → cnf.Unsat`). -/
public theorem vibesat_arm64_unsat_correct {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs =
      Except.ok (wm, qm)) (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true) (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] }) (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : (s.regs.getXReg .X0).toBitVec = cnf_ptr ∧ (s.regs.getXReg .X1).toBitVec =
      BitVec.ofNat 64 cnfBytes.length ∧ (s.regs.getXReg .X2).toBitVec = work_ptr ∧
      (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen ∧ (s.regs.getXReg .X4).toBitVec = fuel)
    (hsp : s.regs.X30 = ra.toUInt64 ∧ s.regs.SP.toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (vibesatArm64HostCert.bound "vibesat_solve_bytes"))
      (vibesatArm64HostCert.bound "vibesat_solve_bytes") ⋆ R) s.dmem) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 0#64
      ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
        cnf.Unsat) ∧ ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, armTarget.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  Arm64.vibesat_arm64_unsat_correct hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes wlen hcfit hwfit s ra R
    hargs hsp hmemPre

/-- Concrete accepting UNSAT AAPCS64 Arm64 Kraken witness (`x0 = 20#64`, `nvM6UnsatCnf.Unsat`) on
`vibesatClosedHost` (unit-forced `(x1) ∧ (¬x1)` via `6144 B < 1 MiB`, skipping Wasm/GF(2)). -/
public theorem vibesat_arm64_run_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module} (hdec : decodeNormalizeAndLowerWasm cfg bs =
      Except.ok (wm, qm)) (haux : wm.auxBytes = 0) (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns)
    (hacyc : topoMod.checkAcyclic = true) (hext : topoMod.externs = [])
    (hexits : topoMod.exits = [])
    {wf : WFunc} (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss")
    (hmem : wm.memory.isSome = true) (hty : wm.types[wf.typeIdx]?.getD {} =
      { params := [.i32, .i32, .i32], results := [.i32] }) (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert armTarget armLayout armLegalTarget armLabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatArm64GuestBound)
    (hsmall : armLayout.progSmall (guestCert.code ++ vibesatArm64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let hh := vibesatClosedHost armLayout guestCert vibesatArm64HostCert hsmall
    let b := vibesatArm64HostCert.bound "vibesat_solve_bytes"
    Eventually (armTarget.mach.step hh) (fun st => armTarget.mach.pc st = armInit.ra0 ∧
      armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
      ((fun m' => nvM6UnsatCnf.Unsat ∧ (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
        region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆ armTarget.Exit armInit.sp0 b ⋆ emp)
        (armTarget.mach.mem (armTarget.mach.data st)))
      (armTarget.mach.mkState (armInit.initState b (m6NvPayload nvM6UnsatBytes)
          (as := [i64, i64, i64, i64, i64]) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
           nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr hh "vibesat_solve_bytes")) :=
  Arm64.vibesat_arm64_run_unsat hdec haux hsub hacyc hext hexits hwf hnm hmem hty hfEntry
    guestCert hble hsmall hndG hokG hdisj

/-- info: 'LeanQbe.Claims.Arm64.VibesatClosed.vibesatArm64GuestBound_def'
does not depend on any axioms -/
#guard_msgs (whitespace := lax) in #print axioms vibesatArm64GuestBound_def
/-- info: 'LeanQbe.Claims.Arm64.VibesatClosed.vibesatClosedHost_labelsUnique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatClosedHost_labelsUnique
/-- info: 'LeanQbe.Claims.Arm64.VibesatClosed.vibesat_arm64_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_closed_linked_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.VibesatClosed.vibesat_arm64_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_solve_bytes_unsat
/-- info: 'LeanQbe.Claims.Arm64.VibesatClosed.vibesat_arm64_unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_unsat_correct
/-- info: 'LeanQbe.Claims.Arm64.VibesatClosed.vibesat_arm64_run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_arm64_run_unsat

end LeanQbe.Claims.Arm64.VibesatClosed
