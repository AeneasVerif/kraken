/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.Separation
public import LeanQbe.T.Examples.Vibesat.Link.Amd64

/-!
# Closed-Host Vibesat SAT+UNSAT Theorems on x86-64 (`LeanQbe/Claims/X64/VibesatClosed.lean`)

**Assurance Level:** **Assembly** (fixed-layout `vibesatClosedHost` linking `vibesatX64HostCert`
with any validated acyclic Wasm `XorGauss` guest `LinkedCert`; SAT+UNSAT; arbitrary-`Host` host
bounds and `FnSpec` theorems live in `Claims/X64/Vibesat.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.VibesatClosed

open Std.Internal.Sat Std.ExtHashMap
open Kraken.X64
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Wasm
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib
open LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Proofs.Full
open LeanQbe.T.Examples.Vibesat.Link.Common
open LeanQbe.T.Examples.Vibesat.Link.Amd64

section KeyDefinitions

/-- Concrete x86-64 stack-frame limit (`1048` B) allocated to `vibesat_wasm_xorgauss`. -/
public theorem vibesatX64GuestBound_def : vibesatX64GuestBound = 1048 := rfl

/-- Exact extern signature required of the lowered Wasm `XorGauss` entrypoint. -/
public theorem vibesatWasmExtSig_def :
    vibesatWasmExtSig = ("vibesat_wasm_xorgauss", [i64, i64, i32, i32, i32], [i32, i64, i32]) :=
  rfl

/-- `vibesatClosedHost` produces a `LabelsUnique` host whenever guest names are `Nodup`, `fnNameOk`,
and disjoint from `vibesatHostInlMod`. -/
public theorem vibesatClosedHost_labelsUnique {maxBG : Nat} {topoMod : Module}
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : topoMod.fns.all (fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, nm ∉ vibesatHostInlMod.fns.map Fn.name) :
    x64Target.LabelsUnique (vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall) :=
  LeanQbe.T.Examples.Vibesat.Link.Common.vibesatClosedHost_labelsUnique x64Layout x64LabelClean
    guestCert vibesatX64HostCert hsmall hndG hokG hdisj

end KeyDefinitions

/-- Closed-host x86-64 `FnSpec` on `vibesatClosedHost` combining `guestCert` & host cert. -/
public theorem vibesat_x64_closed_linked_fnSpec {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let h := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    x64Target.Defined h "vibesat_solve_bytes" ∧ x64Target.FnSpec h "vibesat_solve_bytes"
      (vibesatHostEnv "vibesat_solve_bytes" [i64, i64, i64, i64, i64] [i64])
      (vibesatX64HostCert.bound "vibesat_solve_bytes") 0 :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_closed_linked_fnSpec hdec haux hsub hacyc
    hext hexits hwf hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj

/-- End-to-end SysV x86-64 UNSAT soundness + callee-saved/heap framing (`1816` B stack) over any
disjoint DIMACS buffer, workspace, and validated acyclic Wasm `XorGauss` guest. -/
public theorem vibesat_x64_solve_bytes_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : s.regs.get64 .rdi = cnf_ptr ∧ s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length ∧
      s.regs.get64 .rdx = work_ptr ∧ s.regs.get64 .rcx = BitVec.ofNat 64 wlen ∧
      s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
      (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 0#64 ∨
      st.data.regs.get64 .rax = 10#64 ∨ st.data.regs.get64 .rax = 20#64) ∧
      (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (st.data.regs.get64 .rax = 10#64 →
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
      ((∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64) ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64
          (vibesatX64HostCert.bound "vibesat_solve_bytes"))
        (vibesatX64HostCert.bound "vibesat_solve_bytes" + 8) ⋆ R) st.data.dmem)
      ⟨s, x64Target.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_solve_bytes_unsat hdec haux hsub hacyc hext
    hexits hwf hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel
    cnfBytes wlen hcfit hwfit s ra R hargs hsp hmemPre

/-- Simplified SysV x86-64 UNSAT soundness corollary (`%rax = 20#64 → cnf.Unsat`). -/
public theorem vibesat_x64_unsat_correct {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hargs : s.regs.get64 .rdi = cnf_ptr ∧ s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length ∧
      s.regs.get64 .rdx = work_ptr ∧ s.regs.get64 .rcx = BitVec.ofNat 64 wlen ∧
      s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmemPre : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ (region (s.regs.get64 .rsp -
        BitVec.ofNat 64 (vibesatX64HostCert.bound "vibesat_solve_bytes"))
      (vibesatX64HostCert.bound "vibesat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    Eventually (step1 hh.exe) (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 0#64 ∨
      st.data.regs.get64 .rax = 10#64 ∨ st.data.regs.get64 .rax = 20#64) ∧
      (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (st.data.regs.get64 .rax = 10#64 →
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, x64Target.mach.labelAddr hh "vibesat_solve_bytes"⟩ :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_unsat_correct hdec haux hsub hacyc hext hexits
    hwf hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hargs hsp hmemPre

/-- Concrete accepting UNSAT x86-64 Kraken witness (`%rax = 20#64`, `nvM6UnsatCnf.Unsat`) on
`vibesatClosedHost` (unit-forced `(x1) ∧ (¬x1)` via `6144 B < 1 MiB`, skipping Wasm/GF(2)). -/
public theorem vibesat_x64_run_unsat {maxBG : Nat} {cfg : WNormConfig} {bs : ByteArray}
    {wm : WModule} {qm topoMod : Module}
    (hdec : decodeNormalizeAndLowerWasm cfg bs = Except.ok (wm, qm)) (haux : wm.auxBytes = 0)
    (hsub : ∀ f ∈ topoMod.fns, f ∈ qm.fns) (hacyc : topoMod.checkAcyclic = true)
    (hext : topoMod.externs = []) (hexits : topoMod.exits = []) {wf : WFunc}
    (hwf : wf ∈ wm.funcs) (hnm : wf.name = "vibesat_wasm_xorgauss") (hmem : wm.memory.isSome = true)
    (hty : wm.types[wf.typeIdx]?.getD {} = { params := [.i32, .i32, .i32], results := [.i32] })
    (hfEntry : lowerFn wm wf ∈ topoMod.fns)
    (guestCert : LinkedCert x64Target x64Layout x64LegalTarget x64LabelClean topoMod [] [] 0 maxBG)
    (hble : guestCert.bound "vibesat_wasm_xorgauss" ≤ vibesatX64GuestBound)
    (hsmall : x64Layout.progSmall (guestCert.code ++ vibesatX64HostCert.code) = true)
    (hndG : (topoMod.fns.map Fn.name).Nodup)
    (hokG : (topoMod.fns.all fun f => fnNameOk f.name) = true)
    (hdisj : ∀ nm ∈ topoMod.fns.map Fn.name, ¬nm ∈ vibesatHostInlMod.fns.map Fn.name) :
    let hh := vibesatClosedHost x64Layout guestCert vibesatX64HostCert hsmall
    let b := vibesatX64HostCert.bound "vibesat_solve_bytes"
    Eventually (x64Target.mach.step hh) (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
      x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
      ((fun m' => nvM6UnsatCnf.Unsat ∧ (bytes nvM6CnfPtr nvM6UnsatBytes ⋆
        region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆ x64Target.Exit x64Init.sp0 b ⋆ emp)
        (x64Target.mach.mem (x64Target.mach.data st)))
      (x64Target.mach.mkState (x64Init.initState b (m6NvPayload nvM6UnsatBytes)
          (as := [i64, i64, i64, i64, i64]) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
           nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr hh "vibesat_solve_bytes")) :=
  LeanQbe.T.Examples.Vibesat.Link.Amd64.vibesat_x64_run_unsat hdec haux hsub hacyc hext hexits hwf
    hnm hmem hty hfEntry guestCert hble hsmall hndG hokG hdisj

/-- info: 'LeanQbe.Claims.X64.VibesatClosed.vibesatX64GuestBound_def' does not depend on any axioms
-/
#guard_msgs (whitespace := lax) in #print axioms vibesatX64GuestBound_def
/-- info: 'LeanQbe.Claims.X64.VibesatClosed.vibesatClosedHost_labelsUnique'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesatClosedHost_labelsUnique
/-- info: 'LeanQbe.Claims.X64.VibesatClosed.vibesat_x64_closed_linked_fnSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_closed_linked_fnSpec
/-- info: 'LeanQbe.Claims.X64.VibesatClosed.vibesat_x64_solve_bytes_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_solve_bytes_unsat
/-- info: 'LeanQbe.Claims.X64.VibesatClosed.vibesat_x64_unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_unsat_correct
/-- info: 'LeanQbe.Claims.X64.VibesatClosed.vibesat_x64_run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms vibesat_x64_run_unsat

end LeanQbe.Claims.X64.VibesatClosed
