/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Kraken.Separation
public import LeanQbe.T.Amd64.KissatFidelity
public import LeanQbe.T.Amd64.KissatFidelityObj
public import LeanQbe.T.Amd64.KissatFidelityNvPhp
public import LeanQbe.T.Amd64.KissatFidelityNvCdcl

/-!
# 454-Fn Kissat NV Runs & ELF Object Soundness on x86-64 (`Claims/X64/KissatFidelityNv.lean`)

**Assurance Level:** **Assembly** (concrete `fullCert.host` non-vacuity runs and ELF `.text`
provenance for `454`-fn `fullCert`; arbitrary-host `FnSpec` theorems live in
`Claims/X64/KissatFidelity.lean`).
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.KissatFidelityNv

open Std.Sat Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.KissatFidelity
open LeanQbe.T.Amd64.KissatFidelityNvPhp LeanQbe.T.Amd64.KissatFidelityNvCdcl
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Build.Amd64.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp
open LeanQbe.T.Examples.Kissat.NvCdcl LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Ref

public section
section KeyDefinitions
/-- Kissat entry postcondition (`SolveBytesPost`): returns `{0, 10, 20}`, return `20#64` implies
`parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`, and `UnitUnsatForced` guarantees `r = 20#64`. -/
public theorem SolveBytesPost_def (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) :
    SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ↔
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64) := Iff.rfl
/-- Dual SAT+UNSAT entry postcondition (`SolveBytesPostDual`): adds `10#64 → ∃ cnf α, Sat`. -/
public theorem SolveBytesPostDual_def (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) :
    SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r ↔
      SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ∧
      (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) := Iff.rfl
end KeyDefinitions

/-- Unconditional concrete-host x86-64 UNSAT execution (`%rax = 20#64` + `nvM6UnsatCnf.Unsat`). -/
theorem run_unsat :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Amd64.KissatFidelity.run_unsat

/-- Unconditional concrete-host x86-64 UNSAT execution (`%rax = 20#64`) at `2048B` ceiling. -/
theorem run_unsat_maxB :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 2048 ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64]) 2048
        (m6NvPayload nvM6UnsatBytes) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Amd64.KissatFidelity.run_unsat_maxB

/-- Unconditional concrete-host x86-64 `PHP(3,2)` UNSAT run (`¬ UnitUnsatTrace`, `lucky`). -/
theorem run_unsat_php :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => phpCnf.Unsat ∧
            (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload phpBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
          phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Amd64.KissatFidelityNvPhp.run_unsat_php

/-- Unconditional concrete-host x86-64 `3v8c` genuine-CDCL UNSAT run (`¬ UnitUnsatTrace`,
`conflicts = 5 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`, `inconsistent = 1`). -/
theorem run_unsat_cdcl :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => cdclCnf.Unsat ∧
            (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
            loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
            (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
            loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64) ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload cdclBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
          cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Amd64.KissatFidelityNvCdcl.run_unsat_cdcl

/-- Unconditional concrete-host x86-64 SAT run (`%rax = 10#64`, `¬ satCnf.Unsat ∧ ∃ α, Sat`). -/
theorem run_sat :
    Eventually (x64Target.mach.step fullCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 10#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
          (fun m' => ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
            (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          x64Target.Exit x64Init.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState (x64Init.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload satBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
          satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (x64Target.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Amd64.KissatFidelityNvPhp.run_sat

section ObjEmit
open LeanQbe.T.Asm LeanQbe.T.Amd64.AsmV2 LeanQbe.T.Examples.Kissat.Build.Amd64
/-- Kernel `compileModule` equality: computable `FEmitData.{fns, hints}` emit `fullCert.code`. -/
theorem fid_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints = Except.ok (fullCert.code, fullCert.bounds) :=
  LeanQbe.T.Amd64.KissatFidelityObj.fid_x64_emit_eq
/-- Closed-module (`loopAlign = false`, `relocs = []`) ELF `.text` soundness for `fullCert.code`:
the bytes are `assembleX64With rc fullCert.code` and refine it under `XedKrakenDecodeRel`. -/
theorem fid_x64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ rc : RelaxChoices,
      assembleX64With rc fullCert.code none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc fullCert.code baseAddr
      let exe := Kraken.Layout.apply layout fullCert.code
      (∃ hsmall : exe.sizeBefore fullCert.code.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host fullCert.code layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        fullCert.code layout blob :=
  LeanQbe.T.Amd64.KissatFidelityObj.fid_x64_obj_sound globals lm h hno baseAddr
/-- Closed-module (`loopAlign = true`, `relocs = []`) ELF `.text` soundness for `fullCert.code`:
exposes `DirsNopPadded` and `CodeBlobRefinesProg XedKrakenDecodeRel` for the aligned `.text`. -/
theorem fid_x64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals fullCert.code true true = .ok lm)
    (hno : lm.relocs = []) (baseAddr : Int64) :
    ∃ (rc : RelaxChoices) (dirsAligned : List _root_.Directive),
      DirsNopPadded fullCert.code dirsAligned ∧
      assembleX64With rc dirsAligned none = .ok (CodeBlob.mkChecked .x86_64 lm.bytes) ∧
      let blob := CodeBlob.mkChecked .x86_64 lm.bytes
      let layout := mkX64V2Layout rc dirsAligned baseAddr
      let exe := Kraken.Layout.apply layout dirsAligned
      (∃ hsmall : exe.sizeBefore dirsAligned.length < 2 ^ 64,
        @_root_.Host.LabelsUnique (mkX64V2Host dirsAligned layout hsmall)) ∧
      CodeBlobRefinesProg XedKrakenDecodeRel 15 evalWordBytesX64 x64LabelsOf
        dirsAligned layout blob :=
  LeanQbe.T.Amd64.KissatFidelityObj.fid_x64_obj_sound_aligned globals lm h hno baseAddr
end ObjEmit
end

/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.SolveBytesPost_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPost_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.SolveBytesPostDual_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPostDual_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.run_unsat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.run_unsat_maxB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_maxB
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.run_unsat_php' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_php
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.run_unsat_cdcl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_cdcl
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.run_sat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_sat
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.fid_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.fid_x64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_x64_obj_sound
/-- info: 'LeanQbe.Claims.X64.KissatFidelityNv.fid_x64_obj_sound_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_x64_obj_sound_aligned

end LeanQbe.Claims.X64.KissatFidelityNv
