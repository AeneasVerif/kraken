/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Arm64.KissatFidelityObj
public import LeanQbe.T.Arm64.KissatFidelityNvPhp
public import LeanQbe.T.Arm64.KissatFidelityNvCdcl

/-!
# Kissat 4.0.4 NV Runs & ELF Object Soundness on AAPCS64 (`Claims/Arm64/KissatFidelityNv.lean`)

**Assurance Level:** **Assembly** (concrete `fullCert.host` non-vacuity runs and ELF `.text`
provenance for `454`-fn `fullCert`; arbitrary-host `FnSpec` theorems live in
`Claims/Arm64/KissatFidelity.lean`).
-/

set_option autoImplicit false
namespace LeanQbe.Claims.Arm64.KissatFidelityNv

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp
open LeanQbe.T.Arm64.KissatFidelityNvPhp LeanQbe.T.Examples.Kissat.NvCdcl
open LeanQbe.T.Arm64.KissatFidelityNvCdcl LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon

public section
section KeyDefinitions
/-- Kissat entry postcondition (`SolveBytesPost`): returns `{0, 10, 20}`, `20#64 → Unsat`, NV. -/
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

/-- Unconditional concrete-host UNSAT execution (`ret0 = 20#64`) at exact bound `1664`. -/
theorem run_unsat :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Arm64.KissatFidelity.run_unsat
/-- Unconditional concrete-host UNSAT execution (`ret0 = 20#64`) at `2048B` ceiling. -/
theorem run_unsat_maxB :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 2048 ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64]) 2048
        (m6NvPayload nvM6UnsatBytes) (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Arm64.KissatFidelity.run_unsat_maxB
/-- Unconditional concrete-host AAPCS64 `PHP(3,2)` UNSAT run (`¬ UnitUnsatTrace`, `lucky`). -/
theorem run_unsat_php :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => phpCnf.Unsat ∧
            (bytes nvM6CnfPtr phpBytes ⋆ region phpWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload phpBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 phpBytes.length,
          phpWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Arm64.KissatFidelityNvPhp.run_unsat_php
/-- Unconditional concrete-host AAPCS64 `3v8c` genuine-CDCL UNSAT run (`¬ UnitUnsatTrace`,
`conflicts = 5 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`, `inconsistent = 1`). -/
theorem run_unsat_cdcl :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => cdclCnf.Unsat ∧
            (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
            loadVal m' i64 (cdclHdrPtr + 336#64) = some 5#64 ∧
            (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
            loadVal m' i64 (cdclHdrPtr + 1024#64) = some 1#64) ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload cdclBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
          cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Arm64.KissatFidelityNvCdcl.run_unsat_cdcl
/-- Unconditional concrete-host AAPCS64 SAT run (`ret0 = 10#64`, `¬ satCnf.Unsat ∧ ∃ α, Sat`). -/
theorem run_sat :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 10#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => ¬ satCnf.Unsat ∧ (∃ α, satCnf.Sat α) ∧
            (bytes nvM6CnfPtr satBytes ⋆ region satWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload satBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 satBytes.length,
          satWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Arm64.KissatFidelityNvPhp.run_sat
section ObjEmit
open LeanQbe.T.Asm LeanQbe.T.Arm64.AsmV2 LeanQbe.T.Examples.Kissat.Build.Arm64
/-- Kernel `compileModule` equality: computable `FEmitData.{fns, hints}` emit `fullCert.code`. -/
theorem fid_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        FEmitData.fns FEmitData.hints = Except.ok (fullCert.code, fullCert.bounds) :=
  LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_emit_eq
/-- Closed-module (`loopAlign = false`, `relocs = []`) ELF `.text` soundness for `fullCert.code`:
the blob is `assembleArm64 fullCert.code choices` with `DirsBytesSound` for every directive. -/
theorem fid_arm64_obj_sound (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals fullCert.code false true = .ok lm) (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices, assembleArm64 fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧ (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes (lookupLabel lm.blob.labels)
        (lookupPoolAddr lm.blob) fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_obj_sound globals lm h hno
/-- Closed-module (`loopAlign = true`, `relocs = []`) ELF `.text` soundness for `fullCert.code`:
the blob is `assembleArm64 fullCert.code choices` with `DirsBytesSound` for every directive. -/
theorem fid_arm64_obj_sound_aligned (globals : List String) (lm : ElfLoweredModule)
    (h : lowerDirectives globals fullCert.code true true = .ok lm) (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices, assembleArm64 fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧ (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes (lookupLabel lm.blob.labels)
        (lookupPoolAddr lm.blob) fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_obj_sound_aligned globals lm h hno
end ObjEmit
end

/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.SolveBytesPost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPost_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.SolveBytesPostDual_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPostDual_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.run_unsat_maxB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_maxB
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.run_unsat_php'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_php
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.run_unsat_cdcl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_cdcl
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.run_sat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_sat
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.fid_arm64_emit_eq'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.fid_arm64_obj_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_arm64_obj_sound
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelityNv.fid_arm64_obj_sound_aligned'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_arm64_obj_sound_aligned
end LeanQbe.Claims.Arm64.KissatFidelityNv
