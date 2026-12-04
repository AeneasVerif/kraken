module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Arm64.KissatFidelityObj
public import LeanQbe.T.Arm64.KissatFidelityNvPhp
public import LeanQbe.T.Arm64.KissatFidelityNvCdcl

/-!
# Kissat 4.0.4 Full-Fidelity UNSAT Soundness on AAPCS64 (`LeanQbe/Claims/Arm64/KissatFidelity.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic; UNSAT-only).

## Plain-English Claim
1. `entry_bound` & `module_fnspec`: All `421` functions in `Src.Full.kissatModule` compile into
   `fullCert` with exact entry stack `fullCert.bound "kissat_solve_bytes" = 1520` bytes, satisfying
   `armTarget.Defined` and `armTarget.FnSpec` on any AArch64 `Host` embedding `fullCert.code`.
2. `solve_bytes_unsat_arm64` & `unsat_correct`: Executing `kissat_solve_bytes` (`X0..X4`) returns
   `X0 ∈ {0, 10, 20}`, restores `X19..X29`/`SP` and disjoint memory, and whenever `X0 = 20#64`
   proves `∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`.
3. `run_unsat`, `run_unsat_maxB`, `run_unsat_php`, & `run_unsat_cdcl`: Unconditional Kraken runs
   on `fullCert.host` (`armLayout`) terminating at `ret0 = 20#64` with `Unsat`: `(x1) ∧ (¬x1)`
   (`nvM6UnsatBytes`, `1520B` exact and `2048B` ceiling), `PHP(3,2)` (`phpBytes`, `p cnf 6 9`, `0`
   unit clauses, `¬ UnitUnsatTrace`, `kissat_lucky`, `1520B`), and `3v8c` (`cdclBytes`,
   `p cnf 3 8`, `0` unit/binary clauses, `¬ UnitUnsatTrace`, genuine CDCL search verified on
   post-state machine memory: `conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`,
   `inconsistent = 0`).
4. `fid_arm64_emit_eq` & `fid_arm64_obj_sound`: `compileModule` on the computable
   `FEmitData.{fns, hints}` returns exactly `(fullCert.code, fullCert.bounds)`; whenever
   `lowerDirectives globals fullCert.code false true = .ok lm` with `lm.relocs = []` (the checks
   `build_solver.sh --emit obj-certified` runs), `lm.blob` is `assembleArm64 fullCert.code choices`
   with per-directive byte soundness (`DirsBytesSound`, `ArmXmlSpec` + `ArmMatchesKraken`).

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `Std.Sat.CNF.Unsat`).
* Kraken AArch64 operational semantics (`Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **UNSAT-only**: Does NOT claim `X0 = 10#64` implies SAT or solver completeness (`0#64` unknown).
* **Kraken assembly-level (`step1` over directives), NOT byte-level machine code**: Targets
  `fullCert.code.IsInfixAt Host.prog` directives (`run_unsat*` fix `fullCert.host`).
* **Certified `.o` residual TCB**: `fid_arm64_obj_sound` is conditional on the `lowerDirectives`
  result, which `build_solver.sh --emit obj-certified` obtains by compiled-Lean execution (same
  trust as `#eval`); `emitElf64` (ELF section layout and `kissat_solve_bytes` entry symbol
  offset, cross-checked against `nm` on `.o`), the static linker placing `.text` unchanged, and
  `kissat_cli.c` are trusted.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.KissatFidelity

open Std.Sat Std.ExtHashMap Kraken
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Proof.Full
open LeanQbe.T.Examples.Kissat.Proof.FullNvPhp LeanQbe.T.Arm64.KissatFidelityNvPhp
open LeanQbe.T.Examples.Kissat.NvCdcl LeanQbe.T.Arm64.KissatFidelityNvCdcl
open LeanQbe.T.Examples.Kissat.Proof.Spec LeanQbe.T.Examples.Kissat.Proof.Spec.Solver
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon

public section

section KeyDefinitions
/-- Meaning of `armTarget.FnSpec`: every `(args, m)` satisfying `spec` reaches return `ra` with
`Q rets m'`, restored `X19..X29`/`SP`, and `Exit` stack, or a valid tail/exit call (`X`). -/
public theorem armFnSpec_def (h : Host) (sym : Sym) {as bs : List Ty} (spec : Spec as bs)
    (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ rets m', Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) :=
  Iff.rfl

/-- `armTarget.Exit` denotes the `n`-byte AAPCS64 stack region `[sp - n, sp)`. -/
public theorem armExit_def (sp : BitVec 64) (n : Nat) :
    armTarget.Exit sp n = region (sp - BitVec.ofNat 64 n) (n + armTarget.frame.raBytes) := rfl

/-- `fullEnv` is the canonical `421`-function Kissat 4.0.4 specification table. -/
public theorem fullEnv_def : fullEnv = Env.ofTable fullSpecs := rfl

/-- Kissat entry postcondition (`SolveBytesPost`): returns `{0, 10, 20}`, return `20#64` implies
`parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`, and `UnitUnsatForced` guarantees `r = 20#64`. -/
public theorem SolveBytesPost_def (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) :
    SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ↔
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64) := Iff.rfl

/-- Top-level `kissat_solve_bytes` contract (`Solver.solveBytesSpec`) unfolds into `SolveBytesPre`,
`solveBytesMem`, and `SolveBytesPost`. -/
public theorem solveBytesSpec_def (cnf_ptr cnf_len work_ptr work_len fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    solveBytesSpec (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q X ↔
      ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
        SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen ∧
        (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) m ∧
        ∀ r m', SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r →
          (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) m' → Q (r, ()) m' := by
  simp only [solveBytesSpec, FnContract.toSpec]
  exact ⟨fun ⟨⟨cb, wl⟩, R, hp, hm, hq⟩ =>
      ⟨cb, wl, R, hp, hm, fun r m' hpost hm' => hq (r, ()) () m' hpost hm'⟩,
    fun ⟨cb, wl, R, hp, hm, hq⟩ =>
      ⟨(cb, wl), R, hp, hm, fun ⟨r, ()⟩ () m' hpost hm' => hq r m' hpost hm'⟩⟩

/-- `fullEnv` at `"kissat_solve_bytes"` accepts `solveBytesSpec`. -/
public theorem fullEnv_entry_of_solveBytesSpec {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : solveBytesSpec a m Q X) :
    fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  fullEnv_solve_bytes_of h
end KeyDefinitions

/-- Exact AAPCS64 Arm64 stack bound (`1520` bytes) for `"kissat_solve_bytes"`. -/
theorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1520 :=
  LeanQbe.T.Arm64.KissatFidelity.entry_bound

/-- Whole-module AArch64 `Defined` + `FnSpec` for all functions in `Src.Full.kissatModule`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (fullEnv f.name f.as f.rs) (fullCert.bound f.name) 0 :=
  LeanQbe.T.Arm64.KissatFidelity.module_fnspec k₀ hc hu hf

/-- Unconditional arbitrary-host AArch64 UNSAT soundness + framing (`XPost := False`). -/
theorem solve_bytes_unsat_arm64 [hh : Host] (k₀ : Nat)
    (hc : fullCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
          (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
      ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatFidelity.solve_bytes_unsat_arm64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem

/-- Concise arbitrary-host UNSAT soundness (`X0 = 20#64 → ∃ cnf, parse = some cnf ∧ Unsat`). -/
theorem unsat_correct [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
      (fullCert.bound "kissat_solve_bytes") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat))
      ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatFidelity.unsat_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem

/-- Unconditional concrete-host UNSAT execution (`ret0 = 20#64`) at exact bound `1520`. -/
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
`conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 2 ≥ 1`, `inconsistent = 0`). -/
theorem run_unsat_cdcl :
    Eventually (armTarget.mach.step fullCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => cdclCnf.Unsat ∧
            (bytes nvM6CnfPtr cdclBytes ⋆ region cdclWorkPtr m6NvWorkLen ⋆ emp) m' ∧
            loadVal m' i64 (cdclHdrPtr + 336#64) = some 4#64 ∧
            (∃ dr, loadVal m' i64 (cdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (cdclHdrPtr + 344#64) = some 2#64 ∧
            loadVal m' i64 (cdclHdrPtr + 1024#64) = some 0#64) ⋆
          armTarget.Exit armInit.sp0 (fullCert.bound "kissat_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCert.bound "kissat_solve_bytes") (m6NvPayload cdclBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 cdclBytes.length,
          cdclWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 1024#64, ()))
        (armTarget.mach.labelAddr fullCert.host "kissat_solve_bytes")) :=
  LeanQbe.T.Arm64.KissatFidelityNvCdcl.run_unsat_cdcl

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
    (h : lowerDirectives globals fullCert.code false true = .ok lm)
    (hno : lm.relocs = []) :
    ∃ choices : AsmV2.RelaxChoices,
      assembleArm64 fullCert.code choices = .ok lm.blob ∧
      lm.blob.bytes.size = lm.blob.poolStart + 8 * lm.blob.poolEntries.length ∧
      lm.blob.codeEnd % 4 = 0 ∧
      (lm.blob.poolEntries ≠ [] → lm.blob.poolStart % 8 = 0) ∧
      (lm.blob.labels.map Prod.fst).Nodup ∧
      DirsBytesSound choices lm.blob.bytes
        (lookupLabel lm.blob.labels) (lookupPoolAddr lm.blob) fullCert.code 0 ∧
      (∀ (s : Nat) (hs : s < lm.blob.poolEntries.length),
        readU64LE lm.blob.bytes (lm.blob.poolStart + 8 * s) = lm.blob.poolEntries[s]) :=
  LeanQbe.T.Arm64.KissatFidelityObj.fid_arm64_obj_sound globals lm h hno

end ObjEmit
end

example : kissatModule.externs = [] := kissatModule_noExterns
example : kissatModule.exits = [] := kissatModule_noExit

/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.armFnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.armFnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.armExit_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.armExit_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.SolveBytesPost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.SolveBytesPost_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solveBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.solveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_entry_of_solveBytesSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_entry_of_solveBytesSpec
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.entry_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.entry_bound
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.module_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.module_fnspec
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solve_bytes_unsat_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.solve_bytes_unsat_arm64
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.unsat_correct
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.run_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.run_unsat
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.run_unsat_maxB'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.run_unsat_maxB
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.run_unsat_php'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.run_unsat_php
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.run_unsat_cdcl'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.run_unsat_cdcl
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fid_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.fid_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fid_arm64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatFidelity.fid_arm64_obj_sound
end LeanQbe.Claims.Arm64.KissatFidelity
