module

public import Kraken.Separation
public import LeanQbe.T.Amd64.KissatFidelity
public import LeanQbe.T.Amd64.KissatFidelityObj
public import LeanQbe.T.Amd64.KissatFidelityNvPhp
public import LeanQbe.T.Amd64.KissatFidelityNvCdcl

/-!
# Materialized 454-Fn Kissat Dual SAT+UNSAT Soundness on x86-64 (`Claims/X64/KissatFidelity.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic; dual SAT+UNSAT).

## Plain-English Claim
`kissatModule` (`454` typed QBE IR functions, entry `kissat_solve_bytes`) is compiled and linked
into a closed SysV x86-64 certificate `fullCert` (`entry stack bound = 1816 B`):
1. `entry_bound` & `module_fnspec`: All `454` functions satisfy `x64Target.Defined` and
   `x64Target.FnSpec` on any `[hh : Host]` containing `fullCert.code` with unique labels (`nX = 0`).
2. `solve_bytes_unsat_x64` & `unsat_correct`: Calling `kissat_solve_bytes` with disjoint `cnfBytes`,
   workspace, and `1816 B` stack returns to `ra` preserving callee-saved registers and heap framing
   with `%rax ∈ {0#64, 10#64, 20#64}`: `%rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
   cnf.Unsat` AND `%rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α`.
3. `run_unsat`, `run_unsat_maxB`, `run_unsat_php`, `run_unsat_cdcl`, & `run_sat`: Unconditional
   closed concrete Kraken runs on `fullCert.host` terminating at `x64Init.ra0`: `run_unsat`
   (`20#64`, `(x1)∧(¬x1)`), `run_unsat_maxB` (`2048 B`), `run_unsat_php` (`20#64`, `PHP(3,2)`,
   `¬ UnitUnsatTrace`, `kissat_lucky`), `run_unsat_cdcl` (`20#64`, `3v8c`, genuine CDCL:
   `conflicts = 5`, `decisions = 3`, `learned_lits = 2`, `inconsistent = 1`), and `run_sat`
   (`10#64`, `"p cnf 1 1\n1 0\n"`, `¬ satCnf.Unsat ∧ ∃ α, Sat`).
4. `fid_x64_emit_eq`, `fid_x64_obj_sound`, & `fid_x64_obj_sound_aligned`: `compileModule` on
   `FEmitData.{fns, hints}` equals `(fullCert.code, fullCert.bounds)`; whenever `lowerDirectives
   globals fullCert.code loopAlign true = .ok lm` with `lm.relocs = []`, `lm.bytes` is
   `assembleX64With rc ...` (`DirsNopPadded` when `loopAlign = true`) refining `fullCert.code`
   under `XedKrakenDecodeRel` (`CodeBlobRefinesProg`).

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `CNF.Unsat`, `CNF.Sat`) (`Kissat.Ref`, `Std.Sat`).
* x86-64 target, ABI, and Kraken assembly semantics (`x64Target`, `x64Init`, `Host`, `step1`,
  `Eventually`); source module and spec (`kissatModule`, `fullCert`, `fullEnv`).

## Explicit Non-Claims / Known Gaps
* **Partial (non-complete) solver**: Return `0#64` (unknown/out-of-fuel) carries no UNSAT/SAT
  verdict; soundness covers both `20#64` (UNSAT) and `10#64` (SAT via `kissat_check_model`).
* **Kraken assembly-level (`step1`), NOT byte-level machine code**: Quantifies over `[hh : Host]`
  directives (`run_*` fix `fullCert.host`). Byte-image/`byteSem` bridges are in `AsmV2.lean` /
  `ByteSem.lean`; `bv_decide_qbe` uses `_leanqbe.bv_solve.ax` outside `fullCert`.
* **Certified `.o` residual TCB**: `fid_x64_obj_sound{,_aligned}` condition on compiled-Lean
  `lowerDirectives` (same trust as `#eval`); `emitElf64`, static linker `.text` placement, and
  `kissat_cli.c` are TCB.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.KissatFidelity

open Std.Sat Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.KissatFidelity
open LeanQbe.T.Amd64.KissatFidelityNvPhp LeanQbe.T.Amd64.KissatFidelityNvCdcl
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Build.Amd64.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full LeanQbe.T.Examples.Kissat.Proofs.FullNvPhp
open LeanQbe.T.Examples.Kissat.NvCdcl LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Ref

public section
section KeyDefinitions
/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl
/-- `x64Target.Exit sp n`: caller-freed `n + 8`-byte stack region `[sp - n, sp + 8)`. -/
public theorem x64Target_Exit_def (sp : BitVec 64) (n : Nat) :
    x64Target.Exit sp n = region (sp - BitVec.ofNat 64 n) (n + 8) := rfl

/-- `fullEnv` is the canonical `454`-function Kissat 4.0.4 specification table. -/
public theorem fullEnv_def : fullEnv = Env.ofTable fullSpecs := rfl

/-- `x64Target.FnSpec h sym spec n nX`: Kraken assembly-level execution satisfies `spec` on SysV
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : MachineData) (ra : Int64) (R : Mem 64 → Prop),
        x64Target.ArgsIn args s → x64Target.frameSpec.raReg s ra →
        x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            x64Target.RetsIn rets st.data ∧ x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ (ra' : Int64) (n' : Nat) (F : Mem 64 → Prop),
              nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl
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
  exact ⟨fun ⟨⟨cb, wl⟩, R, hp, hm, hq⟩ => ⟨cb, wl, R, hp, hm, fun r m' p h => hq (r, ()) () m' p h⟩,
    fun ⟨cb, wl, R, hp, hm, hq⟩ => ⟨(cb, wl), R, hp, hm, fun ⟨r, ()⟩ () m' p h => hq r m' p h⟩⟩
/-- `fullEnv` at `"kissat_solve_bytes"` accepts `solveBytesSpec`. -/
public theorem fullEnv_entry_of_solveBytesSpec {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : solveBytesSpec a m Q X) :
    fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  fullEnv_solve_bytes_of h
/-- Dual SAT+UNSAT entry postcondition (`SolveBytesPostDual`): adds `10#64 → ∃ cnf α, Sat`. -/
public theorem SolveBytesPostDual_def (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) :
    SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r ↔
      SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ∧
      (r = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) := Iff.rfl
/-- Top-level dual `kissat_solve_bytes` contract (`Solver.solveBytesDualSpec`). -/
public theorem solveBytesDualSpec_def (cnf_ptr cnf_len work_ptr work_len fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    solveBytesDualSpec (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q X ↔
      ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
        SolveBytesPre cnf_ptr cnf_len work_ptr work_len cnfBytes wlen ∧
        (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) m ∧
        ∀ r m', SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r →
          (solveBytesMem cnf_ptr work_ptr cnfBytes wlen ⋆ R) m' → Q (r, ()) m' := by
  simp only [solveBytesDualSpec, FnContract.toSpec]
  exact ⟨fun ⟨⟨cb, wl⟩, R, hp, hm, hq⟩ => ⟨cb, wl, R, hp, hm, fun r m' p h => hq (r, ()) () m' p h⟩,
    fun ⟨cb, wl, R, hp, hm, hq⟩ => ⟨(cb, wl), R, hp, hm, fun ⟨r, ()⟩ () m' p h => hq r m' p h⟩⟩
/-- `fullEnv` at `"kissat_solve_bytes"` accepts `solveBytesDualSpec`. -/
public theorem fullEnv_entry_of_solveBytesDualSpec {a : Tup Val [i64, i64, i64, i64, i64]}
    {m : Mem 64} {Q : Post [i64]} {X : XPost} (h : solveBytesDualSpec a m Q X) :
    fullEnv "kissat_solve_bytes" [i64, i64, i64, i64, i64] [i64] a m Q X :=
  fullEnv_solve_bytes_dual_of h
end KeyDefinitions

/-- Exact entry stack bound (`1816` bytes) of `fullCert` for `"kissat_solve_bytes"`. -/
theorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1816 :=
  LeanQbe.T.Amd64.KissatFidelity.entry_bound
/-- Arbitrary-`Host` `FnSpec` for all `454` functions in `kissatModule` (`nX = 0`). -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (fullEnv f.name f.as f.rs) (fullCert.bound f.name) 0 :=
  LeanQbe.T.Amd64.KissatFidelity.module_fnspec k₀ hc hu hf

/-- Arbitrary-`Host` SysV x86-64 dual SAT+UNSAT soundness + callee-saved/heap framing (`1816` B). -/
theorem solve_bytes_unsat_x64 [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
            (fullCert.bound "kissat_solve_bytes" + 8) ⋆ R) st.data.dmem)
      ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatFidelity.solve_bytes_unsat_x64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem

/-- Arbitrary-`Host` SysV x86-64 dual SAT+UNSAT soundness corollary (answer-only). -/
theorem unsat_correct [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
        (fullCert.bound "kissat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) s.dmem) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatFidelity.unsat_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem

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

/-- info: 'LeanQbe.Claims.X64.KissatFidelity.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.x64Target_Exit_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_Exit_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.SolveBytesPost_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPost_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.solveBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solveBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.fullEnv_entry_of_solveBytesSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullEnv_entry_of_solveBytesSpec
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.SolveBytesPostDual_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPostDual_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.solveBytesDualSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solveBytesDualSpec_def
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.fullEnv_entry_of_solveBytesDualSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullEnv_entry_of_solveBytesDualSpec
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.entry_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bound
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.module_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms module_fnspec
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.solve_bytes_unsat_x64' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solve_bytes_unsat_x64
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.unsat_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unsat_correct
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.run_unsat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.run_unsat_maxB' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_maxB
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.run_unsat_php' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_php
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.run_unsat_cdcl' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_unsat_cdcl
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.run_sat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_sat
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.fid_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.fid_x64_obj_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_x64_obj_sound
/-- info: 'LeanQbe.Claims.X64.KissatFidelity.fid_x64_obj_sound_aligned' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fid_x64_obj_sound_aligned

end LeanQbe.Claims.X64.KissatFidelity
