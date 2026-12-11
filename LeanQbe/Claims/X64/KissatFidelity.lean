module

public import Kraken.Separation
public import LeanQbe.T.Amd64.KissatFidelity

/-!
# Materialized 454-Fn Kissat Dual SAT+UNSAT Soundness on x86-64 (`Claims/X64/KissatFidelity.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic; dual SAT+UNSAT).

## Plain-English Claim
`kissatModule` (`454` typed QBE IR functions, entry `kissat_solve_bytes`) is compiled and linked
into a closed SysV x86-64 certificate `fullCert` (`entry stack bound = 1768 B`):
1. `entry_bound` & `module_fnspec`: All `454` functions satisfy `x64Target.Defined` and
   `x64Target.FnSpec` on any `[hh : Host]` containing `fullCert.code` with unique labels (`nX = 0`).
2. `solve_bytes_unsat_x64` & `unsat_correct`: Calling `kissat_solve_bytes` with disjoint `cnfBytes`,
   workspace, and `1768 B` stack returns to `ra` preserving callee-saved registers and heap framing
   with `%rax ∈ {0#64, 10#64, 20#64}`: `%rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧
   cnf.Unsat` AND `%rax = 10#64 → ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α`.
3. Concrete `fullCert.host` non-vacuity runs and ELF `.text` provenance live in
   `Claims/X64/KissatFidelityNv.lean`.

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `CNF.Unsat`, `CNF.Sat`) (`Kissat.Ref`, `Std.Sat`).
* x86-64 target, ABI, and Kraken assembly semantics (`x64Target`, `Host`, `step1`, `Eventually`);
  source module and spec (`kissatModule`, `fullCert`, `fullEnv`).

## Explicit Non-Claims / Known Gaps
* **Partial (non-complete) solver**: Return `0#64` (unknown/out-of-fuel) carries no UNSAT/SAT
  verdict; soundness covers both `20#64` (UNSAT) and `10#64` (SAT via `kissat_check_model`).
* **Kraken assembly-level (`step1`), NOT byte-level machine code**: Quantifies over `[hh : Host]`
  directives (`run_*` fix `fullCert.host`). Byte-image/`byteSem` bridges are in `AsmV2.lean` /
  `ByteSem.lean`; `bv_decide_qbe` uses `_leanqbe.bv_solve.ax` outside `fullCert`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.KissatFidelity

open Std.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.KissatFidelity
open Kraken (Labels)
open LeanQbe.T.Examples.Kissat.Src.Full LeanQbe.T.Examples.Kissat.Build.Amd64.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full LeanQbe.T.Examples.Kissat.Spec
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

/-- Exact entry stack bound (`1768` bytes) of `fullCert` for `"kissat_solve_bytes"`. -/
theorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1768 :=
  LeanQbe.T.Amd64.KissatFidelity.entry_bound
/-- Arbitrary-`Host` `FnSpec` for all `454` functions in `kissatModule` (`nX = 0`). -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (fullEnv f.name f.as f.rs) (fullCert.bound f.name) 0 :=
  LeanQbe.T.Amd64.KissatFidelity.module_fnspec k₀ hc hu hf

/-- Arbitrary-`Host` SysV x86-64 dual SAT+UNSAT soundness + callee-saved/heap framing (`1768` B). -/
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
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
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
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatFidelity.unsat_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem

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

end LeanQbe.Claims.X64.KissatFidelity
