module

public import LeanQbe.T.Amd64.KissatPlain

/-!
# Plain 59-Fn Dual SAT+UNSAT Kissat Soundness on x86-64 (`LeanQbe/Claims/X64/KissatPlain.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic; SAT+UNSAT).

## Plain-English Claim
`plainModule` (`59` typed QBE IR functions implementing a CDCL SAT/UNSAT solver, entry
`kissat_solve_bytes`) is compiled and linked into a closed SysV x86-64 `LinkedCert` `plainCert`:
1. `module_fnspec`: All `59` functions satisfy `x64Target.Defined` and `x64Target.FnSpec` for any
   `[hh : Host]` containing `plainCert.code` with unique labels (`nX = 0`).
2. `solve_x64_correct` & `solve_x64_sound`: Calling `kissat_solve_bytes` from a valid SysV
   x86-64 state returns to `ra` with `%rax ∈ {0#64, 10#64, 20#64}`:
   - `%rax = 20#64` proves `parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`;
   - `%rax = 10#64` proves `parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α`
     (existential satisfying assignment; no model buffer in memory or LRAT cert is exposed).
   `solve_x64_correct` also preserves callee-saved registers and stack/input memory framing.
3. `x64_unsat_nonvacuous` & `x64_sat_nonvacuous`: Closed unconditional Kraken runs on
   `plainCert.host` witness BOTH exit outcomes (`%rax = 20#64` on `(x1) ∧ (¬x1)`, and
   `%rax = 10#64` on `(x1)`).

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `CNF.Unsat`, `CNF.Sat`) (`Kissat.Ref`, `Std.Sat`).
* x86-64 target, separation memory, and Kraken step semantics (`x64Target`, `Host`, `step1`,
  `Eventually`).
* Compiled module and spec (`plainModule`, `plainCert`, `plainEnv`, `plainUnsatState0`,
  `plainSatState0`).

## Explicit Non-Claims / Known Gaps
* **`59`-fn plain solver vs `421`-fn faithful Kissat**: `plainModule` covers a simplified CDCL
  SAT+UNSAT solver in `59` functions; it is NOT syntactic Kissat (`421` fns, `KissatFidelity.lean`),
  nor is it linked with bitblasting or emitted by `bv_decide_qbe`.
* **Trivial 1-var NV instances**: `x64_unsat_nonvacuous` (`(x1) ∧ (¬x1)`) and `x64_sat_nonvacuous`
  (`(x1)`) use `plainCert.host` (`x64UniformLayout`) without exercising CDCL conflict/learning.
* **Kraken assembly-level (`step1` over directives), NOT byte-level machine code**: Arbitrary-`Host`
  theorems quantify over `Host.prog` directives; static byte-image / `byteSem` bridges are in
  `AsmV2.lean` / `ByteSem.lean`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.KissatPlain

open Std.Sat
open Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.KissatPlainCert LeanQbe.T.Amd64.KissatPlain
open LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Examples.Kissat.KissatPlainCertCommon
open LeanQbe.T.Examples.Kissat LeanQbe.T.Examples.LratBytes

public section

section KeyDefinitions

/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid SysV
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem x64Target_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    x64Target.FnSpec h sym spec n nX ↔
      ∀ args m Q X, spec args m Q X → ∀ s ra R, x64Target.ArgsIn args s →
        x64Target.frameSpec.raReg s ra → x64Target.frameSpec.spEntry (s.regs.get64 .rsp) →
        (s.dmem =⋆ Eq m ⋆ x64Target.Entry (s.regs.get64 .rsp) ra n ⋆ R) →
        Eventually (step1 h.exe) (fun st =>
          (st.pc = ra ∧ ∃ rets m', Q rets m' ∧ x64Target.RetsIn rets st.data ∧
            x64Target.Restored s st.data ∧
            (st.data.dmem =⋆ Eq m' ⋆ x64Target.Exit (s.regs.get64 .rsp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ x64Target.Defined h sym' ∧
            st.pc = x64Target.mach.labelAddr h sym' ∧ x64Target.ArgsIn xs st.data ∧
            x64Target.frameSpec.spEntry (st.data.regs.get64 .rsp) ∧
            ∃ ra' n' F, nX ≤ n' ∧ n' + 8 ≤ 2 ^ 64 ∧ x64Target.frameSpec.raReg st.data ra' ∧
              (st.data.dmem =⋆ Eq m' ⋆
                x64Target.Entry (st.data.regs.get64 .rsp) ra' n' ⋆ F ⋆ R)))
          ⟨s, x64Target.mach.labelAddr h sym⟩ := Iff.rfl

/-- Top-level `D-Plain` contract (`plainSolveBytesSpec`): returns `{0, 10, 20}`, certifies
`cnf.Unsat` on `20#64`, certifies `¬ cnf.Unsat ∧ ∃ α, cnf.Sat α` on `10#64`, frames memory. -/
public theorem plainSolveBytesSpec_def :
    plainSolveBytesSpec = fun (cnf_ptr, cnf_len, work_ptr, work_len, _fuel, ()) m Q _ =>
      ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
        cnf_len = BitVec.ofNat 64 cnfBytes.length ∧ work_len = BitVec.ofNat 64 wlen ∧
        cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ work_ptr.toNat + wlen < 2 ^ 64 ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m ∧
        ∀ r m', (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
          (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m' := rfl

/-- `plainEnv` binds all `59` functions in `plainSpecTable plainSolveBytesSpec`. -/
public theorem plainEnv_def : plainEnv = Env.ofTable (plainSpecTable plainSolveBytesSpec) := rfl

end KeyDefinitions

/-- Arbitrary-`Host` `FnSpec` for all `59` functions in `plainModule` (`nX = 0`). -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : plainCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ plainModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (plainEnv f.name f.as f.rs) (plainCert.bound f.name) 0 :=
  LeanQbe.T.Amd64.KissatPlain.module_fnspec k₀ hc hu hf

/-- Arbitrary-`Host` dual SAT+UNSAT correctness + callee-saved & heap framing (`x64Target`). -/
theorem solve_x64_correct [hh : Host] (k₀ : Nat) (hc : plainCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (plainCert.bound "kissat_solve_bytes"))
        (plainCert.bound "kissat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (plainCert.bound "kissat_solve_bytes"))
            (plainCert.bound "kissat_solve_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatPlain.solve_x64_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem

/-- Concise answer-only dual SAT+UNSAT soundness corollary (`arbitrary_host`). -/
theorem solve_x64_sound [hh : Host] (k₀ : Nat) (hc : plainCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = work_ptr) (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 wlen)
    (hr8 : s.regs.get64 .r8 = fuel) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (plainCert.bound "kissat_solve_bytes"))
        (plainCert.bound "kissat_solve_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆
      R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0#64 ∨ st.data.regs.get64 .rax = 10#64 ∨
          st.data.regs.get64 .rax = 20#64) ∧
        (st.data.regs.get64 .rax = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatPlain.solve_x64_sound k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hrdi hrsi hrdx hrcx hr8 hsp hmem

/-- Unconditional concrete x86-64 UNSAT execution (`%rax = 20#64` + `plainNvUnsatCnf.Unsat`). -/
theorem x64_unsat_nonvacuous :
    letI : Host := plainCert.host
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 20#64 ∧ plainNvUnsatCnf.Unsat)
      ⟨plainUnsatState0, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatPlain.x64_unsat_nonvacuous

/-- Unconditional concrete-host x86-64 SAT execution (`%rax = 10#64` + `Sat`). -/
theorem x64_sat_nonvacuous :
    letI : Host := plainCert.host
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 10#64 ∧
        ¬ plainNvSatCnf.Unsat ∧ ∃ α, plainNvSatCnf.Sat α)
      ⟨plainSatState0, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Amd64.KissatPlain.x64_sat_nonvacuous

end

/-- info: 'LeanQbe.Claims.X64.KissatPlain.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.KissatPlain.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.KissatPlain.plainSolveBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.plainSolveBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.KissatPlain.plainEnv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.plainEnv_def
/-- info: 'LeanQbe.Claims.X64.KissatPlain.module_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.module_fnspec
/-- info: 'LeanQbe.Claims.X64.KissatPlain.solve_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.solve_x64_correct
/-- info: 'LeanQbe.Claims.X64.KissatPlain.solve_x64_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.solve_x64_sound
/-- info: 'LeanQbe.Claims.X64.KissatPlain.x64_unsat_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.x64_unsat_nonvacuous
/-- info: 'LeanQbe.Claims.X64.KissatPlain.x64_sat_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.KissatPlain.x64_sat_nonvacuous

end LeanQbe.Claims.X64.KissatPlain
