module

public import LeanQbe.T.Arm64.KissatPlain

/-!
# Kissat 59-Fn Plain Dual SAT+UNSAT Soundness on AAPCS64 (`LeanQbe/Claims/Arm64/KissatPlain.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic; SAT+UNSAT).

## Plain-English Claim
1. `module_fnspec`: All `59` functions in standalone `plainModule` satisfy `armTarget.Defined`
   and `armTarget.FnSpec` under `plainEnv` on any `[hh : Host]`.
2. `solve_arm64_correct` & `solve_arm64_sound`: Returns `X0 ∈ {0#64, 10#64, 20#64}`, preserves
   `X19..X29`/`SP`/memory: `X0 = 20#64` implies `cnf.Unsat`, `X0 = 10#64` implies `∃ α, cnf.Sat α`.
3. `arm64_unsat_nonvacuous` & `arm64_sat_nonvacuous`: Concrete Kraken runs on `plainHost`
   terminating at `0x1234` with `X0 = 20#64` on `(x1) ∧ (¬x1)` and `X0 = 10#64` on `(x1)`.

## Trusted Definitions (TCB)
* DIMACS parser & CNF SAT/UNSAT semantics (`parseDimacs`, `CNF.Unsat`, `CNF.Sat`).
* Kraken AArch64 semantics (`Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **`59`-fn plain solver (existential SAT, no completeness)**: Adds existential `∃ α, cnf.Sat α`
  (model buffer in memory is not exposed); faithful `421`-fn Kissat 4.0.4 lives in
  `KissatFidelity.lean`. No completeness (`0#64` unknown is always allowed).
* **Trivial 1-var NV witnesses**: `arm64_unsat_nonvacuous` (`(x1) ∧ (¬x1)`) and
  `arm64_sat_nonvacuous` (`(x1)`) fix `plainHost` (`armLayout`) without exercising CDCL learning.
* **Kraken assembly-level (`step1` over directives), NOT byte-level machine code**.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.KissatPlain

open Std.Sat Std.ExtHashMap
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Examples.LratBytes LeanQbe.T.Examples.Kissat
open LeanQbe.T.Examples.Kissat.Plain LeanQbe.T.Arm64
open LeanQbe.T.Arm64.KissatPlainCert LeanQbe.T.Arm64.KissatPlain

public section

section KeyDefinitions
/-- `plainEnv` binds the `59` functions of `plainModule` to `plainSolveBytesSpec`. -/
public theorem plainEnv_def : plainEnv = mkPlainEnv plainSolveBytesSpec := rfl

/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- Unfolding `plainSolveBytesSpec`: preserves `(bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen
⋆ R)`, returns `r ∈ {0, 10, 20}`, `20#64 → Unsat`, `10#64 → ¬Unsat ∧ ∃ α, Sat α`. -/
public theorem plainSolveBytesSpec_def (cnf_ptr cnf_len work_ptr work_len fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    plainSolveBytesSpec (cnf_ptr, cnf_len, work_ptr, work_len, fuel, ()) m Q X ↔
      ∃ (cnfBytes : List UInt8) (wlen : Nat) (R : Mem 64 → Prop),
        cnf_len = BitVec.ofNat 64 cnfBytes.length ∧ work_len = BitVec.ofNat 64 wlen ∧
        cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ work_ptr.toNat + wlen < 2 ^ 64 ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m ∧
        ∀ r m', (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) →
          (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
          (r = 10#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) →
          (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ R) m' → Q (r, ()) m' :=
  Iff.rfl

/-- Unfolding `armTarget.FnSpec` for AAPCS64 register/stack calls and framing. -/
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
end KeyDefinitions

/-- Closed `FnSpec` for all `59` functions in `plainModule` on arbitrary `[hh : Host]`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat)
    (hc : plainCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ plainModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (plainEnv f.name f.as f.rs) (plainCert.bound f.name) 0 :=
  LeanQbe.T.Arm64.KissatPlain.module_fnspec k₀ hc hu hf

/-- Closed arbitrary-host dual SAT + UNSAT correctness + ABI/memory framing (`D-Plain`). -/
theorem solve_arm64_correct [hh : Host] (k₀ : Nat)
    (hc : plainCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (plainCert.bound "kissat_solve_bytes"))
      (plainCert.bound "kissat_solve_bytes") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
        ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
        ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α) ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆ region (s.regs.SP.toBitVec
        - BitVec.ofNat 64 (plainCert.bound "kissat_solve_bytes"))
        (plainCert.bound "kissat_solve_bytes") ⋆ R)) ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatPlain.solve_arm64_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem

/-- Concise arbitrary-host SAT + UNSAT soundness corollary (`D-Plain`). -/
theorem solve_arm64_sound [hh : Host] (k₀ : Nat)
    (hc : plainCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen) ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (plainCert.bound "kissat_solve_bytes"))
      (plainCert.bound "kissat_solve_bytes") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
        ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
        ∃ cnf, parseDimacs cnfBytes = some cnf ∧ ¬ cnf.Unsat ∧ ∃ α, cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatPlain.solve_arm64_sound k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem

/-- Unconditional concrete UNSAT witness (`X0 = 20#64`) in `plainCert.host`. -/
theorem arm64_unsat_nonvacuous :
    letI : Host := plainHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧
      (st.data.regs.getXReg .X0).toBitVec = 20#64 ∧ plainNvUnsatCnf.Unsat)
      ⟨plainUnsatState0, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatPlain.arm64_unsat_nonvacuous

/-- Unconditional concrete SAT witness (`X0 = 10#64`) in `plainCert.host`. -/
theorem arm64_sat_nonvacuous :
    letI : Host := plainHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧
      (st.data.regs.getXReg .X0).toBitVec = 10#64 ∧ ¬ plainNvSatCnf.Unsat ∧
      ∃ α, plainNvSatCnf.Sat α) ⟨plainSatState0, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatPlain.arm64_sat_nonvacuous
end

example : plainFns.length = 59 := rfl

/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.plainEnv_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.plainEnv_def
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.plainSolveBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.plainSolveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.armFnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.armFnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.module_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.module_fnspec
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.solve_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.solve_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.solve_arm64_sound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.solve_arm64_sound
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.arm64_unsat_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.arm64_unsat_nonvacuous
/-- info: 'LeanQbe.Claims.Arm64.KissatPlain.arm64_sat_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.KissatPlain.arm64_sat_nonvacuous
end LeanQbe.Claims.Arm64.KissatPlain
