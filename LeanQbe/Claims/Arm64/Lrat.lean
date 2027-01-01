module

public import LeanQbe.T.Arm64.LratBytes

/-!
# Untrusted-Bytes Full-LRAT Checker on AAPCS64 (`LeanQbe/Claims/Arm64/Lrat.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic;
full Binary LRAT: RUP + RAT + deletion).

## Plain-English Claim
1. `compiled_check` & `lrat_bytes_module_fnspec`: Compiles the raw QBE IR untrusted-bytes full LRAT
   (RUP + RAT + deletion) proof checker (`lratBytesModule`, `LratBytesProg.lean`) onto AAPCS64
   AArch64 (`stackBound ≤ 2048`), proving `armTarget.Defined` and `armTarget.FnSpec` for all
   functions on `[hh : Host]`.
2. `lrat_check_bytes_arm64_correct`: On any AArch64 `Host` embedding `compiled.code`, executing
   `lrat_check_bytes` (`cnf_ptr`, `cnf_len`, `prf_ptr`, `prf_len`, `work_ptr`, `work_len` in
   `X0..X5`) terminates at `ra`, returns `X0 ∈ {0, 1}`, preserves `X19..X29`, `SP`, and
   disjoint memory (`cnfBytes`, `prfBytes`, `region work_ptr work_len`, stack, `R`), and
   guarantees `X0 = 1 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`.
3. `lrat_check_bytes_arm64_unsat`: Parser-free corollary for `ValidDimacsCnf cnf` (`encodeDimacs`).
4. `lrat_check_bytes_arm64_accepts` & `lrat_check_bytes_arm64_rejects`: Concrete Kraken witnesses
   on `lratBytesHost` (`armLayout`) returning `X0 = 1` (3-step `'a'`/`'d'` + 2-hint RUP derivation
   for `nvBytesCnf.Unsat`) and `X0 = 0` on a rejected proof.

## Trusted Definitions (TCB)
* DIMACS parser/encoder and CNF semantics (`parseDimacs`, `encodeDimacs`, `ValidDimacsCnf`,
  `CNF.Unsat`).
* Kraken AArch64 semantics (`Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **UNSAT-sound only (no completeness)**: Only `X0 = 1` certifies UNSAT (supporting full LRAT
  RUP + RAT + deletion steps); `X0 = 0` means malformed input, invalid RUP/RAT hint, omitted
  active `-pivot` clause, insufficient workspace, or rejected proof (no completeness claim).
* **Kraken assembly-level (`step1` over directives), NOT byte-level machine code**: Static
  byte-image / `byteSem` bridges live in `AsmV2.lean` / `ByteSem.lean`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Lrat

open Std.Internal.Sat Std.ExtHashMap
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.LratBytes LeanQbe.T.Arm64.LratBytes

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- `lratBytesEnv` resolves `"lrat_check_bytes"` directly to `lratCheckBytesSpec`. -/
public theorem lratBytesEnv_entry_def :
    lratBytesEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] = lratCheckBytesSpec :=
  rfl

/-- `ValidDimacsCnf`: bounded variable/clause counts and 1-based literals (`encodeDimacs`). -/
public theorem validDimacsCnf_def (cnf : CNF Nat) :
    ValidDimacsCnf cnf ↔ cnfMaxVar cnf < dimacsBound ∧ cnf.clauses.size < dimacsBound ∧
      ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, 1 ≤ l.1 :=
  Iff.rfl

/-- `lratCheckBytesSpec`: preserves `cnfBytes`, `prfBytes`, and `region work_ptr work_len`; returns
`r ∈ {0, 1}`; guarantees `r = 1 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat`. -/
public theorem lratCheckBytesSpec_def (args : Tup Val [i64, i64, i64, i64, i64, i64])
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    lratCheckBytesSpec args m Q X ↔
      ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8)
        (work_len : Nat) (R_mem : Mem 64 → Prop),
        args = (cnf_ptr, BitVec.ofNat 64 cnfBytes.length, prf_ptr,
          BitVec.ofNat 64 prfBytes.length, work_ptr, BitVec.ofNat 64 work_len, ()) ∧
        cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧ prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
        work_ptr.toNat + work_len < 2 ^ 64 ∧
        ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
          R_mem) m ∧
        ∀ (r : BitVec 64) (m' : Mem 64), (r = 0 ∨ r = 1) →
          (r = 1 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
          ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
            R_mem) m' → Q (r, ()) m' :=
  Iff.rfl

/-- Unfolding `armTarget.FnSpec` for `lrat_bytes_module_fnspec`: pre + AAPCS64 frame reaches
either normal return `ra` satisfying `Q` with restored registers/SP/frame or exit call `X`. -/
public theorem armFnSpec_def (h : Host) (sym : Sym) {as bs : List Ty} (spec : Spec as bs)
    (n nX : Nat) : armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st => (armTarget.mach.pc st = ra ∧
          ∃ rets m', Q rets m' ∧ armTarget.RetsIn rets (armTarget.mach.data st) ∧
          armTarget.Restored s (armTarget.mach.data st) ∧
          (armTarget.mach.mem (armTarget.mach.data st) =⋆
            Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ sym' cs xs m', X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧ armTarget.frameSpec.raReg (armTarget.mach.data
              st) ra' ∧ (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆ armTarget.Entry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) :=
  Iff.rfl
end KeyDefinitions

/-- Kernel check that all `lratBytesFns` compile cleanly on AAPCS64 (`maxBound = 2048`). -/
theorem compiled_check :
    checkCompile armTarget armLayout armLegalTarget [] [] 0 lratBytesFns lratBytesHints 2048 =
      true := LeanQbe.T.Arm64.LratBytes.compiled_check

/-- Closed arbitrary-host `Defined` + `FnSpec` for every function in `lratBytesModule`. -/
theorem lrat_bytes_module_fnspec [hh : Host] (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ lratBytesModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (lratBytesEnv f.name f.as f.rs) (compiled.bound f.name) 0 :=
  LeanQbe.T.Arm64.LratBytes.lrat_bytes_module_fnspec k₀ hc hu hf

/-- Closed arbitrary-host AArch64 soundness + ABI/memory framing for `lrat_check_bytes`. -/
theorem lrat_check_bytes_arm64_correct [hh : Host] (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64) (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = prf_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 prfBytes.length)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 work_len)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "lrat_check_bytes"))
        (compiled.bound "lrat_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      ((st.data.regs.getXReg .X0).toBitVec = 0 ∨ (st.data.regs.getXReg .X0).toBitVec = 1) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 1 →
        ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆
        (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
        region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "lrat_check_bytes"))
          (compiled.bound "lrat_check_bytes") ⋆ R)) ⟨s, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Arm64.LratBytes.lrat_check_bytes_arm64_correct k₀ hc hu cnf_ptr prf_ptr work_ptr
    cnfBytes prfBytes work_len hcnf hprf hwork s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem

/-- Parser-free arbitrary-host corollary for `encodeDimacs cnf` (`ValidDimacsCnf cnf`). -/
theorem lrat_check_bytes_arm64_unsat [hh : Host] (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf : CNF Nat) (hvalid : ValidDimacsCnf cnf) (cnf_ptr prf_ptr work_ptr : BitVec 64)
    (prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + (encodeDimacs cnf).length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64) (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 (encodeDimacs cnf).length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = prf_ptr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 prfBytes.length)
    (hx4 : (s.regs.getXReg .X4).toBitVec = work_ptr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = BitVec.ofNat 64 work_len)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq ((encodeDimacs cnf).At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len)
      ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (compiled.bound "lrat_check_bytes"))
        (compiled.bound "lrat_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      ((st.data.regs.getXReg .X0).toBitVec = 0 ∨ (st.data.regs.getXReg .X0).toBitVec = 1) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 1 → cnf.Unsat))
      ⟨s, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Arm64.LratBytes.lrat_check_bytes_arm64_unsat k₀ hc hu cnf hvalid cnf_ptr prf_ptr
    work_ptr prfBytes work_len hcnf hprf hwork s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem

/-- Concrete accepting AArch64 witness (`X0 = 1`, `nvBytesCnf.Unsat`) in `compiled.host`. -/
theorem lrat_check_bytes_arm64_accepts :
    letI : Host := lratBytesHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 1 ∧ nvBytesCnf.Unsat)
      ⟨lratBytesAcceptState0, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Arm64.LratBytes.lrat_check_bytes_arm64_accepts

/-- Concrete rejecting AArch64 witness (`X0 = 0`) in `compiled.host`. -/
theorem lrat_check_bytes_arm64_rejects :
    letI : Host := lratBytesHost
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ (st.data.regs.getXReg .X0).toBitVec = 0)
      ⟨lratBytesRejectState0, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Arm64.LratBytes.lrat_check_bytes_arm64_rejects
end

example : lratBytesModule.exits = [] := rfl

/-- info: 'LeanQbe.Claims.Arm64.Lrat.validDimacsCnf_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.validDimacsCnf_def
/-- info: 'LeanQbe.Claims.Arm64.Lrat.lratCheckBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.lratCheckBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Lrat.armFnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.armFnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Lrat.compiled_check'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.compiled_check
/-- info: 'LeanQbe.Claims.Arm64.Lrat.lrat_bytes_module_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.lrat_bytes_module_fnspec
/-- info: 'LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_unsat'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_unsat
/-- info: 'LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_accepts'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_accepts
/-- info: 'LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_rejects'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Lrat.lrat_check_bytes_arm64_rejects
end LeanQbe.Claims.Arm64.Lrat
