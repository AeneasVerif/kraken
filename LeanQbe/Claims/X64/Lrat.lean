module

public import LeanQbe.T.Amd64.LratBytes

/-!
# Verified Standalone Full-LRAT Checker on x86-64 (`LeanQbe/Claims/X64/Lrat.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic;
full Binary LRAT: RUP + RAT + deletion).

## Plain-English Claim
The standalone byte-level full LRAT (RUP + RAT + deletion) UNSAT proof checker (`lratBytesModule`,
entry `lrat_check_bytes`, compiled & linked into `compiled` / `lratCert` with `0` externs and `0`
exits) satisfies:
1. `compiled_check`: Kernel-verified `checkCompile` certificate for `lratBytesFns` on `x64Target`.
2. `lrat_bytes_module_fnspec`: Every function in `lratBytesModule` satisfies `x64Target.Defined`
   and `x64Target.FnSpec` for any `[hh : Host]` whose program contains `compiled.code` with
   unique labels (`nX = 0`).
3. `lrat_check_bytes_x64_correct`: Calling `lrat_check_bytes(cnf_ptr, cnf_len, prf_ptr, prf_len,
   work_ptr, work_len)` preserves callee-saved registers and input/work/stack separation memory,
   returns `%rax ∈ {0#64, 1#64}`, and whenever `%rax = 1#64`, `parseDimacs cnfBytes = some cnf`
   with `cnf.Unsat`.
4. `lrat_check_bytes_x64_unsat`: Parser-free corollary over `ValidDimacsCnf cnf` and canonical
   `encodeDimacs cnf` (`%rax = 1#64 → cnf.Unsat`).
5. `lrat_check_bytes_x64_accepts` & `lrat_check_bytes_x64_rejects`: Unconditional concrete Kraken
   runs on `compiled.host` (`x64UniformLayout`) showing acceptance (`%rax = 1 ∧ nvBytesCnf.Unsat`,
   3-step `'a'`/`'d'` + 2-hint RUP derivation) and rejection (`%rax = 0`).

## Trusted Definitions (TCB)
* DIMACS & CNF semantics (`parseDimacs`, `encodeDimacs`, `ValidDimacsCnf`, `CNF.Unsat`).
* x86-64 target, separation memory, and Kraken step semantics (`x64Target`, `Host`, `step1`,
  `Eventually`).
* Compiled checker module & certificate (`lratBytesModule`, `lratCert`, `compiled`, `lratBytesEnv`).

## Explicit Non-Claims / Known Gaps
* **UNSAT-sound only (no completeness)**: Only `%rax = 1` certifies UNSAT (for both RUP and
  RAT + deletion derivations); `%rax = 0` means malformed input, invalid RUP/RAT hint,
  omitted active `-pivot` clause, insufficient workspace, or rejected proof (no completeness claim).
* **Kraken assembly-level (`step1` over directives), NOT byte-level machine code**: Arbitrary
  `[hh : Host]` proofs assume `compiled.code.IsInfixAt Host.prog k₀` and `Host.LabelsUnique`; the
  two concrete NV traces run on `compiled.host` (`x64UniformLayout`). Static byte-image / JIT
  lifting lives in `AsmV2.lean` / `ByteSem.lean`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Lrat

open Std.Internal.Sat Std.ExtHashMap
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.LratBytes
open LeanQbe.T.Examples.LratBytes

public section

section KeyDefinitions

/-- `x64Target.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem x64Target_Defined_def (h : _root_.Host) (l : Sym) :
    x64Target.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (x64Target.frame.label l) := Iff.rfl

/-- `x64Target.FnSpec h sym spec n nX`: any valid pre-state (`ArgsIn`, `raReg`, `spEntry`, disjoint
memory + `n`-byte entry stack + `R`) reaches return (`Q` with `RetsIn`, restored callee-saved regs,
`rsp + 8`, freed stack + `R`) or declared exit (`X` at a `≥ nX`-byte stack). -/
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

/-- Bounded canonical DIMACS CNF validity (`dimacsBound = 2^28`, all variables `≥ 1`). -/
public theorem ValidDimacsCnf_def (cnf : CNF Nat) :
    ValidDimacsCnf cnf ↔
      cnfMaxVar cnf < dimacsBound ∧ cnf.clauses.size < dimacsBound ∧
      ∀ cl ∈ cnf.clauses.toList, ∀ l ∈ cl.literals, 1 ≤ l.1 := Iff.rfl

/-- `lratBytesEnv` resolves `"lrat_check_bytes"` directly to `lratCheckBytesSpec`. -/
public theorem lratBytesEnv_entry_def :
    lratBytesEnv "lrat_check_bytes" [i64, i64, i64, i64, i64, i64] [i64] = lratCheckBytesSpec :=
  rfl

/-- Byte-level LRAT contract (`lratCheckBytesSpec`): disjoint CNF, LRAT proof, and work region;
returns `0#64` or `1#64`, and returning `1#64` certifies `parseDimacs cnfBytes = some cnf` with
`cnf.Unsat`, preserving all three caller buffers and frame `R`. -/
public theorem lratCheckBytesSpec_def :
    lratCheckBytesSpec = fun args m Q _ =>
      ∃ (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8)
        (work_len : Nat) (R_mem : Mem 64 → Prop),
        args = (cnf_ptr, BitVec.ofNat 64 cnfBytes.length,
          prf_ptr, BitVec.ofNat 64 prfBytes.length, work_ptr, BitVec.ofNat 64 work_len, ()) ∧
        cnf_ptr.toNat + cnfBytes.length < 2 ^ 64 ∧
        prf_ptr.toNat + prfBytes.length < 2 ^ 64 ∧
        work_ptr.toNat + work_len < 2 ^ 64 ∧
        ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
          R_mem) m ∧
        ∀ (r : BitVec 64) (m' : Mem 64), (r = 0 ∨ r = 1) →
          (r = 1 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) →
          ((Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
            R_mem) m' → Q (r, ()) m' := rfl

end KeyDefinitions

/-- Kernel `checkCompile` certificate for `lratBytesFns` on `x64Target` (`maxBound = 2048`). -/
theorem compiled_check :
    checkCompile x64Target x64Layout x64LegalTarget [] [] 0 lratBytesFns lratBytesHints 2048 =
      true :=
  LeanQbe.T.Amd64.LratBytes.compiled_check

/-- Arbitrary-`Host` `FnSpec` for all functions in `lratBytesModule` (`nX = 0`). -/
theorem lrat_bytes_module_fnspec [hh : Host] (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    {f : Fn} (hf : f ∈ lratBytesModule.fns) :
    x64Target.Defined hh f.name ∧
      x64Target.FnSpec hh f.name (lratBytesEnv f.name f.as f.rs) (compiled.bound f.name) 0 :=
  LeanQbe.T.Amd64.LratBytes.lrat_bytes_module_fnspec k₀ hc hu hf

/-- Arbitrary-`Host` LRAT correctness + callee-saved & heap framing (`parseDimacs` boundary). -/
theorem lrat_check_bytes_x64_correct [hh : Host] (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr prf_ptr work_ptr : BitVec 64) (cnfBytes prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 cnfBytes.length)
    (hrdx : s.regs.get64 .rdx = prf_ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 prfBytes.length)
    (hr8 : s.regs.get64 .r8 = work_ptr)
    (hr9 : s.regs.get64 .r9 = BitVec.ofNat 64 work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "lrat_check_bytes"))
          (compiled.bound "lrat_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (st.data.regs.get64 .rax = 0 ∨ st.data.regs.get64 .rax = 1) ∧
        (st.data.regs.get64 .rax = 1 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15],
          st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.dmem =⋆
          (Eq (cnfBytes.At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "lrat_check_bytes"))
            (compiled.bound "lrat_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Amd64.LratBytes.lrat_check_bytes_x64_correct k₀ hc hu cnf_ptr prf_ptr work_ptr
    cnfBytes prfBytes work_len hcnf hprf hwork s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Parser-free arbitrary-`Host` UNSAT corollary (`ValidDimacsCnf cnf` + `encodeDimacs cnf`). -/
theorem lrat_check_bytes_x64_unsat [hh : Host] (k₀ : Nat)
    (hc : compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf : CNF Nat) (hvalid : ValidDimacsCnf cnf)
    (cnf_ptr prf_ptr work_ptr : BitVec 64) (prfBytes : List UInt8) (work_len : Nat)
    (hcnf : cnf_ptr.toNat + (encodeDimacs cnf).length < 2 ^ 64)
    (hprf : prf_ptr.toNat + prfBytes.length < 2 ^ 64)
    (hwork : work_ptr.toNat + work_len < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hrdi : s.regs.get64 .rdi = cnf_ptr)
    (hrsi : s.regs.get64 .rsi = BitVec.ofNat 64 (encodeDimacs cnf).length)
    (hrdx : s.regs.get64 .rdx = prf_ptr)
    (hrcx : s.regs.get64 .rcx = BitVec.ofNat 64 prfBytes.length)
    (hr8 : s.regs.get64 .r8 = work_ptr)
    (hr9 : s.regs.get64 .r9 = BitVec.ofNat 64 work_len)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆
      (Eq ((encodeDimacs cnf).At cnf_ptr) ⋆ Eq (prfBytes.At prf_ptr) ⋆ region work_ptr work_len) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (compiled.bound "lrat_check_bytes"))
          (compiled.bound "lrat_check_bytes") ⋆
        cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧ (st.data.regs.get64 .rax = 0 ∨ st.data.regs.get64 .rax = 1) ∧
        (st.data.regs.get64 .rax = 1 → cnf.Unsat))
      ⟨s, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Amd64.LratBytes.lrat_check_bytes_x64_unsat k₀ hc hu cnf hvalid cnf_ptr prf_ptr
    work_ptr prfBytes work_len hcnf hprf hwork s ra R hrdi hrsi hrdx hrcx hr8 hr9 hsp hmem

/-- Unconditional concrete accepting execution on `compiled.host` (`%rax = 1` + `Unsat`). -/
theorem lrat_check_bytes_x64_accepts :
    letI : Host := compiled.host
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 1 ∧ nvBytesCnf.Unsat)
      ⟨lratBytesAcceptState0, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Amd64.LratBytes.lrat_check_bytes_x64_accepts

/-- Unconditional concrete rejecting execution on `compiled.host` (`%rax = 0`). -/
theorem lrat_check_bytes_x64_rejects :
    letI : Host := compiled.host
    Eventually (step1 Host.exe)
      (fun st => st.pc = 0x1234 ∧ st.data.regs.get64 .rax = 0)
      ⟨lratBytesRejectState0, Labels.label! "lrat_check_bytes"⟩ :=
  LeanQbe.T.Amd64.LratBytes.lrat_check_bytes_x64_rejects

end

/-- info: 'LeanQbe.Claims.X64.Lrat.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.Lrat.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.Lrat.ValidDimacsCnf_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.ValidDimacsCnf_def
/-- info: 'LeanQbe.Claims.X64.Lrat.lratBytesEnv_entry_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lratBytesEnv_entry_def
/-- info: 'LeanQbe.Claims.X64.Lrat.lratCheckBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lratCheckBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.Lrat.compiled_check' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.compiled_check
/-- info: 'LeanQbe.Claims.X64.Lrat.lrat_bytes_module_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lrat_bytes_module_fnspec
/-- info: 'LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_correct
/-- info: 'LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_unsat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_unsat
/-- info: 'LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_accepts' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_accepts
/-- info: 'LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_rejects' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Lrat.lrat_check_bytes_x64_rejects

end LeanQbe.Claims.X64.Lrat
