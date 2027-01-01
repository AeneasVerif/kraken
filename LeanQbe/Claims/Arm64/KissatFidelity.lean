module

public import LeanQbe.T.Arm64.KissatFidelity
public import LeanQbe.T.Arm64.KissatPlainMode

/-!
# Kissat 4.0.4 Dual SAT+UNSAT Soundness on AAPCS64 (`Claims/Arm64/KissatFidelity.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic; dual SAT+UNSAT).

## Plain-English Claim
1. `entry_bound` & `module_fnspec`: All `454` functions in `Src.Full.kissatModule` compile into
   `fullCert` (`entry stack = 1664 B`), satisfying `armTarget.Defined` and `armTarget.FnSpec` on
   any AArch64 `Host` embedding `fullCert.code`.
2. `solve_bytes_unsat_arm64` & `unsat_correct`: Executing `kissat_solve_bytes` (`X0..X4`) returns
   `X0 ∈ {0, 10, 20}`, restores `X19..X29`/`SP` and disjoint memory: `X0 = 20#64 → ∃ cnf,
   parseDimacs cnfBytes = some cnf ∧ cnf.Unsat` AND `X0 = 10#64 → ∃ cnf α, parseDimacs cnfBytes =
   some cnf ∧ cnf.Sat α`.
3. Concrete `fullCert.host` non-vacuity runs and ELF `.text` provenance live in
   `Claims/Arm64/KissatFidelityNv.lean`.

## Trusted Definitions (TCB)
* DIMACS parser & CNF semantics (`parseDimacs`, `Std.Sat.CNF.{Unsat,Sat}`).
* Kraken AArch64 operational semantics (`Host`, `step1`, `Host.exe`, `MachineData`, `Mem 64`).

## Explicit Non-Claims / Known Gaps
* **Partial (non-complete) solver**: `X0 = 0#64` (unknown/out-of-fuel) has no completeness claim;
  soundness covers both `20#64` (UNSAT) and `10#64` (SAT via verified `kissat_check_model`).
* **Kraken assembly-level (`step1`), NOT byte-level machine code**: Targets `fullCert.code`
  directives (`run_*` fix `fullCert.host`).
* Standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via `#guard_msgs`.
-/

set_option autoImplicit false
namespace LeanQbe.Claims.Arm64.KissatFidelity

open Std.Internal.Sat Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples.Kissat
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Examples.Kissat.Ref LeanQbe.T.Examples.Kissat.Src.Full
open LeanQbe.T.Examples.Kissat.Proofs.Full LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Lib LeanQbe.T.Examples.Kissat.Spec.Solver
open LeanQbe.T.Examples.Kissat.Build.Arm64.Full
open LeanQbe.T.Examples.Kissat.Build.Common.CertParamCommon
open LeanQbe.T.Examples.Kissat.Src.PlainMode LeanQbe.T.Examples.Kissat.Build.Arm64.PlainMode
open LeanQbe.T.Examples.Kissat.Proofs.PlainMode LeanQbe.T.Examples.Kissat.Spec.Config
open LeanQbe.T.Examples.Kissat.Spec.PlainMode

public section
section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) := Iff.rfl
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
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl
/-- `armTarget.Exit` denotes the `n`-byte AAPCS64 stack region `[sp - n, sp)`. -/
public theorem armExit_def (sp : BitVec 64) (n : Nat) :
    armTarget.Exit sp n = region (sp - BitVec.ofNat 64 n) (n + armTarget.frame.raBytes) := rfl
/-- `fullEnv` is the canonical `454`-function Kissat 4.0.4 specification table. -/
public theorem fullEnv_def : fullEnv = Env.ofTable fullSpecs := rfl
/-- Kissat entry postcondition (`SolveBytesPost`): returns `{0, 10, 20}`, `20#64 → Unsat`, NV. -/
public theorem SolveBytesPost_def (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel : BitVec 64) (wlen : Nat) (r : BitVec 64) :
    SolveBytesPost cnfBytes cnf_ptr work_ptr fuel wlen r ↔
      (r = 0#64 ∨ r = 10#64 ∨ r = 20#64) ∧
      (r = 20#64 → ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
      (UnitUnsatForced cnfBytes cnf_ptr work_ptr fuel wlen → r = 20#64) := Iff.rfl
/-- Top-level `kissat_solve_bytes` contract (`Solver.solveBytesSpec`). -/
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
/-- Upstream Kissat 4.0.4 `set_plain_options` (`--plain`): disables 12 flags, sets `stable = 2`. -/
public theorem PlainOptions13Ok_def (w : BitVec 64) :
    PlainOptions13Ok w ↔ (∀ f ∈ plainDisabledFlags, cfgHasFlag w f = false) ∧
      cfgStableVal w = cfgStablePlainVal ∧
      (∀ f ∈ plainRetainedCoreFlags, cfgHasFlag w f = true) := Iff.rfl
/-- `cfgIdPlain` (`1#64`) selects `cfgPlain`, which satisfies `PlainOptions13Ok`. -/
public theorem plain_preset_13_options :
    cfgOfId? cfgIdPlain = some cfgPlain ∧ PlainOptions13Ok cfgPlain :=
  ⟨cfgOfId_plain, plainOptions13Ok_cfgPlain⟩
/-- Dual SAT+UNSAT postcondition for `kissat_solve_bytes_cfg` (`cfgIdDefault` & `cfgIdPlain`). -/
public theorem SolveBytesCfgPostDual_def (cnfBytes : List UInt8)
    (cnf_ptr work_ptr fuel cfg_id : BitVec 64) (wlen : Nat) (r : BitVec 64) :
    SolveBytesCfgPostDual cnfBytes cnf_ptr work_ptr fuel cfg_id wlen r ↔
      ((cfg_id = cfgIdDefault ∨ cfg_id = cfgIdPlain) →
        SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r) ∧
      (cfg_id = cfgIdPlain → ∃ w, cfgOfId? cfg_id = some w ∧ PlainOptions13Ok w ∧
        SolveBytesPostDual cnfBytes cnf_ptr work_ptr fuel wlen r) ∧
      (cfg_id ≠ cfgIdDefault → cfg_id ≠ cfgIdPlain → r = 0#64) := Iff.rfl
/-- `fullCfgEnv` is the canonical `462`-function Kissat + `Config` + `--plain` spec table. -/
public theorem fullCfgEnv_def : fullCfgEnv = Env.ofTable fullCfgSpecs := rfl
end KeyDefinitions
/-- Exact AAPCS64 Arm64 stack bound (`1664` bytes) for `"kissat_solve_bytes"`. -/
theorem entry_bound : fullCert.bound "kissat_solve_bytes" = 1664 :=
  LeanQbe.T.Arm64.KissatFidelity.entry_bound
/-- Whole-module AArch64 `Defined` + `FnSpec` for all functions in `Src.Full.kissatModule`. -/
theorem module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (fullEnv f.name f.as f.rs) (fullCert.bound f.name) 0 :=
  LeanQbe.T.Arm64.KissatFidelity.module_fnspec k₀ hc hu hf
/-- Unconditional arbitrary-host AArch64 dual SAT+UNSAT soundness + framing (`XPost := False`). -/
theorem solve_bytes_unsat_arm64 [hh : Host] (k₀ : Nat) (hc : fullCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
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
        (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
        (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
          BitVec.ofNat 64 (fullCert.bound "kissat_solve_bytes"))
          (fullCert.bound "kissat_solve_bytes") ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatFidelity.solve_bytes_unsat_arm64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem
/-- Concise arbitrary-host dual SAT+UNSAT soundness (`20 → Unsat`, `10 → ∃ cnf α, Sat`). -/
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
        (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ cnf, parseDimacs cnfBytes = some cnf ∧ cnf.Unsat) ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes"⟩ :=
  LeanQbe.T.Arm64.KissatFidelity.unsat_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem
/-- Exact AAPCS64 Arm64 stack bound (`1536` B) of `fullCfgCert` for `"kissat_solve_bytes_plain"`. -/
theorem plain_stack_bound : fullCfgCert.bound "kissat_solve_bytes_plain" = 1536 :=
  LeanQbe.T.Arm64.KissatPlainMode.plain_stack_bound
/-- Exact AAPCS64 Arm64 stack bound (`1680` B) of `fullCfgCert` for `"kissat_solve_bytes_cfg"`. -/
theorem cfg_stack_bound : fullCfgCert.bound "kissat_solve_bytes_cfg" = 1680 :=
  LeanQbe.T.Arm64.KissatPlainMode.cfg_stack_bound
/-- Whole-module AArch64 `Defined` + `FnSpec` for all `462` functions in `kissatCfgModule`. -/
theorem cfg_module_fnspec [hh : Host] (k₀ : Nat) (hc : fullCfgCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) {f : Fn} (hf : f ∈ kissatCfgModule.fns) :
    armTarget.Defined hh f.name ∧
      armTarget.FnSpec hh f.name (fullCfgEnv f.name f.as f.rs) (fullCfgCert.bound f.name) 0 :=
  LeanQbe.T.Arm64.KissatPlainMode.cfg_module_fnspec k₀ hc hu hf
/-- Arbitrary-`Host` AAPCS64 Arm64 `--plain` dual SAT+UNSAT soundness + framing (`1536` B). -/
theorem solve_bytes_plain_arm64 [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr) (hra : s.regs.X30 = ra.toUInt64)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr) (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
        (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe) (fun t => t.pc = ra ∧ ((t.data.regs.getXReg .X0).toBitVec = 0#64 ∨
      (t.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (t.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((t.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ c, parseDimacs cnfBytes = some c ∧ c.Unsat) ∧
      ((t.data.regs.getXReg .X0).toBitVec = 10#64 →
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        t.data.regs.getXReg r = s.regs.getXReg r) ∧ t.data.regs.SP = s.regs.SP ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
        (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ R) t.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes_plain"⟩ :=
  LeanQbe.T.Arm64.KissatPlainMode.solve_bytes_plain_arm64 k₀ hc hu cnf_ptr work_ptr fuel cnfBytes
    wlen hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem
/-- Concise arbitrary-host AAPCS64 Arm64 `--plain` dual SAT+UNSAT soundness corollary. -/
theorem plain_unsat_correct [hh : Host] (k₀ : Nat) (hc : fullCfgCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8)
    (wlen : Nat) (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64)
    (hwfit : work_ptr.toNat + wlen < 2 ^ 64) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr) (hra : s.regs.X30 = ra.toUInt64)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr) (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_plain"))
      (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe) (fun t => t.pc = ra ∧ ((t.data.regs.getXReg .X0).toBitVec = 0#64 ∨
      (t.data.regs.getXReg .X0).toBitVec = 10#64 ∨ (t.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((t.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ c, parseDimacs cnfBytes = some c ∧ c.Unsat) ∧
      ((t.data.regs.getXReg .X0).toBitVec = 10#64 →
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α))
      ⟨s, Labels.label! "kissat_solve_bytes_plain"⟩ :=
  LeanQbe.T.Arm64.KissatPlainMode.plain_unsat_correct k₀ hc hu cnf_ptr work_ptr fuel cnfBytes wlen
    hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hra hsp hmem
/-- AAPCS64 Arm64 `"kissat_solve_bytes_cfg"` with `X5 = cfgIdPlain` (`PlainOptions13Ok` + dual). -/
theorem solve_bytes_cfg_plain_arm64 [hh : Host] (k₀ : Nat)
    (hc : fullCfgCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (cnf_ptr work_ptr fuel : BitVec 64) (cnfBytes : List UInt8) (wlen : Nat)
    (hcfit : cnf_ptr.toNat + cnfBytes.length < 2 ^ 64) (hwfit : work_ptr.toNat + wlen < 2 ^ 64)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hx0 : (s.regs.getXReg .X0).toBitVec = cnf_ptr) (hra : s.regs.X30 = ra.toUInt64)
    (hx1 : (s.regs.getXReg .X1).toBitVec = BitVec.ofNat 64 cnfBytes.length)
    (hx2 : (s.regs.getXReg .X2).toBitVec = work_ptr) (hx4 : (s.regs.getXReg .X4).toBitVec = fuel)
    (hx3 : (s.regs.getXReg .X3).toBitVec = BitVec.ofNat 64 wlen) (hsp : s.regs.SP.toNat % 16 = 0)
    (hx5 : (s.regs.getXReg .X5).toBitVec = cfgIdPlain)
    (hmem : (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_cfg"))
        (fullCfgCert.bound "kissat_solve_bytes_cfg") ⋆ R) s.dmem) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∃ w, cfgOfId? cfgIdPlain = some w ∧ PlainOptions13Ok w) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 0#64 ∨ (st.data.regs.getXReg .X0).toBitVec = 10#64 ∨
        (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 20#64 → ∃ c, parseDimacs cnfBytes = some c ∧ c.Unsat) ∧
      ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
        ∃ cnf α, parseDimacs cnfBytes = some cnf ∧ cnf.Sat α) ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (bytes cnf_ptr cnfBytes ⋆ region work_ptr wlen ⋆ region (s.regs.SP.toBitVec -
        BitVec.ofNat 64 (fullCfgCert.bound "kissat_solve_bytes_cfg"))
        (fullCfgCert.bound "kissat_solve_bytes_cfg") ⋆ R) st.data.dmem)
      ⟨s, Labels.label! "kissat_solve_bytes_cfg"⟩ :=
  LeanQbe.T.Arm64.KissatPlainMode.solve_bytes_cfg_plain_arm64 k₀ hc hu cnf_ptr work_ptr fuel
    cnfBytes wlen hcfit hwfit s ra R hx0 hx1 hx2 hx3 hx4 hx5 hra hsp hmem
/-- Concrete `fullCfgCert.host` AAPCS64 Arm64 UNSAT execution in `--plain` mode. -/
theorem run_plain_unsat :
    Eventually (armTarget.mach.step fullCfgCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' => nvM6UnsatCnf.Unsat ∧
            (bytes nvM6CnfPtr nvM6UnsatBytes ⋆ region nvM6UnsatWorkPtr m6NvWorkLen ⋆ emp) m') ⋆
          armTarget.Exit armInit.sp0 (fullCfgCert.bound "kissat_solve_bytes_plain") ⋆ emp))
      (armTarget.mach.mkState (armInit.initState (as := [i64, i64, i64, i64, i64])
        (fullCfgCert.bound "kissat_solve_bytes_plain") (m6NvPayload nvM6UnsatBytes)
        (nvM6CnfPtr, BitVec.ofNat 64 nvM6UnsatBytes.length,
          nvM6UnsatWorkPtr, BitVec.ofNat 64 m6NvWorkLen, 16#64, ()))
        (armTarget.mach.labelAddr fullCfgCert.host "kissat_solve_bytes_plain")) :=
  LeanQbe.T.Arm64.KissatPlainMode.run_plain_unsat

end
example : kissatModule.externs = [] := kissatModule_noExterns
example : kissatModule.exits = [] := kissatModule_noExit

/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.armFnSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms armFnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.armExit_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms armExit_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullEnv_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.SolveBytesPost_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPost_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solveBytesSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_entry_of_solveBytesSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullEnv_entry_of_solveBytesSpec
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.SolveBytesPostDual_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesPostDual_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solveBytesDualSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solveBytesDualSpec_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fullEnv_entry_of_solveBytesDualSpec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullEnv_entry_of_solveBytesDualSpec
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.entry_bound'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms entry_bound
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.module_fnspec'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms module_fnspec
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solve_bytes_unsat_arm64'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solve_bytes_unsat_arm64
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.unsat_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms unsat_correct
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.PlainOptions13Ok_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms PlainOptions13Ok_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.plain_preset_13_options' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms plain_preset_13_options
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.SolveBytesCfgPostDual_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms SolveBytesCfgPostDual_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.fullCfgEnv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms fullCfgEnv_def
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.plain_stack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms plain_stack_bound
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.cfg_stack_bound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cfg_stack_bound
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.cfg_module_fnspec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms cfg_module_fnspec
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solve_bytes_plain_arm64' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solve_bytes_plain_arm64
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.plain_unsat_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms plain_unsat_correct
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.solve_bytes_cfg_plain_arm64' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms solve_bytes_cfg_plain_arm64
/-- info: 'LeanQbe.Claims.Arm64.KissatFidelity.run_plain_unsat' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in #print axioms run_plain_unsat
end LeanQbe.Claims.Arm64.KissatFidelity
