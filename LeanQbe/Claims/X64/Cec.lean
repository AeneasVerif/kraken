module

public import LeanQbe.T.Amd64.CecCert
public import LeanQbe.T.Amd64.CecCertKitten
public import LeanQbe.T.Amd64.CecNvTier2

/-!
# CEC v2 SAT-Only Kitten+Kissat Certificate on x86-64 (`LeanQbe/Claims/X64/Cec.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`cecCert := KLinked.kbCoreCert.append Cec.Build.Amd64.Core.cecCoreLC` (`556` fns = `454` Kissat +
`63` Bitblast Core + `39` CEC Core, `0` externs, `0` exits, `0` `ModuleOk` hypotheses).

## Plain-English Claim
1. `cec_x64_legalSigAll`, `cec_x64_bound_le` (`≤ 4096` B), `cec_x64_bound_eq` (`2072` B),
   `cec_x64_bounds_le`, & `cec_x64_emit_eq`: Kernel legality, stack bounds, and `compileModule`
   directive emission equality tying computable `EmitData.{fns, hints}` directly to `cecCert`.
2. `cec_x64_fnSpec`, `cec_x64_accept_sound`, & `cec_x64_cex_sound`: For any `[hh : Host]`
   embedding `cecCert.code` with `LabelsUnique`, `"cec_check_bytes"` satisfies `cecCheckBytesSpec`,
   frames callee-saved regs / `rsp + 8` / three-buffer heap, proves `MiterEquiv` whenever
   `%rax = 20#64`, and proves `MiterNonEquiv` whenever `%rax = 10#64` (for arbitrary `hintsBs`).
3. `cec_x64_nv_accept_run`, `cec_x64_nv_cex_run`, `cec_x64_nv_kitten_run`, &
   `cec_x64_nv_tier2_kissat_run`: Unconditional concrete-host runs on `cecCert.host` returning
   `%rax = 20#64` on `nvProbBs` (`MiterEquiv`), `%rax = 10#64` on `nvBadProbBs` + `nvCexHintsBs`
   (`MiterNonEquiv`), `%rax = 20#64` on `nvKProbBs` (`2`-PI/`2`-gate, Tier-1 Kitten +
   `nvKittenEvidence`), and `%rax = 20#64` on `xor6` (`cecTier2ProbBs`, `560,000` B workspace,
   `tick_lim = 1` → Kitten timeout → Tier-2 Kissat + `cecTier2PostMem`).

## Trusted Definitions (TCB)
* `Aig`, `Aig.evalLit`, `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `parseCecProb`,
  `bytesMem`, `cecCheckBytesSpec`, `Linked.{cecMod, cecCert}`, `EmitData.{fns, hints}`,
  `x64Target`, `x64Init`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken directive scope (`step1`, not `stepB`)**: Machine-byte ELF/JIT assembly and
  native decoding live in `Claims/X64/AsmV2.lean` / `ByteSem.lean`, not proved separately here.
* **SAT-only (`0` ARiSCA cut-cone) & SAT completeness**: Bundled ARiSCA cut-cone verification
  lives in `Claims/X64/CecHybrid.lean`. Concrete NV runs cover Tier-0 accept (`20#64`), `CEX_PI`
  (`10#64`), Tier-1 Kitten (`cec_x64_nv_kitten_run`), and Tier-2 Kissat fallback
  (`cec_x64_nv_tier2_kissat_run` on `xor6`); SAT-solver completeness is not claimed.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Cec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Amd64.CecCert
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.FullNv LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.NvTier2
open LeanQbe.T.Examples.Cec.Build.Amd64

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

/-- Combinational equivalence of a dual-output AIG miter under every primary-input valuation `ρ`. -/
public theorem MiterEquiv_def (m : CecMiter) :
    MiterEquiv m ↔
      ∀ ρ : Nat → Bool, ∀ p ∈ m.outs, m.orig.evalLit ρ p.1 = m.orig.evalLit ρ p.2 := Iff.rfl

/-- Combinational non-equivalence: existence of a distinguishing primary-input assignment `ρ`. -/
public theorem MiterNonEquiv_def (m : CecMiter) :
    MiterNonEquiv m ↔ ∃ ρ : Nat → Bool, MiterCounterexample m ρ := Iff.rfl

/-- Top-level two-buffer `cec_check_bytes` contract (`cecCheckBytesSpec`). -/
public theorem cecCheckBytesSpec_def
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    cecCheckBytesSpec (probPtr, probLen, hintsPtr, hintsLen, workPtr, workCap, ()) m Q X ↔
      ∃ (probBs hintsBs workBs : List UInt8) (R : Mem 64 → Prop),
        probBs.length = probLen.toNat ∧ hintsBs.length = hintsLen.toNat ∧
        workBs.length = workCap.toNat ∧
        (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ R) m ∧
        ∀ (res : BitVec 64) (workBs' : List UInt8) m',
          workBs'.length = workCap.toNat →
          (res = cecAccept64 ∨ res = cecSat64 ∨ res = cecReject64) →
          (res = cecAccept64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) →
          (res = cecSat64 → ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) →
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆
            bytesMem workPtr workBs' ⋆ R) m' → Q (res, ()) m' := Iff.rfl
end KeyDefinitions

/-- Signature legality for `556`-fn `Linked.cecMod` under `x64LegalTarget`. -/
theorem cec_x64_legalSigAll : LegalSigAll x64LegalTarget Linked.cecMod.fns :=
  LeanQbe.T.Amd64.CecCert.cec_x64_legalSigAll
/-- Stack bound (`≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_le : Linked.cecCert.bound "cec_check_bytes" ≤ 4096 :=
  LeanQbe.T.Amd64.CecCert.cec_x64_bound_le
/-- Exact stack bound (`2072` B, `≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_bound_eq : Linked.cecCert.bound "cec_check_bytes" = 2072 :=
  LeanQbe.T.Amd64.CecCert.cec_x64_bound_eq
/-- Whole-module stack bound check (`≤ 4096` B across all `556` functions). -/
theorem cec_x64_bounds_le : Linked.cecCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  LeanQbe.T.Amd64.CecCert.cec_x64_bounds_le
/-- Kernel `compileModule` equality tying `EmitData.{fns, hints}` to `Linked.cecCert`. -/
theorem cec_x64_emit_eq :
    compileModule x64Isa x64LegalTarget x64Target.frame.raBytes [] [] 0
        EmitData.fns EmitData.hints = Except.ok (Linked.cecCert.code, Linked.cecCert.bounds) :=
  LeanQbe.T.Amd64.CecCert.cec_x64_emit_eq
/-- Arbitrary-`Host` `Defined` + `FnSpec` for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_x64_fnSpec [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) : x64Target.Defined hh "cec_check_bytes" ∧
      x64Target.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (Linked.cecCert.bound "cec_check_bytes") 0 :=
  LeanQbe.T.Amd64.CecCert.cec_x64_fnSpec k₀ hc hu

/-- Arbitrary-`Host` SysV x64 accept soundness (`%rax = 20#64 → MiterEquiv`) + framing. -/
theorem cec_x64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64) (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat) (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr) (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes"⟩ :=
  LeanQbe.T.Amd64.CecCert.cec_x64_accept_sound k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr
    workCap probBs hintsBs workBs m Rm R s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp
    hmem

/-- Arbitrary-`Host` SysV x64 CEX soundness (`%rax = 10#64 → MiterNonEquiv`) + framing. -/
theorem cec_x64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64) (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat) (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hrdi : s.regs.get64 .rdi = probPtr) (hrsi : s.regs.get64 .rsi = probLen)
    (hrdx : s.regs.get64 .rdx = hintsPtr) (hrcx : s.regs.get64 .rcx = hintsLen)
    (hr8 : s.regs.get64 .r8 = workPtr) (hr9 : s.regs.get64 .r9 = workCap)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧
        (st.data.regs.get64 .rax = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.get64 .rsp - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes"⟩ :=
  LeanQbe.T.Amd64.CecCert.cec_x64_cex_sound k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr
    workCap probBs hintsBs workBs m Rm R s ra hplen hhlen hwlen hm hrdi hrsi hrdx hrcx hr8 hr9 hsp
    hmem

/-- Unconditional concrete-host x64 accept execution (`%rax = 20#64`) on `Linked.cecCert.host`. -/
theorem cec_x64_nv_accept_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Amd64.CecCert.cec_x64_nv_accept_run

/-- Unconditional concrete-host x86-64 CEX execution (`%rax = 10#64`) on `Linked.cecCert.host`. -/
theorem cec_x64_nv_cex_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 10#64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Amd64.CecCert.cec_x64_nv_cex_run

/-- Unconditional concrete-host x86-64 Tier-1 Kitten execution (`%rax = 20#64`, `MiterEquiv`,
`nvKittenEvidence m'`) on `Linked.cecCert.host` for `nvKProbBs` (`2`-PI / `2`-gate miter). -/
theorem cec_x64_nv_kitten_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, nvKittenEvidence m' ∧
          (st.data.dmem =⋆
            Eq m' ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes" + 8) ⋆
            emp))
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes") nvKSlabBytes args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Amd64.CecCertKitten.cec_x64_nv_kitten_run

/-- Unconditional concrete-host x86-64 Tier-2 Kissat execution (`%rax = 20#64`, `MiterEquiv`,
`cecTier2PostMem m'`) on `Linked.cecCert.host` for `xor6` (`cecTier2ProbBs`, `560,000` B work,
`tick_lim = 1` forcing Kitten timeout → `cec_cone_refute_kissat` → `kissat_solve_bytes`). -/
theorem cec_x64_nv_tier2_kissat_run :
    Eventually (x64Target.mach.step Linked.cecCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, cecTier2PostMem m' ∧
          (x64Target.mach.mem (x64Target.mach.data st) =⋆
            Eq m' ⋆
            x64Target.Exit x64Init.sp0 (Linked.cecCert.bound "cec_check_bytes") ⋆
            emp))
      (x64Target.mach.mkState
        (x64Init.initState (Linked.cecCert.bound "cec_check_bytes")
          cecTier2SlabBytes cecTier2Args)
        (x64Target.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Amd64.CecNvTier2.cec_x64_nv_tier2_kissat_run
end

/-- info: 'LeanQbe.Claims.X64.Cec.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.Cec.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.Cec.MiterEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.MiterEquiv_def
/-- info: 'LeanQbe.Claims.X64.Cec.MiterNonEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.MiterNonEquiv_def
/-- info: 'LeanQbe.Claims.X64.Cec.cecCheckBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cecCheckBytesSpec_def
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_legalSigAll
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_bound_le
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_bound_eq
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_bounds_le
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_emit_eq
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_fnSpec
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_accept_sound
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_cex_sound
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_nv_accept_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_nv_accept_run
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_nv_cex_run
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_nv_kitten_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_nv_kitten_run
/-- info: 'LeanQbe.Claims.X64.Cec.cec_x64_nv_tier2_kissat_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.Cec.cec_x64_nv_tier2_kissat_run
end LeanQbe.Claims.X64.Cec
