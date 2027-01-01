module

public import LeanQbe.T.Arm64.CecCert
public import LeanQbe.T.Arm64.CecCertKitten
public import LeanQbe.T.Arm64.CecNvTier2

/-!
# CEC v2 SAT-Only Kitten+Kissat Certificate on AAPCS64 Arm64 (`LeanQbe/Claims/Arm64/Cec.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`cecCert := KLinked.kbCoreCert.append Cec.Build.Arm64.Core.cecCoreLC` (`520` fns = `418` Kissat +
`63` Bitblast Core + `39` CEC Core, `0` externs, `0` exits, `0` `ModuleOk` hypotheses).

## Plain-English Claim
1. `cec_arm64_legalSigAll`, `cec_arm64_bound_le` (`≤ 4096` B), `cec_arm64_bound_eq` (`1968` B),
   `cec_arm64_bounds_le`, & `cec_arm64_emit_eq`: Kernel legality, stack bounds, and `compileModule`
   directive emission equality tying computable `EmitData.{fns, hints}` directly to `cecCert`.
2. `cec_arm64_fnSpec`, `cec_arm64_accept_sound`, & `cec_arm64_cex_sound`: For any `[hh : Host]`
   embedding `cecCert.code` with `LabelsUnique`, `"cec_check_bytes"` satisfies `cecCheckBytesSpec`,
   frames callee-saved `X19..X29` / `SP` / three-buffer heap, proves `MiterEquiv` whenever
   `X0 = 20#64`, and proves `MiterNonEquiv` whenever `X0 = 10#64` (for arbitrary `hintsBs`).
3. `cec_arm64_nv_accept_run`, `cec_arm64_nv_cex_run`, `cec_arm64_nv_kitten_run`, &
   `cec_arm64_nv_tier2_kissat_run`: Unconditional concrete-host runs on `cecCert.host` returning
   `X0 = 20#64` on `nvProbBs` (`MiterEquiv`), `X0 = 10#64` on `nvBadProbBs` + `nvCexHintsBs`
   (`MiterNonEquiv`), `X0 = 20#64` on `nvKProbBs` (`2`-PI/`2`-gate, Tier-1 Kitten +
   `nvKittenEvidence`), and `X0 = 20#64` on `xor6` (`cecTier2ProbBs`, `560,000` B workspace,
   `tick_lim = 1` → Kitten timeout → Tier-2 Kissat + `cecTier2PostMem`).

## Trusted Definitions (TCB)
* `Aig`, `Aig.evalLit`, `CecMiter`, `MiterEquiv`, `MiterNonEquiv`, `CecProb`, `parseCecProb`,
  `bytesMem`, `cecCheckBytesSpec`, `Linked.{cecMod, cecCert}`, `EmitData.{fns, hints}`,
  `armTarget`, `armInit`, `Host`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken directive scope (`step1`, not `stepB`)**: Machine-byte ELF/JIT assembly and
  native decoding live in `Claims/Arm64/AsmV2.lean` / `ByteSem.lean`, not proved separately here.
* **SAT-only (`0` ARiSCA cut-cone) & SAT completeness**: Bundled ARiSCA cut-cone verification
  lives in `Claims/Arm64/CecHybrid.lean`. Concrete NV runs cover Tier-0 accept (`20#64`), `CEX_PI`
  (`10#64`), Tier-1 Kitten (`cec_arm64_nv_kitten_run`), and Tier-2 Kissat fallback
  (`cec_arm64_nv_tier2_kissat_run` on `xor6`); SAT-solver completeness is not claimed.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) via `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Cec

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Arm64.CecCert
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Examples.Cec.Ref LeanQbe.T.Examples.Cec.Spec LeanQbe.T.Examples.Cec.Spec.Driver
open LeanQbe.T.Examples.Cec.Proofs.FullNv LeanQbe.T.Examples.Cec.Proofs.FullNvKitten
open LeanQbe.T.Examples.Cec.NvTier2
open LeanQbe.T.Examples.Cec.Build.Arm64

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- `armTarget.FnSpec h sym spec n nX`: AAPCS64 execution satisfies `spec` on valid entry states
with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem armTarget_FnSpec_def (h : Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
    armTarget.FnSpec h sym spec n nX ↔
      ∀ (args : Tup Val as) (m : Mem 64) (Q : Post bs) (X : XPost), spec args m Q X →
      ∀ (s : armTarget.mach.MData) (ra : armTarget.mach.Addr) (R : Mem 64 → Prop),
        armTarget.ArgsIn args s → armTarget.frameSpec.raReg s ra →
        armTarget.frameSpec.spEntry (armTarget.mach.getGpr s armTarget.frame.sp) →
        (armTarget.mach.mem s =⋆ Eq m ⋆
          armTarget.Entry (armTarget.mach.getGpr s armTarget.frame.sp) ra n ⋆ R) →
        Eventually (armTarget.mach.step h) (fun st =>
          (armTarget.mach.pc st = ra ∧ ∃ (rets : Tup Val bs) (m' : Mem 64), Q rets m' ∧
            armTarget.RetsIn rets (armTarget.mach.data st) ∧
            armTarget.Restored s (armTarget.mach.data st) ∧
            (armTarget.mach.mem (armTarget.mach.data st) =⋆
              Eq m' ⋆ armTarget.Exit (armTarget.mach.getGpr s armTarget.frame.sp) n ⋆ R)) ∨
          (∃ (sym' : Sym) (cs : List Ty) (xs : Tup Val cs) (m' : Mem 64),
            X sym' cs xs m' ∧ armTarget.Defined h sym' ∧
            armTarget.mach.pc st = armTarget.mach.labelAddr h sym' ∧
            armTarget.ArgsIn xs (armTarget.mach.data st) ∧
            armTarget.frameSpec.spEntry
              (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp) ∧
            ∃ (ra' : armTarget.mach.Addr) (n' : Nat) (F : Mem 64 → Prop), nX ≤ n' ∧
              n' + armTarget.frame.raBytes ≤ 2 ^ 64 ∧
              armTarget.frameSpec.raReg (armTarget.mach.data st) ra' ∧
              (armTarget.mach.mem (armTarget.mach.data st) =⋆ Eq m' ⋆
                armTarget.Entry (armTarget.mach.getGpr (armTarget.mach.data st) armTarget.frame.sp)
                  ra' n' ⋆ F ⋆ R)))
          (armTarget.mach.mkState s (armTarget.mach.labelAddr h sym)) := Iff.rfl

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

/-- Signature legality for `520`-fn `Linked.cecMod` under `armLegalTarget`. -/
theorem cec_arm64_legalSigAll : LegalSigAll armLegalTarget Linked.cecMod.fns :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_legalSigAll
/-- Stack bound (`≤ 4096` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_arm64_bound_le : Linked.cecCert.bound "cec_check_bytes" ≤ 4096 :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_bound_le
/-- Exact stack bound (`1968` B, `≤ 2048` B) for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_arm64_bound_eq : Linked.cecCert.bound "cec_check_bytes" = 1968 :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_bound_eq
/-- Whole-module stack bound check (`≤ 4096` B across all `520` functions). -/
theorem cec_arm64_bounds_le : Linked.cecCert.bounds.all (fun p => Nat.ble p.2 4096) = true :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_bounds_le
/-- Kernel `compileModule` equality tying `EmitData.{fns, hints}` to `Linked.cecCert`. -/
theorem cec_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0
        EmitData.fns EmitData.hints = Except.ok (Linked.cecCert.code, Linked.cecCert.bounds) :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_emit_eq
/-- Arbitrary-`Host` `Defined` + `FnSpec` for `"cec_check_bytes"` in `Linked.cecCert`. -/
theorem cec_arm64_fnSpec [hh : Host] (k₀ : Nat) (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀)
    (hu : Host.LabelsUnique) : armTarget.Defined hh "cec_check_bytes" ∧
      armTarget.FnSpec hh "cec_check_bytes" cecCheckBytesSpec
        (Linked.cecCert.bound "cec_check_bytes") 0 :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_fnSpec k₀ hc hu

/-- Arbitrary-`Host` AAPCS64 Arm64 accept soundness (`X0 = 20#64 → MiterEquiv`) + framing. -/
theorem cec_arm64_accept_sound [hh : Host] (k₀ : Nat)
    (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64) (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat) (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes"⟩ :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_accept_sound k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr
    workCap probBs hintsBs workBs m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 hra hsp
    hmem

/-- Arbitrary-`Host` AAPCS64 Arm64 CEX soundness (`X0 = 10#64 → MiterNonEquiv`) + framing. -/
theorem cec_arm64_cex_sound [hh : Host] (k₀ : Nat)
    (hc : Linked.cecCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (probPtr probLen hintsPtr hintsLen workPtr workCap : BitVec 64)
    (probBs hintsBs workBs : List UInt8) (m : Mem 64) (Rm R : Mem 64 → Prop)
    (s : MachineData) (ra : Int64) (hplen : probBs.length = probLen.toNat)
    (hhlen : hintsBs.length = hintsLen.toNat) (hwlen : workBs.length = workCap.toNat)
    (hm : (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = probPtr)
    (hx1 : (s.regs.getXReg .X1).toBitVec = probLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = hintsPtr)
    (hx3 : (s.regs.getXReg .X3).toBitVec = hintsLen)
    (hx4 : (s.regs.getXReg .X4).toBitVec = workPtr)
    (hx5 : (s.regs.getXReg .X5).toBitVec = workCap)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆
      region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
        (Linked.cecCert.bound "cec_check_bytes") ⋆ R) :
    Eventually (step1 Host.exe)
      (fun st => st.pc = ra ∧
        (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
          st.data.regs.getXReg r = s.regs.getXReg r) ∧
        st.data.regs.SP = s.regs.SP ∧
        ((st.data.regs.getXReg .X0).toBitVec = 10#64 →
          ∃ p : CecProb, parseCecProb probBs = some p ∧ MiterNonEquiv p.toMiter) ∧
        ∃ (workBs' : List UInt8) (m' : Mem 64), workBs'.length = workCap.toNat ∧
          (bytesMem probPtr probBs ⋆ bytesMem hintsPtr hintsBs ⋆ bytesMem workPtr workBs' ⋆ Rm) m' ∧
          (st.data.dmem =⋆ Eq m' ⋆
            region (s.regs.SP.toBitVec - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆ R))
      ⟨s, Labels.label! "cec_check_bytes"⟩ :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_cex_sound k₀ hc hu probPtr probLen hintsPtr hintsLen workPtr
    workCap probBs hintsBs workBs m Rm R s ra hplen hhlen hwlen hm hx0 hx1 hx2 hx3 hx4 hx5 hra hsp
    hmem

/-- Unconditional concrete-host Arm64 accept execution (`X0 = 20#64`) on `Linked.cecCert.host`. -/
theorem cec_arm64_nv_accept_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∃ p : CecProb, parseCecProb nvProbBs = some p ∧ MiterEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes") nvSlabBytes args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_nv_accept_run

/-- Unconditional concrete-host Arm64 CEX execution (`X0 = 10#64`) on `Linked.cecCert.host`. -/
theorem cec_arm64_nv_cex_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvProbPtr, nvProbLen, nvHintsPtr, nvCexHintsLen, nvWorkPtr, nvWorkCap, ())
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 10#64 ∧
        ∃ p : CecProb, parseCecProb nvBadProbBs = some p ∧ MiterNonEquiv p.toMiter)
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes") nvCexSlabBytes args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Arm64.CecCert.cec_arm64_nv_cex_run

/-- Unconditional concrete-host Arm64 Tier-1 Kitten execution (`X0 = 20#64`, `MiterEquiv`,
`nvKittenEvidence m'`) on `Linked.cecCert.host` for `nvKProbBs` (`2`-PI / `2`-gate miter). -/
theorem cec_arm64_nv_kitten_run :
    let args : Tup Val [i64, i64, i64, i64, i64, i64] :=
      (nvKProbPtr, nvKProbLen, nvKHintsPtr, nvKHintsLen, nvKWorkPtr, nvKWorkCap, ())
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb nvKProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, nvKittenEvidence m' ∧
          (st.data.dmem =⋆
            Eq m' ⋆
            region (0x1000#64 - BitVec.ofNat 64 (Linked.cecCert.bound "cec_check_bytes"))
              (Linked.cecCert.bound "cec_check_bytes") ⋆
            emp))
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes") nvKSlabBytes args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Arm64.CecCertKitten.cec_arm64_nv_kitten_run

/-- Unconditional concrete-host AAPCS64 Arm64 Tier-2 Kissat execution (`X0 = 20#64`, `MiterEquiv`,
`cecTier2PostMem m'`) on `Linked.cecCert.host` for `xor6` (`cecTier2ProbBs`, `560,000` B work,
`tick_lim = 1` forcing Kitten timeout → `cec_cone_refute_kissat` → `kissat_solve_bytes`). -/
theorem cec_arm64_nv_tier2_kissat_run :
    Eventually (armTarget.mach.step Linked.cecCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (∃ p : CecProb, parseCecProb cecTier2ProbBs = some p ∧ MiterEquiv p.toMiter) ∧
        ∃ m' : Mem 64, cecTier2PostMem m' ∧
          (armTarget.mach.mem (armTarget.mach.data st) =⋆
            Eq m' ⋆
            armTarget.Exit armInit.sp0 (Linked.cecCert.bound "cec_check_bytes") ⋆
            emp))
      (armTarget.mach.mkState
        (armInit.initState (Linked.cecCert.bound "cec_check_bytes")
          cecTier2SlabBytes cecTier2Args)
        (armTarget.mach.labelAddr Linked.cecCert.host "cec_check_bytes")) :=
  LeanQbe.T.Arm64.CecNvTier2.cec_arm64_nv_tier2_kissat_run
end

/-- info: 'LeanQbe.Claims.Arm64.Cec.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.Cec.armTarget_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.armTarget_FnSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Cec.MiterEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.MiterEquiv_def
/-- info: 'LeanQbe.Claims.Arm64.Cec.MiterNonEquiv_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.MiterNonEquiv_def
/-- info: 'LeanQbe.Claims.Arm64.Cec.cecCheckBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cecCheckBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_legalSigAll' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_legalSigAll
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_bound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_bound_eq
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_bounds_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_bounds_le
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_accept_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_accept_sound
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_cex_sound' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_cex_sound
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_accept_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_accept_run
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_cex_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_cex_run
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_kitten_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_kitten_run
/-- info: 'LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_tier2_kissat_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Cec.cec_arm64_nv_tier2_kissat_run
end LeanQbe.Claims.Arm64.Cec
