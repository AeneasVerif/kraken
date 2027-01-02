module

public import LeanQbe.T.Arm64.BitblastPlanFidelity

/-!
# Bitvector Bitblasting (`kbCert` on AAPCS64 Arm64) (`LeanQbe/Claims/Arm64/Bitblast.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives) for
`kbCert` (`0` `ModuleOk` hypotheses; `baCert` claims live in `Claims/Arm64/BitblastArisca.lean`).

## Plain-English Claim
**Kissat + Bitblast (`kbCert`, landed)**: Composes Kissat with the `64`-fn bitblaster
(`kb_arm64_bound_le`, `kb_arm64_emit_eq`, `kb_arm64_fnSpec`, `kb_arm64_unsat_of_host`,
`kb_arm64_nv_unsat_run`): `X0 = 20#64 → ∀ prog, BVProg.parse progBytes = some prog → prog.Unsat`.

## Trusted Definitions (TCB)
* `BVProg.parse`, `BVLogicalExpr.Unsat`, `bvSolveBytesSpec`, Kraken `Host`, `step1`, `Host.exe`,
  `MachineData`, `Mem 64`.

## Explicit Non-Claims / Known Gaps
* **`kbCert` is UNSAT-only (`step1` directives)**: Proves `X0 = 20#64 → prog.Unsat` at Kraken
  assembly level (not SAT models, not `stepB`); `kb_arm64_nv_unsat_run` runs `BCONST false`.
* **`bv_decide_qbe` trust boundary**: Certifies via `LeanQbe.Attest` over `bvSolveBufUnit`
  (`bvSolveRealArm64`, `≤ std3` + `_native_obs`, zero `_leanqbe.bv_solve.ax`); standalone `.aot`
  omits digest checks; `bv_decide_qbe/c/EmitArm64.lean` passes `bindDefinedGlobalsLocally = true`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.Bitblast

open Std.Tactic.BVDecide Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Examples.Bitblast LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec.Driver
open LeanQbe.T.Examples.Bitblast.Proofs.Full
open LeanQbe.T.Examples.Bitblast.FidelityBridgeLemmas LeanQbe.T.Examples.Bitblast.FidelityPlanBridge
open LeanQbe.T.Examples.Bitblast.Build.Arm64 LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
open LeanQbe.T.Examples.Bitblast.Spec
  (ValidBVP1 bvInitFitsCond u32At nodesOff bvSolveTrivialUnsatCond)

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔
      ∃ k : Nat, (armTarget.mach.prog h)[k]? = some (armTarget.frame.label l) := Iff.rfl

/-- `armTarget.FnSpec h sym spec n nX`: machine execution satisfies `spec` on valid AAPCS64
entry states with `n`-byte stack + frame `R`, returning via `Q` or exiting cleanly via `X`. -/
public theorem armTarget_FnSpec_def (h : _root_.Host) (sym : Sym) {as bs : List Ty}
    (spec : Spec as bs) (n nX : Nat) :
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

/-- `bvSolveBytesSpec`: preserves `(bytes progPtr progBytes ⋆ region workPtr workCap ⋆ R)`,
guarantees `20#64 → ∀ prog, BVProg.parse = some prog → prog.Unsat`, plus trivial-UNSAT. -/
public theorem bvSolveBytesSpec_def (progPtr progLen workPtr workCap fuel : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (X : XPost) :
    bvSolveBytesSpec (progPtr, progLen, workPtr, workCap, fuel, ()) m Q X ↔
      ∃ (progBytes : List UInt8) (R : Mem 64 → Prop), progLen.toNat = progBytes.length ∧
        (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m ∧
        ∀ (r : BitVec 64) (m' : Mem 64),
          (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ R) m' →
          (r = 20#64 → ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) →
          (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel → r = 20#64) →
          Q (r, ()) m' := Iff.rfl

/-- `bvSolveTrivialUnsatCond`: constant-input negated-true root bytecode forcing `ret0 = 20#64`. -/
public theorem bvSolveTrivialUnsatCond_def (progPtr : BitVec 64) (progBytes : List UInt8)
    (workPtr workCap fuel : BitVec 64) :
    bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel ↔
      let pad := (8 - (workPtr.toNat % 8)) % 8
      fuel ≠ 0#64 ∧ progPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧ workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      pad + 128 ≤ workCap.toNat ∧ ValidBVP1 progBytes ∧
      bvInitFitsCond progBytes (workCap.toNat - pad) ∧
      (∀ i < u32At progBytes 3, u32At progBytes (nodesOff (u32At progBytes 2)
        (u32At progBytes 4) + 5 * i) = BVProg.opBConst) ∧
      u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) +
        5 * u32At progBytes 5 + 2) % 2 = 0 := Iff.rfl

end KeyDefinitions

/-- Signature legality for all functions in `KLinked.kbMod` on `armLegalTarget`. -/
theorem kb_arm64_legalSigAll : LegalSigAll armLegalTarget KLinked.kbMod.fns :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_legalSigAll

/-- Entry stack bound guarantee for `"bv_solve_bytes"` in `KLinked.kbCert`. -/
theorem kb_arm64_bound_le : KLinked.kbCert.bound "bv_solve_bytes" ≤ 2048 :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_bound_le

/-- Kernel emission equality tying `KEmitData.{fns, hints}` to `KLinked.kbCert`. -/
theorem kb_arm64_emit_eq :
    compileModule armIsa armLegalTarget armTarget.frame.raBytes [] [] 0 KEmitData.fns
      KEmitData.hints = Except.ok (KLinked.kbCert.code, KLinked.kbCert.bounds) :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_emit_eq

/-- Arbitrary-host `Defined` + `FnSpec` for `"bv_solve_bytes"` from `KLinked.kbCert`. -/
theorem kb_arm64_fnSpec [hh : Host] (k₀ : Nat)
    (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique) :
    armTarget.Defined hh "bv_solve_bytes" ∧ armTarget.FnSpec hh "bv_solve_bytes"
      bvSolveBytesSpec (KLinked.kbCert.bound "bv_solve_bytes") 0 :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_fnSpec k₀ hc hu

/-- Arbitrary-host AAPCS64 UNSAT soundness + framing for `bv_solve_bytes` (`kbCert`). -/
theorem kb_arm64_unsat_of_host [hh : Host] (k₀ : Nat)
    (hc : KLinked.kbCert.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (progPtr progLen workPtr workCap fuel : BitVec 64) (progBytes : List UInt8) (m : Mem 64)
    (Rm R : Mem 64 → Prop) (s : MachineData) (ra : Int64) (hplen : progLen.toNat = progBytes.length)
    (hm : (bytes progPtr progBytes ⋆ region workPtr workCap.toNat ⋆ Rm) m)
    (hx0 : (s.regs.getXReg .X0).toBitVec = progPtr) (hx1 : (s.regs.getXReg .X1).toBitVec = progLen)
    (hx2 : (s.regs.getXReg .X2).toBitVec = workPtr) (hx3 : (s.regs.getXReg .X3).toBitVec = workCap)
    (hx4 : (s.regs.getXReg .X4).toBitVec = fuel) (hra : s.regs.X30 = ra.toUInt64)
    (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ Eq m ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
      (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23,
      .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧ ∃ m', (bytes progPtr progBytes ⋆
        region workPtr workCap.toNat ⋆ Rm) m' ∧ ((st.data.regs.getXReg .X0).toBitVec = 20#64 →
          ∀ prog : BVLogicalExpr, BVProg.parse progBytes = some prog → prog.Unsat) ∧
        (bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel →
          (st.data.regs.getXReg .X0).toBitVec = 20#64) ∧ (st.data.dmem =⋆ Eq m' ⋆ region
          (s.regs.SP.toBitVec - BitVec.ofNat 64 (KLinked.kbCert.bound "bv_solve_bytes"))
          (KLinked.kbCert.bound "bv_solve_bytes") ⋆ R)) ⟨s, Labels.label! "bv_solve_bytes"⟩ :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_unsat_of_host k₀ hc hu progPtr progLen workPtr workCap fuel
    progBytes m Rm R s ra hplen hm hx0 hx1 hx2 hx3 hx4 hra hsp hmem

/-- Unconditional concrete-host UNSAT execution witness (`ret0 = 20#64`) on `kbCert.host`. -/
theorem kb_arm64_nv_unsat_run : let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvSlabPtr, Proofs.Full.nvProgLen, nvSlabWorkPtr, Proofs.Full.nvWorkCap,
       Proofs.Full.nvFuel, ())
    Eventually (armTarget.mach.step KLinked.kbCert.host) (fun st => armTarget.mach.pc st =
      armInit.ra0 ∧ armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
      ∀ prog : BVLogicalExpr, BVProg.parse nvProgBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes")
        nvSlabBytes args) (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  T.Arm64.BitblastPlanFidelity.kb_arm64_nv_unsat_run

end

/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveBytesSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.bvSolveTrivialUnsatCond_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.bvSolveTrivialUnsatCond_def
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_bound_le' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_bound_le
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_emit_eq' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_emit_eq
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_fnSpec' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_fnSpec
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_unsat_of_host' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_unsat_of_host
/-- info: 'LeanQbe.Claims.Arm64.Bitblast.kb_arm64_nv_unsat_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Bitblast.kb_arm64_nv_unsat_run
end LeanQbe.Claims.Arm64.Bitblast
