/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Arm64.BenchAbi
public import LeanQbe.T.Examples.Bitblast.Build.Arm64.KLinked
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
public import LeanQbe.T.Examples.Bitblast.NvCdcl.FullNvCdcl
import LeanQbe.T.Arm64.BitblastKbNv
import LeanQbe.T.Arm64.BitblastKbNvCdcl

/-!
# Kissat-Invoking `kbCert` Non-Vacuity Witnesses on Arm64 (`LeanQbe/Claims/Arm64/BitblastKb.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level on `KLinked.kbCert.host`, `0` `ModuleOk`
hypotheses, `<= std3`).

## Plain-English Claim
Complements `LeanQbe/Claims/Arm64/Bitblast.lean` (`kb_arm64_nv_unsat_run`, which exercised the
trivial `BCONST false` short-circuit) with genuine Kissat-invoking and CDCL non-vacuity witnesses on
`kbCert.host`:
* **`nvAbsorpBytes_parse`**, **`nvAbsorp_not_trivialUnsat`**, **`kb_arm64_nv_absorp_run`**:
  `bv1Absorp` (`¬((x &&& y) ||| x = x)`, `w = 1`, `42` `BVP1` words = `168` B, `8,192` B
  workspace, `fuel = 1024`) returning `X0 = 20#64` together with `prog.Unsat` (invoking
  `kissat_solve_bytes` on `p cnf 8 11`).
* **`bvCdclBytes_parse`**, **`bvCdcl_not_trivialUnsat`**, **`kb_arm64_nv_cdcl_run`**:
  `bv2XorTwice` (`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`, `w = 2`, `46` `BVP1` words = `184` B,
  `8,192` B workspace, `fuel = 1024`) executing full Bitblast AIG → Tseitin → `p cnf 12 13` DIMACS
  → real Kissat CDCL search on `KLinked.kbCert.host` (`X0 = 20#64`, `prog.Unsat`, preserved
  `bytes ⋆ region`, Kissat `M6HdrExt` magic, `conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`,
  `learned_lits = 4 ≥ 1`, `search_ticks = 39`, `probings = 1`, `inconsistent = 1`).

## Trusted Definitions (TCB)
* `BVLogicalExpr`, `BVProg.parse`, `BVLogicalExpr.Unsat`, `bvSolveTrivialUnsatCond`,
  `KLinked.{kbMod, kbCert}`, `armTarget`, `armInit`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken directive scope (`step1`, not `stepB`)**: Machine-byte execution is not
  proved here; see `LeanQbe/Claims/Arm64/Bitblast.lean` for arbitrary-`Host`
  `kb_arm64_unsat_of_host`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.Arm64.BitblastKb

open Std.Internal.Sat Std.Tactic.BVDecide Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64
open Kraken.AArch64
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.NvCdcl
open LeanQbe.T.Examples.Bitblast.Build.Arm64
open LeanQbe.T.Examples.Bitblast.Spec
  (ValidBVP1 bvInitFitsCond u32At nodesOff bvSolveTrivialUnsatCond)

public section

section KeyDefinitions
/-- `armTarget.Defined h l`: label `l` occurs in `h.prog`. -/
public theorem armTarget_Defined_def (h : _root_.Host) (l : Sym) :
    armTarget.Defined h l ↔ ∃ k : Nat, h.prog[k]? = some (armTarget.frame.label l) := Iff.rfl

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

/-- Standard `Std.Tactic.BVDecide.BVLogicalExpr.Unsat` semantics. -/
public theorem BVLogicalExpr_Unsat_def (e : BVLogicalExpr) :
    e.Unsat ↔ ∀ assign : BVExpr.Assignment, e.eval assign = false := Iff.rfl
end KeyDefinitions

/-- Kernel `rfl` proof that `nvAbsorpBytes` parses to `nvAbsorpExpr` (`¬((x &&& y) ||| x = x)`). -/
theorem nvAbsorpBytes_parse : BVProg.parse nvAbsorpBytes = some nvAbsorpExpr :=
  LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb.nvAbsorpBytes_parse

/-- `nvAbsorpBytes` is NOT a constant-node trivial UNSAT instance (`bvSolveTrivialUnsatCond` is
false for every pointer/workspace/fuel configuration). -/
theorem nvAbsorp_not_trivialUnsat (progPtr workPtr workCap fuel : BitVec 64) :
    ¬ bvSolveTrivialUnsatCond progPtr nvAbsorpBytes workPtr workCap fuel :=
  LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb.nvAbsorp_not_trivialUnsat
    progPtr workPtr workCap fuel

/-- Unconditional concrete-host AAPCS64 Arm64 Kissat-invoking UNSAT execution (`X0 = 20#64`) on
`KLinked.kbCert.host` for `nvAbsorpBytes` (`bv1Absorp`, `w = 1`, `8,192` B workspace). -/
theorem kb_arm64_nv_absorp_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (armTarget.mach.step KLinked.kbCert.host)
      (fun st => armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (armTarget.mach.mkState
        (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  LeanQbe.T.Arm64.BitblastKbNv.kb_arm64_nv_absorp_run

/-- Kernel `rfl` proof that `bvCdclBytes` parses to `bvCdclExpr`
(`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`). -/
theorem bvCdclBytes_parse : BVProg.parse bvCdclBytes = some bvCdclExpr :=
  LeanQbe.T.Examples.Bitblast.NvCdcl.bvCdclBytes_parse

/-- `bvCdclBytes` is NOT a constant-node trivial UNSAT instance (`bvSolveTrivialUnsatCond` is
false for every pointer/workspace/fuel configuration). -/
theorem bvCdcl_not_trivialUnsat (progPtr workPtr workCap fuel : BitVec 64) :
    ¬ bvSolveTrivialUnsatCond progPtr bvCdclBytes workPtr workCap fuel :=
  LeanQbe.T.Examples.Bitblast.NvCdcl.bvCdcl_not_trivialUnsat progPtr workPtr workCap fuel

/-- Unconditional concrete-host AAPCS64 Arm64 `bv2XorTwice` genuine-CDCL UNSAT execution on
`KLinked.kbCert.host` (`X0 = 20#64`, `prog.Unsat`, `8,192` B workspace, Kissat `M6HdrExt` magic,
`conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 4 ≥ 1`, `search_ticks = 39`,
`probings = 1`, `inconsistent = 1`). -/
theorem kb_arm64_nv_cdcl_run :
    Eventually (armTarget.mach.step KLinked.kbCert.host)
      (fun st =>
        armTarget.mach.pc st = armInit.ra0 ∧
        armTarget.mach.getGpr (armTarget.mach.data st) armInit.ret0 = 20#64 ∧
        (armTarget.mach.mem (armTarget.mach.data st) =⋆
          (fun m' =>
            (∀ prog : BVLogicalExpr, BVProg.parse bvCdclBytes = some prog → prog.Unsat) ∧
            (bytes bvCdclProgPtr bvCdclBytes ⋆
              region bvCdclWorkPtr bvCdclWorkCap.toNat ⋆ emp) m' ∧
            loadVal m' i64 bvCdclWorkBase = some 0x4D36484452455831#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 336#64) = some 4#64 ∧
            (∃ dr, loadVal m' i64 (bvCdclWorkBase + 8#64) = some dr ∧
              (dr &&& 0x00FFFFFFFFFFFFFF#64) = 3#64) ∧
            loadVal m' i64 (bvCdclHdrPtr + 344#64) = some 4#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 600#64) = some 39#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 984#64) = some 1#64 ∧
            loadVal m' i64 (bvCdclHdrPtr + 1024#64) = some 1#64) ⋆
          armTarget.Exit armInit.sp0 (KLinked.kbCert.bound "bv_solve_bytes") ⋆ emp))
      (armTarget.mach.mkState
        (armInit.initState (KLinked.kbCert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (armTarget.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  LeanQbe.T.Arm64.BitblastKbNvCdcl.kb_arm64_nv_cdcl_run
end

/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.armTarget_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.armTarget_Defined_def
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.bvSolveTrivialUnsatCond_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.bvSolveTrivialUnsatCond_def
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.BVLogicalExpr_Unsat_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.BVLogicalExpr_Unsat_def
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.nvAbsorpBytes_parse' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.nvAbsorpBytes_parse
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.nvAbsorp_not_trivialUnsat' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.nvAbsorp_not_trivialUnsat
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.kb_arm64_nv_absorp_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.kb_arm64_nv_absorp_run
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.bvCdclBytes_parse' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.bvCdclBytes_parse
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.bvCdcl_not_trivialUnsat' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.bvCdcl_not_trivialUnsat
/-- info: 'LeanQbe.Claims.Arm64.BitblastKb.kb_arm64_nv_cdcl_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.BitblastKb.kb_arm64_nv_cdcl_run
end LeanQbe.Claims.Arm64.BitblastKb
