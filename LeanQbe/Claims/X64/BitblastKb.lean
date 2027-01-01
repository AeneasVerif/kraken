/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.BenchAbi
public import LeanQbe.T.Examples.Bitblast.Build.Amd64.KLinked
public import LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
public import LeanQbe.T.Examples.Bitblast.NvCdcl.FullNvCdcl
import LeanQbe.T.Amd64.BitblastKbNv
import LeanQbe.T.Amd64.BitblastKbNvCdcl

/-!
# Kissat-Invoking `kbCert` Non-Vacuity Witnesses on x86-64 (`LeanQbe/Claims/X64/BitblastKb.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level on `KLinked.kbCert.host`, `0` `ModuleOk`
hypotheses, `<= std3`).

## Plain-English Claim
Complements `LeanQbe/Claims/X64/Bitblast.lean` (`kb_x64_nv_unsat_run`, which exercised the trivial
`BCONST false` short-circuit) with genuine Kissat-invoking and CDCL non-vacuity witnesses on
`kbCert.host`:
* **`nvAbsorpBytes_parse`**, **`nvAbsorp_not_trivialUnsat`**, **`kb_x64_nv_absorp_run`**:
  `bv1Absorp` (`¬((x &&& y) ||| x = x)`, `w = 1`, `42` `BVP1` words = `168` B, `8,192` B
  workspace, `fuel = 1024`) returning `%rax = 20#64` together with `prog.Unsat` (invoking
  `kissat_solve_bytes` on `p cnf 8 11`).
* **`bvCdclBytes_parse`**, **`bvCdcl_not_trivialUnsat`**, **`kb_x64_nv_cdcl_run`**:
  `bv2XorTwice` (`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`, `w = 2`, `46` `BVP1` words = `184` B,
  `8,192` B workspace, `fuel = 1024`) executing full Bitblast AIG → Tseitin → `p cnf 12 13` DIMACS
  → real Kissat CDCL search on `KLinked.kbCert.host` (`%rax = 20#64`, `prog.Unsat`, preserved
  `bytes ⋆ region`, Kissat `M6HdrExt` magic, `conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`,
  `learned_lits = 4 ≥ 1`, `search_ticks = 39`, `probings = 1`, `inconsistent = 1`).

## Trusted Definitions (TCB)
* `BVLogicalExpr`, `BVProg.parse`, `BVLogicalExpr.Unsat`, `bvSolveTrivialUnsatCond`,
  `KLinked.{kbMod, kbCert}`, `x64Target`, `x64Init`, `step1`, `Eventually`.

## Explicit Non-Claims / Known Gaps
* **Assembly Kraken directive scope (`step1`, not `stepB`)**: Machine-byte execution is not
  proved here; see `LeanQbe/Claims/X64/Bitblast.lean` for arbitrary-`Host` `kb_x64_unsat_of_host`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.BitblastKb

open Std.Internal.Sat Std.Tactic.BVDecide Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64
open Kraken.X64
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Spec
open LeanQbe.T.Examples.Bitblast.Proofs.FullNvKb
open LeanQbe.T.Examples.Bitblast.NvCdcl
open LeanQbe.T.Examples.Bitblast.Build.Amd64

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

/-- Trivial-UNSAT completeness precondition (`bvSolveTrivialUnsatCond`): non-null bounds, valid
`ValidBVP1` bytecode, fitting workspace, constant AIG nodes, and false root parity. -/
public theorem bvSolveTrivialUnsatCond_def (progPtr : BitVec 64) (progBytes : List UInt8)
    (workPtr workCap fuel : BitVec 64) :
    bvSolveTrivialUnsatCond progPtr progBytes workPtr workCap fuel ↔
      let pad := (8 - (workPtr.toNat % 8)) % 8
      fuel ≠ 0#64 ∧ progPtr ≠ 0#64 ∧ workPtr ≠ 0#64 ∧
      progPtr.toNat + progBytes.length < 2 ^ 64 ∧ workPtr.toNat + workCap.toNat < 2 ^ 64 ∧
      pad + 128 ≤ workCap.toNat ∧ ValidBVP1 progBytes ∧
      bvInitFitsCond progBytes (workCap.toNat - pad) ∧
      (∀ i < u32At progBytes 3,
        u32At progBytes (nodesOff (u32At progBytes 2) (u32At progBytes 4) + 5 * i) =
          BVProg.opBConst) ∧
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

/-- Unconditional concrete-host x86-64 Kissat-invoking UNSAT execution (`%rax = 20#64`) on
`KLinked.kbCert.host` for `nvAbsorpBytes` (`bv1Absorp`, `w = 1`, `8,192` B workspace). -/
theorem kb_x64_nv_absorp_run :
    let args : Tup Val [i64, i64, i64, i64, i64] :=
      (nvAbsorpProgPtr, nvAbsorpProgLen, nvAbsorpWorkPtr, nvAbsorpWorkCap, nvAbsorpFuel, ())
    Eventually (x64Target.mach.step KLinked.kbCert.host)
      (fun st => x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        ∀ prog : BVLogicalExpr, BVProg.parse nvAbsorpBytes = some prog → prog.Unsat)
      (x64Target.mach.mkState
        (x64Init.initState (KLinked.kbCert.bound "bv_solve_bytes") nvAbsorpSlabBytes args)
        (x64Target.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  LeanQbe.T.Amd64.BitblastKbNv.kb_x64_nv_absorp_run

/-- Kernel `rfl` proof that `bvCdclBytes` parses to `bvCdclExpr`
(`¬(((x ^ (x <<< 1#2)) ^ (x <<< 1#2)) = x)`). -/
theorem bvCdclBytes_parse : BVProg.parse bvCdclBytes = some bvCdclExpr :=
  LeanQbe.T.Examples.Bitblast.NvCdcl.bvCdclBytes_parse

/-- `bvCdclBytes` is NOT a constant-node trivial UNSAT instance (`bvSolveTrivialUnsatCond` is
false for every pointer/workspace/fuel configuration). -/
theorem bvCdcl_not_trivialUnsat (progPtr workPtr workCap fuel : BitVec 64) :
    ¬ bvSolveTrivialUnsatCond progPtr bvCdclBytes workPtr workCap fuel :=
  LeanQbe.T.Examples.Bitblast.NvCdcl.bvCdcl_not_trivialUnsat progPtr workPtr workCap fuel

/-- Unconditional concrete-host x86-64 `bv2XorTwice` genuine-CDCL UNSAT execution on
`KLinked.kbCert.host` (`%rax = 20#64`, `prog.Unsat`, `8,192` B workspace, Kissat `M6HdrExt` magic,
`conflicts = 4 ≥ 1`, `decisions = 3 ≥ 1`, `learned_lits = 4 ≥ 1`, `search_ticks = 39`,
`probings = 1`, `inconsistent = 1`). -/
theorem kb_x64_nv_cdcl_run :
    Eventually (x64Target.mach.step KLinked.kbCert.host)
      (fun st =>
        x64Target.mach.pc st = x64Init.ra0 ∧
        x64Target.mach.getGpr (x64Target.mach.data st) x64Init.ret0 = 20#64 ∧
        (x64Target.mach.mem (x64Target.mach.data st) =⋆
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
          x64Target.Exit x64Init.sp0 (KLinked.kbCert.bound "bv_solve_bytes") ⋆ emp))
      (x64Target.mach.mkState
        (x64Init.initState (KLinked.kbCert.bound "bv_solve_bytes") bvCdclSlabBytes bvCdclArgs)
        (x64Target.mach.labelAddr KLinked.kbCert.host "bv_solve_bytes")) :=
  LeanQbe.T.Amd64.BitblastKbNvCdcl.kb_x64_nv_cdcl_run
end

/-- info: 'LeanQbe.Claims.X64.BitblastKb.x64Target_Defined_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.x64Target_Defined_def
/-- info: 'LeanQbe.Claims.X64.BitblastKb.x64Target_FnSpec_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.x64Target_FnSpec_def
/-- info: 'LeanQbe.Claims.X64.BitblastKb.bvSolveTrivialUnsatCond_def' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.bvSolveTrivialUnsatCond_def
/-- info: 'LeanQbe.Claims.X64.BitblastKb.BVLogicalExpr_Unsat_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.BVLogicalExpr_Unsat_def
/-- info: 'LeanQbe.Claims.X64.BitblastKb.nvAbsorpBytes_parse' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.nvAbsorpBytes_parse
/-- info: 'LeanQbe.Claims.X64.BitblastKb.nvAbsorp_not_trivialUnsat' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.nvAbsorp_not_trivialUnsat
/-- info: 'LeanQbe.Claims.X64.BitblastKb.kb_x64_nv_absorp_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.kb_x64_nv_absorp_run
/-- info: 'LeanQbe.Claims.X64.BitblastKb.bvCdclBytes_parse' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.bvCdclBytes_parse
/-- info: 'LeanQbe.Claims.X64.BitblastKb.bvCdcl_not_trivialUnsat' depends on axioms:
[propext, Classical.choice] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.bvCdcl_not_trivialUnsat
/-- info: 'LeanQbe.Claims.X64.BitblastKb.kb_x64_nv_cdcl_run' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.X64.BitblastKb.kb_x64_nv_cdcl_run
end LeanQbe.Claims.X64.BitblastKb
