/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbeTest.T.Lk4fSfV2X64TcPlan
public import LeanQbeTest.T.Lk4fSfV2X64TcFlat
public import LeanQbeTest.T.Lk4fSfV2X64TcS0
public import LeanQbeTest.T.Lk4fSfV2X64TcS1
public import LeanQbeTest.T.Lk4fSfV2X64TcS2
public import LeanQbeTest.T.Lk4fSfV2X64TcS3
public import LeanQbeTest.T.Lk4fSfV2X64TcS4
public import LeanQbeTest.T.Lk4fSfV2X64TcS5
public import LeanQbeTest.T.Lk4fSfV2X64TcS6
public import LeanQbeTest.T.Lk4fSfV2X64TcS7
public import LeanQbeTest.T.Lk4fSfV2X64TcS8
public import LeanQbeTest.T.Lk4fSfV2X64TcS9
public import LeanQbeTest.T.Lk4fSfV2X64TcS10
public import LeanQbeTest.T.Lk4fSfV2X64TcS11
import LeanQbe.T.MainLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Lk4fSingleFileSccElab
meta import LeanQbeTest.T.Lk4fSfV2X64TcPlan
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# X64 SingleFile V2 8 MiB Layer 2 (`Tc` & `TcPlain`) Dual-Budget SCC Certificate Assembly
(`Lk4fSfV2X64TcCert`)

Strictly X64-isolated (`checkEnvNoArm`), `<= std3`, `0` `maxHeartbeats`: assembles BOTH
`lkSfV2TcX64SccCert` (Pass-2 Mode-V: `minFloor = 4_194_304`, `sccB = 7_864_320`, `maxB = 8_126_464`,
ext `1280`/`4_063_232`) and `lkSfV2TcX64PlainSccCert` (Pass-1 Plain: `minFloor = 4096`,
`sccBPlain = 3_670_016`, `maxBPlain = 3_932_160`, ext `1280`/`1536`) sharing the EXACT SAME
x86-64 machine code (`lkSfV2TcX64PlainSccCert_code_eq_tc`).
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Lk4fSfV2X64TcCert

open LeanQbe.T LeanQbe.T.LinkRec LeanQbe.T.Amd64
open LeanQbe.T.Examples.LeanKernel.FullKernelElf
open LeanQbeTest.T.Lk4fSingleFileCommon
open LeanQbeTest.T.Lk4fSfV2X64TcPlan
open LeanQbeTest.T.Lk4fSingleFileSccElab

#eval LeanQbeTest.T.Common.AxiomAudit.checkEnvNoArm "Lk4fSfV2X64TcCert"

public section

theorem lkSfV2TcX64PostPairOkTables : PostPairOkTables (targetNoPostPair x64Target) :=
  postPairOkTables_id (targetNoPostPair x64Target)

local instance : PostPairOkTables (targetNoPostPair x64Target) := lkSfV2TcX64PostPairOkTables

run_cmd do
  let tcShard (fi : Nat) : Lean.Name :=
    `LeanQbeTest.T ++ Lean.Name.mkSimple s!"Lk4fSfV2X64TcS{sfTcShardOf fi}"
  emitSfSccAssembleDual `LeanQbeTest.T.Lk4fSfV2X64TcPlan "lkSfV2TcX64" "lkSfV2TcX64" tcShard
    ``lkSfV2TcX64Target ``lkSfV2TcX64Isa ``lkSfV2TcX64Layout ``x64LegalTarget
    ``lkSfV2TcX64LabelClean ``lkSfV2TcX64ExtBounds ``lkSfV2TcX64ExtSigs
    ``lkSfV2TcX64ExportBounds 8 8126464 lkSfV2TcX64PlanMeta
  emitSfSccAssembleDual `LeanQbeTest.T.Lk4fSfV2X64TcPlan "lkSfV2TcX64" "lkSfV2TcX64Plain" tcShard
    ``lkSfV2TcX64Target ``lkSfV2TcX64Isa ``lkSfV2TcX64Layout ``x64LegalTarget
    ``lkSfV2TcX64LabelClean ``lkSfV2TcX64PlainExtBounds ``lkSfV2TcX64ExtSigs
    ``lkSfV2TcX64PlainExportBounds 8 3932160 lkSfV2TcX64PlanMeta

theorem lkSfV2TcX64PlainSccCert_code_eq_tc :
    lkSfV2TcX64PlainSccCert.code = lkSfV2TcX64SccCert.code :=
  lkSfV2TcX64PlainSccCert_code_eq.trans lkSfV2TcX64SccCert_code_eq.symm

theorem lkSfV2TcX64Plain_bound_le (nm : Sym) : lkSfV2TcX64PlainSccCert.bound nm ≤ 3932160 :=
  lkSfV2TcX64PlainSccCert.bound_le_max nm

theorem lkSfV2TcX64_bound_le (nm : Sym) : lkSfV2TcX64SccCert.bound nm ≤ 8126464 :=
  lkSfV2TcX64SccCert.bound_le_max nm

end

#assert_std3 lkSfV2TcX64PostPairOkTables
#assert_std3 lkSfV2TcX64SccCert
#assert_std3 lkSfV2TcX64SccCert_code_eq
#assert_std3 lkSfV2TcX64PlainSccCert
#assert_std3 lkSfV2TcX64PlainSccCert_code_eq
#assert_std3 lkSfV2TcX64PlainSccCert_code_eq_tc
#assert_std3 lkSfV2TcX64Plain_bound_le
#assert_std3 lkSfV2TcX64_bound_le

end LeanQbeTest.T.Lk4fSfV2X64TcCert
