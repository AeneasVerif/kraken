/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CompiledBytesLiteral
public import LeanQbe.T.Rv32.Examples.SumArray32Spec
public import LeanQbe.T.Rv32.ImageCertKit
meta import LeanQbe.T.Rv32.ImageCertKit

/-!
# Kernel-Verified RV32IM Image Certificates (`addMul32`, `sumArray32`)

Instantiates `LeanQbe.T.Rv32.rv32_image_cert!` (`ImageCertKit`) for the Milestone 4 benchmarks
(`addMul32` and `sumArray32`), connecting `SumArray32Spec` to `CompiledBytesLiteral` by pure
kernel reduction (`rfl` / `decide`, strictly `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open LeanQbe.T.Rv32

rv32_image_cert!
  addMul32Mod addMul32Prog addMul32Entries
  addMul32_checkMod addMul32_compile_ok addMul32_entryOff
  addMul32_checkImage addMul32_assemble_ok addMul32_stackBound
  addMul32_allStoresFullWord addMul32_noFenceI addMul32_NoFenceI addMul32_usedLabels
  "addMul32" [i32, i32, i32] [i32] addMul32Flat
  addMul32Bytes addMul32EntryOff addMul32StackBound
  [("addMul32", 0)]

set_option maxRecDepth 2048 in
rv32_image_cert!
  sumArray32Mod sumArray32Prog sumArray32Entries
  sumArray32_checkMod sumArray32_compile_ok sumArray32_entryOff
  sumArray32_checkImage sumArray32_assemble_ok sumArray32_stackBound
  sumArray32_allStoresFullWord sumArray32_noFenceI sumArray32_NoFenceI sumArray32_usedLabels
  "sumArray32" [i32, i32] [i32] sumArray32Flat
  sumArray32Bytes sumArray32EntryOff sumArray32StackBound
  [("sumArray32", 0), ("sumArray32_L0", 52), ("sumArray32_L1", 92)]

/-! ## Strict Axiom Hygiene Checks (`<= std3`, zero `native_decide`, zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_checkMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_checkMod

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_assemble_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_assemble_ok

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_stackBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_stackBound

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_allStoresFullWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_allStoresFullWord

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_noFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_noFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_NoFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_NoFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.addMul32_usedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.addMul32_usedLabels

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_checkMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_checkMod

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_assemble_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_assemble_ok

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_stackBound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_stackBound

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_allStoresFullWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_allStoresFullWord

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_noFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_noFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_NoFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_NoFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.sumArray32_usedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.sumArray32_usedLabels

end LeanQbe.T.Rv32.Examples
