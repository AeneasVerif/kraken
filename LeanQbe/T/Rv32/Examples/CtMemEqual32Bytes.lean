/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Rv32.Examples.CtMemEqual32BytesLiteral
public import LeanQbe.T.Rv32.Examples.CtMemEqual32Spec
public import LeanQbe.T.Rv32.ImageCertKit
meta import LeanQbe.T.Rv32.ImageCertKit

/-!
# Kernel-Verified RV32IM Image Certificates (`ctMemEqual32`)

Instantiates `LeanQbe.T.Rv32.rv32_image_cert!` (`ImageCertKit`) for `ctMemEqual32` plus the
`Zkt` division-free image certificate `ctMemEqual32_noDivRem` (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Rv32.Examples

open LeanQbe.T
open LeanQbe.T.Rv32

export LeanQbe.T.Rv32 (wordNotDivRem allWordsNoDivRemAux allWordsNoDivRem)

set_option maxRecDepth 4096 in
rv32_image_cert!
  ctMemEqual32Mod ctMemEqual32Prog ctMemEqual32Entries
  ctMemEqual32_checkMod ctMemEqual32_compile_ok ctMemEqual32_entryOff
  ctMemEqual32_checkImage ctMemEqual32_assemble_ok ctMemEqual32_stackBound_eq
  ctMemEqual32_allStoresFullWord ctMemEqual32_noFenceI ctMemEqual32_NoFenceI
  ctMemEqual32_usedLabels
  "ctMemEqual32" [i64, i64, i32] [i32] ctMemEqual32Flat
  ctMemEqual32Bytes ctMemEqual32EntryOff ctMemEqual32StackBound
  [("ctMemEqual32", 0), ("ctMemEqual32_L0", 72), ("ctMemEqual32_L1", 164)]

set_option maxRecDepth 4096 in
public theorem ctMemEqual32_noDivRem : allWordsNoDivRem ctMemEqual32Bytes = true := rfl

/-! ## Strict Axiom Hygiene Checks (`<= std3`, zero `native_decide`, zero `bv_decide`) -/

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_checkMod' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_checkMod

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_assemble_ok' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_assemble_ok

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_stackBound_eq' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_stackBound_eq

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_allStoresFullWord' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_allStoresFullWord

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_noFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_noFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_NoFenceI' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_NoFenceI

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_noDivRem' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_noDivRem

/-- info:
'LeanQbe.T.Rv32.Examples.ctMemEqual32_usedLabels' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Rv32.Examples.ctMemEqual32_usedLabels

end LeanQbe.T.Rv32.Examples
