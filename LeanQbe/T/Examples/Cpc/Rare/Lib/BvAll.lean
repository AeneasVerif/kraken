/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Dsl
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvLemmas
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvUnpack
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvBasic
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvBitwise
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvArith
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvShift
public import LeanQbe.T.Examples.Cpc.Rare.Lib.BvExtract

/-!
# CPC RARE BitVec Library — Aggregator & Verified ROM Surface

Aggregates all 171 kernel-verified width-polymorphic BitVec RARE rules across
`BvBasic` (51), `BvBitwise` (36), `BvArith` (36), `BvShift` (18), and
`BvExtract` (30), and exposes the verified `"CPCR"` ROM encoder surface
(`bvRomBytes?`, `bvRom_encode_sound`, `<= std3`).

## Census Coverage (cvc5 1.3.2 `Rewrites.eo` BitVec Rules)

- **100% (88 / 88)** of `smtlib-cpc` BV `Dsl.conclOf` rules are verified.
- **44 / 49** additional cvc5 1.3.2 BV `Rewrites.eo` rules are verified, plus
  **39** core algebraic/identity rules (total **171** rules).
- **5 deferred rules** (tracked in `bvDeferredRules`):
  - `bv_redand_eliminate`, `bv_redor_eliminate`: require `bvredand`/`bvredor`
    opcodes not yet present in `Wire/Opcodes.lean`.
  - `bv_extract_mult_leading_bit`, `bv_mult_slt_mult_1`, `bv_mult_slt_mult_2`:
    scheduled for Phase 3 PR 3.8 (bit-blast / multiplication leading-bit rules).
-/

set_option autoImplicit false

@[expose] public section

namespace LeanQbe.T.Examples.Cpc.Rare.Lib

open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl

/-- All 171 named, kernel-verified BitVec RARE rules in deterministic order. -/
def bvNamedRules : List (String × VerifiedRule) :=
  BvBasic.bvBasicNamedRules ++ BvBitwise.bvBitwiseNamedRules ++
    BvArith.bvArithNamedRules ++ BvShift.bvShiftNamedRules ++
    BvExtract.bvExtractNamedRules

/-- All 171 kernel-verified BitVec `VerifiedRule` entries. -/
def bvVerifiedRules : List VerifiedRule :=
  bvNamedRules.map Prod.snd

/-- Total number of kernel-verified BitVec RARE rules (171). -/
def bvRuleCount : Nat :=
  bvVerifiedRules.length

theorem bvRuleCount_eq : bvRuleCount = 171 := by
  rfl

/-- Lookup a verified BitVec RARE rule by its canonical cvc5 / CPC name. -/
def bvRuleByName? (name : String) : Option VerifiedRule :=
  (bvNamedRules.find? (fun p => p.1 == name)).map Prod.snd

/-- Lookup the 0-based ROM rule index of a BitVec RARE rule by name. -/
def bvRuleIndex? (name : String) : Option Nat :=
  bvNamedRules.findIdx? (fun p => p.1 == name)

/-- Encoded `"CPCR"` bytecode ROM for all 171 verified BitVec RARE rules. -/
def bvRomBytes? : Option ByteArray :=
  encodeVerifiedRom bvVerifiedRules

/-- Any `"CPCR"` ROM produced by `bvRomBytes?` is semantically sound (`<= std3`). -/
theorem bvRom_encode_sound {rom : ByteArray} (h : bvRomBytes? = some rom) :
    SemRomSound rom :=
  encodeVerifiedRom_sound h

/-- The 5 cvc5 1.3.2 BitVec `Rewrites.eo` rules explicitly deferred from PR 2.6. -/
def bvDeferredRules : List (String × String) := [
  ("bv_redand_eliminate", "Awaits NodeOp.bvredand opcode in Wire/Opcodes.lean"),
  ("bv_redor_eliminate", "Awaits NodeOp.bvredor opcode in Wire/Opcodes.lean"),
  ("bv_extract_mult_leading_bit", "Deferred to Phase 3 PR 3.8"),
  ("bv_mult_slt_mult_1", "Deferred to Phase 3 PR 3.8"),
  ("bv_mult_slt_mult_2", "Deferred to Phase 3 PR 3.8")
]

end LeanQbe.T.Examples.Cpc.Rare.Lib
