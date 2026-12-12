/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes

/-!
# CPC Stage-1 Step Opcodes, Rule Classification & Holes-Mode Policy (`Cpc.Stage1.Holes`)

Defines the internal `Stage1Wire.StepOpc` opcode table matching Ruling 2 and Phases 1–3 of
the CPC phased plan (zero `trust` opcode), canonical rule-name normalization (`-` -> `_`),
configurable holes-mode lowering policies (`HolesMode`), and exact covered-rule / hole
telemetry (`HolesStats`).
-/

set_option autoImplicit false
set_option genSizeOf false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- `CPC1` step opcodes (`opc` in low 16 bits of `Step.w0`). Grouped by phase and rule
family so integration with `Wire.Opcodes` is a direct 1-to-1 constant alias. Notice
`trust` intentionally has no opcode. -/
public inductive StepOpc where
  -- Control (`PR 1.2`, 0x01..0x04)
  | assume
  | lemma
  | push
  | pop
  -- EqCore (`PR 1.3`, 0x10..0x1A)
  | refl
  | symm
  | trans
  | cong
  | naryCong
  | eqResolve
  | trueIntro
  | trueElim
  | falseIntro
  | falseElim
  | eqRefl
  -- BoolElim & Cnf (`PR 1.4`, 0x20..0x5F)
  | andIntro
  | andElim
  | impliesElim
  | modusPonens
  | contra
  | split
  | processScope
  | iteEq
  | notNotElim
  | notImpliesElim1
  | notImpliesElim2
  | notOrElim
  | notAnd
  | notEquivElim1
  | notEquivElim2
  | notXorElim1
  | notXorElim2
  | notIteElim1
  | notIteElim2
  | xorElim1
  | xorElim2
  | iteElim1
  | iteElim2
  | equivElim1
  | equivElim2
  | cnfAndPos
  | cnfAndNeg
  | cnfOrPos
  | cnfOrNeg
  | cnfImpliesPos
  | cnfImpliesNeg1
  | cnfImpliesNeg2
  | cnfXorPos1
  | cnfXorPos2
  | cnfXorNeg1
  | cnfXorNeg2
  | cnfItePos1
  | cnfItePos2
  | cnfItePos3
  | cnfIteNeg1
  | cnfIteNeg2
  | cnfIteNeg3
  | cnfEquivPos1
  | cnfEquivPos2
  | cnfEquivNeg1
  | cnfEquivNeg2
  | boolImplFalse1
  | boolImplTrue2
  | boolDoubleNotElim
  | iteElseFalse
  -- Clause (`PR 1.5`, 0x60..0x64)
  | resolution
  | chainResolution
  | chainMResolution
  | factoring
  | reordering
  -- Eval1 (`PR 1.6`, 0x70..0x73)
  | eval1
  | distinctValues
  | distinctCardConflict
  | absorb
  -- RARE VM & `SUB_*` engine bridges (`PR 1.7..1.9, 2.4, 2.11..2.12`, 0x80..0x85)
  | rare
  | subAc
  | subCc
  | subLrat
  | subLfk
  | subBvp
  | subArt
  -- Phase 2 Arith & BV structural (`PR 2.8..2.10`, 0xA0..0xBB)
  | arithSumUb
  | arithMultPos
  | arithMultNeg
  | intTightUb
  | intTightLb
  | arithTrichotomy
  | arithMultSign
  | arithMultTangent
  | arithMultAbsComparison
  | arithReduction
  | arithElimLt
  | arithElimLeq
  | arithLeqNorm
  | arithGeqNorm2
  | arithPolyNorm
  | arithPolyNormRel
  | bvPolyNorm
  | bvPolyNormEq
  | bvRepeatElim
  | bvBitwiseSlicing
  | bvUmuloElim
  | bvSmuloElim
  | bvConcatMergeConst
  | ubvToIntElim
  | intToBvElim
  | ufInt2BvBv2Nat
  | ufBv2NatGeqElim
  | ufSbvToIntElim
  -- Phase 3 Arrays, Quantifiers & Strings (`PR 3.1..3.8`, 0xC0..0xCE)
  | arraysReadOverWrite
  | arraysReadOverWriteContra
  | arraysReadOverWrite1
  | arraysExt
  | instantiate
  | skolemize
  | skolemIntro
  | alphaEquiv
  | betaReduce
  | existsElim
  | gen
  | stringLengthPos
  | stringLengthNonEmpty
  | stringCodeInj
  | stringSeqUnitInj
  deriving DecidableEq, BEq, Inhabited

public instance : Hashable StepOpc := ⟨fun opc => hash opc.ctorIdx⟩

private def stepOpcNamesCsv : String :=
  "assume,lemma,push,pop,refl,symm,trans,cong,naryCong,eqResolve,trueIntro,trueElim," ++
  "falseIntro,falseElim,eqRefl,andIntro,andElim,impliesElim,modusPonens,contra,split," ++
  "processScope,iteEq,notNotElim,notImpliesElim1,notImpliesElim2,notOrElim,notAnd," ++
  "notEquivElim1,notEquivElim2,notXorElim1,notXorElim2,notIteElim1,notIteElim2,xorElim1," ++
  "xorElim2,iteElim1,iteElim2,equivElim1,equivElim2,cnfAndPos,cnfAndNeg,cnfOrPos,cnfOrNeg," ++
  "cnfImpliesPos,cnfImpliesNeg1,cnfImpliesNeg2,cnfXorPos1,cnfXorPos2,cnfXorNeg1,cnfXorNeg2," ++
  "cnfItePos1,cnfItePos2,cnfItePos3,cnfIteNeg1,cnfIteNeg2,cnfIteNeg3,cnfEquivPos1," ++
  "cnfEquivPos2,cnfEquivNeg1,cnfEquivNeg2,boolImplFalse1,boolImplTrue2,boolDoubleNotElim," ++
  "iteElseFalse,resolution,chainResolution,chainMResolution,factoring,reordering,eval1," ++
  "distinctValues,distinctCardConflict,absorb,rare,subAc,subCc,subLrat,subLfk,subBvp,subArt," ++
  "arithSumUb,arithMultPos,arithMultNeg,intTightUb,intTightLb,arithTrichotomy,arithMultSign," ++
  "arithMultTangent,arithMultAbsComparison,arithReduction,arithElimLt,arithElimLeq," ++
  "arithLeqNorm,arithGeqNorm2,arithPolyNorm,arithPolyNormRel,bvPolyNorm,bvPolyNormEq," ++
  "bvRepeatElim,bvBitwiseSlicing,bvUmuloElim,bvSmuloElim,bvConcatMergeConst,ubvToIntElim," ++
  "intToBvElim,ufInt2BvBv2Nat,ufBv2NatGeqElim,ufSbvToIntElim,arraysReadOverWrite," ++
  "arraysReadOverWriteContra,arraysReadOverWrite1,arraysExt,instantiate,skolemize," ++
  "skolemIntro,alphaEquiv,betaReduce,existsElim,gen,stringLengthPos,stringLengthNonEmpty," ++
  "stringCodeInj,stringSeqUnitInj"

private def stepOpcNamesArr : Array String :=
  (stepOpcNamesCsv.splitOn ",").toArray

public def StepOpc.reprPrec (opc : StepOpc) (_ : Nat) : Std.Format :=
  Std.Format.text ("LeanQbe.T.Examples.Cpc.Stage1.StepOpc." ++ stepOpcNamesArr.getD opc.ctorIdx "")

public instance : Repr StepOpc := ⟨StepOpc.reprPrec⟩

private def stepOpcCodes : Array UInt16 :=
  #[ 0x01, 0x02, 0x03, 0x04, 0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1A,
     0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x37, 0x38, 0x26, 0x29, 0x2A, 0x28, 0x27, 0x2D, 0x2E,
     0x31, 0x32, 0x35, 0x36, 0x2F, 0x30, 0x33, 0x34, 0x2B, 0x2C, 0x40, 0x41, 0x42, 0x43, 0x44,
     0x45, 0x46, 0x4B, 0x4C, 0x4D, 0x4E, 0x4F, 0x50, 0x51, 0x52, 0x53, 0x54, 0x47, 0x48, 0x49,
     0x4A, 0x3A, 0x3B, 0x39, 0x3C, 0x60, 0x61, 0x62, 0x63, 0x64, 0x70, 0x71, 0x72, 0x73,
     Wire.StepOp.rare.toUInt16, Wire.StepOp.subAc.toUInt16, Wire.StepOp.subCc.toUInt16,
     Wire.StepOp.subLrat.toUInt16, Wire.StepOp.subLfk.toUInt16, Wire.StepOp.subBvp.toUInt16,
     Wire.StepOp.subArt.toUInt16, 0x90, 0x91, 0x92, 0x93, 0x94, 0x95, 0x96, 0x97, 0x98, 0xF0,
     0xF1, 0xF2, 0xF3, 0xF4, 0xF5, 0xF6, 0xF7, 0xF8, 0xA0, 0xA1, 0xA2, 0xA3, 0xA4, 0xA5, 0xA6,
     0xA7, 0xA8, 0xA9, 0xB0, 0xB1, 0xB2, 0xB3, 0xC0, 0xC1, 0xC2, 0xC3, 0xC4, 0xC5, 0xC6, 0xE0,
     0xE1, 0xE2, 0xE3 ]

private def codeToStepOpcMap : Std.HashMap UInt32 StepOpc := Id.run do
  let mut m : Std.HashMap UInt32 StepOpc := {}
  for i in [0:stepOpcCodes.size] do
    m := m.insert stepOpcCodes[i]!.toUInt32 (StepOpc.ofNat i)
  return m

namespace StepOpc

/-- Wire step opcode (`< 0x10000`) for `StepOpc`. -/
public def toCode (opc : StepOpc) : UInt32 :=
  (stepOpcCodes.getD opc.ctorIdx 0).toUInt32

/-- Decode a 16-bit wire opcode to `StepOpc`. -/
public def ofCode? (code : UInt32) : Option StepOpc :=
  codeToStepOpcMap[code]?

end StepOpc

/-- Sentinel `u32` value (`NONE = 0xFFFFFFFF`) in `CPC1` wire records. -/
public def wireNoneU32 : UInt32 := Wire.noneId

/-- Typed `u32` argument word of a lowered `CPC1` step, distinguishing raw words (indices,
polarity flags, assert/lemma slots, RARE rule IDs, `NONE`) from `RawTermId`s that `Emit`
permutes into final topological `(PROB, CERT)` `TermId`s. -/
public inductive StepArg where
  | rawWord (w : UInt32)
  | termId (tid : UInt32)
  deriving BEq, Inhabited

/-- Lowered `CPC1` step record prior to final `TermId` topological remapping. -/
public structure LoweredStep where
  opc : StepOpc
  flags : UInt16 := 0
  concl : UInt32
  premises : Array UInt32 := #[]
  args : Array StepArg := #[]
  deriving Inhabited

/-- Canonicalize a CPC rule name by replacing `-` with `_` in one byte pass. -/
public def canonRuleName (raw : String) : String := Id.run do
  let bs := raw.toUTF8
  let mut hasDash := false
  for i in [0:bs.size] do
    if bs[i]! == 0x2D then
      hasDash := true
  if !hasDash then
    return raw
  let mut out := ByteArray.emptyWithCapacity bs.size
  for i in [0:bs.size] do
    let b := bs[i]!
    out := out.push (if b == 0x2D then 0x5F else b)
  return (String.fromUTF8? out).getD raw

/-- Phase/family classification of a canonicalized CPC rule name. -/
private inductive RuleClass where
  | scope
  | phase1 (opc : StepOpc)
  | phase2 (opc : StepOpc)
  | phase3 (opc : StepOpc)
  | rare (canonName : String)
  | trust

private def phase1RuleMap : Std.HashMap String StepOpc :=
  Std.HashMap.ofList
    [ ("refl", .refl), ("symm", .symm), ("trans", .trans)
    , ("cong", .cong), ("nary_cong", .naryCong), ("eq_resolve", .eqResolve)
    , ("true_intro", .trueIntro), ("true_elim", .trueElim)
    , ("false_intro", .falseIntro), ("false_elim", .falseElim), ("eq_refl", .eqRefl)
    , ("and_intro", .andIntro), ("and_elim", .andElim), ("implies_elim", .impliesElim)
    , ("modus_ponens", .modusPonens), ("contra", .contra), ("split", .split)
    , ("process_scope", .processScope), ("ite_eq", .iteEq)
    , ("not_not_elim", .notNotElim)
    , ("not_implies_elim1", .notImpliesElim1), ("not_implies_elim2", .notImpliesElim2)
    , ("not_or_elim", .notOrElim), ("not_and", .notAnd)
    , ("not_equiv_elim1", .notEquivElim1), ("not_equiv_elim2", .notEquivElim2)
    , ("not_xor_elim1", .notXorElim1), ("not_xor_elim2", .notXorElim2)
    , ("not_ite_elim1", .notIteElim1), ("not_ite_elim2", .notIteElim2)
    , ("xor_elim1", .xorElim1), ("xor_elim2", .xorElim2)
    , ("ite_elim1", .iteElim1), ("ite_elim2", .iteElim2)
    , ("equiv_elim1", .equivElim1), ("equiv_elim2", .equivElim2)
    , ("cnf_and_pos", .cnfAndPos), ("cnf_and_neg", .cnfAndNeg)
    , ("cnf_or_pos", .cnfOrPos), ("cnf_or_neg", .cnfOrNeg)
    , ("cnf_implies_pos", .cnfImpliesPos)
    , ("cnf_implies_neg1", .cnfImpliesNeg1), ("cnf_implies_neg2", .cnfImpliesNeg2)
    , ("cnf_xor_pos1", .cnfXorPos1), ("cnf_xor_pos2", .cnfXorPos2)
    , ("cnf_xor_neg1", .cnfXorNeg1), ("cnf_xor_neg2", .cnfXorNeg2)
    , ("cnf_ite_pos1", .cnfItePos1), ("cnf_ite_pos2", .cnfItePos2), ("cnf_ite_pos3", .cnfItePos3)
    , ("cnf_ite_neg1", .cnfIteNeg1), ("cnf_ite_neg2", .cnfIteNeg2), ("cnf_ite_neg3", .cnfIteNeg3)
    , ("cnf_equiv_pos1", .cnfEquivPos1), ("cnf_equiv_pos2", .cnfEquivPos2)
    , ("cnf_equiv_neg1", .cnfEquivNeg1), ("cnf_equiv_neg2", .cnfEquivNeg2)
    , ("bool_impl_false1", .boolImplFalse1)
    , ("bool_impl_true2", .boolImplTrue2)
    , ("bool_double_not_elim", .boolDoubleNotElim), ("ite_else_false", .iteElseFalse)
    , ("resolution", .resolution), ("chain_resolution", .chainResolution)
    , ("chain_m_resolution", .chainMResolution)
    , ("factoring", .factoring), ("reordering", .reordering)
    , ("evaluate", .eval1), ("distinct_values", .distinctValues)
    , ("distinct_card_conflict", .distinctCardConflict), ("absorb", .absorb)
    , ("aci_norm", .subAc) ]

private def phase2RuleMap : Std.HashMap String StepOpc :=
  Std.HashMap.ofList
    [ ("bv_bitblast_step", .subArt)
    , ("arith_sum_ub", .arithSumUb), ("arith_mult_pos", .arithMultPos)
    , ("arith_mult_neg", .arithMultNeg)
    , ("int_tight_ub", .intTightUb), ("int_tight_lb", .intTightLb)
    , ("arith_trichotomy", .arithTrichotomy), ("arith_mult_sign", .arithMultSign)
    , ("arith_mult_tangent", .arithMultTangent)
    , ("arith_mult_abs_comparison", .arithMultAbsComparison)
    , ("arith_reduction", .arithReduction)
    , ("arith_elim_lt", .arithElimLt), ("arith_elim_leq", .arithElimLeq)
    , ("arith_leq_norm", .arithLeqNorm), ("arith_geq_norm2", .arithGeqNorm2)
    , ("arith_poly_norm", .arithPolyNorm), ("arith_poly_norm_rel", .arithPolyNormRel)
    , ("bv_poly_norm", .bvPolyNorm), ("bv_poly_norm_eq", .bvPolyNormEq)
    , ("bv_repeat_elim", .bvRepeatElim), ("bv_bitwise_slicing", .bvBitwiseSlicing)
    , ("bv_umulo_elim", .bvUmuloElim), ("bv_smulo_elim", .bvSmuloElim)
    , ("bv_concat_merge_const", .bvConcatMergeConst)
    , ("ubv_to_int_elim", .ubvToIntElim), ("int_to_bv_elim", .intToBvElim)
    , ("uf_int2bv_bv2nat", .ufInt2BvBv2Nat), ("uf_bv2nat_geq_elim", .ufBv2NatGeqElim)
    , ("uf_sbv_to_int_elim", .ufSbvToIntElim) ]

private def phase3RuleMap : Std.HashMap String StepOpc :=
  Std.HashMap.ofList
    [ ("arrays_read_over_write", .arraysReadOverWrite)
    , ("arrays_read_over_write_contra", .arraysReadOverWriteContra)
    , ("arrays_read_over_write_1", .arraysReadOverWrite1)
    , ("arrays_ext", .arraysExt)
    , ("instantiate", .instantiate), ("skolemize", .skolemize)
    , ("skolem_intro", .skolemIntro), ("alpha_equiv", .alphaEquiv)
    , ("beta_reduce", .betaReduce), ("exists_elim", .existsElim), ("gen", .gen)
    , ("string_length_pos", .stringLengthPos)
    , ("string_length_non_empty", .stringLengthNonEmpty)
    , ("string_code_inj", .stringCodeInj), ("string_seq_unit_inj", .stringSeqUnitInj) ]

/-- Classify a raw CPC `:rule` name into its `RuleClass`. -/
private def classifyRule (rawName : String) : RuleClass :=
  let c := canonRuleName rawName
  if c == "scope" then .scope
  else if c == "trust" then .trust
  else if let some opc := phase1RuleMap[c]? then .phase1 opc
  else if let some opc := phase2RuleMap[c]? then .phase2 opc
  else if let some opc := phase3RuleMap[c]? then .phase3 opc
  else .rare c

/-- True iff `rawName` (after `-` → `_` canonicalization) belongs to the Family A/B
Phase-1 constructor rule set (`scope` + `phase1RuleMap`). -/
public def isFamilyABRule (rawName : String) : Bool :=
  let c := canonRuleName rawName
  c == "scope" || phase1RuleMap.contains c

/-- Policy controlling which proof rules are emitted natively vs lowered to `PROB.LEMMA`
(`StepOpc.lemma`) holes in `Stage1.Lower`. -/
public inductive HolesMode where
  /-- Phase 0.7 `Ref` skeleton mode: only control (`ASSUME`, `PUSH`, `POP`/`scope`) is native;
  every `step` rule becomes a `LEMMA` hole. -/
  | controlOnlyHoles
  /-- Phase 1 default holes mode: `scope` + all Family A+B constructors (58 hole-free corpus
  proofs, 88.29% steps) are native; remaining rules become `LEMMA` holes. -/
  | phase1Holes
  /-- Phase 1 strict mode: `scope` + Family A+B constructors only; any hole rule fails closed. -/
  | phase1Strict
  /-- Phases 1–3 + RARE opcodes native; only `trust` becomes a `LEMMA` hole. -/
  | allOpcodesHoles
  /-- Strict full mode: Phases 1–3 + RARE opcodes native; `trust` fails closed. -/
  | strictNoHoles
  deriving Inhabited

/-- Decision returned by `resolveRulePolicy` for a non-`scope` `step` rule. -/
public inductive RuleDecision where
  | native (opc : StepOpc)
  | rareCall (canonName : String)
  | holeLemma
  | reject (reason : String)
  deriving Inhabited

/-- Determine whether `rawRule` lowers to a native opcode, RARE call, `LEMMA` hole, or
fail-closed error under `mode`. -/
public def resolveRulePolicy (mode : HolesMode) (rawRule : String) : RuleDecision :=
  let cls := classifyRule rawRule
  match mode, cls with
  | _, .scope => .reject "'scope' rule is only valid on 'step-pop'"
  | .controlOnlyHoles, _ => .holeLemma
  | .phase1Holes, .phase1 opc => .native opc
  | .phase1Holes, _ => .holeLemma
  | .phase1Strict, .phase1 opc => .native opc
  | .phase1Strict, _ =>
    .reject s!"rule '{rawRule}' is outside Phase 1 Family A+B constructors (strict mode)"
  | .allOpcodesHoles, .phase1 opc => .native opc
  | .allOpcodesHoles, .phase2 opc => .native opc
  | .allOpcodesHoles, .phase3 opc => .native opc
  | .allOpcodesHoles, .rare cname => .rareCall cname
  | .allOpcodesHoles, .trust => .holeLemma
  | .strictNoHoles, .phase1 opc => .native opc
  | .strictNoHoles, .phase2 opc => .native opc
  | .strictNoHoles, .phase3 opc => .native opc
  | .strictNoHoles, .rare cname => .rareCall cname
  | .strictNoHoles, .trust =>
    .reject "unhealed 'trust' step rejected in strictNoHoles mode"

/-- Exact step-level telemetry collected during `Stage1.Lower`. -/
public structure HolesStats where
  totalRuleSteps : Nat := 0
  coveredSteps : Nat := 0
  holeSteps : Nat := 0
  coveredRules : Std.HashMap String Nat := {}
  holeRules : Std.HashMap String Nat := {}
  deriving Inhabited

namespace HolesStats

/-- Record one natively lowered rule step (including `step-pop :rule scope`). -/
public def recordCovered (s : HolesStats) (canonRule : String) : HolesStats :=
  let prev := s.coveredRules.getD canonRule 0
  { s with
    totalRuleSteps := s.totalRuleSteps + 1
    coveredSteps := s.coveredSteps + 1
    coveredRules := s.coveredRules.insert canonRule (prev + 1) }

/-- Record one rule step lowered to `StepOpc.lemma` (`PROB.LEMMA`). -/
public def recordHole (s : HolesStats) (canonRule : String) : HolesStats :=
  let prev := s.holeRules.getD canonRule 0
  { s with
    totalRuleSteps := s.totalRuleSteps + 1
    holeSteps := s.holeSteps + 1
    holeRules := s.holeRules.insert canonRule (prev + 1) }

end HolesStats

end LeanQbe.T.Examples.Cpc.Stage1
