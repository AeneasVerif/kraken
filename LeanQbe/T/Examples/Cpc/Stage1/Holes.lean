/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Std.Data.HashMap.Basic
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
set_option genSizeOfSpec false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Examples.Cpc.Stage1

/-- `CPC1` step opcodes (`opc` in low 16 bits of `Step.w0`), packed as an unboxed `UInt8` tag
(`0..123`) to avoid quadratic 124-constructor recursor/matcher `.olean` bloat. Grouped by phase
and rule family so integration with `Wire.Opcodes` is a direct 1-to-1 constant alias. Notice
`trust` intentionally has no opcode. -/
public structure StepOpc where
  val : UInt8
  deriving DecidableEq, BEq, Hashable, Inhabited

namespace StepOpc

@[expose] public def ofNat (n : Nat) : StepOpc := ⟨n.toUInt8⟩

-- Control (`PR 1.2`, 0x01..0x04)
@[match_pattern, expose] public def assume : StepOpc := ⟨0⟩
@[match_pattern, expose] public def lemma : StepOpc := ⟨1⟩
@[match_pattern, expose] public def push : StepOpc := ⟨2⟩
@[match_pattern, expose] public def pop : StepOpc := ⟨3⟩
-- EqCore (`PR 1.3`, 0x10..0x1A)
@[match_pattern, expose] public def refl : StepOpc := ⟨4⟩
@[match_pattern, expose] public def symm : StepOpc := ⟨5⟩
@[match_pattern, expose] public def trans : StepOpc := ⟨6⟩
@[match_pattern, expose] public def cong : StepOpc := ⟨7⟩
@[match_pattern, expose] public def naryCong : StepOpc := ⟨8⟩
@[match_pattern, expose] public def eqResolve : StepOpc := ⟨9⟩
@[match_pattern, expose] public def trueIntro : StepOpc := ⟨10⟩
@[match_pattern, expose] public def trueElim : StepOpc := ⟨11⟩
@[match_pattern, expose] public def falseIntro : StepOpc := ⟨12⟩
@[match_pattern, expose] public def falseElim : StepOpc := ⟨13⟩
@[match_pattern, expose] public def eqRefl : StepOpc := ⟨14⟩
-- BoolElim & Cnf (`PR 1.4`, 0x20..0x5F)
@[match_pattern, expose] public def andIntro : StepOpc := ⟨15⟩
@[match_pattern, expose] public def andElim : StepOpc := ⟨16⟩
@[match_pattern, expose] public def impliesElim : StepOpc := ⟨17⟩
@[match_pattern, expose] public def modusPonens : StepOpc := ⟨18⟩
@[match_pattern, expose] public def contra : StepOpc := ⟨19⟩
@[match_pattern, expose] public def split : StepOpc := ⟨20⟩
@[match_pattern, expose] public def processScope : StepOpc := ⟨21⟩
@[match_pattern, expose] public def iteEq : StepOpc := ⟨22⟩
@[match_pattern, expose] public def notNotElim : StepOpc := ⟨23⟩
@[match_pattern, expose] public def notImpliesElim1 : StepOpc := ⟨24⟩
@[match_pattern, expose] public def notImpliesElim2 : StepOpc := ⟨25⟩
@[match_pattern, expose] public def notOrElim : StepOpc := ⟨26⟩
@[match_pattern, expose] public def notAnd : StepOpc := ⟨27⟩
@[match_pattern, expose] public def notEquivElim1 : StepOpc := ⟨28⟩
@[match_pattern, expose] public def notEquivElim2 : StepOpc := ⟨29⟩
@[match_pattern, expose] public def notXorElim1 : StepOpc := ⟨30⟩
@[match_pattern, expose] public def notXorElim2 : StepOpc := ⟨31⟩
@[match_pattern, expose] public def notIteElim1 : StepOpc := ⟨32⟩
@[match_pattern, expose] public def notIteElim2 : StepOpc := ⟨33⟩
@[match_pattern, expose] public def xorElim1 : StepOpc := ⟨34⟩
@[match_pattern, expose] public def xorElim2 : StepOpc := ⟨35⟩
@[match_pattern, expose] public def iteElim1 : StepOpc := ⟨36⟩
@[match_pattern, expose] public def iteElim2 : StepOpc := ⟨37⟩
@[match_pattern, expose] public def equivElim1 : StepOpc := ⟨38⟩
@[match_pattern, expose] public def equivElim2 : StepOpc := ⟨39⟩
@[match_pattern, expose] public def cnfAndPos : StepOpc := ⟨40⟩
@[match_pattern, expose] public def cnfAndNeg : StepOpc := ⟨41⟩
@[match_pattern, expose] public def cnfOrPos : StepOpc := ⟨42⟩
@[match_pattern, expose] public def cnfOrNeg : StepOpc := ⟨43⟩
@[match_pattern, expose] public def cnfImpliesPos : StepOpc := ⟨44⟩
@[match_pattern, expose] public def cnfImpliesNeg1 : StepOpc := ⟨45⟩
@[match_pattern, expose] public def cnfImpliesNeg2 : StepOpc := ⟨46⟩
@[match_pattern, expose] public def cnfXorPos1 : StepOpc := ⟨47⟩
@[match_pattern, expose] public def cnfXorPos2 : StepOpc := ⟨48⟩
@[match_pattern, expose] public def cnfXorNeg1 : StepOpc := ⟨49⟩
@[match_pattern, expose] public def cnfXorNeg2 : StepOpc := ⟨50⟩
@[match_pattern, expose] public def cnfItePos1 : StepOpc := ⟨51⟩
@[match_pattern, expose] public def cnfItePos2 : StepOpc := ⟨52⟩
@[match_pattern, expose] public def cnfItePos3 : StepOpc := ⟨53⟩
@[match_pattern, expose] public def cnfIteNeg1 : StepOpc := ⟨54⟩
@[match_pattern, expose] public def cnfIteNeg2 : StepOpc := ⟨55⟩
@[match_pattern, expose] public def cnfIteNeg3 : StepOpc := ⟨56⟩
@[match_pattern, expose] public def cnfEquivPos1 : StepOpc := ⟨57⟩
@[match_pattern, expose] public def cnfEquivPos2 : StepOpc := ⟨58⟩
@[match_pattern, expose] public def cnfEquivNeg1 : StepOpc := ⟨59⟩
@[match_pattern, expose] public def cnfEquivNeg2 : StepOpc := ⟨60⟩
@[match_pattern, expose] public def boolImplFalse1 : StepOpc := ⟨61⟩
@[match_pattern, expose] public def boolImplTrue2 : StepOpc := ⟨62⟩
@[match_pattern, expose] public def boolDoubleNotElim : StepOpc := ⟨63⟩
@[match_pattern, expose] public def iteElseFalse : StepOpc := ⟨64⟩
-- Clause (`PR 1.5`, 0x60..0x64)
@[match_pattern, expose] public def resolution : StepOpc := ⟨65⟩
@[match_pattern, expose] public def chainResolution : StepOpc := ⟨66⟩
@[match_pattern, expose] public def chainMResolution : StepOpc := ⟨67⟩
@[match_pattern, expose] public def factoring : StepOpc := ⟨68⟩
@[match_pattern, expose] public def reordering : StepOpc := ⟨69⟩
-- Eval1 (`PR 1.6`, 0x70..0x73)
@[match_pattern, expose] public def eval1 : StepOpc := ⟨70⟩
@[match_pattern, expose] public def distinctValues : StepOpc := ⟨71⟩
@[match_pattern, expose] public def distinctCardConflict : StepOpc := ⟨72⟩
@[match_pattern, expose] public def absorb : StepOpc := ⟨73⟩
-- RARE VM & `SUB_*` engine bridges (`PR 1.7..1.9, 2.4, 2.11..2.12`, 0x80..0x85)
@[match_pattern, expose] public def rare : StepOpc := ⟨74⟩
@[match_pattern, expose] public def subAc : StepOpc := ⟨75⟩
@[match_pattern, expose] public def subCc : StepOpc := ⟨76⟩
@[match_pattern, expose] public def subLrat : StepOpc := ⟨77⟩
@[match_pattern, expose] public def subLfk : StepOpc := ⟨78⟩
@[match_pattern, expose] public def subBvp : StepOpc := ⟨79⟩
@[match_pattern, expose] public def subArt : StepOpc := ⟨80⟩
-- Phase 2 Arith & BV structural (`PR 2.8..2.10`, 0xA0..0xBB)
@[match_pattern, expose] public def arithSumUb : StepOpc := ⟨81⟩
@[match_pattern, expose] public def arithMultPos : StepOpc := ⟨82⟩
@[match_pattern, expose] public def arithMultNeg : StepOpc := ⟨83⟩
@[match_pattern, expose] public def intTightUb : StepOpc := ⟨84⟩
@[match_pattern, expose] public def intTightLb : StepOpc := ⟨85⟩
@[match_pattern, expose] public def arithTrichotomy : StepOpc := ⟨86⟩
@[match_pattern, expose] public def arithMultSign : StepOpc := ⟨87⟩
@[match_pattern, expose] public def arithMultTangent : StepOpc := ⟨88⟩
@[match_pattern, expose] public def arithMultAbsComparison : StepOpc := ⟨89⟩
@[match_pattern, expose] public def arithReduction : StepOpc := ⟨90⟩
@[match_pattern, expose] public def arithElimLt : StepOpc := ⟨91⟩
@[match_pattern, expose] public def arithElimLeq : StepOpc := ⟨92⟩
@[match_pattern, expose] public def arithLeqNorm : StepOpc := ⟨93⟩
@[match_pattern, expose] public def arithGeqNorm2 : StepOpc := ⟨94⟩
@[match_pattern, expose] public def arithPolyNorm : StepOpc := ⟨95⟩
@[match_pattern, expose] public def arithPolyNormRel : StepOpc := ⟨96⟩
@[match_pattern, expose] public def bvPolyNorm : StepOpc := ⟨97⟩
@[match_pattern, expose] public def bvPolyNormEq : StepOpc := ⟨98⟩
@[match_pattern, expose] public def bvRepeatElim : StepOpc := ⟨99⟩
@[match_pattern, expose] public def bvBitwiseSlicing : StepOpc := ⟨100⟩
@[match_pattern, expose] public def bvUmuloElim : StepOpc := ⟨101⟩
@[match_pattern, expose] public def bvSmuloElim : StepOpc := ⟨102⟩
@[match_pattern, expose] public def bvConcatMergeConst : StepOpc := ⟨103⟩
@[match_pattern, expose] public def ubvToIntElim : StepOpc := ⟨104⟩
@[match_pattern, expose] public def intToBvElim : StepOpc := ⟨105⟩
@[match_pattern, expose] public def ufInt2BvBv2Nat : StepOpc := ⟨106⟩
@[match_pattern, expose] public def ufBv2NatGeqElim : StepOpc := ⟨107⟩
@[match_pattern, expose] public def ufSbvToIntElim : StepOpc := ⟨108⟩
-- Phase 3 Arrays, Quantifiers & Strings (`PR 3.1..3.8`, 0xC0..0xCE)
@[match_pattern, expose] public def arraysReadOverWrite : StepOpc := ⟨109⟩
@[match_pattern, expose] public def arraysReadOverWriteContra : StepOpc := ⟨110⟩
@[match_pattern, expose] public def arraysReadOverWrite1 : StepOpc := ⟨111⟩
@[match_pattern, expose] public def arraysExt : StepOpc := ⟨112⟩
@[match_pattern, expose] public def instantiate : StepOpc := ⟨113⟩
@[match_pattern, expose] public def skolemize : StepOpc := ⟨114⟩
@[match_pattern, expose] public def skolemIntro : StepOpc := ⟨115⟩
@[match_pattern, expose] public def alphaEquiv : StepOpc := ⟨116⟩
@[match_pattern, expose] public def betaReduce : StepOpc := ⟨117⟩
@[match_pattern, expose] public def existsElim : StepOpc := ⟨118⟩
@[match_pattern, expose] public def gen : StepOpc := ⟨119⟩
@[match_pattern, expose] public def stringLengthPos : StepOpc := ⟨120⟩
@[match_pattern, expose] public def stringLengthNonEmpty : StepOpc := ⟨121⟩
@[match_pattern, expose] public def stringCodeInj : StepOpc := ⟨122⟩
@[match_pattern, expose] public def stringSeqUnitInj : StepOpc := ⟨123⟩

end StepOpc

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
  Std.Format.text
    ("LeanQbe.T.Examples.Cpc.Stage1.StepOpc." ++ stepOpcNamesArr.getD opc.val.toNat "")

public instance : Repr StepOpc := ⟨StepOpc.reprPrec⟩

private def hexNibble (b : UInt8) : UInt16 :=
  if b ≥ 0x30 && b ≤ 0x39 then (b - 0x30).toUInt16
  else if b ≥ 0x41 && b ≤ 0x46 then (b - 0x37).toUInt16
  else if b ≥ 0x61 && b ≤ 0x66 then (b - 0x57).toUInt16
  else 0

private def stepOpcCodesHex : String :=
  "01020304101112131415161718191A202122232425373826292A28272D2E313235362F3033342B2C" ++
  "404142434445464B4C4D4E4F50515253544748494A3A3B393C606162636470717273000000000000" ++
  "00909192939495969798F0F1F2F3F4F5F6F7F8A0A1A2A3A4A5A6A7A8A9B0B1B2B3C0C1C2C3C4C5C6" ++
  "E0E1E2E3"

private def stepOpcCodes : Array UInt16 := Id.run do
  let bs := stepOpcCodesHex.toUTF8
  let n := bs.size / 2
  let mut out : Array UInt16 := Array.emptyWithCapacity n
  for i in [0:n] do
    let v := (hexNibble bs[2 * i]! <<< 4) ||| hexNibble bs[2 * i + 1]!
    out := out.push v
  let wireOps : Array UInt16 :=
    #[ Wire.StepOp.rare.toUInt16, Wire.StepOp.subAc.toUInt16, Wire.StepOp.subCc.toUInt16
     , Wire.StepOp.subLrat.toUInt16, Wire.StepOp.subLfk.toUInt16
     , Wire.StepOp.subBvp.toUInt16, Wire.StepOp.subArt.toUInt16 ]
  for j in [0:wireOps.size] do
    out := out.set! (74 + j) wireOps[j]!
  return out

private def codeToStepOpcMap : Std.HashMap UInt32 StepOpc := Id.run do
  let mut m : Std.HashMap UInt32 StepOpc := {}
  for i in [0:stepOpcCodes.size] do
    m := m.insert stepOpcCodes[i]!.toUInt32 (StepOpc.ofNat i)
  return m

namespace StepOpc

/-- Wire step opcode (`< 0x10000`) for `StepOpc`. -/
public def toCode (opc : StepOpc) : UInt32 :=
  (stepOpcCodes.getD opc.val.toNat 0).toUInt32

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

private def mkRuleMap (csv : String) (startIdx : Nat)
    (extra : Option (String × StepOpc) := none) : Std.HashMap String StepOpc := Id.run do
  let mut m : Std.HashMap String StepOpc := {}
  let mut idx := startIdx
  for name in csv.splitOn "," do
    m := m.insert name (StepOpc.ofNat idx)
    idx := idx + 1
  if let some (k, v) := extra then
    m := m.insert k v
  return m

private def phase1RulesCsv : String :=
  "refl,symm,trans,cong,nary_cong,eq_resolve,true_intro,true_elim,false_intro,false_elim," ++
  "eq_refl,and_intro,and_elim,implies_elim,modus_ponens,contra,split,process_scope,ite_eq," ++
  "not_not_elim,not_implies_elim1,not_implies_elim2,not_or_elim,not_and,not_equiv_elim1," ++
  "not_equiv_elim2,not_xor_elim1,not_xor_elim2,not_ite_elim1,not_ite_elim2,xor_elim1," ++
  "xor_elim2,ite_elim1,ite_elim2,equiv_elim1,equiv_elim2,cnf_and_pos,cnf_and_neg," ++
  "cnf_or_pos,cnf_or_neg,cnf_implies_pos,cnf_implies_neg1,cnf_implies_neg2,cnf_xor_pos1," ++
  "cnf_xor_pos2,cnf_xor_neg1,cnf_xor_neg2,cnf_ite_pos1,cnf_ite_pos2,cnf_ite_pos3," ++
  "cnf_ite_neg1,cnf_ite_neg2,cnf_ite_neg3,cnf_equiv_pos1,cnf_equiv_pos2,cnf_equiv_neg1," ++
  "cnf_equiv_neg2,bool_impl_false1,bool_impl_true2,bool_double_not_elim,ite_else_false," ++
  "resolution,chain_resolution,chain_m_resolution,factoring,reordering,evaluate," ++
  "distinct_values,distinct_card_conflict,absorb"

private def phase2RulesCsv : String :=
  "bv_bitblast_step,arith_sum_ub,arith_mult_pos,arith_mult_neg,int_tight_ub,int_tight_lb," ++
  "arith_trichotomy,arith_mult_sign,arith_mult_tangent,arith_mult_abs_comparison," ++
  "arith_reduction,arith_elim_lt,arith_elim_leq,arith_leq_norm,arith_geq_norm2," ++
  "arith_poly_norm,arith_poly_norm_rel,bv_poly_norm,bv_poly_norm_eq,bv_repeat_elim," ++
  "bv_bitwise_slicing,bv_umulo_elim,bv_smulo_elim,bv_concat_merge_const,ubv_to_int_elim," ++
  "int_to_bv_elim,uf_int2bv_bv2nat,uf_bv2nat_geq_elim,uf_sbv_to_int_elim"

private def phase3RulesCsv : String :=
  "arrays_read_over_write,arrays_read_over_write_contra,arrays_read_over_write_1," ++
  "arrays_ext,instantiate,skolemize,skolem_intro,alpha_equiv,beta_reduce,exists_elim,gen," ++
  "string_length_pos,string_length_non_empty,string_code_inj,string_seq_unit_inj"

private def phase1RuleMap : Std.HashMap String StepOpc :=
  mkRuleMap phase1RulesCsv 4 (some ("aci_norm", .subAc))

private def phase2RuleMap : Std.HashMap String StepOpc :=
  mkRuleMap phase2RulesCsv 80

private def phase3RuleMap : Std.HashMap String StepOpc :=
  mkRuleMap phase3RulesCsv 109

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
