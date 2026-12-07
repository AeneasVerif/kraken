/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Rare.Match
import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.Rare.Match
meta import LeanQbeTest.T.Common.AxiomAudit

/-!
# `Cpc.RareCoreTest`: Unit, Round-Trip, Positive/Negative Matching & `<= std3` Axiom Tests

Comprehensive standalone verification suite for CPC Phase 2 PR 2.1-PREP
(`Rare/{Pat,Bytecode,BytecodeLemmas,Rom,Match}`):
1. Encode/decode round-trip (`decodeRule (encodeRule r) == some r` and `"CPCR"` `decodeRomRule`)
   across 30 real Bool / ITE / Eq / BitVec / Arith / Real / Seq RARE rules exercising 100% of
   all 17 `cpc_rare_vm` opcodes, all 8 RPN `ExprOp`s, all 5 `BvxKind`s, all 6 `SortGuard`s,
   all 4 `NumRel`s, and all 8 `LitPred`s.
2. Positive & negative matching tests (`rareVmExec` and `rareVmExecStep`) including non-linear
   variable equality, variadic `APPV` + `LIST` + Eunoia singleton elimination (`se = true`) +
   empty `nil(op, sort)` spines (`total = 0`), conditional premises (`PREM`), and 128-bit wide
   BitVec literals.
3. Fail-closed adversarial rejection tests: `u64` RPN overflow (`ADD`, `MUL`, `POW2`), unsigned
   underflow (`SUB`), div/mod-by-zero, `NUMV` out-of-range (`< 0`, `>= 2^64`), cursor stack
   depth `> 16` overflow, `LIST` outside `APPV`, and corrupted `"CPCR"` headers.
4. Kernel `#print axioms` and `AxiomAudit.checkAllowedAxioms` verifying `<= std3`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareCoreTest

open LeanQbe.T.Examples.Cpc.Rare
open LeanQbeTest.T.Common.AxiomAudit

/-! ## 1. Operator Tags & Hash-Consed Test `DagView` Builder -/

private def opEq : UInt16 := 1
private def opTrue : UInt16 := 2
private def opFalse : UInt16 := 3
private def opNot : UInt16 := 4
private def opAnd : UInt16 := 5
private def opOr : UInt16 := 6
private def opImpl : UInt16 := 7
private def opXor : UInt16 := 8
private def opIte : UInt16 := 9

private def opBvNot : UInt16 := 20
private def opBvXor : UInt16 := 21
private def opBvAdd : UInt16 := 22
private def opBvMul : UInt16 := 23
private def opBvNeg : UInt16 := 24
private def opBvUdiv : UInt16 := 25
private def opBvUle : UInt16 := 26
private def opBvComp : UInt16 := 27
private def opConcat : UInt16 := 28
private def opExtract : UInt16 := 29
private def opZeroExt : UInt16 := 30
private def opRotLeft : UInt16 := 31

private def opIntLt : UInt16 := 40
private def opIntLe : UInt16 := 41
private def opIntAdd : UInt16 := 42
private def opIntNeg : UInt16 := 43
private def opDivTotal : UInt16 := 44
private def opRealAdd : UInt16 := 45
private def opSeqLen : UInt16 := 46
private def opSeqRev : UInt16 := 47

private def opSym : UInt16 := 100
private def opLit : UInt16 := 101

private structure TestNode where
  op : UInt16
  args : Array Nat
  bitWidth : Nat
  constVal : Option Int
  sort : SortTag
  deriving Repr, Inhabited

private structure DagBuilder where
  nodes : Array TestNode := #[]

private def DagBuilder.push (b : DagBuilder) (n : TestNode) : DagBuilder × Nat :=
  let id := b.nodes.size
  ({ nodes := b.nodes.push n }, id)

private def DagBuilder.mkVar (b : DagBuilder) (tag : UInt16) (s : SortTag)
    (bw : Nat := 0) : DagBuilder × Nat :=
  b.push { op := opSym + tag, args := #[], bitWidth := bw, constVal := none, sort := s }

private def DagBuilder.mkConst (b : DagBuilder) (c : UInt16) (s : SortTag) : DagBuilder × Nat :=
  b.push { op := c, args := #[], bitWidth := 0, constVal := none, sort := s }

private def DagBuilder.mkInt (b : DagBuilder) (z : Int) : DagBuilder × Nat :=
  b.push { op := opLit, args := #[], bitWidth := 0, constVal := some z, sort := .int }

private def DagBuilder.mkBv (b : DagBuilder) (w : Nat) (z : Int) : DagBuilder × Nat :=
  b.push { op := opLit, args := #[], bitWidth := w, constVal := some z, sort := .bv }

private def DagBuilder.mkApp (b : DagBuilder) (op : UInt16) (args : Array Nat)
    (s : SortTag) (bw : Nat := 0) : DagBuilder × Nat :=
  b.push { op := op, args := args, bitWidth := bw, constVal := none, sort := s }

private def DagBuilder.toView (b : DagBuilder) : DagView where
  nodeOp id := if h : id < b.nodes.size then b.nodes[id].op else 0
  nodeArgs id := if h : id < b.nodes.size then b.nodes[id].args else #[]
  nodeBitWidth id := if h : id < b.nodes.size then b.nodes[id].bitWidth else 0
  nodeConst id := if h : id < b.nodes.size then b.nodes[id].constVal else none
  nodeSort id := if h : id < b.nodes.size then b.nodes[id].sort else .other 0
  nodeIsNil op id :=
    if h : id < b.nodes.size then
      let nd := b.nodes[id]
      if op == opAnd then nd.op == opTrue && nd.args.size == 0 && nd.constVal.isNone
      else if op == opOr then nd.op == opFalse && nd.args.size == 0 && nd.constVal.isNone
      else if op == opBvXor then nd.bitWidth > 0 && nd.args.size == 0 && nd.constVal == some 0
      else nd.op == op && nd.args.size == 0 && nd.constVal.isNone
    else false

/-! ## 2. Library of 30 Real CPC RARE Rules Covering All 17 Opcodes & 8 RPN Ops -/

/-- 0. `eq_refl`: `(= t t) => true` (non-linear `VAR`). -/
private def r00_eq_refl : RewriteRule :=
  { name := "eq_refl"
    lhs := .app opEq [.var 0, .var 0]
    rhs := .const opTrue }

/-- 1. `eq_symm`: `(= t s) => (= s t)` (`SORT .same`). -/
private def r01_eq_symm : RewriteRule :=
  { name := "eq_symm"
    lhs := .app opEq [.var 0, .var 1]
    rhs := .app opEq [.var 1, .var 0]
    guards := [.sort 0 (.same 1)] }

/-- 2. `ite_eq_branch`: `(ite c x x) => x` (`SORT .bool`, non-linear `x`). -/
private def r02_ite_eq_branch : RewriteRule :=
  { name := "ite_eq_branch"
    lhs := .app opIte [.var 0, .var 1, .var 1]
    rhs := .var 1
    guards := [.sort 0 .bool] }

/-- 3. `ite_not_cond`: `(ite (not c) x y) => (ite c y x)`. -/
private def r03_ite_not_cond : RewriteRule :=
  { name := "ite_not_cond"
    lhs := .app opIte [.app opNot [.var 0], .var 1, .var 2]
    rhs := .app opIte [.var 0, .var 2, .var 1]
    guards := [.sort 0 .bool, .sort 1 (.same 2)] }

/-- 4. `ite_true_cond`: `(ite true x _) => x` (wildcard `Pat.wild 0`). -/
private def r04_ite_true_cond : RewriteRule :=
  { name := "ite_true_cond"
    lhs := .app opIte [.const opTrue, .var 0, .wild 0]
    rhs := .var 0 }

/-- 5. `ite_false_cond`: `(ite false _ y) => y` (wildcard `Pat.wild 0`). -/
private def r05_ite_false_cond : RewriteRule :=
  { name := "ite_false_cond"
    lhs := .app opIte [.const opFalse, .wild 0, .var 0]
    rhs := .var 0 }

/-- 6. `bool_double_not_elim`: `(not (not t)) => t`. -/
private def r06_bool_double_not : RewriteRule :=
  { name := "bool_double_not_elim"
    lhs := .app opNot [.app opNot [.var 0]]
    rhs := .var 0
    guards := [.sort 0 .bool] }

/-- 7. `bool_eq_true`: `(= t true) => t`. -/
private def r07_bool_eq_true : RewriteRule :=
  { name := "bool_eq_true"
    lhs := .app opEq [.var 0, .const opTrue]
    rhs := .var 0
    guards := [.sort 0 .bool] }

/-- 8. `bool_eq_nrefl`: `(= x (not x)) => false`. -/
private def r08_bool_eq_nrefl : RewriteRule :=
  { name := "bool_eq_nrefl"
    lhs := .app opEq [.var 0, .app opNot [.var 0]]
    rhs := .const opFalse
    guards := [.sort 0 .bool] }

/-- 9. `bool_impl_elim`: `(=> t s) => (or (not t) s)`. -/
private def r09_bool_impl_elim : RewriteRule :=
  { name := "bool_impl_elim"
    lhs := .app opImpl [.var 0, .var 1]
    rhs := .app opOr [.app opNot [.var 0], .var 1]
    guards := [.sort 0 .bool, .sort 1 .bool] }

/-- 10. `bool_xor_refl`: `(xor x x) => false`. -/
private def r10_bool_xor_refl : RewriteRule :=
  { name := "bool_xor_refl"
    lhs := .app opXor [.var 0, .var 0]
    rhs := .const opFalse
    guards := [.sort 0 .bool] }

/-- 11. `bool_not_true` (conditional premise!): `(= t false) ⊢ (not t) => true`. -/
private def r11_bool_not_true : RewriteRule :=
  { name := "bool_not_true"
    lhs := .app opNot [.var 0]
    rhs := .const opTrue
    prems := [.app opEq [.var 0, .const opFalse]]
    guards := [.sort 0 .bool] }

/-- 12. `bool_implies_or_distrib`: `(=> (or y ys) z) => (and (=> y z) (=> (or ys) z))`
(`APPV` + `LIST` + Eunoia singleton elimination `se = true`, blocking `diamond17`!). -/
private def r12_bool_implies_or_distrib : RewriteRule :=
  { name := "bool_implies_or_distrib"
    lhs := .app opImpl [.appv opOr true [.var 0, .list 0], .var 1]
    rhs := .app opAnd [
      .app opImpl [.var 0, .var 1],
      .app opImpl [.appv opOr true [.list 0], .var 1]]
    guards := [.sort 0 .bool, .sort 1 .bool] }

/-- 13. `bv_xor_duplicate`: `(bvxor x x) => (@bv 0 w)` (`WIDTH` + `BVX .zero`). -/
private def r13_bv_xor_duplicate : RewriteRule :=
  { name := "bv_xor_duplicate"
    lhs := .app opBvXor [.var 0, .var 0]
    rhs := .withGuard (.width 0 0) (.bvx .zero [] [.pushr 0]) }

/-- 14. `bv_udiv_zero`: `(bvudiv x (@bv 0 w)) => (@bv ones w)`
(`BVLIT` + `GLIT .zero` + `BVX .ones`). -/
private def r14_bv_udiv_zero : RewriteRule :=
  { name := "bv_udiv_zero"
    lhs := .app opBvUdiv [.var 0, .bvlit 1 0]
    rhs := .bvx .ones [] [.pushr 0]
    guards := [.width 0 0, .glit .zero 1 []] }

/-- 15. `bv_udiv_one`: `(bvudiv x (@bv 1 w)) => x` (`BVLIT` + `GLIT .one`). -/
private def r15_bv_udiv_one : RewriteRule :=
  { name := "bv_udiv_one"
    lhs := .app opBvUdiv [.var 0, .bvlit 1 0]
    rhs := .var 0
    guards := [.width 0 0, .glit .one 1 []] }

/-- 16. `bv_ule_max`: `(bvule x (@bv ones w)) => true` (`BVLIT` + `GLIT .ones`, wide 128-bit!). -/
private def r16_bv_ule_max : RewriteRule :=
  { name := "bv_ule_max"
    lhs := .app opBvUle [.var 0, .bvlit 1 0]
    rhs := .const opTrue
    guards := [.width 0 0, .glit .ones 1 []] }

/-- 17. `bv_xor_ones`: `(bvxor xs (bvones w) zs) => (bvnot (bvxor xs zs))`
(`APPV` + 2 `LIST`s + `se = true` + `total = 0` nil!). -/
private def r17_bv_xor_ones : RewriteRule :=
  { name := "bv_xor_ones"
    lhs := .appv opBvXor true [.list 0, .bvlit 0 0, .list 1]
    rhs := .app opBvNot [.appv opBvXor true [.list 0, .list 1]]
    guards := [.glit .ones 0 []] }

/-- 18. `bv_zero_extend_eliminate`: `(zero_extend k x) => (concat (@bv 0 k) x)`. -/
private def r18_bv_zero_extend_elim : RewriteRule :=
  { name := "bv_zero_extend_eliminate"
    lhs := .app opZeroExt [.num 0, .var 1]
    rhs := .withGuard (.numv 0 0) (.app opConcat [.bvx .zero [] [.pushr 0], .var 1])
    guards := [.sort 1 (.bv 1), .gnum .lt [.pushi 0] [.pushr 0]] }

/-- 19. `bv_extract_extract`: `(extract l k (extract j i x)) => (extract (i+l) (i+k) x)`. -/
private def r19_bv_extract_extract : RewriteRule :=
  { name := "bv_extract_extract"
    lhs := .app opExtract [.num 0, .num 1, .app opExtract [.num 2, .num 3, .var 4]]
    rhs :=
      .withGuard (.numv 0 0)
        (.withGuard (.numv 1 1)
          (.withGuard (.numv 2 2)
            (.withGuard (.numv 3 3)
              (.app opExtract [
                .numx [.pushr 3, .pushr 0, .add],
                .numx [.pushr 3, .pushr 1, .add],
                .var 4]))))
    guards := [
      .sort 4 (.bv 4),
      .gnum .le [.pushr 1] [.pushr 0],
      .gnum .le [.pushr 3, .pushr 0, .add] [.pushr 2],
      .gnum .lt [.pushr 2] [.pushr 4]] }

/-- 20. `bv_udiv_pow2_not_one`:
`(bvudiv x (@bv (2^p) w)) => (concat (@bv 0 p) (extract (w-1) p x))`
(uses `GLIT .pow2`, `GLIT .zero`, `SUB`, `BVLIT`). -/
private def r20_bv_udiv_pow2 : RewriteRule :=
  { name := "bv_udiv_pow2_not_one"
    lhs := .app opBvUdiv [.var 0, .bvlit 1 0]
    rhs := .app opConcat [
      .bvlit 3 1,
      .app opExtract [.numx [.pushr 0, .pushi 1, .sub], .num 2, .var 0]]
    prems := [.app opEq [.num 2, .num 2]]
    guards := [
      .width 0 0,
      .glit .zero 3 [],
      .numv 1 2,
      .gnum .lt [.pushi 0] [.pushr 1],
      .gnum .lt [.pushr 1] [.pushr 0],
      .glit .pow2 1 [.pushr 1]] }

/-- 21. `bv_mult_pow2_2`:
`(bvmul x (@bv (2^w - 2^p) w)) => (concat (extract (w-p-1) 0 (bvneg x)) (@bv 0 p))`
(exercises `BVX .negpow2`!). -/
private def r21_bv_mult_pow2_2 : RewriteRule :=
  { name := "bv_mult_pow2_2"
    lhs := .app opBvMul [.var 0, .bvlit 1 0]
    rhs := .app opConcat [
      .app opExtract [
        .num 2,
        .numx [.pushi 0],
        .app opBvNeg [.var 0]],
      .bvlit 3 1]
    prems := [.app opEq [.var 1, .bvx .negpow2 [.pushr 1] [.pushr 0]]]
    guards := [
      .width 0 0,
      .numv 2 2,
      .glit .zero 3 [],
      .gnum .lt [.pushi 0] [.pushr 1],
      .gnum .lt [.pushr 1] [.pushr 0],
      .gnum .eq [.pushr 2] [.pushr 0, .pushr 1, .sub, .pushi 1, .sub]] }

/-- 22. `bv_rotate_left_eliminate_2`:
`(rotate_left amount x) => x` when `amount % w == 0` (`MOD`). -/
private def r22_bv_rotl_elim2 : RewriteRule :=
  { name := "bv_rotate_left_eliminate_2"
    lhs := .app opRotLeft [.num 0, .var 1]
    rhs := .var 1
    guards := [
      .numv 0 0,
      .width 1 1,
      .gnum .eq [.pushr 0, .pushr 1, .mod] [.pushi 0]] }

/-- 23. `bv_comp_eliminate`: `(bvcomp x y) => (ite (= x y) #b1 #b0)` (`BVX .val`). -/
private def r23_bv_comp_elim : RewriteRule :=
  { name := "bv_comp_eliminate"
    lhs := .app opBvComp [.var 0, .var 1]
    rhs := .app opIte [
      .app opEq [.var 0, .var 1],
      .bvx .val [.pushi 1] [.pushi 1],
      .bvx .zero [] [.pushi 1]]
    guards := [.sort 0 (.bv 0), .sort 1 (.bv 0)] }

/-- 24. `arith_elim_lt`: `(< a b) => (not (<= b a))` (`SORT .int`). -/
private def r24_arith_elim_lt : RewriteRule :=
  { name := "arith_elim_lt"
    lhs := .app opIntLt [.var 0, .var 1]
    rhs := .app opNot [.app opIntLe [.var 1, .var 0]]
    guards := [.sort 0 .int, .sort 1 .int] }

/-- 25. `arith_elim_int_lt`: `(< t s) => (<= (+ t 1) s)` (`NUMX [PUSHI 1]`). -/
private def r25_arith_elim_int_lt : RewriteRule :=
  { name := "arith_elim_int_lt"
    lhs := .app opIntLt [.var 0, .var 1]
    rhs := .app opIntLe [.app opIntAdd [.var 0, .numx [.pushi 1]], .var 1]
    guards := [.sort 0 .int, .sort 1 .int] }

/-- 26. `arith_int_div_total_zero`: `(div_total _ 0) => 0` (`Pat.wild` + `NUMX 0`). -/
private def r26_arith_div_total_zero : RewriteRule :=
  { name := "arith_int_div_total_zero"
    lhs := .app opDivTotal [.wild 0, .numx [.pushi 0]]
    rhs := .numx [.pushi 0] }

/-- 27. `arith_int_div_total_neg`: `(div_total t s) => (- (div_total t (- s)))` (`GLIT .neg`). -/
private def r27_arith_div_total_neg : RewriteRule :=
  { name := "arith_int_div_total_neg"
    lhs := .app opDivTotal [.var 0, .num 1]
    rhs := .app opIntNeg [.app opDivTotal [.var 0, .app opIntNeg [.num 1]]]
    guards := [.sort 0 .int, .glit .neg 1 []] }

/-- 28. `real_add_comm`: `(+_R a b) => (+_R b a)` (`SORT .real`). -/
private def r28_real_add_comm : RewriteRule :=
  { name := "real_add_comm"
    lhs := .app opRealAdd [.var 0, .var 1]
    rhs := .app opRealAdd [.var 1, .var 0]
    guards := [.sort 0 .real, .sort 1 .real] }

/-- 29. `seq_len_rev` + RPN/GLIT full-ISA rule (`SORT .seq`, `BVX .pow2`, `MUL`, `DIV`, `POW2`,
`GNUM .ne`, `GLIT .pos`, `GLIT .odd`, `GLIT .eqnum`). -/
private def r29_seq_and_rpn_full : RewriteRule :=
  { name := "seq_len_rev_guarded"
    lhs := .app opIntAdd [.app opSeqLen [.app opSeqRev [.var 0]], .num 1]
    rhs := .app opIntAdd [.app opSeqLen [.var 0], .num 1]
    prems := [.app opEq [.bvx .pow2 [.pushi 3] [.pushi 8], .bvlit 2 2]]
    guards := [
      .sort 0 .seq,
      .numv 0 1,
      .glit .pos 1 [],
      .glit .odd 1 [],
      .glit .eqnum 2 [.pushi 3, .pow2, .pushi 3, .mul, .pushi 3, .div],
      .gnum .ne [.pushr 0] [.pushi 0]] }

private def allRewriteRules : List RewriteRule :=
  [r00_eq_refl, r01_eq_symm, r02_ite_eq_branch, r03_ite_not_cond, r04_ite_true_cond,
   r05_ite_false_cond, r06_bool_double_not, r07_bool_eq_true, r08_bool_eq_nrefl,
   r09_bool_impl_elim, r10_bool_xor_refl, r11_bool_not_true, r12_bool_implies_or_distrib,
   r13_bv_xor_duplicate, r14_bv_udiv_zero, r15_bv_udiv_one, r16_bv_ule_max, r17_bv_xor_ones,
   r18_bv_zero_extend_elim, r19_bv_extract_extract, r20_bv_udiv_pow2, r21_bv_mult_pow2_2,
   r22_bv_rotl_elim2, r23_bv_comp_elim, r24_arith_elim_lt, r25_arith_elim_int_lt,
   r26_arith_div_total_zero, r27_arith_div_total_neg, r28_real_add_comm, r29_seq_and_rpn_full]

private def allRules : List Rule :=
  allRewriteRules.map (fun rw => rw.toRule opEq)

/-! ## 3. Kernel-Checked Codec & `"CPCR"` ROM Round-Trip Guards (`#guard`) -/

#guard allRules.length == 30
#guard allRules.all Rule.wf == true
#guard allRules.all (fun r => decodeRule (encodeRule r) == some r) == true
#guard allRewriteRules.all (fun rw =>
  decodeRewriteRule (encodeRewriteRule rw opEq) opEq == some { rw with name := "" }) == true

private def testRom : ByteArray :=
  (encodeRom allRules).getD ByteArray.empty

#guard (encodeRom allRules).isSome == true
#guard (List.range allRules.length).all (fun k =>
  decodeRomRule testRom k == allRules[k]?) == true

-- Verify 17-op alignment with `Wire.RareOp` and `encodeInstrWords`/`decodeOneInstrWords`.
private def sampleInstrs17 : List Instr :=
  [ .end_
  , .concl
  , .prem 3
  , .var (wildSlotBias + 5)
  , .app opEq 2
  , .appv opOr 2 true
  , .list 1
  , .const opTrue
  , .num 4
  , .numx [.pushr 0, .pushi 0x100000001, .add, .pushi 2, .sub, .pushi 3, .mul,
           .pushi 4, .pow2, .pushi 2, .div, .pushi 5, .mod]
  , .bvlit 1 0
  , .bvx .negpow2 [.pushr 1] [.pushr 0]
  , .sort 0 (.bv 2)
  , .numv 1 2
  , .width 3 4
  , .gnum .le [.pushr 0] [.pushi 9]
  , .glit .eqnum 1 [.pushr 0]
  ]

#guard sampleInstrs17.length == 17
#guard (sampleInstrs17.map Instr.toWireOp) ==
  [.endOp, .concl, .prem, .var, .app, .appv, .list, .const, .num, .numx,
   .bvlit, .bvx, .sort, .numv, .width, .gnum, .glit]
#guard sampleInstrs17.all Instr.wordWf == true
#guard decodeInstrsWords (encodeInstrsWords sampleInstrs17) == some sampleInstrs17

/-! ## 4. Positive & Negative Execution Suite Across All 30 Rules -/

private def runBoolSuite : Bool := Id.run do
  let mut b : DagBuilder := {}
  let (b', tTrue) := b.mkConst opTrue .bool; b := b'
  let (b', tFalse) := b.mkConst opFalse .bool; b := b'
  let (b', bA) := b.mkVar 1 .bool; b := b'
  let (b', bB) := b.mkVar 2 .bool; b := b'
  let (b', bC) := b.mkVar 3 .bool; b := b'
  let (b', bD) := b.mkVar 4 .bool; b := b'
  let (b', iX) := b.mkVar 5 .int; b := b'
  let (b', iY) := b.mkVar 6 .int; b := b'
  let (b', eqAA) := b.mkApp opEq #[bA, bA] .bool; b := b'
  let (b', eqAB) := b.mkApp opEq #[bA, bB] .bool; b := b'
  let (b', concl0) := b.mkApp opEq #[eqAA, tTrue] .bool; b := b'
  let (b', eqBA) := b.mkApp opEq #[bB, bA] .bool; b := b'
  let (b', eqAIx) := b.mkApp opEq #[bA, iX] .bool; b := b'
  let (b', eqIxA) := b.mkApp opEq #[iX, bA] .bool; b := b'
  let (b', iteAXX) := b.mkApp opIte #[bA, iX, iX] .int; b := b'
  let (b', iteAXY) := b.mkApp opIte #[bA, iX, iY] .int; b := b'
  let (b', notA) := b.mkApp opNot #[bA] .bool; b := b'
  let (b', iteNotAXY) := b.mkApp opIte #[notA, iX, iY] .int; b := b'
  let (b', iteAYX) := b.mkApp opIte #[bA, iY, iX] .int; b := b'
  let (b', iteTrueXY) := b.mkApp opIte #[tTrue, iX, iY] .int; b := b'
  let (b', iteFalseXY) := b.mkApp opIte #[tFalse, iX, iY] .int; b := b'
  let (b', iteBadSort) := b.mkApp opIte #[iX, iY, iY] .int; b := b'
  let (b', notNotA) := b.mkApp opNot #[notA] .bool; b := b'
  let (b', eqATrue) := b.mkApp opEq #[bA, tTrue] .bool; b := b'
  let (b', eqANotA) := b.mkApp opEq #[bA, notA] .bool; b := b'
  let (b', implAB) := b.mkApp opImpl #[bA, bB] .bool; b := b'
  let (b', orNotAB) := b.mkApp opOr #[notA, bB] .bool; b := b'
  let (b', xorAA) := b.mkApp opXor #[bA, bA] .bool; b := b'
  let (b', xorAB) := b.mkApp opXor #[bA, bB] .bool; b := b'
  let (b', eqAFalse) := b.mkApp opEq #[bA, tFalse] .bool; b := b'
  let (b', orABC) := b.mkApp opOr #[bA, bB, bC] .bool; b := b'
  let (b', orBC) := b.mkApp opOr #[bB, bC] .bool; b := b'
  let (b', implOrABC_D) := b.mkApp opImpl #[orABC, bD] .bool; b := b'
  let (b', implAD) := b.mkApp opImpl #[bA, bD] .bool; b := b'
  let (b', implOrBC_D) := b.mkApp opImpl #[orBC, bD] .bool; b := b'
  let (b', andImplABC) := b.mkApp opAnd #[implAD, implOrBC_D] .bool; b := b'
  let (b', orAB) := b.mkApp opOr #[bA, bB] .bool; b := b'
  let (b', implOrAB_D) := b.mkApp opImpl #[orAB, bD] .bool; b := b'
  let (b', implBD) := b.mkApp opImpl #[bB, bD] .bool; b := b'
  let (b', andImplAB) := b.mkApp opAnd #[implAD, implBD] .bool; b := b'

  let dag := b.toView
  let exec (rid l r : Nat) (ps : Array Nat := #[]) (hs : Array Nat := #[]) : Bool :=
    rareVmExec dag testRom rid l r ps hs opEq
  return (
    rareVmExecStep dag testRom 0 concl0 &&
    exec 0 eqAA tTrue &&
    exec 1 eqAB eqBA &&
    exec 2 iteAXX iX &&
    exec 3 iteNotAXY iteAYX &&
    exec 4 iteTrueXY iX &&
    exec 5 iteFalseXY iY &&
    exec 6 notNotA bA &&
    exec 7 eqATrue bA &&
    exec 8 eqANotA tFalse &&
    exec 9 implAB orNotAB &&
    exec 10 xorAA tFalse &&
    exec 11 notA tTrue #[eqAFalse] &&
    exec 12 implOrABC_D andImplABC #[] #[2] &&
    exec 12 implOrAB_D andImplAB #[] #[1] &&
    !(exec 0 eqAB tTrue) &&
    !(exec 1 eqAIx eqIxA) &&
    !(exec 2 iteAXY iX) &&
    !(exec 2 iteBadSort iY) &&
    !(exec 10 xorAB tFalse) &&
    !(exec 11 notA tTrue #[]) &&
    !(exec 11 notA tTrue #[eqATrue]) &&
    !(exec 12 implOrABC_D andImplABC #[] #[1]) &&
    !(exec 999 eqAA tTrue) &&
    !(rareVmExec dag ByteArray.empty 0 eqAA tTrue))

private def runBvSuite : Bool := Id.run do
  let mut b : DagBuilder := {}
  let (b', tTrue) := b.mkConst opTrue .bool; b := b'
  let (b', bv8X) := b.mkVar 10 .bv 8; b := b'
  let (b', bv8Y) := b.mkVar 11 .bv 8; b := b'
  let (b', bv8Z) := b.mkVar 12 .bv 8; b := b'
  let (b', bv16X) := b.mkVar 13 .bv 16; b := b'
  let (b', bv128X) := b.mkVar 14 .bv 128; b := b'
  let (b', bv8Zero) := b.mkBv 8 0; b := b'
  let (b', bv8One) := b.mkBv 8 1; b := b'
  let (b', bv8Ones) := b.mkBv 8 255; b := b'
  let (b', bv8Pow3) := b.mkBv 8 8; b := b'
  let (b', bv8NegPow3) := b.mkBv 8 (256 - 8); b := b'
  let (b', bv128Ones) := b.mkBv 128 ((2 : Int) ^ 128 - 1); b := b'
  let (b', bv128NotOnes) := b.mkBv 128 ((2 : Int) ^ 128 - 2); b := b'
  let (b', xor8XX) := b.mkApp opBvXor #[bv8X, bv8X] .bv 8; b := b'
  let (b', xor8XY) := b.mkApp opBvXor #[bv8X, bv8Y] .bv 8; b := b'
  let (b', udiv8X0) := b.mkApp opBvUdiv #[bv8X, bv8Zero] .bv 8; b := b'
  let (b', udiv8X1) := b.mkApp opBvUdiv #[bv8X, bv8One] .bv 8; b := b'
  let (b', ule8Max) := b.mkApp opBvUle #[bv8X, bv8Ones] .bool; b := b'
  let (b', ule128Max) := b.mkApp opBvUle #[bv128X, bv128Ones] .bool; b := b'
  let (b', ule128Bad) := b.mkApp opBvUle #[bv128X, bv128NotOnes] .bool; b := b'
  let (b', xor4) := b.mkApp opBvXor #[bv8X, bv8Y, bv8Ones, bv8Z] .bv 8; b := b'
  let (b', xor3) := b.mkApp opBvXor #[bv8X, bv8Y, bv8Z] .bv 8; b := b'
  let (b', notXor3) := b.mkApp opBvNot #[xor3] .bv 8; b := b'
  let (b', xor2Se) := b.mkApp opBvXor #[bv8X, bv8Ones] .bv 8; b := b'
  let (b', notX8) := b.mkApp opBvNot #[bv8X] .bv 8; b := b'
  let (b', notZero8) := b.mkApp opBvNot #[bv8Zero] .bv 8; b := b'
  let (b', num0) := b.mkInt 0; b := b'
  let (b', num1) := b.mkInt 1; b := b'
  let (b', num2) := b.mkInt 2; b := b'
  let (b', num3) := b.mkInt 3; b := b'
  let (b', num4) := b.mkInt 4; b := b'
  let (b', num5) := b.mkInt 5; b := b'
  let (b', num6) := b.mkInt 6; b := b'
  let (b', num7) := b.mkInt 7; b := b'
  let (b', num9) := b.mkInt 9; b := b'
  let (b', num16) := b.mkInt 16; b := b'
  let (b', bv4Zero) := b.mkBv 4 0; b := b'
  let (b', bv3Zero) := b.mkBv 3 0; b := b'
  let (b', zext4X) := b.mkApp opZeroExt #[num4, bv8X] .bv 12; b := b'
  let (b', cat04X) := b.mkApp opConcat #[bv4Zero, bv8X] .bv 12; b := b'
  let (b', zext0X) := b.mkApp opZeroExt #[num0, bv8X] .bv 8; b := b'
  let (b', cat00X) := b.mkApp opConcat #[bv8Zero, bv8X] .bv 16; b := b'
  let (b', extInner) := b.mkApp opExtract #[num9, num2, bv16X] .bv 8; b := b'
  let (b', extOuter) := b.mkApp opExtract #[num3, num1, extInner] .bv 3; b := b'
  let (b', extMerged) := b.mkApp opExtract #[num5, num3, bv16X] .bv 3; b := b'
  let (b', extWrong) := b.mkApp opExtract #[num6, num3, bv16X] .bv 4; b := b'
  let (b', udivPow3) := b.mkApp opBvUdiv #[bv8X, bv8Pow3] .bv 8; b := b'
  let (b', ext7_3) := b.mkApp opExtract #[num7, num3, bv8X] .bv 5; b := b'
  let (b', catPow3) := b.mkApp opConcat #[bv3Zero, ext7_3] .bv 8; b := b'
  let (b', prem3Eq3) := b.mkApp opEq #[num3, num3] .bool; b := b'
  let (b', mulNegPow3) := b.mkApp opBvMul #[bv8X, bv8NegPow3] .bv 8; b := b'
  let (b', negX8) := b.mkApp opBvNeg #[bv8X] .bv 8; b := b'
  let (b', ext4_0_neg) := b.mkApp opExtract #[num4, num0, negX8] .bv 5; b := b'
  let (b', catNegPow3) := b.mkApp opConcat #[ext4_0_neg, bv3Zero] .bv 8; b := b'
  let (b', premNegPow3) := b.mkApp opEq #[bv8NegPow3, bv8NegPow3] .bool; b := b'
  let (b', rot16X) := b.mkApp opRotLeft #[num16, bv8X] .bv 8; b := b'
  let (b', rot5X) := b.mkApp opRotLeft #[num5, bv8X] .bv 8; b := b'
  let (b', bv1Zero) := b.mkBv 1 0; b := b'
  let (b', bv1One) := b.mkBv 1 1; b := b'
  let (b', compXY) := b.mkApp opBvComp #[bv8X, bv8Y] .bv 1; b := b'
  let (b', eq8XY) := b.mkApp opEq #[bv8X, bv8Y] .bool; b := b'
  let (b', iteCompXY) := b.mkApp opIte #[eq8XY, bv1One, bv1Zero] .bv 1; b := b'

  let dag := b.toView
  let exec (rid l r : Nat) (ps : Array Nat := #[]) (hs : Array Nat := #[]) : Bool :=
    rareVmExec dag testRom rid l r ps hs opEq
  return (
    exec 13 xor8XX bv8Zero &&
    exec 14 udiv8X0 bv8Ones &&
    exec 15 udiv8X1 bv8X &&
    exec 16 ule8Max tTrue &&
    exec 16 ule128Max tTrue &&
    exec 17 xor4 notXor3 #[] #[2, 1] &&
    exec 17 xor2Se notX8 #[] #[1, 0] &&
    exec 17 bv8Ones notZero8 #[] #[0, 0] &&
    exec 18 zext4X cat04X &&
    exec 19 extOuter extMerged &&
    exec 20 udivPow3 catPow3 #[prem3Eq3] &&
    exec 21 mulNegPow3 catNegPow3 #[premNegPow3] &&
    exec 22 rot16X bv8X &&
    exec 23 compXY iteCompXY &&
    !(exec 13 xor8XY bv8Zero) &&
    !(exec 16 ule128Bad tTrue) &&
    !(exec 18 zext0X cat00X) &&
    !(exec 19 extOuter extWrong) &&
    !(exec 22 rot5X bv8X))

private def runArithSeqSuite : Bool := Id.run do
  let mut b : DagBuilder := {}
  let (b', iX) := b.mkVar 5 .int; b := b'
  let (b', iY) := b.mkVar 6 .int; b := b'
  let (b', rU) := b.mkVar 7 .real; b := b'
  let (b', rV) := b.mkVar 8 .real; b := b'
  let (b', sS) := b.mkVar 9 .seq; b := b'
  let (b', bv8Pow3) := b.mkBv 8 8; b := b'
  let (b', num0) := b.mkInt 0; b := b'
  let (b', num1) := b.mkInt 1; b := b'
  let (b', num2) := b.mkInt 2; b := b'
  let (b', num3) := b.mkInt 3; b := b'
  let (b', ltXY) := b.mkApp opIntLt #[iX, iY] .bool; b := b'
  let (b', leYX) := b.mkApp opIntLe #[iY, iX] .bool; b := b'
  let (b', notLeYX) := b.mkApp opNot #[leYX] .bool; b := b'
  let (b', addX1) := b.mkApp opIntAdd #[iX, num1] .int; b := b'
  let (b', leAddX1Y) := b.mkApp opIntLe #[addX1, iY] .bool; b := b'
  let (b', divX0) := b.mkApp opDivTotal #[iX, num0] .int; b := b'
  let (b', numNeg5) := b.mkInt (-5); b := b'
  let (b', divXNeg5) := b.mkApp opDivTotal #[iX, numNeg5] .int; b := b'
  let (b', negNeg5) := b.mkApp opIntNeg #[numNeg5] .int; b := b'
  let (b', divXPos5) := b.mkApp opDivTotal #[iX, negNeg5] .int; b := b'
  let (b', negDivXPos5) := b.mkApp opIntNeg #[divXPos5] .int; b := b'
  let (b', divXPos3) := b.mkApp opDivTotal #[iX, num3] .int; b := b'
  let (b', negNum3) := b.mkApp opIntNeg #[num3] .int; b := b'
  let (b', divXNegNum3) := b.mkApp opDivTotal #[iX, negNum3] .int; b := b'
  let (b', negDivXNegNum3) := b.mkApp opIntNeg #[divXNegNum3] .int; b := b'
  let (b', rAddUV) := b.mkApp opRealAdd #[rU, rV] .real; b := b'
  let (b', rAddVU) := b.mkApp opRealAdd #[rV, rU] .real; b := b'
  let (b', revS) := b.mkApp opSeqRev #[sS] .seq; b := b'
  let (b', lenRevS) := b.mkApp opSeqLen #[revS] .int; b := b'
  let (b', lenS) := b.mkApp opSeqLen #[sS] .int; b := b'
  let (b', lhs29) := b.mkApp opIntAdd #[lenRevS, num3] .int; b := b'
  let (b', rhs29) := b.mkApp opIntAdd #[lenS, num3] .int; b := b'
  let (b', lhs29Even) := b.mkApp opIntAdd #[lenRevS, num2] .int; b := b'
  let (b', rhs29Even) := b.mkApp opIntAdd #[lenS, num2] .int; b := b'
  let (b', premPow8) := b.mkApp opEq #[bv8Pow3, bv8Pow3] .bool; b := b'

  let dag := b.toView
  let exec (rid l r : Nat) (ps : Array Nat := #[]) (hs : Array Nat := #[]) : Bool :=
    rareVmExec dag testRom rid l r ps hs opEq
  return (
    exec 24 ltXY notLeYX &&
    exec 25 ltXY leAddX1Y &&
    exec 26 divX0 num0 &&
    exec 27 divXNeg5 negDivXPos5 &&
    exec 28 rAddUV rAddVU &&
    exec 29 lhs29 rhs29 #[premPow8] &&
    !(exec 27 divXPos3 negDivXNegNum3) &&
    !(exec 29 lhs29Even rhs29Even #[premPow8]))

#guard runBoolSuite == true
#guard runBvSuite == true
#guard runArithSeqSuite == true

/-! ## 5. Fail-Closed Overflow, Underflow, Div-by-Zero & Stack-Cap Tests -/

private def emptyNums : Nat → Option Nat := fun _ => none

-- RPN u64 overflow / underflow / div0 / pow2 >= 64 / stack > 16 all reject (`none`):
#guard evalExpr emptyNums [.pushi 0x8000000000000000, .pushi 0x8000000000000000, .add] == none
#guard evalExpr emptyNums [.pushi 0x100000000, .pushi 0x100000000, .mul] == none
#guard evalExpr emptyNums [.pushi 1, .pushi 2, .sub] == none
#guard evalExpr emptyNums [.pushi 64, .pow2] == none
#guard evalExpr emptyNums [.pushi 63, .pow2] == some (2 ^ 63)
#guard evalExpr emptyNums [.pushi 5, .pushi 0, .div] == none
#guard evalExpr emptyNums [.pushi 5, .pushi 0, .mod] == none
#guard evalExpr emptyNums (List.replicate 17 (.pushi 1)) == none

-- `LIST` outside `APPV` is rejected by `Pat.wf` and `decompileRuleInstrs`:
#guard ({ concl := .list 0 } : Rule).wf == false
#guard decompileRuleInstrs [.concl, .list 0, .end_] == none

-- Corrupted `"CPCR"` headers (bad magic, version, length, out-of-bounds) reject cleanly:
#guard decodeRomRule (wordsToBytesLE [0xDEADBEEF, 1, 0, 0]) 0 == none
#guard decodeRomRule
  (wordsToBytesLE [LeanQbe.T.Examples.Cpc.Wire.romMagic, 99, 0, 0]) 0 == none
#guard decodeRomRule
  (wordsToBytesLE [LeanQbe.T.Examples.Cpc.Wire.romMagic, 1, 1, 0, 0, 1]) 0 == none

-- `NUMV` out-of-range (< 0 or >= 2^64) rejects fail-closed:
private def testNumvRange : Bool := Id.run do
  let mut b : DagBuilder := {}
  let (b', tTrue) := b.mkConst opTrue .bool; b := b'
  let (b', negNum) := b.mkInt (-1); b := b'
  let (b', bigNum) := b.mkInt ((2 : Int) ^ 64); b := b'
  let (b', okNum) := b.mkInt ((2 : Int) ^ 64 - 1); b := b'
  let dag := b.toView
  let rule : Rule := { concl := .app opEq [.var 0, .const opTrue], guards := [.numv 0 0] }
  let some rom := encodeRom [rule] | return false
  return !(rareVmExec dag rom 0 negNum tTrue #[] #[] opEq) &&
    !(rareVmExec dag rom 0 bigNum tTrue #[] #[] opEq) &&
    rareVmExec dag rom 0 okNum tTrue #[] #[] opEq

#guard testNumvRange == true

/-- Build a nested binary `AND` chain of depth `d` to test `maxCursorDepth = 16` enforcement.
Each binary level has `remItems = 2`, so descending left keeps a pending right sibling frame
on the cursor stack and grows stack height by 1 per level. -/
private def mkNestedAndPat : Nat → Pat
  | 0 => .var 0
  | d + 1 => .app opAnd [mkNestedAndPat d, .const opTrue]

private def testCursorDepthCap : Bool := Id.run do
  let mut b : DagBuilder := {}
  let (b', tTrue) := b.mkConst opTrue .bool; b := b'
  let (b', leaf) := b.mkVar 1 .bool; b := b'
  let mut cur12 := leaf
  for _ in [0:12] do
    let (b', nxt) := b.mkApp opAnd #[cur12, tTrue] .bool
    b := b'
    cur12 := nxt
  let mut cur18 := cur12
  for _ in [0:6] do
    let (b', nxt) := b.mkApp opAnd #[cur18, tTrue] .bool
    b := b'
    cur18 := nxt
  let dag := b.toView
  let shallowRule : Rule := { concl := .app opEq [mkNestedAndPat 12, .var 1] }
  let deepRule : Rule := { concl := .app opEq [mkNestedAndPat 18, .var 1] }
  let some rom := encodeRom [shallowRule, deepRule] | return false
  return rareVmExec dag rom 0 cur12 leaf #[] #[] opEq &&
    !(rareVmExec dag rom 1 cur18 leaf #[] #[] opEq)

#guard testCursorDepthCap == true

/-! ## 6. Strict `<= std3` Axiom & Non-`unsafe` Audits -/

run_cmd do
  Lean.Elab.Command.liftTermElabM do
    checkAllowedAxioms [
      ``PatMatch.mono,
      ``PatMatch.patEval_eq,
      ``PatMatch.patEvalNode_eq,
      ``byteListToWordsLE_wordsToByteListLE,
      ``bytesToWordsLE_wordsToBytesLE,
      ``decodeExprWords_append,
      ``decodeOneInstrWords_append,
      ``decodeInstrsWords_encodeInstrsWords,
      ``compileRuleInstrs_wordWf,
      ``decompileRuleInstrs_compileRuleInstrs,
      ``decode_encode,
      ``decodeRewrite_encodeRewrite,
      ``compileRuleInstrs_of_decompileRuleInstrs,
      ``decodeRomRule_encodeRom,
      ``rareVmExecStep_eq_rareVmExec,
      ``rareVmExecStep_sound,
      ``rareVmExec_match_sound,
      ``rareVmExec_sound,
      ``rareVmExec_node_sound,
      ``rareVmExec_rewrite_sound
    ]

/--
info: 'LeanQbe.T.Examples.Cpc.Rare.decode_encode' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cpc.Rare.decode_encode

/--
info: 'LeanQbe.T.Examples.Cpc.Rare.decodeRomRule_encodeRom' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cpc.Rare.decodeRomRule_encodeRom

/--
info: 'LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cpc.Rare.rareVmExecStep_sound

/--
info: 'LeanQbe.T.Examples.Cpc.Rare.rareVmExec_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cpc.Rare.rareVmExec_sound

/--
info: 'LeanQbe.T.Examples.Cpc.Rare.rareVmExec_node_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cpc.Rare.rareVmExec_node_sound

/--
info: 'LeanQbe.T.Examples.Cpc.Rare.rareVmExec_rewrite_sound' depends on axioms:
[propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.T.Examples.Cpc.Rare.rareVmExec_rewrite_sound

end LeanQbeTest.T.Cpc.RareCoreTest
