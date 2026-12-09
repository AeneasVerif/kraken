/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.Cpc.Rare.Dsl
import LeanQbe.T.Examples.Cpc.Rare.Tactics
import LeanQbe.T.Examples.Cpc.Rare.Lib.Arith
import LeanQbe.T.Examples.Cpc.Rare.Lib.Ring
import LeanQbe.T.Examples.Cpc.Wire.Format
import LeanQbe.T.Examples.Cpc.Wire.Opcodes
import LeanQbe.T.Examples.Cpc.Wire.Decode
import LeanQbe.T.Examples.Cpc.Wire.Wf
import LeanQbe.T.Examples.Cpc.Dag.View
import LeanQbe.T.Examples.Cpc.Dag.Typing
import LeanQbe.T.Examples.Cpc.Dag.Eval
import LeanQbe.T.Examples.Cpc.Dag.Sound
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbeTest.T.Common.AxiomAudit
meta import LeanQbe.T.Examples.Cpc.Rare.Lib.Arith
meta import LeanQbe.T.Examples.Cpc.Rare.Lib.Ring

/-!
# `Cpc.RareLibArithTest`: End-to-End Verification of Library C (`Arith` & `Ring`, `<= std3`)

Standalone leaf verification suite (`[M6]` private imports only) covering Phase 2 PR 2.7
(`LeanQbe.T.Examples.Cpc.Rare.Lib.{Arith,Ring}`) and Gate G2.2 / G2.5:

1. **Rule Counts & Deterministic `"CPCR"` ROM Compilation**: verifies `arithVerifiedRules` (`75`
   rules: `60` arithmetic rewrites + `15` `arith_reduction` schemas), `ringVerifiedRules` (`111`
   ring & relational-scaling rules across `Int`, `Real`, `BitVec w`), and deterministic ROM bytes.
2. **Exhaustive Gate G2.2 Accepting & Soundness-Relevant Rejecting VM Fixtures (`186/186` Rules)**:
   executes `rareVmExecStep` against `arithRomBytes`, `ringRomBytes`, and `combinedLibCRomBytes`
   on every single rule (`0 ..< 75` and `0 ..< 111`), checking both positive acceptance and
   soundness-relevant rejections (corrupted RHS/conclusion, omitted/corrupted premises, and
   violated sort/width/literal guards `gLitPos`/`gLitNeg`/`gLitOdd`/`gLitZero`/`gLitOne`).
3. **Explicit Corpus-Derived VM Fixtures**: concrete `#guard` tests modeled on `arith_log6.cpc`,
   `bv_bv_to_int_zext.cpc`, `arith_int-eq-conflict-simple.cpc`, and `arith_mod-simp.cpc`.
4. **End-to-End `CPC1` `Dag.DagView` (`DagWf`) Model-Soundness Transfer**: proves universal
   `Model libCTestDag.sig` validity across `Bool`, `Int`, `Real` (arbitrary `RealField`), and
   `BitVec 8` via `rareVmExecStep_rom_dag_sound`.
5. **Strict `<= std3` Axiom & Firewall Audit**: `#assert_std3` + `AxiomAudit.checkAllowedAxioms`
   (`<= std3`, `0` unsafe) + module-import hygiene audit on `Cpc.Rare.Lib.{Arith,Ring}`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Cpc.RareLibArithTest

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.Rare
open LeanQbe.T.Examples.Cpc.Rare.Dsl
open LeanQbe.T.Examples.Cpc.Rare.Lib.Arith
open LeanQbe.T.Examples.Cpc.Rare.Lib.Ring

/-! ## 1. Rule Counts & Deterministic `"CPCR"` ROM Checks -/

#guard arithRewriteRules.length == 60
#guard arithReductionSchemas.length == 15
#guard arithVerifiedRules.length == 75
#guard ringVerifiedRules.length == 111

private def combinedLibCRules : List VerifiedRule :=
  arithVerifiedRules ++ ringVerifiedRules

private def combinedLibCRomBytes : ByteArray :=
  (encodeVerifiedRom combinedLibCRules).getD ByteArray.empty

#guard combinedLibCRules.length == 186
#guard encodeVerifiedRom arithVerifiedRules == some arithRomBytes
#guard encodeVerifiedRom ringVerifiedRules == some ringRomBytes
#guard encodeVerifiedRom combinedLibCRules == some combinedLibCRomBytes
#guard arithRomBytes.size > 16 && ringRomBytes.size > 16
#guard combinedLibCRomBytes.size > arithRomBytes.size

/-! ## 2. Hash-Consed Multi-Sort `Rare.DagView` Builder & Gate G2.2 Exhaustive Fixture Runner -/

private structure TestNode where
  symId : Nat := 0
  op    : UInt16
  args  : Array Nat
  bw    : Nat
  const : Option Int
  sort  : SortTag
  deriving DecidableEq, Repr, Inhabited

private abbrev TestDag := Array TestNode

private def internNode (d : TestDag) (n : TestNode) : TestDag × Nat :=
  match d.findIdx? (· == n) with
  | some idx => (d, idx)
  | none => (d.push n, d.size)

private def mkSym (d : TestDag) (symId : Nat) (sort : SortTag) (bw : Nat := 0) :
    TestDag × Nat :=
  internNode d { symId, op := NodeOp.symRef.toUInt16, args := #[], bw, const := none, sort }

private def mkBoolConst (d : TestDag) (val : Bool) : TestDag × Nat :=
  let op := if val then NodeOp.boolTrue.toUInt16 else NodeOp.boolFalse.toUInt16
  internNode d { op, args := #[], bw := 0, const := none, sort := .bool }

private def mkIntLit (d : TestDag) (z : Int) : TestDag × Nat :=
  let op := if z < 0 then NodeOp.intNeg.toUInt16 else NodeOp.intPos.toUInt16
  internNode d { op, args := #[], bw := 0, const := some z, sort := .int }

private def mkBvLit (d : TestDag) (w val : Nat) : TestDag × Nat :=
  internNode d
    { op := NodeOp.bvLit.toUInt16, args := #[], bw := w,
      const := some (Int.ofNat val), sort := .bv }

private def opOutSort (d : TestDag) (op : UInt16) (args : Array Nat) : SortTag × Nat :=
  match NodeOp.ofUInt16? op with
  | some sop =>
    match sop with
    | .boolTrue | .boolFalse | .not | .and | .or | .xor | .implies | .eq | .distinct
    | .intLe | .intLt | .intGe | .intGt | .realLe | .realLt | .realGe | .realGt | .isInt =>
      (.bool, 0)
    | .ite =>
      if h : 1 < args.size then
        let t := args[1]
        if ht : t < d.size then (d[t].sort, d[t].bw) else (.int, 0)
      else (.int, 0)
    | .purify =>
      if h : 0 < args.size then
        let a := args[0]
        if ha : a < d.size then (d[a].sort, d[a].bw) else (.int, 0)
      else (.int, 0)
    | .toReal | .realNegOp | .realAbs | .realDivByZero | .realAdd | .realSub
    | .realMul | .realDiv | .realDivTotal =>
      (.real, 0)
    | .bvneg | .bvadd | .bvsub | .bvmul =>
      let w :=
        if h : 0 < args.size then
          let a := args[0]
          if ha : a < d.size then d[a].bw else 8
        else 8
      (.bv, if w == 0 then 8 else w)
    | _ => (.int, 0)
  | none => (.int, 0)

private def mkApp (d : TestDag) (op : UInt16) (args : Array Nat) : TestDag × Nat :=
  let (sort, bw) := opOutSort d op args
  internNode d { op, args, bw, const := none, sort }

private def toTestRareDag (d : TestDag) : Rare.DagView :=
  let getN (nid : Nat) : TestNode :=
    if h : nid < d.size then d[nid]
    else { op := 0, args := #[], bw := 0, const := none, sort := .bool }
  { nodeOp := fun nid => (getN nid).op
    nodeArgs := fun nid => (getN nid).args
    nodeBitWidth := fun nid => (getN nid).bw
    nodeConst := fun nid => (getN nid).const
    nodeSort := fun nid => (getN nid).sort
    nodeIsNil := fun op nid =>
      let n := getN nid
      match NodeOp.ofUInt16? op with
      | some .and => n.const.isNone && n.op == NodeOp.boolTrue.toUInt16 && n.args.isEmpty
      | some .or | some .xor =>
        n.const.isNone && n.op == NodeOp.boolFalse.toUInt16 && n.args.isEmpty
      | some .intAdd => n.sort == .int && n.bw == 0 && n.const == some 0
      | some .intMul => n.sort == .int && n.bw == 0 && n.const == some 1
      | some .bvadd => n.sort == .bv && 0 < n.bw && n.const == some 0
      | some .bvmul => n.sort == .bv && 0 < n.bw && n.const == some 1
      | _ => false }

private inductive RegSpec where
  | unknown
  | symBool
  | symInt
  | symReal
  | symBv
  | intLit (z : Int)
  | bvLit (val : Nat)
  deriving DecidableEq, Repr, Inhabited

private def mergeSpec (old new : RegSpec) : RegSpec :=
  match old with
  | .intLit _ | .bvLit _ =>
    match new with
    | .intLit _ | .bvLit _ => new
    | _ => old
  | .unknown => new
  | _ =>
    match new with
    | .intLit _ | .bvLit _ => new
    | _ => old

private def setRegSpec (specs : Array RegSpec) (r : Nat) (sp : RegSpec) : Array RegSpec :=
  if h : r < specs.size then specs.set r (mergeSpec specs[r] sp) else specs

private def inferGuardSpec (specs : Array RegSpec) (g : Guard) : Array RegSpec :=
  match g with
  | .sort r .bool => setRegSpec specs r .symBool
  | .sort r .int => setRegSpec specs r .symInt
  | .sort r .real => setRegSpec specs r .symReal
  | .sort r (.bv _) | .width _ r => setRegSpec specs r .symBv
  | .glit .pos r _ => setRegSpec specs r (.intLit 3)
  | .glit .neg r _ => setRegSpec specs r (.intLit (-3))
  | .glit .zero r _ => setRegSpec specs r (.bvLit 0)
  | .glit .one r _ => setRegSpec specs r (.bvLit 1)
  | .glit .odd r _ => setRegSpec specs r (.bvLit (if r == 4 then 3 else 5))
  | _ => specs

private def patKnownSpec : Pat → RegSpec
  | .num _ | .numx _ => .symInt
  | .bvlit _ _ | .bvx _ _ _ => .symBv
  | .const _ => .symBool
  | .withGuard _ b => patKnownSpec b
  | .app op args =>
    match NodeOp.ofUInt16? op with
    | some sop =>
      match sop with
      | .boolTrue | .boolFalse | .not | .and | .or | .xor | .implies | .eq | .distinct
      | .intLe | .intLt | .intGe | .intGt | .realLe | .realLt | .realGe | .realGt | .isInt =>
        .symBool
      | .toReal | .realNegOp | .realAbs | .realDivByZero | .realAdd | .realSub
      | .realMul | .realDiv | .realDivTotal => .symReal
      | .bvneg | .bvadd | .bvsub | .bvmul => .symBv
      | .ite =>
        match args with
        | [_, t, _] => patKnownSpec t
        | _ => .unknown
      | .purify =>
        match args with
        | [a] => patKnownSpec a
        | _ => .unknown
      | _ => .symInt
    | none => .unknown
  | .appv op _ _ =>
    match NodeOp.ofUInt16? op with
    | some .bvadd | some .bvmul => .symBv
    | some .intAdd | some .intMul => .symInt
    | _ => .symBool
  | _ => .unknown

mutual

private def inferPatSpecs : Nat → Pat → RegSpec → Array RegSpec → Array RegSpec
  | 0, _, _, specs => specs
  | _ + 1, .var r, expected, specs => setRegSpec specs r expected
  | _ + 1, .num r, _, specs => setRegSpec specs r (.intLit (-1))
  | _ + 1, .bvlit rv _, _, specs => setRegSpec specs rv (.bvLit 1)
  | fuel + 1, .withGuard g body, expected, specs =>
    inferPatSpecs fuel body expected (inferGuardSpec specs g)
  | fuel + 1, .app op args, expected, specs =>
    match NodeOp.ofUInt16? op with
    | some .ite =>
      match args with
      | [c, t, e] =>
        let spT := if expected == .unknown then patKnownSpec t else expected
        let s1 := inferPatSpecs fuel c .symBool specs
        let s2 := inferPatSpecs fuel t spT s1
        inferPatSpecs fuel e spT s2
      | _ => inferPatListSpecs fuel args .unknown specs
    | some .eq | some .distinct =>
      match args with
      | [a, b] =>
        let ka := patKnownSpec a
        let kb := patKnownSpec b
        let childExp :=
          if ka != .unknown then ka
          else if kb != .unknown then kb
          else match a, b with
            | .var ra, _ => if h : ra < specs.size then specs[ra] else .unknown
            | _, .var rb => if h : rb < specs.size then specs[rb] else .unknown
            | _, _ => .unknown
        let s1 := inferPatSpecs fuel a childExp specs
        inferPatSpecs fuel b childExp s1
      | _ => inferPatListSpecs fuel args .unknown specs
    | some .purify => inferPatListSpecs fuel args expected specs
    | some .not | some .and | some .or | some .xor | some .implies =>
      inferPatListSpecs fuel args .symBool specs
    | some .toReal => inferPatListSpecs fuel args .symInt specs
    | some .toInt | some .isInt | some .realNegOp | some .realAbs | some .realDivByZero
    | some .realAdd | some .realSub | some .realMul | some .realDiv | some .realDivTotal
    | some .realLe | some .realLt | some .realGe | some .realGt =>
      inferPatListSpecs fuel args .symReal specs
    | some .bvneg | some .bvadd | some .bvsub | some .bvmul =>
      inferPatListSpecs fuel args .symBv specs
    | _ => inferPatListSpecs fuel args .symInt specs
  | fuel + 1, .appv op _ items, _, specs =>
    let childExp :=
      match NodeOp.ofUInt16? op with
      | some .bvadd | some .bvmul => .symBv
      | some .intAdd | some .intMul => .symInt
      | _ => .symBool
    inferPatListSpecs fuel items childExp specs
  | _ + 1, _, _, specs => specs

private def inferPatListSpecs : Nat → List Pat → RegSpec → Array RegSpec → Array RegSpec
  | 0, _, _, specs => specs
  | _, [], _, specs => specs
  | fuel + 1, p :: ps, expected, specs =>
    inferPatListSpecs fuel ps expected (inferPatSpecs fuel p expected specs)

end

private def collectAllGuards (r : Rule) : List Guard :=
  let rec goPat : Pat → List Guard
    | .withGuard g b => g :: goPat b
    | .app _ args | .appv _ _ args => args.foldl (fun acc p => acc ++ goPat p) []
    | _ => []
  r.guards ++ goPat r.concl ++ r.prems.foldl (fun acc p => acc ++ goPat p) []

private def inferRuleRegSpecs (r : Rule) : Array RegSpec :=
  let allGs := collectAllGuards r
  let s0 := Array.replicate 16 RegSpec.unknown
  let pass (acc : Array RegSpec) : Array RegSpec :=
    let a1 := inferPatSpecs 32 r.concl .symBool acc
    let a2 := inferPatListSpecs 32 r.prems .symBool a1
    allGs.foldl inferGuardSpec a2
  pass (pass s0)

private def allocRegNodes (d : TestDag) (specs : Array RegSpec) : TestDag × Array Nat :=
  Id.run do
    let mut cur := d
    let mut out : Array Nat := #[]
    for r in [0:specs.size] do
      let (d', nid) :=
        match specs[r]! with
        | .symBool => mkSym cur (r + 1) .bool 0
        | .symReal => mkSym cur (r + 1) .real 0
        | .symBv => mkSym cur (r + 1) .bv 8
        | .intLit z => mkIntLit cur z
        | .bvLit v => mkBvLit cur 8 v
        | .symInt | .unknown => mkSym cur (r + 1) .int 0
      cur := d'
      out := out.push nid
    return (cur, out)

private def isBvAppvRule : Pat → Bool
  | .app _ args => args.any isBvAppvRule
  | .appv op _ _ =>
    match NodeOp.ofUInt16? op with
    | some .bvadd | some .bvmul => true
    | _ => false
  | .withGuard _ b => isBvAppvRule b
  | _ => false

mutual

private def buildPatNode (regNodes : Array Nat) (listSlices : Array (List Nat)) :
    Pat → TestDag → TestDag × Nat
  | .var r, d | .num r, d | .bvlit r _, d => (d, regNodes[r]!)
  | .const c, d =>
    mkBoolConst d (c == NodeOp.boolTrue.toUInt16)
  | .numx e, d =>
    let v := (evalExpr (fun _ => some 8) e).getD 0
    mkIntLit d (Int.ofNat v)
  | .bvx k e1 e2, d =>
    let (_, z) := (evalBvx (fun _ => some 8) k e1 e2).getD (8, 0)
    mkBvLit d 8 z.toNat
  | .withGuard _ body, d => buildPatNode regNodes listSlices body d
  | .app op args, d =>
    let (d', cids) := buildPatArgs regNodes listSlices args d
    mkApp d' op cids.toArray
  | .appv op _ items, d =>
    let (d', cids) := buildAppvItems regNodes listSlices items d
    mkApp d' op cids.toArray
  | .wild w, d => mkSym d (50 + w) .int 0
  | .list _, d => (d, 0)

private def buildPatArgs (regNodes : Array Nat) (listSlices : Array (List Nat)) :
    List Pat → TestDag → TestDag × List Nat
  | [], d => (d, [])
  | p :: ps, d =>
    let (d1, c) := buildPatNode regNodes listSlices p d
    let (d2, cs) := buildPatArgs regNodes listSlices ps d1
    (d2, c :: cs)

private def buildAppvItems (regNodes : Array Nat) (listSlices : Array (List Nat)) :
    List Pat → TestDag → TestDag × List Nat
  | [], d => (d, [])
  | .list l :: ps, d =>
    let sl := if h : l < listSlices.size then listSlices[l] else []
    let (d1, cs) := buildAppvItems regNodes listSlices ps d
    (d1, sl ++ cs)
  | p :: ps, d =>
    let (d1, c) := buildPatNode regNodes listSlices p d
    let (d2, cs) := buildAppvItems regNodes listSlices ps d1
    (d2, c :: cs)

end

private def mkCorruptedConcl (d : TestDag) (conclId : Nat) : TestDag × Nat :=
  let n := d[conclId]!
  if n.op == NodeOp.eq.toUInt16 && n.args.size == 2 then
    let lhs := n.args[0]!
    let rhs := n.args[1]!
    let rhsN := d[rhs]!
    let (d1, badRhs) := mkSym d 99 rhsN.sort rhsN.bw
    mkApp d1 NodeOp.eq.toUInt16 #[lhs, badRhs]
  else if n.op == NodeOp.and.toUInt16 && n.args.size == 2 then
    let c0 := n.args[0]!
    let (d1, badC1) := mkSym d 99 .bool 0
    mkApp d1 NodeOp.and.toUInt16 #[c0, badC1]
  else
    mkSym d 99 .bool 0

private def badNodeForGuard (d : TestDag) : Guard → Option (Nat × TestDag × Nat)
  | .glit .pos r _ => some (r, mkIntLit d (-3))
  | .glit .neg r _ => some (r, mkIntLit d 3)
  | .glit .zero r _ => some (r, mkBvLit d 8 1)
  | .glit .one r _ => some (r, mkBvLit d 8 2)
  | .glit .odd r _ => some (r, mkBvLit d 8 2)
  | .sort r .int => some (r, mkSym d 90 .real 0)
  | .sort r .real => some (r, mkSym d 91 .int 0)
  | .sort r .bool => some (r, mkSym d 92 .int 0)
  | .width _ r => some (r, mkSym d 93 .int 0)
  | _ => none

/-- Verify both positive acceptance AND soundness-relevant rejections for every rule in `vrs`. -/
private def checkAllFixtures (vrs : List VerifiedRule) (rom : ByteArray) : Bool :=
  let rules := (vrs.map VerifiedRule.rule).toArray
  Id.run do
    for idx in [0:rules.size] do
      let r := rules[idx]!
      let specs := inferRuleRegSpecs r
      let (d0, regNodes) := allocRegNodes #[] specs
      let isBvV := isBvAppvRule r.concl
      let (d1, e0) := if isBvV then mkSym d0 30 .bv 8 else mkSym d0 30 .int 0
      let (d2, e1) := if isBvV then mkSym d1 31 .bv 8 else mkSym d1 31 .int 0
      let (d3, e2) := if isBvV then mkSym d2 32 .bv 8 else mkSym d2 32 .int 0
      let slices : Array (List Nat) := #[[e0, e1], [e2]]
      let hints : Array Nat := if r.nList == 0 then #[] else #[2, 1]
      let (d4, conclId) := buildPatNode regNodes slices r.concl d3
      let (d5, premList) := buildPatArgs regNodes slices r.prems d4
      let prems := premList.toArray
      if !rareVmExecStep (toTestRareDag d5) rom idx conclId prems hints then
        return false
      let (d6, badConcl) := mkCorruptedConcl d5 conclId
      if rareVmExecStep (toTestRareDag d6) rom idx badConcl prems hints then
        return false
      if prems.size > 0 then
        if rareVmExecStep (toTestRareDag d6) rom idx conclId #[] hints then
          return false
        let (d7, bogusPrem) := mkSym d6 98 .bool 0
        if rareVmExecStep (toTestRareDag d7) rom idx conclId (prems.set! 0 bogusPrem) hints then
          return false
      for g in collectAllGuards r do
        if let some (rv, dG, badVal) := badNodeForGuard d6 g then
          let badRegs := regNodes.set! rv badVal
          let (dG1, gConcl) := buildPatNode badRegs slices r.concl dG
          let (dG2, gPrems) := buildPatArgs badRegs slices r.prems dG1
          if rareVmExecStep (toTestRareDag dG2) rom idx gConcl gPrems.toArray hints then
            return false
    return true

#guard checkAllFixtures arithVerifiedRules arithRomBytes
#guard checkAllFixtures ringVerifiedRules ringRomBytes
#guard checkAllFixtures combinedLibCRules combinedLibCRomBytes

/-! ## 3. Explicit Corpus-Derived Hand-Crafted VM Fixtures (`#guard`) -/

private def findRuleIdx? (vrs : List VerifiedRule) (target : Rule) : Option Nat :=
  vrs.findIdx? (fun vr => decide (compileRuleInstrs vr.rule == compileRuleInstrs target))

-- 3.1 `arith_log6.cpc`: `(= (* -4 (- 4 x)) (* 4 (- x 4))) ⊢ (= (= 4 x) (= x 4))`
private def checkCorpusArithLog6 : Bool :=
  match findRuleIdx? ringVerifiedRules (toVerifiedRule ruleRingIntPolyNormRelEqNegPos).rule with
  | none => false
  | some rid =>
    let (d, x) := mkSym #[] 1 .int 0
    let (d, c4) := mkIntLit d 4
    let (d, cn4) := mkIntLit d (-4)
    let (d, c0) := mkIntLit d 0
    let (d, s4x) := mkApp d NodeOp.intSub.toUInt16 #[c4, x]
    let (d, sx4) := mkApp d NodeOp.intSub.toUInt16 #[x, c4]
    let (d, m1) := mkApp d NodeOp.intMul.toUInt16 #[cn4, s4x]
    let (d, m2) := mkApp d NodeOp.intMul.toUInt16 #[c4, sx4]
    let (d, premOk) := mkApp d NodeOp.eq.toUInt16 #[m1, m2]
    let (d, m0) := mkApp d NodeOp.intMul.toUInt16 #[c0, s4x]
    let (d, premZero) := mkApp d NodeOp.eq.toUInt16 #[m0, m2]
    let (d, eq4x) := mkApp d NodeOp.eq.toUInt16 #[c4, x]
    let (d, eqx4) := mkApp d NodeOp.eq.toUInt16 #[x, c4]
    let (d, conclOk) := mkApp d NodeOp.eq.toUInt16 #[eq4x, eqx4]
    let dag := toTestRareDag d
    rareVmExecStep dag ringRomBytes rid conclOk #[premOk] #[] &&
      !rareVmExecStep dag ringRomBytes rid conclOk #[premZero] #[]

#guard checkCorpusArithLog6

-- 3.2 `bv_bv_to_int_zext.cpc` (`w = 16`): odd-unit `bv_poly_norm_eq` accepts `123#16` & `65413#16`,
-- rejects even `122#16`!
private def checkCorpusBvPolyNormEq16 : Bool :=
  match findRuleIdx? ringVerifiedRules (toVerifiedRule ruleRingBvPolyNormEq).rule with
  | none => false
  | some rid =>
    let (d, t5) := mkSym #[] 1 .bv 16
    let (d, k123) := mkBvLit d 16 123
    let (d, kNeg123) := mkBvLit d 16 65413
    let (d, kEven) := mkBvLit d 16 122
    let (d, sub1) := mkApp d NodeOp.bvsub.toUInt16 #[t5, k123]
    let (d, sub2) := mkApp d NodeOp.bvsub.toUInt16 #[k123, t5]
    let (d, mul1) := mkApp d NodeOp.bvmul.toUInt16 #[k123, sub1]
    let (d, mul2) := mkApp d NodeOp.bvmul.toUInt16 #[kNeg123, sub2]
    let (d, premOk) := mkApp d NodeOp.eq.toUInt16 #[mul1, mul2]
    let (d, mulEven) := mkApp d NodeOp.bvmul.toUInt16 #[kEven, sub1]
    let (d, premEven) := mkApp d NodeOp.eq.toUInt16 #[mulEven, mul2]
    let (d, eqL) := mkApp d NodeOp.eq.toUInt16 #[t5, k123]
    let (d, eqR) := mkApp d NodeOp.eq.toUInt16 #[k123, t5]
    let (d, concl) := mkApp d NodeOp.eq.toUInt16 #[eqL, eqR]
    let dag := toTestRareDag d
    rareVmExecStep dag ringRomBytes rid concl #[premOk] #[] &&
      !rareVmExecStep dag ringRomBytes rid concl #[premEven] #[]

#guard checkCorpusBvPolyNormEq16

-- 3.3 `arith_int-eq-conflict-simple.cpc`: `(= (to_real t) 1/2) ↦ false` under non-int premise
private def checkCorpusIntEqConflict : Bool :=
  match findRuleIdx? arithVerifiedRules (toVerifiedRule ruleArithIntEqConflict).rule with
  | none => false
  | some rid =>
    let (d, t) := mkSym #[] 1 .int 0
    let (d, z1) := mkIntLit d 1
    let (d, z2) := mkIntLit d 2
    let (d, r1) := mkApp d NodeOp.toReal.toUInt16 #[z1]
    let (d, r2) := mkApp d NodeOp.toReal.toUInt16 #[z2]
    let (d, half) := mkApp d NodeOp.realDivTotal.toUInt16 #[r1, r2]
    let (d, flHalf) := mkApp d NodeOp.toInt.toUInt16 #[half]
    let (d, trFlHalf) := mkApp d NodeOp.toReal.toUInt16 #[flHalf]
    let (d, isIntEq) := mkApp d NodeOp.eq.toUInt16 #[trFlHalf, half]
    let (d, bFalse) := mkBoolConst d false
    let (d, bTrue) := mkBoolConst d true
    let (d, prem) := mkApp d NodeOp.eq.toUInt16 #[isIntEq, bFalse]
    let (d, trT) := mkApp d NodeOp.toReal.toUInt16 #[t]
    let (d, lhs) := mkApp d NodeOp.eq.toUInt16 #[trT, half]
    let (d, conclOk) := mkApp d NodeOp.eq.toUInt16 #[lhs, bFalse]
    let (d, conclBad) := mkApp d NodeOp.eq.toUInt16 #[lhs, bTrue]
    let dag := toTestRareDag d
    rareVmExecStep dag arithRomBytes rid conclOk #[prem] #[] &&
      !rareVmExecStep dag arithRomBytes rid conclBad #[prem] #[]

#guard checkCorpusIntEqConflict

-- 3.4 `arith_mod-simp.cpc`: variadic `(mod_total (+ a (mod_total r c) b) c)` rewrite
private def checkCorpusModOverMod : Bool :=
  match findRuleIdx? arithVerifiedRules (toVerifiedRule ruleArithModOverMod).rule with
  | none => false
  | some rid =>
    let (d, a) := mkSym #[] 1 .int 0
    let (d, r) := mkSym d 2 .int 0
    let (d, b) := mkSym d 3 .int 0
    let (d, c) := mkSym d 4 .int 0
    let (d, cOther) := mkSym d 5 .int 0
    let (d, z0) := mkIntLit d 0
    let (d, bFalse) := mkBoolConst d false
    let (d, eqC0) := mkApp d NodeOp.eq.toUInt16 #[c, z0]
    let (d, prem) := mkApp d NodeOp.eq.toUInt16 #[eqC0, bFalse]
    let (d, modRC) := mkApp d NodeOp.intModTotal.toUInt16 #[r, c]
    let (d, modRBad) := mkApp d NodeOp.intModTotal.toUInt16 #[r, cOther]
    let (d, sumL) := mkApp d NodeOp.intAdd.toUInt16 #[a, modRC, b]
    let (d, sumBad) := mkApp d NodeOp.intAdd.toUInt16 #[a, modRBad, b]
    let (d, sumR) := mkApp d NodeOp.intAdd.toUInt16 #[a, r, b]
    let (d, lhs) := mkApp d NodeOp.intModTotal.toUInt16 #[sumL, c]
    let (d, lhsBad) := mkApp d NodeOp.intModTotal.toUInt16 #[sumBad, c]
    let (d, rhs) := mkApp d NodeOp.intModTotal.toUInt16 #[sumR, c]
    let (d, conclOk) := mkApp d NodeOp.eq.toUInt16 #[lhs, rhs]
    let (d, conclBad) := mkApp d NodeOp.eq.toUInt16 #[lhsBad, rhs]
    let dag := toTestRareDag d
    rareVmExecStep dag arithRomBytes rid conclOk #[prem] #[1, 1] &&
      !rareVmExecStep dag arithRomBytes rid conclBad #[prem] #[1, 1]

#guard checkCorpusModOverMod

/-! ## 4. End-to-End `CPC1` `Dag.DagView` (`DagWf`) -> `Model` Soundness Transfer (`<= std3`) -/

private def execLibCRules : List VerifiedRule :=
  [ toVerifiedRule ruleArithElimLeqInt
  , schemaArithRedIsInt
  , toVerifiedRule ruleRingIntSubSelf
  , toVerifiedRule ruleRingRealAddNegSelf
  , toVerifiedRule ruleRingBvAddZeroRight
  ]

private def execLibCRomBytes : ByteArray :=
  (encodeVerifiedRom execLibCRules).getD ByteArray.empty

private theorem execLibCRom_sound : SemRomSound execLibCRomBytes := by
  have hsome : (encodeVerifiedRom execLibCRules).isSome = true := by decide
  cases h : encodeVerifiedRom execLibCRules with
  | none => simp [h] at hsome
  | some rom =>
    have hEq : execLibCRomBytes = rom := by simp [execLibCRomBytes, h]
    rw [hEq]
    exact encodeVerifiedRom_sound h

private def finalizeTestProb (sorts : Array SortRec) (syms : Array SymRec)
    (nodes : Array NodeRec) (lits : Array UInt64) (asserts : Array TermId) : Prob :=
  let hdr0 : ProbHeader :=
    { magic := probMagic, version := formatVersion,
      nSorts := UInt32.ofNat sorts.size, nSyms := UInt32.ofNat syms.size,
      nNodes := UInt32.ofNat nodes.size, nPool := 0,
      nLit := UInt32.ofNat lits.size, nAsserts := UInt32.ofNat asserts.size,
      nLemmas := 0, nDt := 0, probBytes := 0, romBytes := 0 }
  { header := { hdr0 with probBytes := UInt32.ofNat hdr0.layout.totalBytes },
    sorts, syms, nodes, pool := #[], lits, asserts, lemmas := #[], dt := #[] }

private def emptyTestCert : Cert :=
  let hdr : CertHeader :=
    { magic := certMagic, version := formatVersion,
      nSortsX := 0, nSymsX := 0, nNodesX := 0, nPoolX := 0, nLitX := 0,
      nSteps := 0, stepWords := 0, maxDepth := 0, auxBytes := 0, scratchBytes := 0 }
  { header := hdr, sortsX := #[], symsX := #[], nodesX := #[], poolX := #[],
    litsX := #[], steps := #[], aux := [] }

-- Multi-sort `CPC1` `Dag.DagView` (`Bool` = 0, `Int` = 1, `Real` = 2, `BitVec 8` = 3):
--  0: symRef x : Int
--  1: intPos 0 : Int
--  2: intLe(0, 1) : Bool          -- (x <= 0)
--  3: intGe(1, 0) : Bool          -- (0 >= x)
--  4: eq(2, 3) : Bool             -- ((x <= 0) = (0 >= x)), `ruleArithElimLeqInt`
--  5: intSub(0, 0) : Int          -- (x - x)
--  6: eq(5, 1) : Bool             -- ((x - x) = 0), `ruleRingIntSubSelf`
--  7: symRef r : Real
--  8: toReal(1) : Real            -- (to_real 0)
--  9: realNegOp(7) : Real         -- (- r)
-- 10: realAdd(7, 9) : Real        -- (r + (- r))
-- 11: eq(10, 8) : Bool            -- ((r + (- r)) = (to_real 0)), `ruleRingRealAddNegSelf`
-- 12: isInt(7) : Bool             -- (is_int r)
-- 13: toInt(7) : Int              -- (to_int r)
-- 14: toReal(13) : Real           -- (to_real (to_int r))
-- 15: eq(14, 7) : Bool            -- ((to_real (to_int r)) = r)
-- 16: eq(12, 15) : Bool           -- `schemaArithRedIsInt`
-- 17: symRef b : BV8
-- 18: bvLit 0#8 : BV8
-- 19: bvadd(17, 18) : BV8         -- (bvadd b 0#8)
-- 20: eq(19, 17) : Bool           -- ((bvadd b 0#8) = b), `ruleRingBvAddZeroRight`
private def libCTestDag : Dag.DagView :=
  let sorts : Array SortRec :=
    #[ { self := 0, kind := .bool, a := 0, b := 0 }
     , { self := 1, kind := .int,  a := 0, b := 0 }
     , { self := 2, kind := .real, a := 0, b := 0 }
     , { self := 3, kind := .bv,   a := 8, b := 0 } ]
  let syms : Array SymRec :=
    #[ { self := 0, kind := .funSym, arity := 0, retSort := 1, argPoolOff := 0 }
     , { self := 1, kind := .funSym, arity := 0, retSort := 2, argPoolOff := 0 }
     , { self := 2, kind := .funSym, arity := 0, retSort := 3, argPoolOff := 0 } ]
  let nodes : Array NodeRec :=
    #[ { a0 := 0,  a1 := 0,  op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 1 }
     , { a0 := 0,  a1 := 0,  op := NodeOp.intPos.toUInt16,    ar := .literal, sortId := 1 }
     , { a0 := 0,  a1 := 1,  op := NodeOp.intLe.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 1,  a1 := 0,  op := NodeOp.intGe.toUInt16,     ar := .inline2, sortId := 0 }
     , { a0 := 2,  a1 := 3,  op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 0,  a1 := 0,  op := NodeOp.intSub.toUInt16,    ar := .inline2, sortId := 1 }
     , { a0 := 5,  a1 := 1,  op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 1,  a1 := 0,  op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 2 }
     , { a0 := 1,  a1 := 0,  op := NodeOp.toReal.toUInt16,    ar := .inline1, sortId := 2 }
     , { a0 := 7,  a1 := 0,  op := NodeOp.realNegOp.toUInt16, ar := .inline1, sortId := 2 }
     , { a0 := 7,  a1 := 9,  op := NodeOp.realAdd.toUInt16,   ar := .inline2, sortId := 2 }
     , { a0 := 10, a1 := 8,  op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 7,  a1 := 0,  op := NodeOp.isInt.toUInt16,     ar := .inline1, sortId := 0 }
     , { a0 := 7,  a1 := 0,  op := NodeOp.toInt.toUInt16,     ar := .inline1, sortId := 1 }
     , { a0 := 13, a1 := 0,  op := NodeOp.toReal.toUInt16,    ar := .inline1, sortId := 2 }
     , { a0 := 14, a1 := 7,  op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 12, a1 := 15, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 }
     , { a0 := 2,  a1 := 0,  op := NodeOp.symRef.toUInt16,    ar := .symRef,  sortId := 3 }
     , { a0 := 0,  a1 := 1,  op := NodeOp.bvLit.toUInt16,     ar := .literal, sortId := 3 }
     , { a0 := 17, a1 := 18, op := NodeOp.bvadd.toUInt16,     ar := .inline2, sortId := 3 }
     , { a0 := 19, a1 := 17, op := NodeOp.eq.toUInt16,        ar := .inline2, sortId := 0 } ]
  let prob := finalizeTestProb sorts syms nodes #[0] #[4, 6, 11, 16, 20]
  { prob, cert := emptyTestCert }

#guard libCTestDag.checkWf
-- Full ROM checks on `arithRomBytes` & `ringRomBytes`
#guard rareVmExecStep (toRareDagView libCTestDag) arithRomBytes 4 4 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) arithRomBytes 65 16 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) ringRomBytes 8 6 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) ringRomBytes 39 11 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) ringRomBytes 66 20 #[] #[]
-- Focused ROM checks on `execLibCRomBytes`
#guard rareVmExecStep (toRareDagView libCTestDag) execLibCRomBytes 0 4 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) execLibCRomBytes 1 16 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) execLibCRomBytes 2 6 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) execLibCRomBytes 3 11 #[] #[]
#guard rareVmExecStep (toRareDagView libCTestDag) execLibCRomBytes 4 20 #[] #[]

private theorem checkDagWf_emptyCert_of_tables {p : Prob} {pSorts : Array SmtSort}
    {pSyms : Array (SymKind × FunSig)} {pNodes : Array ValidNodeInfo}
    (hpFr : p.wellFramedB = true) (hpDt : (p.header.nDt != 0) = false)
    (hpS : resolveSortTable? p.sorts.toList #[] = some pSorts)
    (hpSy : resolveSymTable? p.pool pSorts p.syms.toList #[] = some pSyms)
    (hpN : validateNodeTable? p.pool p.lits pSorts pSyms p.nodes.toList #[] = some pNodes)
    (hAss : allBoolNodeIdsB pNodes p.asserts.toList = true)
    (hLem : allBoolNodeIdsB pNodes p.lemmas.toList = true) :
    DagWf p emptyTestCert := by
  have hvp : validateProbTables? p = some (pSorts, pSyms, pNodes) := by
    unfold validateProbTables?
    simp only [hpFr, hpDt, hpS, hpSy, hpN, hAss, hLem, Bool.not_true, Bool.false_or,
      Bool.false_eq_true, ↓reduceIte, Bool.and_self, Bind.bind, Option.bind]
  have hcFr : emptyTestCert.wellFramedB = true := by decide
  have hcS : resolveSortTable? emptyTestCert.sortsX.toList pSorts = some pSorts := rfl
  have hcSy : resolveSymTable? emptyTestCert.poolX pSorts emptyTestCert.symsX.toList pSyms =
      some pSyms := rfl
  have hcN : validateNodeTable? emptyTestCert.poolX emptyTestCert.litsX pSorts pSyms
      emptyTestCert.nodesX.toList pNodes = some pNodes := rfl
  have hSt : validateCertStepsLoop p emptyTestCert pNodes 0 #[] []
      emptyTestCert.steps.toList = true := rfl
  unfold DagWf checkDagWf
  simp only [hcFr, hvp, hcS, hcSy, hcN, hSt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]

private theorem vNode_cons {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)}
    {r : NodeRec} {rs : List NodeRec} {acc out : Array ValidNodeInfo} {info : ValidNodeInfo}
    (h1 : validateNodeRec? pool lits sorts syms acc r = some info)
    (h2 : validateNodeTable? pool lits sorts syms rs (acc.push info) = some out) :
    validateNodeTable? pool lits sorts syms (r :: rs) acc = some out := by
  simp only [validateNodeTable?, h1, h2]

private theorem vNode_symRef {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 sid : UInt32} {skind : SymKind} {ret : SmtSort}
    (hsid : sorts[sid.toNat]? = some ret)
    (hsym : syms[a0.toNat]? = some (skind, { args := [], ret := ret })) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1 := 0, op := NodeOp.symRef.toUInt16, ar := .symRef, sortId := sid } =
      some { sort := ret, varSymId? := if skind == .varSym then some a0.toNat else none } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hsym with ⟨hltSy, hgetSy⟩
  have hneOp : (NodeOp.symRef != NodeOp.symRef) = false := rfl
  unfold validateNodeRec?
  simp only [hltS, hltSy, ↓reduceDIte, hgetS, hgetSy, NodeOp.ofUInt16?_toUInt16, hneOp,
    bne_self_eq_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, List.isEmpty_nil,
    beq_self_eq_true, Bool.and_self, Bind.bind, Option.bind]

private theorem vNode_inline1 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size)
    (htyp : checkOpTypingB acc op [a0.toNat] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1 := 0, op := op.toUInt16, ar := .inline1, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  have h0 : ¬ a0.toNat ≥ acc.size := by omega
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, h0, htyp]

private theorem vNode_inline2 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {a0 a1 sid : UInt32} {op : NodeOp} {declSort : SmtSort}
    (hsid : sorts[sid.toNat]? = some declSort)
    (hno : isNonOpNodeTag op = false) (hnb : isBinderNodeOp op = false)
    (ha0 : a0.toNat < acc.size) (ha1 : a1.toNat < acc.size)
    (htyp : checkOpTypingB acc op [a0.toNat, a1.toNat] declSort = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0, a1, op := op.toUInt16, ar := .inline2, sortId := sid } =
      some { sort := declSort } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  have h0 : ¬ a0.toNat ≥ acc.size := by omega
  have h1 : ¬ a1.toNat ≥ acc.size := by omega
  unfold validateNodeRec?
  simp only [hltS, ↓reduceDIte, hgetS, NodeOp.ofUInt16?_toUInt16, hno, hnb, h0, h1, htyp,
    decide_false, Bool.false_or, Bool.false_eq_true, ↓reduceIte, Bind.bind, Option.bind]

private theorem vNode_intPos0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} (hsid : sorts[sid.toNat]? = some .int) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 0, op := NodeOp.intPos.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .int, natLit? := some 0 } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, extractLitLimbs?,
    nonZeroTopLimbB, limbsToNat]

private theorem vNode_bvLit0 {pool : Array UInt32} {lits : Array UInt64}
    {sorts : Array SmtSort} {syms : Array (SymKind × FunSig)} {acc : Array ValidNodeInfo}
    {sid : UInt32} {w : Nat} (hsid : sorts[sid.toNat]? = some (.bv w))
    (hlit0 : lits[0]? = some 0)
    (hcan : bvLitCanonicalB w [0] = true) :
    validateNodeRec? pool lits sorts syms acc
      { a0 := 0, a1 := 1, op := NodeOp.bvLit.toUInt16, ar := .literal, sortId := sid } =
      some { sort := .bv w } := by
  rcases Array.getElem?_eq_some_iff.mp hsid with ⟨hltS, hgetS⟩
  rcases Array.getElem?_eq_some_iff.mp hlit0 with ⟨hltL, hgetL⟩
  have hnotgt : ¬ (0 + 1 > lits.size) := by omega
  have hlimbs : extractLitLimbs? lits 0 1 = some [0] := by
    simp [extractLitLimbs?, hltL, hgetL]
  unfold validateNodeRec?
  simp [hltS, hgetS, NodeOp.ofUInt16?_toUInt16, hnotgt, hlimbs, hcan]

private abbrev libCSorts : Array SmtSort := #[.bool, .int, .real, .bv 8]

private abbrev libCSyms : Array (SymKind × FunSig) :=
  #[ (.funSym, { args := [], ret := .int })
   , (.funSym, { args := [], ret := .real })
   , (.funSym, { args := [], ret := .bv 8 }) ]

private abbrev libCNodes : Array ValidNodeInfo :=
  #[ { sort := .int }, { sort := .int, natLit? := some 0 }
   , { sort := .bool }, { sort := .bool }, { sort := .bool }
   , { sort := .int }, { sort := .bool }
   , { sort := .real }, { sort := .real }, { sort := .real }
   , { sort := .real }, { sort := .bool }
   , { sort := .bool }, { sort := .int }, { sort := .real }
   , { sort := .bool }, { sort := .bool }
   , { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bv 8 }, { sort := .bool } ]

private theorem libCTestDag_wf : libCTestDag.Wf := by
  have hpN : validateNodeTable? libCTestDag.prob.pool libCTestDag.prob.lits
      libCSorts libCSyms libCTestDag.prob.nodes.toList #[] = some libCNodes := by
    apply vNode_cons (vNode_symRef rfl rfl)
    apply vNode_cons (vNode_intPos0 rfl)
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline2 (declSort := .int) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons (vNode_symRef rfl rfl)
    apply vNode_cons
      (vNode_inline1 (declSort := .real) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline1 (declSort := .real) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .real) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline1 (declSort := .bool) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline1 (declSort := .int) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline1 (declSort := .real) rfl rfl rfl (by decide)
        (by dsimp only [checkOpTypingB]; simp))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons (vNode_symRef rfl rfl)
    apply vNode_cons (vNode_bvLit0 (w := 8) rfl rfl (by decide))
    apply vNode_cons
      (vNode_inline2 (declSort := .bv 8) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    apply vNode_cons
      (vNode_inline2 (declSort := .bool) rfl rfl rfl (by decide) (by decide)
        (by dsimp only [checkOpTypingB]; simp [allEqSort]))
    rfl
  have hAss : allBoolNodeIdsB libCNodes libCTestDag.prob.asserts.toList = true := by
    simp [allBoolNodeIdsB, libCNodes, libCTestDag, finalizeTestProb]
  exact checkDagWf_emptyCert_of_tables (by decide) (by decide) rfl rfl hpN hAss rfl

private theorem libCTestDag_resolvedSorts :
    libCTestDag.resolvedSorts = #[.bool, .int, .real, .bv 8] := rfl

private theorem libCTestDag_sortOf (i : Nat) :
    libCTestDag.sortOf i = (#[.bool, .int, .real, .bv 8][i]?).getD .bool := by
  simp [Dag.DagView.sortOf, libCTestDag_resolvedSorts]

private theorem libCTestDag_nodeSort (n : Nat) :
    libCTestDag.nodeSort n =
      if n == 17 || n == 18 || n == 19 then .bv 8
      else if n == 0 || n == 1 || n == 5 || n == 13 then .int
      else if n == 7 || n == 8 || n == 9 || n == 10 || n == 14 then .real
      else .bool := by
  match n with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
  | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
    unfold Dag.DagView.nodeSort
    simp only [libCTestDag_sortOf]
    simp [Dag.DagView.nodeRec?, libCTestDag, finalizeTestProb, emptyTestCert]
  | n + 21 =>
    have h1 : ¬ (n + 21 < 21) := by omega
    unfold Dag.DagView.nodeSort Dag.DagView.nodeRec?
    simp [libCTestDag, finalizeTestProb, emptyTestCert, h1]

private theorem toRareDagView_libCTestDag :
    toRareDagView libCTestDag =
      { nodeOp := libCTestDag.nodeOpCode
        nodeArgs := fun nid =>
          match libCTestDag.nodeChildren? nid with | some cs => cs.toArray | none => #[]
        nodeBitWidth := fun n => if n == 17 || n == 18 || n == 19 then 8 else 0
        nodeConst := fun n => if n == 1 || n == 18 then some 0 else none
        nodeSort := fun n =>
          if n == 17 || n == 18 || n == 19 then .bv
          else if n == 0 || n == 1 || n == 5 || n == 13 then .int
          else if n == 7 || n == 8 || n == 9 || n == 10 || n == 14 then .real
          else .bool
        nodeSortId := libCTestDag.nodeSortId
        nodeIsNil := rareNodeIsNil libCTestDag } := by
  simp only [toRareDagView]
  congr 1
  · funext n
    unfold Dag.DagView.nodeBitWidth
    rw [libCTestDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => decide
    | n + 21 => simp
  · funext n
    unfold rareNodeConst rareBvLitConst? Dag.DagView.intLitAt?
    simp only [Bind.bind, Option.bind, libCTestDag_nodeSort, libCTestDag_sortOf]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 =>
      simp [Dag.DagView.nodeRec?, Dag.DagView.litsForNode, libCTestDag, finalizeTestProb,
        emptyTestCert, extractLitLimbs?, nonZeroTopLimbB, limbsToNat, bvLitCanonicalB]
      try rfl
    | n + 21 =>
      have h1 : ¬ (n + 21 < 21) := by omega
      simp [Dag.DagView.nodeRec?, libCTestDag, finalizeTestProb, emptyTestCert, h1]
  · funext n
    rw [libCTestDag_nodeSort n]
    match n with
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10
    | 11 | 12 | 13 | 14 | 15 | 16 | 17 | 18 | 19 | 20 => decide
    | n + 21 => simp [sortTagOfSmtSort]

private theorem dag_arith_elim_leq_valid (M : Model libCTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    libCTestDag.holdsNode M 4 env :=
  rareVmExecStep_rom_dag_sound libCTestDag_wf M execLibCRom_sound
    (ruleId := 0) (concl := 4) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc)
    (by rw [toRareDagView_libCTestDag]; decide) env (by intro _ hc; cases hc)

private theorem dag_arith_red_is_int_valid (M : Model libCTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    libCTestDag.holdsNode M 16 env :=
  rareVmExecStep_rom_dag_sound libCTestDag_wf M execLibCRom_sound
    (ruleId := 1) (concl := 16) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc)
    (by rw [toRareDagView_libCTestDag]; decide) env (by intro _ hc; cases hc)

private theorem dag_ring_int_sub_self_valid (M : Model libCTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    libCTestDag.holdsNode M 6 env :=
  rareVmExecStep_rom_dag_sound libCTestDag_wf M execLibCRom_sound
    (ruleId := 2) (concl := 6) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc)
    (by rw [toRareDagView_libCTestDag]; decide) env (by intro _ hc; cases hc)

private theorem dag_ring_real_add_neg_valid (M : Model libCTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    libCTestDag.holdsNode M 11 env :=
  rareVmExecStep_rom_dag_sound libCTestDag_wf M execLibCRom_sound
    (ruleId := 3) (concl := 11) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc)
    (by rw [toRareDagView_libCTestDag]; decide) env (by intro _ hc; cases hc)

private theorem dag_ring_bv_add_zero_valid (M : Model libCTestDag.sig)
    (env : VarEnv M.R M.U M.D) :
    libCTestDag.holdsNode M 20 env :=
  rareVmExecStep_rom_dag_sound libCTestDag_wf M execLibCRom_sound
    (ruleId := 4) (concl := 20) (prems := #[]) (hints := #[])
    (by decide) (by intro _ hc; cases hc)
    (by rw [toRareDagView_libCTestDag]; decide) env (by intro _ hc; cases hc)

/-! ## 5. Strict `<= std3` Axiom & Module-Import Firewall Audits -/

#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.arithRom_encode_isSome
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.arithRom_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithElimGtReal
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithAbsIntGt
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithModOverMod
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithModOverModMult
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithDivisibleElim
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithToIntElim
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithIntEqConflict
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.ruleArithIntGeqTighten
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.schemaArithRedToInt
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.schemaArithRedIntLog2
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.schemaArithRedDivTotalNegLit
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.schemaArithRedModTotalSym
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ringRom_encode_isSome
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ringRom_sound
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingIntCollectCoeff
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingIntAddDropZeroV
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingRealLeftDistrib
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingToRealMul
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingBvNegMulOnes
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingBvAddDropZeroV
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingBvPolyNormEq
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingIntPolyNormRelLtNeg
#assert_std3 LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ruleRingRealPolyNormRelGeNeg
#assert_std3 LeanQbeTest.T.Cpc.RareLibArithTest.dag_arith_elim_leq_valid
#assert_std3 LeanQbeTest.T.Cpc.RareLibArithTest.dag_arith_red_is_int_valid
#assert_std3 LeanQbeTest.T.Cpc.RareLibArithTest.dag_ring_int_sub_self_valid
#assert_std3 LeanQbeTest.T.Cpc.RareLibArithTest.dag_ring_real_add_neg_valid
#assert_std3 LeanQbeTest.T.Cpc.RareLibArithTest.dag_ring_bv_add_zero_valid

meta section

open Lean Elab Command
open LeanQbeTest.T.Common.AxiomAudit

run_cmd liftTermElabM do
  checkAllowedAxioms [
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.arithVerifiedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.arithRom_encode_isSome,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Arith.arithRom_sound,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ringVerifiedRules,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ringRom_encode_isSome,
    ``LeanQbe.T.Examples.Cpc.Rare.Lib.Ring.ringRom_sound,
    ``LeanQbeTest.T.Cpc.RareLibArithTest.dag_arith_elim_leq_valid,
    ``LeanQbeTest.T.Cpc.RareLibArithTest.dag_arith_red_is_int_valid,
    ``LeanQbeTest.T.Cpc.RareLibArithTest.dag_ring_int_sub_self_valid,
    ``LeanQbeTest.T.Cpc.RareLibArithTest.dag_ring_real_add_neg_valid,
    ``LeanQbeTest.T.Cpc.RareLibArithTest.dag_ring_bv_add_zero_valid
  ]

run_cmd do
  let env ← getEnv
  for modNm in
      [ `LeanQbe.T.Examples.Cpc.Rare.Lib.Arith
      , `LeanQbe.T.Examples.Cpc.Rare.Lib.Ring ] do
    let some idx := env.getModuleIdx? modNm
      | throwError "Missing module {modNm}"
    let imps := env.header.moduleData[idx.toNat]!.imports
    for imp in imps do
      let modStr := imp.module.toString
      if imp.isMeta && imp.isExported && modStr != "Init" && !modStr.startsWith "Init." then
        throwError "{modNm} exposes public meta import {imp.module}"
      if imp.isExported && (modStr.endsWith "Tactics" || imp.module == `Lean) then
        throwError "{modNm} publicly imports forbidden meta/tactic module {imp.module}"

end

end LeanQbeTest.T.Cpc.RareLibArithTest
