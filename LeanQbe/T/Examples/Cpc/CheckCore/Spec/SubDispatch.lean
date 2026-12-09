/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Wire.AuxWire
public import LeanQbe.T.Examples.LratBytes.Ref.Format
public import LeanQbe.T.Examples.GrindCheckers.CC.Wire
public import LeanQbe.T.Examples.GrindCheckers.Linarith.Wire
public import LeanQbe.T.Examples.GrindCheckers.BvPoly.Spec
public import LeanQbe.T.Examples.GrindCheckers.AC.Wire
public import LeanQbe.T.Examples.GrindCheckers.CommRing.Bv64Prog
public import LeanQbe.T.Examples.GrindCheckers.CommRing.IntProg
public import LeanQbe.T.Examples.GrindCheckers.Cutsat.Sem
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia

/-!
# Shared Sub-Checker Dispatcher & Extended Replay Specifications (`Cpc.CheckCore.Spec.SubDispatch`)

100% theorem-free `[P-Spec]`-pure FrameCalc `Spec` contracts (`≤ 12` conjuncts per `pre`/`post`,
`0` `Model`/`Proof` imports) for all 57 C0 functions across:
- `Cpc.CheckCore.Src.SubCcLfk` (`21` functions: `CC01`, `LFK1`/`ORD1`, `LIA` B&B)
- `Cpc.CheckCore.Src.SubBvpLrat` (`18` functions: `BVP1` 64-bit, `subLrat`)
- `Cpc.CheckCore.Src.SubAcCrpLia` (`18` functions: `AC01`, `CRP1` `Bv64`+`Int`/`Real`, `LIA1`
  `Cutsat`, fail-closed `subArt` `0x0088` closing `S4-03`, `cpc_check_sub_dispatch`,
  `cpc_dispatch_rule`, `cpc_replay_one_step_ext`, `cpc_replay_loop_ext`,
  `cpc_check_phase1_core_bytes`, and `cpc_check_sundance_core_bytes`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

open Std.Sat
open Std.ExtHashMap
open Lean.Grind
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.LratBytes
open LeanQbe.T.Examples.GrindCheckers
open LeanQbe.T.Examples.GrindCheckers.BvPoly
open LeanQbe.T.Examples.GrindCheckers.AC
open LeanQbe.T.Examples.GrindCheckers.CommRing
open LeanQbe.T.Examples.GrindCheckers.Cutsat
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubCcLfk
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubBvpLrat
open LeanQbe.T.Examples.Cpc.CheckCore.Src.SubAcCrpLia
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-! ## 1. Pure Byte Helpers, Disjunct Clause Search, & Evaluator-Agnostic Homomorphisms -/

/-- Read a little-endian `u32` (zero-extended to `BitVec 64`) at byte offset `byteOff` in `bs`. -/
@[expose] def auxRd32 (bs : List UInt8) (byteOff : Nat) : BitVec 64 :=
  let b0 := (bs.getD byteOff 0).toNat
  let b1 := (bs.getD (byteOff + 1) 0).toNat
  let b2 := (bs.getD (byteOff + 2) 0).toNat
  let b3 := (bs.getD (byteOff + 3) 0).toNat
  BitVec.ofNat 64 (b0 + 256 * b1 + 65536 * b2 + 16777216 * b3)

/-- Read a little-endian `u64` at byte offset `byteOff` in `bs`. -/
@[expose] def auxRd64 (bs : List UInt8) (byteOff : Nat) : BitVec 64 :=
  auxRd32 bs byteOff ||| (auxRd32 bs (byteOff + 4) <<< 32)

/-- Extract `nVars` `u32` `TermId`s stored at byte offsets `4 * (1 + startIdx + k)` of `vmapBs`. -/
@[expose] def auxVmapTids (vmapBs : List UInt8) (startIdx count : Nat) : List UInt32 :=
  (List.range count).map fun k =>
    UInt32.ofNat (auxRd32 vmapBs (4 * (1 + startIdx + k))).toNat

/-- Unwrap unary `not` (`inline1`, `NodeOp.not`) in `d`. -/
@[expose] def subUnwrapNot? (d : DagView) (tid : Nat) : Option UInt32 :=
  match d.nodeRec? tid with
  | some nr =>
    if nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16 then some nr.a0 else none
  | none => none

/-- Binary (`inline2` or 2-element `pooled`) children of a `wantOp` node in `d`. -/
@[expose] def subBinChildren? (d : DagView) (tid : Nat) (wantOp : UInt16) :
    Option (UInt32 × UInt32) :=
  match d.nodeRec? tid with
  | some nr =>
    if nr.op != wantOp then none
    else if nr.ar == .inline2 then some (nr.a0, nr.a1)
    else if nr.ar == .pooled && nr.a1 == 2 then
      let pool := d.poolForNode tid
      match pool[nr.a0.toNat]?, pool[nr.a0.toNat + 1]? with
      | some c0, some c1 => some (c0, c1)
      | _, _ => none
    else none
  | none => none

/-- Inductive right-nested / pooled `OR` disjunct membership (`concl` has a disjunct satisfying
`P`). -/
inductive DagOrHasDisjunct (d : DagView) (P : Nat → Prop) : Nat → Prop where
  | here {tid : Nat} (hLt : tid < d.nNodes) (hP : P tid) : DagOrHasDisjunct d P tid
  | inline2Left {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .inline2)
      (hA0Lt : nr.a0.toNat < d.nNodes) (hP : P nr.a0.toNat) :
      DagOrHasDisjunct d P tid
  | inline2Right {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .inline2)
      (hTail : DagOrHasDisjunct d P nr.a1.toNat) :
      DagOrHasDisjunct d P tid
  | pooled {tid : Nat} {nr : NodeRec} {k : Nat} {lk : UInt32}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .pooled)
      (hk : k < nr.a1.toNat)
      (hPool : (d.poolForNode tid)[nr.a0.toNat + k]? = some lk)
      (hLkLt : lk.toNat < d.nNodes) (hP : P lk.toNat) :
      DagOrHasDisjunct d P tid

/-- Unified step-clause justification: either a premise satisfies `matchPrem` or `concl` contains
an `OR` disjunct satisfying `matchConcl`. -/
@[expose] def DagClauseJustifies (d : DagView) (premTerms : List TermId) (concl : TermId)
    (matchPrem matchConcl : Nat → Prop) : Prop :=
  (∃ t ∈ premTerms, t.toNat < d.nNodes ∧ matchPrem t.toNat) ∨
  DagOrHasDisjunct d matchConcl concl.toNat

/-- Evaluator-agnostic `Int` ring homomorphism over `d : DagView`. -/
@[expose] def IsIntHom (d : DagView) (val : Nat → Int) : Prop :=
  (∀ i < d.nNodes, ∀ nr limbs,
    d.nodeRec? i = some nr → nr.ar = .literal →
    extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs →
    (nr.op = NodeOp.intPos.toUInt16 → val i = (limbsToNat limbs : Int)) ∧
    (nr.op = NodeOp.intNeg.toUInt16 → val i = -(limbsToNat limbs : Int))) ∧
  (∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr →
    (nr.ar = .inline1 → nr.op = NodeOp.intNegOp.toUInt16 → val i = - val nr.a0.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.intAdd.toUInt16 →
      val i = val nr.a0.toNat + val nr.a1.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.intSub.toUInt16 →
      val i = val nr.a0.toNat - val nr.a1.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.intMul.toUInt16 →
      val i = val nr.a0.toNat * val nr.a1.toNat) ∧
    (nr.ar = .pooled → nr.op = NodeOp.intAdd.toUInt16 → 2 ≤ nr.a1.toNat →
      val i = ((List.range nr.a1.toNat).map fun k =>
        match (d.poolForNode i)[nr.a0.toNat + k]? with
        | some ck => val ck.toNat
        | none => 0).sum) ∧
    (nr.ar = .pooled → nr.op = NodeOp.intMul.toUInt16 → nr.a1 = 2 →
      ∀ c0 c1, (d.poolForNode i)[nr.a0.toNat]? = some c0 →
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 →
        val i = val c0.toNat * val c1.toNat))

/-- Evaluator-agnostic `Real` (`[RealField R]`) ring homomorphism over `d : DagView` paired with
an `Int` homomorphism `ival`. -/
@[expose] def IsRealHom (d : DagView) {R : Type} [RealField R]
    (ival : Nat → Int) (rval : Nat → R) : Prop :=
  IsIntHom d ival ∧
  (∀ i < d.nNodes, ∀ nr limbs q,
    d.nodeRec? i = some nr → nr.ar = .literal → nr.op = NodeOp.realLit.toUInt16 →
    extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs →
    limbsToRat? limbs = some q →
    rval i = RealField.ofRat q) ∧
  (∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr →
    (nr.ar = .inline1 → nr.op = NodeOp.toReal.toUInt16 →
      rval i = RealField.ofInt (ival nr.a0.toNat)) ∧
    (nr.ar = .inline1 → nr.op = NodeOp.realNegOp.toUInt16 →
      rval i = - rval nr.a0.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.realAdd.toUInt16 →
      rval i = rval nr.a0.toNat + rval nr.a1.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.realSub.toUInt16 →
      rval i = rval nr.a0.toNat - rval nr.a1.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.realMul.toUInt16 →
      rval i = rval nr.a0.toNat * rval nr.a1.toNat) ∧
    (nr.ar = .pooled → nr.op = NodeOp.realAdd.toUInt16 → 2 ≤ nr.a1.toNat →
      rval i = ((List.range nr.a1.toNat).foldl (fun acc k =>
        match (d.poolForNode i)[nr.a0.toNat + k]? with
        | some ck => acc + rval ck.toNat
        | none => acc) (0 : R))) ∧
    (nr.ar = .pooled → nr.op = NodeOp.realMul.toUInt16 → nr.a1 = 2 →
      ∀ c0 c1, (d.poolForNode i)[nr.a0.toNat]? = some c0 →
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 →
        rval i = rval c0.toNat * rval c1.toNat))

/-- Evaluator-agnostic `BitVec w` ring homomorphism over `d : DagView`. -/
@[expose] def IsBvHom (d : DagView) (w : Nat) (val : Nat → BitVec w) : Prop :=
  (∀ i < d.nNodes, ∀ nr limbs,
    d.nodeRec? i = some nr → d.nodeSortExt i = .bv w →
    nr.ar = .literal → nr.op = NodeOp.bvLit.toUInt16 →
    extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs →
    val i = BitVec.ofNat w (limbsToNat limbs)) ∧
  (∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → d.nodeSortExt i = .bv w →
    (nr.ar = .inline1 → nr.op = NodeOp.bvneg.toUInt16 → val i = - val nr.a0.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.bvadd.toUInt16 →
      val i = val nr.a0.toNat + val nr.a1.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.bvsub.toUInt16 →
      val i = val nr.a0.toNat - val nr.a1.toNat) ∧
    (nr.ar = .inline2 → nr.op = NodeOp.bvmul.toUInt16 →
      val i = val nr.a0.toNat * val nr.a1.toNat) ∧
    (nr.ar = .pooled → nr.a1 = 2 →
      ∀ c0 c1, (d.poolForNode i)[nr.a0.toNat]? = some c0 →
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 →
        (nr.op = NodeOp.bvadd.toUInt16 → val i = val c0.toNat + val c1.toNat) ∧
        (nr.op = NodeOp.bvmul.toUInt16 → val i = val c0.toNat * val c1.toNat)))

/-- Evaluator-agnostic binary associative-operator homomorphism over `d : DagView` (`AC01`). -/
@[expose] def IsAcBinHom (d : DagView) {α : Type} (wantOp : UInt16)
    (op : α → α → α) (val : Nat → α) : Prop :=
  ∀ i < d.nNodes, ∀ c0 c1,
    subBinChildren? d i wantOp = some (c0, c1) →
    val i = op (val c0.toNat) (val c1.toNat)

/-! ## 2. Sub-Checker Syntactic & Witness Predicates (`0x0081..0x0088`) -/

/-- `cpc_eq_matches`: `tid` is an `inline2` `wantOp` node with operands `{t1, t2}`. -/
@[expose] def subEqMatchesB (d : DagView) (tid : Nat) (t1 t2 : UInt32) (wantOp : UInt16) : Bool :=
  match d.nodeRec? tid with
  | some nr =>
    nr.ar == .inline2 && nr.op == wantOp &&
    ((nr.a0 == t1 && nr.a1 == t2) || (nr.a0 == t2 && nr.a1 == t1))
  | none => false

/-- `cpc_lit_justifies_eq`: `tid` syntactically represents `t1 = t2` (`isDiseq = false`) or
`t1 ≠ t2` (`isDiseq = true`: `distinct(t1, t2)` or `not(eq(t1, t2))`). -/
@[expose] def subLitJustifiesEqB (d : DagView) (tid : Nat) (t1 t2 : UInt32)
    (isDiseq : Bool) : Bool :=
  if !isDiseq then
    subEqMatchesB d tid t1 t2 NodeOp.eq.toUInt16
  else if subEqMatchesB d tid t1 t2 NodeOp.distinct.toUInt16 then
    true
  else
    match subUnwrapNot? d tid with
    | some inner => inner != noneId && subEqMatchesB d inner.toNat t1 t2 NodeOp.eq.toUInt16
    | none => false

/-- `StepOp.subCc` (`0x0082`, `flags = 0`) step validity predicate (`cpc_check_sub_cc == 1`). -/
@[expose] def RawSubCcStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    ∃ (args : SubCcArgs) (ps : List (BitVec 32)) (mapTids : List UInt32),
      step.subCcArgs? = some args ∧
      1 ≤ args.nCcNodes ∧
      mapTids.length = args.nCcNodes ∧
      CC.CcCheckValid ps ∧
      ps.length = 6 + 4 * args.nCcNodes + 2 * (ps.getD 2 0#32).toNat +
        2 * (ps.getD 3 0#32).toNat ∧
      (ps.getD 1 0#32).toNat = args.nCcNodes ∧
      (∀ u, u < args.nCcNodes →
        let tid := mapTids.getD u 0
        tid.toNat < d.nNodes ∧
        let tag := (ps.getD (6 + 4 * u) 0#32).toNat
        let csym := (ps.getD (6 + 4 * u + 1) 0#32).toNat
        let ca0 := (ps.getD (6 + 4 * u + 2) 0#32).toNat
        let ca1 := (ps.getD (6 + 4 * u + 3) 0#32).toNat
        (tag = 0 ∧ csym = tid.toNat) ∨
        (tag = 1 ∧ ca0 < u ∧ csym < d.nSyms ∧
          ∃ yr nr, d.symRec? csym = some yr ∧ yr.arity = 1 ∧
            d.nodeRec? tid.toNat = some nr ∧
            nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 ∧ nr.a1 = 2 ∧
            (d.poolForNode tid.toNat)[nr.a0.toNat]? = some (UInt32.ofNat csym) ∧
            (d.poolForNode tid.toNat)[nr.a0.toNat + 1]? = some (mapTids.getD ca0 0)) ∨
        (tag = 2 ∧ ca0 < u ∧ ca1 < u ∧ csym < d.nSyms ∧
          ∃ yr nr, d.symRec? csym = some yr ∧ yr.arity = 2 ∧
            d.nodeRec? tid.toNat = some nr ∧
            nr.ar = .symApp ∧ nr.op = NodeOp.symApp.toUInt16 ∧ nr.a1 = 3 ∧
            (d.poolForNode tid.toNat)[nr.a0.toNat]? = some (UInt32.ofNat csym) ∧
            (d.poolForNode tid.toNat)[nr.a0.toNat + 1]? = some (mapTids.getD ca0 0) ∧
            (d.poolForNode tid.toNat)[nr.a0.toNat + 2]? = some (mapTids.getD ca1 0))) ∧
      (∀ k < (ps.getD 2 0#32).toNat,
        let lhs := (ps.getD (6 + 4 * args.nCcNodes + 2 * k) 0#32).toNat
        let rhs := (ps.getD (6 + 4 * args.nCcNodes + 2 * k + 1) 0#32).toNat
        lhs < args.nCcNodes ∧ rhs < args.nCcNodes ∧
        let t1 := mapTids.getD lhs 0
        let t2 := mapTids.getD rhs 0
        DagClauseJustifies d premTerms step.header.concl
          (fun ft => subLitJustifiesEqB d ft t1 t2 false = true)
          (fun ct => subLitJustifiesEqB d ct t1 t2 true = true)) ∧
      ((0 < (ps.getD 3 0#32).toNat ∧
        ∀ k < (ps.getD 3 0#32).toNat,
          let ew := 6 + 4 * args.nCcNodes + 2 * (ps.getD 2 0#32).toNat + 2 * k
          let lhs := (ps.getD ew 0#32).toNat
          let rhs := (ps.getD (ew + 1) 0#32).toNat
          lhs < args.nCcNodes ∧ rhs < args.nCcNodes ∧
          let t1 := mapTids.getD lhs 0
          let t2 := mapTids.getD rhs 0
          DagClauseJustifies d premTerms step.header.concl
            (fun ft => subLitJustifiesEqB d ft t1 t2 true = true)
            (fun ct => subLitJustifiesEqB d ct t1 t2 false = true)) ∨
       ((ps.getD 3 0#32).toNat = 0 ∧
        let glhs := (ps.getD 4 0#32).toNat
        let grhs := (ps.getD 5 0#32).toNat
        glhs < args.nCcNodes ∧ grhs < args.nCcNodes ∧
        let t1 := mapTids.getD glhs 0
        let t2 := mapTids.getD grhs 0
        DagClauseJustifies d premTerms step.header.concl
          (fun ft => subLitJustifiesEqB d ft t1 t2 true = true)
          (fun ct => subLitJustifiesEqB d ct t1 t2 false = true)))

/-- Decode one `LFK1` hypothesis `[kind | (nt << 8), (var, coeff) * nt]` from `hypBs`. -/
@[expose] def decodeOneLfkHyp? (hypBs : List UInt8) : Option Linarith.LinHyp :=
  if hypBs.length < 8 then none
  else
    let hhdr := (auxRd64 hypBs 0).toNat
    match Linarith.decodeKind (hhdr % 256) with
    | none => none
    | some k =>
      let nt := hhdr / 256
      if 8 * (1 + 2 * nt) ≤ hypBs.length then
        let ts := (List.range nt).map fun j =>
          { var := (auxRd64 hypBs (8 * (1 + 2 * j))).toNat
            coeff := (auxRd64 hypBs (8 * (2 + 2 * j))).toInt }
        some ⟨k, ts⟩
      else none

/-- Linear accumulator dot-product `acc[0] + ∑_{1 ≤ v < acc.length} acc[v] * varVal v` in `Int`. -/
@[expose] def linAccEvalInt (varVal : Nat → Int) (acc : List Int) : Int :=
  acc.getD 0 0 + ((List.range (acc.length - 1)).map fun k =>
    acc.getD (k + 1) 0 * varVal (k + 1)).sum

/-- Linear accumulator dot-product in any `[RealField R]`. -/
@[expose] def linAccEvalReal {R : Type} [RealField R] (varVal : Nat → R) (acc : List Int) : R :=
  (List.range (acc.length - 1)).foldl
    (fun s k => s + RealField.ofInt (acc.getD (k + 1) 0) * varVal (k + 1))
    (RealField.ofInt (acc.getD 0 0))

/-- `nr.op` is one of the 5 integer comparison/equality operators matched by `LFK1`/`LIA1`. -/
@[expose] def IsIntCmpOp (op : UInt16) : Prop :=
  op = NodeOp.intLe.toUInt16 ∨ op = NodeOp.intLt.toUInt16 ∨
  op = NodeOp.intGe.toUInt16 ∨ op = NodeOp.intGt.toUInt16 ∨ op = NodeOp.eq.toUInt16

/-- `nr.op` is one of the 5 real comparison/equality operators matched by `LFK1`. -/
@[expose] def IsRealCmpOp (op : UInt16) : Prop :=
  op = NodeOp.realLe.toUInt16 ∨ op = NodeOp.realLt.toUInt16 ∨
  op = NodeOp.realGe.toUInt16 ∨ op = NodeOp.realGt.toUInt16 ∨ op = NodeOp.eq.toUInt16

/-- Atom-level arithmetic correspondence for `cpc_match_lfk_atom` (`neg = false`: positive atom
implies `hyp`; `neg = true`: negated atom implies `hyp`). -/
@[expose] def DagAtomImpliesLinHyp (d : DagView) (arithSort : Nat) (vmapTids : List UInt32)
    (neg : Bool) (atomTid : Nat) (h : Linarith.LinHyp) : Prop :=
  (∀ t ∈ h.terms, t.var < 1 + vmapTids.length) ∧
  if arithSort = 0 then
    ∀ (ival : Nat → Int) (ctx : Lean.Grind.Linarith.Context Int),
      IsIntHom d ival →
      ctx.get 0 = 1 →
      (∀ v < vmapTids.length, ctx.get (v + 1) = ival (vmapTids.getD v 0).toNat) →
      ∃ (curTid : Nat) (effNeg : Bool) (nr : NodeRec),
        ((curTid = atomTid ∧ effNeg = neg) ∨
          (∃ inner, subUnwrapNot? d atomTid = some inner ∧ inner ≠ noneId ∧
            curTid = inner.toNat ∧ effNeg = !neg)) ∧
        curTid < d.nNodes ∧
        d.nodeRec? curTid = some nr ∧ nr.ar = .inline2 ∧
        d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int ∧
        IsIntCmpOp nr.op ∧
        let a := ival nr.a0.toNat
        let b := ival nr.a1.toNat
        let atomHolds : Prop :=
          if nr.op = NodeOp.intLe.toUInt16 then a ≤ b
          else if nr.op = NodeOp.intLt.toUInt16 then a < b
          else if nr.op = NodeOp.intGe.toUInt16 then b ≤ a
          else if nr.op = NodeOp.intGt.toUInt16 then b < a
          else nr.op = NodeOp.eq.toUInt16 ∧ a = b
        (if effNeg then ¬ atomHolds else atomHolds) →
          h.holds ctx
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R)
      (ctx : Lean.Grind.Linarith.Context R),
      IsRealHom d ival rval →
      let nodeVal (tid : Nat) : R :=
        if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
      ctx.get 0 = 1 →
      (∀ v < vmapTids.length, ctx.get (v + 1) = nodeVal (vmapTids.getD v 0).toNat) →
      ∃ (curTid : Nat) (effNeg : Bool) (nr : NodeRec),
        ((curTid = atomTid ∧ effNeg = neg) ∨
          (∃ inner, subUnwrapNot? d atomTid = some inner ∧ inner ≠ noneId ∧
            curTid = inner.toNat ∧ effNeg = !neg)) ∧
        curTid < d.nNodes ∧
        d.nodeRec? curTid = some nr ∧ nr.ar = .inline2 ∧
        ((d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int ∧
            IsIntCmpOp nr.op ∧
            let a := ival nr.a0.toNat
            let b := ival nr.a1.toNat
            let atomHolds : Prop :=
              if nr.op = NodeOp.intLe.toUInt16 then a ≤ b
              else if nr.op = NodeOp.intLt.toUInt16 then a < b
              else if nr.op = NodeOp.intGe.toUInt16 then b ≤ a
              else if nr.op = NodeOp.intGt.toUInt16 then b < a
              else nr.op = NodeOp.eq.toUInt16 ∧ a = b
            (if effNeg then ¬ atomHolds else atomHolds) → h.holds ctx) ∨
         (d.nodeSortExt nr.a0.toNat = .real ∧ d.nodeSortExt nr.a1.toNat = .real ∧
            IsRealCmpOp nr.op ∧
            let a := rval nr.a0.toNat
            let b := rval nr.a1.toNat
            let atomHolds : Prop :=
              if nr.op = NodeOp.realLe.toUInt16 then a ≤ b
              else if nr.op = NodeOp.realLt.toUInt16 then a < b
              else if nr.op = NodeOp.realGe.toUInt16 then b ≤ a
              else if nr.op = NodeOp.realGt.toUInt16 then b < a
              else nr.op = NodeOp.eq.toUInt16 ∧ a = b
            (if effNeg then ¬ atomHolds else atomHolds) → h.holds ctx))

/-- Step-level justification of a single `LinHyp` `h` (`cpc_justify_lfk_hyp == 1`): either `h` is
the built-in homogenizer truth `-c_0 < 0` (`var 0 = 1, coeff < 0`) or justified by `(prems, concl)`.
-/
@[expose] def DagLinHypJustified (d : DagView) (premTerms : List TermId) (concl : TermId)
    (arithSort : Nat) (vmapTids : List UInt32) (h : Linarith.LinHyp) : Prop :=
  (∃ tc0 : Int, tc0 < 0 ∧ h = ⟨.lt, [⟨0, tc0⟩]⟩) ∨
  DagClauseJustifies d premTerms concl
    (fun ft => DagAtomImpliesLinHyp d arithSort vmapTids false ft h)
    (fun ct => DagAtomImpliesLinHyp d arithSort vmapTids true ct h)

/-- Exact Farkas refutation witness matching `GrindCheckers.Linarith.farkas_unsat_sound`. -/
@[expose] def RawLfkUnsatWitness (pws : List (BitVec 64)) : Prop :=
  ∃ (nVars : Nat) (hs : List Linarith.LinHyp) (ws : List Int) (endOff : Nat),
    2 ≤ pws.length ∧
    Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
    hs.length = ws.length ∧
    (∀ h ∈ hs, ∀ t ∈ h.terms, t.var < nVars) ∧
    (∀ i (hi : i < hs.length), (hs[i]'hi).kind ≠ .eq → 0 ≤ ws.getD i 0) ∧
    (∃ i, ∃ (hi : i < hs.length), (hs[i]'hi).kind = .lt ∧ 0 < ws.getD i 0) ∧
    (∀ v < nVars, Linarith.weightedCoeff hs ws v = 0)

/-- Exact Bellman-Ford negative-cycle witness matching `Linarith.bellman_ford_unsat_sound`. -/
@[expose] def RawOrderUnsatWitness (ws : List (BitVec 64)) : Prop :=
  ∃ (nVars nEdges : Nat) (dist : List Int),
    let edges := Linarith.decodeEdges ws 2 nEdges
    2 + 2 * nEdges ≤ ws.length ∧
    (ws.getD 1 0#64).toNat = nEdges ∧
    (∀ e ∈ edges, e.u < nVars ∧ e.v < nVars) ∧
    (∀ u < nVars, ∀ t len w, len < nVars → Nonempty (Linarith.Walk edges u t len w) →
      dist.getD u 0 ≤ w) ∧
    (∃ e ∈ edges, ∃ t len dv du,
      Nonempty (Linarith.Walk edges e.v t len dv) ∧ du ≤ dist.getD e.u 0 ∧ dv + e.k < du)

/-- `StepOp.subLfk` (`0x0084`, `flags = 0` `LFK1` and `flags = 1` `ORD1`) step validity predicate.
-/
@[expose] def RawSubLfkStepOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    ∃ (args : SubLfkArgs) (arithSort : Nat) (vmapTids : List UInt32),
      step.subLfkArgs? = some args ∧
      arithSort ≤ 1 ∧
      (arithSort = 1 → modeAllowReal modeFlags = true) ∧
      (∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧
        (if arithSort = 0 then d.nodeSortExt vt.toNat = .int
         else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real)) ∧
      ((args.isOrd1 = false ∧
        ∃ (pws : List (BitVec 64)) (hs : List Linarith.LinHyp) (endOff : Nat),
          RawLfkUnsatWitness pws ∧
          (pws.getD 0 0#64 >>> 32).toNat = 1 + vmapTids.length ∧
          Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff) ∧
          ∀ h ∈ hs, DagLinHypJustified d premTerms step.header.concl arithSort vmapTids h) ∨
       (args.isOrd1 = true ∧
        modeAllowSubExt modeFlags = true ∧
        ∃ (ws : List (BitVec 64)) (nEdges : Nat),
          RawOrderUnsatWitness ws ∧
          (ws.getD 0 0#64 >>> 32).toNat = vmapTids.length ∧
          (ws.getD 1 0#64).toNat = nEdges ∧
          ∀ e ∈ Linarith.decodeEdges ws 2 nEdges,
            e.u < vmapTids.length ∧ e.v < vmapTids.length ∧
            DagLinHypJustified d premTerms step.header.concl arithSort vmapTids
              ⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩))

/-- One B&B split-path bound `(varTid, kval, isGe)` (`false`: `var ≤ kval`; `true`: `var ≥ kval`).
-/
@[expose] def bbPathBoundMatchesHyp (vmapTids : List UInt32)
    (path : List (Nat × Int × Bool)) (h : Linarith.LinHyp) : Prop :=
  ∃ (vIdx : Nat) (varC cstC : Int),
    1 ≤ vIdx ∧ vIdx ≤ vmapTids.length ∧
    (h = ⟨.le, [⟨vIdx, varC⟩, ⟨0, cstC⟩]⟩ ∨ h = ⟨.le, [⟨0, cstC⟩, ⟨vIdx, varC⟩]⟩) ∧
    let varTid := (vmapTids.getD (vIdx - 1) 0).toNat
    ((varC = 1 ∧ (varTid, -cstC, false) ∈ path) ∨
     (varC = -1 ∧ (varTid, cstC, true) ∈ path))

/-- Inductive B&B split-tree validity (`cpc_check_sub_lia_bb == 1`). -/
inductive RawBbSubtreeOk (d : DagView) (premTerms : List TermId) (concl : TermId) :
    List (Nat × Int × Bool) → Prop where
  | leaf (path : List (Nat × Int × Bool)) (vmapTids : List UInt32)
      (pws : List (BitVec 64)) (hs : List Linarith.LinHyp) (endOff : Nat)
      (hVmap : ∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int)
      (hWit : RawLfkUnsatWitness pws)
      (hNv : (pws.getD 0 0#64 >>> 32).toNat = 1 + vmapTids.length)
      (hDec : Linarith.decodeHyps pws ((pws.getD 1 0#64).toNat % 2 ^ 32) 2 = some (hs, endOff))
      (hHyps : ∀ h ∈ hs,
        DagLinHypJustified d premTerms concl 0 vmapTids h ∨
        bbPathBoundMatchesHyp vmapTids path h) :
      RawBbSubtreeOk d premTerms concl path
  | split (path : List (Nat × Int × Bool)) (varTid : Nat) (kval : Int)
      (hVarLt : varTid < d.nNodes)
      (hSort : d.nodeSortExt varTid = .int)
      (hLeft : RawBbSubtreeOk d premTerms concl (path ++ [(varTid, kval, false)]))
      (hRight : RawBbSubtreeOk d premTerms concl (path ++ [(varTid, kval + 1, true)])) :
      RawBbSubtreeOk d premTerms concl path

/-- `StepOp.subLia` (`0x0087`, `flags = 0` B&B) step validity predicate. -/
@[expose] def RawSubLiaBbStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    step.header.opc = StepOp.subLia.toUInt16 ∧
    step.header.flags = 0 ∧
    RawBbSubtreeOk ⟨p, c⟩ premTerms step.header.concl []

/-- Atom-level `BVP1` hypothesis match (`evalBv t1 - evalBv t2 = evalPoly env poly`). -/
@[expose] def DagAtomImpliesBvpHyp (d : DagView) (w : Nat) (vmapTids : List UInt32)
    (isNegInConcl : Bool) (tid : Nat) (poly : List BvTerm) : Prop :=
  ∃ (eqTid : Nat) (wantOp : UInt16) (nr : NodeRec),
    ((isNegInConcl = false ∧ eqTid = tid ∧ wantOp = NodeOp.eq.toUInt16) ∨
     (isNegInConcl = true ∧
       ((∃ inner, subUnwrapNot? d tid = some inner ∧ inner ≠ noneId ∧
           eqTid = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
        (subUnwrapNot? d tid = none ∧ eqTid = tid ∧ wantOp = NodeOp.distinct.toUInt16)))) ∧
    eqTid < d.nNodes ∧
    d.nodeRec? eqTid = some nr ∧ nr.ar = .inline2 ∧ nr.op = wantOp ∧
    d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧
    ((∀ val : Nat → BitVec w, IsBvHom d w val →
        val nr.a0.toNat - val nr.a1.toNat =
          evalPoly (fun v => val (vmapTids.getD v 0).toNat) poly) ∨
     (∀ val : Nat → BitVec w, IsBvHom d w val →
        val nr.a1.toNat - val nr.a0.toNat =
          evalPoly (fun v => val (vmapTids.getD v 0).toNat) poly))

/-- Atom-level `BVP1` Mode-0 goal match (`evalSop env lhsProds ≠ evalSop env rhsProds`). -/
@[expose] def DagAtomMatchesBvpGoal (d : DagView) (w : Nat) (vmapTids : List UInt32)
    (isPremNeg : Bool) (tid : Nat) (bp : BvPolyProb) : Prop :=
  ∃ (eqTid : Nat) (wantOp : UInt16) (nr : NodeRec),
    ((isPremNeg = false ∧ eqTid = tid ∧ wantOp = NodeOp.eq.toUInt16) ∨
     (isPremNeg = true ∧
       ((∃ inner, subUnwrapNot? d tid = some inner ∧ inner ≠ noneId ∧
           eqTid = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
        (subUnwrapNot? d tid = none ∧ eqTid = tid ∧ wantOp = NodeOp.distinct.toUInt16)))) ∧
    eqTid < d.nNodes ∧
    d.nodeRec? eqTid = some nr ∧ nr.ar = .inline2 ∧ nr.op = wantOp ∧
    d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧
    ((∀ val : Nat → BitVec w, IsBvHom d w val →
        let env := fun v => val (vmapTids.getD v 0).toNat
        val nr.a0.toNat = evalSop env bp.lhsProds ∧
        val nr.a1.toNat = evalSop env bp.rhsProds) ∨
     (∀ val : Nat → BitVec w, IsBvHom d w val →
        let env := fun v => val (vmapTids.getD v 0).toNat
        val nr.a1.toNat = evalSop env bp.lhsProds ∧
        val nr.a0.toNat = evalSop env bp.rhsProds))

/-- `StepOp.subBvp` (`0x0085`, `flags = 0`, 64-bit `BVP1`) step validity predicate. -/
@[expose] def RawSubBvpStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    ∃ (args : SubBvpArgs) (bp : BvPolyProb) (vmapTids : List UInt32),
      step.subBvpArgs? = some args ∧
      BvPolyValid bp ∧
      vmapTids.length ≤ 16 ∧
      (∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .bv bp.width) ∧
      (∀ poly ∈ bp.hyps,
        DagClauseJustifies d premTerms step.header.concl
          (fun ft => DagAtomImpliesBvpHyp d bp.width vmapTids false ft poly)
          (fun ct => DagAtomImpliesBvpHyp d bp.width vmapTids true ct poly)) ∧
      (bp.mode = 1 ∨
       (bp.mode = 0 ∧
        DagClauseJustifies d premTerms step.header.concl
          (fun ft => DagAtomMatchesBvpGoal d bp.width vmapTids true ft bp)
          (fun ct => DagAtomMatchesBvpGoal d bp.width vmapTids false ct bp)))

/-- Decode a packed `(v << 1) | is_neg` DIMACS literal code. -/
@[expose] def decodeLratClCode (code : BitVec 64) : Literal Nat :=
  ((code >>> 1).toNat, (code &&& 1#64) == 0#64)

/-- Pairwise-distinct non-zero `varId`s mapped to `Bool`-sorted nodes in `d`. -/
@[expose] def RawLitMapValid (d : DagView) (litMap : Array LitMapEntry) : Prop :=
  (∀ e ∈ litMap.toList,
    0 < e.varId.toNat ∧ e.termId.toNat < d.nNodes ∧ d.nodeSortExt e.termId.toNat = .bool) ∧
  (∀ a b, a < b → b < litMap.size →
    ∀ ea eb, litMap[a]? = some ea → litMap[b]? = some eb → ea.varId ≠ eb.varId)

/-- Single literal match between DAG node `tid` and DIMACS literal list `lits` via `litMap`. -/
@[expose] def DagLitInDimacsClause (d : DagView) (litMap : Array LitMapEntry)
    (lits : List (Literal Nat)) (tid : Nat) : Prop :=
  ∃ e ∈ litMap.toList,
    ((e.varId.toNat, true) ∈ lits ∧ e.termId.toNat = tid) ∨
    ((e.varId.toNat, false) ∈ lits ∧
      ∃ inner, subUnwrapNot? d tid = some inner ∧ inner ≠ noneId ∧ e.termId = inner)

/-- Inductive formula-to-DIMACS-clause entailment (`cpc_lrat_formula_entails_cl == 1`). -/
inductive DagFormulaEntailsClause (d : DagView) (litMap : Array LitMapEntry)
    (lits : List (Literal Nat)) : Nat → Prop where
  | lit {tid : Nat} (hLt : tid < d.nNodes)
      (hIn : DagLitInDimacsClause d litMap lits tid) :
      DagFormulaEntailsClause d litMap lits tid
  | orPooled {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .pooled)
      (hAll : ∀ k < nr.a1.toNat,
        ∃ dk, (d.poolForNode tid)[nr.a0.toNat + k]? = some dk ∧
          dk.toNat < d.nNodes ∧
          DagLitInDimacsClause d litMap lits dk.toNat) :
      DagFormulaEntailsClause d litMap lits tid
  | orInline2 {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.or.toUInt16) (hAr : nr.ar = .inline2)
      (hA0Lt : nr.a0.toNat < d.nNodes)
      (hA0 : DagLitInDimacsClause d litMap lits nr.a0.toNat)
      (hA1 : DagFormulaEntailsClause d litMap lits nr.a1.toNat) :
      DagFormulaEntailsClause d litMap lits tid
  | andInline2Left {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.and.toUInt16) (hAr : nr.ar = .inline2)
      (hA0Lt : nr.a0.toNat < d.nNodes)
      (hA0 : DagLitInDimacsClause d litMap lits nr.a0.toNat) :
      DagFormulaEntailsClause d litMap lits tid
  | andInline2Right {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.and.toUInt16) (hAr : nr.ar = .inline2)
      (hA1Lt : nr.a1.toNat < d.nNodes)
      (hA1 : DagLitInDimacsClause d litMap lits nr.a1.toNat) :
      DagFormulaEntailsClause d litMap lits tid
  | andPooled {tid : Nat} {nr : NodeRec} {k : Nat} {ck : UInt32}
      (hLt : tid < d.nNodes) (hRec : d.nodeRec? tid = some nr)
      (hOp : nr.op = NodeOp.and.toUInt16) (hAr : nr.ar = .pooled)
      (hk : k < nr.a1.toNat)
      (hPool : (d.poolForNode tid)[nr.a0.toNat + k]? = some ck)
      (hCkLt : ck.toNat < d.nNodes)
      (hCk : DagLitInDimacsClause d litMap lits ck.toNat) :
      DagFormulaEntailsClause d litMap lits tid

/-- `StepOp.subLrat` (`0x0083`, `flags = 0`) step validity predicate (`cpc_check_sub_lrat == 1`). -/
@[expose] def RawSubLratStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    ∃ (args : SubLratArgs) (litMap : Array LitMapEntry) (cnf : CNF Nat),
      step.subLratArgs? = some args ∧
      decodeLitMap? c.aux args.litMapOff args.nLits = some litMap ∧
      RawLitMapValid d litMap ∧
      parseDimacs (sliceBytes c.aux args.dimacsOff args.dimacsLen) = some cnf ∧
      cnf.Unsat ∧
      ∀ cl ∈ cnf.clauses.toList,
        ∃ ftid ∈ premTerms,
          DagFormulaEntailsClause d litMap cl.literals ftid.toNat

/-- Valid `(acOp, acFlags, sort)` combination checked by `cpc_ac_op_sort_ok == 1`. -/
@[expose] def acOpSortOkB (acOp : UInt32) (acFlags : Nat) (σ : SmtSort)
    (modeFlags : BitVec 64) : Bool :=
  let o := acOp.toNat
  if acFlags >= 4 then false
  else if o == NodeOp.and.toUInt16.toNat || o == NodeOp.or.toUInt16.toNat then
    σ == .bool
  else if o == NodeOp.xor.toUInt16.toNat then
    (acFlags &&& 2) == 0 && σ == .bool
  else if o == NodeOp.intAdd.toUInt16.toNat || o == NodeOp.intMul.toUInt16.toNat then
    (acFlags &&& 2) == 0 && σ == .int
  else if o == NodeOp.realAdd.toUInt16.toNat || o == NodeOp.realMul.toUInt16.toNat then
    modeAllowReal modeFlags && (acFlags &&& 2) == 0 && σ == .real
  else if o == NodeOp.bvand.toUInt16.toNat || o == NodeOp.bvor.toUInt16.toNat then
    match σ with | .bv _ => true | _ => false
  else if o == NodeOp.bvxor.toUInt16.toNat ||
          o == NodeOp.bvadd.toUInt16.toNat ||
          o == NodeOp.bvmul.toUInt16.toNat then
    (acFlags &&& 2) == 0 && match σ with | .bv _ => true | _ => false
  else false

/-- RPN-to-DAG correspondence established by `cpc_ac_match_rpn == 1` over `toks : List (BitVec 32)`.
-/
@[expose] def AcRpnMatchesDag (d : DagView) (acOp : UInt16) (vmapTids : List UInt32)
    (toks : List (BitVec 32)) (targetTid : Nat) : Prop :=
  1 ≤ toks.length ∧
  ∀ {α : Type} (ctx : Lean.Grind.AC.Context α) (val : Nat → α),
    IsAcBinHom d acOp ctx.op val →
    (∀ v < vmapTids.length, Lean.Grind.AC.Var.denote ctx v = val (vmapTids.getD v 0).toNat) →
    ∀ extra : Nat,
      AC.rpnLoopK ctx toks.length (AC.stream32 toks + 2 ^ (32 * toks.length) * extra) [] =
        val targetTid

/-- `StepOp.subAc` (`0x0081`, `flags = 0`, Mode 0 `AC01`) step validity predicate. -/
@[expose] def RawSubAcStepOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step _premTerms =>
    let d : DagView := ⟨p, c⟩
    step.header.opc = StepOp.subAc.toUInt16 ∧
    step.header.flags = 0 ∧
    ∃ (cnr : NodeRec) (acOp : UInt32) (ps : List (BitVec 32)) (vmapTids : List UInt32),
      d.nodeRec? step.header.concl.toNat = some cnr ∧
      cnr.ar = .inline2 ∧ cnr.op = NodeOp.eq.toUInt16 ∧
      1 ≤ vmapTids.length ∧
      acOpSortOkB acOp (ps.getD 2 0#32).toNat (d.nodeSortExt cnr.a0.toNat) modeFlags = true ∧
      (∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = d.nodeSortExt cnr.a0.toNat) ∧
      AC.AcMode0Valid ps ∧
      let nToks0 := (ps.getD 4 0#32).toNat
      let nToks1 := (ps.getD (5 + nToks0) 0#32).toNat
      ps.length = 6 + nToks0 + nToks1 ∧
      AcRpnMatchesDag d (UInt16.ofNat acOp.toNat) vmapTids
        ((ps.drop 5).take nToks0) cnr.a0.toNat ∧
      AcRpnMatchesDag d (UInt16.ofNat acOp.toNat) vmapTids
        ((ps.drop (6 + nToks0)).take nToks1) cnr.a1.toNat

/-- Profile-parametric RPN-to-DAG correspondence for `CRP1` (`prof = 0` `Bv64`, `1` `Int`,
`2` `Real`): `insts` denotes either `val t1` (when `t2? = none`) or `val t1 - val t2` (when
`t2? = some t2`). -/
@[expose] noncomputable def CrpRpnMatchesDag (d : DagView) (prof : Nat) (vmapTids : List UInt32)
    (insts : List (BitVec 64)) (t1 : Nat) (t2? : Option Nat) : Prop :=
  1 ≤ insts.length ∧
  if prof = 0 then
    ∀ (val : Nat → BitVec 64) (ctx : Lean.Grind.CommRing.Context (BitVec 64)),
      IsBvHom d 64 val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      ∀ extra : Nat,
        CommRing.denoteExprK ctx insts.length
          (CommRing.wordStream insts + 2 ^ (64 * insts.length) * extra) =
          match t2? with
          | none => val t1
          | some t2 => val t1 - val t2
  else if prof = 1 then
    ∀ (val : Nat → Int) (ctx : Lean.Grind.CommRing.Context Int),
      IsIntHom d val →
      (∀ v < vmapTids.length, ctx.get v = val (vmapTids.getD v 0).toNat) →
      ∀ extra : Nat,
        CommRing.denoteExprK ctx insts.length
          (CommRing.wordStream insts + 2 ^ (64 * insts.length) * extra) =
          match t2? with
          | none => val t1
          | some t2 => val t1 - val t2
  else
    ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R)
      (ctx : Lean.Grind.CommRing.Context R),
      IsRealHom d ival rval →
      (∀ v < vmapTids.length, ctx.get v = rval (vmapTids.getD v 0).toNat) →
      ∀ extra : Nat,
        CommRing.denoteExprK ctx insts.length
          (CommRing.wordStream insts + 2 ^ (64 * insts.length) * extra) =
          match t2? with
          | none => rval t1
          | some t2 => rval t1 - rval t2

/-- Literal-level `CRP1` match for a single zero-hypothesis `insts` (`e = 0`) or a goal pair
`(insts0, insts1)` (`e0 = e1` / `e0 ≠ e1`). -/
@[expose] noncomputable def DagAtomMatchesCrpItem (d : DagView) (prof : Nat)
    (vmapTids : List UInt32) (wantDiseq isPair : Bool) (litTid : Nat)
    (insts0 insts1 : List (BitVec 64)) : Prop :=
  ∃ (eqTid : Nat) (wantOp : UInt16) (nr : NodeRec),
    ((wantDiseq = false ∧ eqTid = litTid ∧ wantOp = NodeOp.eq.toUInt16) ∨
     (wantDiseq = true ∧
       ((∃ inner, subUnwrapNot? d litTid = some inner ∧ inner ≠ noneId ∧
           eqTid = inner.toNat ∧ wantOp = NodeOp.eq.toUInt16) ∨
        (subUnwrapNot? d litTid = none ∧ eqTid = litTid ∧ wantOp = NodeOp.distinct.toUInt16)))) ∧
    eqTid < d.nNodes ∧
    d.nodeRec? eqTid = some nr ∧ nr.ar = .inline2 ∧ nr.op = wantOp ∧
    nr.a0.toNat < d.nNodes ∧ nr.a1.toNat < d.nNodes ∧
    let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
    d.nodeSortExt nr.a0.toNat = wantSort ∧ d.nodeSortExt nr.a1.toNat = wantSort ∧
    if isPair then
      (CrpRpnMatchesDag d prof vmapTids insts0 nr.a0.toNat none ∧
        CrpRpnMatchesDag d prof vmapTids insts1 nr.a1.toNat none) ∨
      (CrpRpnMatchesDag d prof vmapTids insts0 nr.a1.toNat none ∧
        CrpRpnMatchesDag d prof vmapTids insts1 nr.a0.toNat none)
    else
      CrpRpnMatchesDag d prof vmapTids insts0 nr.a0.toNat (some nr.a1.toNat) ∨
      CrpRpnMatchesDag d prof vmapTids insts0 nr.a1.toNat (some nr.a0.toNat) ∨
      (CrpRpnMatchesDag d prof vmapTids [1#64] nr.a1.toNat none ∧
        CrpRpnMatchesDag d prof vmapTids insts0 nr.a0.toNat none) ∨
      (CrpRpnMatchesDag d prof vmapTids [1#64] nr.a0.toNat none ∧
        CrpRpnMatchesDag d prof vmapTids insts0 nr.a1.toNat none)

/-- `StepOp.subCrp` (`0x0086`, `flags = 0` `Bv64` and `flags = 1` `Int`/`Real`) step validity
predicate. -/
@[expose] noncomputable def RawSubCrpStepOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    step.header.opc = StepOp.subCrp.toUInt16 ∧
    ∃ (prof : Nat) (pwords : List (BitVec 64)) (vmapTids : List UInt32),
      2 ≤ pwords.length ∧ pwords.length < 2 ^ 64 ∧
      let crpMode := (pwords.getD 0 0#64 >>> 32).toNat
      let nExprs := (pwords.getD 1 0#64 &&& 0xFFFFFFFF#64).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      ((step.header.flags = 0 ∧ prof = 0 ∧ CommRing.Bv64ProbValid pwords) ∨
       (step.header.flags = 1 ∧ modeAllowSubExt modeFlags = true ∧
        (prof = 1 ∨ (prof = 2 ∧ modeAllowReal modeFlags = true)) ∧
        CommRing.IntProbValid pwords)) ∧
      (∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      crpMode ≤ 2 ∧ 0 < nExprs ∧
      let nHyps := if crpMode = 0 then 0 else if crpMode = 1 then nExprs - 2 else nExprs
      ∃ (hypBlocks : List (List (BitVec 64))) (goal0 goal1 : List (BitVec 64)),
        hypBlocks.length = nHyps ∧
        (if crpMode = 2 then
          pwords.drop 2 = hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b)
        else
          nExprs = nHyps + 2 ∧
          pwords.drop 2 =
            hypBlocks.flatMap (fun b => BitVec.ofNat 64 b.length :: b) ++
              (BitVec.ofNat 64 goal0.length :: goal0) ++
              (BitVec.ofNat 64 goal1.length :: goal1) ∧
          DagClauseJustifies d premTerms step.header.concl
            (fun ft => DagAtomMatchesCrpItem d prof vmapTids true true ft goal0 goal1)
            (fun ct => DagAtomMatchesCrpItem d prof vmapTids false true ct goal0 goal1)) ∧
        ∀ hb ∈ hypBlocks,
          DagClauseJustifies d premTerms step.header.concl
            (fun ft => DagAtomMatchesCrpItem d prof vmapTids false false ft hb [])
            (fun ct => DagAtomMatchesCrpItem d prof vmapTids true false ct hb [])

/-- Atom-level `LIA1` (`Cutsat`) hypothesis match (`cpc_match_lia_cutsat_atom == 1`). -/
@[expose] def DagAtomImpliesCutsatHyp (d : DagView) (vmapTids : List UInt32)
    (neg : Bool) (atomTid : Nat) (h : Cutsat.LiaHyp) : Prop :=
  (∀ p ∈ h.terms, p.1 < vmapTids.length) ∧
  ∀ (ival : Nat → Int) (ctx : Int.Internal.Linear.Context),
    IsIntHom d ival →
    (∀ v < vmapTids.length, ctx.get v = ival (vmapTids.getD v 0).toNat) →
    ∃ (curTid : Nat) (effNeg : Bool) (nr : NodeRec),
      ((curTid = atomTid ∧ effNeg = neg) ∨
        (∃ inner, subUnwrapNot? d atomTid = some inner ∧ inner ≠ noneId ∧
          curTid = inner.toNat ∧ effNeg = !neg)) ∧
      curTid < d.nNodes ∧
      d.nodeRec? curTid = some nr ∧ nr.ar = .inline2 ∧
      d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int ∧
      IsIntCmpOp nr.op ∧
      let a := ival nr.a0.toNat
      let b := ival nr.a1.toNat
      let atomHolds : Prop :=
        if nr.op = NodeOp.intLe.toUInt16 then a ≤ b
        else if nr.op = NodeOp.intLt.toUInt16 then a < b
        else if nr.op = NodeOp.intGe.toUInt16 then b ≤ a
        else if nr.op = NodeOp.intGt.toUInt16 then b < a
        else nr.op = NodeOp.eq.toUInt16 ∧ a = b
      (if effNeg then ¬ atomHolds else atomHolds) →
        h.holds ctx

/-- `StepOp.subLia` (`0x0087`, `flags = 1` `LIA1` `Cutsat`) step validity predicate. -/
@[expose] def RawSubLiaCutsatStepOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    step.header.opc = StepOp.subLia.toUInt16 ∧
    step.header.flags = 1 ∧
    modeAllowSubExt modeFlags = true ∧
    ∃ (ws : List (BitVec 64)) (nVars : Nat) (hyps : List Cutsat.LiaHyp) (vmapTids : List UInt32),
      1 ≤ nVars ∧ vmapTids.length = nVars ∧
      (∀ vt ∈ vmapTids, vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .int) ∧
      Cutsat.parseProbW ws = some (nVars, hyps) ∧
      (∀ ctx : Int.Internal.Linear.Context, ¬ (∀ h ∈ hyps, h.holds ctx)) ∧
      (∀ h ∈ hyps,
        DagClauseJustifies d premTerms step.header.concl
          (fun ft => DagAtomImpliesCutsatHyp d vmapTids false ft h)
          (fun ct => DagAtomImpliesCutsatHyp d vmapTids true ct h))

/-- Fail-closed `StepOp.subArt` (`0x0088`) contract (closes `S4-03`; never sniffs `"BVP1"`). -/
@[expose] def RawSubArtStepOk : RawStepRulePred :=
  fun _ _ _ _ => False

/-- Unified `0x0081..0x0088` sub-checker router predicate (`cpc_check_sub_dispatch == 1`). -/
@[expose] noncomputable def RawSubDispatchStepOk (modeFlags : BitVec 64) : RawStepRulePred :=
  fun p c step premTerms =>
    RawSubAcStepOk modeFlags p c step premTerms ∨
    RawSubCcStepOk p c step premTerms ∨
    RawSubLratStepOk p c step premTerms ∨
    RawSubLfkStepOk modeFlags p c step premTerms ∨
    RawSubBvpStepOk p c step premTerms ∨
    RawSubCrpStepOk modeFlags p c step premTerms ∨
    RawSubLiaBbStepOk p c step premTerms ∨
    RawSubLiaCutsatStepOk modeFlags p c step premTerms ∨
    RawSubArtStepOk p c step premTerms

/-! ## 3. FrameCalc `Spec` Contracts for `SubCcLfk` (21 Functions) -/

@[expose] def cpcAuxRd32Spec : Spec [i64, i64] [i64] :=
  fun (subBase, byteOff, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseByte : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 baseByte ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseByte + byteOff.toNat + 4 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (auxRd32 bs (baseByte + byteOff.toNat), ()) m

@[expose] def cpcAuxRd64Spec : Spec [i64, i64] [i64] :=
  fun (subBase, byteOff, ()) m Q _ =>
    ∃ (base : BitVec 64) (bs : List UInt8) (baseByte : Nat) (R : Mem 64 → Prop),
      subBase = base + BitVec.ofNat 64 baseByte ∧
      base.toNat + bs.length < 2 ^ 64 ∧
      baseByte + byteOff.toNat + 8 ≤ bs.length ∧
      (bytes base bs ⋆ R) m ∧
      Q (auxRd64 bs (baseByte + byteOff.toNat), ()) m

@[expose] def cpcCertAuxOffSpec : Spec [i64] [i64] :=
  fun (certPtr, ()) m Q _ =>
    ∃ (cert : List UInt8) (R : Mem 64 → Prop),
      RawCertFramed cert ∧
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      (bytes certPtr cert ⋆ R) m ∧
      Q (BitVec.ofNat 64 (certHdrAt cert).toWire.layout.auxOff, ()) m

@[expose] def cpcNodeLitBaseSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      Q (if nid.toNat < ph.nNodes.toNat then
           in0Ptr + BitVec.ofNat 64 ph.layout.litOff
         else
           certPtr + BitVec.ofNat 64 ch.layout.litXOff, ()) m

@[expose] def cpcNodeLitBoundSpec : Spec [i64, i64, i32] [i32] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      Q (if nid.toNat < ph.nNodes.toNat then ph.nLit.toBitVec else ch.nLitX.toBitVec, ()) m

@[expose] def cpcSymAddrSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, symId, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      symId.toNat < rawSymBound true in0 cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      let ph := (probHdrAt in0).toWire
      let ch := (certHdrAt cert).toWire
      Q (if symId.toNat < ph.nSyms.toNat then
           in0Ptr + BitVec.ofNat 64 (64 + 16 * (ph.nSorts.toNat + symId.toNat))
         else
           certPtr + BitVec.ofNat 64
             (64 + 16 * (ch.nSortsX.toNat + (symId.toNat - ph.nSyms.toNat))), ()) m

@[expose] def cpcEqMatchesSpec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, t1, t2, wantOp, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      wantOp.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if subEqMatchesB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (UInt16.ofNat wantOp.toNat) then 1#64 else 0#64, ()) m

@[expose] def cpcLitJustifiesEqSpec : Spec [i64, i64, i32, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, t1, t2, isDiseq, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if subLitJustifiesEqB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec t1) (UInt32.ofBitVec t2)
              (isDiseq != 0#32) then 1#64 else 0#64, ()) m

@[expose] def cpcJustifyEqSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (workPtr, stepPtr, t1, t2, isDiseq, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          let b := isDiseq != 0#32
          DagClauseJustifies ⟨p, c⟩ premTerms s.header.concl
            (fun ft =>
              subLitJustifiesEqB ⟨p, c⟩ ft (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) b = true)
            (fun ct =>
              subLitJustifiesEqB ⟨p, c⟩ ct (UInt32.ofBitVec t1) (UInt32.ofBitVec t2) (!b) =
                true)) →
        Q (r, ()) m

@[expose] def cpcCheckSubCcSpec : Spec [i64, i64] [i64] :=
  fun (workPtr, stepPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubCcStepOk p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcLinMulI64Spec : Spec [i64, i64] [i64] :=
  fun (a, b, ()) m Q _ =>
    ∀ r : BitVec 64,
      ((r &&& 1#64) = 1#64 →
        let pv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
        (-0x10000000000000 < pv) ∧ pv < 0x10000000000000 ∧
        (r >>> 1).toNat < 0x20000000000000 ∧
        pv = a.toInt * b.toInt) →
      Q (r, ()) m

@[expose] def cpcLinReadConstSpec : Spec [i64, i64, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, tid, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      arithSort.toNat ≤ 1 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        ((r &&& 1#64) = 1#64 →
          let cv : Int := ((r >>> 1).toNat : Int) - 0x10000000000000
          (-0x10000000000000 < cv) ∧ cv < 0x10000000000000 ∧
          (r >>> 1).toNat < 0x20000000000000 ∧
          (if arithSort = 0#64 then
            d.nodeSortExt tid.toNat = .int ∧ ∀ ival, IsIntHom d ival → ival tid.toNat = cv
          else
            (d.nodeSortExt tid.toNat = .int ∧ ∀ ival, IsIntHom d ival → ival tid.toNat = cv) ∨
            (d.nodeSortExt tid.toNat = .real ∧
              ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
                IsRealHom d ival rval → rval tid.toNat = RealField.ofInt cv))) →
        Q (r, ()) m

@[expose] def cpcLinAccumExprSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, scale, vmapPtr, nvAndSort, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff : Nat) (accWs : List (BitVec 64)) (remBytes : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := (nvAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      rootTid.toNat < d.nNodes ∧
      (if arithSort = 0 then d.nodeSortExt rootTid.toNat = .int
       else d.nodeSortExt rootTid.toNat = .int ∨ d.nodeSortExt rootTid.toNat = .real) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      accWs.length = nVars ∧
      (∀ w ∈ accWs, -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
      scratchPtr.toNat ≥ workPtr.toNat ∧
      scratchPtr.toNat + 8 * nVars + remBytes = workPtr.toNat + workLen.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        array (t := i64) scratchPtr accWs ⋆
        region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) remBytes ⋆ F) m ∧
      ∀ (r : BitVec 64) (accWs' : List (BitVec 64)) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        accWs'.length = nVars →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          array (t := i64) scratchPtr accWs' ⋆
          region (scratchPtr + BitVec.ofNat 64 (8 * nVars)) remBytes ⋆ F) m' →
        (r = 1#64 →
          (∀ w ∈ accWs', -0x10000000000000 < w.toInt ∧ w.toInt < 0x10000000000000) ∧
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          (if arithSort = 0 then
            ∀ ival, IsIntHom d ival →
              linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                (accWs'.map BitVec.toInt) =
                linAccEvalInt (fun v => ival (vmapTids.getD (v - 1) 0).toNat)
                  (accWs.map BitVec.toInt) + scale.toInt * ival rootTid.toNat
          else
            ∀ (R : Type) [RealField R] (ival : Nat → Int) (rval : Nat → R),
              IsRealHom d ival rval →
              let nval (tid : Nat) : R :=
                if d.nodeSortExt tid == .int then RealField.ofInt (ival tid) else rval tid
              linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                (accWs'.map BitVec.toInt) =
                linAccEvalReal (fun v => nval (vmapTids.getD (v - 1) 0).toNat)
                  (accWs.map BitVec.toInt) +
                  RealField.ofInt scale.toInt * nval rootTid.toNat)) →
        Q (r, ()) m'

@[expose] def cpcMatchLfkAtomSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, atomTid, negAndSort, vmapPtr, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (scrLen : Nat) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let neg := (negAndSort &&& 1#64) != 0#64
      let arithSort := ((negAndSort >>> 1) &&& 1#64).toNat
      let nVars := (negAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧
      atomTid.toNat < d.nNodes ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧
          R_hyp = bytes hypPtr hypBs ∧
          scratchPtr.toNat ≥ workPtr.toNat ∧
          8 * nVars + 64 ≤ scrLen ∧
          scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length ∧
          scratchPtr.toNat ≥ workPtr.toNat ∧
          8 * nVars + 64 ≤ scrLen ∧
          scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        R_hyp ⋆ region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagAtomImpliesLinHyp d arithSort vmapTids neg atomTid.toNat h) →
        Q (r, ()) m'

@[expose] def cpcJustifyLfkHypSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndSort, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff : Nat) (hypBs : List UInt8) (h : Linarith.LinHyp)
      (scrLen : Nat) (R_hyp F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := (nvAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 0x04000001 ∧ arithSort ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      8 * nVars + 64 ≤ scrLen ∧
      scratchPtr.toNat ≥ workPtr.toNat + wl.scratchOff ∧
      scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
      ((hypPtr.toNat + hypBs.length < 2 ^ 64 ∧ R_hyp = bytes hypPtr hypBs) ∨
       (∃ hypOff : Nat,
          R_hyp = emp ∧
          hypPtr = certPtr + BitVec.ofNat 64 (auxOff + hypOff) ∧
          auxOff + hypOff + hypBs.length ≤ cert.length ∧
          hypBs = (cert.drop (auxOff + hypOff)).take hypBs.length)) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        R_hyp ⋆ region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          R_hyp ⋆ region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 (nVars - 1)
          DagLinHypJustified d premTerms s.header.concl arithSort vmapTids h) →
        Q (r, ()) m'

@[expose] def cpcValidateVmapSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, vmapPtr, nVars, startIdx, arithSort, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState) (vmapOff : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      startIdx.toNat ≤ nVars.toNat ∧ nVars.toNat ≤ 0x04000001 ∧ arithSort.toNat ≤ 1 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          ∀ vt ∈ auxVmapTids (cert.drop (auxOff + vmapOff)) startIdx.toNat
              (nVars.toNat - startIdx.toNat),
            vt.toNat < d.nNodes ∧
            (if arithSort = 0#64 then d.nodeSortExt vt.toNat = .int
             else d.nodeSortExt vt.toNat = .int ∨ d.nodeSortExt vt.toNat = .real)) →
        Q (r, ()) m

@[expose] def cpcCheckOrdEdgesSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, ordPtr, vmapPtr, nvAndSort, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (ordOff vmapOff : Nat) (ordWs : List (BitVec 64)) (scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndSort &&& 0xFFFFFFFF#64).toNat
      let arithSort := (nvAndSort >>> 32).toNat
      let auxOff := c.header.layout.auxOff
      let nEdges := (ordWs.getD 1 0#64).toNat
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      0 < nVars ∧ nVars ≤ 0x04000000 ∧ arithSort ≤ 1 ∧ nEdges ≤ 0x04000000 ∧
      ordPtr = certPtr + BitVec.ofNat 64 (auxOff + ordOff) ∧
      ordWs.length = 2 + 2 * nEdges ∧
      auxOff + ordOff + 8 * ordWs.length ≤ cert.length ∧
      bytesOf (t := i64) ordWs = (cert.drop (auxOff + ordOff)).take (8 * ordWs.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 (auxOff + vmapOff) ∧
      auxOff + vmapOff + 4 * (nVars + 2) ≤ cert.length ∧
      scratchPtr = workPtr + BitVec.ofNat 64 wl.scratchOff ∧
      scrLen = workLen.toNat - wl.scratchOff ∧
      8 * (nVars + 1) + 128 ≤ scrLen ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl scrLen ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl scrLen ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop (auxOff + vmapOff)) 1 nVars
          ∀ e ∈ Linarith.decodeEdges ordWs 2 nEdges,
            e.u < nVars ∧ e.v < nVars ∧
            DagLinHypJustified d premTerms s.header.concl arithSort vmapTids
              ⟨.le, [⟨e.u + 1, 1⟩, ⟨e.v + 1, -1⟩, ⟨0, -e.k⟩]⟩) →
        Q (r, ()) m'

@[expose] def cpcCheckSubLfkSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubLfkStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcMatchBbPathBoundSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (pathPtr, depth, vmapPtr, nVars, hypPtr, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (vmapOff hypOff : Nat)
      (hypBs : List UInt8) (h : Linarith.LinHyp)
      (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool)) (F : Mem 64 → Prop),
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      pathPtr.toNat + 8 * pathWs.length < 2 ^ 64 ∧
      depth.toNat ≤ 32 ∧ 3 * depth.toNat ≤ pathWs.length ∧
      0 < nVars.toNat ∧ nVars.toNat ≤ 0x04000000 ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars.toNat) ≤ cert.length ∧
      hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      hypOff + hypBs.length ≤ cert.length ∧
      hypBs = (cert.drop hypOff).take hypBs.length ∧
      decodeOneLfkHyp? hypBs = some h ∧
      path = ((List.range depth.toNat).map fun i =>
        ((pathWs.getD (3 * i) 0#64).toNat,
         (pathWs.getD (3 * i + 1) 0#64).toInt,
         (pathWs.getD (3 * i + 2) 0#64) != 0#64)) ∧
      (∀ d < depth.toNat,
        pathWs.getD (3 * d + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * d + 2) 0#64 = 1#64) ∧
      (bytes certPtr cert ⋆ array (t := i64) pathPtr pathWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 (nVars.toNat - 1)
          bbPathBoundMatchesHyp vmapTids path h) →
        Q (r, ()) m

@[expose] def cpcCheckBbLeafSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, nodePtr, pathPtr, depth, leafWork, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (nodeOff : Nat) (pathWs : List (BitVec 64)) (path : List (Nat × Int × Bool))
      (leafRem : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      nodePtr = certPtr + BitVec.ofNat 64 nodeOff ∧
      nodeOff + 24 ≤ cert.length ∧
      depth.toNat ≤ 32 ∧ pathWs.length = 96 ∧
      pathPtr.toNat + 768 ≤ leafWork.toNat ∧
      leafWork.toNat ≥ workPtr.toNat + wl.scratchOff ∧
      leafWork.toNat + leafRem = workPtr.toNat + workLen.toNat ∧
      path = ((List.range depth.toNat).map fun i =>
        ((pathWs.getD (3 * i) 0#64).toNat,
         (pathWs.getD (3 * i + 1) 0#64).toInt,
         (pathWs.getD (3 * i + 2) 0#64) != 0#64)) ∧
      (∀ di < depth.toNat,
        pathWs.getD (3 * di + 2) 0#64 = 0#64 ∨ pathWs.getD (3 * di + 2) 0#64 = 1#64) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        bytes workPtr ws.state.toBytes ⋆
        array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
        array (t := i64) pathPtr pathWs ⋆
        region leafWork leafRem ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          bytes workPtr ws.state.toBytes ⋆
          array (t := i32) (workPtr + BitVec.ofNat 64 wl.factOff) ws.fact ⋆
          array (t := i64) pathPtr pathWs ⋆
          region leafWork leafRem ⋆ F) m' →
        (r = 1#64 → RawBbSubtreeOk d premTerms s.header.concl path) →
        Q (r, ()) m'

@[expose] def cpcCheckSubLiaBbSpec : Spec [i64, i64] [i64] :=
  fun (workPtr, stepPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubLiaBbStepOk p c s premTerms) →
        Q (r, ()) m'

/-! ## 4. FrameCalc `Spec` Contracts for `SubBvpLrat` (18 Functions) -/

/-- Valid `BVP1` variable map (`≤ 16` variables of sort `.bv w`). -/
@[expose] def RawBvpVmapOk (d : DagView) (cert : List UInt8) (vmapOff nVars w : Nat) : Prop :=
  nVars ≤ 16 ∧
  vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
  ∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
    vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = .bv w

@[expose] def cpcBvReadMonomSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, vmapPtr, nVars, stkPtr, outPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff w : Nat) (o0 o1 o2 : BitVec 64) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars.toNat w ∧
      rootTid.toNat < d.nNodes ∧ d.nodeSortExt rootTid.toNat = .bv w ∧
      stkPtr.toNat + 256 < 2 ^ 64 ∧ outPtr.toNat + 24 < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region stkPtr 256 ⋆ array (t := i64) outPtr [o0, o1, o2] ⋆ F) m ∧
      ∀ (r cf m0 m1 : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region stkPtr 256 ⋆ array (t := i64) outPtr [cf, m0, m1] ⋆ F) m' →
        (r = 1#64 →
          monomValid m0 m1 ∧
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars.toNat
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            evalTerm (fun v => val (vmapTids.getD v 0).toNat) ⟨cf, m0, m1⟩ = val rootTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcBvAccumExprSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rootTid, sign, vmapPtr, nvAndCap, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff w : Nat) (t0 t1 t2 accLen : BitVec 64)
      (soaWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let nVars := (nvAndCap &&& 0xFFFFFFFF#64).toNat
      let cap := (nvAndCap >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      rootTid.toNat < d.nNodes ∧ d.nodeSortExt rootTid.toNat = .bv w ∧
      0 < cap ∧ cap < 2 ^ 30 ∧ soaWs.length = 3 * cap ∧ accLen.toNat ≤ cap ∧
      scratchPtr.toNat + 1024 + 24 * cap < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr 768 ⋆
        array (t := i64) (scratchPtr + 768#64) [t0, t1, t2, accLen] ⋆
        region (scratchPtr + 800#64) 224 ⋆
        array (t := i64) (scratchPtr + 1024#64) soaWs ⋆ F) m ∧
      ∀ (r t0' t1' t2' accLen' : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
        soaWs'.length = 3 * cap →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region scratchPtr 768 ⋆
          array (t := i64) (scratchPtr + 768#64) [t0', t1', t2', accLen'] ⋆
          region (scratchPtr + 800#64) 224 ⋆
          array (t := i64) (scratchPtr + 1024#64) soaWs' ⋆ F) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          r = accLen' ∧ accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap ∧
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            let env := fun v => val (vmapTids.getD v 0).toNat
            evalPoly env (termsSlice soaWs' cap 0 r.toNat) =
              evalPoly env (termsSlice soaWs cap 0 accLen.toNat) +
                sign.truncate w * val rootTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcBvNegPolyAccSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (polyPtr, soaPtr, cap, accLen, ()) m Q _ =>
    ∃ (certPtr : BitVec 64) (cert : List UInt8) (polyOff : Nat)
      (polyWs soaWs : List (BitVec 64)) (poly : List BvTerm) (F : Mem 64 → Prop),
      certPtr.toNat + cert.length < 2 ^ 64 ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      0 < cap.toNat ∧ cap.toNat < 2 ^ 30 ∧
      soaWs.length = 3 * cap.toNat ∧ accLen.toNat ≤ cap.toNat ∧
      soaPtr.toNat + 24 * cap.toNat < 2 ^ 64 ∧
      (bytes certPtr cert ⋆ array (t := i64) soaPtr soaWs ⋆ F) m ∧
      ∀ (r : BitVec 64) (soaWs' : List (BitVec 64)) (m' : Mem 64),
        soaWs'.length = 3 * cap.toNat →
        (bytes certPtr cert ⋆ array (t := i64) soaPtr soaWs' ⋆ F) m' →
        (r ≠ 0xFFFFFFFFFFFFFFFF#64 →
          accLen.toNat ≤ r.toNat ∧ r.toNat ≤ cap.toNat ∧
          ∀ (w : Nat) (_hw : w ≤ 64) (env : Nat → BitVec w),
            evalPoly env (termsSlice soaWs' cap.toNat 0 r.toNat) =
              evalPoly env (termsSlice soaWs cap.toNat 0 accLen.toNat) - evalPoly env poly) →
        Q (r, ()) m'

@[expose] def cpcBvCheckPolyMatchSpec : Spec [i64, i32, i64, i64, i64] [i64] :=
  fun (workPtr, tid, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧ d.nodeSortExt tid.toNat = .bv w ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tid.toNat = evalPoly (fun v => val (vmapTids.getD v 0).toNat) poly) →
        Q (r, ()) m'

@[expose] def cpcBvCheckDiffEqSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, t1t2, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let t1 := (BitVec.setWidth 32 t1t2).toNat
      let t2 := (BitVec.setWidth 32 (t1t2 >>> 32)).toNat
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      t1 < d.nNodes ∧ t2 < d.nNodes ∧
      d.nodeSortExt t1 = .bv w ∧ d.nodeSortExt t2 = .bv w ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            val t1 - val t2 = evalPoly (fun v => val (vmapTids.getD v 0).toNat) poly) →
        Q (r, ()) m'

@[expose] def cpcBvLitMatchesHypSpec : Spec [i64, i32, i32, i64, i64, i64] [i64] :=
  fun (workPtr, tid, isNegInConcl, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧
      (isNegInConcl = 0#32 ∨ isNegInConcl = 1#32) ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagAtomImpliesBvpHyp d w vmapTids (isNegInConcl == 1#32) tid.toNat poly) →
        Q (r, ()) m'

@[expose] def cpcBvJustifyHypSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndW, polyPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff polyOff : Nat) (polyWs : List (BitVec 64)) (poly : List BvTerm)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      polyPtr = certPtr + BitVec.ofNat 64 polyOff ∧
      polyOff + 8 * polyWs.length ≤ cert.length ∧
      bytesOf (t := i64) polyWs = (cert.drop polyOff).take (8 * polyWs.length) ∧
      parsePolyAt polyWs 0 = some (poly, polyWs.length) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesBvpHyp d w vmapTids false ft poly)
            (fun ct => DagAtomImpliesBvpHyp d w vmapTids true ct poly)) →
        Q (r, ()) m'

@[expose] def cpcBvCheckSopSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, tid, vmapPtr, nvAndW, bpPtr, posAndCnt, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff bpOff endPos : Nat) (bpWs : List (BitVec 64))
      (prods : List (List BvTerm × List BvTerm)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      let startW := (posAndCnt &&& 0xFFFFFFFF#64).toNat
      let count := (posAndCnt >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧ d.nodeSortExt tid.toNat = .bv w ∧
      bpPtr = certPtr + BitVec.ofNat 64 bpOff ∧
      bpOff + 8 * bpWs.length ≤ cert.length ∧
      bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length) ∧
      parsePairsAt bpWs count startW = some (prods, endPos) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          ∀ val : Nat → BitVec w, IsBvHom d w val →
            val tid.toNat = evalSop (fun v => val (vmapTids.getD v 0).toNat) prods) →
        Q (r, ()) m'

@[expose] def cpcBvMatchGoalLitSpec : Spec [i64, i32, i32, i64, i64, i64] [i64] :=
  fun (workPtr, tid, isPremNeg, vmapPtr, nvAndW, bpPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (vmapOff bpOff : Nat) (bpWs : List (BitVec 64)) (bp : BvPolyProb)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      ValidWidth w ∧ bp.width = w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      tid.toNat < d.nNodes ∧
      (isPremNeg = 0#32 ∨ isPremNeg = 1#32) ∧
      bpPtr = certPtr + BitVec.ofNat 64 bpOff ∧
      bpOff + 8 * bpWs.length ≤ cert.length ∧
      bpWs.length < 2 ^ 32 ∧
      bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length) ∧
      parseProbWords bpWs = some bp ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagAtomMatchesBvpGoal d w vmapTids (isPremNeg == 1#32) tid.toNat bp) →
        Q (r, ()) m'

@[expose] def cpcBvJustifyGoalSpec : Spec [i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nvAndW, bpPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff bpOff : Nat) (bpWs : List (BitVec 64)) (bp : BvPolyProb)
      (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndW &&& 0xFF#64).toNat
      let w := ((nvAndW >>> 8) &&& 0xFF#64).toNat
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      ValidWidth w ∧ bp.width = w ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      RawBvpVmapOk d cert vmapOff nVars w ∧
      bpPtr = certPtr + BitVec.ofNat 64 bpOff ∧
      bpOff + 8 * bpWs.length ≤ cert.length ∧
      bpWs.length < 2 ^ 32 ∧
      bytesOf (t := i64) bpWs = (cert.drop bpOff).take (8 * bpWs.length) ∧
      parseProbWords bpWs = some bp ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesBvpGoal d w vmapTids true ft bp)
            (fun ct => DagAtomMatchesBvpGoal d w vmapTids false ct bp)) →
        Q (r, ()) m'

@[expose] def cpcCheckSubBvpSpec : Spec [i64, i64] [i64] :=
  fun (workPtr, stepPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubBvpStepOk p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcLratIsWsSpec : Spec [i64] [i64] :=
  fun (b, ()) m Q _ =>
    Q (if b.toNat = 32 ∨ (9 ≤ b.toNat ∧ b.toNat ≤ 13) then 1#64 else 0#64, ()) m

@[expose] def cpcLratSkipWsCommentsSpec : Spec [i64, i64] [i64] :=
  fun (ptr, endPtr, ()) m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat) (R : Mem 64 → Prop),
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      (bytes basePtr bs ⋆ R) m ∧
      ∀ j : Nat, i ≤ j → j ≤ bs.length →
        bs.drop j = skipWsComments (bs.drop i) →
        Q (basePtr + BitVec.ofNat 64 j, ()) m

@[expose] def cpcLratParseNatSpec : Spec [i64, i64, i64] [i64] :=
  fun (ptr, endPtr, outPtr, ()) m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat)
      (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      outPtr.toNat + 16 < 2 ^ 64 ∧
      (bytes basePtr bs ⋆ array (t := i64) outPtr [o0, o1] ⋆ R) m ∧
      ∀ (rc o0' o1' : BitVec 64) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        (bytes basePtr bs ⋆ array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
        (rc = 1#64 →
          ∃ (v j : Nat), i < j ∧ j ≤ bs.length ∧ v < dimacsBound ∧
            o0' = BitVec.ofNat 64 v ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
            parseNat (bs.drop i) = some (v, bs.drop j)) →
        Q (rc, ()) m'

@[expose] def cpcLratParseClauseSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (ptr, endPtr, mv, clBuf, clCap, outPtr, ()) m Q _ =>
    ∃ (basePtr : BitVec 64) (bs : List UInt8) (i : Nat)
      (clWs : List (BitVec 64)) (o0 o1 : BitVec 64) (R : Mem 64 → Prop),
      basePtr.toNat + bs.length < 2 ^ 64 ∧ i ≤ bs.length ∧
      ptr = basePtr + BitVec.ofNat 64 i ∧
      endPtr = basePtr + BitVec.ofNat 64 bs.length ∧
      clCap.toNat = clWs.length ∧ clBuf.toNat + 8 * clWs.length < 2 ^ 64 ∧
      outPtr.toNat + 16 < 2 ^ 64 ∧ mv.toNat < dimacsBound ∧
      (bytes basePtr bs ⋆ array (t := i64) clBuf clWs ⋆
        array (t := i64) outPtr [o0, o1] ⋆ R) m ∧
      ∀ (rc o0' o1' : BitVec 64) (clWs' : List (BitVec 64)) (m' : Mem 64),
        (rc = 0#64 ∨ rc = 1#64) →
        clWs'.length = clWs.length →
        (bytes basePtr bs ⋆ array (t := i64) clBuf clWs' ⋆
          array (t := i64) outPtr [o0', o1'] ⋆ R) m' →
        (rc = 1#64 →
          ∃ (n j : Nat) (cl : CNF.Clause Nat),
            i < j ∧ j ≤ bs.length ∧ n ≤ clWs'.length ∧
            o0' = BitVec.ofNat 64 n ∧ o1' = basePtr + BitVec.ofNat 64 j ∧
            parseClause mv.toNat (bs.drop i) = some (cl, bs.drop j) ∧
            cl.literals = (clWs'.take n).map decodeLratClCode) →
        Q (rc, ()) m'

@[expose] def cpcLratLitInClauseSpec : Spec [i64, i64, i64, i64, i32] [i64] :=
  fun (workPtr, lmPtr, nLits, clInfo, tid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (lmOff : Nat) (litMap : Array LitMapEntry)
      (clBuf nCl w2 : BitVec 64) (clWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      tid.toNat < d.nNodes ∧
      lmPtr = certPtr + BitVec.ofNat 64 (auxOff + lmOff) ∧
      auxOff + lmOff + 8 * nLits.toNat ≤ cert.length ∧
      decodeLitMap? c.aux lmOff nLits.toNat = some litMap ∧
      RawLitMapValid d litMap ∧
      nCl.toNat ≤ clWs.length ∧ clBuf.toNat + 8 * clWs.length < 2 ^ 64 ∧
      clInfo.toNat + 24 < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        array (t := i64) clInfo [clBuf, nCl, w2] ⋆
        array (t := i64) clBuf clWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagLitInDimacsClause d litMap ((clWs.take nCl.toNat).map decodeLratClCode) tid.toNat) →
        Q (r, ()) m

@[expose] def cpcLratFormulaEntailsClSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (workPtr, lmPtr, infoPtr, tid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (lmOff : Nat) (litMap : Array LitMapEntry)
      (clBuf nCl nLits : BitVec 64) (clWs : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let auxOff := c.header.layout.auxOff
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      tid.toNat < d.nNodes ∧
      lmPtr = certPtr + BitVec.ofNat 64 (auxOff + lmOff) ∧
      auxOff + lmOff + 8 * nLits.toNat ≤ cert.length ∧
      decodeLitMap? c.aux lmOff nLits.toNat = some litMap ∧
      RawLitMapValid d litMap ∧
      nCl.toNat ≤ clWs.length ∧ clBuf.toNat + 8 * clWs.length < 2 ^ 64 ∧
      infoPtr.toNat + 24 < 2 ^ 64 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        array (t := i64) infoPtr [clBuf, nCl, nLits] ⋆
        array (t := i64) clBuf clWs ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          DagFormulaEntailsClause d litMap
            ((clWs.take nCl.toNat).map decodeLratClCode) tid.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckSubLratSpec : Spec [i64, i64] [i64] :=
  fun (workPtr, stepPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubLratStepOk p c s premTerms) →
        Q (r, ()) m'

/-! ## 5. FrameCalc `Spec` Contracts for `SubAcCrpLia` & `Entry` (18 Functions) -/

@[expose] def cpcAcOpSortOkSpec : Spec [i32, i64, i64, i64] [i64] :=
  fun (acOp, acFlags, sortSp, modeFlags, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 →
        (sortSp = 0#64 ∨ sortSp = 0x0000000100000000#64 ∨
         sortSp = 0x0000000200000000#64 ∨ (sortSp >>> 32) = 3#64) ∧
        ∀ σ : SmtSort,
          ((σ = .bool ∧ sortSp = 0#64) ∨
           (σ = .int ∧ sortSp = 0x0000000100000000#64) ∨
           (σ = .real ∧ sortSp = 0x0000000200000000#64) ∨
           (∃ w, σ = .bv w ∧ sortSp = ((3#64 <<< 32) ||| BitVec.ofNat 64 w)) ∨
           (∃ u, σ = .usort u ∧ (sortSp >>> 32) = 5#64) ∨
           (∃ dt, σ = .dt dt ∧ (sortSp >>> 32) = 9#64)) →
          acOpSortOkB (UInt32.ofBitVec acOp) acFlags.toNat σ modeFlags = true) →
      Q (r, ()) m

@[expose] def cpcAcMatchRpnSpec : Spec [i64, i64, i64, i64, i64, i32] [i64] :=
  fun (workPtr, rpnPtr, nToks, vmapPtr, nvAndOp, targetTid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (rpnOff vmapOff : Nat) (toks : List (BitVec 32)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndOp &&& 0xFFFFFFFF#64).toNat
      let acOp := (nvAndOp >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      0 < nVars ∧ nVars ≤ 0x04000000 ∧ acOp < 2 ^ 16 ∧
      acOp ≠ NodeOp.dtTester.toUInt16.toNat ∧
      targetTid.toNat < d.nNodes ∧
      rpnPtr = certPtr + BitVec.ofNat 64 rpnOff ∧
      toks.length = nToks.toNat ∧
      rpnOff + 4 * toks.length ≤ cert.length ∧
      bytesOf (t := i32) toks = (cert.drop rpnOff).take (4 * toks.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          AcRpnMatchesDag d (UInt16.ofNat acOp) vmapTids toks targetTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcCheckSubAcSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubAcStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCrpConstMatchesSpec : Spec [i64, i64, i32, i64, i64] [i64] :=
  fun (in0Ptr, certPtr, tid, arg, prof, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < d.nNodes ∧
      arg.toNat < 2 ^ 56 ∧ prof.toNat ≤ 2 ∧
      (d.nodeSortExt tid.toNat =
        if prof.toNat = 0 then .bv 64 else if prof.toNat = 1 then .int else .real) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          CrpRpnMatchesDag d prof.toNat [] [(arg <<< 8) ||| 1#64] tid.toNat none) →
        Q (r, ()) m

@[expose] noncomputable def cpcCrpMatchRpnSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, rpnPtr, nInsts, vmapPtr, nvAndProf, targetPair, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (rpnOff vmapOff : Nat) (insts : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
      let prof := (nvAndProf >>> 32).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      let t1 := (BitVec.setWidth 32 targetPair).toNat
      let t2W := BitVec.setWidth 32 (targetPair >>> 32)
      let t2? : Option Nat := if t2W == 0xFFFFFFFF#32 then none else some t2W.toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      nVars ≤ 0x04000000 ∧ prof ≤ 2 ∧
      t1 < d.nNodes ∧ d.nodeSortExt t1 = wantSort ∧
      (∀ t2, t2? = some t2 → t2 < d.nNodes ∧ d.nodeSortExt t2 = wantSort) ∧
      rpnPtr = certPtr + BitVec.ofNat 64 rpnOff ∧
      insts.length = nInsts.toNat ∧
      rpnOff + 8 * insts.length ≤ cert.length ∧
      bytesOf (t := i64) insts = (cert.drop rpnOff).take (8 * insts.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          CrpRpnMatchesDag d prof vmapTids insts t1 t2?) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCrpLitMatchesSpec : Spec [i64, i32, i32, i64, i64, i64] [i64] :=
  fun (workPtr, litTid, matchFlags, itemPtr, vmapPtr, nvAndProf, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (itemOff vmapOff : Nat) (insts0 insts1 : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
      let prof := (nvAndProf >>> 32).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      let wantDiseq := (matchFlags &&& 1#32) != 0#32
      let isPair := ((matchFlags >>> 1) &&& 1#32) != 0#32
      let itemWs : List (BitVec 64) :=
        if isPair then
          (BitVec.ofNat 64 insts0.length :: insts0) ++ (BitVec.ofNat 64 insts1.length :: insts1)
        else
          BitVec.ofNat 64 insts0.length :: insts0
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧ wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      nVars ≤ 0x04000000 ∧ prof ≤ 2 ∧
      litTid.toNat < d.nNodes ∧
      1 ≤ insts0.length ∧ (isPair = true → 1 ≤ insts1.length) ∧
      itemPtr = certPtr + BitVec.ofNat 64 itemOff ∧
      itemOff + 8 * itemWs.length ≤ cert.length ∧
      bytesOf (t := i64) itemWs = (cert.drop itemOff).take (8 * itemWs.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagAtomMatchesCrpItem d prof vmapTids wantDiseq isPair litTid.toNat insts0 insts1) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCrpJustifyItemSpec : Spec [i64, i64, i32, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, isGoal, itemPtr, vmapPtr, nvAndProf, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (itemOff vmapOff : Nat) (insts0 insts1 : List (BitVec 64)) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let nVars := (nvAndProf &&& 0xFFFFFFFF#64).toNat
      let prof := (nvAndProf >>> 32).toNat
      let wantSort : SmtSort := if prof = 0 then .bv 64 else if prof = 1 then .int else .real
      let isPair := isGoal == 1#32
      let itemWs : List (BitVec 64) :=
        if isPair then
          (BitVec.ofNat 64 insts0.length :: insts0) ++ (BitVec.ofNat 64 insts1.length :: insts1)
        else
          BitVec.ofNat 64 insts0.length :: insts0
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (isGoal = 0#32 ∨ isGoal = 1#32) ∧
      nVars ≤ 0x04000000 ∧ prof ≤ 2 ∧
      1 ≤ insts0.length ∧ (isPair = true → 1 ≤ insts1.length) ∧
      itemPtr = certPtr + BitVec.ofNat 64 itemOff ∧
      itemOff + 8 * itemWs.length ≤ cert.length ∧
      bytesOf (t := i64) itemWs = (cert.drop itemOff).take (8 * itemWs.length) ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (1 + nVars) ≤ cert.length ∧
      (∀ vt ∈ auxVmapTids (cert.drop vmapOff) 0 nVars,
        vt.toNat < d.nNodes ∧ d.nodeSortExt vt.toNat = wantSort) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 0 nVars
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomMatchesCrpItem d prof vmapTids isPair isPair ft insts0 insts1)
            (fun ct => DagAtomMatchesCrpItem d prof vmapTids (!isPair) isPair ct insts0 insts1)) →
        Q (r, ()) m'

@[expose] noncomputable def cpcCheckSubCrpSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubCrpStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcMatchLiaCutsatAtomSpec : Spec [i64, i32, i64, i64, i64, i64] [i64] :=
  fun (workPtr, atomTid, negAndNv, vmapPtr, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (st : CpcState)
      (vmapOff hypOff : Nat) (hypWs : List (BitVec 64)) (h : Cutsat.LiaHyp)
      (scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let neg := (negAndNv &&& 1#64) != 0#64
      let nVars := (negAndNv >>> 32).toNat
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      st = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen p c st.cur_depth ∧
      1 ≤ nVars ∧ nVars ≤ 65536 ∧
      atomTid.toNat < d.nNodes ∧
      c.header.layout.auxOff ≤ vmapOff ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (2 + nVars) ≤ cert.length ∧
      hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      3 ≤ hypWs.length ∧
      hypOff + 8 * hypWs.length ≤ cert.length ∧
      bytesOf (t := i64) hypWs = (cert.drop hypOff).take (8 * hypWs.length) ∧
      Cutsat.parseHypsW hypWs nVars 0 1 = some ([h], hypWs.length) ∧
      scratchPtr.toNat ≥ workPtr.toNat ∧
      8 * (nVars + 1) + 64 ≤ scrLen ∧
      scratchPtr.toNat + scrLen = workPtr.toNat + workLen.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
        region scratchPtr scrLen ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ bytes workPtr st.toBytes ⋆
          region scratchPtr scrLen ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 nVars
          DagAtomImpliesCutsatHyp d vmapTids neg atomTid.toNat h) →
        Q (r, ()) m'

@[expose] def cpcJustifyLiaCutsatHypSpec : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepPtr, vmapPtr, nVars, hypPtr, scratchPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId)
      (vmapOff hypOff : Nat) (hypWs : List (BitVec 64)) (h : Cutsat.LiaHyp)
      (scrLen : Nat) (F : Mem 64 → Prop),
      let d : DagView := ⟨p, c⟩
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      1 ≤ nVars.toNat ∧ nVars.toNat ≤ 65536 ∧
      c.header.layout.auxOff ≤ vmapOff ∧
      vmapPtr = certPtr + BitVec.ofNat 64 vmapOff ∧
      vmapOff + 4 * (2 + nVars.toNat) ≤ cert.length ∧
      hypPtr = certPtr + BitVec.ofNat 64 hypOff ∧
      3 ≤ hypWs.length ∧
      hypOff + 8 * hypWs.length ≤ cert.length ∧
      bytesOf (t := i64) hypWs = (cert.drop hypOff).take (8 * hypWs.length) ∧
      Cutsat.parseHypsW hypWs nVars.toNat 0 1 = some ([h], hypWs.length) ∧
      scratchPtr = workPtr + BitVec.ofNat 64 wl.scratchOff ∧
      scrLen = workLen.toNat - wl.scratchOff ∧
      8 * (nVars.toNat + 1) + 64 ≤ scrLen ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl scrLen ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl scrLen ws ⋆ F) m' →
        (r = 1#64 →
          let vmapTids := auxVmapTids (cert.drop vmapOff) 1 nVars.toNat
          DagClauseJustifies d premTerms s.header.concl
            (fun ft => DagAtomImpliesCutsatHyp d vmapTids false ft h)
            (fun ct => DagAtomImpliesCutsatHyp d vmapTids true ct h)) →
        Q (r, ()) m'

@[expose] def cpcCheckSubLiaCutsatSpec : Spec [i64, i64] [i64] :=
  fun (workPtr, stepPtr, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx pos : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepPtr = certPtr + BitVec.ofNat 64 (c.header.layout.stepOff + 4 * pos) ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubLiaCutsatStepOk 7#64 p c s premTerms) →
        Q (r, ()) m'

/-- Fail-closed `cpc_check_sub_art` contract (closes `S4-03`: always returns `0#64`, establishes
`RawSubArtStepOk := False` vacuously on `r = 1#64`). -/
@[expose] def cpcCheckSubArtSpec : Spec [i64, i64] [i64] :=
  fun (_workPtr, _stepPtr, ()) m Q _ =>
    ∀ r : BitVec 64,
      (r = 0#64 ∨ r = 1#64) →
      (r = 1#64 → False) →
      Q (r, ()) m

@[expose] noncomputable def cpcCheckSubDispatchSpec : Spec [i64, i64, i64, i64] [i64] :=
  fun (workPtr, stepBase, pos, modeFlags, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      RawStepRuleActiveCtx wfMode in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawSubDispatchStepOk modeFlags p c s premTerms) →
        Q (r, ()) m'

/-- Mode-parameterized rule-dispatch contract for `cpc_dispatch_rule`, parameterized over rule
family `R : BitVec 64 → RawStepRulePred` so it composes with BOTH `cpc_replay_one_step` (`mode = 0`)
and `cpc_replay_one_step_ext` (`mode = 7`). -/
@[expose] def cpcDispatchRuleModeSpec (R : BitVec 64 → RawStepRulePred) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (s : StepRec) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagCtx (ModeWf modeFlags) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      c.steps[stepIdx.toNat]? = some s ∧
      RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c stepIdx.toNat pos.toNat ws ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (r = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m') →
        (r = 1#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' ∧
          ∀ opc premTerms,
            StepOp.ofUInt16? s.header.opc = some opc →
            opc ≠ .assume → opc ≠ .lemma → opc ≠ .push → opc ≠ .pop →
            rawResolvePrems? stepIdx.toNat (decodeRawFacts ws.fact stepIdx.toNat)
              s.prems.toList = some premTerms →
            R modeFlags p c s premTerms) →
        Q (r, ()) m'

@[expose] def cpcReplayOneStepExtSpec (R : BitVec 64 → RawStepRulePred) :
    Spec [i64, i64, i64, i32, i64] [i64] :=
  fun (workPtr, stepBase, pos, stepIdx, modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagCtx (ModeWf modeFlags) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      stepIdx.toNat < c.header.nSteps.toNat ∧
      RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
        p c stepIdx.toNat pos.toNat ws ∧
      ReplayWorkInvExt modeFlags (R modeFlags) p c allNodes ws stepIdx.toNat ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (nextPos : BitVec 64) (m' : Mem 64),
        (nextPos = 0#64 →
          (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
            CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m') →
        (nextPos ≠ 0#64 →
          ∃ ws' : CpcWork,
            RawStepLoopInvExt in0Ptr in0Len certPtr certLen workPtr workLen cert
              p c (stepIdx.toNat + 1) nextPos.toNat ws' ∧
            ReplayWorkInvExt modeFlags (R modeFlags) p c allNodes ws' (stepIdx.toNat + 1) ∧
            (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
              CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws' ⋆ F) m') →
        Q (nextPos, ()) m'

@[expose] def cpcReplayLoopExtSpec (R : BitVec 64 → RawStepRulePred) :
    Spec [i64, i64] [i64] :=
  fun (workPtr, modeFlags, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (F : Mem 64 → Prop),
      RawDagCtx (ModeWf modeFlags) in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWorkReady in0Ptr in0Len certPtr certLen workPtr workLen p c ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 → RawProofOkExt modeFlags (R modeFlags) p c) →
        Q (r, ()) m'

@[expose] def cpcCheckPhase1CoreBytesSpec (R0 : RawStepRulePred) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (F : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            p.Wf ∧
            RawProofOk R0 p c) →
        Q (r, ()) m'

@[expose] def cpcCheckSundanceCoreBytesSpec (R7 : RawStepRulePred) :
    Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (in0Ptr, in0Len, certPtr, certLen, workPtr, workLen, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (F : Mem 64 → Prop),
      in0Len.toNat = in0.length ∧
      certLen.toNat = cert.length ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ region workPtr workLen.toNat ⋆ F) m' →
        (r = 1#64 →
          ∃ (p : Prob) (rom : List UInt8) (c : Cert),
            splitIn0 in0 = some (p, rom) ∧
            decodeCert cert = some c ∧
            Wire.DtDeclsWf p ∧
            RawProofOkExt 7#64 R7 p c) →
        Q (r, ()) m'

/-- 21-row specification table aligned 1-to-1 with `cpc_sub_cc_lfk_fns`. -/
@[expose] def subCcLfkSpecs : List SpecEntry :=
  [ ⟨"cpc_aux_rd32", [i64, i64], [i64], cpcAuxRd32Spec, true⟩
  , ⟨"cpc_aux_rd64", [i64, i64], [i64], cpcAuxRd64Spec, true⟩
  , ⟨"cpc_cert_aux_off", [i64], [i64], cpcCertAuxOffSpec, true⟩
  , ⟨"cpc_node_lit_base", [i64, i64, i32], [i64], cpcNodeLitBaseSpec, true⟩
  , ⟨"cpc_node_lit_bound", [i64, i64, i32], [i32], cpcNodeLitBoundSpec, true⟩
  , ⟨"cpc_sym_addr", [i64, i64, i32], [i64], cpcSymAddrSpec, true⟩
  , ⟨"cpc_eq_matches", [i64, i64, i32, i32, i32, i32], [i64], cpcEqMatchesSpec, true⟩
  , ⟨"cpc_lit_justifies_eq", [i64, i64, i32, i32, i32, i32], [i64], cpcLitJustifiesEqSpec, true⟩
  , ⟨"cpc_justify_eq", [i64, i64, i32, i32, i32], [i64], cpcJustifyEqSpec, true⟩
  , ⟨"cpc_check_sub_cc", [i64, i64], [i64], cpcCheckSubCcSpec, true⟩
  , ⟨"cpc_lin_mul_i64", [i64, i64], [i64], cpcLinMulI64Spec, true⟩
  , ⟨"cpc_lin_read_const", [i64, i64, i32, i64], [i64], cpcLinReadConstSpec, true⟩
  , ⟨"cpc_lin_accum_expr", [i64, i32, i64, i64, i64, i64], [i64], cpcLinAccumExprSpec, true⟩
  , ⟨"cpc_match_lfk_atom", [i64, i32, i64, i64, i64, i64], [i64], cpcMatchLfkAtomSpec, true⟩
  , ⟨"cpc_justify_lfk_hyp", [i64, i64, i64, i64, i64, i64], [i64], cpcJustifyLfkHypSpec, true⟩
  , ⟨"cpc_validate_vmap", [i64, i64, i64, i64, i64], [i64], cpcValidateVmapSpec, true⟩
  , ⟨"cpc_check_ord_edges", [i64, i64, i64, i64, i64, i64], [i64], cpcCheckOrdEdgesSpec, true⟩
  , ⟨"cpc_check_sub_lfk", [i64, i64, i64], [i64], cpcCheckSubLfkSpec, true⟩
  , ⟨"cpc_match_bb_path_bound", [i64, i64, i64, i64, i64], [i64], cpcMatchBbPathBoundSpec, true⟩
  , ⟨"cpc_check_bb_leaf", [i64, i64, i64, i64, i64, i64], [i64], cpcCheckBbLeafSpec, true⟩
  , ⟨"cpc_check_sub_lia_bb", [i64, i64], [i64], cpcCheckSubLiaBbSpec, true⟩
  ]

/-- 18-row specification table aligned 1-to-1 with `cpc_sub_bvp_lrat_fns`. -/
@[expose] def subBvpLratSpecs : List SpecEntry :=
  [ ⟨"cpc_bv_read_monom", [i64, i32, i64, i64, i64, i64], [i64], cpcBvReadMonomSpec, true⟩
  , ⟨"cpc_bv_accum_expr", [i64, i32, i64, i64, i64, i64], [i64], cpcBvAccumExprSpec, true⟩
  , ⟨"cpc_bv_neg_poly_acc", [i64, i64, i64, i64], [i64], cpcBvNegPolyAccSpec, true⟩
  , ⟨"cpc_bv_check_poly_match", [i64, i32, i64, i64, i64], [i64], cpcBvCheckPolyMatchSpec, true⟩
  , ⟨"cpc_bv_check_diff_eq", [i64, i64, i64, i64, i64], [i64], cpcBvCheckDiffEqSpec, true⟩
  , ⟨"cpc_bv_lit_matches_hyp", [i64, i32, i32, i64, i64, i64], [i64],
      cpcBvLitMatchesHypSpec, true⟩
  , ⟨"cpc_bv_justify_hyp", [i64, i64, i64, i64, i64], [i64], cpcBvJustifyHypSpec, true⟩
  , ⟨"cpc_bv_check_sop", [i64, i32, i64, i64, i64, i64], [i64], cpcBvCheckSopSpec, true⟩
  , ⟨"cpc_bv_match_goal_lit", [i64, i32, i32, i64, i64, i64], [i64],
      cpcBvMatchGoalLitSpec, true⟩
  , ⟨"cpc_bv_justify_goal", [i64, i64, i64, i64, i64], [i64], cpcBvJustifyGoalSpec, true⟩
  , ⟨"cpc_check_sub_bvp", [i64, i64], [i64], cpcCheckSubBvpSpec, true⟩
  , ⟨"cpc_lrat_is_ws", [i64], [i64], cpcLratIsWsSpec, true⟩
  , ⟨"cpc_lrat_skip_ws_comments", [i64, i64], [i64], cpcLratSkipWsCommentsSpec, true⟩
  , ⟨"cpc_lrat_parse_nat", [i64, i64, i64], [i64], cpcLratParseNatSpec, true⟩
  , ⟨"cpc_lrat_parse_clause", [i64, i64, i64, i64, i64, i64], [i64], cpcLratParseClauseSpec, true⟩
  , ⟨"cpc_lrat_lit_in_clause", [i64, i64, i64, i64, i32], [i64], cpcLratLitInClauseSpec, true⟩
  , ⟨"cpc_lrat_formula_entails_cl", [i64, i64, i64, i32], [i64],
      cpcLratFormulaEntailsClSpec, true⟩
  , ⟨"cpc_check_sub_lrat", [i64, i64], [i64], cpcCheckSubLratSpec, true⟩
  ]

/-- 16-row specification table aligned 1-to-1 with `cpc_sub_ac_crp_lia_fns`, parameterized by
`R : BitVec 64 → RawStepRulePred`. -/
@[expose] noncomputable def subAcCrpLiaSpecs (R : BitVec 64 → RawStepRulePred) : List SpecEntry :=
  [ ⟨"cpc_ac_op_sort_ok", [i32, i64, i64, i64], [i64], cpcAcOpSortOkSpec, true⟩
  , ⟨"cpc_ac_match_rpn", [i64, i64, i64, i64, i64, i32], [i64], cpcAcMatchRpnSpec, true⟩
  , ⟨"cpc_check_sub_ac", [i64, i64, i64], [i64], cpcCheckSubAcSpec, true⟩
  , ⟨"cpc_crp_const_matches", [i64, i64, i32, i64, i64], [i64], cpcCrpConstMatchesSpec, true⟩
  , ⟨"cpc_crp_match_rpn", [i64, i64, i64, i64, i64, i64], [i64], cpcCrpMatchRpnSpec, true⟩
  , ⟨"cpc_crp_lit_matches", [i64, i32, i32, i64, i64, i64], [i64], cpcCrpLitMatchesSpec, true⟩
  , ⟨"cpc_crp_justify_item", [i64, i64, i32, i64, i64, i64], [i64], cpcCrpJustifyItemSpec, true⟩
  , ⟨"cpc_check_sub_crp", [i64, i64, i64], [i64], cpcCheckSubCrpSpec, true⟩
  , ⟨"cpc_match_lia_cutsat_atom", [i64, i32, i64, i64, i64, i64], [i64],
      cpcMatchLiaCutsatAtomSpec, true⟩
  , ⟨"cpc_justify_lia_cutsat_hyp", [i64, i64, i64, i64, i64, i64], [i64],
      cpcJustifyLiaCutsatHypSpec, true⟩
  , ⟨"cpc_check_sub_lia_cutsat", [i64, i64], [i64], cpcCheckSubLiaCutsatSpec, true⟩
  , ⟨"cpc_check_sub_art", [i64, i64], [i64], cpcCheckSubArtSpec, true⟩
  , ⟨"cpc_check_sub_dispatch", [i64, i64, i64, i64], [i64], cpcCheckSubDispatchSpec, true⟩
  , ⟨"cpc_dispatch_rule", [i64, i64, i64, i32, i64], [i64], cpcDispatchRuleModeSpec R, true⟩
  , ⟨"cpc_replay_one_step_ext", [i64, i64, i64, i32, i64], [i64],
      cpcReplayOneStepExtSpec R, true⟩
  , ⟨"cpc_replay_loop_ext", [i64, i64], [i64], cpcReplayLoopExtSpec R, true⟩
  ]

/-- 2-row specification table aligned 1-to-1 with `Entry.cpc_core_entry_fns`. -/
@[expose] def coreEntrySpecs (R : BitVec 64 → RawStepRulePred) : List SpecEntry :=
  [ ⟨"cpc_check_phase1_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckPhase1CoreBytesSpec (R 0#64), true⟩
  , ⟨"cpc_check_sundance_core_bytes", [i64, i64, i64, i64, i64, i64], [i64],
      cpcCheckSundanceCoreBytesSpec (R 7#64), true⟩
  ]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
