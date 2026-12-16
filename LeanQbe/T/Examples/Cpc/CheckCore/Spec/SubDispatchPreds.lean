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
public import LeanQbe.T.Examples.Bitblast.Ref.BVProg
public import LeanQbe.T.Examples.Bitblast.Spec.Lib.Bvp1

/-!
# Shared Sub-Checker Predicates & Homomorphisms (`Cpc.CheckCore.Spec.SubDispatchPreds`)

100% theorem-free `[P-Spec]`-pure byte helpers, disjunct clause search, evaluator-agnostic
homomorphisms (`IsIntHom`, `IsRealHom`, `IsBvHom`, `IsAcBinHom`), and syntactic/witness
step predicates (`0x0081..0x0088`) in `namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch

open Std.Internal.Sat
open Std.ExtHashMap
open Std.Tactic.BVDecide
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

/-! ## 3. `StepOp.subArt` (`0x0088`) `BVP1` Semantic & `ArtDagHom` Predicates -/

/-- Build a `Lean.RArray α` realizing `f` on `[lo, lo + n)`. -/
@[expose] def artMkRArrayAux {α : Type} (f : Nat → α) : Nat → Nat → Lean.RArray α
  | lo, 0 => .leaf (f lo)
  | lo, n + 1 =>
    match n with
    | 0 => .leaf (f lo)
    | _ + 1 => .branch (lo + 1) (.leaf (f lo)) (artMkRArrayAux f (lo + 1) n)

/-- Semantic value of `d` node `tid` packed as a `BVExpr.PackedBitVec` (`Bool` as `BitVec 1`). -/
@[expose] noncomputable def artEvalNodePacked (d : DagView)
    (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop) (tid : Nat) :
    BVExpr.PackedBitVec :=
  match d.nodeSortExt tid with
  | .bv w => { w := w, bv := bval w tid }
  | .bool => { w := 1, bv := BitVec.ofBool (@decide (holds tid) (Classical.propDecidable _)) }
  | _ => { w := 1, bv := 0#1 }

/-- `BVExpr.Assignment` induced by `(d, bval, holds)` through `vmapBs` (`nVars × u32`). -/
@[expose] noncomputable def mkArtDagAssign (d : DagView)
    (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop)
    (vmapBs : List UInt8) (nVars : Nat) : BVExpr.Assignment :=
  artMkRArrayAux (fun v => artEvalNodePacked d bval holds (auxRd32 vmapBs (4 * v)).toNat) 0 nVars

/-- Byte offset `32 + 8*nv + 4*nc + 20*nid` of `BVP1` node `nid` in `progBytes`. -/
@[expose] def bvpNodeByteOff (progBytes : List UInt8) (nid : Nat) : Nat :=
  4 * (Bitblast.Spec.nodesOff (Bitblast.Spec.u32At progBytes 2)
        (Bitblast.Spec.u32At progBytes 4) + 5 * nid)

/-- Extract the 5 `u32` words `(op, w, a, b, c)` (`field ∈ 0..4`) of `BVP1` node `nid`. -/
@[expose] def bvpNodeField (progBytes : List UInt8) (nid field : Nat) : Nat :=
  Bitblast.Spec.u32At progBytes
    (Bitblast.Spec.nodesOff (Bitblast.Spec.u32At progBytes 2)
      (Bitblast.Spec.u32At progBytes 4) + 5 * nid + field)

/-- `BVP1` node `nid` parses as a `.bv w` expression evaluating to `v` under `assign`. -/
@[expose] def BvpEvalBv (nodes : Bitblast.Ref.BVProg.BinTree Bitblast.Ref.BVProg.ProgNode)
    (assign : BVExpr.Assignment) (nid w : Nat) (v : BitVec w) : Prop :=
  ∃ e : BVExpr w, nodes.get? nid = some (.bv w e) ∧ e.eval assign = v

/-- `BVP1` node `nid` parses as a `.bool` expression evaluating to `true ↔ P` under `assign`. -/
@[expose] def BvpEvalBool (nodes : Bitblast.Ref.BVProg.BinTree Bitblast.Ref.BVProg.ProgNode)
    (assign : BVExpr.Assignment) (nid : Nat) (P : Prop) : Prop :=
  ∃ e : BVLogicalExpr, nodes.get? nid = some (.bool e) ∧ (e.eval assign = true ↔ P)

/-- `vmapBs` (`nVars × u32`) matches `BVP1`'s variable table 1-to-1 with `d : DagView` sorts. -/
@[expose] def ArtDagVmapValid (d : DagView) (progBytes vmapBs : List UInt8) (nVars : Nat) : Prop :=
  nVars = Bitblast.Spec.u32At progBytes 2 ∧
  4 * nVars ≤ vmapBs.length ∧
  ∀ v < nVars,
    Bitblast.Spec.u32At progBytes (8 + 2 * v) = v ∧
    let vtid := (auxRd32 vmapBs (4 * v)).toNat
    let vw := Bitblast.Spec.u32At progBytes (8 + 2 * v + 1)
    vtid < d.nNodes ∧
    (d.nodeSortExt vtid = .bv vw ∨ (d.nodeSortExt vtid = .bool ∧ vw = 1))

/-- Semantic agreement between `d` node `tid` and `BVP1` node `nid` under `assign`. -/
@[expose] def BvpDagNodeMatches (d : DagView)
    (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop)
    (assign : BVExpr.Assignment)
    (nodes : Bitblast.Ref.BVProg.BinTree Bitblast.Ref.BVProg.ProgNode)
    (tid nid : Nat) : Prop :=
  tid < d.nNodes ∧
  ((∃ w, d.nodeSortExt tid = .bv w ∧ BvpEvalBv nodes assign nid w (bval w tid)) ∨
   (d.nodeSortExt tid = .bool ∧ BvpEvalBool nodes assign nid (holds tid)))

/-- Prefix agreement invariant: every mapped `d` node `k < upto` matches `tmapBs[4*k]`. -/
@[expose] def ArtDagTmapValid (d : DagView)
    (bval : (w : Nat) → Nat → BitVec w) (holds : Nat → Prop)
    (assign : BVExpr.Assignment)
    (nodes : Bitblast.Ref.BVProg.BinTree Bitblast.Ref.BVProg.ProgNode)
    (tmapBs : List UInt8) (upto : Nat) : Prop :=
  upto ≤ d.nNodes ∧
  4 * upto ≤ tmapBs.length ∧
  ∀ k < upto,
    let bn := (auxRd32 tmapBs (4 * k)).toNat
    bn ≠ 0xFFFFFFFF → BvpDagNodeMatches d bval holds assign nodes k bn

/-- Left-folded `BVConcat` evaluation over a non-empty list of child node IDs in `d`. -/
@[expose] def evalDagBvConcatList (d : DagView) (bval : (w : Nat) → Nat → BitVec w) :
    List Nat → Σ w : Nat, BitVec w
  | [] => ⟨0, 0#0⟩
  | [c] =>
    match d.nodeSortExt c with
    | .bv w => ⟨w, bval w c⟩
    | _ => ⟨0, 0#0⟩
  | c :: cs =>
    List.foldl
      (fun ⟨wa, va⟩ ck =>
        match d.nodeSortExt ck with
        | .bv wk => ⟨wa + wk, va ++ bval wk ck⟩
        | _ => ⟨wa, va⟩)
      (match d.nodeSortExt c with | .bv w => ⟨w, bval w c⟩ | _ => ⟨0, 0#0⟩)
      cs

/-- Binary BV operator interpretation table for all 17 same-width `.inline2` BV ops. -/
@[expose] def evalArtBvBinOp? {w : Nat} (op : UInt16) (x y : BitVec w) : Option (BitVec w) :=
  if op == NodeOp.bvand.toUInt16 then some (x &&& y)
  else if op == NodeOp.bvor.toUInt16 then some (x ||| y)
  else if op == NodeOp.bvxor.toUInt16 then some (x ^^^ y)
  else if op == NodeOp.bvnand.toUInt16 then some (~~~(x &&& y))
  else if op == NodeOp.bvnor.toUInt16 then some (~~~(x ||| y))
  else if op == NodeOp.bvxnor.toUInt16 then some (~~~(x ^^^ y))
  else if op == NodeOp.bvadd.toUInt16 then some (x + y)
  else if op == NodeOp.bvsub.toUInt16 then some (x - y)
  else if op == NodeOp.bvmul.toUInt16 then some (x * y)
  else if op == NodeOp.bvudiv.toUInt16 then some (Ops.Bv.bvudiv x y)
  else if op == NodeOp.bvurem.toUInt16 then some (Ops.Bv.bvurem x y)
  else if op == NodeOp.bvsdiv.toUInt16 then some (Ops.Bv.bvsdiv x y)
  else if op == NodeOp.bvsrem.toUInt16 then some (Ops.Bv.bvsrem x y)
  else if op == NodeOp.bvsmod.toUInt16 then some (Ops.Bv.bvsmod x y)
  else if op == NodeOp.bvshl.toUInt16 then some (Ops.Bv.bvshl x y)
  else if op == NodeOp.bvlshr.toUInt16 then some (Ops.Bv.bvlshr x y)
  else if op == NodeOp.bvashr.toUInt16 then some (Ops.Bv.bvashr x y)
  else none

/-- Binary BV predicate interpretation table for all 15 `.inline2` BV comparison/overflow ops. -/
@[expose] def evalArtBvPredOp? {w : Nat} (op : UInt16) (x y : BitVec w) : Option Prop :=
  if op == NodeOp.bvult.toUInt16 then some (Ops.Bv.bvult x y)
  else if op == NodeOp.bvule.toUInt16 then some (Ops.Bv.bvule x y)
  else if op == NodeOp.bvugt.toUInt16 then some (Ops.Bv.bvugt x y)
  else if op == NodeOp.bvuge.toUInt16 then some (Ops.Bv.bvuge x y)
  else if op == NodeOp.bvslt.toUInt16 then some (Ops.Bv.bvslt x y)
  else if op == NodeOp.bvsle.toUInt16 then some (Ops.Bv.bvsle x y)
  else if op == NodeOp.bvsgt.toUInt16 then some (Ops.Bv.bvsgt x y)
  else if op == NodeOp.bvsge.toUInt16 then some (Ops.Bv.bvsge x y)
  else if op == NodeOp.bvuaddo.toUInt16 then some (Ops.Bv.bvuaddo x y)
  else if op == NodeOp.bvsaddo.toUInt16 then some (Ops.Bv.bvsaddo x y)
  else if op == NodeOp.bvumulo.toUInt16 then some (Ops.Bv.bvumulo x y)
  else if op == NodeOp.bvsmulo.toUInt16 then some (Ops.Bv.bvsmulo x y)
  else if op == NodeOp.bvusubo.toUInt16 then some (Ops.Bv.bvusubo x y)
  else if op == NodeOp.bvssubo.toUInt16 then some (Ops.Bv.bvssubo x y)
  else if op == NodeOp.bvsdivo.toUInt16 then some (Ops.Bv.bvsdivo x y)
  else none

/-- Evaluator-agnostic 47-op BV + Core Bool + `ArithBvConv` DAG homomorphism over `d : DagView`
(`PROB ‖ CERT.NODEX`), instantiated by both `.qfBasic` and `.fullDtQuant` evaluators. -/
structure ArtDagHom (d : DagView) (bval : (w : Nat) → Nat → BitVec w)
    (ival : Nat → Int) (holds : Nat → Prop) : Prop where
  bvWidthPos : ∀ i < d.nNodes, ∀ w, d.nodeSortExt i = .bv w → 0 < w ∧ w < 2 ^ 28
  intLit : ∀ i < d.nNodes, ∀ nr limbs,
    d.nodeRec? i = some nr → nr.ar = .literal →
    extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs →
    (nr.op = NodeOp.intPos.toUInt16 → ival i = (limbsToNat limbs : Int)) ∧
    (nr.op = NodeOp.intNeg.toUInt16 → ival i = -(limbsToNat limbs : Int))
  bvLit : ∀ i < d.nNodes, ∀ nr limbs w,
    d.nodeRec? i = some nr → d.nodeSortExt i = .bv w →
    nr.ar = .literal → nr.op = NodeOp.bvLit.toUInt16 →
    extractLitLimbs? (d.litsForNode i) nr.a0.toNat nr.a1.toNat = some limbs →
    bval w i = BitVec.ofNat w (limbsToNat limbs)
  litBound : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .literal →
    (nr.op = NodeOp.bvLit.toUInt16 ∨ nr.op = NodeOp.intPos.toUInt16 ∨
     nr.op = NodeOp.intNeg.toUInt16) →
    nr.a0.toNat + nr.a1.toNat ≤ (d.litsForNode i).size
  boolConst : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .inline0 →
    (nr.op = NodeOp.boolTrue.toUInt16 → holds i) ∧
    (nr.op = NodeOp.boolFalse.toUInt16 → ¬ holds i)
  in1 : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .inline1 →
    nr.a0.toNat < i ∧
    (nr.op = NodeOp.purify.toUInt16 →
      (∀ w, d.nodeSortExt i = .bv w →
        d.nodeSortExt nr.a0.toNat = .bv w ∧ bval w i = bval w nr.a0.toNat) ∧
      (d.nodeSortExt i = .bool →
        d.nodeSortExt nr.a0.toNat = .bool ∧ (holds i ↔ holds nr.a0.toNat))) ∧
    (nr.op = NodeOp.not.toUInt16 →
      d.nodeSortExt nr.a0.toNat = .bool ∧ (holds i ↔ ¬ holds nr.a0.toNat)) ∧
    (nr.op = NodeOp.bvnot.toUInt16 → ∀ w, d.nodeSortExt i = .bv w →
      d.nodeSortExt nr.a0.toNat = .bv w ∧ bval w i = ~~~(bval w nr.a0.toNat)) ∧
    (nr.op = NodeOp.bvneg.toUInt16 → ∀ w, d.nodeSortExt i = .bv w →
      d.nodeSortExt nr.a0.toNat = .bv w ∧ bval w i = -(bval w nr.a0.toNat)) ∧
    (nr.op = NodeOp.bvnego.toUInt16 →
      ∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧
        (holds i ↔ Ops.Bv.bvnego (bval w nr.a0.toNat))) ∧
    (nr.op = NodeOp.bvSize.toUInt16 →
      ∃ w > 0, w < 2 ^ 28 ∧ d.nodeSortExt nr.a0.toNat = .bv w ∧ ival i = (w : Int)) ∧
    (nr.op = NodeOp.ubvToInt.toUInt16 →
      ∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧
        ival i = ((bval w nr.a0.toNat).toNat : Int)) ∧
    (nr.op = NodeOp.sbvToInt.toUInt16 →
      ∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧
        ival i = (bval w nr.a0.toNat).toInt)
  in2Bv : ∀ i < d.nNodes, ∀ nr w res,
    d.nodeRec? i = some nr → nr.ar = .inline2 → d.nodeSortExt i = .bv w →
    evalArtBvBinOp? nr.op (bval w nr.a0.toNat) (bval w nr.a1.toNat) = some res →
    nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
    d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w ∧
    bval w i = res
  in2ConcatComp : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .inline2 →
    (nr.op = NodeOp.bvconcat.toUInt16 →
      ∃ w0 w1, 0 < w0 ∧ 0 < w1 ∧ nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv w0 ∧ d.nodeSortExt nr.a1.toNat = .bv w1 ∧
        d.nodeSortExt i = .bv (w0 + w1) ∧
        bval (w0 + w1) i = bval w0 nr.a0.toNat ++ bval w1 nr.a1.toNat) ∧
    (nr.op = NodeOp.bvcomp.toUInt16 →
      ∃ cw > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv cw ∧ d.nodeSortExt nr.a1.toNat = .bv cw ∧
        d.nodeSortExt i = .bv 1 ∧
        bval 1 i = Ops.Bv.bvcomp (bval cw nr.a0.toNat) (bval cw nr.a1.toNat))
  in2Idx : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .inline2 →
    (nr.op = NodeOp.intToBv.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a1.toNat = .int ∧
      ∀ k, d.natLitAt? nr.a0.toNat = some k →
        0 < k ∧ d.nodeSortExt i = .bv k ∧ bval k i = BitVec.ofInt k (ival nr.a1.toNat)) ∧
    (nr.op = NodeOp.bvZeroExtend.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
        ∀ k, d.natLitAt? nr.a0.toNat = some k →
          d.nodeSortExt i = .bv (xw + k) ∧
          bval (xw + k) i = BitVec.zeroExtend (xw + k) (bval xw nr.a1.toNat)) ∧
    (nr.op = NodeOp.bvSignExtend.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
        ∀ k, d.natLitAt? nr.a0.toNat = some k →
          d.nodeSortExt i = .bv (xw + k) ∧
          bval (xw + k) i = BitVec.signExtend (xw + k) (bval xw nr.a1.toNat)) ∧
    (nr.op = NodeOp.bvRepeat.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
        ∀ k, d.natLitAt? nr.a0.toNat = some k →
          0 < k ∧ d.nodeSortExt i = .bv (xw * k) ∧
          bval (xw * k) i = BitVec.replicate k (bval xw nr.a1.toNat)) ∧
    (nr.op = NodeOp.bvRotateLeft.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
        ∀ k, d.natLitAt? nr.a0.toNat = some k →
          d.nodeSortExt i = .bv xw ∧
          bval xw i = (bval xw nr.a1.toNat).rotateLeft k) ∧
    (nr.op = NodeOp.bvRotateRight.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      ∃ xw > 0, d.nodeSortExt nr.a1.toNat = .bv xw ∧
        ∀ k, d.natLitAt? nr.a0.toNat = some k →
          d.nodeSortExt i = .bv xw ∧
          bval xw i = (bval xw nr.a1.toNat).rotateRight k)
  in2BoolCmp : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .inline2 →
    (nr.op = NodeOp.and.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat ∧ holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.or.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat ∨ holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.xor.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ Ops.Core.smtXor (holds nr.a0.toNat) (holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.implies.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .bool ∧ d.nodeSortExt nr.a1.toNat = .bool ∧
      (holds i ↔ (holds nr.a0.toNat → holds nr.a1.toNat))) ∧
    (nr.op = NodeOp.eq.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.nodeSortExt nr.a0.toNat = .int → (holds i ↔ ival nr.a0.toNat = ival nr.a1.toNat)) ∧
      (d.nodeSortExt nr.a0.toNat = .bool → (holds i ↔ (holds nr.a0.toNat ↔ holds nr.a1.toNat))) ∧
      (∀ w, d.nodeSortExt nr.a0.toNat = .bv w →
        (holds i ↔ bval w nr.a0.toNat = bval w nr.a1.toNat))) ∧
    (nr.op = NodeOp.distinct.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (d.nodeSortExt nr.a0.toNat = .bool →
        (holds i ↔ ¬ (holds nr.a0.toNat ↔ holds nr.a1.toNat))) ∧
      (∀ w, d.nodeSortExt nr.a0.toNat = .bv w →
        (holds i ↔ bval w nr.a0.toNat ≠ bval w nr.a1.toNat))) ∧
    (IsIntCmpOp nr.op → nr.op ≠ NodeOp.eq.toUInt16 →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
      d.nodeSortExt nr.a0.toNat = .int ∧ d.nodeSortExt nr.a1.toNat = .int ∧
      (nr.op = NodeOp.intLe.toUInt16 → (holds i ↔ ival nr.a0.toNat ≤ ival nr.a1.toNat)) ∧
      (nr.op = NodeOp.intLt.toUInt16 → (holds i ↔ ival nr.a0.toNat < ival nr.a1.toNat)) ∧
      (nr.op = NodeOp.intGe.toUInt16 → (holds i ↔ ival nr.a1.toNat ≤ ival nr.a0.toNat)) ∧
      (nr.op = NodeOp.intGt.toUInt16 → (holds i ↔ ival nr.a1.toNat < ival nr.a0.toNat))) ∧
    (∀ P : Prop,
      (∃ w > 0, d.nodeSortExt nr.a0.toNat = .bv w ∧
        evalArtBvPredOp? nr.op (bval w nr.a0.toNat) (bval w nr.a1.toNat) = some P) →
      nr.a0.toNat < i ∧ nr.a1.toNat < i ∧ d.nodeSortExt nr.a0.toNat = d.nodeSortExt nr.a1.toNat ∧
      (holds i ↔ P)) ∧
    ((0x005C ≤ nr.op.toNat ∧ nr.op.toNat ≤ 0x006A) →
      ∃ w > 0, nr.a0.toNat < i ∧ nr.a1.toNat < i ∧
        d.nodeSortExt nr.a0.toNat = .bv w ∧ d.nodeSortExt nr.a1.toNat = .bv w)
  pooled : ∀ i < d.nNodes, ∀ nr,
    d.nodeRec? i = some nr → nr.ar = .pooled →
    (nr.op = NodeOp.bvextract.toUInt16 → nr.a1 = 3 →
      nr.a0.toNat + 3 ≤ (d.poolForNode i).size ∧
      ∃ cHi cLo cX xw,
        (d.poolForNode i)[nr.a0.toNat]? = some cHi ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some cLo ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some cX ∧
        cHi.toNat < i ∧ cLo.toNat < i ∧ cX.toNat < i ∧
        0 < xw ∧ d.nodeSortExt cX.toNat = .bv xw ∧
        ∀ lo w, d.natLitAt? cLo.toNat = some lo → d.nodeSortExt i = .bv w →
          0 < w ∧ lo + w ≤ xw ∧
          bval w i = BitVec.extractLsb' lo w (bval xw cX.toNat)) ∧
    (nr.op = NodeOp.ite.toUInt16 → nr.a1 = 3 →
      nr.a0.toNat + 3 ≤ (d.poolForNode i).size ∧
      ∃ c0 c1 c2,
        (d.poolForNode i)[nr.a0.toNat]? = some c0 ∧
        (d.poolForNode i)[nr.a0.toNat + 1]? = some c1 ∧
        (d.poolForNode i)[nr.a0.toNat + 2]? = some c2 ∧
        c0.toNat < i ∧ c1.toNat < i ∧ c2.toNat < i ∧
        d.nodeSortExt c0.toNat = .bool ∧
        d.nodeSortExt c1.toNat = d.nodeSortExt i ∧
        d.nodeSortExt c2.toNat = d.nodeSortExt i ∧
        (d.nodeSortExt i = .bool →
          (holds i ↔ if @decide (holds c0.toNat) (Classical.propDecidable _)
                      then holds c1.toNat else holds c2.toNat)) ∧
        (∀ w, d.nodeSortExt i = .bv w →
          bval w i = if @decide (holds c0.toNat) (Classical.propDecidable _)
                     then bval w c1.toNat else bval w c2.toNat)) ∧
    ((nr.op = NodeOp.and.toUInt16 ∨ nr.op = NodeOp.or.toUInt16 ∨ nr.op = NodeOp.xor.toUInt16) →
      3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
      ∃ cs : List Nat,
        extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
        (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bool) ∧
        (nr.op = NodeOp.and.toUInt16 →
          (holds i ↔ foldLeft1 Ops.Core.smtAnd True (cs.map holds))) ∧
        (nr.op = NodeOp.or.toUInt16 →
          (holds i ↔ foldLeft1 Ops.Core.smtOr False (cs.map holds))) ∧
        (nr.op = NodeOp.xor.toUInt16 →
          (holds i ↔ foldLeft1 Ops.Core.smtXor False (cs.map holds)))) ∧
    ((nr.op = NodeOp.bvand.toUInt16 ∨ nr.op = NodeOp.bvor.toUInt16 ∨
      nr.op = NodeOp.bvxor.toUInt16 ∨ nr.op = NodeOp.bvadd.toUInt16 ∨
      nr.op = NodeOp.bvmul.toUInt16) →
      ∀ w, d.nodeSortExt i = .bv w →
        3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
        ∃ cs : List Nat,
          extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
          (∀ c ∈ cs, c < i ∧ d.nodeSortExt c = .bv w) ∧
          (nr.op = NodeOp.bvand.toUInt16 →
            bval w i = foldLeft1 (· &&& ·) (BitVec.allOnes w) (cs.map (bval w))) ∧
          (nr.op = NodeOp.bvor.toUInt16 →
            bval w i = foldLeft1 (· ||| ·) 0#w (cs.map (bval w))) ∧
          (nr.op = NodeOp.bvxor.toUInt16 →
            bval w i = foldLeft1 (· ^^^ ·) 0#w (cs.map (bval w))) ∧
          (nr.op = NodeOp.bvadd.toUInt16 →
            bval w i = foldLeft1 (· + ·) 0#w (cs.map (bval w))) ∧
          (nr.op = NodeOp.bvmul.toUInt16 →
            bval w i = foldLeft1 (· * ·) (BitVec.ofNat w 1) (cs.map (bval w)))) ∧
    (nr.op = NodeOp.bvconcat.toUInt16 →
      ∀ w, d.nodeSortExt i = .bv w →
        3 ≤ nr.a1.toNat ∧ nr.a0.toNat + nr.a1.toNat ≤ (d.poolForNode i).size ∧
        ∃ cs : List Nat,
          extractPoolChildren? (d.poolForNode i) i nr.a0.toNat nr.a1.toNat = some cs ∧
          (∀ c ∈ cs, c < i ∧ ∃ cw > 0, d.nodeSortExt c = .bv cw) ∧
          evalDagBvConcatList d bval cs = ⟨w, bval w i⟩)

/-- `StepOp.subArt` (`0x0088`, `flags = 0`, 32-bit `BVP1` + binary `LRAT`) step validity
predicate over `PROB ‖ CERT.NODEX` (`closes S4-03`; strictly routed by `StepOp.subArt`). -/
@[expose] def RawSubArtStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    step.header.opc = StepOp.subArt.toUInt16 ∧
    step.header.flags = 0 ∧
    ∃ (args : SubArtArgs) (bvExpr : BVLogicalExpr),
      step.subArtArgs? = some args ∧
      Bitblast.Ref.BVProg.parse (sliceBytes c.aux args.progOff args.progLen) = some bvExpr ∧
      bvExpr.Unsat ∧
      ∀ (bval : (w : Nat) → Nat → BitVec w) (ival : Nat → Int) (holds : Nat → Prop),
        ArtDagHom d bval ival holds →
        (∀ t ∈ premTerms, holds t.toNat) →
        ¬ holds step.header.concl.toNat →
        ∃ assign : BVExpr.Assignment, bvExpr.eval assign = true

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

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.SubDispatch
