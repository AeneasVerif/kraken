/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Solver
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.Wf
public import LeanQbe.T.Examples.Cpc.Wire.DtWire
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules

/-!
# Shared CPC/Sundance Built-in Rule Specifications (`Cpc.CheckCore.Spec.Rules`)

100% theorem-free `[P-Spec]`-pure syntactic rule predicates and FrameCalc `Spec` contracts (`≤ 12`
conjuncts per `pre`/`post`, `0` `Model`/`Proof` imports) for all 19 functions in
`Cpc.CheckCore.Src.Rules`:
1. 21 Tseitin CNF axiom rules (`0x0040..0x0054`, `RawTseitinStepOk`).
2. 8 Algebraic datatype rules (`0x00D0..0x00D8`, `DagDtSplitOk`, `DagDtCoreOk`, `DagDtCycleOk`).
3. 3 Quantifier & Skolem rules (`0x00C0..0x00C2`, `DagTermIsClosed`, `DagSubstRel`,
   `RawDtQuantStepOk`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.Dag
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Rules
open LeanQbe.T.Examples.Cpc.CheckCore.Spec

public section

/-! ## 1. Pure `DagView` Structural Accessors & Tseitin CNF Predicates -/

/-- True iff node `nid` in `d` is a 0-ary `.varSym` `symRef` node (`cpc_node_is_var_sym`). -/
@[expose] def dagIsVarSymNodeB (d : DagView) (nid : Nat) : Bool :=
  match d.nodeRec? nid with
  | some nr =>
    if nr.ar == .symRef && nr.op == NodeOp.symRef.toUInt16 && nr.a1 == 0 then
      match d.symRec? nr.a0.toNat with
      | some yr => yr.kind == .varSym
      | none => false
    else false
  | none => false

/-- Unwrap a unary `not` node (`inline1`, `op = NodeOp.not`), returning `some inner` or `none`. -/
@[expose] def dagUnwrapNot? (d : DagView) (tid : Nat) : Option UInt32 :=
  match d.nodeRec? tid with
  | some nr =>
    if nr.ar == .inline1 && nr.op == NodeOp.not.toUInt16 then some nr.a0 else none
  | none => none

/-- True iff `tid` is `not(inner)` in `d` (`cpc_match_not`). -/
@[expose] def dagMatchNotB (d : DagView) (tid : Nat) (inner : UInt32) : Bool :=
  match dagUnwrapNot? d tid with
  | some a => a != noneId && a == inner
  | none => false

/-- True iff `parentTid` is an `inline2` or `pooled` `wantOp` node containing `childTid`. -/
@[expose] def dagChildInOpB (d : DagView) (parentTid : Nat) (wantOp : UInt16)
    (childTid : UInt32) : Bool :=
  match d.nodeRec? parentTid with
  | some nr =>
    if nr.op != wantOp then false
    else if nr.ar == .inline2 then nr.a0 == childTid || nr.a1 == childTid
    else if nr.ar == .pooled then
      let pool := d.poolForNode parentTid
      (List.range nr.a1.toNat).any fun k => pool[nr.a0.toNat + k]? == some childTid
    else false
  | none => false

/-- Extract `(c0, c1)` from a binary (`inline2` or 2-element `pooled`) `wantOp` node in `d`. -/
@[expose] def dagBinChildren? (d : DagView) (tid : Nat) (wantOp : UInt16) :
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

/-- 2-literal clausal Tseitin check (`cpc_check_tseitin_2lit`): `(l0 ∨ l1)`. -/
@[expose] def dagTseitin2LitB (d : DagView) (opc : UInt16) (l0 l1 : UInt32) : Bool :=
  match StepOp.ofUInt16? opc with
  | some .cnfAndPos =>
    match dagUnwrapNot? d l0.toNat with
    | some a => a != noneId && dagChildInOpB d a.toNat NodeOp.and.toUInt16 l1
    | none => false
  | some .cnfOrNeg =>
    match dagUnwrapNot? d l1.toNat with
    | some p => p != noneId && dagChildInOpB d l0.toNat NodeOp.or.toUInt16 p
    | none => false
  | some .cnfImpliesNeg1 =>
    match d.nodeRec? l0.toNat with
    | some nr => nr.ar == .inline2 && nr.op == NodeOp.implies.toUInt16 && nr.a0 == l1
    | none => false
  | some .cnfImpliesNeg2 =>
    match d.nodeRec? l0.toNat with
    | some nr =>
      nr.ar == .inline2 && nr.op == NodeOp.implies.toUInt16 && dagMatchNotB d l1.toNat nr.a1
    | none => false
  | _ => false

/-- 3-literal clausal Tseitin check (`cpc_check_tseitin_3lit`): `(l0 ∨ l1 ∨ l2)`. -/
@[expose] def dagTseitin3LitB (d : DagView) (opc : UInt16) (l0 l1 l2 : UInt32) : Bool :=
  match StepOp.ofUInt16? opc with
  | some .cnfAndNeg =>
    match dagBinChildren? d l0.toNat NodeOp.and.toUInt16 with
    | some (p, q) => dagMatchNotB d l1.toNat p && dagMatchNotB d l2.toNat q
    | none => false
  | some .cnfOrPos =>
    match dagUnwrapNot? d l0.toNat with
    | some o =>
      o != noneId &&
      match dagBinChildren? d o.toNat NodeOp.or.toUInt16 with
      | some (p, q) => p == l1 && q == l2
      | none => false
    | none => false
  | some .cnfImpliesPos =>
    match dagUnwrapNot? d l0.toNat with
    | some f =>
      f != noneId &&
      match d.nodeRec? f.toNat with
      | some nr =>
        nr.ar == .inline2 && nr.op == NodeOp.implies.toUInt16 &&
        l2 == nr.a1 && dagMatchNotB d l1.toNat nr.a0
      | none => false
    | none => false
  | some .cnfEquivPos1 | some .cnfEquivPos2 | some .cnfEquivNeg1 | some .cnfEquivNeg2 =>
    let f? := if opc ≤ StepOp.cnfEquivPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
    match f? with
    | some f =>
      f != noneId &&
      match d.nodeRec? f.toNat with
      | some nr =>
        nr.ar == .inline2 && nr.op == NodeOp.eq.toUInt16 &&
        d.nodeSortExt nr.a0.toNat == .bool &&
        if opc == StepOp.cnfEquivPos1.toUInt16 then
          l2 == nr.a1 && dagMatchNotB d l1.toNat nr.a0
        else if opc == StepOp.cnfEquivPos2.toUInt16 then
          l1 == nr.a0 && dagMatchNotB d l2.toNat nr.a1
        else if opc == StepOp.cnfEquivNeg1.toUInt16 then
          l1 == nr.a0 && l2 == nr.a1
        else
          dagMatchNotB d l1.toNat nr.a0 && dagMatchNotB d l2.toNat nr.a1
      | none => false
    | none => false
  | some .cnfXorPos1 | some .cnfXorPos2 | some .cnfXorNeg1 | some .cnfXorNeg2 =>
    let f? := if opc ≤ StepOp.cnfXorPos2.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
    match f? with
    | some f =>
      f != noneId &&
      match dagBinChildren? d f.toNat NodeOp.xor.toUInt16 with
      | some (p, q) =>
        if opc == StepOp.cnfXorPos1.toUInt16 then l1 == p && l2 == q
        else if opc == StepOp.cnfXorPos2.toUInt16 then
          dagMatchNotB d l1.toNat p && dagMatchNotB d l2.toNat q
        else if opc == StepOp.cnfXorNeg1.toUInt16 then
          l2 == q && dagMatchNotB d l1.toNat p
        else
          l1 == p && dagMatchNotB d l2.toNat q
      | none => false
    | none => false
  | some .cnfItePos1 | some .cnfItePos2 | some .cnfItePos3
  | some .cnfIteNeg1 | some .cnfIteNeg2 | some .cnfIteNeg3 =>
    let f? := if opc ≤ StepOp.cnfItePos3.toUInt16 then dagUnwrapNot? d l0.toNat else some l0
    match f? with
    | some f =>
      f != noneId &&
      match d.nodeRec? f.toNat with
      | some nr =>
        if nr.ar == .pooled && nr.op == NodeOp.ite.toUInt16 && nr.a1 == 3 then
          let pool := d.poolForNode f.toNat
          match pool[nr.a0.toNat]?, pool[nr.a0.toNat + 1]?, pool[nr.a0.toNat + 2]? with
          | some c, some t, some e =>
            if opc == StepOp.cnfItePos1.toUInt16 then l2 == t && dagMatchNotB d l1.toNat c
            else if opc == StepOp.cnfItePos2.toUInt16 then l1 == c && l2 == e
            else if opc == StepOp.cnfItePos3.toUInt16 then l1 == t && l2 == e
            else if opc == StepOp.cnfIteNeg1.toUInt16 then
              dagMatchNotB d l1.toNat c && dagMatchNotB d l2.toNat t
            else if opc == StepOp.cnfIteNeg2.toUInt16 then l1 == c && dagMatchNotB d l2.toNat e
            else dagMatchNotB d l1.toNat t && dagMatchNotB d l2.toNat e
          | _, _, _ => false
        else false
      | none => false
    | none => false
  | _ => false

/-- Pooled $n$-ary clausal Tseitin check (`cpc_check_tseitin_nary`) for `cnfAndNeg` / `cnfOrPos`. -/
@[expose] def dagTseitinNaryB (d : DagView) (opc : UInt16) (concl : Nat) : Bool :=
  match d.nodeRec? concl with
  | some cnr =>
    if cnr.ar != .pooled || cnr.op != NodeOp.or.toUInt16 || cnr.a1.toNat < 2 then
      false
    else
      let cpool := d.poolForNode concl
      match cpool[cnr.a0.toNat]? with
      | none => false
      | some l0 =>
        if opc == StepOp.cnfAndNeg.toUInt16 then
          match d.nodeRec? l0.toNat with
          | some anr =>
            if anr.ar != .pooled || anr.op != NodeOp.and.toUInt16 ||
               cnr.a1.toNat != anr.a1.toNat + 1 then false
            else
              let apool := d.poolForNode l0.toNat
              (List.range anr.a1.toNat).all fun k =>
                match apool[anr.a0.toNat + k]?, cpool[cnr.a0.toNat + 1 + k]? with
                | some pk, some lk => dagMatchNotB d lk.toNat pk
                | _, _ => false
          | none => false
        else if opc == StepOp.cnfOrPos.toUInt16 then
          match dagUnwrapNot? d l0.toNat with
          | some o =>
            o != noneId &&
            match d.nodeRec? o.toNat with
            | some onr =>
              if onr.ar != .pooled || onr.op != NodeOp.or.toUInt16 ||
                 cnr.a1.toNat != onr.a1.toNat + 1 then false
              else
                let opool := d.poolForNode o.toNat
                (List.range onr.a1.toNat).all fun k =>
                  match opool[onr.a0.toNat + k]?, cpool[cnr.a0.toNat + 1 + k]? with
                  | some pk, some lk => lk == pk
                  | _, _ => false
            | none => false
          | none => false
        else false
  | none => false

/-- Complete syntactic validity predicate for all 21 Tseitin CNF rules (`0x0040..0x0054`),
including $O(1)$ premise-driven `cnfAndPos` projection and 2-lit / 3-lit / $n$-ary clauses. -/
@[expose] def RawTseitinStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    let opc := step.header.opc
    let concl := step.header.concl
    0x0040 ≤ opc.toNat ∧ opc.toNat ≤ 0x0054 ∧
    ((opc = StepOp.cnfAndPos.toUInt16 ∧
      ∃ (aTid : TermId) (cIdx : Nat),
        premTerms = [aTid] ∧
        (step.args.toList = [UInt32.ofNat cIdx] ∨
          step.args.toList = [aTid, UInt32.ofNat cIdx]) ∧
        match d.nodeRec? aTid.toNat with
        | some anr =>
          anr.op = NodeOp.and.toUInt16 ∧
          ((anr.ar = .inline2 ∧ cIdx < 2 ∧ (if cIdx = 0 then anr.a0 else anr.a1) = concl) ∨
           (anr.ar = .pooled ∧ cIdx < anr.a1.toNat ∧
             (d.poolForNode aTid.toNat)[anr.a0.toNat + cIdx]? = some concl))
        | none => False) ∨
     (∃ cnr : NodeRec,
       d.nodeRec? concl.toNat = some cnr ∧
       cnr.op = NodeOp.or.toUInt16 ∧
       ((cnr.ar = .inline2 ∧
          (dagTseitin2LitB d opc cnr.a0 cnr.a1 = true ∨
           ∃ rnr : NodeRec,
             d.nodeRec? cnr.a1.toNat = some rnr ∧
             rnr.ar = .inline2 ∧ rnr.op = NodeOp.or.toUInt16 ∧
             dagTseitin3LitB d opc cnr.a0 rnr.a0 rnr.a1 = true)) ∨
        (cnr.ar = .pooled ∧
          let cp := d.poolForNode concl.toNat
          (cnr.a1 = 2 ∧ ∃ l0 l1,
            cp[cnr.a0.toNat]? = some l0 ∧ cp[cnr.a0.toNat + 1]? = some l1 ∧
            dagTseitin2LitB d opc l0 l1 = true) ∨
          (cnr.a1 = 3 ∧ ∃ l0 l1 l2,
            cp[cnr.a0.toNat]? = some l0 ∧ cp[cnr.a0.toNat + 1]? = some l1 ∧
            cp[cnr.a0.toNat + 2]? = some l2 ∧
            dagTseitin3LitB d opc l0 l1 l2 = true) ∨
          dagTseitinNaryB d opc concl.toNat = true))))

/-! ## 2. Pure `DagView` Algebraic Datatype & Quantifier Substitution Predicates -/

/-- Return constructor symbol of `tid` if `tid` is a 0-ary `symRef` or $k$-ary `symApp`
constructor term declared in `PROB.SYM` (`cpc_dt_term_ctor`). -/
@[expose] def dagDtTermCtor? (d : DagView) (tid : Nat) : Option UInt32 :=
  match d.nodeRec? tid with
  | none => none
  | some nr =>
    let csym? : Option UInt32 :=
      if nr.ar == .symRef && nr.op == NodeOp.symRef.toUInt16 && nr.a1 == 0 then
        some nr.a0
      else if nr.ar == .symApp && nr.op == NodeOp.symApp.toUInt16 && 2 ≤ nr.a1.toNat then
        (d.poolForNode tid)[nr.a0.toNat]?
      else none
    match csym? with
    | none => none
    | some csym =>
      if h : csym.toNat < d.prob.syms.size then
        if d.prob.syms[csym.toNat].kind == .ctorSym then some csym else none
      else none

/-- `PROB.DT` constructor lookup relation (`cpc_dt_find_ctor` returning `selPos1 > 0`). -/
@[expose] def RawDtCtorFound (p : Prob) (sortId ctorSym : UInt32) (selWordOff : Nat)
    (cw : DtCtorWire) : Prop :=
  ∃ dts : Array DtDeclWire,
    decodeDtTable? p.dt = some dts ∧
    ∃ dw ∈ dts.toList,
      dw.sortId = sortId ∧
      cw ∈ dw.ctors.toList ∧
      cw.ctorSym = ctorSym ∧
      2 ≤ selWordOff ∧
      selWordOff + cw.selSyms.size ≤ p.dt.size ∧
      p.dt[selWordOff - 1]? = some (UInt32.ofNat cw.selSyms.size) ∧
      ∀ j < cw.selSyms.size, p.dt[selWordOff + j]? = cw.selSyms[j]?

/-- `PROB.DT` constructor-pair membership (`cpc_dt_find_pair == 1`). -/
@[expose] def RawDtPairFound (p : Prob) (sortId c1 c2 : UInt32) : Prop :=
  ∃ dts : Array DtDeclWire,
    decodeDtTable? p.dt = some dts ∧
    ∃ dw ∈ dts.toList,
      dw.sortId = sortId ∧
      (∃ cw1 ∈ dw.ctors.toList, cw1.ctorSym = c1) ∧
      (∃ cw2 ∈ dw.ctors.toList, cw2.ctorSym = c2)

/-- Syntactic validity of `dtSplit` / `dtTesterSplit` (`0x00D0`, `0x00D7`). -/
@[expose] def DagDtSplitOk (d : DagView) (concl : Nat) : Prop :=
  ∃ (dts : Array DtDeclWire) (dw : DtDeclWire) (xTid : UInt32) (xnr : NodeRec)
    (lits : List UInt32),
    decodeDtTable? d.prob.dt = some dts ∧
    dw ∈ dts.toList ∧
    d.nodeRec? xTid.toNat = some xnr ∧
    dw.sortId = xnr.sortId ∧
    lits.length = dw.ctors.size ∧
    ((dw.ctors.size = 1 ∧ lits = [UInt32.ofNat concl]) ∨
     (∃ cnr : NodeRec, d.nodeRec? concl = some cnr ∧ cnr.op = NodeOp.or.toUInt16 ∧
       ((cnr.ar = .inline2 ∧ dw.ctors.size = 2 ∧ lits = [cnr.a0, cnr.a1]) ∨
        (cnr.ar = .pooled ∧ 2 ≤ cnr.a1.toNat ∧ dw.ctors.size = cnr.a1.toNat ∧
          lits = (List.range cnr.a1.toNat).filterMap fun k =>
            (d.poolForNode concl)[cnr.a0.toNat + k]?)))) ∧
    ∀ c (hc : c < dw.ctors.size),
      ∃ (lc : UInt32) (lnr : NodeRec),
        lits[c]? = some lc ∧
        d.nodeRec? lc.toNat = some lnr ∧
        lnr.ar = .inline2 ∧ lnr.op = NodeOp.dtTester.toUInt16 ∧
        lnr.a0 = (dw.ctors[c]'hc).ctorSym ∧ lnr.a1 = xTid

/-- Syntactic validity of `dtClash`, `dtInjective`, `dtCollapseSelector`, `dtCollapseTester`,
and `dtConsEq` (`0x00D1..0x00D4`, `0x00D8`). -/
@[expose] def DagDtCoreOk (d : DagView) (opc : UInt16) (concl : Nat) : Prop :=
  match StepOp.ofUInt16? opc with
  | some .dtClash =>
    ∃ (eqTid c1 c2 : UInt32) (enr nr1 : NodeRec) (dtId : Nat),
      dagUnwrapNot? d concl = some eqTid ∧ eqTid ≠ noneId ∧
      d.nodeRec? eqTid.toNat = some enr ∧
      enr.ar = .inline2 ∧ enr.op = NodeOp.eq.toUInt16 ∧
      d.nodeSortExt enr.a0.toNat = .dt dtId ∧
      d.nodeRec? enr.a0.toNat = some nr1 ∧
      dagDtTermCtor? d enr.a0.toNat = some c1 ∧
      dagDtTermCtor? d enr.a1.toNat = some c2 ∧
      c1 ≠ c2 ∧
      RawDtPairFound d.prob nr1.sortId c1 c2
  | some .dtInjective =>
    ∃ (l0 l1 eqTop csym : UInt32) (tnr anr r1 r2 : NodeRec) (dtId selOff k : Nat)
      (cw : DtCtorWire),
      dagBinChildren? d concl NodeOp.or.toUInt16 = some (l0, l1) ∧
      dagUnwrapNot? d l0.toNat = some eqTop ∧ eqTop ≠ noneId ∧
      d.nodeRec? eqTop.toNat = some tnr ∧
      d.nodeRec? l1.toNat = some anr ∧
      tnr.ar = .inline2 ∧ tnr.op = NodeOp.eq.toUInt16 ∧
      anr.ar = .inline2 ∧ anr.op = NodeOp.eq.toUInt16 ∧
      d.nodeSortExt tnr.a0.toNat = .dt dtId ∧
      d.nodeRec? tnr.a0.toNat = some r1 ∧
      d.nodeRec? tnr.a1.toNat = some r2 ∧
      r1.ar = .symApp ∧ r1.op = NodeOp.symApp.toUInt16 ∧
      r2.ar = .symApp ∧ r2.op = NodeOp.symApp.toUInt16 ∧
      r1.a1 = r2.a1 ∧ 2 ≤ r1.a1.toNat ∧
      (d.poolForNode tnr.a0.toNat)[r1.a0.toNat]? = some csym ∧
      (d.poolForNode tnr.a1.toNat)[r2.a0.toNat]? = some csym ∧
      RawDtCtorFound d.prob r1.sortId csym selOff cw ∧
      1 ≤ k ∧ k < r1.a1.toNat ∧
      (d.poolForNode tnr.a0.toNat)[r1.a0.toNat + k]? = some anr.a0 ∧
      (d.poolForNode tnr.a1.toNat)[r2.a0.toNat + k]? = some anr.a1
  | some .dtCollapseSelector =>
    ∃ (enr lnr anr : NodeRec) (selSym appTid csym : UInt32) (dtId selOff j : Nat)
      (cw : DtCtorWire),
      d.nodeRec? concl = some enr ∧
      enr.ar = .inline2 ∧ enr.op = NodeOp.eq.toUInt16 ∧
      d.nodeRec? enr.a0.toNat = some lnr ∧
      lnr.ar = .symApp ∧ lnr.op = NodeOp.symApp.toUInt16 ∧ lnr.a1 = 2 ∧
      (d.poolForNode enr.a0.toNat)[lnr.a0.toNat]? = some selSym ∧
      (d.poolForNode enr.a0.toNat)[lnr.a0.toNat + 1]? = some appTid ∧
      d.nodeRec? appTid.toNat = some anr ∧
      anr.ar = .symApp ∧ anr.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ anr.a1.toNat ∧
      d.nodeSortExt appTid.toNat = .dt dtId ∧
      (d.poolForNode appTid.toNat)[anr.a0.toNat]? = some csym ∧
      RawDtCtorFound d.prob anr.sortId csym selOff cw ∧
      j < cw.selSyms.size ∧ j + 1 < anr.a1.toNat ∧
      cw.selSyms[j]? = some selSym ∧
      (d.poolForNode appTid.toNat)[anr.a0.toNat + 1 + j]? = some enr.a1
  | some .dtCollapseTester =>
    ∃ (isNeg : Bool) (testTid gotC : UInt32) (tnr anr : NodeRec) (dtId : Nat),
      ((isNeg = false ∧ testTid = UInt32.ofNat concl) ∨
       (isNeg = true ∧ dagUnwrapNot? d concl = some testTid ∧ testTid ≠ noneId)) ∧
      d.nodeRec? testTid.toNat = some tnr ∧
      tnr.ar = .inline2 ∧ tnr.op = NodeOp.dtTester.toUInt16 ∧
      d.nodeSortExt tnr.a1.toNat = .dt dtId ∧
      d.nodeRec? tnr.a1.toNat = some anr ∧
      dagDtTermCtor? d tnr.a1.toNat = some gotC ∧
      if isNeg then
        tnr.a0 ≠ gotC ∧ RawDtPairFound d.prob anr.sortId tnr.a0 gotC
      else
        tnr.a0 = gotC ∧ ∃ selOff cw, RawDtCtorFound d.prob anr.sortId tnr.a0 selOff cw
  | some .dtConsEq =>
    ∃ (l0 l1 testTid : UInt32) (tnr enr xnr rnr : NodeRec) (selOff : Nat) (cw : DtCtorWire),
      dagBinChildren? d concl NodeOp.or.toUInt16 = some (l0, l1) ∧
      dagUnwrapNot? d l0.toNat = some testTid ∧ testTid ≠ noneId ∧
      d.nodeRec? testTid.toNat = some tnr ∧
      tnr.ar = .inline2 ∧ tnr.op = NodeOp.dtTester.toUInt16 ∧
      d.nodeRec? l1.toNat = some enr ∧
      enr.ar = .inline2 ∧ enr.op = NodeOp.eq.toUInt16 ∧ enr.a0 = tnr.a1 ∧
      d.nodeRec? tnr.a1.toNat = some xnr ∧
      RawDtCtorFound d.prob xnr.sortId tnr.a0 selOff cw ∧
      d.nodeRec? enr.a1.toNat = some rnr ∧
      ((cw.selSyms.size = 0 ∧
          rnr.ar = .symRef ∧ rnr.op = NodeOp.symRef.toUInt16 ∧
          rnr.a0 = tnr.a0 ∧ rnr.a1 = 0) ∨
       (0 < cw.selSyms.size ∧
          rnr.ar = .symApp ∧ rnr.op = NodeOp.symApp.toUInt16 ∧
          rnr.a1.toNat = cw.selSyms.size + 1 ∧
          (d.poolForNode enr.a1.toNat)[rnr.a0.toNat]? = some tnr.a0 ∧
          ∀ j < cw.selSyms.size,
            ∃ (argJ : UInt32) (jnr : NodeRec),
              (d.poolForNode enr.a1.toNat)[rnr.a0.toNat + 1 + j]? = some argJ ∧
              d.nodeRec? argJ.toNat = some jnr ∧
              jnr.ar = .symApp ∧ jnr.op = NodeOp.symApp.toUInt16 ∧ jnr.a1 = 2 ∧
              (d.poolForNode argJ.toNat)[jnr.a0.toNat]? = cw.selSyms[j]? ∧
              (d.poolForNode argJ.toNat)[jnr.a0.toNat + 1]? = some tnr.a1))
  | _ => False

/-- Direct constructor-argument step relation (`subTid` is a constructor argument of `parTid`). -/
@[expose] def DagDtDirectSub (d : DagView) (subTid parTid : UInt32) : Prop :=
  ∃ (pnr : NodeRec) (dtSub dtPar selOff k : Nat) (csym : UInt32) (cw : DtCtorWire),
    subTid.toNat < d.nNodes ∧ parTid.toNat < d.nNodes ∧
    d.nodeSortExt subTid.toNat = .dt dtSub ∧
    d.nodeSortExt parTid.toNat = .dt dtPar ∧
    d.nodeRec? parTid.toNat = some pnr ∧
    pnr.ar = .symApp ∧ pnr.op = NodeOp.symApp.toUInt16 ∧ 2 ≤ pnr.a1.toNat ∧
    (d.poolForNode parTid.toNat)[pnr.a0.toNat]? = some csym ∧
    RawDtCtorFound d.prob pnr.sortId csym selOff cw ∧
    1 ≤ k ∧ k < pnr.a1.toNat ∧
    (d.poolForNode parTid.toNat)[pnr.a0.toNat + k]? = some subTid

/-- Syntactic validity of `dtCycle` (`0x00D6`): non-empty constructor-argument chain from `a0` to
`a1` refuting `a0 = a1`. -/
@[expose] def DagDtCycleOk (d : DagView) (step : StepRec) (concl : Nat) : Prop :=
  ∃ (eqTid : UInt32) (enr : NodeRec),
    dagUnwrapNot? d concl = some eqTid ∧ eqTid ≠ noneId ∧
    d.nodeRec? eqTid.toNat = some enr ∧
    enr.ar = .inline2 ∧ enr.op = NodeOp.eq.toUInt16 ∧
    2 ≤ step.args.size ∧
    step.args[0]? = some enr.a0 ∧
    step.args[step.args.size - 1]? = some enr.a1 ∧
    ∀ r, r + 1 < step.args.size →
      ∃ subTid parTid,
        step.args[r]? = some subTid ∧
        step.args[r + 1]? = some parTid ∧
        DagDtDirectSub d subTid parTid

/-- Inductive closed-term predicate (`cpc_term_is_closed == 1`): node `tid` contains no `.varSym`
leaves and no `forallOp` / `existsOp` binders anywhere in its sub-DAG. -/
inductive DagTermIsClosed (d : DagView) : Nat → Prop where
  | mk {tid : Nat} {nr : NodeRec}
      (hLt : tid < d.nNodes)
      (hRec : d.nodeRec? tid = some nr)
      (hNotVar : dagIsVarSymNodeB d tid = false)
      (hNotForall : nr.op ≠ NodeOp.forallOp.toUInt16)
      (hNotExists : nr.op ≠ NodeOp.existsOp.toUInt16)
      (hInline1 : nr.ar = .inline1 → DagTermIsClosed d nr.a0.toNat)
      (hTester : nr.ar = .inline2 → nr.op = NodeOp.dtTester.toUInt16 →
        DagTermIsClosed d nr.a1.toNat)
      (hInline2A0 : nr.ar = .inline2 → nr.op ≠ NodeOp.dtTester.toUInt16 →
        DagTermIsClosed d nr.a0.toNat)
      (hInline2A1 : nr.ar = .inline2 → nr.op ≠ NodeOp.dtTester.toUInt16 →
        DagTermIsClosed d nr.a1.toNat)
      (hSymApp : nr.ar = .symApp →
        ∀ k, 1 ≤ k → k < nr.a1.toNat →
          ∀ c, (d.poolForNode tid)[nr.a0.toNat + k]? = some c →
            DagTermIsClosed d c.toNat)
      (hPooled : nr.ar = .pooled →
        let startK := if nr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
        ∀ k, startK ≤ k → k < nr.a1.toNat →
          ∀ c, (d.poolForNode tid)[nr.a0.toNat + k]? = some c →
            DagTermIsClosed d c.toNat) :
      DagTermIsClosed d tid

/-- Lookup bound variable `symId` in simultaneous substitution list `bvars : List (Nat × Nat)`
(`(varSymId, targetTid)` pairs with pairwise-distinct `varSymId`s). -/
@[expose] def substLookup? (bvars : List (Nat × Nat)) (symId : Nat) : Option Nat :=
  (bvars.find? fun p => p.1 == symId).map Prod.snd

/-- Inductive simultaneous-substitution congruence relation (`cpc_check_subst_iter == 1`):
`w` is syntactically equal to `u[bvars]`, with zero nested quantifier binders traversed. -/
inductive DagSubstRel (d : DagView) (bvars : List (Nat × Nat)) : Nat → Nat → Prop where
  | varBound {u w : Nat} {unr : NodeRec}
      (huLt : u < d.nNodes) (hwLt : w < d.nNodes)
      (huRec : d.nodeRec? u = some unr)
      (hVar : dagIsVarSymNodeB d u = true)
      (hBound : substLookup? bvars unr.a0.toNat = some w) :
      DagSubstRel d bvars u w
  | varFree {u : Nat} {unr : NodeRec}
      (huLt : u < d.nNodes)
      (huRec : d.nodeRec? u = some unr)
      (hVar : dagIsVarSymNodeB d u = true)
      (hFree : substLookup? bvars unr.a0.toNat = none) :
      DagSubstRel d bvars u u
  | leafSame {u : Nat} {unr : NodeRec}
      (huLt : u < d.nNodes)
      (huRec : d.nodeRec? u = some unr)
      (hNotVar : dagIsVarSymNodeB d u = false)
      (hAr : unr.ar = .symRef ∨ unr.ar = .inline0 ∨ unr.ar = .literal) :
      DagSubstRel d bvars u u
  | inline1 {u w : Nat} {unr wnr : NodeRec}
      (huLt : u < d.nNodes) (hwLt : w < d.nNodes)
      (huRec : d.nodeRec? u = some unr) (hwRec : d.nodeRec? w = some wnr)
      (hNotVar : dagIsVarSymNodeB d u = false)
      (hAr : unr.ar = .inline1) (hwAr : wnr.ar = .inline1)
      (hOp : wnr.op = unr.op) (hSort : d.nodeSortExt w = d.nodeSortExt u)
      (hA1 : unr.a1 = wnr.a1)
      (hChild : DagSubstRel d bvars unr.a0.toNat wnr.a0.toNat) :
      DagSubstRel d bvars u w
  | dtTester {u w : Nat} {unr wnr : NodeRec}
      (huLt : u < d.nNodes) (hwLt : w < d.nNodes)
      (huRec : d.nodeRec? u = some unr) (hwRec : d.nodeRec? w = some wnr)
      (hNotVar : dagIsVarSymNodeB d u = false)
      (hAr : unr.ar = .inline2) (hwAr : wnr.ar = .inline2)
      (hTester : unr.op = NodeOp.dtTester.toUInt16) (hOp : wnr.op = unr.op)
      (hSort : d.nodeSortExt w = d.nodeSortExt u)
      (hCtor : unr.a0 = wnr.a0)
      (hScrut : DagSubstRel d bvars unr.a1.toNat wnr.a1.toNat) :
      DagSubstRel d bvars u w
  | inline2 {u w : Nat} {unr wnr : NodeRec}
      (huLt : u < d.nNodes) (hwLt : w < d.nNodes)
      (huRec : d.nodeRec? u = some unr) (hwRec : d.nodeRec? w = some wnr)
      (hNotVar : dagIsVarSymNodeB d u = false)
      (hAr : unr.ar = .inline2) (hwAr : wnr.ar = .inline2)
      (hNotTester : unr.op ≠ NodeOp.dtTester.toUInt16) (hOp : wnr.op = unr.op)
      (hSort : d.nodeSortExt w = d.nodeSortExt u)
      (hC0 : DagSubstRel d bvars unr.a0.toNat wnr.a0.toNat)
      (hC1 : DagSubstRel d bvars unr.a1.toNat wnr.a1.toNat) :
      DagSubstRel d bvars u w
  | symApp {u w : Nat} {unr wnr : NodeRec}
      (huLt : u < d.nNodes) (hwLt : w < d.nNodes)
      (huRec : d.nodeRec? u = some unr) (hwRec : d.nodeRec? w = some wnr)
      (hNotVar : dagIsVarSymNodeB d u = false)
      (hAr : unr.ar = .symApp) (hwAr : wnr.ar = .symApp)
      (hOp : wnr.op = unr.op) (hSort : d.nodeSortExt w = d.nodeSortExt u)
      (hA1 : unr.a1 = wnr.a1) (hGe2 : 2 ≤ unr.a1.toNat)
      (hSym : (d.poolForNode u)[unr.a0.toNat]? = (d.poolForNode w)[wnr.a0.toNat]?)
      (hBounds : ∀ k, 1 ≤ k → k < unr.a1.toNat →
        ((d.poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧
        ((d.poolForNode w)[wnr.a0.toNat + k]?).isSome = true)
      (hArgs : ∀ k, 1 ≤ k → k < unr.a1.toNat →
        ∀ cu cw,
          (d.poolForNode u)[unr.a0.toNat + k]? = some cu →
          (d.poolForNode w)[wnr.a0.toNat + k]? = some cw →
          DagSubstRel d bvars cu.toNat cw.toNat) :
      DagSubstRel d bvars u w
  | pooled {u w : Nat} {unr wnr : NodeRec}
      (huLt : u < d.nNodes) (hwLt : w < d.nNodes)
      (huRec : d.nodeRec? u = some unr) (hwRec : d.nodeRec? w = some wnr)
      (hNotVar : dagIsVarSymNodeB d u = false)
      (hAr : unr.ar = .pooled) (hwAr : wnr.ar = .pooled)
      (hNotForall : unr.op ≠ NodeOp.forallOp.toUInt16)
      (hNotExists : unr.op ≠ NodeOp.existsOp.toUInt16)
      (hOp : wnr.op = unr.op) (hSort : d.nodeSortExt w = d.nodeSortExt u)
      (hA1 : unr.a1 = wnr.a1)
      (hUpdSym : unr.op = NodeOp.dtUpdater.toUInt16 →
        (d.poolForNode u)[unr.a0.toNat]? = (d.poolForNode w)[wnr.a0.toNat]?)
      (hBounds :
        let startK := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
        ∀ k, startK ≤ k → k < unr.a1.toNat →
          ((d.poolForNode u)[unr.a0.toNat + k]?).isSome = true ∧
          ((d.poolForNode w)[wnr.a0.toNat + k]?).isSome = true)
      (hChildren :
        let startK := if unr.op == NodeOp.dtUpdater.toUInt16 then 1 else 0
        ∀ k, startK ≤ k → k < unr.a1.toNat →
          ∀ cu cw,
            (d.poolForNode u)[unr.a0.toNat + k]? = some cu →
            (d.poolForNode w)[wnr.a0.toNat + k]? = some cw →
            DagSubstRel d bvars cu.toNat cw.toNat) :
      DagSubstRel d bvars u w

/-- Full binder + closed-target + `DagSubstRel` contract established by
`cpc_check_subst_iter == 1` on quantifier node `qTid` (`forallOp` or `existsOp`), instance node
`instTid`, and target argument list `targs`. -/
@[expose] def DagQuantSubstOk (d : DagView) (qTid instTid : Nat) (targs : List UInt32) : Prop :=
  ∃ (qnr : NodeRec) (bodyTid : UInt32) (bvars : List (Nat × Nat)),
    qTid < d.nNodes ∧ instTid < d.nNodes ∧
    d.nodeRec? qTid = some qnr ∧
    qnr.ar = .pooled ∧ 2 ≤ qnr.a1.toNat ∧
    let nv := qnr.a1.toNat - 1
    targs.length = nv ∧
    bvars.length = nv ∧
    (bvars.map Prod.fst).Nodup ∧
    (d.poolForNode qTid)[qnr.a0.toNat + nv]? = some bodyTid ∧
    (∀ k, k < nv →
      ∃ (vtid : UInt32) (vnr : NodeRec),
        (d.poolForNode qTid)[qnr.a0.toNat + k]? = some vtid ∧
        d.nodeRec? vtid.toNat = some vnr ∧
        dagIsVarSymNodeB d vtid.toNat = true ∧
        let tk := (targs.getD k 0).toNat
        bvars.getD k (0, 0) = (vnr.a0.toNat, tk) ∧
        tk < d.nNodes ∧
        d.nodeSortExt tk = d.nodeSortExt vtid.toNat ∧
        DagTermIsClosed d tk) ∧
    DagSubstRel d bvars bodyTid.toNat instTid

/-- Complete syntactic validity predicate for all 8 DT rules (`0x00D0..0x00D8`) and 3 quantifier /
Skolem rules (`0x00C0..0x00C2`) verified by `cpc_check_dt_quant`. -/
@[expose] def RawDtQuantStepOk : RawStepRulePred :=
  fun p c step premTerms =>
    let d : DagView := ⟨p, c⟩
    let opc := step.header.opc
    let concl := step.header.concl.toNat
    ((opc = StepOp.dtSplit.toUInt16 ∨ opc = StepOp.dtTesterSplit.toUInt16) ∧
      DagDtSplitOk d concl) ∨
    ((opc = StepOp.dtClash.toUInt16 ∨ opc = StepOp.dtInjective.toUInt16 ∨
      opc = StepOp.dtCollapseSelector.toUInt16 ∨ opc = StepOp.dtCollapseTester.toUInt16 ∨
      opc = StepOp.dtConsEq.toUInt16) ∧
      DagDtCoreOk d opc concl) ∨
    (opc = StepOp.dtCycle.toUInt16 ∧ DagDtCycleOk d step concl) ∨
    (opc = StepOp.instantiate.toUInt16 ∧
      ((∃ (qTid : TermId) (qnr : NodeRec) (targs : List UInt32),
          premTerms = [qTid] ∧
          d.nodeRec? qTid.toNat = some qnr ∧
          qnr.ar = .pooled ∧ qnr.op = NodeOp.forallOp.toUInt16 ∧ 2 ≤ qnr.a1.toNat ∧
          (step.args.toList = targs ∨ step.args.toList = qTid :: targs) ∧
          DagQuantSubstOk d qTid.toNat concl targs) ∨
       (premTerms = [] ∧
        ∃ (l0 l1 qTid : UInt32) (qnr : NodeRec) (targs : List UInt32),
          dagBinChildren? d concl NodeOp.or.toUInt16 = some (l0, l1) ∧
          dagUnwrapNot? d l0.toNat = some qTid ∧ qTid ≠ noneId ∧
          d.nodeRec? qTid.toNat = some qnr ∧
          qnr.ar = .pooled ∧ qnr.op = NodeOp.forallOp.toUInt16 ∧ 2 ≤ qnr.a1.toNat ∧
          step.args.toList = qTid :: targs ∧
          DagQuantSubstOk d qTid.toNat l1.toNat targs))) ∨
    ((opc = StepOp.skolemize.toUInt16 ∨ opc = StepOp.skolemIntro.toUInt16) ∧
      premTerms = [] ∧
      ∃ (l0 qTid instTid : UInt32) (qnr : NodeRec) (targs : List UInt32),
        dagBinChildren? d concl NodeOp.or.toUInt16 = some (l0, qTid) ∧
        dagUnwrapNot? d l0.toNat = some instTid ∧ instTid ≠ noneId ∧
        d.nodeRec? qTid.toNat = some qnr ∧
        qnr.ar = .pooled ∧ qnr.op = NodeOp.existsOp.toUInt16 ∧ 2 ≤ qnr.a1.toNat ∧
        step.args.toList = qTid :: targs ∧
        DagQuantSubstOk d qTid.toNat instTid.toNat targs)

/-! ## 3. FrameCalc `Spec` Contracts for All 19 Functions in `Cpc.CheckCore.Src.Rules` -/

@[expose] def cpcNodeIsVarSymSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      nid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if dagIsVarSymNodeB ⟨p, c⟩ nid.toNat then 1#64 else 0#64, ()) m

@[expose] def cpcNodePoolBaseSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, nid, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (R : Mem 64 → Prop),
      RawDagFramed true in0Ptr in0 certPtr cert ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (rawLocalPoolBase (decide ((probHdrAt in0).toWire.nNodes.toNat ≤ nid.toNat))
           in0Ptr certPtr in0 cert, ()) m

@[expose] def cpcUnwrapNotSpec : Spec [i64, i64, i32] [i32] :=
  fun (in0Ptr, certPtr, tid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (match dagUnwrapNot? ⟨p, c⟩ tid.toNat with
         | some a => a.toBitVec
         | none => 0xFFFFFFFF#32, ()) m

@[expose] def cpcMatchNotSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, inner, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if dagMatchNotB ⟨p, c⟩ tid.toNat (UInt32.ofBitVec inner) then 1#64 else 0#64, ()) m

@[expose] def cpcChildInOpSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, parentTid, wantOp, childTid, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      parentTid.toNat < p.nodes.size + c.nodesX.size ∧
      wantOp.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (if dagChildInOpB ⟨p, c⟩ parentTid.toNat (UInt16.ofNat wantOp.toNat)
              (UInt32.ofBitVec childTid) then 1#64 else 0#64, ()) m

@[expose] def cpcBinChildrenSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, tid, wantOp, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      wantOp.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (match dagBinChildren? ⟨p, c⟩ tid.toNat (UInt16.ofNat wantOp.toNat) with
         | some (c0, c1) =>
           BitVec.setWidth 64 c0.toBitVec ||| (BitVec.setWidth 64 c1.toBitVec <<< 32)
         | none => 0xFFFFFFFFFFFFFFFF#64, ()) m

@[expose] def cpcCheckTseitin2LitSpec : Spec [i64, i64, i32, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, opc, l0, l1, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      l0.toNat < p.nodes.size + c.nodesX.size ∧
      l1.toNat < p.nodes.size + c.nodesX.size ∧
      opc.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          dagTseitin2LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
            (UInt32.ofBitVec l0) (UInt32.ofBitVec l1) = true) →
        Q (r, ()) m

@[expose] def cpcCheckTseitin3LitSpec : Spec [i64, i64, i32, i32, i64] [i64] :=
  fun (in0Ptr, certPtr, opc, l0, l12, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      let l1 := BitVec.setWidth 32 l12
      let l2 := BitVec.setWidth 32 (l12 >>> 32)
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      l0.toNat < p.nodes.size + c.nodesX.size ∧
      l1.toNat < p.nodes.size + c.nodesX.size ∧
      l2.toNat < p.nodes.size + c.nodesX.size ∧
      opc.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          dagTseitin3LitB ⟨p, c⟩ (UInt16.ofNat opc.toNat)
            (UInt32.ofBitVec l0) (UInt32.ofBitVec l1) (UInt32.ofBitVec l2) = true) →
        Q (r, ()) m

@[expose] def cpcCheckTseitinNarySpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, opc, concl, ()) m Q _ =>
    ∃ (wfMode : WfMode) (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx wfMode in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      concl.toNat < p.nodes.size + c.nodesX.size ∧
      opc.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          dagTseitinNaryB ⟨p, c⟩ (UInt16.ofNat opc.toNat) concl.toNat = true) →
        Q (r, ()) m

@[expose] def cpcCheckTseitinSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepBase, pos, ()) m Q _ =>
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
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → RawTseitinStepOk p c s premTerms) →
        Q (r, ()) m

@[expose] def cpcDtFindCtorSpec : Spec [i64, i32, i32] [i64] :=
  fun (in0Ptr, sortId, ctorSym, ()) m Q _ =>
    ∃ (in0 : List UInt8) (p : Prob) (rom : List UInt8) (R : Mem 64 → Prop),
      RawProbFramed in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      splitIn0 in0 = some (p, rom) ∧
      Wire.DtDeclsWf p ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r ≠ 0#64 →
          1 ≤ r.toNat ∧
          ∃ cw : DtCtorWire,
            RawDtCtorFound p (UInt32.ofBitVec sortId) (UInt32.ofBitVec ctorSym)
              (r.toNat - 1) cw) →
        Q (r, ()) m

@[expose] def cpcDtFindPairSpec : Spec [i64, i32, i32, i32] [i64] :=
  fun (in0Ptr, sortId, c1, c2, ()) m Q _ =>
    ∃ (in0 : List UInt8) (p : Prob) (rom : List UInt8) (R : Mem 64 → Prop),
      RawProbFramed in0 ∧
      in0Ptr.toNat + in0.length < 2 ^ 64 ∧
      splitIn0 in0 = some (p, rom) ∧
      Wire.DtDeclsWf p ∧
      (bytes in0Ptr in0 ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 →
          RawDtPairFound p (UInt32.ofBitVec sortId) (UInt32.ofBitVec c1) (UInt32.ofBitVec c2)) →
        Q (r, ()) m

@[expose] def cpcDtTermCtorSpec : Spec [i64, i64, i32] [i32] :=
  fun (in0Ptr, certPtr, tid, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      tid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      Q (match dagDtTermCtor? ⟨p, c⟩ tid.toNat with
         | some csym => csym.toBitVec
         | none => 0xFFFFFFFF#32, ()) m

@[expose] def cpcCheckDtSplitSpec : Spec [i64, i64, i32] [i64] :=
  fun (in0Ptr, certPtr, concl, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      concl.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → DagDtSplitOk ⟨p, c⟩ concl.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckDtCoreSpec : Spec [i64, i64, i32, i32] [i64] :=
  fun (in0Ptr, certPtr, opc, concl, ()) m Q _ =>
    ∃ (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (R : Mem 64 → Prop),
      RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      concl.toNat < p.nodes.size + c.nodesX.size ∧
      opc.toNat < 2 ^ 16 ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆ R) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → DagDtCoreOk ⟨p, c⟩ (UInt16.ofNat opc.toNat) concl.toNat) →
        Q (r, ()) m

@[expose] def cpcCheckDtCycleSpec : Spec [i64, i64, i64, i32] [i64] :=
  fun (workPtr, stepBase, pos, concl, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      concl = s.header.concl.toBitVec ∧
      RawStepRuleActiveCtx .fullDtQuant in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ r : BitVec 64,
        (r = 0#64 ∨ r = 1#64) →
        (r = 1#64 → DagDtCycleOk ⟨p, c⟩ s concl.toNat) →
        Q (r, ()) m

@[expose] def cpcTermIsClosedSpec : Spec [i64, i32] [i64] :=
  fun (workPtr, rootTid, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      rootTid.toNat < p.nodes.size + c.nodesX.size ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → DagTermIsClosed ⟨p, c⟩ rootTid.toNat) →
        Q (r, ()) m'

@[expose] def cpcCheckSubstIterSpec : Spec [i64, i32, i32, i64, i64] [i64] :=
  fun (workPtr, qTid, instTid, stepBase, targsIdx, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (ws : CpcWork)
      (qnr : NodeRec) (targs : List UInt32) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      let stepWordOff := c.header.layout.stepOff / 4
      let nv := qnr.a1.toNat - 1
      RawDagCtx .fullDtQuant in0Ptr certPtr in0 cert p rom c allSorts allSyms allNodes ∧
      workPtr.toNat + workLen.toNat < 2 ^ 64 ∧
      wl.totalBytes ≤ workLen.toNat ∧
      ws.state = mkExpectedCpcState in0Ptr in0Len certPtr certLen workPtr workLen
        p c ws.state.cur_depth ∧
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      qTid.toNat < p.nodes.size + c.nodesX.size ∧
      instTid.toNat < p.nodes.size + c.nodesX.size ∧
      ({ prob := p, cert := c } : DagView).nodeRec? qTid.toNat = some qnr ∧
      qnr.ar = .pooled ∧
      (qnr.op = NodeOp.forallOp.toUInt16 ∨ qnr.op = NodeOp.existsOp.toUInt16) ∧
      2 ≤ qnr.a1.toNat ∧
      4 * (stepWordOff + targsIdx.toNat + nv) ≤ cert.length ∧
      targs = ((List.range nv).map fun k =>
        UInt32.ofNat (u32AtBytes cert (stepWordOff + targsIdx.toNat + k))) ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → DagQuantSubstOk ⟨p, c⟩ qTid.toNat instTid.toNat targs) →
        Q (r, ()) m'

@[expose] def cpcCheckDtQuantSpec : Spec [i64, i64, i64] [i64] :=
  fun (workPtr, stepBase, pos, ()) m Q _ =>
    ∃ (in0Ptr in0Len certPtr certLen workLen : BitVec 64)
      (in0 cert : List UInt8) (p : Prob) (rom : List UInt8) (c : Cert)
      (allSorts : Array SmtSort) (allSyms : Array (SymKind × FunSig))
      (allNodes : Array ValidNodeInfo) (stepIdx : Nat)
      (ws : CpcWork) (s : StepRec) (premTerms : List TermId) (F : Mem 64 → Prop),
      let wl := computeWorkLayout p.header.nNodes.toNat c.header
      stepBase = certPtr + BitVec.ofNat 64 c.header.layout.stepOff ∧
      RawStepRuleActiveCtx .fullDtQuant in0Ptr in0Len certPtr certLen workPtr workLen
        in0 cert p rom c allSorts allSyms allNodes stepIdx pos.toNat ws s premTerms ∧
      (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
        CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m ∧
      ∀ (r : BitVec 64) (m' : Mem 64),
        (r = 0#64 ∨ r = 1#64) →
        (bytes in0Ptr in0 ⋆ bytes certPtr cert ⋆
          CpcWork.At workPtr wl (workLen.toNat - wl.scratchOff) ws ⋆ F) m' →
        (r = 1#64 → RawDtQuantStepOk p c s premTerms) →
        Q (r, ()) m'

/-- 19-row specification table aligned 1-to-1 with `cpc_rules_fns`. -/
@[expose] def rulesSpecs : List SpecEntry :=
  [ ⟨"cpc_node_is_var_sym", [i64, i64, i32], [i64], cpcNodeIsVarSymSpec, true⟩
  , ⟨"cpc_node_pool_base", [i64, i64, i32], [i64], cpcNodePoolBaseSpec, true⟩
  , ⟨"cpc_unwrap_not", [i64, i64, i32], [i32], cpcUnwrapNotSpec, true⟩
  , ⟨"cpc_match_not", [i64, i64, i32, i32], [i64], cpcMatchNotSpec, true⟩
  , ⟨"cpc_child_in_op", [i64, i64, i32, i32, i32], [i64], cpcChildInOpSpec, true⟩
  , ⟨"cpc_bin_children", [i64, i64, i32, i32], [i64], cpcBinChildrenSpec, true⟩
  , ⟨"cpc_check_tseitin_2lit", [i64, i64, i32, i32, i32], [i64], cpcCheckTseitin2LitSpec, true⟩
  , ⟨"cpc_check_tseitin_3lit", [i64, i64, i32, i32, i64], [i64], cpcCheckTseitin3LitSpec, true⟩
  , ⟨"cpc_check_tseitin_nary", [i64, i64, i32, i32], [i64], cpcCheckTseitinNarySpec, true⟩
  , ⟨"cpc_check_tseitin", [i64, i64, i64], [i64], cpcCheckTseitinSpec, true⟩
  , ⟨"cpc_dt_find_ctor", [i64, i32, i32], [i64], cpcDtFindCtorSpec, true⟩
  , ⟨"cpc_dt_find_pair", [i64, i32, i32, i32], [i64], cpcDtFindPairSpec, true⟩
  , ⟨"cpc_dt_term_ctor", [i64, i64, i32], [i32], cpcDtTermCtorSpec, true⟩
  , ⟨"cpc_check_dt_split", [i64, i64, i32], [i64], cpcCheckDtSplitSpec, true⟩
  , ⟨"cpc_check_dt_core", [i64, i64, i32, i32], [i64], cpcCheckDtCoreSpec, true⟩
  , ⟨"cpc_check_dt_cycle", [i64, i64, i64, i32], [i64], cpcCheckDtCycleSpec, true⟩
  , ⟨"cpc_term_is_closed", [i64, i32], [i64], cpcTermIsClosedSpec, true⟩
  , ⟨"cpc_check_subst_iter", [i64, i32, i32, i64, i64], [i64], cpcCheckSubstIterSpec, true⟩
  , ⟨"cpc_check_dt_quant", [i64, i64, i64], [i64], cpcCheckDtQuantSpec, true⟩
  ]

end

end LeanQbe.T.Examples.Cpc.CheckCore.Spec.Rules
