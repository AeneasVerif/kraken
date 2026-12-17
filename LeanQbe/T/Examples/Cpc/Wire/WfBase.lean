/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.SmtLib2.Sort
public import LeanQbe.T.Examples.Cpc.SmtLib2.RealField
public import LeanQbe.T.Examples.Cpc.SmtLib2.Value
public import LeanQbe.T.Examples.Cpc.SmtLib2.Model
public import LeanQbe.T.Examples.Cpc.SmtLib2.Ops
public import LeanQbe.T.Examples.Cpc.SmtLib2.Datatypes
public import LeanQbe.T.Examples.Cpc.Wire.Format
public import LeanQbe.T.Examples.Cpc.Wire.Opcodes
public import LeanQbe.T.Examples.Cpc.Wire.Decode
public import LeanQbe.T.Examples.Cpc.Wire.WfCore
public import Std.Data.HashMap.Basic
import Init.Omega
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics

/-!
# `CPC1` DAG Well-Formedness (`Prob.Wf`, `DagWf`) & Problem Semantics (`Cpc.Wire.WfBase`)

Implements Pass-1 `CPC1` DAG well-formedness and problem denotational semantics per Ruling 2 of
`final_cpc_phased_plan_fable.md`:
1. Canonical `u64` literal limb codecs (`natToLimbsLE` / `limbsToNat`, `bvNatToLimbsLE`,
   `ratToLimbsLE?` / `limbsToRat?`, `strToLimbsLE` / `limbsToSmtString?`) with `<= std3`
   round-trip and canonical-range theorems.
2. In-place `O(|PROB| + |CERT|)` DAG validation (`Prob.checkWf` / `Prob.Wf` and
   `checkDagWf` / `DagWf`), checking header/section framing, topological `child < self` ordering
   on sorts and nodes, `1 ≤ bvWidth < 2^28`, symbol arity/pool bounds, `O(arity)` `NodeOp` sort
   checking, canonical literals, `PROB` closure, Bool-sorted `asserts`/`lemmas`, and `CERT.STEP`
   causality & scope balance.
3. Problem signature `Prob.sig : SmtLib2.Sig`, well-founded DAG evaluation `Prob.evalNode`,
   `Prob.Holds`, and `Prob.Unsat`, plus validated fail-closed byte decoders `decodeProbWf`,
   `splitIn0Wf`, and `decodeCertWf`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Wire

open LeanQbe.T.Examples.Cpc.SmtLib2

@[expose] public section

/-! ## 1. `PROB.DT` Semantic Projection & Well-Founded Inhabitation (`DtDeclsWf`) -/

/-- Convert wire `PROB.DT` descriptors into semantic `List DtDecl` (using `.fullDtQuant` sort
resolution on `p.sorts`). -/
protected def probToDtDecls (p : Prob) : List DtDecl :=
  match resolveSortTableMode? .fullDtQuant p.sorts.toList #[], decodeDtTable? p.dt with
  | some sorts, some dts =>
    dts.toList.filterMap fun dw =>
      match (sorts[dw.sortId.toNat]? : Option SmtSort) with
      | some (SmtSort.dt dtId) =>
        some {
          dtId := dtId
          ctors := dw.ctors.toList.map fun cw =>
            { ctorSym := cw.ctorSym.toNat
              selSyms := cw.selSyms.toList.map UInt32.toNat }
        }
      | _ => none
  | _, _ => []

/-- SMT-LIB 2.6 §4.2.3 well-foundedness of `p.dt`: non-empty constructors, unique `dtId` &
constructor/selector symbols, `FunSig` match against `p.syms`, and constructive inhabitation
in `≤ dts.size` bottom-up rounds (`S4-04`). -/
protected def DtDeclsWf (p : Prob) : Prop :=
  ∃ sorts syms,
    resolveSortTableMode? .fullDtQuant p.sorts.toList #[] = some sorts ∧
    resolveSymTableMode? .fullDtQuant p.pool sorts p.syms.toList #[] = some syms ∧
    dtDeclsWfWithTablesB sorts syms p.dt = true

/-- Constructive inhabitation predicate: datatype `dtId` is inhabited within `round` bottom-up
rounds over `p`'s validated `PROB.DT` declarations. -/
protected def DtInhabitedAt (p : Prob) (round : Nat) (dtId : Nat) : Prop :=
  ∃ sorts syms dts specs,
    resolveSortTableMode? .fullDtQuant p.sorts.toList #[] = some sorts ∧
    resolveSymTableMode? .fullDtQuant p.pool sorts p.syms.toList #[] = some syms ∧
    decodeDtTable? p.dt = some dts ∧
    extractValidatedDtWires? sorts syms dts.toList = some specs ∧
    (computeInhabitedDtIds (specs.map Prod.fst) specs round []).contains dtId = true

/-! ## 2. `Prob.sig`, DAG Denotational Evaluation, `Prob.Holds`, and `Prob.Unsat` -/

/-- Resolved `SmtSort` array for `p : Prob` (total; coincides with `resolveSortTable?` on `Wf`). -/
def Prob.resolvedSorts (p : Prob) : Array SmtSort :=
  resolveSortsTotal p.sorts.toList #[]

/-- Sort denoted by `PROB.SORT[sid]` (defaults to `.bool` out of bounds). -/
def Prob.sortOf (p : Prob) (sid : Nat) : SmtSort :=
  (p.resolvedSorts[sid]?).getD .bool

/-- Declared sort of `PROB.NODE[nid]` (defaults to `.bool` out of bounds). -/
def Prob.nodeSort (p : Prob) (nid : Nat) : SmtSort :=
  match p.nodes[nid]? with
  | some r => p.sortOf r.sortId.toNat
  | none => .bool

/-- Exclusive upper bound on uninterpreted sort ordinals referenced in a single `SmtSort`. -/
def sortUsortBound : SmtSort → Nat
  | .usort id  => id + 1
  | .array i e => max (sortUsortBound i) (sortUsortBound e)
  | .seq e     => sortUsortBound e
  | .bool | .int | .real | .bv _ | .char | .regLan | .dt _ => 0

/-- Exclusive upper bound on uninterpreted sort ordinals referenced in `sorts`. -/
def maxUsortBound (sorts : List SmtSort) : Nat :=
  sorts.foldl (fun acc s => max acc (sortUsortBound s)) 0

/-- Total `FunSig` resolver for a `PROB.SYM` record `r`. -/
def Prob.symFunSig (p : Prob) (r : SymRec) : FunSig :=
  let sorts := p.resolvedSorts
  let getS (sid : Nat) : SmtSort := (sorts[sid]?).getD .bool
  let args := (List.range r.arity.toNat).map fun j =>
    getS ((p.pool[r.argPoolOff.toNat + j]?).getD 0).toNat
  { args, ret := getS r.retSort.toNat }

/-- Canonical SMT-LIB 2.6 first-order signature `p.sig : SmtLib2.Sig` of `p : Prob` (Ruling 2). -/
def Prob.sig (p : Prob) : Sig :=
  let sorts := p.resolvedSorts.toList
  { usorts := maxUsortBound sorts
    dts    := 0
    funs   := p.syms.toList.map p.symFunSig }

/-- Sort-tagged semantic value `(Σ σ : SmtSort, Value R U D σ)`. Homogeneous across all DAG nodes
and arena extensions so evaluation and simulation proofs require zero dependent casts. -/
abbrev DynVal (R : Type) (U D : Nat → Type) : Type :=
  Σ σ : SmtSort, Value R U D σ

/-- Extract a `Prop` from a `DynVal` (`False` if non-Boolean). -/
def dynHolds {R : Type} {U D : Nat → Type} : DynVal R U D → Prop
  | ⟨.bool, P⟩ => P
  | _ => False

/-- Cast a `DynVal` to `Value R U D σ` when its tag equals `σ`. -/
def castDynVal? {R : Type} {U D : Nat → Type} (σ : SmtSort) :
    DynVal R U D → Option (Value R U D σ)
  | ⟨σ', v⟩ => if h : σ' = σ then some (h ▸ v) else none

/-- Cast a list of `DynVal`s to uniform sort `σ`. -/
def castDynList? {R : Type} {U D : Nat → Type} (σ : SmtSort) :
    List (DynVal R U D) → Option (List (Value R U D σ))
  | [] => some []
  | dv :: dvs => do
    let x ← castDynVal? σ dv
    let xs ← castDynList? σ dvs
    some (x :: xs)

/-- Cast a list of `DynVal`s to a heterogeneous `ArgsVal` matching `dom`. -/
def castDynArgs? {R : Type} {U D : Nat → Type} :
    (dom : List SmtSort) → List (DynVal R U D) → Option (ArgsVal R U D dom)
  | [], [] => some .nil
  | σ :: σs, dv :: dvs => do
    let x ← castDynVal? σ dv
    let xs ← castDynArgs? σs dvs
    some (.cons x xs)
  | _, _ => none

/-- Non-empty left-associative binary fold (`[x, y] ↦ op x y`, `[x, y, z] ↦ op (op x y) z`),
matching SMT-LIB 2.6 `:left-assoc` operator semantics identically. -/
def foldLeft1 {α : Type} (op : α → α → α) (unit : α) : List α → α
  | [] => unit
  | [x] => x
  | x :: y :: rest => foldLeft1 op unit (op x y :: rest)

/-- Left-associated `BitVec` concatenation over a list of `DynVal`s. -/
def evalBvConcatLoop {R : Type} {U D : Nat → Type} (wAcc : Nat) (acc : BitVec wAcc) :
    List (DynVal R U D) → Option (Σ w : Nat, BitVec w)
  | [] => some ⟨wAcc, acc⟩
  | ⟨.bv w, x⟩ :: rest => evalBvConcatLoop (wAcc + w) (Ops.Bv.bvconcat acc x) rest
  | _ => none

/-- Evaluate `bvconcat` over `2+` bit-vector `DynVal`s. -/
def evalBvConcat? {R : Type} {U D : Nat → Type} :
    List (DynVal R U D) → Option (Σ w : Nat, BitVec w)
  | ⟨.bv w0, x0⟩ :: rest => evalBvConcatLoop w0 x0 rest
  | _ => none

/-- Local variable assignment mapping `(varSymId, σ)` to a bound value in `Value R U D σ`. -/
def VarEnv (R : Type) (U D : Nat → Type) : Type :=
  Nat → (σ : SmtSort) → Option (Value R U D σ)

/-- Empty variable assignment (top-level closed formulas). -/
def VarEnv.empty {R : Type} {U D : Nat → Type} : VarEnv R U D :=
  fun _ _ => none

/-- Extend `env` by binding variable symbol `vid` at sort `σ` to `val`. -/
def VarEnv.bind {R : Type} {U D : Nat → Type}
    (env : VarEnv R U D) (vid : Nat) (σ : SmtSort) (val : Value R U D σ) : VarEnv R U D :=
  fun vid' σ' =>
    if vid' == vid then
      if h : σ = σ' then some (h ▸ val) else env vid' σ'
    else
      env vid' σ'

/-- Universally quantify a list of `(varSymId, sort)` pairs around `bodyPred`. -/
def evalForallVars {R : Type} {U D : Nat → Type} :
    List (Nat × SmtSort) → (VarEnv R U D → Prop) → VarEnv R U D → Prop
  | [], k, env => k env
  | (vid, σ) :: rest, k, env =>
    ∀ val : Value R U D σ, evalForallVars rest k (env.bind vid σ val)

/-- Existentially quantify a list of `(varSymId, sort)` pairs around `bodyPred`. -/
def evalExistsVars {R : Type} {U D : Nat → Type} :
    List (Nat × SmtSort) → (VarEnv R U D → Prop) → VarEnv R U D → Prop
  | [], k, env => k env
  | (vid, σ) :: rest, k, env =>
    ∃ val : Value R U D σ, evalExistsVars rest k (env.bind vid σ val)

/-- Extract the static non-negative `Nat` value of an `intPos` literal node `tid` in `p`. -/
def Prob.natLitAt? (p : Prob) (tid : Nat) : Option Nat := do
  let r ← p.nodes[tid]?
  if r.ar != .literal || r.op != NodeOp.intPos.toUInt16 then none
  else if p.sortOf r.sortId.toNat != .int || r.a0.toNat + r.a1.toNat > p.lits.size then none
  else do
    let limbs ← extractLitLimbs? p.lits r.a0.toNat r.a1.toNat
    if nonZeroTopLimbB limbs then some (limbsToNat limbs) else none

/-- Extract `(varSymId, sort)` from a `.varSym` `symRef` node `tid` in `p`. -/
def Prob.varBinderAt? (p : Prob) (tid : Nat) : Option (Nat × SmtSort) := do
  let r ← p.nodes[tid]?
  if r.ar != .symRef || r.op != NodeOp.symRef.toUInt16 || r.a1 != 0 then none
  else
    let sym ← p.syms[r.a0.toNat]?
    if sym.kind == .varSym && sym.arity == 0 && sym.retSort == r.sortId then
      some (r.a0.toNat, p.sortOf r.sortId.toNat)
    else none

/-- Resolve a list of binder variable node indices into `(varSymId, sort)` pairs. -/
def Prob.resolveBinderVars? (p : Prob) : List Nat → Option (List (Nat × SmtSort))
  | [] => some []
  | c :: cs => do
    let v ← p.varBinderAt? c
    let vs ← p.resolveBinderVars? cs
    some (v :: vs)

/-- Signature-independent carrier & underspecified-division part of an `SmtLib2.Model`. -/
structure TheoryModel : Type 1 where
  R         : Type
  realField : RealField R
  U         : Nat → Type
  uNonempty : ∀ id, Nonempty (U id)
  D         : Nat → Type
  dNonempty : ∀ id, Nonempty (D id)
  divZ      : Int → Int
  modZ      : Int → Int
  divR      : R → R

/-- Forget declared `FUN` symbol interpretations from `M : Model sig` to obtain `TheoryModel`. -/
def toTheoryModel {sig : Sig} (M : Model sig) : TheoryModel :=
  { R := M.R
    realField := M.realField
    U := M.U
    uNonempty := M.uNonempty
    D := M.D
    dNonempty := M.dNonempty
    divZ := M.divZ
    modZ := M.modZ
    divR := M.divR }

/-- Evaluate a fixed-sort unary theory operator via `castDynList?`. -/
abbrev evalUnaryOp? {R : Type} {U D : Nat → Type} (sA sR : SmtSort)
    (f : Value R U D sA → Value R U D sR) (vals : List (DynVal R U D)) :
    Option (DynVal R U D) :=
  Option.casesOn (castDynList? sA vals) none fun xs =>
    List.casesOn xs none fun a tl => List.casesOn tl (some ⟨sR, f a⟩) fun _ _ => none

/-- Evaluate a fixed-sort homogeneous binary theory operator via `castDynList?`. -/
abbrev evalBinaryOp? {R : Type} {U D : Nat → Type} (sA sR : SmtSort)
    (f : Value R U D sA → Value R U D sA → Value R U D sR) (vals : List (DynVal R U D)) :
    Option (DynVal R U D) :=
  Option.casesOn (castDynList? sA vals) none fun xs =>
    List.casesOn xs none fun a t1 =>
      List.casesOn t1 none fun b t2 => List.casesOn t2 (some ⟨sR, f a b⟩) fun _ _ => none

/-- Evaluate any non-indexed, non-binder first-order theory operator `op` at declared sort
`declSort` on `vals` (completely independent of `Prob` and `Sig`). -/
noncomputable def evalTheoryOp? (tm : TheoryModel)
    (op : NodeOp) (declSort : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  letI : RealField tm.R := tm.realField
  let m0 : Model Sig.empty :=
    { R := tm.R, realField := tm.realField, U := tm.U, uNonempty := tm.uNonempty,
      D := tm.D, dNonempty := tm.dNonempty, sym := fun i => Fin.elim0 i,
      divZ := tm.divZ, modZ := tm.modZ, divR := tm.divR }
  let binBv (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bv w, f x y⟩
    | _ => none
  let cmpBv (f : ∀ {w : Nat}, BitVec w → BitVec w → Prop) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bool, f x y⟩
    | _ => none
  let naryBv (u : ∀ w : Nat, BitVec w) (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | ⟨.bv w, _⟩ :: _ => do let xs ← castDynList? (.bv w) vals; some ⟨.bv w, foldLeft1 f (u w) xs⟩
    | _ => none
  let unOp (sA sR : SmtSort) (f : Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sR) :
      Option (DynVal tm.R tm.U tm.D) :=
    Option.casesOn (castDynList? sA vals) none fun xs =>
      List.casesOn xs none fun a tl => List.casesOn tl (some ⟨sR, f a⟩) fun _ _ => none
  let binOp (sA sR : SmtSort)
      (f : Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sA → Value tm.R tm.U tm.D sR) :
      Option (DynVal tm.R tm.U tm.D) :=
    Option.casesOn (castDynList? sA vals) none fun xs =>
      List.casesOn xs none fun a t1 =>
        List.casesOn t1 none fun b t2 => List.casesOn t2 (some ⟨sR, f a b⟩) fun _ _ => none
  NodeOp.casesOn op
    none none (some ⟨.bool, True⟩) (some ⟨.bool, False⟩) none none none none
    (unOp .bool .bool Ops.Core.smtNot)
    (do let ps ← castDynList? .bool vals; some ⟨.bool, foldLeft1 Ops.Core.smtAnd True ps⟩)
    (do let ps ← castDynList? .bool vals; some ⟨.bool, foldLeft1 Ops.Core.smtOr False ps⟩)
    (do let ps ← castDynList? .bool vals; some ⟨.bool, foldLeft1 Ops.Core.smtXor False ps⟩)
    (binOp .bool .bool Ops.Core.smtImp)
    (match vals with
       | ⟨σ, _⟩ :: _ => do
         let xs ← castDynList? σ vals
         match xs with
         | [a, b] => some ⟨.bool, a = b⟩
         | _      => some ⟨.bool, Ops.Core.smtEqChain xs⟩
       | [] => none)
    (match vals with
       | ⟨σ, _⟩ :: _ => do let xs ← castDynList? σ vals; some ⟨.bool, Ops.Core.smtDistinct xs⟩
       | [] => none)
    (match vals with
       | [dvC, ⟨σ, t⟩, dvE] => do
         let c ← castDynVal? .bool dvC; let e ← castDynVal? σ dvE; some ⟨σ, Ops.Core.smtIte c t e⟩
       | _ => none)
    (unOp .int .int Ops.Ints.intNeg) (unOp .int .int Ops.Ints.intAbs)
    (do let ns ← castDynList? .int vals; some ⟨.int, foldLeft1 Ops.Ints.intAdd 0 ns⟩)
    (binOp .int .int Ops.Ints.intSub)
    (do let ns ← castDynList? .int vals; some ⟨.int, foldLeft1 Ops.Ints.intMul 1 ns⟩)
    (binOp .int .int (Ops.Ints.intDiv m0))
    (binOp .int .int (Ops.Ints.intMod m0))
    (binOp .int .int Ops.Ints.intDivTotal)
    (binOp .int .int Ops.Ints.intModTotal)
    (binOp .int .bool Ops.Ints.intLe) (binOp .int .bool Ops.Ints.intLt)
    (binOp .int .bool Ops.Ints.intGe) (binOp .int .bool Ops.Ints.intGt)
    (unOp .int .int Ops.Ints.intPow2) (unOp .int .int Ops.Ints.intLog2)
    (unOp .int .bool Ops.Ints.intIsPow2)
    (unOp .int .real (Ops.Reals.toReal (R := tm.R)))
    (unOp .real .int Ops.Reals.toInt) (unOp .real .bool Ops.Reals.isInt)
    (unOp .real .real Ops.Reals.realNeg)
    (unOp .real .real Ops.Reals.realAbs)
    (do
       let xs ← castDynList? .real vals; some ⟨.real, foldLeft1 Ops.Reals.realAdd 0 xs⟩)
    (binOp .real .real Ops.Reals.realSub)
    (do
       let xs ← castDynList? .real vals; some ⟨.real, foldLeft1 Ops.Reals.realMul 1 xs⟩)
    (binOp .real .real (Ops.Reals.realDiv m0))
    (binOp .real .real Ops.Reals.realDivTotal)
    (binOp .real .bool Ops.Reals.realLe)
    (binOp .real .bool Ops.Reals.realLt)
    (binOp .real .bool Ops.Reals.realGe)
    (binOp .real .bool Ops.Reals.realGt) none
    (match vals with | [⟨.bv w, x⟩] => some ⟨.bv w, Ops.Bv.bvnot x⟩  | _ => none)
    (match vals with | [⟨.bv w, x⟩] => some ⟨.bv w, Ops.Bv.bvneg x⟩  | _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.bool, Ops.Bv.bvnego x⟩ | _ => none)
    (naryBv BitVec.allOnes Ops.Bv.bvand) (naryBv (fun w => 0#w) Ops.Bv.bvor)
    (naryBv (fun w => 0#w) Ops.Bv.bvxor) (binBv Ops.Bv.bvnand) (binBv Ops.Bv.bvnor)
    (binBv Ops.Bv.bvxnor) (naryBv (fun w => 0#w) Ops.Bv.bvadd) (binBv Ops.Bv.bvsub)
    (naryBv (fun w => BitVec.ofNat w 1) Ops.Bv.bvmul) (binBv Ops.Bv.bvudiv) (binBv Ops.Bv.bvurem)
    (binBv Ops.Bv.bvsdiv) (binBv Ops.Bv.bvsrem) (binBv Ops.Bv.bvsmod) (binBv Ops.Bv.bvshl)
    (binBv Ops.Bv.bvlshr) (binBv Ops.Bv.bvashr)
    (match vals with
       | [⟨.bv w, x⟩, dv2] => do let y ← castDynVal? (.bv w) dv2; some ⟨.bv 1, Ops.Bv.bvcomp x y⟩
       | _ => none)
    (do let ⟨w, x⟩ ← evalBvConcat? vals; some ⟨.bv w, x⟩) none none none none none none
    (cmpBv Ops.Bv.bvult) (cmpBv Ops.Bv.bvule) (cmpBv Ops.Bv.bvugt) (cmpBv Ops.Bv.bvuge)
    (cmpBv Ops.Bv.bvslt) (cmpBv Ops.Bv.bvsle) (cmpBv Ops.Bv.bvsgt) (cmpBv Ops.Bv.bvsge)
    (cmpBv Ops.Bv.bvuaddo) (cmpBv Ops.Bv.bvsaddo) (cmpBv Ops.Bv.bvumulo) (cmpBv Ops.Bv.bvsmulo)
    (cmpBv Ops.Bv.bvusubo) (cmpBv Ops.Bv.bvssubo) (cmpBv Ops.Bv.bvsdivo) none
    (match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.ubvToInt x⟩ | _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.sbvToInt x⟩ | _ => none)
    (match vals with | [⟨.bv _, x⟩] => some ⟨.int, Ops.Bv.bvsize x⟩   | _ => none)
    (match vals with
       | [⟨.array idx elem, arr⟩, dvIdx] => do
         let i ← castDynVal? idx dvIdx; some ⟨elem, Ops.Arrays.select arr i⟩
       | _ => none)
    (match vals with
       | [⟨.array idx elem, arr⟩, dvIdx, dvElem] => do
         let i ← castDynVal? idx dvIdx; let e ← castDynVal? elem dvElem
         some ⟨.array idx elem, Ops.Arrays.store arr i e⟩
       | _ => none)
    (match declSort, vals with
       | .array idx elem, [dvElem] => do
         let e ← castDynVal? elem dvElem
         some ⟨.array idx elem, Ops.Arrays.constArray (α := Value tm.R tm.U tm.D idx) e⟩
       | _, _ => none)
    (match vals with | [⟨σ, x⟩] => some ⟨σ, Ops.Core.smtPurify x⟩ | _ => none)
    (unOp .int .int tm.divZ) (unOp .int .int tm.modZ)
    (unOp .real .real tm.divR)
    (match vals with
       | [⟨.array idx elem, a⟩, dvB] => do
         let b ← castDynVal? (.array idx elem) dvB
         some ⟨idx, Ops.Arrays.deqDiff (m0.valNonempty idx) a b⟩
       | _ => none)
    none none none none none none
    (match declSort with
       | .seq elem => some ⟨.seq elem, ([] : List (Value tm.R tm.U tm.D elem))⟩
       | _ => none)
    (match vals with | [⟨elem, x⟩] => some ⟨.seq elem, [x]⟩ | _ => none)
    (match vals with
       | ⟨.seq elem, _⟩ :: _ => do
         let xss ← castDynList? (.seq elem) vals; some ⟨.seq elem, xss.flatten⟩
       | _ => none)
    (match vals with | [⟨.seq _, xs⟩] => some ⟨.int, (xs.length : Int)⟩ | _ => none) none none
    none none none none none none none none none none none none none none none none none none none
    none none none none none none none none none none none none none

/-- Parametric non-binder operator evaluator over a `TheoryModel` and static `natLitAt?` lookup,
shared identically by `Wire.evalPureOp?` (`PROB`) and `Dag.evalDagPureOp?` (`PROB ‖ CERT`). -/
noncomputable def evalPureOpWith? (tm : TheoryModel) (natAt? : Nat → Option Nat)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  let t := evalTheoryOp? tm op declSort vals
  NodeOp.casesOn op
    t t t t t t t t t t t t t t t t
    t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t
    t t t t t t t t t t t t t t t t t t t t t t
    (match children, vals with
     | [cHi, cLo, _], [_, _, ⟨.bv _, x⟩] => do
       let hi ← natAt? cHi; let lo ← natAt? cLo
       some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
     | _, _ => none)
    (match children, vals with
     | [cK, _], [_, ⟨.bv w, x⟩] => do
       let k ← natAt? cK; some ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩
     | _, _ => none)
    (match children, vals with
     | [cK, _], [_, ⟨.bv w, x⟩] => do
       let k ← natAt? cK; some ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩
     | _, _ => none)
    (match children, vals with
     | [cK, _], [_, ⟨.bv w, x⟩] => do
       let k ← natAt? cK; some ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩
     | _, _ => none)
    (match children, vals with
     | [cK, _], [_, ⟨.bv w, x⟩] => do
       let k ← natAt? cK; some ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩
     | _, _ => none)
    (match children, vals with
     | [cK, _], [_, ⟨.bv w, x⟩] => do
       let k ← natAt? cK; some ⟨.bv w, Ops.Bv.bvrotateRight k x⟩
     | _, _ => none)
    t t t t t t t t t t t t t t t
    (match children, vals with
     | [cW, _], [_, ⟨.int, n⟩] => do
       let w ← natAt? cW; some ⟨.bv w, Ops.Bv.intToBv w n⟩
     | _, _ => none)
    t t t
    t t t
    t t t t t t
    t t t t t
    t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t

/-- Evaluate a `.literal` node's decoded limb list for `op` at `declSort`, shared by `Prob` and
`DagView` without generating a 146-arm `_sparseCasesOn` matcher. -/
noncomputable def evalLitOp? {R : Type} {U D : Nat → Type} (rf : RealField R)
    (op : NodeOp) (declSort : SmtSort) (limbs : List UInt64) : Option (DynVal R U D) :=
  op.casesLit
    (some ⟨.int, (limbsToNat limbs : Int)⟩)
    (some ⟨.int, -(limbsToNat limbs : Int)⟩)
    (match declSort with | .bv w => some ⟨.bv w, BitVec.ofNat w (limbsToNat limbs)⟩ | _ => none)
    (do let cs ← limbsToSmtString? limbs; some ⟨.seq .char, cs⟩)
    (do let q ← limbsToRat? limbs; letI : RealField R := rf; some ⟨.real, RealField.ofRat q⟩)
    none

/-- Evaluate a non-binder operator `op` at declared sort `declSort` given static child ids
`children` (for numeral indices) and evaluated child `DynVal`s `vals`. -/
noncomputable def evalPureOp? {sig : Sig} (p : Prob) (M : Model sig)
    (op : NodeOp) (declSort : SmtSort) (children : List Nat)
    (vals : List (DynVal M.R M.U M.D)) : Option (DynVal M.R M.U M.D) :=
  evalPureOpWith? (toTheoryModel M) p.natLitAt? op declSort children vals

/-- Single well-founded step for `Prob.evalNode` at node index `i`. -/
noncomputable def evalNodeStep (p : Prob) (M : Model p.sig) (i : Nat)
    (ih : (y : Nat) → y < i → VarEnv M.R M.U M.D → DynVal M.R M.U M.D)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  let declSort := p.nodeSort i
  let fallback : DynVal M.R M.U M.D := ⟨declSort, M.defaultVal declSort⟩
  let opt : Option (DynVal M.R M.U M.D) := do
    let r ← p.nodes[i]?
    let op ← NodeOp.ofUInt16? r.op
    match r.ar with
    | .symRef =>
      if op != .symRef || r.a1 != 0 then none
      else if hSym : r.a0.toNat < p.syms.size then
        let sym := p.syms[r.a0.toNat]
        if sym.arity != 0 then none
        else if sym.kind == .varSym then
          some ⟨declSort, (env r.a0.toNat declSort).getD (M.defaultVal declSort)⟩
        else if sym.kind == .funSym then
          have hFin : r.a0.toNat < p.sig.funs.length := by
            simp [Prob.sig, hSym]
          let fIdx : Fin p.sig.funs.length := ⟨r.a0.toNat, hFin⟩
          let dom := (p.sig.funs.get fIdx).args
          let argsVal ← castDynArgs? dom []
          some ⟨(p.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
        else none
      else none
    | .symApp =>
      if op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > p.pool.size then none
      else if hOff : r.a0.toNat < p.pool.size then
        let symId := p.pool[r.a0.toNat].toNat
        if hSym : symId < p.syms.size then
          let argCnt := r.a1.toNat - 1
          let bArgs ← extractBoundedPoolChildren? p.pool i (r.a0.toNat + 1) argCnt
          let vals := bArgs.map fun ⟨c, hc⟩ => ih c hc env
          have hFin : symId < p.sig.funs.length := by
            simp [Prob.sig, hSym]
          let fIdx : Fin p.sig.funs.length := ⟨symId, hFin⟩
          let dom := (p.sig.funs.get fIdx).args
          let argsVal ← castDynArgs? dom vals
          some ⟨(p.sig.funs.get fIdx).ret, M.symApply fIdx argsVal⟩
        else none
      else none
    | .literal => do
      let limbs ← extractLitLimbs? p.lits r.a0.toNat r.a1.toNat
      evalLitOp? M.realField op declSort limbs
    | .inline0 =>
      evalPureOp? p M op declSort [] []
    | .inline1 =>
      if hc0 : r.a0.toNat < i then
        let v0 := ih r.a0.toNat hc0 env
        evalPureOp? p M op declSort [r.a0.toNat] [v0]
      else none
    | .inline2 =>
      if hc0 : r.a0.toNat < i then
        if hc1 : r.a1.toNat < i then
          let v0 := ih r.a0.toNat hc0 env
          let v1 := ih r.a1.toNat hc1 env
          evalPureOp? p M op declSort [r.a0.toNat, r.a1.toNat] [v0, v1]
        else none
      else none
    | .pooled => do
      let bChildren ← extractBoundedPoolChildren? p.pool i r.a0.toNat r.a1.toNat
      if op == .forallOp then do
        let (bVars, bBody) ← splitBoundedInitLast? bChildren
        let vars ← p.resolveBinderVars? (bVars.map Subtype.val)
        some ⟨.bool, evalForallVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
      else if op == .existsOp then do
        let (bVars, bBody) ← splitBoundedInitLast? bChildren
        let vars ← p.resolveBinderVars? (bVars.map Subtype.val)
        some ⟨.bool, evalExistsVars vars (fun env' => dynHolds (ih bBody.1 bBody.2 env')) env⟩
      else
        let rawIds := bChildren.map Subtype.val
        let vals := bChildren.map fun ⟨c, hc⟩ => ih c hc env
        evalPureOp? p M op declSort rawIds vals
  opt.getD fallback

/-- Denotational value of DAG node `i` in `p : Prob` under model `M` and variable assignment `env`,
defined by well-founded recursion on `child < i` (`WellFounded.fix`). -/
noncomputable def Prob.evalNode (p : Prob) (M : Model p.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) : DynVal M.R M.U M.D :=
  WellFounded.fix Nat.lt_wfRel.wf (evalNodeStep p M) i env

/-- Closed top-level denotation of `TermId` `tid` in `p` under model `M`. -/
noncomputable def Prob.evalTerm (p : Prob) (M : Model p.sig) (tid : TermId) :
    DynVal M.R M.U M.D :=
  p.evalNode M tid.toNat VarEnv.empty

/-- Ruling 2 `Prob.Holds`: every `TermId` in `ids` is in bounds of `p.nodes` and evaluates to a
true proposition in `M`. -/
def Prob.Holds (p : Prob) (M : Model p.sig) (ids : Array TermId) : Prop :=
  ∀ tid ∈ ids.toList, tid.toNat < p.nodes.size ∧ dynHolds (p.evalTerm M tid)

/-- Ruling 2 `Prob.Unsat`: no `SmtLib2.Model p.sig` simultaneously satisfies `p.asserts` and
`p.lemmas`. -/
def Prob.Unsat (p : Prob) : Prop :=
  ∀ M : Model p.sig, ¬ (p.Holds M p.asserts ∧ p.Holds M p.lemmas)

end

/-! ## 4. Canonical Limb, `Wf`, and `evalNode` Specification Theorems (`<= std3`) -/

public section

theorem Prob.checkWf_iff_wf (p : Prob) : p.checkWf = true ↔ p.Wf :=
  Iff.rfl

theorem checkDagWf_iff (p : Prob) (c : Cert) : checkDagWf p c = true ↔ DagWf p c :=
  Iff.rfl

theorem Prob.wellFramed_of_wf {p : Prob} (hwf : p.Wf) : p.WellFramed := by
  dsimp only [Prob.Wf, Prob.checkWf, validateProbTables?] at hwf
  by_cases hbad : !p.wellFramedB || p.header.nDt != 0
  · simp only [hbad, ↓reduceIte] at hwf; cases hwf
  · simp only [Bool.or_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq, not_or,
      Bool.not_eq_false] at hbad
    exact hbad.1

theorem dagWf_imp_probWf {p : Prob} {c : Cert} (hdag : DagWf p c) :
    p.Wf ∧ c.WellFramed := by
  dsimp only [DagWf, checkDagWf] at hdag
  cases hcw : c.wellFramedB with
  | false => rw [hcw] at hdag; cases hdag
  | true =>
    rw [hcw] at hdag
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hdag
    rcases hvp : validateProbTables? p with _ | x
    · rw [hvp] at hdag; cases hdag
    · exact ⟨by dsimp only [Prob.Wf, Prob.checkWf]; rw [hvp]; rfl, hcw⟩

theorem decodeProbWf_eq_some_iff {bs : List UInt8} {p : Prob} :
    decodeProbWf bs = some p ↔ decodeProb bs = some p ∧ p.Wf := by
  dsimp only [decodeProbWf]; constructor
  · intro h; peel1 h => p' hd; peel1 h => _ hw
    simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hw⟩
  · rintro ⟨hd, hw⟩
    dsimp only [bind, Option.bind]
    rw [hd]; dsimp only
    simp only [show p.checkWf = true from hw, ↓reduceIte]

theorem splitIn0Wf_eq_some_iff {in0 : List UInt8} {p : Prob} {rom : List UInt8} :
    splitIn0Wf in0 = some (p, rom) ↔ splitIn0 in0 = some (p, rom) ∧ p.Wf := by
  dsimp only [splitIn0Wf]; constructor
  · intro h; peel1 h => ⟨p', rom'⟩ hd; peel1 h => _ hw
    simp only [Option.some.injEq, Prod.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; exact ⟨rfl, hw⟩
  · rintro ⟨hd, hw⟩
    dsimp only [bind, Option.bind]
    rw [hd]; dsimp only
    simp only [show p.checkWf = true from hw, ↓reduceIte]

theorem decodeCertWf_eq_some_iff {p : Prob} {bs : List UInt8} {c : Cert} :
    decodeCertWf p bs = some c ↔ decodeCert bs = some c ∧ DagWf p c := by
  dsimp only [decodeCertWf]; constructor
  · intro h; peel1 h => c' hd; peel1 h => _ hw
    simp only [Option.some.injEq] at h; subst h; exact ⟨rfl, hw⟩
  · rintro ⟨hd, hw⟩
    dsimp only [bind, Option.bind]
    rw [hd]; dsimp only
    simp only [show checkDagWf p c = true from hw, ↓reduceIte]

/-! ### `STR_LIT` Round-Trip & `Prob.evalNode` Unfolding Theorems -/

theorem limbsToSmtString?_strToLimbsLE (cs : SmtString) :
    limbsToSmtString? (strToLimbsLE cs) = some cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    have htn : (UInt64.ofNat c.val).toNat = c.val :=
      Nat.mod_eq_of_lt (Nat.lt_trans c.isLt (by decide))
    have hchar : SmtChar.ofNat? (UInt64.ofNat c.val).toNat = some c :=
      SmtChar.ofNat?_eq_some_iff.mpr htn.symm
    change limbsToSmtString? (UInt64.ofNat c.val :: strToLimbsLE cs) = some (c :: cs)
    dsimp only [limbsToSmtString?]; rw [hchar, ih]

/-- One-step unfolding equation for `Prob.evalNode` (via `WellFounded.fix_eq`). -/
theorem Prob.evalNode_eq (p : Prob) (M : Model p.sig) (i : Nat)
    (env : VarEnv M.R M.U M.D) :
    p.evalNode M i env =
      evalNodeStep p M i (fun y _ env' => p.evalNode M y env') env := by
  unfold Prob.evalNode
  exact congrFun (WellFounded.fix_eq Nat.lt_wfRel.wf (evalNodeStep p M) i) env

theorem funs_len_le_of_take {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs) :
    spSig.funs.length ≤ pSig.funs.length := by
  have hlen := congrArg List.length hPfx
  rw [List.length_take] at hlen
  omega

theorem funs_get_eq_of_take {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs)
    {k : Nat} (hk : k < spSig.funs.length) :
    pSig.funs.get ⟨k, Nat.lt_of_lt_of_le hk (funs_len_le_of_take hPfx)⟩ =
      spSig.funs.get ⟨k, hk⟩ := by
  have hopt := congrArg (fun l : List FunSig => l[k]?) hPfx
  have hk' : k < pSig.funs.length := Nat.lt_of_lt_of_le hk (funs_len_le_of_take hPfx)
  have htl : k < (pSig.funs.take spSig.funs.length).length := by rw [List.length_take]; omega
  rw [List.getElem?_eq_getElem htl, List.getElem?_eq_getElem hk, List.getElem_take] at hopt
  exact Option.some.inj hopt

end

@[expose] public section

/-- Every `.symRef` node at index `< nodeLim` in `p` references a symbol index `< symLim`. -/
def NoVarGe (p : Prob) (nodeLim symLim : Nat) : Prop :=
  ∀ j < nodeLim, ∀ r : NodeRec, p.nodes[j]? = some r → r.ar = .symRef → r.a0.toNat < symLim

/-- Two `VarEnv`s agree on all symbol indices `< symLim`. -/
def EnvAgreeBelow {R : Type} {U D : Nat → Type} (symLim : Nat)
    (env₁ env₂ : VarEnv R U D) : Prop :=
  ∀ vid < symLim, ∀ σ, env₁ vid σ = env₂ vid σ

/-- Lift a model `M : Model spSig` along a signature prefix `pSig.funs.take ... = spSig.funs`
(assigning default constant interpretations to any extra `.varSym` slots in `pSig`). -/
noncomputable abbrev liftModel {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs)
    (M : Model spSig) : Model pSig where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun i =>
    if h : i.1 < spSig.funs.length then
      have heq : spSig.funs.get ⟨i.1, h⟩ = pSig.funs.get i :=
        (funs_get_eq_of_take hPfx h).symm
      heq ▸ M.sym ⟨i.1, h⟩
    else
      let fs := pSig.funs.get i
      FunVal.const fs.args (Classical.choice (M.valNonempty fs.ret))
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

/-- Restrict a model `M : Model pSig` back to a signature prefix `spSig`. -/
abbrev restrictModel {spSig pSig : Sig}
    (hPfx : pSig.funs.take spSig.funs.length = spSig.funs)
    (M : Model pSig) : Model spSig where
  R := M.R
  realField := M.realField
  U := M.U
  uNonempty := M.uNonempty
  D := M.D
  dNonempty := M.dNonempty
  sym := fun k =>
    have hk' : k.1 < pSig.funs.length := Nat.lt_of_lt_of_le k.2 (funs_len_le_of_take hPfx)
    have heq : pSig.funs.get ⟨k.1, hk'⟩ = spSig.funs.get k :=
      funs_get_eq_of_take hPfx k.2
    heq ▸ M.sym ⟨k.1, hk'⟩
  divZ := M.divZ
  modZ := M.modZ
  divR := M.divR

end

public section

theorem envAgreeBelow_bind {R : Type} {U D : Nat → Type} {symLim : Nat}
    {env₁ env₂ : VarEnv R U D} (hag : EnvAgreeBelow symLim env₁ env₂)
    (vid : Nat) (σ : SmtSort) (val : Value R U D σ) :
    EnvAgreeBelow symLim (env₁.bind vid σ val) (env₂.bind vid σ val) := by
  intro vid' hlt σ'; unfold VarEnv.bind
  by_cases hv : vid' == vid
  · by_cases hs : σ = σ'
    · subst hs; simp [hv]
    · simp [hv, hs, hag vid' hlt σ']
  · simp [hv, hag vid' hlt σ']

theorem evalForallVars_congr {R : Type} {U D : Nat → Type} {symLim : Nat}
    (vars : List (Nat × SmtSort)) {k₁ k₂ : VarEnv R U D → Prop} {env₁ env₂ : VarEnv R U D}
    (hag : EnvAgreeBelow symLim env₁ env₂)
    (hk : ∀ e₁ e₂, EnvAgreeBelow symLim e₁ e₂ → (k₁ e₁ ↔ k₂ e₂)) :
    evalForallVars vars k₁ env₁ = evalForallVars vars k₂ env₂ := by
  induction vars generalizing env₁ env₂ with
  | nil => exact propext (hk env₁ env₂ hag)
  | cons vp _ ih =>
    rcases vp with ⟨vid, σ⟩; apply propext; dsimp only [evalForallVars]
    exact ⟨fun h v => Eq.mp (ih (envAgreeBelow_bind hag vid σ v)) (h v),
      fun h v => Eq.mpr (ih (envAgreeBelow_bind hag vid σ v)) (h v)⟩

theorem evalExistsVars_congr {R : Type} {U D : Nat → Type} {symLim : Nat}
    (vars : List (Nat × SmtSort)) {k₁ k₂ : VarEnv R U D → Prop} {env₁ env₂ : VarEnv R U D}
    (hag : EnvAgreeBelow symLim env₁ env₂)
    (hk : ∀ e₁ e₂, EnvAgreeBelow symLim e₁ e₂ → (k₁ e₁ ↔ k₂ e₂)) :
    evalExistsVars vars k₁ env₁ = evalExistsVars vars k₂ env₂ := by
  induction vars generalizing env₁ env₂ with
  | nil => exact propext (hk env₁ env₂ hag)
  | cons vp _ ih =>
    rcases vp with ⟨vid, σ⟩; apply propext; dsimp only [evalExistsVars]
    exact ⟨fun ⟨v, hv⟩ => ⟨v, Eq.mp (ih (envAgreeBelow_bind hag vid σ v)) hv⟩,
      fun ⟨v, hv⟩ => ⟨v, Eq.mpr (ih (envAgreeBelow_bind hag vid σ v)) hv⟩⟩

private theorem evalNode_binder_congr_opt {p : Prob} {M : Model p.sig} {i symLim : Nat}
    {env₁ env₂ : VarEnv M.R M.U M.D}
    (hbind : ∀ v : { c : Nat // c < i }, v.1 < i → ∀ e₁ e₂, EnvAgreeBelow symLim e₁ e₂ →
      p.evalNode M v.1 e₁ = p.evalNode M v.1 e₂) (hag : EnvAgreeBelow symLim env₁ env₂)
    (q : List (Nat × SmtSort) → (VarEnv M.R M.U M.D → Prop) → VarEnv M.R M.U M.D → Prop)
    (hc : ∀ vars {k₁ k₂ e₁ e₂}, EnvAgreeBelow symLim e₁ e₂ →
      (∀ a b, EnvAgreeBelow symLim a b → (k₁ a ↔ k₂ b)) → q vars k₁ e₁ = q vars k₂ e₂)
    (bCh : List { c : Nat // c < i }) :
    (splitBoundedInitLast? bCh >>= fun (bVars, bBody) => p.resolveBinderVars?
      (bVars.map Subtype.val) >>= fun vars => some (⟨.bool,
        q vars (fun e => dynHolds (p.evalNode M bBody.1 e)) env₁⟩ : DynVal M.R M.U M.D)) =
    (splitBoundedInitLast? bCh >>= fun (bVars, bBody) => p.resolveBinderVars?
      (bVars.map Subtype.val) >>= fun vars => some (⟨.bool,
        q vars (fun e => dynHolds (p.evalNode M bBody.1 e)) env₂⟩ : DynVal M.R M.U M.D)) := by
  rcases splitBoundedInitLast? bCh with _ | ⟨bVars, bBody⟩; · rfl
  simp only [bind, Option.bind]
  rcases p.resolveBinderVars? (bVars.map Subtype.val) with _ | vars; · rfl
  dsimp only
  rw [hc vars hag fun _ _ he => by rw [hbind bBody bBody.2 _ _ he]]

/-- Nodes `< nodeLim` referencing only symbols `< symLim` evaluate identically under any two
`VarEnv`s that agree below `symLim` (even across inner `forallOp`/`existsOp` binders). -/
theorem Prob.evalNode_env_agree {p : Prob} {M : Model p.sig} {nodeLim symLim : Nat}
    (hno : NoVarGe p nodeLim symLim) :
    ∀ {i : Nat}, i < nodeLim → ∀ {env₁ env₂ : VarEnv M.R M.U M.D},
      EnvAgreeBelow symLim env₁ env₂ → p.evalNode M i env₁ = p.evalNode M i env₂ := by
  intro i; induction i using Nat.strongRecOn with
  | ind i ih =>
    intro hiLim env₁ env₂ hag
    rw [Prob.evalNode_eq p M i env₁, Prob.evalNode_eq p M i env₂]
    unfold evalNodeStep; dsimp only; congr 1
    rcases hr : p.nodes[i]? with _ | r; · rfl
    simp only [bind, Option.bind]
    rcases hop : NodeOp.ofUInt16? r.op with _ | op; · rfl
    dsimp only
    have hmapL : ∀ bs : List { c : Nat // c < i },
        (bs.map fun ⟨c, _⟩ => p.evalNode M c env₁) =
        (bs.map fun ⟨c, _⟩ => p.evalNode M c env₂) := fun bs =>
      List.map_congr_left fun ⟨c, hc⟩ _ => ih c hc (Nat.lt_trans hc hiLim) hag
    cases har : r.ar with
    | literal | inline0 => rfl
    | symRef =>
      dsimp only
      by_cases h1 : op != .symRef || r.a1 != 0
      · simp only [h1, ↓reduceIte]
      · simp only [h1]
        by_cases hSym : r.a0.toNat < p.syms.size
        · simp only [hSym, ↓reduceDIte]
          by_cases hAr : p.syms[r.a0.toNat].arity != 0
          · simp only [hAr, ↓reduceIte]
          · simp only [hAr]
            by_cases hKind : p.syms[r.a0.toNat].kind == .varSym
            · simp only [hKind, ↓reduceIte, hag r.a0.toNat (hno i hiLim r hr har)]
            · simp only [hKind]; try rfl
        · simp only [hSym, ↓reduceDIte]
    | symApp =>
      dsimp only
      by_cases h1 : op != .symApp || r.a1.toNat < 2 || r.a0.toNat + r.a1.toNat > p.pool.size
      · simp only [h1, ↓reduceIte]
      · simp only [h1]
        by_cases hOff : r.a0.toNat < p.pool.size
        · simp only [hOff, ↓reduceDIte]
          by_cases hSym : p.pool[r.a0.toNat].toNat < p.syms.size
          · simp only [hSym, ↓reduceDIte]; try dsimp only [bind, Option.bind]
            rcases extractBoundedPoolChildren? p.pool i (r.a0.toNat + 1) (r.a1.toNat - 1) with
              _ | bArgs <;> try rfl
            dsimp only; rw [hmapL bArgs]
          · simp only [hSym, ↓reduceDIte]
        · simp only [hOff, ↓reduceDIte]
    | inline1 =>
      dsimp only; by_cases hc0 : r.a0.toNat < i
      · simp only [hc0, ↓reduceDIte, ih r.a0.toNat hc0 (Nat.lt_trans hc0 hiLim) hag]
      · simp only [hc0, ↓reduceDIte]
    | inline2 =>
      dsimp only; by_cases hc0 : r.a0.toNat < i <;> by_cases hc1 : r.a1.toNat < i
      · simp only [hc0, hc1, ↓reduceDIte, ih r.a0.toNat hc0 (Nat.lt_trans hc0 hiLim) hag,
          ih r.a1.toNat hc1 (Nat.lt_trans hc1 hiLim) hag]
      all_goals simp only [hc0, hc1, ↓reduceDIte]
    | pooled =>
      dsimp only
      rcases extractBoundedPoolChildren? p.pool i r.a0.toNat r.a1.toNat with _ | bCh <;> try rfl
      dsimp only
      have hbi : ∀ v : { c : Nat // c < i }, v.1 < i → ∀ e₁ e₂, EnvAgreeBelow symLim e₁ e₂ →
          p.evalNode M v.1 e₁ = p.evalNode M v.1 e₂ := fun v hv _ _ he =>
        ih v.1 hv (Nat.lt_trans hv hiLim) he
      by_cases hfa : op == .forallOp
      · simp only [hfa, ↓reduceIte]
        exact evalNode_binder_congr_opt hbi hag evalForallVars
          (fun vars {_ _ _ _} ha hk => evalForallVars_congr vars ha hk) bCh
      · simp only [hfa, Bool.false_eq_true, ↓reduceIte]
        by_cases hex : op == .existsOp
        · simp only [hex, ↓reduceIte]
          exact evalNode_binder_congr_opt hbi hag evalExistsVars
            (fun vars {_ _ _ _} ha hk => evalExistsVars_congr vars ha hk) bCh
        · simp only [hex, Bool.false_eq_true, ↓reduceIte, hmapL bCh]

theorem funAppDyn_eq_of_funSig_eq {R : Type} {U D : Nat → Type}
    {f₁ f₂ : FunSig} (hf : f₁ = f₂)
    (fn₁ : FunVal R U D f₁.args f₁.ret) (fn₂ : FunVal R U D f₂.args f₂.ret)
    (hfn : hf ▸ fn₁ = fn₂) (def₁ : Value R U D f₁.ret) (def₂ : Value R U D f₂.ret)
    (hdef : hf ▸ def₁ = def₂) (vals : List (DynVal R U D)) :
    (match castDynArgs? f₁.args vals with
     | some a => (⟨f₁.ret, FunVal.apply fn₁ a⟩ : DynVal R U D) | none => ⟨f₁.ret, def₁⟩) =
    (match castDynArgs? f₂.args vals with
     | some a => (⟨f₂.ret, FunVal.apply fn₂ a⟩ : DynVal R U D) | none => ⟨f₂.ret, def₂⟩) := by
  subst hf; subst hfn; subst hdef; rfl

theorem resolveSortsTotal_step (rs : List SortRec) (acc : Array SmtSort) :
    ArrayPrefix acc (resolveSortsTotal rs acc) ∧
    (resolveSortsTotal rs acc).size = acc.size + rs.length := by
  induction rs generalizing acc with
  | nil => exact ⟨arrayPrefix_refl acc, by rfl⟩
  | cons r rs ih =>
    rcases ih (acc.push (resolveSortRecTotal acc r)) with ⟨hpfx, hsz⟩
    refine ⟨arrayPrefix_trans (arrayPrefix_push acc _) hpfx, ?_⟩
    dsimp only [resolveSortsTotal]
    rw [hsz, Array.size_push]
    simp [Nat.add_right_comm, Nat.add_assoc]

theorem resolveSortsTotal_append (xs ys : List SortRec) (acc : Array SmtSort) :
    resolveSortsTotal (xs ++ ys) acc = resolveSortsTotal ys (resolveSortsTotal xs acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons _ _ ih => dsimp only [List.cons_append, resolveSortsTotal]; rw [ih]

end

/-! ## 5. Verified Append-Only `ProbBuilder` Primitives & Specification Lemmas -/

@[expose] public section

/-- Structural hash-cons key for `PROB.NODE` deduplication (every hit is re-verified against
`ProbBuilder` records so soundness never depends on `Std.HashMap`). -/
inductive NodeCacheKey where
  | symRef (symId : UInt32) (sortId : SortId)
  | opNode (op : UInt16) (children : List TermId) (sortId : SortId)
  | raw    (tag : UInt16) (idx : UInt32) (sortId : SortId)
  deriving DecidableEq, Hashable, BEq

/-- Append-only `PROB` arena builder (`sorts`, `syms`, `nodes`, `pool`, `lits`). -/
structure ProbBuilder where
  sorts   : Array SortRec := #[]
  syms    : Array SymRec := #[]
  nodes   : Array NodeRec := #[]
  pool    : Array UInt32 := #[]
  lits    : Array UInt64 := #[]
  sortMap : Std.HashMap SmtSort SortId := {}
  nodeMap : Std.HashMap NodeCacheKey TermId := {}
  deriving Inhabited

/-- Exclusive `u32` capacity limit (`2^32`). -/
abbrev u32Limit : Nat := 4294967296

/-- `b₁` extends monotonically into `b₂` across all five `PROB` tables. -/
def BuilderExtends (b₁ b₂ : ProbBuilder) : Prop :=
  ArrayPrefix b₁.sorts b₂.sorts ∧ ArrayPrefix b₁.syms b₂.syms ∧
  ArrayPrefix b₁.nodes b₂.nodes ∧ ArrayPrefix b₁.pool b₂.pool ∧ ArrayPrefix b₁.lits b₂.lits

/-- `b`'s tables are prefixes of the finalized `p : Prob`. -/
def MatchesFinal (b : ProbBuilder) (p : Prob) : Prop :=
  ArrayPrefix b.sorts p.sorts ∧ ArrayPrefix b.syms p.syms ∧
  ArrayPrefix b.nodes p.nodes ∧ ArrayPrefix b.pool p.pool ∧ ArrayPrefix b.lits p.lits

/-- Non-dependent symbol-bound invariant: `.symRef` nodes `< b.nodes.size` have `a0 < b.syms`. -/
def BuilderSymBound (b : ProbBuilder) : Prop :=
  ∀ j < b.nodes.size, ∀ r : NodeRec,
    b.nodes[j]? = some r → r.ar = .symRef → r.a0.toNat < b.syms.size

end

public section

/-- Validate a cached `SortId` against `Prob.sortOf`-style table resolution. -/
def checkCachedSortB (b : ProbBuilder) (sid : SortId) (want : SmtSort) : Bool :=
  let resolved := resolveSortsTotal b.sorts.toList #[]
  if _ : sid.toNat < b.sorts.size then (resolved[sid.toNat]?).getD .bool == want else false

/-- Return `some cached` iff `b.sortMap[s]?` hits a verified `SortId` denoting `s`. -/
def tryCachedSort? (b : ProbBuilder) (s : SmtSort) : Option SortId :=
  match b.sortMap[s]? with
  | some sid => if checkCachedSortB b sid s then some sid else none
  | none => none

/-- Append a fresh `SortRec` at `sid = b.sorts.size` and cache `s ↦ sid`. -/
def pushFreshSort (b : ProbBuilder) (s : SmtSort) (kind : SortKind) (a w3 : UInt32) :
    Except String (ProbBuilder × SortId) :=
  if b.sorts.size ≥ u32Limit then .error "CPC1 PROB sort table exceeds u32 capacity"
  else
    let sid := UInt32.ofNat b.sorts.size
    let sr : SortRec := { self := sid, kind, a, b := w3 }
    .ok ({ b with sorts := b.sorts.push sr, sortMap := b.sortMap.insert s sid }, sid)

/-- Intern an atomic sort (`.bool`, `.int`, `.real`, `.char`) with `a = b = 0`. -/
def internAtomicSort (b : ProbBuilder) (s : SmtSort) (kind : SortKind) :
    Except String (ProbBuilder × SortId) :=
  match tryCachedSort? b s with
  | some sid => .ok (b, sid)
  | none => pushFreshSort b s kind 0 0

private def internSortAux : SmtSort → ProbBuilder → Except String (ProbBuilder × SortId)
  | .bool => fun b => internAtomicSort b .bool .bool
  | .int  => fun b => internAtomicSort b .int .int
  | .real => fun b => internAtomicSort b .real .real
  | .char => fun b => internAtomicSort b .char .char
  | .bv w => fun b =>
    match tryCachedSort? b (.bv w) with
    | some sid => .ok (b, sid)
    | none =>
      if 1 ≤ w && w < maxBvWidth then pushFreshSort b (.bv w) .bv (UInt32.ofNat w) 0
      else .error s!"invalid BitVec sort width {w}"
  | .usort uid => fun b =>
    match tryCachedSort? b (.usort uid) with
    | some sid => .ok (b, sid)
    | none =>
      if uid < u32Limit then pushFreshSort b (.usort uid) .usort (UInt32.ofNat uid) 0
      else .error "USORT ordinal exceeds u32 capacity"
  | .array iS eS => fun b =>
    match tryCachedSort? b (.array iS eS) with
    | some sid => .ok (b, sid)
    | none => do
      let (b1, iId) ← internSortAux iS b
      let (b2, eId) ← internSortAux eS b1
      pushFreshSort b2 (.array iS eS) .array iId eId
  | .seq eS => fun b =>
    match tryCachedSort? b (.seq eS) with
    | some sid => .ok (b, sid)
    | none => do let (b1, eId) ← internSortAux eS b; pushFreshSort b1 (.seq eS) .seq eId 0
  | .regLan => fun _ => .error "RegLan sort is outside Phase 0 PROB fragment"
  | .dt _   => fun _ => .error "Datatype sort is outside Phase 0 PROB fragment"
termination_by structural s => s

/-- Intern an `SmtSort` in topological order (`child < self`), returning `(builder', SortId)`. -/
def internSort (s : SmtSort) (b : ProbBuilder) : Except String (ProbBuilder × SortId) :=
  internSortAux s b

/-- Intern a list of `SmtSort`s sequentially. -/
def internSortList (b : ProbBuilder) : List SmtSort → Except String (ProbBuilder × List SortId)
  | [] => .ok (b, [])
  | s :: ss => do
    let (b1, id1) ← internSort s b
    let (b2, ids) ← internSortList b1 ss
    .ok (b2, id1 :: ids)

/-- Intern uninterpreted sorts `0 ..< total` into `PROB.SORT`. -/
def internDeclaredUsorts (b : ProbBuilder) (cur total : Nat) : Except String ProbBuilder :=
  if cur < total then do
    let (b1, _) ← internSort (.usort cur) b
    internDeclaredUsorts b1 (cur + 1) total
  else
    .ok b
termination_by total - cur

theorem nodeOp_not_forall_of_nobind {op : NodeOp} (h : isBinderNodeOp op = false) :
    (op == .forallOp) = false :=
  Bool.eq_false_iff.mpr fun heq => by rcases (NodeOp.beq_iff _ _).mp heq with rfl; cases h

theorem nodeOp_not_exists_of_nobind {op : NodeOp} (h : isBinderNodeOp op = false) :
    (op == .existsOp) = false :=
  Bool.eq_false_iff.mpr fun heq => by rcases (NodeOp.beq_iff _ _).mp heq with rfl; cases h

theorem builderExtends_refl (b : ProbBuilder) : BuilderExtends b b :=
  ⟨arrayPrefix_refl _, arrayPrefix_refl _, arrayPrefix_refl _,
   arrayPrefix_refl _, arrayPrefix_refl _⟩

theorem builderExtends_trans {b₁ b₂ b₃ : ProbBuilder}
    (h12 : BuilderExtends b₁ b₂) (h23 : BuilderExtends b₂ b₃) : BuilderExtends b₁ b₃ :=
  ⟨arrayPrefix_trans h12.1 h23.1, arrayPrefix_trans h12.2.1 h23.2.1,
   arrayPrefix_trans h12.2.2.1 h23.2.2.1, arrayPrefix_trans h12.2.2.2.1 h23.2.2.2.1,
   arrayPrefix_trans h12.2.2.2.2 h23.2.2.2.2⟩

theorem matchesFinal_of_extends {b₁ b₂ : ProbBuilder} {p : Prob}
    (hext : BuilderExtends b₁ b₂) (hm : MatchesFinal b₂ p) : MatchesFinal b₁ p :=
  ⟨arrayPrefix_trans hext.1 hm.1, arrayPrefix_trans hext.2.1 hm.2.1,
   arrayPrefix_trans hext.2.2.1 hm.2.2.1, arrayPrefix_trans hext.2.2.2.1 hm.2.2.2.1,
   arrayPrefix_trans hext.2.2.2.2 hm.2.2.2.2⟩

theorem symBound_of_eq_nodes_syms {b b1 : ProbBuilder}
    (hsb : BuilderSymBound b) (hsym : b1.syms = b.syms) (hnod : b1.nodes = b.nodes) :
    BuilderSymBound b1 := by unfold BuilderSymBound; rw [hnod, hsym]; exact hsb

theorem noVarGe_of_symBound {b : ProbBuilder} {p : Prob}
    (hsb : BuilderSymBound b) (hm : MatchesFinal b p) :
    NoVarGe p b.nodes.size b.syms.size := fun j hj r hr => by
  have hb : b.nodes[j]? = some r := by
    rw [Array.getElem?_eq_getElem hj, hm.2.2.1.2 j hj] at *; exact hr
  exact hsb j hj r hb

theorem resolveSortsTotal_mono {s1 s2 : Array SortRec} (hp : ArrayPrefix s1 s2) :
    ArrayPrefix (resolveSortsTotal s1.toList #[]) (resolveSortsTotal s2.toList #[]) := by
  rcases arrayPrefix_toList_append hp with ⟨tl, htl⟩; rw [htl, resolveSortsTotal_append]
  exact (resolveSortsTotal_step tl (resolveSortsTotal s1.toList #[])).1

theorem sortOf_eq_of_matchesFinal {b : ProbBuilder} {p : Prob}
    (hm : MatchesFinal b p) {sid : Nat} (hsid : sid < b.sorts.size) :
    p.sortOf sid = ((resolveSortsTotal b.sorts.toList #[])[sid]?).getD .bool := by
  have hsz : (resolveSortsTotal b.sorts.toList #[]).size = b.sorts.size := by
    simpa using (resolveSortsTotal_step b.sorts.toList #[]).2
  have hsid' : sid < (resolveSortsTotal b.sorts.toList #[]).size := by omega
  unfold Prob.sortOf Prob.resolvedSorts
  rw [(resolveSortsTotal_mono hm.1).2 sid hsid', Array.getElem?_eq_getElem hsid']

private theorem tryCachedSort?_spec {b : ProbBuilder} {s : SmtSort} {sid : SortId}
    (h : tryCachedSort? b s = some sid) :
    sid.toNat < b.sorts.size ∧
    ((resolveSortsTotal b.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  dsimp only [tryCachedSort?] at h
  rcases hmap : b.sortMap[s]? with _ | cid
  · rw [hmap] at h; cases h
  · rw [hmap] at h; dsimp only at h
    peel1 h => _ hchk
    cases h
    dsimp only [checkCachedSortB] at hchk
    by_cases hlt : sid.toNat < b.sorts.size
    · exact ⟨hlt, by simp only [hlt, ↓reduceDIte] at hchk; exact beq_iff_eq.mp hchk⟩
    · simp only [hlt, ↓reduceDIte] at hchk; cases hchk

private theorem cachedSort_spec {b b' : ProbBuilder} {s : SmtSort} {sid cid : SortId}
    (hc : tryCachedSort? b s = some cid)
    (h : (Except.ok (b, cid) : Except String (ProbBuilder × SortId)) = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧ sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
  exact ⟨builderExtends_refl b, rfl, rfl, tryCachedSort?_spec hc⟩

private theorem internSort_resolved_in {b1 b2 : ProbBuilder} {sid : SortId} {s : SmtSort}
    (hlt1 : sid.toNat < b1.sorts.size)
    (hval : ((resolveSortsTotal b1.sorts.toList #[])[sid.toNat]?).getD .bool = s)
    (hpfx : ArrayPrefix b1.sorts b2.sorts) :
    sid.toNat < (resolveSortsTotal b2.sorts.toList #[]).size ∧
    (resolveSortsTotal b2.sorts.toList #[])[sid.toNat]'(by
      have := (resolveSortsTotal_step b2.sorts.toList #[]).2; have := hpfx.1
      simp only [Array.length_toList] at *; omega) = s := by
  have hsz1 := (resolveSortsTotal_step b1.sorts.toList #[]).2
  have hsz2 := (resolveSortsTotal_step b2.sorts.toList #[]).2
  have hhlt : sid.toNat < (resolveSortsTotal b1.sorts.toList #[]).size := by simp at *; omega
  have hlt2 : sid.toNat < (resolveSortsTotal b2.sorts.toList #[]).size := by
    have := hpfx.1; simp at *; omega
  refine ⟨hlt2, ?_⟩
  rw [Option.some.inj ((Array.getElem?_eq_getElem hlt2).symm.trans
    ((resolveSortsTotal_mono hpfx).2 sid.toNat hhlt))]
  simpa [Array.getElem?_eq_getElem hhlt] using hval

private theorem pushFreshSort_spec {b b' : ProbBuilder} {s : SmtSort} {kind : SortKind}
    {a w3 : UInt32} {sid : SortId}
    (hres : b.sorts.size < u32Limit → resolveSortRec? (resolveSortsTotal b.sorts.toList #[])
      { self := UInt32.ofNat b.sorts.size, kind, a, b := w3 } = some s)
    (h : pushFreshSort b s kind a w3 = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧ sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  unfold pushFreshSort at h; peel1 h => _ hlt
  simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨rfl, rfl⟩
  have hltCap : b.sorts.size < u32Limit := Nat.lt_of_not_le hlt
  have hsidNat : (UInt32.ofNat b.sorts.size).toNat = b.sorts.size := Nat.mod_eq_of_lt hltCap
  have haccSz := (resolveSortsTotal_step b.sorts.toList #[]).2
  simp only [Array.length_toList, Array.size_empty, Nat.zero_add] at haccSz
  refine ⟨⟨arrayPrefix_push _ _, arrayPrefix_refl _, arrayPrefix_refl _,
    arrayPrefix_refl _, arrayPrefix_refl _⟩, rfl, rfl, by simp [hsidNat], ?_⟩
  dsimp only; rw [Array.toList_push, resolveSortsTotal_append]
  change (((resolveSortsTotal b.sorts.toList #[]).push
    (resolveSortRecTotal _ _))[(UInt32.ofNat b.sorts.size).toNat]?).getD .bool = s
  have hrec : resolveSortRecTotal (resolveSortsTotal b.sorts.toList #[])
      { self := UInt32.ofNat b.sorts.size, kind, a, b := w3 } = s := by
    dsimp only [resolveSortRecTotal]; rw [hres hltCap]; rfl
  rw [hrec, hsidNat, ← haccSz, Array.getElem?_push]; simp

private theorem internAtomicSort_spec {b b' : ProbBuilder} {s : SmtSort} {kind : SortKind}
    {sid : SortId} (hkind : ∀ acc : Array SmtSort, acc.size < u32Limit →
      resolveSortRec? acc { self := UInt32.ofNat acc.size, kind, a := 0, b := 0 } = some s)
    (h : internAtomicSort b s kind = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧ sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  dsimp only [internAtomicSort] at h
  rcases hc : tryCachedSort? b s with _ | _
  · rw [hc] at h; dsimp only at h
    refine pushFreshSort_spec (fun hlt => ?_) h
    have haccSz := (resolveSortsTotal_step b.sorts.toList #[]).2
    simp only [Array.length_toList, Array.size_empty, Nat.zero_add] at haccSz
    rw [← haccSz] at hlt ⊢; exact hkind _ hlt
  · rw [hc] at h; exact cachedSort_spec hc h

private theorem resolveSortsTotal_self_id (sorts : Array SortRec) (h : sorts.size < u32Limit) :
    (UInt32.ofNat sorts.size).toNat = (resolveSortsTotal sorts.toList #[]).size := by
  simpa [(resolveSortsTotal_step sorts.toList #[]).2] using Nat.mod_eq_of_lt h

theorem internSort_spec (s : SmtSort) (b : ProbBuilder) {b' : ProbBuilder} {sid : SortId}
    (h : internSort s b = .ok (b', sid)) :
    BuilderExtends b b' ∧ b'.syms = b.syms ∧ b'.nodes = b.nodes ∧ sid.toNat < b'.sorts.size ∧
    ((resolveSortsTotal b'.sorts.toList #[])[sid.toNat]?).getD .bool = s := by
  induction s generalizing b b' sid with
  | bool | int | real | char =>
    exact internAtomicSort_spec (fun acc hlt => by
      dsimp only [resolveSortRec?]
      have hmod : (UInt32.ofNat acc.size).toNat = acc.size := Nat.mod_eq_of_lt hlt
      rw [hmod]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]; rfl) h
  | bv w =>
    dsimp only [internSort, internSortAux] at h
    rcases hc : tryCachedSort? b (.bv w) with _ | _
    · rw [hc] at h; dsimp only at h; peel1 h => _ hw
      have hw' : 1 ≤ w ∧ w < maxBvWidth := by
        simpa [Bool.and_eq_true, decide_eq_true_eq] using hw
      have hmod : (UInt32.ofNat w).toNat = w :=
        Nat.mod_eq_of_lt (Nat.lt_trans hw'.2 (by decide : maxBvWidth < u32Limit))
      refine pushFreshSort_spec (fun hlt => ?_) h
      dsimp only [resolveSortRec?]
      rw [resolveSortsTotal_self_id b.sorts hlt]
      simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hmod, Bool.and_eq_true,
        decide_eq_true_eq, hw', and_self, beq_self_eq_true]
    · rw [hc] at h; exact cachedSort_spec hc h
  | usort uid =>
    dsimp only [internSort, internSortAux] at h
    rcases hc : tryCachedSort? b (.usort uid) with _ | _
    · rw [hc] at h; dsimp only at h; peel1 h => _ huid; refine pushFreshSort_spec (fun hlt => ?_) h
      dsimp only [resolveSortRec?]
      have hmod : (UInt32.ofNat uid).toNat = uid := Nat.mod_eq_of_lt huid
      rw [resolveSortsTotal_self_id b.sorts hlt, hmod]
      simp only [bne_self_eq_false, beq_self_eq_true, Bool.false_eq_true, ↓reduceIte]
    · rw [hc] at h; exact cachedSort_spec hc h
  | array iS eS ihI ihE =>
    dsimp only [internSort, internSortAux] at h
    rcases hc : tryCachedSort? b (.array iS eS) with _ | _
    · rw [hc] at h; dsimp only [bind, Except.bind] at h
      peel1 h => ⟨b1, iId⟩ hi; peel1 h => ⟨b2, eId⟩ he
      rcases ihI b hi with ⟨hext1, hsym1, hnod1, hiLt, hiVal⟩
      rcases ihE b1 he with ⟨hext2, hsym2, hnod2, heLt, heVal⟩
      rcases internSort_resolved_in hiLt hiVal hext2.1 with ⟨hiLt2, hiInB2⟩
      rcases internSort_resolved_in heLt heVal (arrayPrefix_refl _) with ⟨heLt2, heInB2⟩
      rcases pushFreshSort_spec (fun hlt => by
        dsimp only [resolveSortRec?]
        rw [resolveSortsTotal_self_id _ hlt]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, hiLt2, ↓reduceDIte, heLt2]
        rw [hiInB2, heInB2]) h with
        ⟨hext3, hsym3, hnod3, hlt3, hval3⟩
      exact ⟨builderExtends_trans hext1 (builderExtends_trans hext2 hext3),
        by rw [hsym3, hsym2, hsym1], by rw [hnod3, hnod2, hnod1], hlt3, hval3⟩
    · rw [hc] at h; exact cachedSort_spec hc h
  | seq eS ihE =>
    dsimp only [internSort, internSortAux] at h
    rcases hc : tryCachedSort? b (.seq eS) with _ | _
    · rw [hc] at h; dsimp only [bind, Except.bind] at h; peel1 h => ⟨b1, eId⟩ he
      rcases ihE b he with ⟨hext1, hsym1, hnod1, heLt, heVal⟩
      rcases internSort_resolved_in heLt heVal (arrayPrefix_refl _) with ⟨heLt1, heInB1⟩
      rcases pushFreshSort_spec (fun hlt => by
        dsimp only [resolveSortRec?]
        rw [resolveSortsTotal_self_id _ hlt]
        simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, heLt1, ↓reduceDIte]
        simp only [beq_self_eq_true, ↓reduceIte, heInB1]) h with
        ⟨hext2, hsym2, hnod2, hlt2, hval2⟩
      exact ⟨builderExtends_trans hext1 hext2,
        by rw [hsym2, hsym1], by rw [hnod2, hnod1], hlt2, hval2⟩
    · rw [hc] at h; exact cachedSort_spec hc h
  | regLan | dt _ => dsimp only [internSort, internSortAux] at h; cases h

theorem internSortList_nodes_eq (ss : List SmtSort) :
    ∀ {b b' : ProbBuilder} {ids : List SortId},
      internSortList b ss = .ok (b', ids) → b'.nodes = b.nodes
  | _, _, _, h => by
    cases ss with
    | nil => dsimp only [internSortList] at h; cases h; rfl
    | cons s tail =>
      dsimp only [internSortList, bind, Except.bind] at h; peel_det h
      cases h
      rw [internSortList_nodes_eq tail (by assumption),
        (internSort_spec s _ (by assumption)).2.2.1]

theorem internDeclaredUsorts_nodes_eq (cur total : Nat) :
    ∀ {b b' : ProbBuilder},
      internDeclaredUsorts b cur total = .ok b' → b'.nodes = b.nodes := by
  intro b b' h; rw [internDeclaredUsorts] at h; peel_det h
  · rw [internDeclaredUsorts_nodes_eq (cur + 1) total (by assumption),
      (internSort_spec (.usort cur) b (by assumption)).2.2.1]
  · simp only [Except.ok.injEq] at h; rw [← h]
termination_by total - cur

end

end LeanQbe.T.Examples.Cpc.Wire
