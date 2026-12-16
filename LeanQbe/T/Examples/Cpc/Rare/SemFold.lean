/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.Rare.Rom
public import LeanQbe.T.Examples.Cpc.Dag.Sound
import Init.Omega
import LeanQbe.T.Logic.PeelTactics
meta import LeanQbe.T.Logic.PeelTactics

/-!
# Semantic Operators, Folding & Inversion Library for RARE (`Cpc.Rare.SemFold`)

Split from `Cpc.Rare.Sem` (`<= 1,400L`) to bound file size and separate pure theory-model
definitions and tactic-support inversion lemmas from `Dag.DagView` / VM soundness proofs:

1. `toRareDagView` — views any combined `Dag.DagView` (`PROB ‖ CERT`) as a `Rare.DagView`.
2. `SemInst`, `PatDenotes`, `SemGuardHolds`, `Rule.Sound`, `RewriteRule.Sound`, `VerifiedRule`,
   `VerifiedRewriteRule`, `SemRomSound`, and variadic/binary/indexed operator dispatchers.
3. BitVec limb & operator-family helper lemmas (`limbsToNat_lt_of_bvLitCanonicalB`, etc.).
4. Supporting combinators, `foldLeft1` monoid laws, and `PatDenotes` / `evalPatPureOp?` inversion
   theorems backing `Cpc.Rare.Tactics`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Cpc.Rare

open LeanQbe.T.Examples.Cpc
open LeanQbe.T.Examples.Cpc.SmtLib2
open LeanQbe.T.Examples.Cpc.Wire

@[expose] public section

/-! ## 1. `Dag.DagView → Rare.DagView` Bridge -/

/-- Coarse RARE `SortTag` extracted from an SMT-LIB 2.6 `SmtSort`. -/
def sortTagOfSmtSort : SmtSort → SortTag
  | .bool => .bool
  | .int => .int
  | .real => .real
  | .bv _ => .bv
  | .seq _ => .seq
  | .char => .other 1
  | .regLan => .other 2
  | .usort _ => .other 3
  | .array _ _ => .other 4
  | .dt _ => .other 5

/-- Bit-width of an `SmtSort` (`w` for `.bv w`, `0` otherwise). -/
def smtBvWidth : SmtSort → Nat
  | .bv w => w
  | _ => 0

/-- Extract `(width, value)` from a canonical `.bvLit` node in `d : Dag.DagView`. -/
def rareBvLitConst? (d : Dag.DagView) (nid : Nat) : Option (Nat × Nat) := do
  let r ← d.nodeRec? nid
  let localLits := d.litsForNode nid
  if r.ar != .literal || r.op != NodeOp.bvLit.toUInt16 ||
      r.a0.toNat + r.a1.toNat > localLits.size then
    none
  else
    match d.nodeSort nid with
    | .bv w =>
      if w == 0 then none
      else
        let limbs ← extractLitLimbs? localLits r.a0.toNat r.a1.toNat
        if bvLitCanonicalB w limbs then some (w, limbsToNat limbs) else none
    | _ => none

/-- Constant integer representation visible to RARE literal guards (`intPos`/`intNeg`/`bvLit`). -/
def rareNodeConst (d : Dag.DagView) (nid : Nat) : Option Int :=
  match d.intLitAt? nid with
  | some z => some z
  | none =>
    match rareBvLitConst? d nid with
    | some (_, n) => some (Int.ofNat n)
    | none => none

/-- Empty/nil-element predicate for variadic RARE operators over `Dag.DagView`. -/
def rareNodeIsNil (d : Dag.DagView) (op : UInt16) (nid : Nat) : Bool :=
  match NodeOp.ofUInt16? op, d.nodeRec? nid with
  | some sop, some r =>
    let f := false
    let bvC (p : Nat → Nat → Bool) : Bool :=
      match rareBvLitConst? d nid with | some (w, n) => 0 < w && p w n | none => false
    let bv0 := bvC fun _ n => n == 0
    let fls := r.ar == .inline0 && r.op == NodeOp.boolFalse.toUInt16
    NodeOp.casesOn sop
      f f f f f f f f f (r.ar == .inline0 && r.op == NodeOp.boolTrue.toUInt16) fls fls f f f f f f
      (d.intLitAt? nid == some 0) f (d.intLitAt? nid == some 1) f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f (bvC fun w n => n == 2 ^ w - 1) bv0 bv0 f f f bv0 f
      (bvC fun _ n => n == 1) f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f
  | _, _ => false

/-- Present a combined `PROB ‖ CERT` `Dag.DagView` as a `Rare.DagView` for the RARE VM. -/
def toRareDagView (d : Dag.DagView) : DagView :=
  { nodeOp := d.nodeOpCode
    nodeArgs := fun nid => match d.nodeChildren? nid with | some cs => cs.toArray | none => #[]
    nodeBitWidth := d.nodeBitWidth
    nodeConst := rareNodeConst d
    nodeSort := fun nid => sortTagOfSmtSort (d.nodeSort nid)
    nodeSortId := d.nodeSortId
    nodeIsNil := rareNodeIsNil d }

/-! ## 2. Theory-Model Instantiation & Pattern Denotation -/

/-- Signature-independent semantic instantiation of RARE registers against a `TheoryModel`. -/
structure SemInst (tm : TheoryModel) : Type where
  terms : Nat → Option (DynVal tm.R tm.U tm.D) := fun _ => none
  wilds : Nat → Option (DynVal tm.R tm.U tm.D) := fun _ => none
  lists : Nat → Option (List (DynVal tm.R tm.U tm.D)) := fun _ => none
  nums  : Nat → Option Nat := fun _ => none

/-- Lift a matched `Rare.Subst` over `Dag.DagView` into a `SemInst (toTheoryModel M)`. -/
noncomputable def Subst.toSemInst (d : Dag.DagView) (M : Model d.sig)
    (σ : Subst) (env : VarEnv M.R M.U M.D) : SemInst (toTheoryModel M) :=
  { terms := fun r => (σ.terms r).map fun tid => d.evalDagNode M tid env
    wilds := fun w => (σ.wilds w).map fun tid => d.evalDagNode M tid env
    lists := fun l => (σ.lists l).map fun tids => tids.map fun tid => d.evalDagNode M tid env
    nums  := σ.nums }

/-- Nullary pure constants allowed in `Pat.const`. -/
def isRareConstOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f true true f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f

/-- Variadic associative operators allowed in `Pat.appv` and `rareNodeIsNil`. -/
def isVariadicOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f true true true f f f f f f true f true f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f true true true f f f true f true f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f

/-- Indexed bit-vector operators whose numeral parameters are `Int.ofNat` children. -/
def isIndexedBvOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f true true true true true true f f f f f f f f f f
    f f f f f true f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f

/-- Non-binder, sort-unambiguous theory operators permitted inside `Pat.app`. -/
def isRarePureOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f true true f f f f true true true true true true true true true true true true true true
    true true true true true true true true true true true true true true true true true true true
    true true true true true f true true true true true true true true true true true true true
    true true true true true true true true true true true true true true true true true true true
    true true true true true true true true true true true true true true true true true f true
    true true true true f f f f f f f true true true f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f

/-- Pure theory-model evaluator for `Pat.app` and non-empty `Pat.appv` nodes. -/
noncomputable def evalPatPureOp? (tm : TheoryModel) (op : NodeOp)
    (vals : List (DynVal tm.R tm.U tm.D)) : Option (DynVal tm.R tm.U tm.D) :=
  let t := evalTheoryOp? tm op .bool vals
  let idx1 (mk : Nat → ∀ (w : Nat), BitVec w → DynVal tm.R tm.U tm.D) :
      Option (DynVal tm.R tm.U tm.D) :=
    match vals with
    | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] => some (mk k w x)
    | _ => none
  NodeOp.casesOn op
    t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t
    t t t t t t t t t t t t t t t t t t t t t t
    (match vals with
     | [⟨.int, .ofNat hi⟩, ⟨.int, .ofNat lo⟩, ⟨.bv _, x⟩] =>
       some ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩
     | _ => none)
    (idx1 fun k w x => ⟨.bv (w + k), Ops.Bv.bvzeroExtend k x⟩)
    (idx1 fun k w x => ⟨.bv (w + k), Ops.Bv.bvsignExtend k x⟩)
    (idx1 fun k w x => ⟨.bv (w * k), Ops.Bv.bvrepeat k x⟩)
    (idx1 fun k w x => ⟨.bv w, Ops.Bv.bvrotateLeft k x⟩)
    (idx1 fun k w x => ⟨.bv w, Ops.Bv.bvrotateRight k x⟩) t t t t t t t t t t t t t t t
    (match vals with
     | [⟨.int, .ofNat w⟩, ⟨.int, n⟩] => some ⟨.bv w, Ops.Bv.intToBv w n⟩
     | _ => none)
    t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t t
    t t t t t t t t

/-- Semantic nil identity value for a variadic RARE operator `sop`. -/
def IsVariadicNil (tm : TheoryModel) (sop : NodeOp)
    (v : DynVal tm.R tm.U tm.D) : Prop :=
  let F := False
  let bvZ := ∃ w, 0 < w ∧ v = ⟨.bv w, 0#w⟩
  let bF := v = ⟨.bool, False⟩
  NodeOp.casesOn sop
    F F F F F F F F F (v = ⟨.bool, True⟩) bF bF F F F F F F (v = ⟨.int, 0⟩) F (v = ⟨.int, 1⟩) F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F
    (∃ w, 0 < w ∧ v = ⟨.bv w, BitVec.allOnes w⟩) bvZ bvZ F F F bvZ F
    (∃ w, 0 < w ∧ v = ⟨.bv w, BitVec.ofNat w 1⟩) F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F

/-- Denotation relation between variadic item values `dvs` and parent value `v`. -/
def AppvSemOp (tm : TheoryModel) (sop : NodeOp) (se : Bool)
    (dvs : List (DynVal tm.R tm.U tm.D)) (v : DynVal tm.R tm.U tm.D) : Prop :=
  (dvs = [] ∧ IsVariadicNil tm sop v) ∨
  (se = true ∧ dvs = [v]) ∨
  (1 ≤ dvs.length ∧ evalTheoryOp? tm sop .bool dvs = some v)

/-- Non-negative numeric constant semantics shared across `.int` and canonical `.bv` literals. -/
def SemNumVal {tm : TheoryModel} (n : Nat) (dv : DynVal tm.R tm.U tm.D) : Prop :=
  dv = ⟨.int, Int.ofNat n⟩ ∨
  ∃ w, 0 < w ∧ n < 2 ^ w ∧ dv = ⟨.bv w, BitVec.ofNat w n⟩

/-- Bounded literal value semantics for `Guard.glit`. -/
def SemLitVal {tm : TheoryModel} (w : Nat) (z : Int) (dv : DynVal tm.R tm.U tm.D) : Prop :=
  (w = 0 ∧ dv = ⟨.int, z⟩) ∨
  (0 < w ∧ 0 ≤ z ∧ z < 2 ^ w ∧ dv = ⟨.bv w, BitVec.ofNat w z.toNat⟩)

/-- Semantic interpretation of a RARE side condition guard under `SemInst`. -/
def SemGuardHolds (tm : TheoryModel) (si : SemInst tm) : Guard → Prop
  | .sort r kind =>
    ∃ v, si.terms r = some v ∧
      match kind with
      | .bool => v.1 = .bool
      | .int => v.1 = .int
      | .real => v.1 = .real
      | .seq => ∃ elem, v.1 = .seq elem
      | .bv rw => ∃ w, si.nums rw = some w ∧ 0 < w ∧ w < u64Limit ∧ v.1 = .bv w
      | .same r2 =>
        ∃ v2, si.terms r2 = some v2 ∧
          sortTagOfSmtSort v.1 = sortTagOfSmtSort v2.1 ∧ smtBvWidth v.1 = smtBvWidth v2.1
  | .numv rn r =>
    ∃ dv n, si.terms r = some dv ∧ si.nums rn = some n ∧ n < u64Limit ∧ SemNumVal n dv
  | .width rn r =>
    ∃ (w : Nat) (x : BitVec w), si.terms r = some ⟨.bv w, x⟩ ∧
      si.nums rn = some w ∧ 0 < w ∧ w < u64Limit
  | .gnum rel e1 e2 =>
    ∃ v1 v2, evalExpr si.nums e1 = some v1 ∧ evalExpr si.nums e2 = some v2 ∧
      evalNumRel rel v1 v2 = true
  | .glit pred r e =>
    ∃ dv w z, si.terms r = some dv ∧ SemLitVal w z dv ∧
      evalLitPred si.nums pred w z e = true

mutual

/-- Relational denotation `PatDenotes tm si pat v`: pattern `pat` evaluates under `si` to `v`. -/
def PatDenotes (tm : TheoryModel) (si : SemInst tm) : Pat → DynVal tm.R tm.U tm.D → Prop
  | .var r, dv => si.terms r = some dv
  | .wild w, dv => si.wilds w = some dv
  | .const c, dv =>
    ∃ sop, NodeOp.ofUInt16? c = some sop ∧ isRareConstOp sop = true ∧
      evalPatPureOp? tm sop [] = some dv
  | .num r, dv =>
    ∃ z : Int, dv = ⟨.int, z⟩ ∧ si.terms r = some dv
  | .numx e, dv =>
    ∃ v : Nat, evalExpr si.nums e = some v ∧ dv = ⟨.int, Int.ofNat v⟩
  | .bvlit rv rw, dv =>
    ∃ (w : Nat) (z : Int), 0 < w ∧ w < u64Limit ∧ 0 ≤ z ∧ z < 2 ^ w ∧
      dv = ⟨.bv w, BitVec.ofNat w z.toNat⟩ ∧ si.terms rv = some dv ∧ si.nums rw = some w
  | .bvx k e1 e2, dv =>
    ∃ (w : Nat) (z : Int), evalBvx si.nums k e1 e2 = some (w, z) ∧
      dv = ⟨.bv w, BitVec.ofNat w z.toNat⟩
  | .withGuard g body, dv =>
    SemGuardHolds tm si g ∧ PatDenotes tm si body dv
  | .list _, _ => False
  | .app op args, dv =>
    ∃ sop childDvs, NodeOp.ofUInt16? op = some sop ∧ isRarePureOp sop = true ∧
      PatListDenotes tm si args childDvs ∧ evalPatPureOp? tm sop childDvs = some dv
  | .appv op se items, dv =>
    ∃ sop childDvs, NodeOp.ofUInt16? op = some sop ∧ isVariadicOp sop = true ∧
      AppvItemsDenotes tm si items childDvs ∧ AppvSemOp tm sop se childDvs dv

/-- Fixed-arity pattern list denotation. -/
def PatListDenotes (tm : TheoryModel) (si : SemInst tm) :
    List Pat → List (DynVal tm.R tm.U tm.D) → Prop
  | [], dvs => dvs = []
  | p :: ps, dvs =>
    ∃ dv rest, dvs = dv :: rest ∧ PatDenotes tm si p dv ∧ PatListDenotes tm si ps rest

/-- Variadic `appv` item denotation supporting embedded `Pat.list` slices. -/
def AppvItemsDenotes (tm : TheoryModel) (si : SemInst tm) :
    List Pat → List (DynVal tm.R tm.U tm.D) → Prop
  | [], dvs => dvs = []
  | .list l :: rest, dvs =>
    ∃ slice tail, dvs = slice ++ tail ∧ si.lists l = some slice ∧ AppvItemsDenotes tm si rest tail
  | p :: rest, dvs =>
    ∃ dv tail, dvs = dv :: tail ∧ PatDenotes tm si p dv ∧ AppvItemsDenotes tm si rest tail

end

/-- Static check that every opcode in `Pat` is a valid, theory-supported operator. -/
def Pat.theoryWf : Pat → Bool
  | .var _ | .wild _ | .num _ | .numx _ | .bvlit _ _ | .bvx _ _ _ | .list _ => true
  | .withGuard _ body => body.theoryWf
  | .const c =>
    match NodeOp.ofUInt16? c with
    | some sop => isRareConstOp sop
    | none => false
  | .app op args =>
    (match NodeOp.ofUInt16? op with
     | some sop => isRarePureOp sop
     | none => false) && args.all Pat.theoryWf
  | .appv op _ items =>
    (match NodeOp.ofUInt16? op with
     | some sop => isVariadicOp sop
     | none => false) && items.all Pat.theoryWf

/-- Theory well-formedness check for `Rule`. -/
def Rule.theoryWf (r : Rule) : Bool :=
  r.concl.theoryWf && r.prems.all Pat.theoryWf

/-- Theory well-formedness check for `RewriteRule`. -/
def RewriteRule.theoryWf (rw : RewriteRule) : Bool :=
  rw.lhs.theoryWf && rw.rhs.theoryWf && rw.prems.all Pat.theoryWf

/-- Semantic soundness schema for general RARE rules (`prems ⊢ concl`) over all `TheoryModel`s. -/
def Rule.Sound (r : Rule) : Prop :=
  ∀ (tm : TheoryModel) (si : SemInst tm),
    (∀ g ∈ r.guards, SemGuardHolds tm si g) →
    (∀ p ∈ r.prems, ∃ vp, PatDenotes tm si p vp ∧ dynHolds vp) →
    ∀ vc, PatDenotes tm si r.concl vc → dynHolds vc

/-- Semantic soundness schema for RARE rewrite rules (`prems ⊢ lhs = rhs`). -/
def RewriteRule.Sound (rr : RewriteRule) : Prop :=
  ∀ (tm : TheoryModel) (si : SemInst tm),
    (∀ g ∈ rr.guards, SemGuardHolds tm si g) →
    (∀ p ∈ rr.prems, ∃ vp, PatDenotes tm si p vp ∧ dynHolds vp) →
    ∀ vL vR, PatDenotes tm si rr.lhs vL → PatDenotes tm si rr.rhs vR →
      vL.1 = vR.1 → vL = vR

/-- A verified RARE rule packaged with its syntactic, theory, and semantic soundness proofs. -/
structure VerifiedRule : Type where
  rule : Rule
  wf : rule.wf = true
  theoryWf : rule.theoryWf = true
  sound : rule.Sound

/-- A verified RARE rewrite rule packaged with syntactic, theory, and equality soundness proofs. -/
structure VerifiedRewriteRule : Type where
  rw : RewriteRule
  eqOp : UInt16 := NodeOp.eq.toUInt16
  wf : rw.wf eqOp = true
  theoryWf : rw.theoryWf = true
  sound : rw.Sound

/-- Bytecode ROM semantic soundness invariant over `Dag.DagView` and `TheoryModel`. -/
def SemRomSound (rom : ByteArray) : Prop :=
  ∀ (ruleId : Nat) (rmeta : RomEntryMeta) (ruleWords : List UInt32),
    romLookupEntry rom ruleId = some (rmeta, ruleWords) →
    ∃ r, decodeRomRule rom ruleId = some r ∧ r.wf = true ∧ r.theoryWf = true ∧ r.Sound

/-- Fold helper for variadic Core Boolean operators matching `evalTheoryOp?`. -/
noncomputable def boolVariadicFold (sop : NodeOp) (ps : List Prop) : Prop :=
  let F := False
  NodeOp.casesOn sop
    F F F F F F F F F (foldLeft1 Ops.Core.smtAnd True ps) (foldLeft1 Ops.Core.smtOr False ps)
    (foldLeft1 Ops.Core.smtXor False ps) F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F

/-- Fixed-width bit-vector binary arithmetic/shift ops handled uniformly. -/
def isBvBinOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f true true true f true f true true true true true true true true f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f

/-- Semantics lookup for fixed-width binary BV ops. -/
def bvBinSem (op : NodeOp) {w : Nat} (x y : BitVec w) : BitVec w :=
  let z := 0#w
  NodeOp.casesOn op
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z (Ops.Bv.bvnand x y) (Ops.Bv.bvnor x y) (Ops.Bv.bvxnor x y) z (Ops.Bv.bvsub x y) z
    (Ops.Bv.bvudiv x y) (Ops.Bv.bvurem x y) (Ops.Bv.bvsdiv x y) (Ops.Bv.bvsrem x y)
    (Ops.Bv.bvsmod x y) (Ops.Bv.bvshl x y) (Ops.Bv.bvlshr x y) (Ops.Bv.bvashr x y) z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z

/-- Bit-vector comparison and overflow predicates returning `Bool` (`Prop`). -/
def isBvCmpOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f true true true true true true true
    true true true true true true true true f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f

/-- Semantics lookup for BV comparison/overflow predicates. -/
def bvCmpSem (op : NodeOp) {w : Nat} (x y : BitVec w) : Prop :=
  let F := False
  NodeOp.casesOn op
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F (Ops.Bv.bvult x y) (Ops.Bv.bvule x y)
    (Ops.Bv.bvugt x y) (Ops.Bv.bvuge x y) (Ops.Bv.bvslt x y) (Ops.Bv.bvsle x y) (Ops.Bv.bvsgt x y)
    (Ops.Bv.bvsge x y) (Ops.Bv.bvuaddo x y) (Ops.Bv.bvsaddo x y) (Ops.Bv.bvumulo x y)
    (Ops.Bv.bvsmulo x y) (Ops.Bv.bvusubo x y) (Ops.Bv.bvssubo x y) (Ops.Bv.bvsdivo x y) F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F

/-- Variadic bit-vector operators (`bvand`, `bvor`, `bvxor`, `bvadd`, `bvmul`). -/
def isBvVariadicOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f true true true f f f true f true f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f

/-- Fold helper for variadic bit-vector operators matching `evalTheoryOp?`. -/
def bvVariadicFold {w : Nat} (sop : NodeOp) (xs : List (BitVec w)) : BitVec w :=
  let z := 0#w
  NodeOp.casesOn sop
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z (foldLeft1 Ops.Bv.bvand (BitVec.allOnes w) xs) (foldLeft1 Ops.Bv.bvor (0#w) xs)
    (foldLeft1 Ops.Bv.bvxor (0#w) xs) z z z (foldLeft1 Ops.Bv.bvadd (0#w) xs) z
    (foldLeft1 Ops.Bv.bvmul (BitVec.ofNat w 1) xs) z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z

/-- Result bit-width of single-parameter indexed BV operators. -/
def bvIndexed1Width (op : NodeOp) (k w : Nat) : Nat :=
  NodeOp.casesOn op
    w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w
    w w w w w w w w w w w w w w w w w w w w w w w (w + k) (w + k) (w * k) w w w w w w w w w w w w
    w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w w
    w w w w w w w w w w w w w w

/-- Semantics lookup for single-parameter indexed BV operators. -/
def bvIndexed1Sem (op : NodeOp) (k : Nat) {w : Nat} (x : BitVec w) :
    BitVec (bvIndexed1Width op k w) :=
  let z : BitVec w := 0#w
  NodeOp.casesOn (motive := fun op => BitVec (bvIndexed1Width op k w)) op
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z (Ops.Bv.bvzeroExtend k x)
    (Ops.Bv.bvsignExtend k x) (Ops.Bv.bvrepeat k x) (Ops.Bv.bvrotateLeft k x)
    (Ops.Bv.bvrotateRight k x) z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z

/-- Total unary integer operators returning `Int`. -/
def isIntUnOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f true true f f f f f f f f f f f true true f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f

/-- Semantics lookup for unary integer operators. -/
def intUnSem (op : NodeOp) (a : Int) : Int :=
  let z : Int := 0
  NodeOp.casesOn op
    z z z z z z z z z z z z z z z z (Ops.Ints.intNeg a) (Ops.Ints.intAbs a) z z z z z z z z z z z
    (Ops.Ints.intPow2 a) (Ops.Ints.intLog2 a) z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z

/-- Total binary integer operators returning `Int`. -/
def isIntBinTotalOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f true f f f true true f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f

/-- Semantics lookup for total binary integer operators. -/
def intBinTotalSem (op : NodeOp) (a b : Int) : Int :=
  let z : Int := 0
  NodeOp.casesOn op
    z z z z z z z z z z z z z z z z z z z (Ops.Ints.intSub a b) z z z (Ops.Ints.intDivTotal a b)
    (Ops.Ints.intModTotal a b) z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z

/-- Integer comparison predicates returning `Prop`. -/
def isIntCmpOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f f f f f f f f true true true true f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f

/-- Semantics lookup for integer comparison predicates. -/
def intCmpSem (op : NodeOp) (a b : Int) : Prop :=
  let F := False
  NodeOp.casesOn op
    F F F F F F F F F F F F F F F F F F F F F F F F F (Ops.Ints.intLe a b) (Ops.Ints.intLt a b)
    (Ops.Ints.intGe a b) (Ops.Ints.intGt a b) F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F
    F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F F

/-- Variadic integer arithmetic operators (`intAdd`, `intMul`). -/
def isIntVariadicOp (op : NodeOp) : Bool :=
  let f := false
  NodeOp.casesOn op
    f f f f f f f f f f f f f f f f f f true f true f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
    f f f f f f f f

/-- Fold helper for variadic integer arithmetic matching `evalTheoryOp?`. -/
def intVariadicFold (sop : NodeOp) (ns : List Int) : Int :=
  let z : Int := 0
  NodeOp.casesOn sop
    z z z z z z z z z z z z z z z z z z (foldLeft1 Ops.Ints.intAdd 0 ns) z
    (foldLeft1 Ops.Ints.intMul 1 ns) z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z
    z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z z

end

/-! ## 3. BitVec Limb & Operator Family Helper Lemmas -/

private theorem ui64_shiftr_eq_zero_imp_toNat_lt {x : UInt64} {r : Nat} (hr : r < 64)
    (h : x >>> r.toUInt64 = 0) : x.toNat < 2 ^ r := by
  have hrMod : r.toUInt64.toNat % 64 = r := by
    have hr64 : r < 2 ^ 64 := Nat.lt_trans hr (by decide)
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hr64, Nat.mod_eq_of_lt hr]
  have hdiv : x.toNat / 2 ^ r = 0 := by
    have h0 := congrArg UInt64.toNat h
    rw [UInt64.toNat_shiftRight, hrMod, Nat.shiftRight_eq_div_pow, UInt64.toNat_zero] at h0
    exact h0
  exact Nat.lt_of_div_eq_zero (Nat.two_pow_pos r) hdiv

private theorem limbsToNat_nil : limbsToNat [] = 0 := rfl

private theorem limbsToNat_cons (l : UInt64) (ls : List UInt64) :
    limbsToNat (l :: ls) = l.toNat + limbsToNat ls * 2 ^ 64 := rfl

/-- Canonical BV limb encoding guarantees the decoded `limbsToNat limbs` fits in `2 ^ w`. -/
public theorem limbsToNat_lt_of_bvLitCanonicalB :
    ∀ (limbs : List UInt64) (w : Nat),
      bvLitCanonicalB w limbs = true → limbsToNat limbs < 2 ^ w
  | [], w, _ => by rw [limbsToNat_nil]; exact Nat.two_pow_pos w
  | a :: rest, w, h => by
    dsimp only [bvLitCanonicalB] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    rcases h with ⟨hlen, htop⟩
    cases rest with
    | nil =>
      have hwPos : 0 < w := by
        cases w with
        | zero => simp only [List.length_cons, List.length_nil] at hlen; cases hlen
        | succ _ => exact Nat.succ_pos _
      have hwLe : w ≤ 64 := by simp only [List.length_cons, List.length_nil] at hlen; omega
      rw [limbsToNat_cons, limbsToNat_nil, Nat.zero_mul, Nat.add_zero]
      by_cases hw64 : w = 64
      · subst hw64; exact a.toBitVec.isLt
      · have hlt : w < 64 := Nat.lt_of_le_of_ne hwLe hw64
        have hrem : (w % 64 == 0) = false := beq_false_of_ne (by omega)
        simp only [hrem, Bool.false_or, List.getLast?_singleton, beq_iff_eq] at htop
        rw [Nat.mod_eq_of_lt hlt] at htop
        exact ui64_shiftr_eq_zero_imp_toNat_lt hlt htop
    | cons b rest' =>
      have hlen1 : rest'.length + 2 = (w + 63) / 64 := by
        rw [List.length_cons, List.length_cons] at hlen; omega
      have hdiv2 : 2 ≤ (w + 63) / 64 := by omega
      have hwGt : 64 < w := by omega
      have hlenSub : (b :: rest').length = (w - 64 + 63) / 64 := by
        rw [List.length_cons]; omega
      have hremSub : (w - 64) % 64 = w % 64 := by omega
      have hlast : (b :: rest').getLast? = (a :: b :: rest').getLast? := by
        simp only [List.getLast?_cons_cons]
      have hcan : bvLitCanonicalB (w - 64) (b :: rest') = true := by
        dsimp only [bvLitCanonicalB]
        simp only [Bool.and_eq_true, beq_iff_eq]
        refine ⟨hlenSub, ?_⟩
        rw [hremSub, hlast]
        exact htop
      have ih := limbsToNat_lt_of_bvLitCanonicalB (b :: rest') (w - 64) hcan
      rw [limbsToNat_cons]
      have haLt : a.toNat < 2 ^ 64 := a.toBitVec.isLt
      have hmul : (limbsToNat (b :: rest') + 1) * 2 ^ 64 ≤ 2 ^ (w - 64) * 2 ^ 64 :=
        Nat.mul_le_mul_right (2 ^ 64) ih
      have hpow : 2 ^ (w - 64) * 2 ^ 64 = 2 ^ w := by
        rw [← Nat.pow_add]; congr 1; omega
      omega

private theorem false_ne_true_elim {P : Prop} (h : false = true) : P := Bool.noConfusion h

public theorem isBvVariadicOp_cases {op : NodeOp} (h : isBvVariadicOp op = true) :
    op = .bvand ∨ op = .bvor ∨ op = .bvxor ∨ op = .bvadd ∨ op = .bvmul := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f (fun _ => .inl rfl) (fun _ => .inr (.inl rfl)) (fun _ => .inr (.inr (.inl rfl)))
      f f f (fun _ => .inr (.inr (.inr (.inl rfl)))) f (fun _ => .inr (.inr (.inr (.inr rfl))))
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f

public theorem isIntVariadicOp_cases {op : NodeOp} (h : isIntVariadicOp op = true) :
    op = .intAdd ∨ op = .intMul := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f f f f f f f f f f f f f f f f f (fun _ => .inl rfl) f (fun _ => .inr rfl)
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f

public theorem isVariadicOp_cases {op : NodeOp} (h : isVariadicOp op = true) :
    (op = .and ∨ op = .or ∨ op = .xor) ∨ isIntVariadicOp op = true ∨ isBvVariadicOp op = true := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    let tI {P Q : Prop} (h : true = true) : P ∨ true = true ∨ Q := Or.inr (Or.inl h)
    let tB {P Q : Prop} (h : true = true) : P ∨ Q ∨ true = true := Or.inr (Or.inr h)
    NodeOp.casesOn op
      f f f f f f f f f (fun _ => .inl (.inl rfl)) (fun _ => .inl (.inr (.inl rfl)))
      (fun _ => .inl (.inr (.inr rfl))) f f f f f f tI f tI f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f tB tB tB f f f tB f tB f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f

public theorem isIndexedBvOp_cases {op : NodeOp} (h : isIndexedBvOp op = true) :
    op = .bvextract ∨
    (op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight) ∨
    op = .intToBv := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f
      (fun _ => .inl rfl)
      (fun _ => .inr (.inl (.inl rfl)))
      (fun _ => .inr (.inl (.inr (.inl rfl))))
      (fun _ => .inr (.inl (.inr (.inr (.inl rfl)))))
      (fun _ => .inr (.inl (.inr (.inr (.inr (.inl rfl))))))
      (fun _ => .inr (.inl (.inr (.inr (.inr (.inr rfl))))))
      f f f f f f f f f f f f f f f
      (fun _ => .inr (.inr rfl))
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f

public theorem isIntUnOp_cases {op : NodeOp} (h : isIntUnOp op = true) :
    op = .intNegOp ∨ op = .intAbs ∨ op = .intPow2 ∨ op = .intLog2 := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f f f f f f f f f f f f f f f
      (fun _ => .inl rfl) (fun _ => .inr (.inl rfl))
      f f f f f f f f f f f
      (fun _ => .inr (.inr (.inl rfl))) (fun _ => .inr (.inr (.inr rfl)))
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f

public theorem isIntBinTotalOp_cases {op : NodeOp} (h : isIntBinTotalOp op = true) :
    op = .intSub ∨ op = .intDivTotal ∨ op = .intModTotal := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f f f f f f f f f f f f f f f f f f (fun _ => .inl rfl) f f f
      (fun _ => .inr (.inl rfl)) (fun _ => .inr (.inr rfl))
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f

public theorem isIntCmpOp_cases {op : NodeOp} (h : isIntCmpOp op = true) :
    op = .intLe ∨ op = .intLt ∨ op = .intGe ∨ op = .intGt := by
  revert h
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f f f f f f f f f f f f f f f f f f f f f f f f
      (fun _ => .inl rfl) (fun _ => .inr (.inl rfl))
      (fun _ => .inr (.inr (.inl rfl))) (fun _ => .inr (.inr (.inr rfl)))
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f

public theorem isBinderNodeOp_eq_false_of_isRarePureOp {op : NodeOp}
    (hpure : isRarePureOp op = true) : isBinderNodeOp op = false := by
  apply Bool.eq_false_iff.mpr; intro hb
  rcases (Wire.isBinderNodeOp_eq_true_iff op).mp hb with rfl | rfl | rfl <;> cases hpure

public theorem isRarePureOp_of_isVariadicOp {op : NodeOp}
    (hv : isVariadicOp op = true) : isRarePureOp op = true := by
  rcases isVariadicOp_cases hv with (rfl | rfl | rfl) | hI | hB
  any_goals rfl
  · rcases isIntVariadicOp_cases hI with rfl | rfl <;> rfl
  · rcases isBvVariadicOp_cases hB with rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem isRarePureOp_of_isRareConstOp {op : NodeOp}
    (hc : isRareConstOp op = true) : isRarePureOp op = true := by
  revert hc
  exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
    NodeOp.casesOn op
      f f id id f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
      f f f f f f f f

public theorem isIndexedBvOp_false_of_isVariadicOp {op : NodeOp}
    (hv : isVariadicOp op = true) : isIndexedBvOp op = false := by
  rcases isVariadicOp_cases hv with (rfl | rfl | rfl) | hI | hB
  any_goals rfl
  · rcases isIntVariadicOp_cases hI with rfl | rfl <;> rfl
  · rcases isBvVariadicOp_cases hB with rfl | rfl | rfl | rfl | rfl <;> rfl

public theorem evalTheoryOp?_ignore_declSort_of_pure {tm : TheoryModel} {op : NodeOp}
    (hpure : isRarePureOp op = true) (declSort : SmtSort)
    (vals : List (DynVal tm.R tm.U tm.D)) :
    evalTheoryOp? tm op declSort vals = evalTheoryOp? tm op .bool vals := by
  by_cases hbad : op = .arrayConst ∨ op = .seqEmpty
  · rcases hbad with rfl | rfl <;> cases hpure
  · cases op with
    | arrayConst => exact (hbad (.inl rfl)).elim
    | seqEmpty   => exact (hbad (.inr rfl)).elim
    | _          => rfl

public theorem evalPatPureOp?_eq_evalTheoryOp? {tm : TheoryModel} {op : NodeOp}
    (hnon : isIndexedBvOp op = false) (declSort : SmtSort) (hpure : isRarePureOp op = true)
    (vals : List (DynVal tm.R tm.U tm.D)) :
    evalPatPureOp? tm op vals = evalTheoryOp? tm op declSort vals := by
  rw [evalTheoryOp?_ignore_declSort_of_pure hpure declSort vals]
  by_cases hidx : isIndexedBvOp op = true
  · rw [hnon] at hidx; cases hidx
  · cases op with
    | bvextract | bvZeroExtend | bvSignExtend | bvRepeat
    | bvRotateLeft | bvRotateRight | intToBv => exact (hidx rfl).elim
    | _ => rfl

/-! ## 4. Supporting Combinators & Lemma Library for `Cpc.Rare.Tactics` -/

public theorem dynHolds_bool_iff {R : Type} {U D : Nat → Type} (P : Prop) :
    dynHolds (⟨.bool, P⟩ : DynVal R U D) ↔ P := Iff.rfl

public theorem dynVal_bv_eq_of_cast {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x1 : BitVec w1} {x2 : BitVec w2} (hw : w1 = w2) (hx : x1.cast hw = x2) :
    (⟨.bv w1, x1⟩ : DynVal R U D) = ⟨.bv w2, x2⟩ := by subst hw; cases hx; rfl

public theorem dynVal_bv_eq_of_toNat {R : Type} {U D : Nat → Type} {w1 w2 : Nat}
    {x1 : BitVec w1} {x2 : BitVec w2} (hw : w1 = w2) (hn : x1.toNat = x2.toNat) :
    (⟨.bv w1, x1⟩ : DynVal R U D) = ⟨.bv w2, x2⟩ :=
  dynVal_bv_eq_of_cast hw (BitVec.eq_of_toNat_eq hn)

public theorem dynVal_bv_inj {R : Type} {U D : Nat → Type} {w : Nat} {x y : BitVec w}
    (h : (⟨.bv w, x⟩ : DynVal R U D) = ⟨.bv w, y⟩) : x = y := eq_of_heq (Sigma.mk.inj h).2

public theorem dynVal_int_inj {R : Type} {U D : Nat → Type} {x y : Int}
    (h : (⟨.int, x⟩ : DynVal R U D) = ⟨.int, y⟩) : x = y := eq_of_heq (Sigma.mk.inj h).2

public theorem dynVal_bool_inj {R : Type} {U D : Nat → Type} {P Q : Prop}
    (h : (⟨.bool, P⟩ : DynVal R U D) = ⟨.bool, Q⟩) : P = Q := eq_of_heq (Sigma.mk.inj h).2

public theorem castDynVal?_some_iff {R : Type} {U D : Nat → Type} {σ σ' : SmtSort}
    {x : Value R U D σ'} {y : Value R U D σ} :
    castDynVal? σ ⟨σ', x⟩ = some y ↔ ∃ h : σ' = σ, h ▸ x = y := by
  dsimp only [castDynVal?]; by_cases h : σ' = σ
  · subst h; rw [dite_eq_left rfl]
    exact ⟨fun hy => ⟨rfl, Option.some.inj hy⟩, fun ⟨_, hy⟩ => congrArg some hy⟩
  · rw [dite_eq_right h]; exact ⟨fun hc => (by cases hc), fun ⟨he, _⟩ => (h he).elim⟩

public theorem castDynVal?_same_iff {R : Type} {U D : Nat → Type} {σ : SmtSort}
    {x y : Value R U D σ} : castDynVal? σ ⟨σ, x⟩ = some y ↔ x = y := by
  dsimp only [castDynVal?]; simp only [↓reduceDIte, Option.some.injEq]

public theorem castDynList?_eq_some_map {R : Type} {U D : Nat → Type} (σ : SmtSort)
    (xs : List (Value R U D σ)) :
    castDynList? (R := R) (U := U) (D := D) σ (xs.map fun x => ⟨σ, x⟩) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map, castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte, ih]

public theorem castDynList?_eq_some_iff_map {R : Type} {U D : Nat → Type} (σ : SmtSort)
    {dvs : List (DynVal R U D)} {xs : List (Value R U D σ)} :
    castDynList? σ dvs = some xs ↔ dvs = xs.map (fun x => ⟨σ, x⟩) := by
  induction dvs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => rfl, fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | cons dv dvs ih =>
    constructor
    · intro h
      rcases dv with ⟨σ', v⟩; dsimp only [castDynList?] at h
      cases hc : castDynVal? σ ⟨σ', v⟩ with
      | none => rw [hc] at h; cases h
      | some x =>
        rw [hc] at h
        cases hr : castDynList? σ dvs with
        | none => rw [hr] at h; cases h
        | some xs' =>
          rw [hr] at h; dsimp only [bind, Option.bind] at h
          rcases Option.some.inj h with rfl
          rcases castDynVal?_some_iff.mp hc with ⟨rfl, rfl⟩
          rw [List.map_cons, (ih (xs := xs')).mp hr]
    · intro h; rw [h]; exact castDynList?_eq_some_map σ xs

/-! ### `foldLeft1` Associative-Identity Algebra -/

public theorem foldLeft1_nil {α : Type} (op : α → α → α) (u : α) :
    foldLeft1 op u [] = u := by unfold foldLeft1; rfl

public theorem foldLeft1_singleton {α : Type} (op : α → α → α) (u a : α) :
    foldLeft1 op u [a] = a := by unfold foldLeft1; rfl

public theorem foldLeft1_cons_cons {α : Type} (op : α → α → α) (u a b : α) (rest : List α) :
    foldLeft1 op u (a :: b :: rest) = foldLeft1 op u (op a b :: rest) := by
  conv => lhs; unfold foldLeft1

public theorem foldLeft1_prepend {α : Type} (op : α → α → α) (u : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (huL : ∀ a, op u a = a) (huR : ∀ a, op a u = a) :
    ∀ (xs : List α) (a : α), foldLeft1 op u (a :: xs) = op a (foldLeft1 op u xs)
  | [], a => by rw [foldLeft1_singleton, foldLeft1_nil, huR]
  | [b], a => by rw [foldLeft1_cons_cons, foldLeft1_singleton, foldLeft1_singleton]
  | b :: c :: rest, a => by
    rw [foldLeft1_cons_cons, foldLeft1_prepend op u hassoc huL huR (c :: rest) (op a b),
      foldLeft1_prepend op u hassoc huL huR (c :: rest) b]
    exact hassoc a b (foldLeft1 op u (c :: rest))

public theorem foldLeft1_append {α : Type} (op : α → α → α) (u : α)
    (hassoc : ∀ a b c, op (op a b) c = op a (op b c))
    (huL : ∀ a, op u a = a) (huR : ∀ a, op a u = a) :
    ∀ (xs ys : List α), foldLeft1 op u (xs ++ ys) = op (foldLeft1 op u xs) (foldLeft1 op u ys)
  | [], ys => by dsimp only [List.nil_append]; rw [foldLeft1_nil, huL]
  | x :: xs, ys => by
    rw [List.cons_append, foldLeft1_prepend op u hassoc huL huR (xs ++ ys) x,
      foldLeft1_prepend op u hassoc huL huR xs x,
      foldLeft1_append op u hassoc huL huR xs ys, hassoc]

public theorem smtAnd_assoc (a b c : Prop) :
    Ops.Core.smtAnd (Ops.Core.smtAnd a b) c = Ops.Core.smtAnd a (Ops.Core.smtAnd b c) :=
  propext and_assoc

public theorem smtAnd_true_left (a : Prop) :
    Ops.Core.smtAnd True a = a := by dsimp only [Ops.Core.smtAnd]; exact true_and a

public theorem smtAnd_true_right (a : Prop) :
    Ops.Core.smtAnd a True = a := by dsimp only [Ops.Core.smtAnd]; exact and_true a

public theorem smtOr_assoc (a b c : Prop) :
    Ops.Core.smtOr (Ops.Core.smtOr a b) c = Ops.Core.smtOr a (Ops.Core.smtOr b c) :=
  propext or_assoc

public theorem smtOr_false_left (a : Prop) :
    Ops.Core.smtOr False a = a := by dsimp only [Ops.Core.smtOr]; exact false_or a

public theorem smtOr_false_right (a : Prop) :
    Ops.Core.smtOr a False = a := by dsimp only [Ops.Core.smtOr]; exact or_false a

public theorem smtXor_assoc (a b c : Prop) :
    Ops.Core.smtXor (Ops.Core.smtXor a b) c = Ops.Core.smtXor a (Ops.Core.smtXor b c) := by
  apply propext; dsimp only [Ops.Core.smtXor]
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

public theorem smtXor_false_left (a : Prop) :
    Ops.Core.smtXor False a = a := by
  apply propext; dsimp only [Ops.Core.smtXor]; by_cases ha : a <;> simp [ha]

public theorem smtXor_false_right (a : Prop) :
    Ops.Core.smtXor a False = a := by
  apply propext; dsimp only [Ops.Core.smtXor]; by_cases ha : a <;> simp [ha]

public theorem bvand_allOnes_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvand (BitVec.allOnes w) a = a := by dsimp only [Ops.Bv.bvand]; simp

public theorem bvand_allOnes_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvand a (BitVec.allOnes w) = a := by dsimp only [Ops.Bv.bvand]; simp

public theorem bvand_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvand (Ops.Bv.bvand a b) c = Ops.Bv.bvand a (Ops.Bv.bvand b c) := by
  dsimp only [Ops.Bv.bvand]; exact BitVec.and_assoc a b c

public theorem bvor_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvor (0#w) a = a := by dsimp only [Ops.Bv.bvor]; simp

public theorem bvor_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvor a (0#w) = a := by dsimp only [Ops.Bv.bvor]; simp

public theorem bvor_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvor (Ops.Bv.bvor a b) c = Ops.Bv.bvor a (Ops.Bv.bvor b c) := by
  dsimp only [Ops.Bv.bvor]; exact BitVec.or_assoc a b c

public theorem bvxor_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvxor (0#w) a = a := by dsimp only [Ops.Bv.bvxor]; simp

public theorem bvxor_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvxor a (0#w) = a := by dsimp only [Ops.Bv.bvxor]; simp

public theorem bvxor_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvxor (Ops.Bv.bvxor a b) c = Ops.Bv.bvxor a (Ops.Bv.bvxor b c) := by
  dsimp only [Ops.Bv.bvxor]; exact BitVec.xor_assoc a b c

public theorem bvadd_zero_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd (0#w) a = a := by dsimp only [Ops.Bv.bvadd]; simp

public theorem bvadd_zero_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvadd a (0#w) = a := by dsimp only [Ops.Bv.bvadd]; simp

public theorem bvadd_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvadd (Ops.Bv.bvadd a b) c = Ops.Bv.bvadd a (Ops.Bv.bvadd b c) := by
  dsimp only [Ops.Bv.bvadd]; exact BitVec.add_assoc a b c

public theorem bvmul_one_left {w : Nat} (a : BitVec w) :
    Ops.Bv.bvmul (BitVec.ofNat w 1) a = a := by
  cases w with
  | zero => exact Subsingleton.elim _ _
  | succ k =>
    apply BitVec.eq_of_toNat_eq; rw [Ops.Bv.bvmul, BitVec.toNat_mul, BitVec.toNat_ofNat]
    have hlt : 1 < 2 ^ (k + 1) := Nat.one_lt_two_pow (Nat.succ_ne_zero k)
    rw [Nat.mod_eq_of_lt hlt, Nat.one_mul, Nat.mod_eq_of_lt a.isLt]

public theorem bvmul_one_right {w : Nat} (a : BitVec w) :
    Ops.Bv.bvmul a (BitVec.ofNat w 1) = a := by dsimp only [Ops.Bv.bvmul]; simp

public theorem bvmul_assoc {w : Nat} (a b c : BitVec w) :
    Ops.Bv.bvmul (Ops.Bv.bvmul a b) c = Ops.Bv.bvmul a (Ops.Bv.bvmul b c) := by
  dsimp only [Ops.Bv.bvmul]; exact BitVec.mul_assoc a b c

/-! ### `PatDenotes` & `evalPatPureOp?` Inversion Theorems -/

private theorem castDynList?_un_elim {tm : TheoryModel} {σIn σOut : SmtSort}
    (f : Value tm.R tm.U tm.D σIn → Value tm.R tm.U tm.D σOut)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} {a : Value tm.R tm.U tm.D σIn}
    (hc : castDynList? σIn dvs = some [a])
    (hv : (⟨σOut, f a⟩ : DynVal tm.R tm.U tm.D) = v) :
    ∃ x, dvs = [⟨σIn, x⟩] ∧ v = ⟨σOut, f x⟩ :=
  ⟨a, (castDynList?_eq_some_iff_map σIn).mp hc, hv.symm⟩

private theorem castDynList?_bin_elim {tm : TheoryModel} {σIn σOut : SmtSort}
    (f : Value tm.R tm.U tm.D σIn → Value tm.R tm.U tm.D σIn → Value tm.R tm.U tm.D σOut)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D}
    {a b : Value tm.R tm.U tm.D σIn}
    (hc : castDynList? σIn dvs = some [a, b])
    (hv : (⟨σOut, f a b⟩ : DynVal tm.R tm.U tm.D) = v) :
    ∃ x y, dvs = [⟨σIn, x⟩, ⟨σIn, y⟩] ∧ v = ⟨σOut, f x y⟩ :=
  ⟨a, b, (castDynList?_eq_some_iff_map σIn).mp hc, hv.symm⟩

private theorem castDynList?_int_un_iff {tm : TheoryModel}
    (f : Value tm.R tm.U tm.D .int → Value tm.R tm.U tm.D .int)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalUnaryOp? .int .int f dvs = some v ↔
      ∃ a : Int, dvs = [⟨.int, a⟩] ∧ v = ⟨.int, f a⟩ := by
  dsimp only [evalUnaryOp?]
  constructor
  · intro h; cases hc : castDynList? .int dvs with
    | none => rw [hc] at h; cases h
    | some xs =>
      rw [hc] at h; rcases xs with _ | ⟨a, _ | _⟩ <;> try (cases h; done)
      exact castDynList?_un_elim f hc (Option.some.inj h)
  · rintro ⟨a, rfl, rfl⟩; dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]

private theorem castDynList?_int_bin_iff {tm : TheoryModel} {σOut : SmtSort}
    (f : Value tm.R tm.U tm.D .int → Value tm.R tm.U tm.D .int → Value tm.R tm.U tm.D σOut)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalBinaryOp? .int σOut f dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨σOut, f a b⟩ := by
  dsimp only [evalBinaryOp?]
  constructor
  · intro h; cases hc : castDynList? .int dvs with
    | none => rw [hc] at h; cases h
    | some xs =>
      rw [hc] at h; rcases xs with _ | ⟨a, _ | ⟨b, _ | _⟩⟩ <;> try (cases h; done)
      exact castDynList?_bin_elim f hc (Option.some.inj h)
  · rintro ⟨a, b, rfl, rfl⟩; dsimp only [castDynList?, castDynVal?, bind, Option.bind]
    simp only [↓reduceDIte]

private theorem narySortMatch_iff {tm : TheoryModel} (σ : SmtSort)
    (u : Value tm.R tm.U tm.D σ)
    (f : Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ → Value tm.R tm.U tm.D σ)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    (castDynList? σ dvs >>= fun ps => some ⟨σ, foldLeft1 f u ps⟩) = some v ↔
      ∃ xs : List (Value tm.R tm.U tm.D σ), dvs = xs.map (fun x => ⟨σ, x⟩) ∧
        v = ⟨σ, foldLeft1 f u xs⟩ := by
  constructor
  · intro h; dsimp only [bind, Option.bind] at h; peel1 h => xs hc
    exact ⟨xs, (castDynList?_eq_some_iff_map σ).mp hc, (Option.some.inj h).symm⟩
  · rintro ⟨xs, rfl, rfl⟩
    rw [show castDynList? (R := tm.R) (U := tm.U) (D := tm.D) σ (xs.map fun x => ⟨σ, x⟩) =
      some xs from castDynList?_eq_some_map σ xs]; rfl

private theorem unBvMatch_iff {tm : TheoryModel} (outSort : Nat → SmtSort)
    (f : ∀ {w : Nat}, BitVec w → Value tm.R tm.U tm.D (outSort w))
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    (match dvs with | [⟨.bv w, x⟩] => some ⟨outSort w, f x⟩ | _ => none) = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨outSort w, f x⟩ := by
  constructor
  · intro h; rcases dvs with _ | ⟨⟨σ1, x⟩, tail⟩
    · cases h
    · cases σ1 <;> try (cases h; done)
      cases tail <;> try (cases h; done)
      exact ⟨_, x, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨w, x, rfl, rfl⟩; rfl

private theorem binBvMatch_iff {tm : TheoryModel} (outSort : Nat → SmtSort)
    (f : ∀ {w : Nat}, BitVec w → BitVec w → Value tm.R tm.U tm.D (outSort w))
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    (match dvs with
     | [⟨.bv w, x⟩, dv2] => castDynVal? (.bv w) dv2 >>= fun y => some ⟨outSort w, f x y⟩
     | _ => none) = some v ↔
      ∃ (w : Nat) (x y : BitVec w), dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧
        v = ⟨outSort w, f x y⟩ := by
  constructor
  · intro h; rcases dvs with _ | ⟨⟨σ1, x⟩, tail⟩
    · cases h
    · cases σ1 with
      | bv w =>
        rcases tail with _ | ⟨⟨σ2, y⟩, _ | _⟩ <;> try (cases h; done)
        dsimp only [bind, Bind.bind, Option.bind] at h; peel1 h => y' hc
        rcases castDynVal?_some_iff.mp hc with ⟨rfl, rfl⟩
        exact ⟨w, x, _, rfl, (Option.some.inj h).symm⟩
      | _ => cases h
  · rintro ⟨w, x, y, rfl, rfl⟩
    dsimp only [castDynVal?, bind, Bind.bind, Option.bind]; simp only [↓reduceDIte]

private theorem naryBvMatch_iff {tm : TheoryModel}
    (u : ∀ w : Nat, BitVec w) (f : ∀ {w : Nat}, BitVec w → BitVec w → BitVec w)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    (match dvs with
     | ⟨.bv w, _⟩ :: _ =>
       castDynList? (.bv w) dvs >>= fun xs => some ⟨.bv w, foldLeft1 f (u w) xs⟩
     | _ => none) = some v ↔
      ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
        dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧
        v = ⟨.bv w, foldLeft1 f (u w) (x0 :: xs)⟩ := by
  constructor
  · intro h; rcases dvs with _ | ⟨⟨σ1, x0⟩, rest⟩; · cases h
    cases σ1 with
    | bv w =>
      dsimp only [bind, Bind.bind, Option.bind] at h; peel1 h => xs hc
      have hmap := (castDynList?_eq_some_iff_map (.bv w)).mp hc
      cases xs with
      | nil => cases hmap
      | cons y ys => exact ⟨w, y, ys, hmap, (Option.some.inj h).symm⟩
    | _ => cases h
  · rintro ⟨w, x0, xs, rfl, rfl⟩; dsimp only [List.map]
    rw [show castDynList? (R := tm.R) (U := tm.U) (D := tm.D) (.bv w)
      (⟨.bv w, x0⟩ :: xs.map fun x => ⟨.bv w, x⟩) = some (x0 :: xs) from
        castDynList?_eq_some_map (.bv w) (x0 :: xs)]; rfl

public theorem patDenotes_app_iff (tm : TheoryModel) (si : SemInst tm) (op : UInt16)
    (args : List Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.app op args) v ↔
      ∃ sop childDvs, NodeOp.ofUInt16? op = some sop ∧ isRarePureOp sop = true ∧
        PatListDenotes tm si args childDvs ∧ evalPatPureOp? tm sop childDvs = some v := Iff.rfl

public theorem patDenotes_appv_iff (tm : TheoryModel) (si : SemInst tm) (op : UInt16)
    (se : Bool) (items : List Pat) (v : DynVal tm.R tm.U tm.D) :
    PatDenotes tm si (.appv op se items) v ↔
      ∃ sop childDvs, NodeOp.ofUInt16? op = some sop ∧ isVariadicOp sop = true ∧
        AppvItemsDenotes tm si items childDvs ∧ AppvSemOp tm sop se childDvs v := Iff.rfl

public theorem evalPatPureOp?_boolTrue_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .boolTrue dvs = some v ↔ v = ⟨.bool, True⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]; simp only [Option.some.injEq, eq_comm]

public theorem evalPatPureOp?_boolFalse_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .boolFalse dvs = some v ↔ v = ⟨.bool, False⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]; simp only [Option.some.injEq, eq_comm]

public theorem evalPatPureOp?_not_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .not dvs = some v ↔
      ∃ P : Prop, dvs = [⟨.bool, P⟩] ∧ v = ⟨.bool, ¬ P⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalUnaryOp?, NodeOp.casesOn]; constructor
  · intro h; peel1 h => xs hc; rcases xs with _ | ⟨P, _ | _⟩ <;> try (cases h; done)
    exact castDynList?_un_elim (σOut := .bool) Ops.Core.smtNot hc (Option.some.inj h)
  · rintro ⟨P, rfl, rfl⟩
    dsimp only [castDynList?, castDynVal?, Ops.Core.smtNot, bind, Option.bind]
    simp only [↓reduceDIte]

public theorem evalPatPureOp?_implies_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .implies dvs = some v ↔
      ∃ P Q : Prop, dvs = [⟨.bool, P⟩, ⟨.bool, Q⟩] ∧ v = ⟨.bool, P → Q⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, evalBinaryOp?, NodeOp.casesOn]; constructor
  · intro h; peel1 h => xs hc; rcases xs with _ | ⟨P, _ | ⟨Q, _ | _⟩⟩ <;> try (cases h; done)
    exact castDynList?_bin_elim (σOut := .bool) Ops.Core.smtImp hc (Option.some.inj h)
  · rintro ⟨P, Q, rfl, rfl⟩
    dsimp only [castDynList?, castDynVal?, Ops.Core.smtImp, bind, Option.bind]
    simp only [↓reduceDIte]

private theorem pairCore_false {R : Type} {U D : Nat → Type} {σ1 σ2 : SmtSort}
    {a : Value R U D σ1} {b : Value R U D σ2} (hsort : σ2 ≠ σ1)
    {P : ∀ σ, Value R U D σ → Value R U D σ → Prop} {v : DynVal R U D} :
    ¬ ∃ (σ : SmtSort) (a' b' : Value R U D σ),
      (⟨σ1, a⟩ : DynVal R U D) = ⟨σ, a'⟩ ∧ (⟨σ2, b⟩ : DynVal R U D) = ⟨σ, b'⟩ ∧
        v = ⟨.bool, P σ a' b'⟩ := by
  rintro ⟨_, _, _, h1, h2, _⟩; exact hsort ((Sigma.mk.inj h2).1.trans (Sigma.mk.inj h1).1.symm)

public theorem evalPatPureOp?_eq_pair_iff {tm : TheoryModel} {d1 d2 v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .eq [d1, d2] = some v ↔
      ∃ (σ : SmtSort) (a b : Value tm.R tm.U tm.D σ),
        d1 = ⟨σ, a⟩ ∧ d2 = ⟨σ, b⟩ ∧ v = ⟨.bool, a = b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]
  rcases d1 with ⟨σ1, a⟩; rcases d2 with ⟨σ2, b⟩
  dsimp only [castDynList?, castDynVal?, bind, Option.bind]; simp only [↓reduceDIte]
  by_cases hsort : σ2 = σ1
  · subst hsort; simp only [↓reduceDIte, Option.some.injEq]
    exact ⟨fun hv => ⟨σ2, a, b, rfl, rfl, hv.symm⟩,
      fun ⟨_, _, _, h1, h2, hv⟩ => by cases h1; cases h2; exact hv.symm⟩
  · simp only [hsort, ↓reduceDIte, reduceCtorEq, false_iff]
    exact pairCore_false (P := fun _ x y => x = y) hsort

public theorem evalPatPureOp?_distinct_pair_iff {tm : TheoryModel}
    {d1 d2 v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .distinct [d1, d2] = some v ↔
      ∃ (σ : SmtSort) (a b : Value tm.R tm.U tm.D σ),
        d1 = ⟨σ, a⟩ ∧ d2 = ⟨σ, b⟩ ∧ v = ⟨.bool, a ≠ b⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]
  rcases d1 with ⟨σ1, a⟩; rcases d2 with ⟨σ2, b⟩
  dsimp only [castDynList?, castDynVal?, bind, Option.bind]; simp only [↓reduceDIte]
  by_cases hsort : σ2 = σ1
  · subst hsort; simp only [↓reduceDIte, Option.some.injEq, Ops.Core.smtDistinct]
    exact ⟨fun hv => ⟨σ2, a, b, rfl, rfl, by simpa [List.pairwise_cons] using hv.symm⟩,
      fun ⟨_, _, _, h1, h2, hv⟩ => by cases h1; cases h2; simpa [List.pairwise_cons] using hv.symm⟩
  · simp only [hsort, ↓reduceDIte, reduceCtorEq, false_iff]
    exact pairCore_false (P := fun _ x y => x ≠ y) hsort

public theorem evalPatPureOp?_ite_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .ite dvs = some v ↔
      ∃ (c : Prop) (σ : SmtSort) (t e : Value tm.R tm.U tm.D σ),
        dvs = [⟨.bool, c⟩, ⟨σ, t⟩, ⟨σ, e⟩] ∧ v = ⟨σ, Ops.Core.smtIte c t e⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]
  constructor
  · intro h
    rcases dvs with _ | ⟨dvC, tail1⟩; · cases h
    rcases tail1 with _ | ⟨⟨σT, t⟩, tail2⟩; · cases h
    rcases tail2 with _ | ⟨dvE, tail3⟩; · cases h
    cases tail3 with
    | cons _ _ => cases h
    | nil =>
      dsimp only [bind, Option.bind] at h
      rcases dvC with ⟨σC, c⟩; rcases dvE with ⟨σE, e⟩
      peel1 h => cVal hc1; peel1 h => eVal hc2
      rcases castDynVal?_some_iff.mp hc1 with ⟨rfl, rfl⟩
      rcases castDynVal?_some_iff.mp hc2 with ⟨rfl, rfl⟩
      exact ⟨_, _, _, _, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨c, σ, t, e, rfl, rfl⟩
    dsimp only [castDynVal?, bind, Option.bind]; simp only [↓reduceDIte]

public theorem evalPatPureOp?_bool_nary_iff {tm : TheoryModel} {op : NodeOp}
    (hop : op = .and ∨ op = .or ∨ op = .xor)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ ps : List Prop, dvs = ps.map (fun P => ⟨.bool, P⟩) ∧
        v = ⟨.bool, boolVariadicFold op ps⟩ := by
  rcases hop with rfl | rfl | rfl <;>
    dsimp only [evalPatPureOp?, evalTheoryOp?, boolVariadicFold, NodeOp.casesOn] <;>
    exact narySortMatch_iff .bool _ _

public theorem appvSemOp_bool_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : sop = .and ∨ sop = .or ∨ sop = .xor) {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {P : Prop} :
    AppvSemOp tm sop se dvs ⟨.bool, P⟩ ↔
      ∃ ps : List Prop, dvs = ps.map (fun Q => ⟨.bool, Q⟩) ∧
        (⟨.bool, P⟩ : DynVal tm.R tm.U tm.D) = ⟨.bool, boolVariadicFold sop ps⟩ := by
  constructor
  · intro h
    rcases h with ⟨rfl, hnil⟩ | ⟨_, rfl⟩ | ⟨_, hev⟩
    · refine ⟨[], rfl, ?_⟩
      rcases hsop with rfl | rfl | rfl <;>
        · dsimp only [IsVariadicNil, NodeOp.casesOn] at hnil
          dsimp only [boolVariadicFold, NodeOp.casesOn]; rw [foldLeft1_nil]; exact hnil
    · refine ⟨[P], rfl, ?_⟩
      rcases hsop with rfl | rfl | rfl <;>
        (dsimp only [boolVariadicFold, NodeOp.casesOn]; rw [foldLeft1_singleton])
    · have hpure : isRarePureOp sop = true := by rcases hsop with rfl | rfl | rfl <;> rfl
      have hnon : isIndexedBvOp sop = false := by rcases hsop with rfl | rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? hnon .bool hpure] at hev
      exact (evalPatPureOp?_bool_nary_iff hsop).mp hev
  · rintro ⟨ps, rfl, hv⟩
    cases ps with
    | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      rcases hsop with rfl | rfl | rfl <;>
        · dsimp only [boolVariadicFold, NodeOp.casesOn] at hv; rw [foldLeft1_nil] at hv; exact hv
    | cons P0 ps' =>
      refine Or.inr (Or.inr ⟨Nat.succ_pos _, ?_⟩)
      have hpure : isRarePureOp sop = true := by rcases hsop with rfl | rfl | rfl <;> rfl
      have hnon : isIndexedBvOp sop = false := by rcases hsop with rfl | rfl | rfl <;> rfl
      rw [← evalPatPureOp?_eq_evalTheoryOp? hnon .bool hpure]
      exact (evalPatPureOp?_bool_nary_iff hsop).mpr ⟨P0 :: ps', rfl, hv⟩

public theorem evalPatPureOp?_bv_un_iff {tm : TheoryModel} {op : NodeOp}
    (hop : op = .bvnot ∨ op = .bvneg) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧
        v = ⟨.bv w, if op == .bvnot then Ops.Bv.bvnot x else Ops.Bv.bvneg x⟩ := by
  rcases hop with rfl | rfl
  · exact unBvMatch_iff .bv Ops.Bv.bvnot
  · exact unBvMatch_iff .bv Ops.Bv.bvneg

public theorem evalPatPureOp?_bv_bin_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isBvBinOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x y : BitVec w), dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧
        v = ⟨.bv w, bvBinSem op x y⟩ := by
  have heq : evalPatPureOp? tm op dvs =
      (match dvs with
       | [⟨.bv w, x⟩, dv2] => castDynVal? (.bv w) dv2 >>= fun y => some ⟨.bv w, bvBinSem op x y⟩
       | _ => none) := by
    revert hop
    exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
      let t {P : Prop} (p : P) (_ : true = true) : P := p
      NodeOp.casesOn op
        f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
        f f f f f f f f (t rfl) (t rfl) (t rfl) f (t rfl) f (t rfl) (t rfl) (t rfl) (t rfl) (t rfl)
        (t rfl) (t rfl) (t rfl) f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
        f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
  rw [heq]; exact binBvMatch_iff .bv (bvBinSem op)

public theorem evalPatPureOp?_bv_cmp_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isBvCmpOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x y : BitVec w), dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧
        v = ⟨.bool, bvCmpSem op x y⟩ := by
  have heq : evalPatPureOp? tm op dvs =
      (match dvs with
       | [⟨.bv w, x⟩, dv2] => castDynVal? (.bv w) dv2 >>= fun y => some ⟨.bool, bvCmpSem op x y⟩
       | _ => none) := by
    revert hop
    exact let f {P : Prop} (h : false = true) : P := false_ne_true_elim h
      let t {P : Prop} (p : P) (_ : true = true) : P := p
      NodeOp.casesOn op
        f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
        f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
        (t rfl) (t rfl) (t rfl) (t rfl) (t rfl) (t rfl) (t rfl) (t rfl)
        (t rfl) (t rfl) (t rfl) (t rfl) (t rfl) (t rfl) (t rfl)
        f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f f
        f f f f f f f f f f
  rw [heq]; exact binBvMatch_iff (fun _ => .bool) (bvCmpSem op)

public theorem evalPatPureOp?_bv_nary_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isBvVariadicOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ (w : Nat) (x0 : BitVec w) (xs : List (BitVec w)),
        dvs = (x0 :: xs).map (fun x => ⟨.bv w, x⟩) ∧
        v = ⟨.bv w, bvVariadicFold op (x0 :: xs)⟩ := by
  rcases isBvVariadicOp_cases hop with rfl | rfl | rfl | rfl | rfl <;>
    exact naryBvMatch_iff _ _

public theorem appvSemOp_bv_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : isBvVariadicOp sop = true) {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {w : Nat} {x : BitVec w} :
    AppvSemOp tm sop se dvs ⟨.bv w, x⟩ ↔
      ∃ xs : List (BitVec w), dvs = xs.map (fun b => ⟨.bv w, b⟩) ∧
        (xs = [] → 0 < w) ∧ x = bvVariadicFold sop xs := by
  have hvar : isVariadicOp sop = true := by
    rcases isBvVariadicOp_cases hsop with rfl | rfl | rfl | rfl | rfl <;> rfl
  constructor
  · intro h
    rcases h with ⟨rfl, hnil⟩ | ⟨_, rfl⟩ | ⟨_, hev⟩
    · have hnilSpec : 0 < w ∧ x = bvVariadicFold sop [] := by
        rcases isBvVariadicOp_cases hsop with rfl | rfl | rfl | rfl | rfl <;> (
          rcases hnil with ⟨w', hw', hv⟩; cases (Sigma.mk.inj hv).1
          dsimp only [bvVariadicFold, NodeOp.casesOn]
          rw [foldLeft1_nil]; exact ⟨hw', dynVal_bv_inj hv⟩)
      exact ⟨[], rfl, (fun _ => hnilSpec.1), hnilSpec.2⟩
    · refine ⟨[x], rfl, (fun hc => by cases hc), ?_⟩
      rcases isBvVariadicOp_cases hsop with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [bvVariadicFold, NodeOp.casesOn]; rw [foldLeft1_singleton])
    · rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_bv_nary_iff hsop] at hev
      rcases hev with ⟨w', y0, ys, rfl, hv⟩
      cases (Sigma.mk.inj hv).1
      exact ⟨y0 :: ys, rfl, (fun hc => by cases hc), dynVal_bv_inj hv⟩
  · rintro ⟨xs, rfl, hpos, rfl⟩
    cases xs with
    | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      rcases isBvVariadicOp_cases hsop with rfl | rfl | rfl | rfl | rfl <;>
        (dsimp only [IsVariadicNil, bvVariadicFold, NodeOp.casesOn]
         rw [foldLeft1_nil]; exact ⟨w, hpos rfl, rfl⟩)
    | cons x0 xs' =>
      refine Or.inr (Or.inr ⟨by simp only [List.length_map, List.length_cons]; omega, ?_⟩)
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar), evalPatPureOp?_bv_nary_iff hsop]
      exact ⟨w, x0, xs', rfl, rfl⟩

public theorem evalPatPureOp?_bvcomp_iff {tm : TheoryModel} {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvcomp dvs = some v ↔ ∃ (w : Nat) (x y : BitVec w),
      dvs = [⟨.bv w, x⟩, ⟨.bv w, y⟩] ∧ v = ⟨.bv 1, Ops.Bv.bvcomp x y⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]
  exact binBvMatch_iff (fun _ => .bv 1) _

public theorem evalPatPureOp?_ubvToInt_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .ubvToInt dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.int, Ops.Bv.ubvToInt x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]; exact unBvMatch_iff (fun _ => .int) _

public theorem evalPatPureOp?_sbvToInt_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .sbvToInt dvs = some v ↔
      ∃ (w : Nat) (x : BitVec w), dvs = [⟨.bv w, x⟩] ∧ v = ⟨.int, Ops.Bv.sbvToInt x⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn]; exact unBvMatch_iff (fun _ => .int) _

public theorem evalPatPureOp?_bvextract_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvextract dvs = some v ↔ ∃ (hi lo w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat hi⟩, ⟨.int, Int.ofNat lo⟩, ⟨.bv w, x⟩] ∧
      v = ⟨.bv (hi - lo + 1), Ops.Bv.bvextract hi lo x⟩ := by
  constructor
  · intro h; dsimp only [evalPatPureOp?, NodeOp.casesOn] at h
    rcases dvs with _ | ⟨⟨s1, z1⟩, t1⟩; · cases h
    cases s1 <;> try (cases h; done)
    cases z1 <;> try (cases h; done)
    rcases t1 with _ | ⟨⟨s2, z2⟩, t2⟩; · cases h
    cases s2 <;> try (cases h; done)
    cases z2 <;> try (cases h; done)
    rcases t2 with _ | ⟨⟨s3, x⟩, t3⟩; · cases h
    cases s3 <;> try (cases h; done)
    cases t3 <;> try (cases h; done)
    exact ⟨_, _, _, _, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨hi, lo, w, x, rfl, rfl⟩; rfl

public theorem evalPatPureOp?_intToBv_iff {tm : TheoryModel}
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .intToBv dvs = some v ↔ ∃ (w : Nat) (n : Int),
      dvs = [⟨.int, Int.ofNat w⟩, ⟨.int, n⟩] ∧ v = ⟨.bv w, Ops.Bv.intToBv w n⟩ := by
  constructor
  · intro h; dsimp only [evalPatPureOp?, NodeOp.casesOn] at h
    rcases dvs with _ | ⟨⟨s1, z1⟩, t1⟩; · cases h
    cases s1 <;> try (cases h; done)
    cases z1 <;> try (cases h; done)
    rcases t1 with _ | ⟨⟨s2, n⟩, t2⟩; · cases h
    cases s2 <;> try (cases h; done)
    cases t2 <;> try (cases h; done)
    exact ⟨_, _, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨w, n, rfl, rfl⟩; rfl

public theorem evalPatPureOp?_bv_indexed1_iff {tm : TheoryModel} {op : NodeOp}
    (hop : op = .bvZeroExtend ∨ op = .bvSignExtend ∨ op = .bvRepeat ∨
      op = .bvRotateLeft ∨ op = .bvRotateRight)
    {dvs : List (DynVal tm.R tm.U tm.D)} {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔ ∃ (k w : Nat) (x : BitVec w),
      dvs = [⟨.int, Int.ofNat k⟩, ⟨.bv w, x⟩] ∧
      v = ⟨.bv (bvIndexed1Width op k w), bvIndexed1Sem op k x⟩ := by
  have heq : evalPatPureOp? tm op dvs =
      (match dvs with
       | [⟨.int, .ofNat k⟩, ⟨.bv w, x⟩] =>
         some ⟨.bv (bvIndexed1Width op k w), bvIndexed1Sem op k x⟩
       | _ => none) := by rcases hop with rfl | rfl | rfl | rfl | rfl <;> rfl
  rw [heq]; constructor
  · intro h
    rcases dvs with _ | ⟨⟨s1, z1⟩, t1⟩; · cases h
    cases s1 <;> try (cases h; done)
    cases z1 <;> try (cases h; done)
    rcases t1 with _ | ⟨⟨s2, x⟩, t2⟩; · cases h
    cases s2 <;> try (cases h; done)
    cases t2 <;> try (cases h; done)
    exact ⟨_, _, _, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨k, w, x, rfl, rfl⟩; rfl

public theorem evalPatPureOp?_bvconcat_pair_iff {tm : TheoryModel}
    {d1 d2 v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm .bvconcat [d1, d2] = some v ↔
      ∃ (w1 w2 : Nat) (x1 : BitVec w1) (x2 : BitVec w2),
        d1 = ⟨.bv w1, x1⟩ ∧ d2 = ⟨.bv w2, x2⟩ ∧
        v = ⟨.bv (w1 + w2), Ops.Bv.bvconcat x1 x2⟩ := by
  dsimp only [evalPatPureOp?, evalTheoryOp?, NodeOp.casesOn, bind, Option.bind]
  constructor
  · intro h
    rcases d1 with ⟨s1, x1⟩; rcases d2 with ⟨s2, x2⟩
    cases s1 <;> try (cases h; done)
    dsimp only [evalBvConcat?, evalBvConcatLoop] at h
    cases s2 <;> try (cases h; done)
    dsimp only [evalBvConcatLoop] at h
    exact ⟨_, _, x1, x2, rfl, rfl, (Option.some.inj h).symm⟩
  · rintro ⟨w1, w2, x1, x2, rfl, rfl, rfl⟩; rfl

public theorem evalPatPureOp?_int_un_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntUnOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ a : Int, dvs = [⟨.int, a⟩] ∧ v = ⟨.int, intUnSem op a⟩ := by
  rcases isIntUnOp_cases hop with rfl | rfl | rfl | rfl <;> exact castDynList?_int_un_iff _

public theorem evalPatPureOp?_int_bin_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntBinTotalOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.int, intBinTotalSem op a b⟩ := by
  rcases isIntBinTotalOp_cases hop with rfl | rfl | rfl <;> exact castDynList?_int_bin_iff _

public theorem evalPatPureOp?_int_cmp_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntCmpOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔
      ∃ a b : Int, dvs = [⟨.int, a⟩, ⟨.int, b⟩] ∧ v = ⟨.bool, intCmpSem op a b⟩ := by
  rcases isIntCmpOp_cases hop with rfl | rfl | rfl | rfl <;> exact castDynList?_int_bin_iff _

public theorem evalPatPureOp?_int_nary_iff {tm : TheoryModel} {op : NodeOp}
    (hop : isIntVariadicOp op = true) {dvs : List (DynVal tm.R tm.U tm.D)}
    {v : DynVal tm.R tm.U tm.D} :
    evalPatPureOp? tm op dvs = some v ↔ ∃ ns : List Int,
      dvs = ns.map (fun z => ⟨.int, z⟩) ∧ v = ⟨.int, intVariadicFold op ns⟩ := by
  rcases isIntVariadicOp_cases hop with rfl | rfl <;> exact narySortMatch_iff .int _ _

public theorem appvSemOp_int_iff {tm : TheoryModel} {sop : NodeOp}
    (hsop : isIntVariadicOp sop = true) {se : Bool}
    {dvs : List (DynVal tm.R tm.U tm.D)} {n : Int} :
    AppvSemOp tm sop se dvs ⟨.int, n⟩ ↔ ∃ ns : List Int,
      dvs = ns.map (fun z => ⟨.int, z⟩) ∧
      (⟨.int, n⟩ : DynVal tm.R tm.U tm.D) = ⟨.int, intVariadicFold sop ns⟩ := by
  have hvar : isVariadicOp sop = true := by rcases isIntVariadicOp_cases hsop with rfl | rfl <;> rfl
  constructor
  · intro h
    rcases h with ⟨rfl, hnil⟩ | ⟨_, rfl⟩ | ⟨_, hev⟩
    · refine ⟨[], rfl, ?_⟩
      rcases isIntVariadicOp_cases hsop with rfl | rfl <;>
        (dsimp only [IsVariadicNil, NodeOp.casesOn] at hnil
         dsimp only [intVariadicFold, NodeOp.casesOn]
         rw [foldLeft1_nil]; exact hnil)
    · refine ⟨[n], rfl, ?_⟩
      rcases isIntVariadicOp_cases hsop with rfl | rfl <;>
        (dsimp only [intVariadicFold, NodeOp.casesOn]; rw [foldLeft1_singleton])
    · rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar)] at hev
      exact (evalPatPureOp?_int_nary_iff hsop).mp hev
  · rintro ⟨ns, rfl, hv⟩
    cases ns with
    | nil =>
      refine Or.inl ⟨rfl, ?_⟩
      rcases isIntVariadicOp_cases hsop with rfl | rfl <;>
        (dsimp only [intVariadicFold, NodeOp.casesOn] at hv; rw [foldLeft1_nil] at hv; exact hv)
    | cons n0 ns' =>
      refine Or.inr (Or.inr ⟨by simp only [List.length_map, List.length_cons]; omega, ?_⟩)
      rw [← evalPatPureOp?_eq_evalTheoryOp? (isIndexedBvOp_false_of_isVariadicOp hvar)
        .bool (isRarePureOp_of_isVariadicOp hvar)]
      exact (evalPatPureOp?_int_nary_iff hsop).mpr ⟨n0 :: ns', rfl, hv⟩

end LeanQbe.T.Examples.Cpc.Rare
